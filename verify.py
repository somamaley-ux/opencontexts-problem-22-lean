#!/usr/bin/env python3
"""Rebuild the checked sources in a fresh directory. Does not fetch dependencies."""
import argparse, concurrent.futures as cf, graphlib, hashlib, json, os
from pathlib import Path
import re, resource, subprocess as sp, sys, tempfile

def require(test, msg):
    if not test:
        raise RuntimeError(msg)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def say(*args):
    print(*args, flush=True)

def run(cmd, env):
    p = sp.run(cmd, stdout=sp.PIPE, stderr=sp.STDOUT, env=env, text=True)
    if p.returncode:
        sys.stderr.write(p.stdout)
        raise RuntimeError(f"exit {p.returncode} in {cmd[:4]}")
    return p.stdout

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=Path(".lake/packages"))
    parser.add_argument("--jobs", type=int, choices=range(1,5), default=2)
    parser.add_argument("--direct", action="store_true", help="run collectAxioms separately on each declaration")
    parser.add_argument("--output", type=Path, default=Path("replay"))
    a = parser.parse_args()
    root = Path(__file__).resolve().parent
    os.chdir(root)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    locked = {}
    for row in Path("SHA256SUMS").read_text().splitlines():
        h, name = row.split("  ",1)
        require(sha(Path(name)) == h, f"changed file {name}")
        locked[name] = h
    require(all(str(p) in locked for p in Path("OC22").rglob("*.lean")), "unlisted module")
    # Leave source and supplied logs intact. Refuse to reuse an output directory.
    out = a.output.resolve()
    out.mkdir()
    env = os.environ.copy()
    env.pop("LEAN_PATH",None)
    env.pop("LEAN_SRC_PATH",None)
    env["LEAN_NUM_THREADS"] = "1"
    pins = json.loads(Path("pins.json").read_text())
    version = run(["lean","--version"],env).strip()
    say(version)
    require(pins["lean"] in version, "wrong Lean compiler")
    libs = []
    for name, rev in sorted(pins["packages"].items()):
        loc = (a.packages / name).resolve()
        got = run(["git","-C",str(loc),"rev-parse","HEAD"],env).strip()
        require(got == rev, f"{name}: wrong revision {got}")
        say(name,got)
        libs.append(str(loc / ".lake/build/lib/lean"))
    sources = {"OC22."+p.stem:p for p in sorted(Path("OC22").glob("*.lean"))}
    deps = {m:sorted(set(re.findall(r"^import (OC22\.\w+)",p.read_text(),re.M)))
            for m,p in sources.items()}
    order = list(graphlib.TopologicalSorter(deps).static_order())
    require(set(order)==set(sources),"missing project module")
    with tempfile.TemporaryDirectory(prefix="oc22-") as td:
        obj = Path(td)
        (obj/"OC22").mkdir()
        env["LEAN_PATH"] = os.pathsep.join([str(obj)]+libs)
        def build(m):
            p = sources[m]
            dest = obj / p.with_suffix(".olean")
            return run(["lean","-DwarningAsError=true","-o",str(dest),str(p)],env)
        graph = graphlib.TopologicalSorter(deps)
        graph.prepare()
        logs, active = {}, {}
        with cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            while graph.is_active():
                for m in graph.get_ready():
                    active[pool.submit(build,m)] = m
                done,_ = cf.wait(active,return_when=cf.FIRST_COMPLETED)
                for f in done:
                    m = active.pop(f)
                    logs[m] = f.result()
                    graph.done(m)
                    say("compiled",m)
        (out/"build.txt").write_text("".join(f"===== {m}\n"+logs[m] for m in order))
        audit = run(["lean","--run","Audit.lean"]+(["--direct"] if a.direct else [])+order,env)
        (out/"axioms.txt").write_text(audit)
        say(audit.splitlines()[-1])
        require("PASS modules="+str(len(order))+" " in audit,"incomplete audit")
        # Run each checker in its own process. Multimodule CLI behavior varies by release.
        with (out/"replay.txt").open("w") as f:
            for m in order:
                result = run(["leanchecker","-v",m],env)
                require(f"replaying {m}" in result, f"missing replay for {m}")
                f.write(result)
                f.flush()
                say(result.strip())
        targets = Path("independent.txt").read_text().split()
        require(len(set(targets))==len(targets)>0,"incorrect endpoints")
        # Streaming export avoids writing the transitive dependency graph to disk.
        with sp.Popen(["leanexport",*order,"--",*targets],env=env,stdout=sp.PIPE) as exporter:
            p = sp.run(["nanoda_bin","nanoda.json"],stdin=exporter.stdout,
                       stdout=sp.PIPE,stderr=sp.STDOUT,env=env,text=True)
            exporter.stdout.close()
            status = exporter.wait()
        (out/"nanoda.txt").write_text(p.stdout)
        say(p.stdout.strip())
        require(status == p.returncode == 0,"export or Nanoda failed")
        require(re.search(r"Checked [1-9][0-9]* declarations with no errors",p.stdout),"missing independent result")
        say("PASS",len(order),"modules,",len(targets),"independent endpoints")
if __name__ == "__main__":
    main()

