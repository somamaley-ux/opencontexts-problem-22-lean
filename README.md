# OpenContexts 22 · Lean companion 1.0

**Deciding finite action identities in contextuality tests**  
Amos Jay Maley and ChatGPT 6.3 (AI collaborator)

[OpenContexts Problem 22](https://www.open-contexts.com/contribution/22v1) asks how identities such as “applying this channel to one preparation gives another preparation” affect tests of noncontextuality.

For a family of finite experiments constructed from probabilistic automata, the Lean proofs establish an exact equivalence. **A measurable noncontextual model exists if and only if every finite word stays at or below the cutpoint.** Removing a single specified action always leaves a finite model on the same observed table. A second result computes the exact minimum error on that action when all other actions are enforced exactly.

Start with [Endpoint.lean](OC22/Endpoint.lean) for the reduction and [Minimum.lean](OC22/Minimum.lean) for the error formula. The [scope guide](SCOPE.md) explains the experiment, lists the hypotheses and distinguishes proved statements from external results. In particular, the reduction from the Post correspondence problem is proved here. Its undecidability remains an external input.

## Reproduce the checks

Use Linux, Git, Python 3.10 or newer and the Lean 4.36.0 release with `lean`, `leanchecker`, `leanexport` and `nanoda_bin` on PATH. The Python driver uses only the standard library. Run commands from the repository root.

```sh
git clone https://github.com/somamaley-ux/opencontexts-problem-22-lean.git
cd opencontexts-problem-22-lean
sha256sum -c SHA256SUMS
```

### Tested offline route

Use an existing compiled Mathlib checkout at the revisions in [pins.json](pins.json). Replace the example path with the directory containing `mathlib`, `batteries` and the other sibling packages.

```sh
python3 -B verify.py --packages /path/to/.lake/packages
```

The driver verifies the manifest, the Lean commit and the Git revision of each dependency. It clears inherited Lean search paths and rebuilds the project in a fresh temporary directory. It relies on the supplied dependency builds. Use clean checkouts with matching compiled objects.

### Online bootstrap, untested

For a machine without a compiled dependency cache, the following standard Lake setup needs network access and enough space for the Mathlib cache. The first two commands install dependencies. The verification step runs offline.

```sh
lake update
lake exe cache get
python3 -B verify.py
```

### Reading the results

The driver creates `replay/` locally. Use `--output replay2` for another run or `--jobs 1` to reduce concurrent compilation. A successful run ends with `PASS 32 modules, 38 independent endpoints`.

| Output file | Check |
| --- | --- |
| `build.txt` | All 32 project modules compile with warnings treated as errors. |
| `axioms.txt` | [Audit.lean](Audit.lean) inspects all project declarations, including private and generated entries. It rejects proof holes, unsafe declarations, new axioms and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. |
| `replay.txt` | Lean's `leanchecker` replays each project module in its own process. |
| `nanoda.txt` | `leanexport` streams the transitive dependencies of the [38 selected results](independent.txt) to [Nanoda](nanoda.json) for independent checking. Both exit statuses are checked. |

The reference offline run audited 2,430 declaration entries, with zero rejections. These included 1,576 theorem entries, 125 private theorem entries and 11 shared copies. Shared declarations must match exactly in type and value. Nanoda checked 36,300 declarations in the selected closures. These counts include generated lemmas. The scripts and checkers are verification infrastructure and are outside the Lean proofs.

Amos Jay Maley directed the research and is the responsible human author. ChatGPT 6.3 contributed as an AI collaborator to the mathematics, implementation, documentation and testing. No endorsement by the problem proposer, registry, venue or AI provider is implied.
