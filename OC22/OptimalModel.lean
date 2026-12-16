import OC22.OptimalAction

/-!
A measurable model for the experiment with the isolated decoder action
omitted. The independently prepared output retains its assigned law. The
actual output is defined by composing the decoder with the isolated input.
The two measures live on the same countable space.
-/

noncomputable section
namespace OC22.Opt
open OC22.Background MeasureTheory

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)
  (iso : Conditional.Isolation M)
  [MeasurableSpace (Tree.Site A I)] [MeasurableSingletonClass (Tree.Site A I)]

/-- All rows, including those at sites of zero probability, are stochastic. -/
def treeGate (a : Option A) : Gate (Tree.Site A I) :=
  Atomic.gate (op M tag a) (fun x => (stochastic M tag iso a x).1)
    (fun x => (stochastic M tag iso a x).2)

theorem tree_predictions (p : Prep I A) (a : Option (Option A)) (axis : Bool) (e : Event I) :
    avg (Atomic.law (law M tag inj p))
      (PTM.pull (treeGate M tag iso) a (PTM.treeTest M axis e)) =
    (Match.data M tag inj).table p a axis e := by
  have hp := law_prob M tag inj iso p
  cases a with
  | none =>
    have h := lift_read M iso (good_named M tag inj p) axis e
    have he := (Atomic.avg_law hp.1 hp.2 (PTM.treeTest M axis e)).unique h
    rw [Data.law, measured] at he
    exact he
  | some a =>
    have h := Atomic.push_sum hp.1 hp.2
      (fun x => (stochastic M tag iso a x).1) (fun x => (stochastic M tag iso a x).2)
      (forward M tag inj iso p (some a)) (PTM.treeTest M axis e)
    exact h.unique (all_cells M tag inj iso p (some a) axis e)

/-- The active correction changes only the decoder correlation. The
explicit actual output satisfies the pushforward equation on every
bounded measurable test. -/
def treeModel (iso : Conditional.Isolation M) :
    PTM.Relaxed (Match.data M tag inj) (Tree.Site A I) where
  μ p := Atomic.law (law M tag inj p)
  prob p := Atomic.prob (law_prob M tag inj iso p).1 (law_prob M tag inj iso p).2
  K := treeGate M tag iso
  y := PTM.treeTest M
  normalized axis x := by
    let _ : Nonempty I := ⟨M.z⟩
    exact (Tree.response_stochastic axis x).2
  prep c hc t := by
    have h := Atomic.combo_sum c
      (fun p => (law_prob M tag inj iso p).1)
      (fun p => (law_prob M tag inj iso p).2) t
    apply h.unique
    refine hasSum_zero.congr_fun ?_
    intro x
    rw [prep_relations M tag inj c (((Match.data M tag inj).prep_iff c).mpr hc none) x,
      zero_mul]
  channels c hc t x := by
    have hz := (Match.data M tag inj).channel_independent c
      (((Match.data M tag inj).channel_iff c).mpr hc Data.xplus true)
    simp [hz]
  effects w hw x := Match.effect_relations M tag inj w
    (fun p => ((Match.data M tag inj).effect_iff w).mpr hw p none) x
  table := tree_predictions M tag inj iso
  action a i ok t := by
    have hp := law_prob M tag inj iso (.inl i)
    exact Atomic.compose hp.1 hp.2
      (fun x => (stochastic M tag iso a x).1) (fun x => (stochastic M tag iso a x).2)
      (basis_action M tag inj iso a i ok) t
  sink a t := by
    have hp := law_prob M tag inj iso PTM.sinkLabel
    exact Atomic.compose hp.1 hp.2
      (fun x => (stochastic M tag iso a x).1) (fun x => (stochastic M tag iso a x).2)
      (sink_action M tag inj iso a) t
  actual := Atomic.law (after M tag inj (.inl M.z) (some none))
  probA := by
    have hp := after_prob M tag inj iso (.inl M.z) (some none)
    exact Atomic.prob hp.1 hp.2
  pushed t := by
    have hp := law_prob M tag inj iso (.inl M.z)
    exact Atomic.compose hp.1 hp.2
      (fun x => (stochastic M tag iso none x).1)
      (fun x => (stochastic M tag iso none x).2)
      (forward M tag inj iso (.inl M.z) (some none)) t

#print axioms treeGate
#print axioms tree_predictions
#print axioms treeModel

end OC22.Opt
