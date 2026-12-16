import OC22.Experiment

/-!
# A literal measurable model for the fixed finite experiment

The tree gives a countable site space with four qubit points and a sink.
Every named law is a measure on this one space. The basis actions below
hold on all measurable effects. In particular, the new decoder equation is
a statement about the independently prepared output, not only its two tests.
-/

noncomputable section
namespace OC22.PTM

open OC22.Background MeasureTheory

section TreeModel
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)
  (hs : M.Safe M.r)
  [MeasurableSpace (Tree.Site A I)] [MeasurableSingletonClass (Tree.Site A I)]

/-- The stochastic kernel is defined at every site, even those of zero
mass under every named preparation. -/
def treeGate (a : Option A) : Gate (Tree.Site A I) :=
  Atomic.gate (M.op tag a) (fun x => (M.stochastic tag a x).1)
    (fun x => (M.stochastic tag a x).2)

def treeTest (axis : Bool) (e : Event I) : Effect (Tree.Site A I) := by
  let _ : Nonempty I := ⟨M.z⟩
  exact ⟨fun x => Tree.response axis x e, measurable_of_countable _,
    Match.bounded_response axis e⟩

include hs in
theorem tree_predictions (p : Prep I A) (a : Option (Option A)) (axis : Bool) (e : Event I) :
    avg (Atomic.law (Match.law M tag inj p))
      (pull (treeGate M tag) a (treeTest M axis e)) =
    (Match.data M tag inj).table p a axis e := by
  have hp := Match.law_prob M tag inj hs p
  cases a with
  | none =>
    have h := Match.lift_read M (Match.good_named M tag inj hs p) axis e
    have he := (Atomic.avg_law hp.1 hp.2 (treeTest M axis e)).unique h
    rw [Data.law, measured] at he
    exact he
  | some a =>
    have h := Atomic.push_sum hp.1 hp.2
      (fun x => (M.stochastic tag a x).1) (fun x => (M.stochastic tag a x).2)
      (Match.forward M tag inj hs p (some a)) (treeTest M axis e)
    exact h.unique (Match.all_cells M tag inj hs p (some a) axis e)

/-- No extra cardinality hypothesis or support condition. Signed finite
preparation equations lift by a finite sum of convergent expectations. -/
def treeModel (hs : M.Safe M.r) :
    Model (Match.data M tag inj) (Tree.Site A I) where
  μ p := Atomic.law (Match.law M tag inj p)
  prob p := Atomic.prob (Match.law_prob M tag inj hs p).1 (Match.law_prob M tag inj hs p).2
  K := treeGate M tag
  y := treeTest M
  normalized axis x := ((Match.full M tag inj hs).response axis x).2
  prep c hc t := by
    have h := Atomic.combo_sum c
      (fun p => (Match.law_prob M tag inj hs p).1)
      (fun p => (Match.law_prob M tag inj hs p).2) t
    apply h.unique
    refine hasSum_zero.congr_fun ?_
    intro x
    rw [(Match.full M tag inj hs).preparations c hc x, zero_mul]
  channels c hc t x := by
    have hz := (Match.data M tag inj).channel_independent c
      (((Match.data M tag inj).channel_iff c).mpr hc Data.xplus true)
    simp [hz]
  effects w hw x := (Match.full M tag inj hs).measurements w hw x
  table := tree_predictions M tag inj hs
  action a i t := by
    have hp := Match.law_prob M tag inj hs (.inl i)
    exact Atomic.compose hp.1 hp.2
      (fun x => (M.stochastic tag a x).1) (fun x => (M.stochastic tag a x).2)
      (Match.basis_action M tag inj a i) t
  sink a t := by
    have hp := Match.law_prob M tag inj hs sinkLabel
    exact Atomic.compose hp.1 hp.2
      (fun x => (M.stochastic tag a x).1) (fun x => (M.stochastic tag a x).2)
      (Match.sink_action M tag inj a) t

end TreeModel

theorem exists_model {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag) (hs : M.Safe M.r) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω), Nonempty (Model (Match.data M tag inj) Ω) := by
  let _ : MeasurableSpace (Tree.Site A I) := ⊤
  let _ : MeasurableSingletonClass (Tree.Site A I) := ⟨fun _ => trivial⟩
  exact ⟨Tree.Site A I, inferInstance, ⟨treeModel M tag inj hs⟩⟩

#print axioms tree_predictions
#print axioms treeModel
#print axioms exists_model

end OC22.PTM

