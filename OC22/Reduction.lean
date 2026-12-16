import OC22.Atomic
import OC22.Countable
import OC22.Signs

/-!
# Measurable reduction

A stochastic row is integrated against every [0,1]-valued measurable
effect. We first show the composition equations for any countable
realization of the integrals. The atomic instance then removes this premise.
-/
noncomputable section
namespace OC22.Machine
open MeasureTheory OC22.Tree

variable {A I : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [Nonempty A] (M : Machine A I)
  [MeasurableSpace (Site A I)] [MeasurableSingletonClass (Site A I)]

structure SumLaw (X : Type) [MeasurableSpace X] where
  μ : (X → ℝ) → Measure X
  prob : ∀ p, Stoch p → IsProbabilityMeasure (μ p)
  gate : ∀ K : X → X → ℝ, (∀ x, Stoch (K x)) → Gate X
  point : ∀ K h x, (gate K h).law x = μ (K x)
  integrate : ∀ p, Stoch p → ∀ t : Effect X,
    HasSum (fun x => p x * t.val x) (avg (μ p) t)

variable (F : SumLaw (Site A I)) (tag : Option A → I)

def concrete (a : Option A) : Gate (Site A I) :=
  F.gate (M.op tag a) (M.stochastic tag a)

omit [MeasurableSingletonClass (Site A I)] in
theorem concrete_row (a : Option A) (t : Effect (Site A I)) (x : Site A I) :
    HasSum (fun y => M.op tag a x y * t.val y)
      (((M.concrete F tag a).pull t).val x) := by
  change HasSum _ (avg ((M.concrete F tag a).law x) t)
  rw [concrete, F.point]
  exact F.integrate _ (M.stochastic tag a x) t

omit [MeasurableSingletonClass (Site A I)] in
theorem realize_avg {x : Vec I} (hx : Law x) (hs : M.Safe x) :
    M.assignment x = avg (F.μ (M.active x)) := by
  funext t
  exact (M.pairing_sum x t).unique (F.integrate _ (M.active_prob hx hs) t)

theorem realize_sink (a : Option A) (t : Effect (Site A I)) :
    avg (Signs.experiment A I).sink ((M.concrete F tag a).pull t) =
      avg (Signs.experiment A I).sink t := by
  rw [Signs.sink_eq, avg, avg, integral_dirac, integral_dirac]
  exact (M.concrete_row F tag a t sink).unique (sink_average t)

theorem realize_act (a : A) (i : I) (t : Effect (Site A I)) :
    avg (F.μ (M.active (M.seed i))) ((M.concrete F tag (some a)).pull t) =
      rate A * M.assignment (M.B a (M.seed i)) t +
        (1-rate A) * avg (Signs.experiment A I).sink t := by
  simp only [Signs.sink_eq, avg, integral_dirac]
  have h := M.active_prob (M.seed_law i) (M.seed_safe i)
  apply (F.integrate _ h _).unique
  refine swap _ _ t.val _ _ _ h (M.stochastic tag (some a)) (fun x => (t.property.2 x).1)
    ((M.concrete F tag (some a)).pull t).property.2 (M.concrete_row F tag _ t)
    (M.evolve tag a (M.seed_law i) (M.seed_safe i)) ?_
  refine (((M.pairing_sum (M.B a (M.seed i)) t).mul_left (rate A)).add
    ((sink_average t).mul_left (1-rate A))).congr_fun ?_
  intro y
  ring

theorem realize_decoder (i : I) (E : Set (Site A I)) (hE : MeasurableSet E) :
    avg (F.μ (M.active (M.seed i))) ((M.concrete F tag none).pull (Effect.hit E hE)) =
      1/4 * (Signs.experiment A I).R (M.f (M.seed i)) M.l E +
        (1-1/4) * (Signs.experiment A I).sink.real E := by
  rw [Signs.R_hit, Signs.sink_hit]
  let t := Effect.hit E hE
  have h := M.active_prob (M.seed_law i) (M.seed_safe i)
  apply (F.integrate _ h _).unique
  refine swap _ _ t.val _ _ _ h (M.stochastic tag none) (fun x => (t.property.2 x).1)
    ((M.concrete F tag none).pull t).property.2 (M.concrete_row F tag none t)
    (M.decode tag (M.seed_law i) (M.seed_safe i)) ?_
  simp_rw [← M.sign_formula (M.seed_law i)]
  refine (((sign_average (fun r => M.signRow r (M.seed i)) t).mul_left (1/4)).add
    ((sink_average t).mul_left (1-1/4))).congr_fun ?_
  intro y
  ring

/-- The two measures assigned to each axis, the initial law, the basis
laws, all letter kernels and the decoder now share the same sample space. -/
def realization (h : M.Safe M.r) : M.Measured (Site A I) where
  D := Signs.experiment A I
  init := F.μ (M.active M.r)
  probI := F.prob _ (M.active_prob M.start h)
  base i := F.μ (M.active (M.seed i))
  probB i := F.prob _ (M.active_prob (M.seed_law i) (M.seed_safe i))
  R := M.assignment
  initial := M.realize_avg F M.start h
  fixed i := M.realize_avg F (M.seed_law i) (M.seed_safe i)
  T a := M.concrete F tag (some a)
  decoder := M.concrete F tag none
  sink a := M.realize_sink F tag (some a)
  sinkD := M.realize_sink F tag none
  act := M.realize_act F tag
  target := M.realize_decoder F tag

def atomic (X : Type) [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] :
    SumLaw X where
  μ := Atomic.law
  prob _ h := Atomic.prob h.1 h.2
  gate K h := Atomic.gate K (fun x => (h x).1) (fun x => (h x).2)
  point _ _ _ := rfl
  integrate _ h := Atomic.avg_law h.1 h.2

/-- For any reset choices, a safe input has a common countable realization
of all measurable action and qubit constraints. -/
def counting (h : M.Safe M.r) : M.Measured (Site A I) :=
  M.realization (atomic _) tag h

omit [MeasurableSpace (Site A I)] [MeasurableSingletonClass (Site A I)] in
/-- The finite representation conditions of the reduction in measurable
form. Left to right allows arbitrary measurable spaces. The right to left
construction uses the discrete sigma algebra. -/
theorem measurable_iff :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω), Nonempty (M.Measured Ω)) ↔ M.Safe M.r := by
  constructor
  · rintro ⟨Ω, inst, w⟩
    exact w.some.safe
  · intro h
    let _ : MeasurableSpace (Site A I) := ⊤
    have : MeasurableSingletonClass (Site A I) := ⟨fun _ => trivial⟩
    exact ⟨Site A I, inferInstance, ⟨M.counting (fun _ => M.z) h⟩⟩

omit [MeasurableSpace (Site A I)] [MeasurableSingletonClass (Site A I)] in
theorem equivalence :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω), Nonempty (M.Measured Ω)) ↔
    Nonempty M.RegisterModel :=
  M.measurable_iff.trans M.register_iff.symm

end OC22.Machine
#print axioms OC22.Machine.counting
#print axioms OC22.Machine.measurable_iff
#print axioms OC22.Machine.equivalence

