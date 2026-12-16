import OC22.Measurable
import OC22.Tree

/-!
Concrete qubit eigenstate preparations on the very same countable space
as the prefix-tree register. Each sign pair gives one qubit point, while
the sink is a separate point. The real-valued extension to R(p) is signed.
No positivity claim is made for an extrapolated decoder row.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace OC22.Signs

section Pair

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform mixture on the two choices of the unread sign. -/
def pair (x y : Ω) : Measure Ω :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y)

theorem pair_prob (x y : Ω) : IsProbabilityMeasure (pair x y) := by
  constructor
  rw [pair, smul_apply, add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

theorem pair_real (x y : Ω) (E : Set Ω) :
    (pair x y).real E =
      ((Measure.dirac x).real E + (Measure.dirac y).real E) / 2 := by
  rw [← measureReal_add_apply, pair, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, measureReal_def]
  ring

theorem integral_pair [MeasurableSingletonClass Ω] (x y : Ω) (f : Ω → ℝ) :
    (∫ z, f z ∂pair x y) = (f x + f y) / 2 := by
  have hi (u : Ω) : Integrable f (Measure.dirac u) := integrable_dirac (by finiteness)
  rw [pair, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    integral_add_measure (hi x) (hi y), integral_dirac, integral_dirac]
  ring

end Pair

variable {A I : Type} [Fintype A] [Fintype I]
  [MeasurableSpace (Tree.Site A I)] [MeasurableSingletonClass (Tree.Site A I)]

/-- The true axis is X and the false axis is Z, as in Tree.response. -/
def point (axis b c : Bool) : Tree.Site A I :=
  Sum.inr (some (if axis then (b,c) else (c,b)))

def axis (A I : Type) [Fintype A] [Fintype I]
    [MeasurableSpace (Tree.Site A I)] [MeasurableSingletonClass (Tree.Site A I)]
    (d : Bool) : Forced.Axis (Tree.Site A I) where
  state b := pair (point d b true) (point d b false)
  prob b := pair_prob _ _
  response b x := Tree.response d x (.inr (.inl b))
  meas _ := measurable_of_countable _
  nonneg := by
    rintro b (r | (_ | c))
    · exact le_rfl
    · simp [Tree.response, Tree.kernel]
    · simp [Tree.response, Tree.kernel]
      split <;> norm_num
  total_le := by
    rintro (r | (_ | c))
    · simp [Tree.response]
    · simp [Tree.response, Tree.kernel]
    · cases h : Tree.signAt d c <;> simp [Tree.response, Tree.kernel, h]
  perfect := by
    intro b
    rw [integral_pair]
    cases d <;> simp [point, Tree.response, Tree.kernel, Tree.signAt]

def experiment (A I : Type) [Fintype A] [Fintype I]
    [MeasurableSpace (Tree.Site A I)] [MeasurableSingletonClass (Tree.Site A I)] :
    Forced.Experiment (Tree.Site A I) where
  X := axis A I true
  Z := axis A I false
  midpoint := by
    simp only [Forced.Axis.total, axis, point, pair, Bool.false_eq_true, ↓reduceIte, smul_add]
    ac_rfl
  cross := by
    intro u v
    simp only [axis, integral_pair]
    cases v <;> simp [point, Tree.response, Tree.kernel, Tree.signAt]
  sink := Measure.dirac Tree.sink
  sink_prob := inferInstance
  sink_zero := by
    rw [integral_dirac]
    simp [axis, Tree.response, Tree.sink, Tree.kernel]

@[simp] theorem sink_eq :
    (experiment A I).sink = Measure.dirac (Tree.sink : Tree.Site A I) := rfl

theorem X_eq (b : Bool) (x : Tree.Site A I) :
    (experiment A I).X.response b x = Tree.response true x (.inr (.inl b)) := rfl

theorem Z_eq (b : Bool) (x : Tree.Site A I) :
    (experiment A I).Z.response b x = Tree.response false x (.inr (.inl b)) := rfl

/-- The real extension on the whole three-dimensional qubit span. -/
theorem signed_eq (a x z : ℝ) (E : Set (Tree.Site A I)) :
    (experiment A I).signed (a,x,z) E =
      ∑ b : Bool × Bool, ((a + Machine.sgn b.1 * x + Machine.sgn b.2 * z) / 4) *
        (Measure.dirac (Sum.inr (some b) : Tree.Site A I)).real E := by
  rw [Forced.Experiment.signed_apply, Forced.Experiment.center_real, Forced.Axis.total]
  have := (experiment A I).X.prob true
  have := (experiment A I).X.prob false
  rw [measureReal_add_apply]
  simp only [experiment, axis, pair_real, point, Fintype.sum_prod_type, Fintype.sum_bool,
    Machine.sgn, Bool.false_eq_true, ↓reduceIte]
  ring

/-- The equality holds on every set. In particular it is available on
each measurable event in Machine.Measured.target. -/
theorem R_eq (p l : ℝ) (E : Set (Tree.Site A I)) :
    (experiment A I).R p l E =
      ∑ b : Bool × Bool, Profiles.g p l (Machine.sgn b.1) (Machine.sgn b.2) *
        (Measure.dirac (Sum.inr (some b) : Tree.Site A I)).real E := by
  rw [Forced.Experiment.R, signed_eq]
  apply Finset.sum_congr rfl
  intro b _
  rw [Profiles.g, add_mul, add_assoc]

theorem R_hit (p l : ℝ) (E : Set (Tree.Site A I)) (hE : MeasurableSet E) :
    (experiment A I).R p l E =
      ∑ b : Bool × Bool, Profiles.g p l (Machine.sgn b.1) (Machine.sgn b.2) *
        (Effect.hit E hE).val (Sum.inr (some b)) := by
  rw [R_eq]
  apply Finset.sum_congr rfl
  intro b _
  rw [← avg_hit _ E hE, avg, integral_dirac]

theorem R_indicator (p l : ℝ) (E : Set (Tree.Site A I)) (hE : MeasurableSet E) :
    (experiment A I).R p l E =
      ∑ b : Bool × Bool, Profiles.g p l (Machine.sgn b.1) (Machine.sgn b.2) *
        (∫ x, E.indicator (1 : Tree.Site A I → ℝ) x
          ∂Measure.dirac (Sum.inr (some b) : Tree.Site A I)) := by
  simp only [integral_indicator_one hE, R_eq]

theorem sink_hit (E : Set (Tree.Site A I)) (hE : MeasurableSet E) :
    (experiment A I).sink.real E = (Effect.hit E hE).val Tree.sink := by
  rw [sink_eq, ← avg_hit _ E hE, avg, integral_dirac]

#print axioms experiment
#print axioms signed_eq
#print axioms R_eq
#print axioms R_hit
#print axioms R_indicator
#print axioms sink_hit

end OC22.Signs

