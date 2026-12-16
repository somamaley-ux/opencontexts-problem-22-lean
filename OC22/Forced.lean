import Mathlib.MeasureTheory.Integral.Bochner.Set
import OC22.Profiles

/-!
# The forced qubit law (Section 3.2)

An axis has two probability measures and two measurable response functions.
The functions need only sum to at most one because the measurement can also
report the register or sink sector. The positive sign is `true`.

The common midpoint is an equality of sums of measures. Perfect tests and
one direction of the cross tests are enough. Determinism, joint classes, and
their weights are conclusions. No joint quantum measurement is assumed.

Signed laws are real-valued functions of measurable events. We prove their
countable additivity and compute their values on all four sign classes.
-/

namespace OC22.Forced

open MeasureTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two outcome probabilities within one qubit block. -/
structure Axis (Ω : Type*) [MeasurableSpace Ω] where
  state : Bool → Measure Ω
  prob : ∀ b, IsProbabilityMeasure (state b)
  response : Bool → Ω → ℝ
  meas : ∀ b, Measurable (response b)
  nonneg : ∀ b s, 0 ≤ response b s
  total_le : ∀ s, response true s + response false s ≤ 1
  perfect : ∀ b, ∫ s, response b s ∂(state b) = 1

namespace Axis

variable (A : Axis Ω)

def total : Measure Ω := A.state true + A.state false

def region (b : Bool) : Set Ω := {s | A.response b s = 1}

theorem region_measurable (b : Bool) : MeasurableSet (A.region b) :=
  measurableSet_eq_fun (A.meas b) measurable_const

theorem total_eq (b : Bool) : A.total = A.state b + A.state (!b) := by
  cases b <;> simp [total, add_comm]

theorem pair_bound (b : Bool) (s : Ω) :
    A.response b s + A.response (!b) s ≤ 1 := by
  cases b <;> simpa [add_comm] using A.total_le s

theorem le_one (b : Bool) (s : Ω) : A.response b s ≤ 1 :=
  le_trans (le_add_of_nonneg_right (A.nonneg (!b) s)) (A.pair_bound b s)

theorem integrable_response (b : Bool) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (A.response b) μ := by
  apply (integrable_const (1 : ℝ)).mono' (A.meas b).aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (A.nonneg b s)]
    exact A.le_one b s

/-- A unit mean of a response in the unit interval forces a unit response. -/
theorem ae_perfect (b : Bool) :
    ∀ᵐ s ∂(A.state b), A.response b s = 1 := by
  have := A.prob b
  have h : ∫ s, 1 - A.response b s ∂(A.state b) = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) (A.integrable_response b _),
      integral_const, probReal_univ, A.perfect]
    simp
  have hzero := (integral_eq_zero_iff_of_nonneg
    (f := fun s => 1 - A.response b s) (fun s => sub_nonneg.mpr (A.le_one b s))
    ((integrable_const (1 : ℝ)).sub (A.integrable_response b _))).mp h
  filter_upwards [hzero] with s hs
  exact (sub_eq_zero.mp hs).symm

theorem ae_opposite (b : Bool) :
    ∀ᵐ s ∂(A.state (!b)), A.response b s = 0 := by
  filter_upwards [A.ae_perfect (!b)] with s hs
  exact le_antisymm (by linarith only [hs, A.pair_bound b s]) (A.nonneg b s)

/-- The two response signs become ordinary indicators on the midpoint. -/
theorem ae_indicator (b : Bool) :
    A.response b =ᵐ[A.total] (A.region b).indicator (1 : Ω → ℝ) := by
  rw [A.total_eq b]
  apply ae_add_measure_iff.mpr
  constructor
  · filter_upwards [A.ae_perfect b] with s hs
    rw [Set.indicator_of_mem (show s ∈ A.region b from hs)]
    exact hs
  · filter_upwards [A.ae_opposite b] with s hs
    have hn : s ∉ A.region b := fun he => zero_ne_one (hs.symm.trans he)
    rw [Set.indicator_of_notMem hn]
    exact hs

/-- Each eigenstate is twice the restriction of the normalized midpoint. -/
theorem restrict_total (b : Bool) (E : Set Ω) :
    A.total.real (E ∩ A.region b) = (A.state b).real E := by
  have := A.prob b
  have := A.prob (!b)
  have h₁ : E ∩ A.region b =ᵐ[A.state b] E := by
    filter_upwards [A.ae_perfect b] with s hs
    exact and_iff_left (show s ∈ A.region b from hs)
  have h₂ : E ∩ A.region b =ᵐ[A.state (!b)] (∅ : Set Ω) := by
    filter_upwards [A.ae_opposite b] with s hs
    have hn : s ∉ A.region b := fun he => zero_ne_one (hs.symm.trans he)
    exact ⟨fun he => (hn he.2).elim, fun he => False.elim he⟩
  rw [A.total_eq b, measureReal_add_apply, measureReal_congr h₁, measureReal_congr h₂,
    measureReal_empty, add_zero]

theorem mass_on_region (b c : Bool) {E : Set Ω} (hE : E ⊆ A.region b) :
    (A.state c).real E = if c = b then A.total.real E else 0 := by
  rw [← A.restrict_total c E]
  split
  · next h => subst c; rw [Set.inter_eq_left.mpr hE]
  · next h =>
    rw [Bool.eq_not_of_ne h]
    have hdis : E ∩ A.region (!b) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro s hs
      have hx : A.response b s = 1 := hE hs.1
      have hy : A.response (!b) s = 1 := hs.2
      linarith only [hx, hy, A.pair_bound b s]
    rw [hdis, measureReal_empty]

/-- Exactly one of the two outcomes is certain on the eigenstate ensemble. -/
theorem unique_sign : ∀ᵐ s ∂A.total, ∃! b, s ∈ A.region b := by
  have h (b : Bool) : ∀ᵐ s ∂(A.state b), ∃! c, s ∈ A.region c := by
    filter_upwards [A.ae_perfect b] with s hs
    refine ⟨b, hs, ?_⟩
    intro c hc
    by_contra hne
    rw [Bool.eq_not_of_ne hne] at hc
    change A.response (!b) s = 1 at hc
    linarith only [hs, hc, A.pair_bound b s]
  exact ae_add_measure_iff.mpr ⟨h true, h false⟩

end Axis

/-- These are scalar rows of the table and one preparation equivalence.
The sink needs only the X-minus zero, not perfect determinism everywhere. -/
structure Experiment (Ω : Type*) [MeasurableSpace Ω] where
  X : Axis Ω
  Z : Axis Ω
  midpoint : X.total = Z.total
  cross : ∀ u v, ∫ s, Z.response v s ∂(X.state u) = 1/2
  sink : Measure Ω
  sink_prob : IsProbabilityMeasure sink
  sink_zero : ∫ s, X.response false s ∂sink = 0

def sign (b : Bool) : ℝ := if b then 1 else -1

namespace Experiment

variable (D : Experiment Ω)

/-- This event concerns functions in a proposed representation only. -/
def cell (u v : Bool) : Set Ω := D.X.region u ∩ D.Z.region v

def bad : Set Ω := D.cell false false

noncomputable def center : Measure Ω := (2 : ℝ≥0∞)⁻¹ • D.X.total

theorem measurable_cell (u v : Bool) : MeasurableSet (D.cell u v) :=
  (D.X.region_measurable u).inter (D.Z.region_measurable v)

theorem measurable_bad : MeasurableSet D.bad := D.measurable_cell false false

instance center_prob : IsProbabilityMeasure D.center := by
  have := D.X.prob true
  have := D.X.prob false
  constructor
  rw [center, smul_apply, Axis.total, add_apply, measure_univ, measure_univ,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

theorem center_real (E : Set Ω) : D.center.real E = D.X.total.real E / 2 := by
  rw [center, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, measureReal_def]
  ring

theorem sign_partition :
    ∀ᵐ s ∂D.center, ∃! b : Bool × Bool, s ∈ D.cell b.1 b.2 := by
  unfold center
  apply Measure.ae_smul_measure
  have hz := D.Z.unique_sign
  rw [← D.midpoint] at hz
  filter_upwards [D.X.unique_sign, hz] with s hs ht
  obtain ⟨u, hu, hux⟩ := hs
  obtain ⟨v, hv, hvz⟩ := ht
  exact ⟨(u,v), ⟨hu, hv⟩, fun b hb => Prod.ext (hux b.1 hb.1) (hvz b.2 hb.2)⟩

theorem total_cell (u v : Bool) : D.X.total.real (D.cell u v) = 1/2 := by
  have hi : D.Z.response v =ᵐ[D.X.state u] (D.Z.region v).indicator (1 : Ω → ℝ) := by
    have h := D.Z.ae_indicator v
    rw [← D.midpoint, D.X.total_eq u] at h
    exact (ae_add_measure_iff.mp h).1
  have h := integral_congr_ae hi
  rw [D.cross, integral_indicator_one (D.Z.region_measurable v)] at h
  rw [cell, Set.inter_comm, D.X.restrict_total]
  exact h.symm

/-- The four atom masses of the common sign distribution. -/
theorem class_mass (u v : Bool) : D.center.real (D.cell u v) = 1/4 := by
  rw [D.center_real, D.total_cell]
  norm_num

theorem x_mass (u v b : Bool) :
    (D.X.state b).real (D.cell u v) = if b = u then 1/2 else 0 := by
  rw [D.X.mass_on_region u b (show D.cell u v ⊆ D.X.region u from Set.inter_subset_left),
    D.total_cell]

theorem z_mass (u v b : Bool) :
    (D.Z.state b).real (D.cell u v) = if b = v then 1/2 else 0 := by
  rw [D.Z.mass_on_region v b (show D.cell u v ⊆ D.Z.region v from Set.inter_subset_right),
    ← D.midpoint, D.total_cell]

theorem sink_bad : D.sink.real D.bad = 0 := by
  have := D.sink_prob
  have h := (integral_eq_zero_iff_of_nonneg (D.X.nonneg false)
    (D.X.integrable_response false D.sink)).mp D.sink_zero
  have hn : D.bad =ᵐ[D.sink] (∅ : Set Ω) := by
    filter_upwards [h] with s hs
    have hx : s ∉ D.X.region false := fun he => zero_ne_one (hs.symm.trans he)
    exact ⟨fun he => (hx he.1).elim, fun he => False.elim he⟩
  rw [measureReal_congr hn, measureReal_empty]

/-- A finite real measure, viewed as its evaluations on measurable events,
is countably additive. No topology on Ω is needed. -/
private theorem real_sum {ι : Type*} [Countable ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : ι → Set Ω} (hd : Pairwise (Function.onFun Disjoint E))
    (hm : ∀ i, MeasurableSet (E i)) :
    HasSum (fun i => μ.real (E i)) (μ.real (⋃ i, E i)) := by
  have ht : (∑' i, μ (E i)) ≠ ∞ := by
    rw [← measure_iUnion hd hm]
    exact measure_ne_top _ _
  change HasSum (fun i => (μ (E i)).toReal) (μ (⋃ i, E i)).toReal
  rw [measure_iUnion hd hm, ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ (E i))]
  exact ENNReal.hasSum_toReal ht

/-- Real event values of the signed assignment on the three-dimensional
qubit span, with coordinates (trace, X moment, Z moment). -/
noncomputable def signed : (ℝ × ℝ × ℝ) →ₗ[ℝ] (Set Ω → ℝ) where
  toFun r E := r.1 * D.center.real E +
    (r.2.1 / 2) * ((D.X.state true).real E - (D.X.state false).real E) +
    (r.2.2 / 2) * ((D.Z.state true).real E - (D.Z.state false).real E)
  map_add' := by
    intro r t
    funext E
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' := by
    intro c r
    funext E
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    ring

theorem signed_apply (a x z : ℝ) (E : Set Ω) :
    D.signed (a,x,z) E = a * D.center.real E +
      (x / 2) * ((D.X.state true).real E - (D.X.state false).real E) +
      (z / 2) * ((D.Z.state true).real E - (D.Z.state false).real E) := rfl

theorem signed_empty (r : ℝ × ℝ × ℝ) : D.signed r ∅ = 0 := by
  rw [D.signed_apply r.1 r.2.1 r.2.2]
  simp

theorem signed_univ (r : ℝ × ℝ × ℝ) : D.signed r Set.univ = r.1 := by
  have := D.X.prob true
  have := D.X.prob false
  have := D.Z.prob true
  have := D.Z.prob false
  rw [D.signed_apply r.1 r.2.1 r.2.2]
  simp

/-- The signed assignment is countably additive for each coordinate triple. -/
theorem signed_additive {ι : Type*} [Countable ι] (r : ℝ × ℝ × ℝ)
    {E : ι → Set Ω} (hd : Pairwise (Function.onFun Disjoint E))
    (hm : ∀ i, MeasurableSet (E i)) :
    HasSum (fun i => D.signed r (E i)) (D.signed r (⋃ i, E i)) := by
  have := D.X.prob true
  have := D.X.prob false
  have := D.Z.prob true
  have := D.Z.prob false
  have hx := (real_sum (D.X.state true) hd hm).sub (real_sum (D.X.state false) hd hm)
  have hz := (real_sum (D.Z.state true) hd hm).sub (real_sum (D.Z.state false) hd hm)
  exact (((real_sum D.center hd hm).mul_left r.1).add (hx.mul_left (r.2.1 / 2))).add
    (hz.mul_left (r.2.2 / 2))

theorem signed_x (b : Bool) : D.signed (1,sign b,0) = (D.X.state b).real := by
  have := D.X.prob true
  have := D.X.prob false
  funext E
  rw [D.signed_apply, D.center_real, Axis.total, measureReal_add_apply]
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem signed_z (b : Bool) : D.signed (1,0,sign b) = (D.Z.state b).real := by
  have := D.Z.prob true
  have := D.Z.prob false
  funext E
  rw [D.signed_apply, D.center_real, D.midpoint, Axis.total, measureReal_add_apply]
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem expansion (a x z : ℝ) : (a,x,z) =
    ((a+x)/2) • ((1,sign true,0) : ℝ × ℝ × ℝ) +
    ((a-x)/2) • ((1,sign false,0) : ℝ × ℝ × ℝ) +
    (z/2) • ((1,0,sign true) : ℝ × ℝ × ℝ) -
    (z/2) • ((1,0,sign false) : ℝ × ℝ × ℝ) := by
  ext <;> simp [sign] <;> ring

/-- Uniqueness for a single scalar evaluation. In particular one may use
a measurable event without specifying values on nonmeasurable subsets. -/
theorem signed_at (E : Set Ω) (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hx : ∀ b, L (1,sign b,0) = (D.X.state b).real E)
    (hz : ∀ b, L (1,0,sign b) = (D.Z.state b).real E)
    (r : ℝ × ℝ × ℝ) : L r = D.signed r E := by
  obtain ⟨a,x,z⟩ := r
  rw [expansion a x z]
  simp only [map_add, map_sub, map_smul, hx, hz, D.signed_x, D.signed_z,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply]

/-- Any linear assignment agreeing on the four inputs has the same event
values. The signed extension is not an extra hypothesis on the model. -/
theorem signed_unique (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] (Set Ω → ℝ))
    (hx : ∀ b, L (1,sign b,0) = (D.X.state b).real)
    (hz : ∀ b, L (1,0,sign b) = (D.Z.state b).real) :
    L = D.signed := by
  apply LinearMap.ext
  rintro ⟨a,x,z⟩
  rw [expansion a x z]
  simp only [map_add, map_sub, map_smul, hx, hz, D.signed_x, D.signed_z]

/-- Joint masses of the signed extension at arbitrary trace and moments. -/
theorem signed_cell (a x z : ℝ) (u v : Bool) :
    D.signed (a,x,z) (D.cell u v) = (a + sign u * x + sign v * z) / 4 := by
  rw [D.signed_apply, D.class_mass, D.x_mass, D.x_mass, D.z_mass, D.z_mass]
  cases u <;> cases v <;> simp [sign] <;> ring

/-- The manuscript's R(p) qubit signed law. -/
noncomputable def R (p l : ℝ) : Set Ω → ℝ :=
  D.signed (1, Profiles.t p l, Profiles.t p l)

theorem forced_sign_law (p l : ℝ) (u v : Bool) :
    D.R p l (D.cell u v) = Profiles.g p l (sign u) (sign v) := by
  rw [R, D.signed_cell, Profiles.g]
  ring

/-- Equation (9), on the measurable joint-minus event of a model. -/
theorem minus_minus (p l : ℝ) : D.R p l D.bad = (l-p) / 16 := by
  rw [bad, D.forced_sign_law]
  exact Profiles.minus_minus p l

/-- The decoder is a quarter of the qubit law plus three quarters sink. -/
theorem decoder_bad (p l : ℝ) :
    (1/4) * D.R p l D.bad + (1-1/4) * D.sink.real D.bad =
      (1/4) * Profiles.g p l (-1) (-1) := by
  rw [D.sink_bad, mul_zero, add_zero, bad, D.forced_sign_law]
  rfl

/-- The decoder evaluation for any linear scalar assignment on the
qubit span agreeing with the four measured input laws at the event. -/
theorem decoder_forced (p l : ℝ) (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hx : ∀ b, L (1,sign b,0) = (D.X.state b).real D.bad)
    (hz : ∀ b, L (1,0,sign b) = (D.Z.state b).real D.bad) :
    (1/4) * L (1, Profiles.t p l, Profiles.t p l) + (1-1/4) * D.sink.real D.bad =
      (1/4) * Profiles.g p l (-1) (-1) := by
  rw [D.signed_at D.bad L hx hz]
  exact D.decoder_bad p l

/-- Equation (10) tested on the joint-minus event, for any survival factor.
The word propagation yielding such a factor is a separate step. -/
theorem mixture_bad (p l a : ℝ) :
    a * D.R p l D.bad + (1-a) * D.sink.real D.bad = a * ((l-p)/16) := by
  rw [D.minus_minus, D.sink_bad, mul_zero, add_zero]

theorem obstruction (p l a : ℝ) (ha : 0 < a)
    (h : 0 ≤ a * D.R p l D.bad + (1-a) * D.sink.real D.bad) : p ≤ l := by
  rw [D.mixture_bad, ← Profiles.minus_minus] at h
  exact (Profiles.survival ha).mp h

/-- The product of the two actual minus responses, including at labels
outside the support of the four qubit inputs. -/
def product (s : Ω) : ℝ := D.X.response false s * D.Z.response false s

theorem measurable_product : Measurable D.product :=
  (D.X.meas false).mul (D.Z.meas false)

theorem product_bounds (s : Ω) : 0 ≤ D.product s ∧ D.product s ≤ 1 :=
  ⟨mul_nonneg (D.X.nonneg false s) (D.Z.nonneg false s),
    (mul_le_of_le_one_right (D.X.nonneg false s) (D.Z.le_one false s)).trans
      (D.X.le_one false s)⟩

/-- Section 4 uses the bounded product, not the joint event on arbitrary
hidden laws. The two tests agree almost everywhere under the common sum. -/
theorem ae_product : D.product =ᵐ[D.X.total] D.bad.indicator (1 : Ω → ℝ) := by
  have hz := D.Z.ae_indicator false
  rw [← D.midpoint] at hz
  filter_upwards [D.X.ae_indicator false, hz] with s hs ht
  rw [product, hs, ht]
  by_cases hx : s ∈ D.X.region false <;> by_cases hy : s ∈ D.Z.region false <;>
    simp [Set.indicator, bad, cell, hx, hy]

theorem product_x (b : Bool) :
    (∫ s, D.product s ∂(D.X.state b)) = (D.X.state b).real D.bad := by
  have h := D.ae_product
  rw [D.X.total_eq b] at h
  exact (integral_congr_ae (ae_add_measure_iff.mp h).1).trans
    (integral_indicator_one D.measurable_bad)

theorem product_z (b : Bool) :
    (∫ s, D.product s ∂(D.Z.state b)) = (D.Z.state b).real D.bad := by
  have h := D.ae_product
  rw [D.midpoint, D.Z.total_eq b] at h
  exact (integral_congr_ae (ae_add_measure_iff.mp h).1).trans
    (integral_indicator_one D.measurable_bad)

theorem product_sink : (∫ s, D.product s ∂D.sink) = 0 := by
  have := D.sink_prob
  have h := (integral_eq_zero_iff_of_nonneg (D.X.nonneg false)
    (D.X.integrable_response false D.sink)).mp D.sink_zero
  have hp : D.product =ᵐ[D.sink] (0 : Ω → ℝ) := by
    filter_upwards [h] with s hs
    rw [product, hs, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hp]
  simp

/-- Any linear expectation of the product extending the four observed
input laws yields the same value on the signed qubit component. -/
theorem product_forced (p l : ℝ) (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hx : ∀ b, L (1,sign b,0) = ∫ s, D.product s ∂(D.X.state b))
    (hz : ∀ b, L (1,0,sign b) = ∫ s, D.product s ∂(D.Z.state b)) :
    L (1, Profiles.t p l, Profiles.t p l) = Profiles.g p l (-1) (-1) := by
  rw [D.signed_at D.bad L (fun b => (hx b).trans (D.product_x b))
    (fun b => (hz b).trans (D.product_z b)), Profiles.minus_minus]
  exact D.minus_minus p l

/-- Without assuming any signs for an extrapolated law, a probability
measure realizing the signed mixture on all measurable events forces p ≤ l. -/
theorem obstruction_of_law (p l a : ℝ) (ha : 0 < a) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (h : ∀ E, MeasurableSet E →
      μ.real E = a * D.R p l E + (1-a) * D.sink.real E) : p ≤ l := by
  apply D.obstruction p l a ha
  rw [← h D.bad D.measurable_bad]
  exact measureReal_nonneg

#print axioms Axis.ae_perfect
#print axioms Axis.ae_indicator
#print axioms Axis.restrict_total
#print axioms sign_partition
#print axioms class_mass
#print axioms x_mass
#print axioms z_mass
#print axioms measurable_bad
#print axioms sink_bad
#print axioms signed_additive
#print axioms signed_x
#print axioms signed_z
#print axioms signed_at
#print axioms signed_unique
#print axioms signed_cell
#print axioms forced_sign_law
#print axioms minus_minus
#print axioms decoder_bad
#print axioms decoder_forced
#print axioms mixture_bad
#print axioms obstruction
#print axioms ae_product
#print axioms product_sink
#print axioms product_forced
#print axioms obstruction_of_law

end Experiment

end OC22.Forced

