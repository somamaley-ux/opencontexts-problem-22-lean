import OC22.Profiles
import OC22.Core
import OC22.Tree
import OC22.Register
import OC22.Measurable
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory
open Profiles

namespace OC22.Conditional

/-!
# Conditional defect of one missing decoder equation

Theorem 5 uses the supremum of the acceptance probabilities P w. There
is no assumption that a maximizing word exists.

* exact_endpoints and conditional_minimum give the scalar optimization.
* register_minimum proves the exact event-distance minimum for a linear
  countable register, with an explicit optimizer. The hypotheses are the
  machine laws and isolation of the added rejecting state.
* PartialModel.lower_bound starts from the measurable background equations,
  two matched decoder readouts and the independent target laws. It derives
  the bound with event total variation by Hahn decomposition. The earlier
  product_bound and kernel_minimum give a second route using Jordan parts.
* measurable_minimum transfers the result to any set of achievable errors
  with the stated implementation and extraction maps.
* Amplification proves the trial calculation. register_gap makes the
  remaining automaton encoding obligation explicit.

No equivalence of two full syntactic presentations of a physical model,
construction of the delimiter matrices, or undecidability reduction is
assumed silently. The file does not formalize those external steps.
-/

variable {W : Type*} {P : W → ℝ} {q l d : ℝ}

noncomputable def excess (P : W → ℝ) (l : ℝ) :=
  max ((⨆ w, P w) - l) 0

noncomputable def optimum (P : W → ℝ) (q l : ℝ) :=
  q*l / (8*(1-l)) * excess P l

/-- A scalar relaxation. h is the discrepancy tested against the product
of the two minus responses. -/
def Envelope (P : W → ℝ) (q l d : ℝ) : Prop :=
  ∃ h : ℝ, 2*|h| ≤ d ∧ ∀ w, 0 ≤ q * g (P w) l (-1) (-1) - (1-l)*h/l

section Measures

variable {Ω : Type*} [MeasurableSpace Ω] {x z : Ω → ℝ}

private theorem bounded_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (mx : Measurable x) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : Integrable x μ := by
  apply (integrable_const (1 : ℝ)).mono' mx.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
    exact (hx i).2

/-- Product bounds integrated against any finite positive measure.
Here x and z are probabilities and need not be sharp responses. -/
theorem integral_bounds (μ : Measure Ω) [IsFiniteMeasure μ]
    (mx : Measurable x) (mz : Measurable z)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    0 ≤ (∫ i, x i * z i ∂μ) ∧
    2 * (∫ i, x i * z i ∂μ) ≤ (∫ i, x i ∂μ) + (∫ i, z i ∂μ) ∧
    (∫ i, x i ∂μ) + (∫ i, z i ∂μ) ≤ μ.real Set.univ + (∫ i, x i * z i ∂μ) := by
  have ix := bounded_integrable μ mx hx
  have iz := bounded_integrable μ mz hz
  have ux (i : Ω) : x i * z i ≤ x i :=
    mul_le_of_le_one_right (hx i).1 (hz i).2
  have uz (i : Ω) : x i * z i ≤ z i :=
    mul_le_of_le_one_left (hz i).1 (hx i).2
  have ixz : Integrable (fun i => x i * z i) μ :=
    bounded_integrable μ (mx.mul mz)
      (fun i => ⟨mul_nonneg (hx i).1 (hz i).1, (ux i).trans (hx i).2⟩)
  refine ⟨integral_nonneg (fun i => mul_nonneg (hx i).1 (hz i).1), ?_, ?_⟩
  · linarith only [integral_mono ixz ix ux, integral_mono ixz iz uz]
  · have hle : (fun i => x i + z i) ≤ (fun i => 1 + x i * z i) := by
      intro i
      change x i + z i ≤ 1 + x i * z i
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hx i).2) (sub_nonneg.mpr (hz i).2)]
    have h := integral_mono (ix.add iz) ((integrable_const (1 : ℝ)).add ixz) hle
    simp only [Pi.add_apply, integral_add ix iz,
      integral_add (integrable_const (1 : ℝ)) ixz, integral_const, smul_eq_mul, mul_one] at h
    exact h

/-- H is represented by μ − ν. For Jordan parts of a zero-mass H, d is
the event total variation distance. Matching the two minus marginals gives
a factor two beyond the bound for a general [0,1]-valued test. -/
theorem product_bound (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (mμ : μ.real Set.univ = d) (mν : ν.real Set.univ = d)
    (mx : Measurable x) (mz : Measurable z)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (ex : (∫ i, x i ∂μ) = ∫ i, x i ∂ν) (ez : (∫ i, z i ∂μ) = ∫ i, z i ∂ν) :
    2 * |(∫ i, x i * z i ∂μ) - (∫ i, x i * z i ∂ν)| ≤ d := by
  obtain ⟨a,b,c⟩ := integral_bounds μ mx mz hx hz
  obtain ⟨a',b',c'⟩ := integral_bounds ν mx mz hx hz
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 2), abs_le]
  constructor <;> linarith

/-- Lower bridge. μ,ν are the Jordan parts at the isolated rejecting input,
J w is the discrepancy on the ordinary register distribution after w.
The diluted background actions give 'dilution'. The positive word output
law and its tested expansion are inputs. The strict survival factor is
allowed to depend on the word with no uniform lower bound. -/
theorem envelope_of_word_laws (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (mμ : μ.real Set.univ = d) (mν : ν.real Set.univ = d)
    (mx : Measurable x) (mz : Measurable z)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (ex : (∫ i, x i ∂μ) = ∫ i, x i ∂ν) (ez : (∫ i, z i ∂μ) = ∫ i, z i ∂ν)
    (hl : 0 < l) (J survival : W → ℝ) (law : W → Measure Ω)
    (pos : ∀ w, 0 < survival w)
    (dilution : ∀ w, (1-l)*((∫ i, x i * z i ∂μ) - (∫ i, x i * z i ∂ν)) + l * J w = 0)
    (word : ∀ w, (∫ i, x i * z i ∂law w) =
      survival w * (q * g (P w) l (-1) (-1) + J w)) :
    Envelope P q l d := by
  refine ⟨_, product_bound μ ν mμ mν mx mz hx hz ex ez, fun w => ?_⟩
  have h : 0 ≤ (∫ i, x i * z i ∂law w) :=
    integral_nonneg (fun i => mul_nonneg (hx i).1 (hz i).1)
  rw [word] at h
  have hJ : (1-l)*((∫ i, x i * z i ∂μ) - (∫ i, x i * z i ∂ν))/l = -J w := by
    apply (div_eq_iff hl.ne').2
    linarith [dilution w]
  rw [hJ, sub_neg_eq_add]
  exact nonneg_of_mul_nonneg_right h (pos w)

end Measures

section Optimization

variable [Nonempty W]

theorem excess_bounds (hP : ∀ w, P w ≤ 1) (hl' : l < 1) :
    0 ≤ excess P l ∧ excess P l ≤ 1-l ∧ ∀ w, P w - l ≤ excess P l := by
  have bdd : BddAbove (Set.range P) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hP w
  refine ⟨le_max_right _ _, max_le (sub_le_sub_right (ciSup_le hP) l)
    (sub_nonneg.mpr hl'.le), fun w => ?_⟩
  exact (sub_le_sub_right (le_ciSup bdd w) l).trans (le_max_left _ _)

/-- Every member of the scalar relaxation satisfies the sharp lower bound. -/
theorem lower (hq : 0 < q) (hl : 0 < l) (hl' : l < 1)
    (hd : Envelope P q l d) : optimum P q l ≤ d := by
  obtain ⟨h, hb, hw⟩ := hd
  have hd0 : 0 ≤ d := (mul_nonneg (by norm_num) (abs_nonneg h)).trans hb
  have c : 0 < 8 * (1-l) := by linarith
  have k := mul_pos hq hl
  have bd : -2*h ≤ d := by linarith [neg_le_abs h]
  have hs : (⨆ w, P w) ≤ l + 8*(1-l)*d/(q*l) := by
    apply ciSup_le
    intro w
    have s := hw w
    rw [minus_minus] at s
    have t := mul_nonneg hl.le s
    have u := mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr hl'.le)
    have v := div_mul_cancel₀ ((1-l)*h) hl.ne'
    rw [← sub_le_iff_le_add', le_div_iff₀ k]
    linarith only [t, u, v]
  have ha : excess P l ≤ 8*(1-l)*d/(q*l) :=
    max_le (by linarith) (div_nonneg (mul_nonneg c.le hd0) k.le)
  unfold optimum
  rw [div_mul_eq_mul_div, div_le_iff₀ c]
  linarith only [(le_div_iff₀ k).mp ha]

end Optimization

/-- Correction as a function of the isolated state's mass z. -/
noncomputable def shift (a l z : ℝ) := a/16 * (1-z/(1-l))

/-- Total variation on the four decoder signs. The residual sink atom
has equal mass on the two sides. -/
noncomputable def cost (q l : ℝ) (δ : ℝ → ℝ) : ℝ :=
  let diff := fun u v => |q * corrected 0 l (δ 1) u v - q * g 0 l u v|
  (diff 1 1 + diff 1 (-1) + diff (-1) 1 + diff (-1) (-1))/2

/-- An admissible correction is affine, preserves both readouts and mass,
and leaves each named diluted decoder action unchanged. The three domains
below cover the initial orbit, all nonzero basis states and the isolated
state, including their letter successors. -/
structure Admissible (P : W → ℝ) (l : ℝ) (δ : ℝ → ℝ) : Prop where
  affine : ∀ c u v, δ (c*u + (1-c)*v) = c*δ u + (1-c)*δ v
  bounded : ∀ z, 0 ≤ z → z ≤ 1 → |δ z| ≤ 1/16
  moments : ∀ p z, mass (corrected p l (δ z)) = 1 ∧
    first (corrected p l (δ z)) = t p l ∧ second (corrected p l (δ z)) = t p l
  cancellation : δ (1-l) = 0
  orbit : ∀ w, nonnegative (corrected (P w) l (δ 0))
  diluted : ∀ p, 0 ≤ p → p ≤ l → nonnegative (corrected p l (δ (1-l)))
  isolated : nonnegative (corrected 0 l (δ 1))

theorem cost_eq (hq : 0 < q) (δ : ℝ → ℝ) :
    cost q l δ = 2*q*|δ 1| := by
  have diff (u v : ℝ) :
      q * corrected 0 l (δ 1) u v - q * g 0 l u v = q * (u*v*δ 1) := by
    unfold corrected
    ring
  unfold cost
  dsimp only
  simp only [diff, one_mul, mul_one, neg_mul, neg_neg, abs_mul,
    abs_neg, abs_of_pos hq]
  ring

variable {a z p : ℝ}

theorem shift_range (hl : 0 < l) (hl' : l < 1) (ha : 0 ≤ a) (ha' : a ≤ 1-l)
    (hz : 0 ≤ z) (hz' : z ≤ 1) : -l/16 ≤ shift a l z ∧ shift a l z ≤ (1-l)/16 := by
  have b : 0 < 1-l := sub_pos.mpr hl'
  have h : shift a l z * (1-l) = a * (1-l-z) / 16 := by
    unfold shift
    field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ b).mp
    rw [h]
    linarith only [mul_nonneg ha (sub_nonneg.mpr hz'),
      mul_le_mul_of_nonneg_left ha' hl.le]
  · apply (mul_le_mul_iff_left₀ b).mp
    rw [h]
    linarith only [mul_nonneg ha hz, mul_le_mul_of_nonneg_right ha' b.le]

private theorem profile_nonnegative (hl : 0 < l) (hl' : l < 1)
    (hp : 0 ≤ p) (h₁ : -l/16 ≤ z) (h₂ : z ≤ (1-l)/16)
    (h₃ : p-l ≤ 16*z) : nonnegative (corrected p l z) := by
  unfold nonnegative corrected g t
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The correction works even when the supremum is not reached. -/
theorem admissible_shift [Nonempty W] (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1)
    (hl : 0 < l) (hl' : l < 1) :
    Admissible P l (shift (excess P l) l) := by
  obtain ⟨ha,ha',hw⟩ := excess_bounds (fun w => (hP w).2) hl'
  have zero : shift (excess P l) l (1-l) = 0 := by
    unfold shift
    rw [div_self (sub_pos.mpr hl').ne']
    ring
  refine ⟨?_, ?_, ?_, zero, ?_, ?_, ?_⟩
  · intro c u v
    unfold shift
    ring
  · intro y hy hy'
    obtain ⟨r,s⟩ := shift_range hl hl' ha ha' hy hy'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro p z
    obtain ⟨m,f,s,_⟩ := corrected_moments p l (shift (excess P l) l z)
    exact ⟨m,f,s⟩
  · intro w
    obtain ⟨r,s⟩ := shift_range hl hl' ha ha' (le_refl 0) zero_le_one
    apply profile_nonnegative hl hl' (hP w).1 r s
    unfold shift
    rw [zero_div]
    linarith [hw w]
  · intro p hp hp'
    rw [zero]
    apply profile_nonnegative hl hl' hp <;> linarith
  · obtain ⟨r,s⟩ := shift_range hl hl' ha ha' zero_le_one (le_refl 1)
    exact profile_nonnegative hl hl' (le_refl 0) r s (by linarith)

theorem isolated_shift (hl' : l < 1) :
    shift a l 1 = -(a*l) / (16*(1-l)) := by
  unfold shift
  have h := sub_pos.mpr hl'
  field_simp
  ring

theorem cost_shift (hq : 0 < q) (hl : 0 < l) (hl' : l < 1) :
    cost q l (shift (excess P l) l) = optimum P q l := by
  rw [cost_eq hq, isolated_shift hl']
  have ha : 0 ≤ excess P l := le_max_right _ _
  have b : 0 < 1-l := sub_pos.mpr hl'
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg ha hl.le)) (by positivity))]
  unfold optimum
  field_simp
  ring

/-- Every admissible correction generates a feasible scalar point.
This uses the affine cancellation at the diluted basis and the minus-minus
weight of each actual word. -/
theorem envelope_of_correction (hq : 0 < q) (hl : 0 < l)
    {δ : ℝ → ℝ} (valid : Admissible P l δ) : Envelope P q l (cost q l δ) := by
  refine ⟨q * δ 1, ?_, fun w => ?_⟩
  · rw [cost_eq hq, abs_mul, abs_of_pos hq, mul_assoc]
  · have eq := valid.affine (1-l) 1 0
    rw [mul_one, mul_zero, add_zero, valid.cancellation, sub_sub_cancel] at eq
    have hc : (1-l)*(q*δ 1)/l = -(q*δ 0) := by
      apply (div_eq_iff hl.ne').mpr
      linarith only [congrArg (fun r : ℝ => q*r) eq]
    have hv := (valid.orbit w).2.2.2
    unfold corrected at hv
    rw [hc]
    linarith only [mul_nonneg hq.le hv]

def Costs (P : W → ℝ) (q l : ℝ) : Set ℝ :=
  {d | ∃ δ, Admissible P l δ ∧ cost q l δ = d}

section Minimum

variable [Nonempty W]

/-- Exact minimum for every class between the correction construction and
the response-product relaxation. For the original model class, the first
inclusion implements the countable register and the second follows by
testing the propagated laws. Neither inclusion assumes a numerical optimum. -/
theorem conditional_minimum (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1)
    (hq : 0 < q) (hl : 0 < l) (hl' : l < 1)
    {S : Set ℝ} (construct : Costs P q l ⊆ S) (test : S ⊆ {d | Envelope P q l d}) :
    IsLeast S (optimum P q l) :=
  ⟨construct ⟨_, admissible_shift hP hl hl', cost_shift hq hl hl'⟩,
    fun _ hd => lower hq hl hl' (test hd)⟩

/-- Both scalar endpoints have the same attained value, without either
kernel bridge as a hypothesis. -/
theorem exact_endpoints (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1)
    (hq : 0 < q) (hl : 0 < l) (hl' : l < 1) :
    IsLeast (Costs P q l) (optimum P q l) ∧
    IsLeast {d | Envelope P q l d} (optimum P q l) := by
  have incl : Costs P q l ⊆ {d | Envelope P q l d} := by
    rintro _ ⟨δ, hδ, rfl⟩
    exact envelope_of_correction hq hl hδ
  exact ⟨conditional_minimum hP hq hl hl' (Set.Subset.refl _) incl,
    conditional_minimum hP hq hl hl' incl (Set.Subset.refl _)⟩

theorem conditional_infimum (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1)
    (hq : 0 < q) (hl : 0 < l) (hl' : l < 1)
    {S : Set ℝ} (construct : Costs P q l ⊆ S) (test : S ⊆ {d | Envelope P q l d}) :
    sInf S = q*l / (8*(1-l)) * max ((⨆ w, P w) - l) 0 :=
  (conditional_minimum hP hq hl hl' construct test).csInf_eq

theorem gap (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) {S : Set ℝ}
    (construct : Costs P (1/4) (1/2) ⊆ S)
    (test : S ⊆ {d | Envelope P (1/4) (1/2) d}) :
    ((∀ w, P w ≤ 1/2) → IsLeast S 0) ∧
    ((⨆ w, P w) = 1 → IsLeast S (1/64)) := by
  have h := conditional_minimum hP (by norm_num) (by norm_num) (by norm_num) construct test
  unfold optimum excess at h
  constructor
  · intro safe
    rw [max_eq_right (sub_nonpos.mpr (ciSup_le safe)), mul_zero] at h
    exact h
  · intro one
    rw [one] at h
    norm_num at h
    exact h

end Minimum

/-! ## Reduction to finite background equations

The following version removes the word-law assumption from the lower bridge.
It uses the finite register maps of OC22.Core. The isolated state is required
to be initially absent and its mass must be preserved by every letter.
These are extra hypotheses beyond the basic Machine definition.
-/

section Register

noncomputable section
open OC22.Machine

variable {A I : Type} [Fintype I] [DecidableEq I]

structure Isolation (M : Machine A I) : Prop where
  initial : M.r M.z = 0
  step : ∀ (a : A) (v : Vec I), M.B a v M.z = v M.z

def accept (M : Machine A I) (w : List A) := M.f (M.run w M.r)

theorem accept_prob (M : Machine A I) : ∀ w, 0 ≤ accept M w ∧ accept M w ≤ 1 :=
  fun w => M.valid _ (M.run_law w _ M.start)

theorem isolated_run {M : Machine A I} (iso : Isolation M) (w : List A) (v : Vec I) :
    M.run w v M.z = v M.z := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => rw [Machine.first, ih, iso.step]

variable [Fintype A]

/-- D means decoder followed by the product test. The input includes only
the listed finite letter and diluted decoder equations. E may consist of
signed measures and pos may be their usual cone. -/
structure Background (M : Machine A I) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  pos : E → Prop
  R : Vec I →ₗ[ℝ] E
  K : A → E →ₗ[ℝ] E
  D : E →ₗ[ℝ] ℝ
  S : E
  init : pos (R M.r)
  preserve : ∀ a x, pos x → pos (K a x)
  detect : ∀ x, pos x → 0 ≤ D x
  sink : ∀ a, K a S = S
  dark : D S = 0
  letter : ∀ a i, K a (R (M.seed i)) =
    rate A • R (M.B a (M.seed i)) + (1-rate A) • S
  decode : ∀ i, i ≠ M.z → D (R (M.seed i)) = M.target (M.seed i)

namespace Background

variable {M : Machine A I} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Background M E)

def mismatch := T.D (T.R (unitVec M.z)) - M.target (unitVec M.z)

def read : List A → E →ₗ[ℝ] ℝ
  | [] => T.D
  | a :: w => (read w).comp (T.K a)

theorem sink_zero (w : List A) : T.read w T.S = 0 := by
  induction w with
  | nil => exact T.dark
  | cons a w ih => rw [read, LinearMap.comp_apply, T.sink, ih]

theorem read_nonneg (w : List A) (x : E) (h : T.pos x) : 0 ≤ T.read w x := by
  induction w generalizing x with
  | nil => exact T.detect x h
  | cons a w ih => exact ih _ (T.preserve a _ h)

/-- No decoder equation is used here. -/
theorem propagate (w : List A) :
    (T.read w).comp T.R =
      (rate A)^w.length • ((T.D.comp T.R).comp (M.run w)) := by
  induction w with
  | nil => ext; simp [read]
  | cons a w ih =>
    apply M.seed_ext
    intro i
    have hv := DFunLike.congr_fun ih (M.B a (M.seed i))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at hv
    rw [LinearMap.comp_apply, read, LinearMap.comp_apply, T.letter, map_add,
      map_smul, map_smul, T.sink_zero, hv, LinearMap.smul_apply, LinearMap.comp_apply,
      Machine.first, List.length_cons, pow_succ]
    simp only [smul_eq_mul, LinearMap.comp_apply]
    ring

/-- The missing basis equation leaves exactly one discrepancy functional. -/
theorem one_direction :
    T.D.comp T.R - M.target =
    (T.mismatch/M.l) • ((LinearMap.proj M.z : Vec I →ₗ[ℝ] ℝ) - (1-M.l) • weight I) := by
  apply M.seed_ext
  intro i
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.smul_apply,
    (M.seed_law i).2, smul_eq_mul, smul_eq_mul, mul_one]
  by_cases hi : i = M.z
  · subst i
    rw [M.seed_dead]
    have hv : unitVec M.z M.z = 1 := by simp [unitVec]
    rw [hv, sub_sub_cancel, div_mul_cancel₀ _ M.lo.ne']
    rfl
  · rw [T.decode i hi, sub_self]
    have hv : M.seed i M.z = 1-M.l := by
      simp [Machine.seed, unitVec, Ne.symm hi]
    rw [hv, sub_self, mul_zero]

/-- Lower estimate from the named actions. The moment inequality hh can
be discharged with product_bound for the two Jordan parts. -/
theorem test [Nonempty A] (iso : Isolation M) (hh : 2*|T.mismatch| ≤ d) :
    Envelope (accept M) (1/4) M.l d := by
  refine ⟨T.mismatch, hh, ?_⟩
  intro w
  have hr := T.read_nonneg w _ T.init
  change 0 ≤ ((T.read w).comp T.R) M.r at hr
  rw [T.propagate, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul] at hr
  have hd := nonneg_of_mul_nonneg_right hr (pow_pos rate_pos _)
  have hw := M.run_law w _ M.start
  have he := DFunLike.congr_fun T.one_direction (M.run w M.r)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, LinearMap.smul_apply, hw.2, isolated_run iso, iso.initial,
    smul_eq_mul, smul_eq_mul, M.target_law hw] at he
  unfold accept
  rw [mul_div_assoc (1-M.l) T.mismatch M.l]
  linarith only [hd, he]

end Background

end
end Register

/-! ## Explicit corrected countable register

We instantiate the register lemmas of OC22.Tree with corrected sign leaves.
Only the mass of the isolated state enters the correction. The formulas
also cover the letter images of each named register preparation.
-/
section Construction

noncomputable section
variable {A I : Type} [Fintype I] [DecidableEq I]
variable (M : Machine A I) (δ : ℝ → ℝ)

def sign (b : Bool) : ℝ := if b then 1 else -1

def leaf (v : Vec I) (w : List A) : Leaf I → ℝ
  | .inl r => corrected (M.f (M.run w v)) M.l (δ (v M.z)) (sign r.1) (sign r.2)
  | .inr i => M.run w v i

theorem sign_sum (v : Vec I) (w : List A) :
    ∑ r : Tree.Signs, leaf M δ v w (.inl r) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, leaf, sign, ite_true, Bool.false_eq_true, ite_false]
  have h := (corrected_moments (M.f (M.run w v)) M.l (δ (v M.z))).1
  unfold mass at h
  linarith only [h]

theorem leaf_mass {v : Vec I} (hv : Law v) (w : List A) :
    ∑ i, leaf M δ v w i = 2 := by
  unfold Leaf
  rw [Fintype.sum_sum_type]
  have hs := sign_sum M δ v w
  have hi : ∑ i : I, leaf M δ v w (.inr i) = 1 := by
    simp only [leaf, ← weight_apply, (M.run_law w v hv).2]
  unfold Tree.Signs at hs
  linarith only [hs,hi]

/-- Named register inputs and their successors. -/
inductive Named : Vec I → Prop
  | initial : Named M.r
  | basis (i : I) : Named (M.seed i)
  | next {v : Vec I} (hv : Named v) (a : A) : Named (M.B a v)

variable {M δ} {v : Vec I}

theorem Named.law (hv : Named M v) : Law v := by
  induction hv with
  | initial => exact M.start
  | basis i => exact M.seed_law i
  | next _ a ih => exact M.prob a _ ih

theorem leaf_cons (iso : Isolation M) (a : A) :
    (fun w => leaf M δ v (a::w)) = leaf M δ (M.B a v) := by
  funext w i
  cases i <;> simp [leaf, Machine.first, iso.step]

theorem leaf_nonneg (iso : Isolation M) (hδ : Admissible (accept M) M.l δ)
    (hv : Named M v) : ∀ w i, 0 ≤ leaf M δ v w i := by
  have h : ∀ w, nonnegative (corrected (M.f (M.run w v)) M.l (δ (v M.z))) := by
    induction hv with
    | initial =>
      intro w
      rw [iso.initial]
      exact hδ.orbit w
    | basis i =>
      intro w
      by_cases hi : i = M.z
      · subst i
        rw [M.seed_dead, M.run_dead, M.reject]
        simpa [unitVec] using hδ.isolated
      · have hz : M.seed i M.z = 1-M.l := by
          simp [Machine.seed, unitVec, Ne.symm hi]
        rw [hz]
        exact hδ.diluted _ (M.valid _ (M.run_law w _ (M.seed_law i))).1 (M.seed_safe i w)
    | next hv a ih =>
      intro w
      rw [iso.step]
      exact ih (a::w)
  rintro w (⟨u,v'⟩|i)
  · specialize h w
    cases u <;> cases v'
    · exact h.2.2.2
    · exact h.2.2.1
    · exact h.2.1
    · exact h.1
  · exact (M.run_law w v hv.law).1 i

/-- Real affine combinations on normalized inputs preserve every leaf.
The weights then extend linearly by homogenizing the trace. -/
theorem leaf_affine (hδ : Admissible (accept M) M.l δ)
    (u v : Vec I) (b : ℝ) (w : List A) (i : Leaf I) :
    leaf M δ (b • u + (1-b) • v) w i =
      b * leaf M δ u w i + (1-b) * leaf M δ v w i := by
  cases i <;> simp only [leaf, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rw [hδ.affine]
    unfold corrected g t
    ring

variable [Fintype A] [Nonempty A]

theorem register_normalized (iso : Isolation M) (hδ : Admissible (accept M) M.l δ)
    (hv : Named M v) : HasSum (Tree.mass (leaf M δ v)) 1 :=
  tree_normalized _ (leaf_nonneg iso hδ hv) (leaf_mass M δ hv.law)

/-- The term (1−ε) is retained at the sink. -/
theorem corrected_letter (iso : Isolation M) (hδ : Admissible (accept M) M.l δ)
    (hv : Named M v) (a : A) (reset : Tree.Register A I → ℝ) (y : Tree.Site A I) :
    HasSum (fun x => Tree.regLaw (Tree.mass (leaf M δ v)) x *
      Tree.channel (Tree.letterBody a) reset x y)
      (Machine.rate A * Tree.regLaw (Tree.mass (leaf M δ (M.B a v))) y +
      (1 - Machine.rate A) * Tree.bypass Tree.sink y) := by
  have h := Tree.letter_action a (leaf M δ v) (leaf_nonneg iso hδ hv)
    (leaf_mass M δ hv.law) reset y
  rw [leaf_cons iso a] at h
  exact h

theorem corrected_decoder (iso : Isolation M) (hδ : Admissible (accept M) M.l δ)
    (hv : Named M v) (reset : Tree.Register A I → ℝ) (y : Tree.Site A I) :
    HasSum (fun x => Tree.regLaw (Tree.mass (leaf M δ v)) x *
      Tree.channel Tree.decoderBody reset x y)
      ((1/4 : ℝ) * Tree.signLaw
        (fun r => corrected (M.f v) M.l (δ (v M.z)) (sign r.1) (sign r.2)) y +
       (1-1/4 : ℝ) * Tree.bypass Tree.sink y) :=
  Tree.decoder_action _ (leaf_nonneg iso hδ hv) (leaf_mass M δ hv.law)
    (sign_sum M δ v []) reset y

omit [Fintype A] [Nonempty A] in
theorem unchanged_decoder (hδ : Admissible (accept M) M.l δ)
    (i : I) (hi : i ≠ M.z) (r : Tree.Signs) :
    leaf M δ (M.seed i) [] (.inl r) = g (M.f (M.seed i)) M.l (sign r.1) (sign r.2) := by
  have hz : M.seed i M.z = 1-M.l := by
    simp [Machine.seed, unitVec, Ne.symm hi]
  simp [leaf, hz, hδ.cancellation, corrected]

theorem corrected_readout (iso : Isolation M) (hδ : Admissible (accept M) M.l δ)
    (hv : Named M v) (axis : Bool) (e : Tree.Event I) :
    HasSum (fun x => Tree.regLaw (Tree.mass (leaf M δ v)) x * Tree.response axis x e)
      (Sum.elim (fun i => (1/4 : ℝ) * v i +
       (1-1/4) / (Fintype.card I : ℝ)) (fun _ => 0) e) :=
  Tree.response_register axis _ (leaf_nonneg iso hδ hv) (leaf_mass M δ hv.law)
    (sign_sum M δ v []) e

end
end Construction

/-! ## A minimum on linear countable registers

This interval of models has no hypothesis on a maximizing word. For the
register endpoint we compute the event total variation on the decoder
signs directly. The signed difference vanishes on the remaining sites.
-/
section RegisterEndpoint
noncomputable section
open OC22.Machine

variable {A I : Type} [Fintype I] [DecidableEq I] [Fintype A]

/-- A countable linear register with all letter, index and diluted decoder
equations. The one permitted decoder residual is a parity correction.
This has zero mass and vanishes under each of the two terminal tests. -/
structure Adjusted (M : Machine A I) where
  R : Vec I →ₗ[ℝ] (Tape A I → ℝ)
  bias : Vec I →ₗ[ℝ] ℝ
  valid : ∀ v, Named M v → (∀ x, 0 ≤ R v x) ∧ HasSum (R v) 1
  index : ∀ i v, R v ([], .inr i) = 1/4 * v i
  letter : ∀ a i w y, R (M.seed i) (a::w,y) = rate A * R (M.B a (M.seed i)) (w,y)
  decoder : ∀ v b, R v ([], .inl b) = 1/4 * M.signRow b v + sgn b.1 * sgn b.2 * bias v
  cancel : ∀ i, i ≠ M.z → bias (M.seed i) = 0

namespace Adjusted
variable {M : Machine A I} (U : Adjusted M)

def amount := U.bias (unitVec M.z)

def discrepancy (b : Tree.Signs) :=
  U.R (unitVec M.z) ([], .inl b) - 1/4 * M.signRow b (unitVec M.z)

theorem difference (b : Tree.Signs) :
    U.discrepancy b = sgn b.1 * sgn b.2 * U.amount := by
  rw [discrepancy, U.decoder, amount]
  ring

/-- The mass and each of the two one-coordinate marginals agree. -/
theorem marginal (v : Vec I) (axis outcome : Bool) :
    (∑ b : Tree.Signs, if Tree.signAt axis b = outcome then U.R v ([], .inl b) else 0) =
    ∑ b : Tree.Signs, if Tree.signAt axis b = outcome then 1/4 * M.signRow b v else 0 := by
  cases axis <;> cases outcome <;> simp [Tree.Signs, Fintype.sum_prod_type,
    Tree.signAt, U.decoder, sgn] <;> ring

def distances : Set ℝ :=
  {r | ∃ event : Tree.Signs → Bool,
    r = |∑ b : Tree.Signs, if event b then U.discrepancy b else 0|}

def distance := sSup U.distances

/-- Both matching signs form an extremal event. -/
theorem distance_formula : U.distance = 2*|U.amount| := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun b => b.1 == b.2, ?_⟩
    simp [Tree.Signs, Fintype.sum_prod_type, U.difference, sgn,
      ← two_mul, abs_mul]
  · rintro r ⟨event,rfl⟩
    simp only [Tree.Signs, Fintype.sum_prod_type, Fintype.sum_bool, U.difference,
      sgn, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul, neg_neg]
    have ha := le_abs_self U.amount
    have hb := neg_le_abs U.amount
    have ht := abs_nonneg U.amount
    rw [abs_le]
    split_ifs <;> constructor <;> linarith only [ha,hb,ht]

def observe : Background M (Tape A I → ℝ) where
  pos x := ∀ p, 0 ≤ x p
  R := U.R
  K a := LinearMap.pi (fun p => LinearMap.proj (a :: p.1, p.2))
  D := LinearMap.proj (([], Sum.inl (false,false)) : Tape A I)
  S := 0
  init := (U.valid _ Named.initial).1
  preserve a x h p := h (a::p.1,p.2)
  detect x h := h ([], .inl (false,false))
  sink a := map_zero _
  dark := rfl
  letter a i := by
    rw [smul_zero, add_zero]
    funext p
    exact U.letter a i p.1 p.2
  decode i hi := by
    rw [LinearMap.proj_apply, U.decoder, U.cancel i hi, mul_zero, add_zero,
      ← M.decode_all, M.detect_all]

theorem discrepancy_test : U.observe.mismatch = U.amount := by
  change U.R (unitVec M.z) ([], .inl (false,false)) - M.target (unitVec M.z) = _
  rw [U.decoder, ← M.detect_all, M.decode_all]
  simp [sgn, amount]

theorem lower_bound [Nonempty A] (iso : Isolation M) :
    optimum (accept M) (1/4) M.l ≤ U.distance := by
  apply lower (by norm_num) M.lo M.hi
  apply U.observe.test iso
  rw [U.discrepancy_test, U.distance_formula]

end Adjusted

variable (M : Machine A I)

/-- Homogenized correction including the mass factor q = 1/4. -/
def biasMap (a : ℝ) : Vec I →ₗ[ℝ] ℝ :=
  (a/64) • (weight I - (1/(1-M.l)) • (LinearMap.proj M.z : Vec I →ₗ[ℝ] ℝ))

omit [Fintype A] in
theorem bias_apply {v : Vec I} (hv : Law v) (a : ℝ) :
    biasMap M a v = 1/4 * shift a M.l (v M.z) := by
  simp only [biasMap, shift, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, smul_eq_mul, hv.2]
  ring

def adjustRow (a : ℝ) : Leaf I → Vec I →ₗ[ℝ] ℝ
  | .inl b => (sgn b.1 * sgn b.2) • biasMap M a
  | .inr _ => 0

def adjustedR (a : ℝ) : Vec I →ₗ[ℝ] (Tape A I → ℝ) :=
  M.register + LinearMap.pi (fun p => (rate A ^ p.1.length) • adjustRow M a p.2)

theorem adjustedR_apply {v : Vec I} (hv : Law v) (a : ℝ) :
    adjustedR M a v = Tree.mass (leaf M (shift a M.l) v) := by
  funext p
  rcases p with ⟨w, b|i⟩
  · simp only [adjustedR, LinearMap.add_apply, Pi.add_apply, Machine.entry,
      LinearMap.pi_apply, LinearMap.smul_apply, smul_eq_mul, Machine.rows,
      LinearMap.comp_apply, M.sign_formula (M.run_law _ _ hv), adjustRow,
      bias_apply M hv, Tree.mass, leaf, corrected, Machine.rate, sign, Machine.sgn]
    ring
  · simp [adjustedR, Machine.entry, Machine.rows, adjustRow, Tree.mass, leaf, Machine.rate]

variable [Nonempty A] {M}

def optimalRegister (iso : Isolation M) : Adjusted M where
  R := adjustedR M (excess (accept M) M.l)
  bias := biasMap M (excess (accept M) M.l)
  valid v hv := by
    have h := admissible_shift (accept_prob M) M.lo M.hi
    rw [adjustedR_apply M hv.law]
    exact ⟨Tree.mass_nonneg _ (leaf_nonneg iso h hv), register_normalized iso h hv⟩
  index i v := by simp [adjustedR, adjustRow, M.index]
  letter a i w y := by
    rw [adjustedR_apply M (M.seed_law i),
      adjustedR_apply M (M.prob a _ (M.seed_law i))]
    have he := congrFun (congrFun (leaf_cons (v := M.seed i)
      (δ := shift (excess (accept M) M.l) M.l) iso a) w) y
    simp only [Tree.mass, List.length_cons, pow_succ, he, Machine.rate]
    ring
  decoder v b := by simp [adjustedR, adjustRow, M.decode_all]
  cancel i hi := by
    have hz : M.seed i M.z = 1-M.l := by
      simp [Machine.seed, unitVec, Ne.symm hi]
    rw [bias_apply M (M.seed_law i), hz,
      (admissible_shift (accept_prob M) M.lo M.hi).cancellation, mul_zero]

theorem optimal_distance (iso : Isolation M) :
    (optimalRegister iso).distance = optimum (accept M) (1/4) M.l := by
  rw [Adjusted.distance_formula, ← cost_shift (by norm_num) M.lo M.hi, cost_eq (by norm_num)]
  unfold Adjusted.amount
  simp only [optimalRegister, bias_apply M (unit_law M.z), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1/4)]
  simp [unitVec, mul_assoc]

theorem register_minimum (iso : Isolation M) :
    IsLeast (Set.range (Adjusted.distance (M := M))) (optimum (accept M) (1/4) M.l) := by
  refine ⟨⟨optimalRegister iso, optimal_distance iso⟩, ?_⟩
  rintro _ ⟨U,rfl⟩
  exact U.lower_bound iso

end
end RegisterEndpoint

/-! ## Kernel interface

A finite list of positive-map equations and a Jordan representation of
one scalar discrepancy suffice. No word inequality appears in the inputs.
-/

section Bridge

universe u v
variable {A I : Type} [Fintype I] [DecidableEq I] [Fintype A]
variable {M : Machine A I}

/-- The two measures are the positive and negative parts of the discrepancy.
Only their masses, single-coordinate expectations and product-moment
difference are needed. The functions may be genuinely stochastic. -/
def JordanTest (M : Machine A I) (d : ℝ) : Prop :=
  ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E) (T : Background M E)
    (Ω : Type v) (_ : MeasurableSpace Ω) (μ ν : Measure Ω) (x z : Ω → ℝ),
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    μ.real Set.univ = d ∧ ν.real Set.univ = d ∧
    Measurable x ∧ Measurable z ∧
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
    (∫ i, x i ∂μ) = (∫ i, x i ∂ν) ∧ (∫ i, z i ∂μ) = (∫ i, z i ∂ν) ∧
    T.mismatch = (∫ i, x i*z i ∂μ) - (∫ i, x i*z i ∂ν)

variable [Nonempty A]

theorem jordan_lower (iso : Isolation M) (h : JordanTest.{u,v} M d) :
    optimum (accept M) (1/4) M.l ≤ d := by
  obtain ⟨E, egroup, emodule, T, Ω, space, μ, ν, x, z,
    fμ, fν, mμ, mν, mx, mz, hx, hz, ex, ez, he⟩ := h
  apply lower (by norm_num) M.lo M.hi
  apply T.test iso
  rw [he]
  exact product_bound μ ν mμ mν mx mz hx hz ex ez

/-- Exact comparison for any set S of distances admitting the two specified
bridges. In the manuscript S is the set of achievable distances. Realizing
the full table from an adjusted register, and extracting the linear maps
and Jordan data from a kernel model, are interface obligations. -/
theorem kernel_minimum (iso : Isolation M) {S : Set ℝ}
    (implement : ∀ U : Adjusted M, U.distance ∈ S)
    (extract : ∀ d ∈ S, JordanTest.{u,v} M d) :
    IsLeast S ((1/4)*M.l / (8*(1-M.l)) * max ((⨆ w, accept M w) - M.l) 0) := by
  have h := implement (optimalRegister iso)
  rw [optimal_distance] at h
  exact ⟨h, fun d hd => jordan_lower iso (extract d hd)⟩

end Bridge

/-! ## Repeated-trial amplification at the level of probabilities

A trial has a nonempty finite list of blocks. A block itself may denote
the empty input word. Lists of trials refer to completed trials only.
The finite automaton implementing the delimiters is outside this module.
-/

namespace Amplification

abbrev Trial (W : Type*) := W × List W

variable {c : ℝ}

noncomputable def yes (P : W → ℝ) (b : Trial W) :=
  ((b.1 :: b.2).map P).prod / 2

noncomputable def no (c : ℝ) (b : Trial W) := c ^ (b.2.length+1) / 2

noncomputable def success (P : W → ℝ) (c : ℝ) : List (Trial W) → ℝ
  | [] => 0
  | b :: tail => yes P b + (1 - yes P b - no c b) * success P c tail

private theorem prod_bounds (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (l : List W) :
    0 ≤ (l.map P).prod ∧ (l.map P).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (hP w).1 ih.1, (mul_le_of_le_one_right (hP w).1 ih.2).trans (hP w).2⟩

theorem trial_bounds (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (hc : 0 < c) (hc' : c < 1)
    (b : Trial W) :
    0 ≤ yes P b ∧ yes P b ≤ 1/2 ∧ 0 < no c b ∧ no c b ≤ 1/2 := by
  obtain ⟨h₁,h₂⟩ := prod_bounds hP (b.1 :: b.2)
  have h₃ : c ^ (b.2.length+1) ≤ 1 := pow_le_one₀ hc.le hc'.le
  unfold yes no
  exact ⟨by linarith, by linarith, by positivity, by linarith⟩

theorem probability (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (hc : 0 < c) (hc' : c < 1) :
    ∀ l, 0 ≤ success P c l ∧ success P c l ≤ 1 := by
  intro l
  induction l with
  | nil => simp [success]
  | cons b l ih =>
    obtain ⟨a,a',b',b''⟩ := trial_bounds hP hc hc' b
    have u : 0 ≤ 1 - yes P b - no c b := by linarith
    rw [success]
    exact ⟨add_nonneg a (mul_nonneg u ih.1),
      by linarith only [mul_le_of_le_one_right u ih.2, b']⟩

theorem safe (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (hc : 0 < c) (hc' : c < 1)
    (hs : ∀ w, P w ≤ c) : ∀ l, success P c l ≤ 1/2 := by
  have bnd (l : List W) : (l.map P).prod ≤ c ^ l.length := by
    induction l with
    | nil => simp
    | cons w l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      exact mul_le_mul (hs w) ih (prod_bounds hP l).1 hc.le
  intro l
  induction l with
  | nil => norm_num [success]
  | cons b l ih =>
    obtain ⟨a,a',b',b''⟩ := trial_bounds hP hc hc' b
    have u : 0 ≤ 1 - yes P b - no c b := by linarith
    have v : yes P b ≤ no c b := div_le_div_of_nonneg_right
      (bnd (b.1::b.2)) (by norm_num)
    rw [success]
    linarith only [mul_le_mul_of_nonneg_left ih u, v]

/-- The trial recursion summed without dividing by a possible zero. -/
theorem repeated (P : W → ℝ) (c : ℝ) (b : Trial W) (t : ℕ) :
    (yes P b + no c b) * success P c (List.replicate t b) =
      yes P b * (1-(1-yes P b-no c b)^t) := by
  induction t with
  | zero => simp [success]
  | succ t ih =>
    rw [List.replicate_succ, success, pow_succ]
    linarith only [congrArg (fun x => (1-yes P b-no c b)*x) ih]

/-- An accepting block gives trials arbitrarily close to success one. -/
theorem amplified (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (hc : 0 < c) (hc' : c < 1)
    (hw : ∃ w, c < P w) : (⨆ l, success P c l) = 1 := by
  have prob := probability hP hc hc'
  have bdd : BddAbove (Set.range (success P c)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨l,rfl⟩
    exact (prob l).2
  refine le_antisymm (ciSup_le (fun l => (prob l).2)) ?_
  by_contra! h
  obtain ⟨w,hw⟩ := hw
  have hp := hc.trans hw
  let η := (1 - (⨆ l, success P c l)) / 2
  have he : 0 < η := by unfold η; linarith
  have hratio : c / P w < 1 := (div_lt_one hp).2 hw
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he hratio
  let b : Trial W := (w, List.replicate n w)
  have hyes : yes P b = (P w)^(n+1) / 2 := by
    simp [yes,b,List.prod_replicate,pow_succ']
  have hno : no c b = c^(n+1)/2 := by simp [no,b]
  have hpos : 0 < yes P b := by rw [hyes]; positivity
  let r := (c/P w)^(n+1)
  have hr : r < η := by
    unfold r
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hratio.le) hn
  have hr' : no c b = r * yes P b := by
    rw [hno,hyes]
    unfold r
    rw [div_pow]
    field_simp
  obtain ⟨_,_,hno',_⟩ := trial_bounds hP hc hc' b
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he
    (show 1 - yes P b - no c b < 1 by linarith)
  let l := List.replicate k b
  have eq : (1+r) * success P c l = 1-(1-yes P b-no c b)^k := by
    apply mul_left_cancel₀ hpos.ne'
    have aux : yes P b * (1+r) = yes P b + no c b := by rw [hr']; ring
    rw [← mul_assoc, aux]
    exact repeated P c b k
  have tb : r * success P c l ≤ r := mul_le_of_le_one_right
    (show 0 ≤ r by unfold r; positivity) (prob l).2
  have ub := le_ciSup bdd l
  unfold η at hr hk
  linarith only [eq, tb, ub, hr, hk]

theorem amplified_gap (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (hc : 0 < c) (hc' : c < 1)
    {S : Set ℝ}
    (construct : Costs (success P c) (1/4) (1/2) ⊆ S)
    (test : S ⊆ {d | Envelope (success P c) (1/4) (1/2) d}) :
    ((∀ w, P w ≤ c) → IsLeast S 0) ∧
    ((∃ w, c < P w) → IsLeast S (1/64)) := by
  obtain ⟨hzero, hone⟩ := gap (probability hP hc hc') construct test
  exact ⟨fun h => hzero (safe hP hc hc' h), fun h => hone (amplified hP hc hc' h)⟩

end Amplification

/-! ## Direct measurable lower bound

Here the discrepancy is measured by a supremum over measurable events.
Hahn decomposition proves its contraction under [0,1]-valued tests. This
version needs no Jordan witness as data. The response product enters only
inside the model. It does not add a physical joint readout.
-/
section EventBound
open Filter
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def variation (μ ν : Measure Ω) : ℝ :=
  ⨆ s : {s : Set Ω // MeasurableSet s}, |μ.real s.val - ν.real s.val|

theorem event_bound (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Ω} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ variation μ ν := by
  let f := fun t : {s : Set Ω // MeasurableSet s} => |μ.real t.val - ν.real t.val|
  have b : BddAbove (Set.range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t,rfl⟩
    unfold f
    rw [abs_le]
    have h₁ : μ.real t.val ≤ 1 := (measureReal_mono (Set.subset_univ t.val)).trans probReal_univ.le
    have h₂ : ν.real t.val ≤ 1 := (measureReal_mono (Set.subset_univ t.val)).trans probReal_univ.le
    have h₃ : 0 ≤ μ.real t.val := ENNReal.toReal_nonneg
    have h₄ : 0 ≤ ν.real t.val := ENNReal.toReal_nonneg
    constructor <;> linarith
  exact le_ciSup b ⟨s,hs⟩

theorem effect_le (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (mf : Measurable f) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (bound : ∀ s, MeasurableSet s → μ.real s - ν.real s ≤ d) :
    (∫ i, f i ∂μ) - (∫ i, f i ∂ν) ≤ d := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
  have a := integral_mono_measure hs.le_on
    (Eventually.of_forall fun i => (hf i).1) (bounded_integrable _ mf hf)
  have ico (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable (fun i => 1-f i) ρ :=
    (integrable_const (1:ℝ)).sub (bounded_integrable ρ mf hf)
  have b := integral_mono_measure hs.ge_on_compl
    (Eventually.of_forall fun i => sub_nonneg.mpr (hf i).2) (ico _)
  rw [integral_sub (integrable_const _) (bounded_integrable _ mf hf),
    integral_sub (integrable_const _) (bounded_integrable _ mf hf),
    integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    measureReal_restrict_apply_univ, measureReal_restrict_apply_univ] at b
  linarith only [a,b, integral_add_compl hs.measurableSet (bounded_integrable μ mf hf),
    integral_add_compl hs.measurableSet (bounded_integrable ν mf hf),
    bound sᶜ hs.measurableSet.compl]

/-- The stochastic exclusive-or test has expectation difference equal to
minus twice the product difference because the individual means match. -/
theorem product_tv (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {x z : Ω → ℝ} (mx : Measurable x) (mz : Measurable z)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (ex : (∫ i, x i ∂μ) = ∫ i, x i ∂ν) (ez : (∫ i, z i ∂μ) = ∫ i, z i ∂ν) :
    2 * |(∫ i, x i * z i ∂μ) - (∫ i, x i * z i ∂ν)| ≤ variation μ ν := by
  let f := fun i => (x i + z i) - (x i * z i + x i * z i)
  have mf : Measurable f := (mx.add mz).sub ((mx.mul mz).add (mx.mul mz))
  have hf (i : Ω) : 0 ≤ f i ∧ f i ≤ 1 := by
    unfold f
    obtain ⟨a,b⟩ := hx i
    obtain ⟨c,e⟩ := hz i
    constructor
    · linarith only [mul_le_of_le_one_right a e, mul_le_of_le_one_left c b]
    · nlinarith only [mul_nonneg a c, mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr e)]
  have eval (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
      (∫ i, f i ∂ρ) = (∫ i, x i ∂ρ) + (∫ i, z i ∂ρ) - 2 * (∫ i, x i*z i ∂ρ) := by
    have ix := bounded_integrable ρ mx hx
    have iz := bounded_integrable ρ mz hz
    have ip : Integrable (fun i => x i * z i) ρ :=
      bounded_integrable ρ (mx.mul mz) (fun i => ⟨mul_nonneg (hx i).1 (hz i).1,
        (mul_le_of_le_one_right (hx i).1 (hz i).2).trans (hx i).2⟩)
    unfold f
    simpa only [Pi.add_apply, integral_add ix iz, integral_add ip ip, two_mul] using
      integral_sub (ix.add iz) (ip.add ip)
  have a := effect_le μ ν mf hf (fun _ h => (le_abs_self _).trans (event_bound μ ν h))
  have b := effect_le (d := variation μ ν) ν μ mf hf (fun s h => by
    exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (event_bound μ ν h)))
  rw [eval,eval] at a b
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 2), abs_le]
  constructor <;> linarith only [a,b,ex,ez]

def both (D : Forced.Experiment Ω) : Effect Ω :=
  ⟨fun i => D.X.response false i * D.Z.response false i,
    (D.X.meas false).mul (D.Z.meas false), fun _ =>
    ⟨mul_nonneg (D.X.nonneg _ _) (D.Z.nonneg _ _),
      (mul_le_of_le_one_right (D.X.nonneg _ _) (D.Z.le_one _ _)).trans (D.X.le_one _ _)⟩⟩

theorem both_sink (D : Forced.Experiment Ω) : avg D.sink (both D) = 0 := by
  have := D.sink_prob
  refine le_antisymm ?_ (avg_nn _ _)
  exact (integral_mono (bounded_integrable D.sink (both D).property.1 (both D).property.2)
    (D.X.integrable_response false D.sink)
    (fun i => mul_le_of_le_one_right (D.X.nonneg _ _) (D.Z.le_one _ _))).trans D.sink_zero.le

theorem both_on_center (D : Forced.Experiment Ω) :
    (both D).val =ᵐ[D.X.total] (Effect.hit D.bad D.measurable_bad).val := by
  have hz := D.Z.ae_indicator false
  rw [← D.midpoint] at hz
  filter_upwards [D.X.ae_indicator false, hz] with i hi hj
  change D.X.response false i * D.Z.response false i =
    D.bad.indicator (fun _ => (1:ℝ)) i
  rw [hi,hj]
  by_cases x : i ∈ D.X.region false <;> by_cases z : i ∈ D.Z.region false <;>
    simp [Forced.Experiment.bad, Forced.Experiment.cell, Set.indicator, x,z]

end
end EventBound

section Measurable

noncomputable section
variable {A I : Type} [Fintype I] [DecidableEq I] [Fintype A]
variable {M : Machine A I} {Ω : Type*} [MeasurableSpace Ω]

/-- The measurable data needed from a background model. The real linear
assignments R and Q give expectations on the register and qubit spans.
The probabilities "named i" are those of the independently named decoder
outputs. "actual" is the pushed law at the isolated input, with only its
two minus tests required to match. -/
structure PartialModel (M : Machine A I) (Ω : Type*) [MeasurableSpace Ω] where
  D : Forced.Experiment Ω
  init : Measure Ω
  base : I → Measure Ω
  R : Vec I →ₗ[ℝ] (Effect Ω → ℝ)
  initial : R M.r = avg init
  fixed : ∀ i, R (M.seed i) = avg (base i)
  Q : Effect Ω → ((ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ)
  eigenX : ∀ e b, Q e (1,Forced.sign b,0) = avg (D.X.state b) e
  eigenZ : ∀ e b, Q e (1,0,Forced.sign b) = avg (D.Z.state b) e
  K : A → Gate Ω
  decoder : Gate Ω
  sink : ∀ a e, avg D.sink ((K a).pull e) = avg D.sink e
  sinkD : ∀ e, avg D.sink (decoder.pull e) = avg D.sink e
  act : ∀ a i e, avg (base i) ((K a).pull e) =
    Machine.rate A * R (M.B a (M.seed i)) e + (1-Machine.rate A) * avg D.sink e
  named : I → Measure Ω
  actual : Measure Ω
  probN : IsProbabilityMeasure (named M.z)
  probA : IsProbabilityMeasure actual
  nominal : ∀ i e, avg (named i) e =
    (1/4) * Q e (1,t (M.f (M.seed i)) M.l,t (M.f (M.seed i)) M.l) +
    (1-1/4) * avg D.sink e
  exactBasis : ∀ i, i ≠ M.z → ∀ e, avg (base i) (decoder.pull e) = avg (named i) e
  pushed : ∀ e, avg (base M.z) (decoder.pull e) = avg actual e
  readX : (∫ i, D.X.response false i ∂actual) =
    (∫ i, D.X.response false i ∂(named M.z))
  readZ : (∫ i, D.Z.response false i ∂actual) =
    (∫ i, D.Z.response false i ∂(named M.z))

namespace PartialModel
variable (B : PartialModel M Ω)

theorem forced_output (i : I) : avg (B.named i) (both B.D) = M.target (M.seed i) := by
  rw [B.nominal, M.target_law (M.seed_law i), both_sink, ← B.D.sink_bad]
  apply B.D.decoder_forced
  · intro b
    rw [B.eigenX, ← avg_hit _ _ B.D.measurable_bad]
    have h := both_on_center B.D
    rw [B.D.X.total_eq b] at h
    exact integral_congr_ae (ae_add_measure_iff.mp h).1
  · intro b
    rw [B.eigenZ, ← avg_hit _ _ B.D.measurable_bad]
    have h := both_on_center B.D
    rw [B.D.midpoint, B.D.Z.total_eq b] at h
    exact integral_congr_ae (ae_add_measure_iff.mp h).1

def observe : Background M (Effect Ω → ℝ) where
  pos f := ∀ e, 0 ≤ f e
  R := B.R
  K a := LinearMap.pi fun e => LinearMap.proj ((B.K a).pull e)
  S := avg B.D.sink
  D := LinearMap.proj (B.decoder.pull (both B.D))
  init := by rw [B.initial]; exact avg_nn _
  preserve a f hf e := hf _
  detect f hf := hf _
  sink a := funext (B.sink a)
  dark := by rw [LinearMap.proj_apply, B.sinkD, both_sink]
  letter a i := by rw [B.fixed]; exact funext (B.act a i)
  decode i hi := by rw [LinearMap.proj_apply, B.fixed, B.exactBasis i hi, B.forced_output]

def error := variation B.actual (B.named M.z)

theorem lower_bound [Nonempty A] (iso : Isolation M) :
    optimum (accept M) (1/4) M.l ≤ B.error := by
  apply lower (by norm_num) M.lo M.hi
  apply B.observe.test iso
  change 2 * |B.R (unitVec M.z) (B.decoder.pull (both B.D)) - M.target (unitVec M.z)| ≤ _
  rw [← M.seed_dead, B.fixed, B.pushed, ← B.forced_output]
  have := B.probA
  have := B.probN
  exact product_tv B.actual (B.named M.z) (B.D.X.meas false) (B.D.Z.meas false)
    (fun i => ⟨B.D.X.nonneg _ i, B.D.X.le_one _ i⟩)
    (fun i => ⟨B.D.Z.nonneg _ i, B.D.Z.le_one _ i⟩) B.readX B.readZ

end PartialModel

universe u
/-- The only inputs at the set level are implementation of the constructed
registers and extraction of the finite background data with the actual
event distance. No Jordan decomposition or propagated word law is assumed. -/
theorem measurable_minimum [Nonempty A] (iso : Isolation M) {S : Set ℝ}
    (implement : ∀ U : Adjusted M, U.distance ∈ S)
    (extract : ∀ d ∈ S, ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (B : PartialModel M Ω),
      B.error = d) :
    IsLeast S ((1/4)*M.l / (8*(1-M.l)) * max ((⨆ w, accept M w) - M.l) 0) := by
  have h := implement (optimalRegister iso)
  rw [optimal_distance] at h
  refine ⟨h, ?_⟩
  intro d hd
  obtain ⟨Ω, inst, B, rfl⟩ := extract d hd
  exact B.lower_bound iso

end
end Measurable

section WordTransfer

variable {A I : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
variable {M : Machine A I} {c : ℝ}

omit [Fintype A] [Nonempty A] in
/-- Translating a delimiter automaton requires the displayed equality of
value sets. It allows unfinished suffixes and duplicate words. Neither a
threshold promise on the amplified machine nor a maximizing word is input. -/
theorem transferred_gap (half : M.l = 1/2)
    (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (hc : 0 < c) (hc' : c < 1)
    (encoding : Set.range (accept M) = Set.range (Amplification.success P c))
    {S : Set ℝ} (best : IsLeast S (optimum (accept M) (1/4) M.l)) :
    ((∀ w, P w ≤ c) → IsLeast S 0) ∧
    ((∃ w, c < P w) → IsLeast S (1/64)) := by
  have hsup : (⨆ w, accept M w) = ⨆ l, Amplification.success P c l :=
    congrArg sSup encoding
  unfold optimum excess at best
  rw [half, hsup] at best
  constructor
  · intro safe
    rw [max_eq_right (sub_nonpos.mpr (ciSup_le (Amplification.safe hP hc hc' safe))),
      mul_zero] at best
    exact best
  · intro witness
    rw [Amplification.amplified hP hc hc' witness] at best
    norm_num at best
    exact best

/-- The countable register alternative, with no abstract model-class
inclusions. Only the acceptance values of the encoded trials are needed. -/
theorem register_gap (iso : Isolation M) (half : M.l = 1/2)
    (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (hc : 0 < c) (hc' : c < 1)
    (encoding : Set.range (accept M) = Set.range (Amplification.success P c)) :
    ((∀ w, P w ≤ c) → IsLeast (Set.range (Adjusted.distance (M := M))) 0) ∧
    ((∃ w, c < P w) → IsLeast (Set.range (Adjusted.distance (M := M))) (1/64)) :=
  transferred_gap half hP hc hc' encoding (register_minimum iso)

end WordTransfer

#print axioms product_bound
#print axioms envelope_of_word_laws
#print axioms lower
#print axioms admissible_shift
#print axioms exact_endpoints
#print axioms conditional_minimum
#print axioms conditional_infimum
#print axioms gap
#print axioms Background.one_direction
#print axioms Background.propagate
#print axioms Background.test
#print axioms register_normalized
#print axioms corrected_letter
#print axioms corrected_decoder
#print axioms unchanged_decoder
#print axioms corrected_readout
#print axioms Adjusted.marginal
#print axioms Adjusted.distance_formula
#print axioms Adjusted.lower_bound
#print axioms optimal_distance
#print axioms register_minimum
#print axioms kernel_minimum
#print axioms Amplification.repeated
#print axioms Amplification.safe
#print axioms Amplification.amplified
#print axioms Amplification.amplified_gap
#print axioms product_tv
#print axioms PartialModel.forced_output
#print axioms PartialModel.lower_bound
#print axioms measurable_minimum
#print axioms transferred_gap
#print axioms register_gap

end OC22.Conditional

