import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory Filter
open scoped ENNReal

/-!
The phase obstruction in the two-action example. All probability statements
use ordinary measures on arbitrary measurable spaces. No finiteness or
point-separation assumption is made on the underlying ontic space.

The phase is represented by the fractional part of a real-valued function.
Irrationality means exclusion from the range of the rational cast to ℝ.
-/

noncomputable section

namespace OC22.Rotation

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measFrac : Measurable (Int.fract : ℝ → ℝ) := by
  intro s hs
  rw [Int.preimage_fract]
  exact MeasurableSet.iUnion fun z => measurable_id.sub_const _ (hs.inter measurableSet_Ico)

/-- The phase probability, written as a measure on the real line. -/
def phase (ν : Measure Ω) (P : Ω → ℝ) : Measure ℝ := ν.map (Int.fract ∘ P)

/-- Fiberwise invariance, sufficient for both cardinality conclusions. -/
def Invariant (ν : Measure Ω) (P : Ω → ℝ) (a : ℝ) : Prop :=
  ∀ r : ℝ, ν {x | Int.fract (P x) = Int.fract (r + a)} =
    ν {x | Int.fract (P x) = Int.fract r}

variable {ν : Measure Ω} {P Q : Ω → ℝ} {a r : ℝ}

private theorem orbit_mass (h : Invariant ν P a) (r : ℝ) (n : ℕ) :
    ν {x | Int.fract (P x) = Int.fract (r + n * a)} =
    ν {x | Int.fract (P x) = Int.fract r} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (h _).trans ih

private theorem no_repeat (ha : a ∉ Set.range ((↑) : ℚ → ℝ)) (r : ℝ) :
    Function.Injective (fun n : ℕ => Int.fract (r + n * a)) := by
  intro m n he
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp he
  by_contra hne
  have hmn : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  refine ha ⟨(z : ℚ) / ((m : ℚ) - n), ?_⟩
  push_cast
  apply (div_eq_iff hmn).mpr
  linarith

private theorem period_lower {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q)
    (r : ℝ) :
    Function.Injective (fun i : Fin q => Int.fract (r + i.val * ((p : ℝ) / q))) := by
  have sep (m n : ℕ) (hmn : m < n) (hn : n < q)
      (he : Int.fract (r + m * ((p : ℝ) / q)) = Int.fract (r + n * ((p : ℝ) / q))) :
      False := by
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp he.symm
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have heq : ((n - m : ℕ) : ℝ) * p = (q : ℝ) * z := by
      rw [Nat.cast_sub hmn.le]
      calc
        _ = (r + n * ((p : ℝ) / q) - (r + m * ((p : ℝ) / q))) * q := by
          rw [add_sub_add_left_eq_sub, ← sub_mul, mul_assoc, div_mul_cancel₀ _ hq']
        _ = _ := by rw [hz, mul_comm]
    have hd : (q : ℤ) ∣ ((n - m : ℕ) * p : ℕ) := by
      exact ⟨z, by exact_mod_cast heq⟩
    have hd' := hpq.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp hd)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hmn) hd'
    exact (not_le.mpr ((Nat.sub_le _ _).trans_lt hn)) hle
  intro i j he
  rcases lt_trichotomy i.val j.val with hl | heq | hg
  · exact (sep _ _ hl j.isLt he).elim
  · exact Fin.ext heq
  · exact (sep _ _ hg i.isLt he.symm).elim

/-- A nonzero phase point mass would have infinitely many disjoint copies. -/
theorem atomless [IsFiniteMeasure ν] (hP : Measurable P)
    (hi : Invariant ν P a) (ha : a ∉ Set.range ((↑) : ℚ → ℝ)) :
    NullSingletonClass (phase ν P) := by
  constructor
  intro r
  unfold phase
  rw [Measure.map_apply (measFrac.comp hP) (measurableSet_singleton r)]
  let A : ℕ → Set Ω := fun n => {x | Int.fract (P x) = Int.fract (r + n * a)}
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    exact Set.disjoint_left.mpr fun _ hm hn =>
      hmn (no_repeat ha r (Eq.trans (Eq.symm hm) hn))
  have hs : ∀ n, MeasurableSet (A n) :=
    fun _ => measurableSet_eq_fun (measFrac.comp hP) measurable_const
  have hz : ν {x | Int.fract (P x) = Int.fract r} = 0 := by
    by_contra h
    apply measure_ne_top ν (⋃ n, A n)
    rw [measure_iUnion hd hs]
    simp_rw [show ∀ n, ν (A n) = ν {x | Int.fract (P x) = Int.fract r}
      from orbit_mass hi r]
    exact ENNReal.tsum_const_eq_top_of_ne_zero h
  apply measure_mono_null _ hz
  intro x hx
  change Int.fract (P x) = r at hx
  exact hx.trans (by rw [← hx, Int.fract_fract])

private theorem exists_fiber [IsProbabilityMeasure ν] [Countable Ω] (P : Ω → ℝ) :
    ∃ x, ν {y | Int.fract (P y) = Int.fract (P x)} ≠ 0 := by
  by_contra! he
  have hz := measure_iUnion_null he
  have huniv : ν Set.univ = 0 := measure_mono_null
    (fun x _ => Set.mem_iUnion.mpr ⟨x, rfl⟩) hz
  simp at huniv

/-- An irrational invariant phase precludes a countable underlying type,
including when its own measurable space lacks measurable singletons. -/
theorem uncountable [IsProbabilityMeasure ν] (hP : Measurable P)
    (hi : Invariant ν P a) (ha : a ∉ Set.range ((↑) : ℚ → ℝ)) :
    ¬ Countable Ω := by
  intro hc
  obtain ⟨x, hx⟩ := exists_fiber (ν := ν) P
  have := atomless hP hi ha
  have h := measure_singleton (μ := phase ν P) (Int.fract (P x))
  unfold phase at h
  rw [Measure.map_apply (measFrac.comp hP) (measurableSet_singleton _)] at h
  exact hx h

/-- For a rational shift in lowest terms the positive phase fiber propagates
to at least q distinct nonempty fibers. -/
theorem finite_lower [IsProbabilityMeasure ν] [Fintype Ω] {p q : ℕ}
    (hq : 0 < q) (hpq : Nat.Coprime p q) (hi : Invariant ν P ((p : ℝ) / q)) :
    q ≤ Fintype.card Ω := by
  obtain ⟨x, hx⟩ := exists_fiber (ν := ν) P
  have he : ∀ i : Fin q, ∃ y, Int.fract (P y) =
      Int.fract (P x + i.val * ((p : ℝ) / q)) := by
    intro i
    by_contra hempty
    apply hx
    rw [← orbit_mass hi (P x) i.val]
    exact measure_mono_null (fun y hy => False.elim (hempty ⟨y, hy⟩)) (measure_empty (μ := ν))
  choose f hf using he
  have hinj : Function.Injective f := by
    intro i j hij
    apply period_lower hq hpq (P x)
    change Int.fract (P x + i.val * ((p : ℝ) / q)) =
      Int.fract (P x + j.val * ((p : ℝ) / q))
    rw [← hf i, ← hf j, hij]
  simpa using Fintype.card_le_of_injective f hinj

/-! ## Consequences of the two positive action identities -/

variable {J : Measure (Ω × Ω)}

private theorem unit_integrable [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ x ∂ν, |f x| ≤ 1) : Integrable f ν :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)

private theorem unit_product [IsFiniteMeasure ν] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hb : ∀ᵐ x ∂ν, |f x| ≤ 1) (hc : ∀ᵐ x ∂ν, |g x| ≤ 1) :
    Integrable (fun x => f x * g x) ν :=
  (unit_integrable hf hb).mul_bdd hg.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hc : ∀ᵐ x ∂ν, ‖g x‖ ≤ 1)

private theorem unit_sq [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ x ∂ν, |f x| ≤ 1) : Integrable (fun x => f x ^ 2) ν := by
  simpa only [pow_two] using unit_product hf hf hb hb


/-- Weight a law by a real density. All uses below have nonnegative
densities almost everywhere. -/
def weighted {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

private theorem weighted_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (g : X → ℝ) :
    (∫ x, g x ∂weighted μ f) = ∫ x, f x * g x ∂μ := by
  unfold weighted
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- J is the input-output law at the reference preparation ν. Each
positive action says that reweighting the *same* coupling by its input
density gives the specified output marginal. No second-marginal or
second-moment identity is assumed. -/
structure Actions (ν : Measure Ω) (J : Measure (Ω × Ω)) (P Q : Ω → ℝ) : Prop where
  first : J.map Prod.fst = ν
  mP : Measurable P
  mQ : Measurable Q
  bP : ∀ᵐ x ∂ν, |P x| ≤ 1
  bQ : ∀ᵐ x ∂ν, |Q x| ≤ 1
  plus : (weighted J (fun z => 1 + P z.1)).map Prod.snd = weighted ν (fun x => 1 + Q x)
  minus : (weighted J (fun z => 1 - P z.1)).map Prod.snd = weighted ν (fun x => 1 - Q x)

private theorem transport_test {A B : Ω → ℝ} (mA : Measurable A) (mB : Measurable B)
    (nA : ∀ᵐ z ∂J, 0 ≤ A z.1) (nB : ∀ᵐ x ∂ν, 0 ≤ B x)
    (hl : (weighted J (fun z => A z.1)).map Prod.snd = weighted ν B)
    {f : Ω → ℝ} (hf : Measurable f) :
    (∫ z, A z.1 * f z.2 ∂J) = ∫ x, B x * f x ∂ν := by
  rw [← weighted_integral mB nB f, ← hl, integral_map_of_stronglyMeasurable
      measurable_snd hf.stronglyMeasurable]
  exact (weighted_integral (mA.comp measurable_fst) nA (f ∘ Prod.snd)).symm

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure J]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure J] in
private theorem Actions.bP_first (h : Actions ν J P Q) :
    ∀ᵐ z ∂J, |P z.1| ≤ 1 :=
  ae_of_ae_map measurable_fst.aemeasurable
    (p := fun x => |P x| ≤ 1) (by rw [h.first]; exact h.bP)

private theorem Actions.split (h : Actions ν J P Q) {f : Ω → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ x ∂ν, |f x| ≤ 1) (hc : ∀ᵐ z ∂J, |f z.2| ≤ 1) :
    (∫ z, f z.2 ∂J) = (∫ x, f x ∂ν) ∧
    (∫ z, P z.1 * f z.2 ∂J) = ∫ x, Q x * f x ∂ν := by
  have hp := transport_test (A := fun x => 1 + P x) (B := fun x => 1 + Q x)
    (measurable_const.add h.mP) (measurable_const.add h.mQ)
    (h.bP_first.mono fun z hz => by linarith [(abs_le.mp hz).1])
    (h.bQ.mono fun x hx => by linarith [(abs_le.mp hx).1]) h.plus hf
  have hm := transport_test (A := fun x => 1 - P x) (B := fun x => 1 - Q x)
    (measurable_const.sub h.mP) (measurable_const.sub h.mQ)
    (h.bP_first.mono fun z hz => sub_nonneg.mpr (abs_le.mp hz).2)
    (h.bQ.mono fun x hx => sub_nonneg.mpr (abs_le.mp hx).2) h.minus hf
  have i₁ := unit_integrable (hf.comp measurable_snd) hc
  have i₂ := unit_product (h.mP.comp measurable_fst) (hf.comp measurable_snd) h.bP_first hc
  have i₃ := unit_integrable hf hb
  have i₄ := unit_product h.mQ hf h.bQ hb
  simp only [Function.comp_def] at i₁ i₂
  simp only [add_mul, sub_mul, one_mul] at hp hm
  rw [integral_add i₁ i₂, integral_add i₃ i₄] at hp
  rw [integral_sub i₁ i₂, integral_sub i₃ i₄] at hm
  constructor <;> linarith

/-- Adding the two action equalities recovers stationarity on every
measurable set, even when the source space is not standard Borel. -/
theorem Actions.stationary (h : Actions ν J P Q) : J.map Prod.snd = ν := by
  apply Measure.ext
  intro s hs
  let f := s.indicator (fun _ : Ω => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hb (x : Ω) : |f x| ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [f, hx]
  have hi := (h.split hf (ae_of_all _ hb) (ae_of_all _ (fun z => hb z.2))).1
  rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable] at hi
  change (∫ x, s.indicator (1 : Ω → ℝ) x ∂(J.map Prod.snd)) =
    ∫ x, s.indicator (1 : Ω → ℝ) x ∂ν at hi
  rw [integral_indicator_one hs, integral_indicator_one hs,
    measureReal_def, measureReal_def] at hi
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hi

/-- Under the two actions, the two second moments suffice to force an
almost sure identity on the coupling. -/
theorem Actions.rigid (h : Actions ν J P Q)
    (he : (∫ x, P x ^ 2 ∂ν) = ∫ x, Q x ^ 2 ∂ν) :
    ∀ᵐ z ∂J, P z.1 = Q z.2 := by
  have hb : ∀ᵐ z ∂J, |Q z.2| ≤ 1 :=
    ae_of_ae_map measurable_snd.aemeasurable
      (p := fun x => |Q x| ≤ 1) (by rw [h.stationary]; exact h.bQ)
  have hc := (h.split h.mQ h.bQ hb).2
  simp only [← pow_two] at hc
  have hp : (∫ z, P z.1 ^ 2 ∂J) = ∫ x, P x ^ 2 ∂ν := by
    rw [← integral_map measurable_fst.aemeasurable (h.mP.pow_const 2).aestronglyMeasurable,
      h.first]
  have hq : (∫ z, Q z.2 ^ 2 ∂J) = ∫ x, Q x ^ 2 ∂ν := by
    rw [← integral_map measurable_snd.aemeasurable (h.mQ.pow_const 2).aestronglyMeasurable,
      h.stationary]
  have ip := unit_sq (h.mP.comp measurable_fst) h.bP_first
  have iq := unit_sq (h.mQ.comp measurable_snd) hb
  have ic := (unit_product (h.mP.comp measurable_fst)
    (h.mQ.comp measurable_snd) h.bP_first hb).const_mul 2
  simp only [Function.comp_def] at ip iq ic
  let D := fun z : Ω × Ω => P z.1 ^ 2 + Q z.2 ^ 2 - 2 * (P z.1 * Q z.2)
  have hD (z : Ω × Ω) : D z = (P z.1 - Q z.2) ^ 2 := by unfold D; ring
  have hdi : Integrable D J := (ip.add iq).sub ic
  have hdn : 0 ≤ᵐ[J] D := ae_of_all _ fun z => by
    change (0 : ℝ) ≤ D z
    rw [hD]
    exact sq_nonneg _
  have hd0 : (∫ z, D z ∂J) = 0 := by
    unfold D
    have ipq : Integrable (fun z => P z.1 ^ 2 + Q z.2 ^ 2) J := ip.add iq
    rw [integral_sub ipq ic]
    rw [integral_add ip iq, integral_const_mul, hp, hq, hc, he]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hdn hdi).mp hd0] with z hz
  change D z = 0 at hz
  rw [hD, sq_eq_zero_iff, sub_eq_zero] at hz
  exact hz

/-- The branch sign and its weighted mean encode exactly the two
consistency equations left by the simultaneous saturations. -/
structure Branch (ν : Measure Ω) (P Q t : Ω → ℝ) (a : ℝ) : Prop where
  sign : ∀ᵐ x ∂ν, t x = 1 ∨ t x = -1
  gap : ∀ᵐ x ∂ν, Q x - P x = (t x - (2*a - 1))/2
  mt : Measurable t
  meanP : (∫ x, P x ∂ν) = 0
  meanQ : (∫ x, Q x ∂ν) = 0
  meanGt : (∫ x, (1 + (P x + Q x)/2) * t x ∂ν) = ∫ x, t x ∂ν

variable {t : Ω → ℝ}

omit [IsProbabilityMeasure J] in
theorem Branch.secondMoments (b : Branch ν P Q t a) (h : Actions ν J P Q) :
    (∫ x, P x ^ 2 ∂ν) = ∫ x, Q x ^ 2 ∂ν := by
  have bt : ∀ᵐ x ∂ν, |t x| ≤ 1 := by
    filter_upwards [b.sign] with x hx
    rcases hx with h₁ | h₁ <;> simp [h₁]
  have ip := unit_integrable h.mP h.bP
  have iq := unit_integrable h.mQ h.bQ
  have it := unit_integrable b.mt bt
  have is : Integrable (fun x => P x + Q x) ν := ip.add iq
  have iG : Integrable (fun x => 1 + (P x + Q x)/2) ν :=
    (integrable_const 1).add (is.div_const 2)
  have iGt := iG.mul_bdd b.mt.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using bt : ∀ᵐ x ∂ν, ‖t x‖ ≤ 1)
  have iD : Integrable (fun x => (1 + (P x + Q x)/2) * t x - t x) ν := iGt.sub it
  have eq : (∫ x, Q x ^ 2 - P x ^ 2 ∂ν) =
      ∫ x, ((1 + (P x + Q x)/2) * t x - t x) - ((2*a-1)/2) * (P x + Q x) ∂ν := by
    apply integral_congr_ae
    filter_upwards [b.gap] with x hx
    calc
      _ = (Q x - P x) * (P x + Q x) := by ring
      _ = _ := by rw [hx]; ring
  rw [integral_sub (unit_sq h.mQ h.bQ) (unit_sq h.mP h.bP),
    integral_sub iD (is.const_mul _), integral_sub iGt it, integral_const_mul,
    integral_add ip iq, b.meanGt, b.meanP, b.meanQ] at eq
  linarith

/-- The transition respects the rotation almost everywhere on the joint law. -/
theorem Actions.rotation (h : Actions ν J P Q) (b : Branch ν P Q t a) :
    ∀ᵐ z ∂J, Int.fract (P z.2) = Int.fract (P z.1 + a) := by
  have hg : ∀ᵐ z ∂J, Q z.2 - P z.2 = (t z.2 - (2*a-1))/2 ∧
      (t z.2 = 1 ∨ t z.2 = -1) :=
    ae_of_ae_map measurable_snd.aemeasurable
      (p := fun x => Q x - P x = (t x - (2*a-1))/2 ∧ (t x = 1 ∨ t x = -1))
      (by rw [h.stationary]; exact b.gap.and b.sign)
  filter_upwards [h.rigid (b.secondMoments h), hg] with z hz hb
  apply Int.fract_eq_fract.mpr
  obtain ⟨hgap, hs | hs⟩ := hb
  · exact ⟨-1, by push_cast; linarith⟩
  · exact ⟨0, by push_cast; linarith⟩

/-- Invariance holds as equality of measures, not just of atom masses. -/
theorem Actions.phaseLaw (h : Actions ν J P Q) (b : Branch ν P Q t a) :
    (phase ν P).map (fun x => Int.fract (x + a)) = phase ν P := by
  have hm : Measurable (Int.fract ∘ P) := measFrac.comp h.mP
  have hr : Measurable (fun x => Int.fract (x + a)) :=
    measFrac.comp (measurable_id.add_const a)
  unfold phase
  rw [Measure.map_map hr hm]
  conv_lhs => rw [← h.first]
  conv_rhs => rw [← h.stationary]
  rw [Measure.map_map (hr.comp hm) measurable_fst, Measure.map_map hm measurable_snd]
  apply Measure.map_congr
  filter_upwards [h.rotation b] with z hz
  change Int.fract (Int.fract (P z.1) + a) = Int.fract (P z.2)
  rw [Int.fract_fract_add, hz]

theorem Actions.invariant (h : Actions ν J P Q) (b : Branch ν P Q t a) :
    Invariant ν P a := by
  intro r
  have hm : Measurable (Int.fract ∘ P) := measFrac.comp h.mP
  have hs (x : ℝ) : MeasurableSet {y | Int.fract (P y) = Int.fract x} :=
    measurableSet_eq_fun hm measurable_const
  conv_lhs => rw [← h.stationary, Measure.map_apply measurable_snd (hs _)]
  conv_rhs => rw [← h.first, Measure.map_apply measurable_fst (hs _)]
  apply measure_congr
  filter_upwards [h.rotation b] with z hz
  change Int.fract (P z.2) = Int.fract (r + a) ↔ Int.fract (P z.1) = Int.fract r
  rw [hz, Int.fract_eq_fract, Int.fract_eq_fract, add_sub_add_right_eq_sub]

/-! ## The two simultaneous tetrahedral saturations -/

/-- Four real signed preparation densities in the order
(+++) (+--) (-+-) (--+). -/
structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

structure Three where
  x : ℝ
  y : ℝ
  z : ℝ

def Four.total (u : Four) := u.a + u.b + u.c + u.d

def Four.bounded (u : Four) (r : ℝ) : Prop :=
  |u.a| ≤ r ∧ |u.b| ≤ r ∧ |u.c| ≤ r ∧ |u.d| ≤ r

def Three.cube (w : Three) : Prop :=
  |w.x| ≤ 1 ∧ |w.y| ≤ 1 ∧ |w.z| ≤ 1

/-- The score as a linear form in the three signed responses. -/
def score (u : Four) (w : Three) : ℝ :=
    (u.a + u.b - u.c - u.d) * w.x + (u.a - u.b + u.c - u.d) * w.y
  + (u.a - u.b - u.c + u.d) * w.z

private def vertex (w : Three) : Prop :=
  (w.x = 1 ∨ w.x = -1) ∧ (w.y = 1 ∨ w.y = -1) ∧ (w.z = 1 ∨ w.z = -1)

private theorem endpoint (a x : ℝ) (hx : |x| ≤ 1) :
    ∃ b : ℝ, (b = 1 ∨ b = -1) ∧ a*x ≤ a*b := by
  rcases le_total 0 a with ha | ha
  · exact ⟨1, Or.inl rfl, mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ha⟩
  · exact ⟨-1, Or.inr rfl, mul_le_mul_of_nonpos_left (abs_le.mp hx).1 ha⟩

/-- A common maximizing vertex suffices even when the observed responses
inside the model are not deterministic. -/
private theorem joint_vertex (u v : Four) (w : Three) (hw : w.cube) :
    ∃ e, vertex e ∧ score u w + score v w ≤ score u e + score v e := by
  obtain ⟨x, hx, hx'⟩ := endpoint
    ((u.a + u.b - u.c - u.d) + (v.a + v.b - v.c - v.d)) w.x hw.1
  obtain ⟨y, hy, hy'⟩ := endpoint
    ((u.a - u.b + u.c - u.d) + (v.a - v.b + v.c - v.d)) w.y hw.2.1
  obtain ⟨z, hz, hz'⟩ := endpoint
    ((u.a - u.b - u.c + u.d) + (v.a - v.b - v.c + v.d)) w.z hw.2.2
  refine ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, ?_⟩
  dsimp [score]
  linarith only [hx', hy', hz']

private theorem vertex_score (u : Four) (r : ℝ) (w : Three)
    (hu : u.bounded r) (hw : vertex w) :
    score u w ≤ 6*r ∧ (score u w = 6*r → u.total = -2*r*(w.x*w.y*w.z)) := by
  simp only [Four.bounded, abs_le] at hu
  rcases hu with ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, ⟨hd, hd'⟩⟩
  rcases hw with ⟨hx|hx, hy|hy, hz|hz⟩ <;>
    rw [score, Four.total, hx, hy, hz] <;>
    constructor
  all_goals first | (intro h; linarith) | linarith

private theorem score_bound (u : Four) (r : ℝ) (w : Three)
    (hu : u.bounded r) (hw : w.cube) : |score u w| ≤ 6*r := by
  obtain ⟨e, he, hi⟩ := joint_vertex u u w hw
  let n : Three := ⟨-w.x, -w.y, -w.z⟩
  have hn : n.cube := by simpa only [n, Three.cube, abs_neg] using hw
  obtain ⟨f, hf, hj⟩ := joint_vertex u u n hn
  have heq : score u n = -score u w := by dsimp [score,n]; ring
  apply abs_le.mpr
  constructor <;> linarith only [hi, hj, heq, (vertex_score u r e hu he).1,
    (vertex_score u r f hu hf).1]

/-- Pointwise joint saturation forces the sign of the branch and a
matching scaled sum, including when G is zero. -/
theorem saturation (u v : Four) (w : Three) (G : ℝ)
    (hu : u.bounded 1) (hv : v.bounded G) (hw : w.cube)
    (he : score u w + score v w = 6 + 6*G) :
    (-u.total/2 = 1 ∨ -u.total/2 = -1) ∧ v.total = G*u.total := by
  obtain ⟨e, he', hi⟩ := joint_vertex u v w hw
  obtain ⟨hu₁, hu₂⟩ := vertex_score u 1 e hu he'
  obtain ⟨hv₁, hv₂⟩ := vertex_score v G e hv he'
  have hx := hu₂ (by linarith)
  have hy := hv₂ (by linarith)
  constructor
  · rw [hx]
    rcases he' with ⟨hx'|hx', hy'|hy', hz|hz⟩ <;> norm_num [hx', hy', hz]
  · rw [hx, hy]
    ring

/-! ## From integrated data to the rotation -/

def scale (P Q : Ω → ℝ) (x : Ω) : ℝ := 1 + (P x + Q x) / 2

/-- The hypotheses on the twenty preparation densities after taking the
common midpoint as reference. The means of P and Q are zero. The sums
of the four U and V means agree. The recorded signed readouts give two
scores of six. These scalar facts suffice, so no specific Hilbert-space
realization or choice of transition kernel on null inputs is required. -/
structure Data (ν : Measure Ω) (P Q : Ω → ℝ)
    (U V : Ω → Four) (w : Ω → Three) (a : ℝ) : Prop where
  meanP : (∫ x, P x ∂ν) = 0
  meanQ : (∫ x, Q x ∂ν) = 0
  boundU : ∀ᵐ x ∂ν, (U x).bounded 1
  boundV : ∀ᵐ x ∂ν, (V x).bounded (scale P Q x)
  cube : ∀ᵐ x ∂ν, (w x).cube
  relation : ∀ᵐ x ∂ν, (U x).total = -2 * (2*a-1) - 4 * (Q x - P x)
  measurableSum : Measurable (fun x => (U x).total)
  measurableScoreU : Measurable (fun x => score (U x) (w x))
  measurableScoreV : Measurable (fun x => score (V x) (w x))
  meanSum : (∫ x, (V x).total ∂ν) = ∫ x, (U x).total ∂ν
  scoreU : (∫ x, score (U x) (w x) ∂ν) = 6
  scoreV : (∫ x, score (V x) (w x) ∂ν) = 6

variable {U V : Ω → Four} {w : Ω → Three}

omit [IsProbabilityMeasure J] in
private theorem Data.simultaneous (d : Data ν P Q U V w a) (h : Actions ν J P Q) :
    ∀ᵐ x ∂ν, score (U x) (w x) + score (V x) (w x) = 6 + 6 * scale P Q x := by
  have ip := unit_integrable h.mP h.bP
  have iq := unit_integrable h.mQ h.bQ
  have is : Integrable (fun x => P x + Q x) ν := ip.add iq
  have iG : Integrable (scale P Q) ν := (integrable_const 1).add (is.div_const 2)
  have eG : (∫ x, scale P Q x ∂ν) = 1 := by
    unfold scale
    rw [integral_add (integrable_const _) (is.div_const 2), integral_div,
      integral_add ip iq, d.meanP, d.meanQ]
    simp
  have iU : Integrable (fun x => score (U x) (w x)) ν := by
    apply (integrable_const (6 : ℝ)).mono' d.measurableScoreU.aestronglyMeasurable
    filter_upwards [d.boundU, d.cube] with x hu hw
    simpa only [Real.norm_eq_abs, mul_one] using score_bound _ _ _ hu hw
  have iV : Integrable (fun x => score (V x) (w x)) ν := by
    apply (iG.const_mul 6).mono' d.measurableScoreV.aestronglyMeasurable
    filter_upwards [d.boundV, d.cube] with x hv hw
    rw [Real.norm_eq_abs]
    exact score_bound _ _ _ hv hw
  let D (x : Ω) := (6 + 6 * scale P Q x) - (score (U x) (w x) + score (V x) (w x))
  have ir : Integrable (fun x => 6 + 6 * scale P Q x) ν :=
    (integrable_const _).add (iG.const_mul 6)
  have il : Integrable (fun x => score (U x) (w x) + score (V x) (w x)) ν := iU.add iV
  have hd : Integrable D ν := ir.sub il
  have hn : 0 ≤ᵐ[ν] D := by
    filter_upwards [d.boundU, d.boundV, d.cube] with x hu hv hw
    apply sub_nonneg.mpr
    exact add_le_add (by simpa only [mul_one] using (abs_le.mp (score_bound _ _ _ hu hw)).2)
      (abs_le.mp (score_bound _ _ _ hv hw)).2
  have he : (∫ x, D x ∂ν) = 0 := by
    unfold D
    rw [integral_sub ir il, integral_add (integrable_const _) (iG.const_mul 6),
      integral_const_mul, eG, integral_add iU iV, d.scoreU, d.scoreV]
    simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hd).mp he] with x hx
  exact (sub_eq_zero.mp hx).symm

def branchSign (U : Ω → Four) (x : Ω) := -(U x).total/2

omit [IsProbabilityMeasure J] in
/-- Both pointwise sign constraints and the weighted mean are consequences
of the measured scores, the linear relation, and the preparations. -/
theorem Data.branch (d : Data ν P Q U V w a) (h : Actions ν J P Q) :
    Branch ν P Q (branchSign U) a := by
  have hs : ∀ᵐ x ∂ν, (branchSign U x = 1 ∨ branchSign U x = -1) ∧
      (V x).total = scale P Q x * (U x).total := by
    filter_upwards [d.boundU, d.boundV, d.cube, d.simultaneous h] with x hu hv hw he
    exact saturation _ _ _ _ hu hv hw he
  refine ⟨hs.mono (fun _ hx => hx.1), ?_, d.measurableSum.neg.div_const 2,
    d.meanP, d.meanQ, ?_⟩
  · filter_upwards [d.relation] with x hx
    unfold branchSign
    rw [hx]
    ring
  · calc
      _ = ∫ x, (-1/2 : ℝ) * (V x).total ∂ν := by
        apply integral_congr_ae
        filter_upwards [hs] with x hx
        rw [hx.2]
        unfold scale branchSign
        ring
      _ = ∫ x, (-1/2 : ℝ) * (U x).total ∂ν := by
        rw [integral_const_mul, integral_const_mul, d.meanSum]
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by unfold branchSign; ring

/-- Full measure invariance of the phase distribution. -/
theorem invariant_phase (d : Data ν P Q U V w a) (h : Actions ν J P Q) :
    (phase ν P).map (fun x => Int.fract (x + a)) = phase ν P :=
  h.phaseLaw (d.branch h)

/-- Irrational shifts force a law with zero mass at every phase and
exclude every countable hidden space. -/
theorem irrational_obstruction (d : Data ν P Q U V w a) (h : Actions ν J P Q)
    (ha : a ∉ Set.range ((↑) : ℚ → ℝ)) :
    NullSingletonClass (phase ν P) ∧ ¬ Countable Ω :=
  let hi := h.invariant (d.branch h)
  ⟨atomless h.mP hi ha, uncountable h.mP hi ha⟩

/-- The reduced denominator is a lower bound on every finite realization. -/
theorem rational_obstruction [Fintype Ω] {p q : ℕ} (hq : 0 < q) (hpq : Nat.Coprime p q)
    (d : Data ν P Q U V w ((p : ℝ) / q)) (h : Actions ν J P Q) :
    q ≤ Fintype.card Ω :=
  finite_lower hq hpq (h.invariant (d.branch h))


/-- Strong atomlessness: every positive measurable set contains a measurable
subset of strictly smaller positive mass. This formulation also works for
an arbitrary underlying measurable space. -/
def Splittable {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → 0 < μ s →
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s

private theorem split_by_real {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (h0 : ∀ r : ℝ, μ {x | f x = r} = 0) : Splittable μ := by
  intro s hs hpos
  by_contra hempty
  have cuts : ∀ q : ℚ, ∃ b : Prop, ∀ᵐ x ∂μ, x ∈ s → (f x < q ↔ b) := by
    intro q
    let t := s ∩ {x | f x < (q : ℝ)}
    have ht : MeasurableSet t := hs.inter (measurableSet_lt hf measurable_const)
    have hts : t ⊆ s := Set.inter_subset_left
    by_cases hz : μ t = 0
    · refine ⟨False, ae_iff.mpr (measure_mono_null ?_ hz)⟩
      intro x hx
      simp only [Set.mem_ofPred_eq, iff_false, not_forall, not_not] at hx
      exact ⟨hx.choose, hx.choose_spec⟩
    · have he : μ t = μ s := (measure_mono hts).eq_or_lt.resolve_right
        (fun hlt => hempty ⟨t, hts, ht, pos_iff_ne_zero.mpr hz, hlt⟩)
      have hz' : μ (s \ t) = 0 := by
        rw [measure_sdiff hts ht.nullMeasurableSet (measure_ne_top μ _), he, tsub_self]
      refine ⟨True, ae_iff.mpr (measure_mono_null ?_ hz')⟩
      intro x hx
      simp only [Set.mem_ofPred_eq, iff_true, not_forall] at hx
      exact ⟨hx.choose, fun hxt => hx.choose_spec hxt.2⟩
  choose b hb using cuts
  let good := fun x => ∀ q : ℚ, x ∈ s → (f x < q ↔ b q)
  have hg : ∀ᵐ x ∂μ, good x := ae_all_iff.mpr hb
  obtain ⟨x, hx, hgood⟩ : ∃ x, x ∈ s ∧ good x := by
    by_contra h
    apply hpos.ne'
    refine measure_mono_null ?_ (ae_iff.mp hg)
    intro x hxs hgx
    exact h ⟨x, hxs, hgx⟩
  have hsame (y : X) (hy : y ∈ s) (hgy : good y) : f y = f x := by
    rcases lt_trichotomy (f y) (f x) with h | h | h
    · obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn h
      exact (not_lt.mpr hqx.le ((hgood q hx).mpr ((hgy q hy).mp hyq))).elim
    · exact h
    · obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn h
      exact (not_lt.mpr hqy.le ((hgy q hy).mpr ((hgood q hx).mp hxq))).elim
  apply hpos.ne'
  have hnull : ∀ᵐ y ∂μ, f y ≠ f x := ae_iff.mpr (by simpa only [not_not] using h0 (f x))
  have hnot : ∀ᵐ y ∂μ, y ∉ s := by
    filter_upwards [hg, hnull] with y hgy hne
    exact fun hy => hne (hsame y hy hgy)
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnot

/-- In fact there are no measurable atoms of *either* the phase measure
or the midpoint law, even without assuming measurable ontic singletons. -/
theorem irrational_atomless (d : Data ν P Q U V w a) (h : Actions ν J P Q)
    (ha : a ∉ Set.range ((↑) : ℚ → ℝ)) :
    Splittable (phase ν P) ∧ Splittable ν := by
  have hsing := (irrational_obstruction d h ha).1
  constructor
  · have : IsFiniteMeasure (phase ν P) := by unfold phase; infer_instance
    apply split_by_real (f := id) measurable_id
    intro r
    exact hsing.measure_singleton r
  · apply split_by_real (measFrac.comp h.mP)
    intro r
    have hz := hsing.measure_singleton r
    unfold phase at hz
    rw [Measure.map_apply (measFrac.comp h.mP) (measurableSet_singleton r)] at hz
    exact hz

#print axioms irrational_atomless
#print axioms saturation
#print axioms Actions.stationary
#print axioms Actions.rigid
#print axioms Data.branch
#print axioms invariant_phase
#print axioms irrational_obstruction
#print axioms rational_obstruction

end OC22.Rotation

