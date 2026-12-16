import OC22.Measurable

/-!
A countable stochastic matrix defines a measurable gate. Column equations are
enough to prove equality of its output expectations against every measurable
effect. No finiteness of support or determinism of the rows is needed.
-/

noncomputable section
namespace OC22.Atomic
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A distribution written in coordinates. The lemmas below assume nonnegativity. -/
def law (f : Ω → ℝ) : Measure Ω :=
  Measure.sum (fun x => ENNReal.ofReal (f x) • Measure.dirac x)

variable {f : Ω → ℝ}

theorem prob (hp : ∀ x, 0 ≤ f x) (hs : HasSum f 1) :
    IsProbabilityMeasure (law f) := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hs.summable, hs.tsum_eq, ENNReal.ofReal_one]

theorem law_apply (f : Ω → ℝ) (s : Set Ω) (hs : MeasurableSet s) :
    law f s = ∑' x, s.indicator (fun y => ENNReal.ofReal (f y)) x := by
  rw [law, Measure.sum_apply _ hs]
  apply tsum_congr
  intro x
  rw [smul_apply, Measure.dirac_apply' _ hs]
  by_cases hx : x ∈ s <;> simp [hx]

theorem avg_law (hp : ∀ x, 0 ≤ f x) (hs : HasSum f 1) (t : Effect Ω) :
    HasSum (fun x => f x * t.val x) (avg (law f) t) := by
  have := prob hp hs
  have hi : Integrable t.val (law f) := by
    apply (integrable_const (1:ℝ)).mono' t.property.1.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (t.property.2 x).1]
      exact (t.property.2 x).2
  unfold law at hi
  refine (hasSum_integral_measure hi).congr_fun ?_
  intro x
  rw [integral_smul_measure, integral_dirac' _ _ t.property.1.stronglyMeasurable,
    ENNReal.toReal_ofReal (hp x), smul_eq_mul]

theorem event (hp : ∀ x, 0 ≤ f x) (hs : HasSum f 1)
    (s : Set Ω) (hm : MeasurableSet s) :
    HasSum (s.indicator f) ((law f).real s) := by
  rw [← avg_hit _ s hm]
  refine (avg_law hp hs (Effect.hit s hm)).congr_fun ?_
  intro x
  by_cases hx : x ∈ s <;> simp [Effect.hit, hx]

variable {p v : Ω → ℝ} {K : Ω → Ω → ℝ}

theorem law_singleton [MeasurableSingletonClass Ω] (f : Ω → ℝ) (x : Ω) :
    law f {x} = ENNReal.ofReal (f x) := by
  rw [law_apply f _ (measurableSet_singleton x)]
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

theorem real_singleton [MeasurableSingletonClass Ω] (hp : ∀ x, 0 ≤ f x) (x : Ω) :
    (law f).real {x} = f x := by
  rw [Measure.real, law_singleton, ENNReal.toReal_ofReal (hp x)]

/-- An arbitrary finite, possibly signed, combination of probability laws. -/
theorem combo_sum {I : Type*} [Fintype I] (w : I → ℝ) {q : I → Ω → ℝ}
    (hq : ∀ i x, 0 ≤ q i x) (hqs : ∀ i, HasSum (q i) 1) (t : Effect Ω) :
    HasSum (fun x => (∑ i, w i * q i x) * t.val x)
      (∑ i, w i * avg (law (q i)) t) := by
  refine (hasSum_sum (s := Finset.univ) (f := fun i x => w i * (q i x * t.val x))
    (a := fun i => w i * avg (law (q i)) t)
    (fun i _ => (avg_law (hq i) (hqs i) t).mul_left (w i))).congr_fun ?_
  intro x
  simp only [Finset.sum_mul, mul_assoc]

theorem avg_combo {I : Type*} [Fintype I] (w : I → ℝ) {q : I → Ω → ℝ}
    (hq : ∀ i x, 0 ≤ q i x) (hqs : ∀ i, HasSum (q i) 1)
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (eqn : ∀ x, p x = ∑ i, w i * q i x) (t : Effect Ω) :
    avg (law p) t = ∑ i, w i * avg (law (q i)) t := by
  exact (avg_law hp hs t).unique ((combo_sum w hq hqs t).congr_fun
    (fun x => congrArg (· * t.val x) (eqn x)))

section Signed
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

omit [MeasurableSpace Ω] in
/-- A check on a finite diluted basis suffices for summability of the whole
signed extension. Only the dilution coefficient must be nonzero. -/
theorem summable_diluted {I : Type} [Fintype I] [DecidableEq I]
    (R : Vec I →ₗ[ℝ] (Ω → ℝ)) (z : I) {l : ℝ} (hl : l ≠ 0)
    (hs : ∀ i, Summable (R ((1-l) • unitVec z + l • unitVec i))) (v : Vec I) :
    Summable (R v) := by
  have hz : Summable (R (unitVec z)) := by
    simpa only [← add_smul, sub_add_cancel, one_smul] using hs z
  have he (i : I) : Summable (R (unitVec i)) := by
    have h := ((hs i).sub (hz.mul_left (1-l))).mul_left l⁻¹
    simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_sub_cancel_left, inv_mul_cancel_left₀ hl] using h
  have hv : v = ∑ i, v i • unitVec i := by
    funext j
    simp [Finset.sum_apply, unitVec, Pi.single_apply]
  rw [hv, map_sum]
  have h := summable_sum (s := Finset.univ) (f := fun i x => v i * R (unitVec i) x)
    (fun i _ => (he i).mul_left (v i))
  convert h using 1
  funext x
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Signed coordinate sums against an effect converge absolutely. -/
theorem summable_effect (hs : Summable f) (t : Effect Ω) :
    Summable (fun x => f x * t.val x) := by
  refine Summable.of_norm_bounded hs.norm ?_
  intro x
  rw [norm_mul, Real.norm_eq_abs (t.val x), abs_of_nonneg (t.property.2 x).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (t.property.2 x).2

/-- Extend a linear map into absolutely summable weights to one into
expectations. The weights for an arbitrary vector need not be positive. -/
def lift (R : V →ₗ[ℝ] (Ω → ℝ)) (hs : ∀ v, Summable (R v)) :
    V →ₗ[ℝ] (Effect Ω → ℝ) where
  toFun v t := ∑' x, R v x * t.val x
  map_add' v w := by
    funext t
    simp only [map_add, Pi.add_apply, add_mul]
    exact (summable_effect (hs v) t).tsum_add (summable_effect (hs w) t)
  map_smul' a v := by
    funext t
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

theorem lift_eq {R : V →ₗ[ℝ] (Ω → ℝ)} (hs : ∀ v, Summable (R v)) {v : V}
    (hp : ∀ x, 0 ≤ R v x) (hn : HasSum (R v) 1) :
    lift R hs v = avg (law (R v)) :=
  funext fun t => (avg_law hp hn t).tsum_eq

end Signed

variable [Countable Ω] [MeasurableSingletonClass Ω]

/-- A row-stochastic matrix on a countable space with measurable singletons. -/
def gate (K : Ω → Ω → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1) :
    Gate Ω where
  law x := law (K x)
  prob x := prob (hK x) (hn x)
  measurable _ := measurable_of_countable _

/-- A nonnegative array with summable row sums has the same total by columns.
This step controls the exchange of two unconditional sums over infinite sets. -/
theorem column_totals {X Y : Type*} {a : X → Y → ℝ} {r : X → ℝ} {c : Y → ℝ} {b : ℝ}
    (ha : ∀ x y, 0 ≤ a x y) (hr : ∀ x, HasSum (a x) (r x))
    (hc : ∀ y, HasSum (fun x => a x y) (c y)) (hb : HasSum r b) :
    HasSum c b := by
  have h : Summable (Function.uncurry a) := by
    refine (summable_prod_of_nonneg (fun p => ha p.1 p.2)).mpr ⟨fun x => (hr x).summable, ?_⟩
    simpa only [Function.uncurry_apply_pair, fun x => (hr x).tsum_eq] using hb.summable
  have hs : HasSum (fun p : Y × X => a p.2 p.1) b := by
    have h' : HasSum (Function.uncurry a) b := by
      rw [← (h.hasSum.prod_fiberwise hr).unique hb]
      exact h.hasSum
    exact (Equiv.prodComm Y X).hasSum_iff.mpr h'
  exact hs.prod_fiberwise hc

omit [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] in
/-- The post-state is automatically a probability vector. -/
theorem push_normalized (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1)
    (push : ∀ y, HasSum (fun x => p x * K x y) (v y)) :
    (∀ y, 0 ≤ v y) ∧ HasSum v 1 := by
  refine ⟨fun y => (push y).nonneg (fun x => mul_nonneg (hp x) (hK x y)), ?_⟩
  refine column_totals (a := fun x y => p x * K x y)
    (fun x y => mul_nonneg (hp x) (hK x y)) ?_ push hs
  intro x
  simpa only [mul_one] using (hn x).mul_left (p x)

/-- Lift column equations directly to the expectation of a pulled-back effect. -/
theorem push_sum (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1)
    (push : ∀ y, HasSum (fun x => p x * K x y) (v y)) (t : Effect Ω) :
    HasSum (fun y => v y * t.val y) (avg (law p) ((gate K hK hn).pull t)) := by
  refine column_totals (a := fun x y => p x * K x y * t.val y)
    (fun x y => mul_nonneg (mul_nonneg (hp x) (hK x y)) (t.property.2 y).1)
    ?_ (fun y => (push y).mul_right (t.val y)) (avg_law hp hs ((gate K hK hn).pull t))
  intro x
  refine ((avg_law (hK x) (hn x) t).mul_left (p x)).congr_fun ?_
  exact fun y => mul_assoc _ _ _

/-- A coordinate pushforward is an identity on all measurable effects. -/
theorem compose (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1)
    (push : ∀ y, HasSum (fun x => p x * K x y) (v y)) (t : Effect Ω) :
    avg (law p) ((gate K hK hn).pull t) = avg (law v) t := by
  obtain ⟨hv, hvs⟩ := push_normalized hp hs hK hn push
  exact (push_sum hp hs hK hn push t).unique (avg_law hv hvs t)

theorem compose_combo {I : Type*} [Fintype I] (w : I → ℝ) {q : I → Ω → ℝ}
    (hq : ∀ i x, 0 ≤ q i x) (hqs : ∀ i, HasSum (q i) 1)
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1)
    (push : ∀ y, HasSum (fun x => p x * K x y) (∑ i, w i * q i y)) (t : Effect Ω) :
    avg (law p) ((gate K hK hn).pull t) = ∑ i, w i * avg (law (q i)) t :=
  (push_sum hp hs hK hn push t).unique (combo_sum w hq hqs t)

/-- The two terms on the right may be signed. Their sums alone suffice.
This also covers identities specified in a signed linear extension. -/
theorem compose_split {q r : Ω → ℝ} {a b u w : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1)
    (push : ∀ y, HasSum (fun x => p x * K x y) (a * q y + b * r y)) (t : Effect Ω)
    (hu : HasSum (fun x => q x * t.val x) u)
    (hw : HasSum (fun x => r x * t.val x) w) :
    avg (law p) ((gate K hK hn).pull t) = a * u + b * w := by
  apply (push_sum hp hs hK hn push t).unique
  refine ((hu.mul_left a).add (hw.mul_left b)).congr_fun ?_
  intro y
  simp only [add_mul, mul_assoc]

/-- Binary mixtures cover the register/sink and sign/sink splits. -/
theorem compose_mix {q r : Ω → ℝ} {a b : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1)
    (hq : ∀ x, 0 ≤ q x) (hqs : HasSum q 1)
    (hr : ∀ x, 0 ≤ r x) (hrs : HasSum r 1)
    (push : ∀ y, HasSum (fun x => p x * K x y) (a * q y + b * r y)) (t : Effect Ω) :
    avg (law p) ((gate K hK hn).pull t) = a * avg (law q) t + b * avg (law r) t :=
  compose_split hp hs hK hn push t (avg_law hq hqs t) (avg_law hr hrs t)

theorem compose_event (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1)
    (push : ∀ y, HasSum (fun x => p x * K x y) (v y))
    (s : Set Ω) (hm : MeasurableSet s) :
    avg (law p) ((gate K hK hn).pull (Effect.hit s hm)) = (law v).real s := by
  rw [compose hp hs hK hn push, avg_hit]

/-- Singleton effects recover the column equations. -/
theorem compose_iff (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1)
    (hv : ∀ y, 0 ≤ v y) :
    (∀ t : Effect Ω, avg (law p) ((gate K hK hn).pull t) = avg (law v) t) ↔
      ∀ y, HasSum (fun x => p x * K x y) (v y) := by
  refine ⟨?_, fun push => compose hp hs hK hn push⟩
  intro h y
  let t := Effect.hit {y} (measurableSet_singleton y)
  have H := avg_law hp hs ((gate K hK hn).pull t)
  rw [h, show avg (law v) t = v y by
    rw [show t = Effect.hit {y} (measurableSet_singleton y) from rfl,
      avg_hit, real_singleton hv]] at H
  refine H.congr_fun ?_
  intro x
  change p x * K x y = p x * avg (law (K x)) (Effect.hit {y} (measurableSet_singleton y))
  rw [avg_hit, real_singleton (hK x)]

/-- A deterministic kernel is the ordinary Dirac gate at every input. -/
theorem law_point [DecidableEq Ω] (x : Ω) :
    law (fun y => if x = y then 1 else 0) = Measure.dirac x := by
  apply Measure.ext_of_singleton
  intro y
  rw [law_singleton, Measure.dirac_apply]
  by_cases he : x = y <;> simp [he]

/-- Every finite measure on this space is obtained by taking its singleton weights. -/
theorem law_coordinates (μ : Measure Ω) [IsFiniteMeasure μ] :
    law (fun x => μ.real {x}) = μ := by
  apply Measure.ext_of_singleton
  intro x
  rw [law_singleton, ofReal_measureReal]

theorem coordinates_normalized (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasSum (fun x => μ.real {x}) 1 := by
  have hi : Integrable (fun _ => (1:ℝ)) (law (fun x => μ.real {x})) := by
    rw [law_coordinates]
    exact integrable_const _
  unfold law at hi
  have he : (∫ _, (1:ℝ) ∂law (fun x => μ.real {x})) = 1 := by
    rw [law_coordinates]
    simp
  rw [← he]
  refine (hasSum_integral_measure hi).congr_fun ?_
  intro x
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal measureReal_nonneg,
    smul_eq_mul, mul_one]

/-- The matrix presentation covers all measurable gates on a countable space
with measurable singletons, including rows outside the support of any input. -/
theorem gate_surjective (G : Gate Ω) :
    ∃ (K : Ω → Ω → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hn : ∀ x, HasSum (K x) 1),
      gate K hK hn = G := by
  refine ⟨fun x y => (G.law x).real {y}, fun _ _ => measureReal_nonneg, ?_, ?_⟩
  · intro x
    have := G.prob x
    exact coordinates_normalized _
  · have he : (fun x => law (fun y => (G.law x).real {y})) = G.law := by
      funext x
      have := G.prob x
      exact law_coordinates _
    cases G
    simp only [gate, Gate.mk.injEq]
    exact he

end OC22.Atomic

#print axioms OC22.Atomic.prob
#print axioms OC22.Atomic.event
#print axioms OC22.Atomic.avg_law
#print axioms OC22.Atomic.avg_combo
#print axioms OC22.Atomic.summable_diluted
#print axioms OC22.Atomic.lift_eq
#print axioms OC22.Atomic.push_normalized
#print axioms OC22.Atomic.push_sum
#print axioms OC22.Atomic.compose
#print axioms OC22.Atomic.compose_split
#print axioms OC22.Atomic.compose_mix
#print axioms OC22.Atomic.compose_combo
#print axioms OC22.Atomic.compose_event
#print axioms OC22.Atomic.compose_iff
#print axioms OC22.Atomic.law_point
#print axioms OC22.Atomic.law_coordinates
#print axioms OC22.Atomic.coordinates_normalized
#print axioms OC22.Atomic.gate_surjective
