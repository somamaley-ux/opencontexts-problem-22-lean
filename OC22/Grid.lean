import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OC22.Profiles

/-!
# Joint refinement of the action-error LP

The input to the integration argument is a joint representation on a measurable
type space with measurable equality, as obtained *after* the reduction to the
compact space in the paper. The hypotheses expose the two measures, their
first-marginal, diagonal and channel equations in test form, and the signed
test formulation of the action error. The chosen grid labels and measurable
barycentric decompositions are parameters. We do not assume finite support
of the joint measures. All integrals here are genuine real Bochner integrals.
-/

noncomputable section
namespace OC22.Grid

open MeasureTheory Finset

variable {S H I E J B : Type}

/-- `D h s` denotes the probability of selecting label h at type s. -/
structure Split [MeasurableSpace S] [Fintype H]
    (x : I → S → ℝ) (y : E → S → ℝ)
    (v : I → H → ℝ) (w : E → H → ℝ) (D : H → S → ℝ) (δ : ℝ) : Prop where
  measurable : ∀ h, Measurable (D h)
  positive : ∀ h s, 0 ≤ D h s
  norm : ∀ s, ∑ h, D h s = 1
  state : ∀ i s, ∑ h, v i h * D h s = x i s
  effect : ∀ e s, ∑ h, D h s * w e h = y e s
  mixed : ∀ i e s, ∑ h, v i h * D h s * w e h = x i s * y e s
  mesh : ∀ i h s, 0 < D h s → |v i h - x i s| ≤ δ

/-- Common coupling. Matching a label on the diagonal keeps the bypass strict. -/
def coupling [DecidableEq S] [DecidableEq H] (D : H → S → ℝ) (h g : H)
    (p : S × S) : ℝ :=
  if p.1 = p.2 then (if h = g then D h p.1 else 0) else D h p.1 * D g p.2

section Refinement
variable [MeasurableSpace S] [Fintype H] [DecidableEq S] [DecidableEq H]
    {x : I → S → ℝ} {y : E → S → ℝ} {v : I → H → ℝ}
    {w : E → H → ℝ} {D : H → S → ℝ} {δ : ℝ}

variable (r : Split x y v w D δ)
include r

omit [DecidableEq S] [DecidableEq H] in
theorem label_le_one (h : H) (s : S) : D h s ≤ 1 :=
  (single_le_sum (f := fun g => D g s) (fun g _ => r.positive g s) (mem_univ h)).trans_eq
    (r.norm s)

theorem coupling_positive (h g : H) (p : S × S) : 0 ≤ coupling D h g p := by
  unfold coupling
  split
  · split
    · apply r.positive
    · exact le_rfl
  · exact mul_nonneg (r.positive _ _) (r.positive _ _)

theorem coupling_rows (h : H) (p : S × S) : ∑ g, coupling D h g p = D h p.1 := by
  by_cases he : p.1 = p.2
  · simp [coupling, he]
  · simp only [coupling, ite_eq_right he, ← mul_sum, r.norm, mul_one]

theorem coupling_columns (g : H) (p : S × S) : ∑ h, coupling D h g p = D g p.2 := by
  by_cases he : p.1 = p.2
  · simp [coupling, he]
  · simp only [coupling, ite_eq_right he, ← sum_mul, r.norm, one_mul]

theorem coupling_bound (h g : H) (p : S × S) : |coupling D h g p| ≤ 1 := by
  rw [abs_of_nonneg (coupling_positive r h g p)]
  exact (single_le_sum (f := fun l => coupling D h l p)
    (fun l _ => coupling_positive r h l p) (mem_univ g)).trans
    ((coupling_rows r h p).le.trans (label_le_one r h p.1))

theorem coupling_moment (i : I) (e : E) (p : S × S) :
    ∑ h, ∑ g, v i h * coupling D h g p * w e g = x i p.1 * y e p.2 := by
  by_cases he : p.1 = p.2
  · simp [coupling, he, mul_ite, ite_mul, r.mixed]
  · simp only [coupling, ite_eq_right he]
    calc
      _ = ∑ h, v i h * D h p.1 * (∑ g, D g p.2 * w e g) := by
        simp only [mul_sum, mul_assoc]
      _ = _ := by rw [r.effect, ← sum_mul, r.state]

omit [DecidableEq S] [DecidableEq H] in
theorem label_error (i : I) (h : H) (s : S) :
    |v i h * D h s - x i s * D h s| ≤ δ * D h s := by
  rw [← sub_mul, abs_mul, abs_of_nonneg (r.positive h s)]
  rcases (r.positive h s).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_right (r.mesh i h s hp) hp.le

theorem coupling_error (i : I) (g : H) (p : S × S) :
    |(∑ h, v i h * coupling D h g p) - x i p.1 * D g p.2| ≤ δ * D g p.2 := by
  calc
    _ = |∑ h, (v i h - x i p.1) * coupling D h g p| := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, coupling_columns r]
    _ ≤ ∑ h, |(v i h - x i p.1) * coupling D h g p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h, δ * coupling D h g p := by
      apply sum_le_sum
      intro h _
      have hp := coupling_positive r h g p
      rw [abs_mul, abs_of_nonneg hp]
      rcases hp.eq_or_lt with he | ht
      · simp [← he]
      have dh : 0 < D h p.1 := by
        rcases (r.positive h p.1).eq_or_lt with hd | hd
        · simp [coupling, ← hd] at ht
        · exact hd
      exact mul_le_mul_of_nonneg_right (r.mesh i h p.1 dh) ht.le
    _ = _ := by rw [← mul_sum, coupling_columns r]

variable [MeasurableEq S]

theorem coupling_measurable (h g : H) : Measurable (coupling D h g) := by
  unfold coupling
  apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
  · by_cases he : h = g
    · simp only [he, ite_true]
      exact (r.measurable _).comp measurable_fst
    · simp only [ite_eq_right he]
      exact measurable_const
  · exact ((r.measurable _).comp measurable_fst).mul ((r.measurable _).comp measurable_snd)

end Refinement

/-- Integral form of the baseline and the uniform action bound.
The final hypothesis uses signed tests bounded by one, so its bound is twice TV.
No constraints are imposed on the second marginal other than the action tests. -/
structure Joint [MeasurableSpace S] [Fintype J] (M : Measure S) (F : J → Measure (S × S))
    (x : I → S → ℝ) (y : E → S → ℝ) (b : J) (C : B → J → ℝ)
    (P : I → J → E → ℝ) (A : J → I → I → Prop) (n d : ℝ) : Prop where
  mass : M.real Set.univ = n
  xMeas : ∀ i, Measurable (x i)
  xBound : ∀ i s, |x i s| ≤ 1
  state : ∀ i, ∫ s, x i s ∂M = 1
  row : ∀ j (u : S → ℝ), Measurable u → (∀ s, |u s| ≤ 1) →
    (∫ p, u p.1 ∂F j) = ∫ s, u s ∂M
  bypass : ∀ u, Measurable u → (∀ p, |u p| ≤ (1 : ℝ)) →
    (∫ p, u p ∂F b) = ∫ s, u (s,s) ∂M
  channel : ∀ a u, Measurable u → (∀ p, |u p| ≤ (1 : ℝ)) →
    ∑ j, C a j * (∫ p, u p ∂F j) = 0
  data : ∀ i j e, (∫ p, x i p.1 * y e p.2 ∂F j) = P i j e
  dNonneg : 0 ≤ d
  defect : ∀ j i k, A j i k → ∀ u : S → ℝ, Measurable u → (∀ s, |u s| ≤ 1) →
    |(∫ p, x i p.1 * u p.2 ∂F j) - (∫ s, x k s * u s ∂M)| ≤ 2 * d

/-- The finite LP in the grid theorem. The coordinates v and w are fixed. -/
structure LP [Fintype J] [Fintype H] [DecidableEq H]
    (v : I → H → ℝ) (w : E → H → ℝ) (b : J) (C : B → J → ℝ)
    (P : I → J → E → ℝ) (A : J → I → I → Prop) (m : H → ℝ)
    (f : J → H → H → ℝ) (d : ℝ) : Prop where
  mass : ∀ h, 0 ≤ m h
  flow : ∀ j h g, 0 ≤ f j h g
  state : ∀ i, ∑ h, v i h * m h = 1
  row : ∀ j h, ∑ g, f j h g = m h
  bypass : ∀ h g, f b h g = if h = g then m h else 0
  channel : ∀ a h g, ∑ j, C a j * f j h g = 0
  data : ∀ i j e, ∑ h, ∑ g, v i h * f j h g * w e g = P i j e
  dNonneg : 0 ≤ d
  defect : ∀ j i k, A j i k → ∑ g, |(∑ h, v i h * f j h g) - v k g * m g| ≤ 2 * d

def gridMass [MeasurableSpace S] (M : Measure S) (D : H → S → ℝ) (h : H) :=
  ∫ s, D h s ∂M

def gridFlow [MeasurableSpace S] [DecidableEq H] [DecidableEq S]
    (F : J → Measure (S × S)) (D : H → S → ℝ) (j : J) (h g : H) :=
  ∫ p, coupling D h g p ∂F j

private theorem int_one {T : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {f : T → ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ 1) : Integrable f μ := by
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by rw [Real.norm_eq_abs]; exact hb t)

private theorem integral_approx {T : Type} [MeasurableSpace T] {μ : Measure T}
    {a b c : T → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (h : ∀ t, |a t - b t| ≤ c t) :
    |(∫ t, a t ∂μ) - (∫ t, b t ∂μ)| ≤ ∫ t, c t ∂μ := by
  rw [← integral_sub ha hb]
  exact abs_integral_le_integral_abs.trans (integral_mono (ha.sub hb).abs hc h)

private theorem signed_test [Fintype H] (a : H → ℝ) (d : ℝ)
    (h : ∀ u : H → ℝ, (∀ g, |u g| ≤ 1) → (∑ g, u g * a g) ≤ d) :
    ∑ g, |a g| ≤ d := by
  let u := fun g => if 0 ≤ a g then (1 : ℝ) else -1
  have hu : ∀ g, |u g| ≤ 1 := by
    intro g
    unfold u
    split <;> simp
  apply le_trans _ (h u hu)
  apply sum_le_sum
  intro g _
  unfold u
  split
  next hh => simp [abs_of_nonneg hh]
  next hh => simp [abs_of_neg (lt_of_not_ge hh)]

section Integrate
variable [MeasurableSpace S] [MeasurableEq S] [Fintype H] [DecidableEq S] [DecidableEq H]
    [Fintype J] {M : Measure S} {F : J → Measure (S × S)}
    [IsFiniteMeasure M] [∀ j, IsFiniteMeasure (F j)]
    {x : I → S → ℝ} {y : E → S → ℝ} {v : I → H → ℝ}
    {w : E → H → ℝ} {D : H → S → ℝ} {δ n d : ℝ}
    {b : J} {C : B → J → ℝ} {P : I → J → E → ℝ} {A : J → I → I → Prop}

variable (r : Split x y v w D δ) (q : Joint M F x y b C P A n d)
include r

omit [MeasurableEq S] [DecidableEq S] [DecidableEq H] in
theorem label_bound (h : H) (s : S) : |D h s| ≤ 1 := by
  rw [abs_of_nonneg (r.positive h s)]
  exact label_le_one r h s

omit [Fintype J] in
theorem coupling_integrable (j : J) (h g : H) : Integrable (coupling D h g) (F j) :=
  int_one (coupling_measurable r h g) (coupling_bound r h g)

include q

omit [IsFiniteMeasure M] in
theorem data_exact (i : I) (j : J) (e : E) :
    ∑ h, ∑ g, v i h * gridFlow F D j h g * w e g = P i j e := by
  have hi : ∀ h g, Integrable (fun p => v i h * coupling D h g p * w e g) (F j) :=
    fun h g => ((coupling_integrable r j h g).const_mul _).mul_const _
  rw [← q.data]
  simp_rw [← coupling_moment r i e]
  rw [integral_finsetSum _ (fun h _ => integrable_finsetSum _ (fun g _ => hi h g))]
  apply sum_congr rfl
  intro h _
  rw [integral_finsetSum _ (fun g _ => hi h g)]
  simp only [gridFlow, integral_mul_const, integral_const_mul]

omit [MeasurableEq S] [DecidableEq S] [DecidableEq H] in
theorem random_label_contraction (j : J) (i k : I) (a : A j i k) :
    ∑ g, |(∫ p, x i p.1 * D g p.2 ∂F j) - (∫ s, x k s * D g s ∂M)| ≤ 2 * d := by
  apply signed_test
  intro u hu
  let z := fun s => ∑ g, u g * D g s
  have zm : Measurable z := Finset.measurable_sum _
    (fun g _ => measurable_const.mul (r.measurable g))
  have zb : ∀ s, |z s| ≤ 1 := by
    intro s
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq (r.norm s))
    intro g _
    rw [abs_mul, abs_of_nonneg (r.positive g s)]
    exact mul_le_of_le_one_left (r.positive g s) (hu g)
  have ha : ∀ g, Integrable (fun p : S × S => x i p.1 * D g p.2) (F j) := by
    intro g
    apply int_one (((q.xMeas i).comp measurable_fst).mul ((r.measurable g).comp measurable_snd))
    intro p
    change |x i p.1 * D g p.2| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (label_bound r g p.2)).trans (q.xBound i p.1)
  have hb : ∀ g, Integrable (fun s => x k s * D g s) M := by
    intro g
    apply int_one ((q.xMeas k).mul (r.measurable g))
    intro s
    change |x k s * D g s| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (label_bound r g s)).trans (q.xBound k s)
  have hd := (abs_le.mp (q.defect j i k a z zm zb)).2
  have reorder (s t : S) (l : I) :
      x l s * z t = ∑ g, u g * (x l s * D g t) := by
    unfold z
    rw [mul_sum]
    apply sum_congr rfl
    intro g _
    ring
  simp_rw [reorder] at hd
  rw [integral_finsetSum _ (fun g _ => (ha g).const_mul (u g)),
      integral_finsetSum _ (fun g _ => (hb g).const_mul (u g))] at hd
  simp only [integral_const_mul] at hd
  simpa only [mul_sub, sum_sub_distrib] using hd

omit [IsFiniteMeasure M] in
theorem output_error (j : J) (i : I) :
    ∑ g, |(∑ h, v i h * gridFlow F D j h g) - (∫ p, x i p.1 * D g p.2 ∂F j)| ≤ δ * n := by
  have hm : (F j).real Set.univ = n := by
    have h := q.row j (fun _ => 1) measurable_const (by simp)
    simpa only [integral_const, smul_eq_mul, mul_one, q.mass] using h
  have hd : ∀ g, Integrable (fun p : S × S => D g p.2) (F j) :=
    fun g => int_one ((r.measurable g).comp measurable_snd) (fun p => label_bound r g p.2)
  have ht : ∑ g, (∫ p, δ * D g p.2 ∂F j) = δ * n := by
    rw [← integral_finsetSum _ (fun g _ => (hd g).const_mul δ)]
    simp only [← mul_sum, r.norm, mul_one, integral_const, smul_eq_mul, hm, mul_comm n δ]
  apply le_trans _ ht.le
  apply sum_le_sum
  intro g _
  have ha : ∀ h, Integrable (fun p => v i h * coupling D h g p) (F j) :=
    fun h => (coupling_integrable r j h g).const_mul _
  have hb : Integrable (fun p : S × S => x i p.1 * D g p.2) (F j) := by
    apply int_one (((q.xMeas i).comp measurable_fst).mul ((r.measurable g).comp measurable_snd))
    intro p
    change |x i p.1 * D g p.2| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (label_bound r g p.2)).trans (q.xBound i p.1)
  have he := integral_approx (integrable_finsetSum univ (fun h _ => ha h))
    hb ((hd g).const_mul δ) (coupling_error r i g)
  rw [integral_finsetSum _ (fun h _ => ha h)] at he
  simpa only [gridFlow, integral_const_mul] using he

omit [MeasurableEq S] [DecidableEq S] [DecidableEq H] [∀ j, IsFiniteMeasure (F j)] in
theorem target_error (k : I) :
    ∑ g, |v k g * gridMass M D g - (∫ s, x k s * D g s ∂M)| ≤ δ * n := by
  have hd : ∀ g, Integrable (D g) M :=
    fun g => int_one (r.measurable g) (label_bound r g)
  have ht : ∑ g, (∫ s, δ * D g s ∂M) = δ * n := by
    rw [← integral_finsetSum _ (fun g _ => (hd g).const_mul δ)]
    simp only [← mul_sum, r.norm, mul_one, integral_const, smul_eq_mul, q.mass, mul_comm n δ]
  apply le_trans _ ht.le
  apply sum_le_sum
  intro g _
  have hb : Integrable (fun s => x k s * D g s) M := by
    apply int_one ((q.xMeas k).mul (r.measurable g))
    intro s
    change |x k s * D g s| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (label_bound r g s)).trans (q.xBound k s)
  have he := integral_approx ((hd g).const_mul (v k g))
    hb ((hd g).const_mul δ) (label_error r k g)
  simpa only [gridMass, integral_const_mul] using he

theorem action_error (j : J) (i k : I) (a : A j i k) :
    ∑ g, |(∑ h, v i h * gridFlow F D j h g) - v k g * gridMass M D g| ≤
      2 * (d + δ * n) := by
  let src := fun g => ∫ p, x i p.1 * D g p.2 ∂F j
  let dst := fun g => ∫ s, x k s * D g s ∂M
  have ht := add_le_add (output_error r q j i)
    (add_le_add (random_label_contraction r q j i k a) (target_error r q k))
  rw [← sum_add_distrib, ← sum_add_distrib] at ht
  refine le_trans ?_ (ht.trans (by linarith))
  apply sum_le_sum
  intro g _
  refine (abs_sub_le _ (src g) _).trans (add_le_add le_rfl ?_)
  refine (abs_sub_le _ (dst g) _).trans (add_le_add le_rfl ?_)
  exact (abs_sub_comm _ _).le

/-- Full measurable-to-finite construction, with simultaneous error d + δ*n. -/
theorem refine_joint (hδ : 0 ≤ δ) :
    LP v w b C P A (gridMass M D) (gridFlow F D) (d + δ * n) := by
  constructor
  · intro h
    exact integral_nonneg (fun s => r.positive h s)
  · intro j h g
    exact integral_nonneg (fun p => coupling_positive r h g p)
  · intro i
    have hi : ∀ h, Integrable (D h) M := fun h => int_one (r.measurable h) (label_bound r h)
    have he := q.state i
    simp_rw [← r.state i] at he
    rw [integral_finsetSum _ (fun h _ => (hi h).const_mul (v i h))] at he
    simpa only [gridMass, integral_const_mul] using he
  · intro j h
    unfold gridFlow gridMass
    rw [← integral_finsetSum _ (fun g _ => coupling_integrable r j h g)]
    simp_rw [coupling_rows r]
    exact q.row j (D h) (r.measurable h) (label_bound r h)
  · intro h g
    unfold gridFlow gridMass
    rw [q.bypass _ (coupling_measurable r h g) (coupling_bound r h g)]
    by_cases hg : h = g <;> simp [coupling, hg]
  · intro a h g
    exact q.channel a _ (coupling_measurable r h g) (coupling_bound r h g)
  · exact data_exact r q
  · have hn : 0 ≤ n := by rw [← q.mass]; exact ENNReal.toReal_nonneg
    exact add_nonneg q.dNonneg (mul_nonneg hδ hn)
  · exact action_error r q

end Integrate

section Reverse
variable [Fintype H] [DecidableEq H] [Fintype J]
    {v : I → H → ℝ} {w : E → H → ℝ} {d : ℝ}
    {b : J} {C : B → J → ℝ} {P : I → J → E → ℝ} {A : J → I → I → Prop}
    {m : H → ℝ} {f : J → H → H → ℝ}

/-- Complete even null rows. Incoming flow need not vanish at a null label. -/
def kernel (m : H → ℝ) (f : J → H → H → ℝ) (j : J) (h g : H) :=
  if m h = 0 then (if h = g then (1 : ℝ) else 0) else f j h g / m h

variable (l : LP v w b C P A m f d)
include l

theorem recover_flow (j : J) (h g : H) :
    m h * kernel m f j h g = f j h g := by
  unfold kernel
  split
  next hm =>
    have zero := (sum_eq_zero_iff_of_nonneg (s := univ) (fun g _ => l.flow j h g)).mp
      ((l.row j h).trans hm) g (mem_univ g)
    rw [hm, zero_mul, zero]
  next hm => exact mul_div_cancel₀ _ hm

theorem stochastic (cn : ∀ a, ∑ j, C a j = 0) :
    (∀ j h g, 0 ≤ kernel m f j h g) ∧
    (∀ j h, ∑ g, kernel m f j h g = 1) ∧
    (∀ h g, kernel m f b h g = if h = g then 1 else 0) ∧
    (∀ a h g, ∑ j, C a j * kernel m f j h g = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j h g
    unfold kernel
    split
    · split <;> norm_num
    · exact div_nonneg (l.flow j h g) (l.mass h)
  · intro j h
    by_cases hz : m h = 0
    · simp [kernel, hz]
    · apply mul_left_cancel₀ hz
      rw [mul_sum, mul_one]
      simp only [recover_flow l, l.row]
  · intro h g
    by_cases hz : m h = 0
    · simp [kernel, hz]
    · apply mul_left_cancel₀ hz
      rw [recover_flow l, l.bypass]
      simp [mul_ite]
  · intro a h g
    by_cases hz : m h = 0
    · simp only [kernel, hz, ↓reduceIte, ← sum_mul, cn, zero_mul]
    · apply mul_left_cancel₀ hz
      rw [mul_sum, mul_zero]
      simp_rw [mul_left_comm (m h) (C a _) (kernel m f _ h g), recover_flow l]
      exact l.channel a h g

theorem recover_actions (j : J) (i k : I) (a : A j i k) :
    ∑ g, |(∑ h, (v i h * m h) * kernel m f j h g) - v k g * m g| ≤ 2 * d := by
  simp only [mul_assoc, recover_flow l]
  exact l.defect j i k a

theorem recover_data (i : I) (j : J) (e : E) :
    ∑ h, ∑ g, (v i h * m h) * kernel m f j h g * w e g = P i j e := by
  simp_rw [mul_assoc (v i _) (m _) (kernel m f j _ _), recover_flow l]
  exact l.data i j e

theorem recover_preparations [Fintype I] (hv : ∀ i h, 0 ≤ v i h)
    (L : I → ℝ) (he : ∀ h, ∑ i, L i * v i h = 0) :
    (∀ i h, 0 ≤ v i h * m h) ∧ (∀ i, ∑ h, v i h * m h = 1) ∧
    (∀ h, ∑ i, L i * (v i h * m h) = 0) := by
  refine ⟨fun i h => mul_nonneg (hv i h) (l.mass h), l.state, ?_⟩
  intro h
  simp only [← mul_assoc, ← sum_mul, he, zero_mul]

theorem total_mass [Fintype I] (hv : ∀ h, ∑ i, v i h = 1) :
    ∑ h, m h = (Fintype.card I : ℝ) := by
  calc
    _ = ∑ h, ∑ i, v i h * m h := by simp only [← sum_mul, hv, one_mul]
    _ = _ := by rw [sum_comm]; simp [l.state]

omit l [DecidableEq H] in
private theorem signed_sum_bound (a u : H → ℝ) (hu : ∀ h, |u h| ≤ 1) :
    |∑ h, a h * u h| ≤ ∑ h, |a h| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro h _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu h)

theorem recover_signed (j : J) (i k : I) (a : A j i k)
    (u : H → ℝ) (hu : ∀ h, |u h| ≤ 1) :
    |(∑ h, ∑ g, f j h g * (v i h * u g)) - (∑ g, m g * (v k g * u g))| ≤ 2 * d := by
  have h0 := (signed_sum_bound (fun g => (∑ h, v i h * f j h g) - v k g * m g)
    u hu).trans (l.defect j i k a)
  rw [sum_comm]
  simp only [sub_mul, sum_sub_distrib, sum_mul] at h0
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h0

end Reverse

section Atomic
variable [MeasurableSpace S] [Fintype H]

/-- Atomic embedding of finite flows into the original measurable type space. -/
def atoms (points : H → S) (m : H → ℝ) : Measure S :=
  ∑ h, ENNReal.ofReal (m h) • Measure.dirac (points h)

theorem atoms_integral [MeasurableSingletonClass S] (points : H → S)
    {m : H → ℝ} (hm : ∀ h, 0 ≤ m h) (u : S → ℝ) :
    (∫ s, u s ∂atoms points m) = ∑ h, m h * u (points h) := by
  unfold atoms
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro h _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm h), smul_eq_mul]
  · intro h _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem atoms_finite (points : H → S) (m : H → ℝ) : IsFiniteMeasure (atoms points m) := by
  unfold atoms
  let hh : ∀ h, IsFiniteMeasure (ENNReal.ofReal (m h) • Measure.dirac (points h)) :=
    fun h => by
      constructor
      simp
  infer_instance

def edges (points : H → S) (f : J → H → H → ℝ) (j : J) : Measure (S × S) :=
  atoms (fun p : H × H => (points p.1, points p.2)) (fun p => f j p.1 p.2)

theorem edges_integral [MeasurableSingletonClass S] (points : H → S)
    {f : J → H → H → ℝ} (hf : ∀ j h g, 0 ≤ f j h g) (j : J) (u : S × S → ℝ) :
    (∫ p, u p ∂edges points f j) = ∑ h, ∑ g, f j h g * u (points h, points g) := by
  unfold edges
  rw [atoms_integral (m := fun p : H × H => f j p.1 p.2) _ (fun p => hf j p.1 p.2),
    Fintype.sum_prod_type]

end Atomic

section Embed
variable [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype I] [Fintype J] [Fintype H] [DecidableEq H]
    {x : I → S → ℝ} {y : E → S → ℝ} {v : I → H → ℝ}
    {w : E → H → ℝ} {d : ℝ}
    {b : J} {C : B → J → ℝ} {P : I → J → E → ℝ} {A : J → I → I → Prop}
    {m : H → ℝ} {f : J → H → H → ℝ}

/-- Embedding a grid certificate as an actual pair of finite atomic measures.
Distinct labels can coincide in the type space. No injectivity is needed. -/
theorem embed_grid (points : H → S)
    (xm : ∀ i, Measurable (x i)) (xb : ∀ i s, |x i s| ≤ 1)
    (ex : ∀ i h, x i (points h) = v i h) (ey : ∀ e h, y e (points h) = w e h)
    (hv : ∀ h, ∑ i, v i h = 1) (l : LP v w b C P A m f d) :
    Joint (atoms points m) (edges points f) x y b C P A (Fintype.card I) d := by
  constructor
  · have he := atoms_integral points l.mass (fun _ => (1 : ℝ))
    simpa only [integral_const, smul_eq_mul, mul_one, total_mass l hv] using he
  · exact xm
  · exact xb
  · intro i
    rw [atoms_integral points l.mass]
    simpa only [ex, mul_comm] using l.state i
  · intro j u _ _
    rw [edges_integral points l.flow, atoms_integral points l.mass]
    simp only [← sum_mul, l.row]
  · intro u _ _
    rw [edges_integral points l.flow, atoms_integral points l.mass]
    simp [l.bypass, ite_mul]
  · intro a u _ _
    simp_rw [edges_integral points l.flow]
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro h _
    rw [sum_comm]
    simp only [← sum_mul, l.channel, zero_mul, sum_const_zero]
  · intro i j e
    rw [edges_integral points l.flow]
    simp only [ex, ey, mul_left_comm (f j _ _) (v i _) _, ← mul_assoc]
    exact l.data i j e
  · exact l.dNonneg
  · intro j i k a u _ hu
    rw [edges_integral points l.flow, atoms_integral points l.mass]
    simp only [ex]
    exact recover_signed l j i k a (fun h => u (points h)) (fun h => hu _)
end Embed

section Products

/-- Product labeling from the two separate barycentric decompositions.
The mesh condition is required on the preparation side only. -/
theorem product_split {V W : Type} [Fintype V] [Fintype W] [MeasurableSpace S]
    (x : I → S → ℝ) (y : E → S → ℝ) (v : I → V → ℝ) (w : E → W → ℝ)
    (a : V → S → ℝ) (b : W → S → ℝ) (δ : ℝ)
    (am : ∀ h, Measurable (a h)) (bm : ∀ g, Measurable (b g))
    (ap : ∀ h s, 0 ≤ a h s) (bp : ∀ g s, 0 ≤ b g s)
    (an : ∀ s, ∑ h, a h s = 1) (bn : ∀ s, ∑ g, b g s = 1)
    (ax : ∀ i s, ∑ h, v i h * a h s = x i s)
    (by' : ∀ e s, ∑ g, b g s * w e g = y e s)
    (mesh : ∀ i h s, 0 < a h s → |v i h - x i s| ≤ δ) :
    Split x y (fun i (l : V × W) => v i l.1) (fun e l => w e l.2)
      (fun l s => a l.1 s * b l.2 s) δ := by
  refine ⟨fun l => (am l.1).mul (bm l.2), fun l s => mul_nonneg (ap _ _) (bp _ _),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, bn, mul_one, an]
  · intro i s
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, bn, mul_one, ax]
  · intro e s
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← mul_sum, by', ← sum_mul, an, one_mul]
  · intro i e s
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← mul_sum, by']
    simp only [← mul_assoc, ← sum_mul, ax]
  · intro i l s hp
    apply mesh
    rcases (ap l.1 s).eq_or_lt with he | ht
    · simp [← he] at hp
    · exact ht

end Products

/-- Numeric data and coordinates on a given type space S. The identity equations
for preparations and responses are encoded by the choice of this space. -/
structure Problem (S I E J B : Type) [MeasurableSpace S] [Fintype I] where
  x : I → S → ℝ
  y : E → S → ℝ
  b : J
  C : B → J → ℝ
  P : I → J → E → ℝ
  A : J → I → I → Prop
  xm : ∀ i, Measurable (x i)
  xb : ∀ i s, |x i s| ≤ 1
  xn : ∀ s, ∑ i, x i s = 1

/-- One pair of measure families. A topology is required only for attainment. -/
structure Pair (S J : Type) [MeasurableSpace S] where
  M : Measure S
  F : J → Measure (S × S)
  mf : IsFiniteMeasure M
  ff : ∀ j, IsFiniteMeasure (F j)

namespace Problem

variable [MeasurableSpace S] [Fintype I] [Fintype J] (T : Problem S I E J B)

def sublevel (d : ℝ) : Set (Pair S J) :=
  {z | Joint z.M z.F T.x T.y T.b T.C T.P T.A (Fintype.card I) d}

def rates : Set ℝ := {d | (T.sublevel d).Nonempty}

def gridRates [Fintype H] [DecidableEq H] (points : H → S) : Set ℝ :=
  {d | ∃ m f, LP (fun i h => T.x i (points h)) (fun e h => T.y e (points h))
    T.b T.C T.P T.A m f d}

def mesh [Fintype H] (points : H → S) (δ : ℝ) : Prop :=
  ∃ D, Split T.x T.y (fun i h => T.x i (points h))
    (fun e h => T.y e (points h)) D δ

theorem monotone_sublevel : Monotone T.sublevel := by
  intro d e h z hz
  change Joint _ _ _ _ _ _ _ _ _ _ at hz
  exact { hz with dNonneg := hz.dNonneg.trans h,
                  defect := fun j i k a u um ub =>
                    (hz.defect j i k a u um ub).trans (by linarith) }

theorem rates_nonneg {d : ℝ} (hd : d ∈ T.rates) : 0 ≤ d := by
  obtain ⟨z, hz⟩ := hd
  exact hz.dNonneg

theorem rates_lower : BddBelow T.rates :=
  ⟨0, fun _ hd => T.rates_nonneg hd⟩

/-- Compact attainment. The topology of joint measures enters precisely through
closedness and compactness of the sublevels, not through an assumed minimizer. -/
theorem attain [TopologicalSpace (Pair S J)]
    (hc : ∀ d, IsClosed (T.sublevel d)) (hk : ∀ d, IsCompact (T.sublevel d))
    (feas : T.rates.Nonempty) : IsLeast T.rates (sInf T.rates) := by
  let a := sInf T.rates
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ep : ∀ n, 0 < eps n := fun n => one_div_pos.mpr (by positivity)
  let sets := fun n => T.sublevel (a + eps n)
  have down : ∀ n, sets (n+1) ⊆ sets n := by
    intro n
    apply T.monotone_sublevel
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (by rw [Nat.cast_add, Nat.cast_one]; linarith))
  have ne : ∀ n, (sets n).Nonempty := by
    intro n
    obtain ⟨d, hd, hd'⟩ := exists_lt_of_csInf_lt feas (lt_add_of_pos_right a (ep n))
    obtain ⟨z,hz⟩ := hd
    exact ⟨z,T.monotone_sublevel hd'.le hz⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    sets down ne (hk _) (fun n => hc _)
  have hz' : ∀ n, Joint z.M z.F T.x T.y T.b T.C T.P T.A
      (Fintype.card I) (a + eps n) := Set.mem_iInter.mp hz
  refine ⟨⟨z, ?_⟩,fun _ hd => csInf_le T.rates_lower hd⟩
  have amin : 0 ≤ a := le_csInf feas (fun _ hd => T.rates_nonneg hd)
  refine { (hz' 0) with dNonneg := amin, defect := ?_ }
  intro j i k act u hm hb
  let diff := |(∫ p, T.x i p.1 * u p.2 ∂z.F j) - (∫ s, T.x k s * u s ∂z.M)|
  change diff ≤ 2 * a
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < diff / 2 - a by linarith)
  have he : diff ≤ 2 * (a + eps n) := (hz' n).defect j i k act u hm hb
  change eps n < _ at hn
  linarith

section Compare
variable [Fintype H] [DecidableEq H] [MeasurableEq S]

theorem grid_subset (points : H → S) : T.gridRates points ⊆ T.rates := by
  rintro d ⟨m,f,l⟩
  exact ⟨⟨atoms points m, edges points f, atoms_finite _ _, fun _ => atoms_finite _ _⟩,
    embed_grid points T.xm T.xb (fun _ _ => rfl) (fun _ _ => rfl)
      (fun h => T.xn (points h)) l⟩

theorem grid_shift {points : H → S} {δ d : ℝ} (hδ : 0 ≤ δ)
    (split : T.mesh points δ) (hd : d ∈ T.rates) :
    d + δ * (Fintype.card I : ℝ) ∈ T.gridRates points := by
  classical
  obtain ⟨z,hz⟩ := hd
  obtain ⟨D,r⟩ := split
  let fi := z.mf
  let fj := z.ff
  exact ⟨gridMass z.M D, gridFlow z.F D, refine_joint r hz hδ⟩

/-- With arbitrary slack at a single resolution, the LP tests the baseline. -/
theorem baseline_iff {points : H → S} {δ : ℝ} (hδ : 0 ≤ δ) (split : T.mesh points δ) :
    T.rates.Nonempty ↔ (T.gridRates points).Nonempty := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨_, T.grid_shift hδ split hd⟩
  · rintro ⟨d,hd⟩
    exact ⟨d,T.grid_subset points hd⟩

/-- General error estimate, with no attainment assumption on either side. -/
theorem infimum_bounds {points : H → S} {δ : ℝ} (hδ : 0 ≤ δ)
    (split : T.mesh points δ) (feas : T.rates.Nonempty) :
    sInf (T.gridRates points) - δ * (Fintype.card I : ℝ) ≤ sInf T.rates ∧
      sInf T.rates ≤ sInf (T.gridRates points) := by
  have lower : BddBelow (T.gridRates points) :=
    ⟨0, fun _ hd => T.rates_nonneg (T.grid_subset points hd)⟩
  constructor
  · apply le_csInf feas
    intro d hd
    exact sub_le_iff_le_add.mpr (csInf_le lower (T.grid_shift hδ split hd))
  · apply le_csInf ((T.baseline_iff hδ split).mp feas)
    exact fun _ hd => csInf_le T.rates_lower (T.grid_subset points hd)

/-- Theorem 2 with the article's constants, for positive resolution N. -/
theorem theorem_two {points : H → S} {N : ℕ} (hN : 0 < N)
    (split : T.mesh points (1 / (N : ℝ))) :
    (T.rates.Nonempty ↔ (T.gridRates points).Nonempty) ∧
    (T.rates.Nonempty →
      sInf (T.gridRates points) - (Fintype.card I : ℝ) / N ≤ sInf T.rates ∧
      sInf T.rates ≤ sInf (T.gridRates points)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hδ := (one_div_pos.mpr hn).le
  refine ⟨T.baseline_iff hδ split, fun h => ?_⟩
  have hm : 1 / (N : ℝ) * (Fintype.card I : ℝ) = (Fintype.card I : ℝ) / N := by
    rw [div_mul_eq_mul_div, one_mul]
  simpa only [hm] using T.infimum_bounds hδ split h

end Compare

section Criterion
variable [MeasurableEq S] {L : ℕ → Type}
    [∀ N, Fintype (L N)] [∀ N, DecidableEq (L N)]
    (points : ∀ N, L N → S)
    (splits : ∀ N, 0 < N → T.mesh (points N) (1 / (N : ℝ)))

include splits

theorem zero_inf_iff (feas : T.rates.Nonempty) :
    sInf T.rates = 0 ↔ ∀ N : ℕ, 0 < N →
      sInf (T.gridRates (points N)) ≤ (Fintype.card I : ℝ) / N := by
  constructor
  · intro hz N hn
    have h := ((T.theorem_two hn (splits N hn)).2 feas).1
    exact sub_nonpos.mp (hz ▸ h)
  · intro ha
    have hnn := le_csInf feas (fun d hd => T.rates_nonneg hd)
    apply le_antisymm _ hnn
    by_contra! hp
    obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card I : ℝ) / sInf T.rates)
    have hn : 0 < (N : ℝ) := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hp.le) hN
    have hn' : 0 < N := by exact_mod_cast hn
    have hs := ((T.theorem_two hn' (splits N hn')).2 feas).2.trans (ha N hn')
    have hlt := (div_lt_iff₀ hp).mp hN
    rw [le_div_iff₀ hn, mul_comm] at hs
    exact (not_lt_of_ge hs) hlt

/-- Exact criterion. The premise of baseline feasibility avoids using the
real infimum of an empty set as if it were positive infinity. -/
theorem exact_criterion [TopologicalSpace (Pair S J)]
    (hc : ∀ d, IsClosed (T.sublevel d)) (hk : ∀ d, IsCompact (T.sublevel d))
    (feas : T.rates.Nonempty) :
    0 ∈ T.rates ↔ ∀ N : ℕ, 0 < N →
      sInf (T.gridRates (points N)) ≤ (Fintype.card I : ℝ) / N := by
  rw [← T.zero_inf_iff points splits feas]
  constructor
  · intro h
    exact le_antisymm (csInf_le T.rates_lower h) (le_csInf feas (fun _ hd => T.rates_nonneg hd))
  · intro h
    rw [← h]
    exact (T.attain hc hk feas).1

/-- Equivalent criterion directly in terms of finite witnesses. It works
also for an empty baseline, without assuming a solver or LP attainment. -/
theorem certificate_criterion [TopologicalSpace (Pair S J)]
    (hc : ∀ d, IsClosed (T.sublevel d)) (hk : ∀ d, IsCompact (T.sublevel d)) :
    0 ∈ T.rates ↔ ∀ N : ℕ, 0 < N →
      ((Fintype.card I : ℝ) / N) ∈ T.gridRates (points N) := by
  constructor
  · intro hz N hn
    have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
    have h := T.grid_shift (one_div_pos.mpr hn').le (splits N hn) hz
    simpa only [zero_add, div_mul_eq_mul_div, one_mul] using h
  · intro h
    have feas : T.rates.Nonempty := ⟨_, T.grid_subset _ (h 1 Nat.one_pos)⟩
    apply (T.exact_criterion points splits hc hk feas).mpr
    intro N hn
    have lo : BddBelow (T.gridRates (points N)) :=
      ⟨0, fun _ hd => T.rates_nonneg (T.grid_subset _ hd)⟩
    exact csInf_le lo (h N hn)

end Criterion

end Problem

#print axioms product_split
#print axioms refine_joint
#print axioms stochastic
#print axioms recover_data
#print axioms recover_actions
#print axioms recover_preparations
#print axioms embed_grid
#print axioms Problem.attain
#print axioms Problem.theorem_two
#print axioms Problem.exact_criterion
#print axioms Problem.certificate_criterion

end OC22.Grid

