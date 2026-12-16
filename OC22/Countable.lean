import OC22.Measurable

/-! From a safe machine to normalized countable stochastic kernels.
The full common space has a register, four qubit sign labels and a sink. -/

noncomputable section
namespace OC22.Machine
open OC22.Tree
variable {A I : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
  (M : Machine A I)

def active : Vec I →ₗ[ℝ] (Site A I → ℝ) where
  toFun x := regLaw (M.register x)
  map_add' x y := by
    funext p
    rcases p with p|p <;> simp [regLaw]
  map_smul' c x := by
    funext p
    rcases p with p|p <;> simp [regLaw]

def Stoch {X : Type} (r : X → ℝ) := (∀ x, 0 ≤ r x) ∧ HasSum r 1

theorem active_prob {x : Vec I} (hx : Law x) (hs : M.Safe x) :
    Stoch (M.active x) := by
  refine ⟨?_, regLaw_normalized (M.normalized hx hs)⟩
  rintro (p|p)
  · exact M.positive hx hs p
  · exact le_rfl

omit [Fintype A] [Nonempty A] in
theorem sign_sum {x : Vec I} (hx : Law x) :
    ∑ b : Signs, M.signRow b x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, M.sign_formula hx, Profiles.g, sgn, ↓reduceIte,
    Bool.false_eq_true]
  ring

omit [Fintype A] [Nonempty A] in
theorem entry_zero {x : Vec I} (hx : Law x) :
    ∑ b : Signs, M.rows [] (.inl b) x = 1 := M.sign_sum hx

def resets (tag : Option A → I) (a : Option A) := M.register (M.seed (tag a))

def op (tag : Option A → I) (a : Option A) : Site A I → Site A I → ℝ :=
  channel (a.elim decoderBody letterBody) (M.resets tag a)

theorem stochastic (tag : Option A → I) (a : Option A) (x : Site A I) :
    Stoch (M.op tag a x) :=
  channel_stochastic _ (M.positive (M.seed_law _) (M.seed_safe _))
    (M.normalized (M.seed_law _) (M.seed_safe _)) x

theorem evolve (tag : Option A → I) (a : A) {x : Vec I}
    (hx : Law x) (hs : M.Safe x) (y : Site A I) :
    HasSum (fun u => M.active x u * M.op tag (some a) u y)
      (rate A * M.active (M.B a x) y + (1-rate A)*bypass sink y) := by
  have eq : (fun w i => M.rows (a::w) i x) = (fun w i => M.rows w i (M.B a x)) := by
    funext w i
    cases i <;> rfl
  have h := Tree.letter_action a _ (M.row_positive hx hs) (M.rows_sum hx)
    (M.resets tag (some a)) y
  rw [eq] at h
  exact h

theorem decode (tag : Option A → I) {x : Vec I}
    (hx : Law x) (hs : M.Safe x) (y : Site A I) :
    HasSum (fun u => M.active x u * M.op tag none u y)
      ((1/4)*signLaw (fun b => M.signRow b x) y + (1-1/4)*bypass sink y) :=
  Tree.decoder_action _ (M.row_positive hx hs) (M.rows_sum hx) (M.entry_zero hx)
    (M.resets tag none) y

theorem read (axis : Bool) {x : Vec I} (hx : Law x) (hs : M.Safe x) (e : Event I) :
    HasSum (fun u => M.active x u * response axis u e)
      (Sum.elim (fun i => (1/4)*x i + (1-1/4)/(Fintype.card I:ℝ)) (fun _ => 0) e) :=
  response_register axis _ (M.row_positive hx hs) (M.rows_sum hx) (M.entry_zero hx) e

/- Bounded effects evaluate linearly even on signed extrapolations.
We only start from summable normalized named basis laws. -/
variable [MeasurableSpace (Site A I)]

def pairing (x : Vec I) (t : Effect (Site A I)) (s : Site A I) :=
  M.active x s * t.val s

theorem pairable (x : Vec I) (t : Effect (Site A I)) : Summable (M.pairing x t) := by
  have hb (i : I) : Summable (M.pairing (M.seed i) t) := by
    have h := M.active_prob (M.seed_law i) (M.seed_safe i)
    apply Summable.of_nonneg_of_le _ _ h.2.summable
    · intro s
      exact mul_nonneg (h.1 s) (t.property.2 s).1
    · intro s
      exact mul_le_of_le_one_right (h.1 s) (t.property.2 s).2
  have hu (i : I) : Summable (M.pairing (unitVec i) t) := by
    have hz := hb M.z
    rw [seed_dead] at hz
    have hv := ((hb i).sub (hz.mul_left (1-M.l))).mul_left M.l⁻¹
    refine hv.congr ?_
    intro s
    simp only [pairing, seed, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [M.lo.ne']
    ring
  have hx : x = ∑ i, x i • unitVec i := by
    funext j
    simp [Finset.sum_apply, unitVec, Pi.single_apply]
  have eq : M.pairing x t = fun s => ∑ i, x i * M.pairing (unitVec i) t s := by
    funext s
    conv => lhs; rw [hx]
    simp [pairing, map_sum, Finset.sum_apply, Finset.sum_mul, mul_assoc]
  rw [eq]
  exact summable_sum (fun i _ => (hu i).mul_left (x i))

def assignment : Vec I →ₗ[ℝ] (Effect (Site A I) → ℝ) where
  toFun x t := ∑' s, M.pairing x t s
  map_add' x y := by
    ext t
    simp only [pairing, Pi.add_apply, map_add, add_mul]
    exact (M.pairable x t).tsum_add (M.pairable y t)
  map_smul' c x := by
    ext t
    simp only [pairing, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact tsum_mul_left

theorem pairing_sum (x : Vec I) (t : Effect (Site A I)) :
    HasSum (fun s => M.active x s * t.val s) (M.assignment x t) :=
  (M.pairable x t).hasSum

/- Evaluate a deterministic sign component without assuming finite support
of the register laws. -/
omit [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] in
theorem sign_average (r : OC22.Tree.Signs → ℝ) (t : Effect (Site A I)) :
    HasSum (fun s : Site A I => signLaw r s * t.val s)
      (∑ b, r b * t.val (.inr (some b))) := by
  let f : Site A I → ℝ := fun s => signLaw r s * t.val s
  have hl : HasSum (f ∘ Sum.inl) 0 := by
    refine hasSum_zero.congr_fun ?_
    intro s
    simp [Function.comp, f, signLaw]
  have hr := hasSum_fintype (f ∘ Sum.inr)
  have h := HasSum.sum hl hr
  simpa [f, Fintype.sum_option, signLaw] using h

omit [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] in
theorem sink_average (t : Effect (Site A I)) :
    HasSum (fun s => bypass sink s * t.val s) (t.val sink) := by
  classical
  refine (hasSum_ite_eq sink (t.val sink)).congr_fun ?_
  intro x
  by_cases h : x = sink
  · subst x; simp [bypass, kernel]
  · simp [bypass, kernel, h, Ne.symm h]

/-- Unconditional real sums of nonnegative terms implement composition.
The row and column equations are supplied as HasSum, including at the
sink. This theorem uses no finiteness of the label type. -/
theorem swap {X : Type} (p : X → ℝ) (K : X → X → ℝ)
    (f g v : X → ℝ) (b : ℝ)
    (hp : Stoch p) (hk : ∀ x, Stoch (K x))
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (row : ∀ x, HasSum (fun y => K x y * f y) (g x))
    (col : ∀ y, HasSum (fun x => p x * K x y) (v y))
    (hv : HasSum (fun y => v y * f y) b) :
    HasSum (fun x => p x * g x) b := by
  let G : X → X → ℝ := fun x y => p x * (K x y * f y)
  have hrow (x) : HasSum (G x) (p x * g x) := (row x).mul_left _
  have hcol (y) : HasSum (fun x => G x y) (v y * f y) := by
    refine ((col y).mul_right (f y)).congr_fun ?_
    intro x
    exact (mul_assoc _ _ _).symm
  have pg : Summable (fun x => p x * g x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hp.1 x) (hg x).1)
      (fun x => mul_le_of_le_one_right (hp.1 x) (hg x).2) hp.2.summable
  have whole : Summable (Function.uncurry G) := by
    refine (summable_prod_of_nonneg ?_).mpr ⟨fun x => (hrow x).summable, ?_⟩
    · rintro ⟨x,y⟩
      exact mul_nonneg (hp.1 x) (mul_nonneg ((hk x).1 y) (hf y))
    · simpa only [Function.uncurry_apply_pair, (hrow _).tsum_eq] using pg
  rw [pg.hasSum_iff]
  have hc := whole.tsum_comm
  simp_rw [fun x => (hrow x).tsum_eq, fun y => (hcol y).tsum_eq] at hc
  exact hc.symm.trans hv.tsum_eq

end OC22.Machine
#print axioms OC22.Machine.active_prob
#print axioms OC22.Machine.stochastic
#print axioms OC22.Machine.evolve
#print axioms OC22.Machine.decode
#print axioms OC22.Machine.read
#print axioms OC22.Machine.pairable
#print axioms OC22.Machine.pairing_sum
#print axioms OC22.Machine.swap

