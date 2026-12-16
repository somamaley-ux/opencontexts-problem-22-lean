import OC22.Source

/-!
# Rejecting coordinates for distinct channel resets

The original coordinates receive no mass from the new ones. A new
coordinate is available for each letter and one for an optional fresh decoder reset. Every new
coordinate is absorbing and has output zero. Both normalization arguments
apply to arbitrary mixtures, including laws supported on both summands.
-/

noncomputable section
namespace OC22.Padding

variable {A I J : Type}

/-- Copy the old vector and initialize all new coordinates to zero. -/
def extend (J : Type) (v : Vec I) : Vec (I ⊕ J) := Sum.elim v (fun _ => 0)

def old (I J : Type) : Vec (I ⊕ J) →ₗ[ℝ] Vec I :=
  LinearMap.pi fun i => LinearMap.proj (.inl i)

/-- Block diagonal extension by the identity. -/
def block (J : Type) (F : Vec I →ₗ[ℝ] Vec I) : Vec (I ⊕ J) →ₗ[ℝ] Vec (I ⊕ J) :=
  LinearMap.pi fun k => match k with
    | .inl i => (LinearMap.proj i).comp (F.comp (old I J))
    | .inr j => LinearMap.proj (.inr j)

@[simp] theorem old_extend (v : Vec I) : old I J (extend J v) = v := rfl

@[simp] theorem block_extend (F : Vec I →ₗ[ℝ] Vec I) (v : Vec I) :
    block J F (extend J v) = extend J (F v) := by
  funext x
  cases x <;> rfl

theorem extend_law [Fintype I] [Fintype J] {v : Vec I} (h : Law v) :
    Law (extend J v) := by
  constructor
  · rintro (i|j)
    · exact h.1 i
    · exact le_rfl
  · simpa [extend, Fintype.sum_sum_type] using h.2

section basis

variable [DecidableEq I] [DecidableEq J]

theorem old_left (i : I) : old I J (unitVec (.inl i)) = unitVec i := by
  funext k
  change unitVec (Sum.inl i : I ⊕ J) (.inl k) = unitVec i k
  simp [unitVec, Pi.single_apply]

theorem old_right (j : J) : old I J (unitVec (.inr j)) = 0 := by
  funext k
  change unitVec (Sum.inr j : I ⊕ J) (.inl k) = 0
  simp [unitVec]

theorem extend_unit (i : I) :
    extend J (unitVec i) = unitVec (.inl i) := by
  funext x
  rcases x with i'|j
  · exact congrFun (old_left (J := J) i).symm i'
  · simp [extend, unitVec]

theorem block_left (F : Vec I →ₗ[ℝ] Vec I) (i : I) :
    block J F (unitVec (.inl i)) = extend J (F (unitVec i)) := by
  rw [← extend_unit, block_extend]

theorem block_right (F : Vec I →ₗ[ℝ] Vec I) (j : J) :
    block J F (unitVec (.inr j)) = unitVec (.inr j) := by
  funext x
  rcases x with i|k
  · change F (old I J (unitVec (.inr j))) i = unitVec (Sum.inr j : I ⊕ J) (.inl i)
    rw [old_right, map_zero]
    simp [unitVec]
  · rfl

variable [Fintype I]

private theorem expansion (v : Vec I) : v = ∑ i, v i • unitVec i := by
  funext j
  simp [Finset.sum_apply, unitVec, Pi.single_apply]

private theorem columns_law (F : Vec I →ₗ[ℝ] Vec I)
    (hc : ∀ i, Law (F (unitVec i))) (v : Vec I) (h : Law v) : Law (F v) := by
  rw [expansion v, map_sum]
  constructor
  · intro i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (h.1 k) ((hc k).1 i))
  · rw [map_sum]
    simp only [map_smul, fun i => (hc i).2, smul_eq_mul, mul_one]
    simpa only [weight_apply] using h.2

private theorem columns_bounds (F : Vec I →ₗ[ℝ] ℝ)
    (hc : ∀ i, 0 ≤ F (unitVec i) ∧ F (unitVec i) ≤ 1)
    (v : Vec I) (h : Law v) : 0 ≤ F v ∧ F v ≤ 1 := by
  rw [expansion v, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (h.1 k) (hc k).1), ?_⟩
  calc
    _ ≤ ∑ i, v i := Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (h.1 i) (hc i).2
    _ = 1 := by simpa only [weight_apply] using h.2

end basis

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def pad (M : Machine A I) : Machine A (I ⊕ Option A) where
  z := .inl M.z
  l := M.l
  lo := M.lo
  hi := M.hi
  B a := block (Option A) (M.B a)
  prob a := by
    apply columns_law
    rintro (i | j)
    · rw [block_left]
      exact extend_law (M.prob a _ (unit_law i))
    · rw [block_right]
      exact unit_law _
  dead a := by rw [block_left, M.dead, extend_unit]
  f := M.f.comp (old I (Option A))
  valid := by
    apply columns_bounds
    rintro (i | j)
    · rw [LinearMap.comp_apply, old_left]
      exact M.valid _ (unit_law i)
    · rw [LinearMap.comp_apply, old_right, map_zero]
      exact ⟨le_rfl, zero_le_one⟩
  reject := by rw [LinearMap.comp_apply, old_left, M.reject]
  r := extend (Option A) M.r
  start := extend_law M.start

theorem run_extend (M : Machine A I) (w : List A) (v : Vec I) :
    (pad M).run w (extend (Option A) v) = extend (Option A) (M.run w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    rw [Machine.first, Machine.first]
    change (pad M).run w (block (Option A) (M.B a) (extend (Option A) v)) = _
    rw [block_extend, ih]

theorem score_eq (M : Machine A I) (w : List A) :
    (pad M).f ((pad M).run w (pad M).r) = M.f (M.run w M.r) := by
  change (pad M).f ((pad M).run w (extend (Option A) M.r)) = _
  rw [run_extend]
  rfl

theorem safe_iff (M : Machine A I) : (pad M).Safe (pad M).r ↔ M.Safe M.r := by
  unfold Machine.Safe
  simp only [score_eq]
  rfl

def tag (I : Type) {A : Type} : Option A → I ⊕ Option A := Sum.inr

theorem tag_injective (I A : Type) : Function.Injective (tag I (A := A)) :=
  Sum.inr_injective

theorem tag_ne_dead (M : Machine A I) (t : Option A) : tag I t ≠ (pad M).z := by
  exact Sum.inr_ne_inl

theorem tag_fixed (M : Machine A I) (a : A) (t : Option A) :
    (pad M).B a (unitVec (tag I t)) = unitVec (tag I t) :=
  block_right (M.B a) t

theorem tag_reject (M : Machine A I) (t : Option A) :
    (pad M).f (unitVec (tag I t)) = 0 := by
  change M.f (old I (Option A) (unitVec (.inr t))) = 0
  rw [old_right, map_zero]

theorem tag_run (M : Machine A I) (w : List A) (t : Option A) :
    (pad M).run w (unitVec (tag I t)) = unitVec (tag I t) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Machine.first, tag_fixed, ih]

theorem register_iff [Nonempty A] (M : Machine A I) :
    Nonempty (pad M).RegisterModel ↔ Nonempty M.RegisterModel := by
  rw [Machine.register_iff, Machine.register_iff, safe_iff]

theorem source_iff (T : Source.Tiles A) :
    (pad (Source.machine T)).Safe (pad (Source.machine T)).r ↔ ¬ Source.PCP T :=
  (safe_iff _).trans (Source.safe_iff T)

theorem source_size (A : Type) [Fintype A] :
    Fintype.card (Source.State ⊕ Option A) = 66 + Fintype.card A := by
  rw [Fintype.card_sum, Source.state_count, Fintype.card_option]
  omega

end OC22.Padding
end

namespace OC22.Padding

/-! Executable padding on finite rational data. The first coordinate
after a letter in `trans` is the input state, the second its destination.
The rejecting coordinate is carried explicitly. -/

structure Code (A I : Type) where
  dead : I
  init : I → ℚ
  trans : A → I → I → ℚ
  out : I → ℚ
  cut : ℚ

variable {A I : Type}

def padCode [DecidableEq A] (d : Code A I) : Code A (I ⊕ Option A) where
  dead := .inl d.dead
  init := Sum.elim d.init fun _ => 0
  trans a i j := match i, j with
    | .inl x, .inl y => d.trans a x y
    | .inr x, .inr y => if y = x then 1 else 0
    | _, _ => 0
  out := Sum.elim d.out fun _ => 0
  cut := d.cut

def sourceCode (d : Source.DataQ A) : Code A Source.State where
  dead := none
  init := d.init
  trans := d.trans
  out := d.out
  cut := d.cut

def Encodes [Fintype I] [DecidableEq I] (d : Code A I) (M : Machine A I) : Prop :=
  M.z = d.dead ∧ (d.cut : ℝ) = M.l ∧ (∀ x, (d.init x : ℝ) = M.r x) ∧
  (∀ a x y, (d.trans a x y : ℝ) = M.B a (unitVec x) y) ∧
  (∀ x, (d.out x : ℝ) = M.f (unitVec x))

theorem sourceCode_correct {d : Source.DataQ A} {M : Machine A Source.State}
    (h : Source.Presents d M) : Encodes (sourceCode d) M := h

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem padCode_correct {d : Code A I} {M : Machine A I} (h : Encodes d M) :
    Encodes (padCode d) (pad M) := by
  rcases h with ⟨hz, hl, hr, hB, hf⟩
  refine ⟨congrArg Sum.inl hz, hl, ?_, ?_, ?_⟩
  · rintro (i | t)
    · exact hr i
    · exact Rat.cast_zero
  · intro a x y
    change _ = block (Option A) (M.B a) (unitVec x) y
    cases x with
    | inl i =>
      rw [block_left]
      cases y with
      | inl j => exact hB a i j
      | inr t => exact Rat.cast_zero
    | inr t =>
      rw [block_right]
      cases y with
      | inl j => simp [padCode, unitVec]
      | inr u => by_cases hu : u = t <;> simp [padCode, unitVec, hu]
  · intro x
    change _ = M.f (old I (Option A) (unitVec x))
    cases x with
    | inl i =>
      rw [old_left]
      exact hf i
    | inr t =>
      rw [old_right, map_zero]
      exact Rat.cast_zero

/-- Both the original and the padded machine use exact rational data. -/
theorem padded_compiler (T : Source.Tiles A) :
    Encodes (padCode (sourceCode (Source.compile T))) (pad (Source.machine T)) :=
  padCode_correct (sourceCode_correct (Source.compile_correct T))

end OC22.Padding

#print axioms OC22.Padding.pad
#print axioms OC22.Padding.safe_iff
#print axioms OC22.Padding.tag_injective
#print axioms OC22.Padding.tag_reject
#print axioms OC22.Padding.tag_run
#print axioms OC22.Padding.register_iff
#print axioms OC22.Padding.source_iff
#print axioms OC22.Padding.padCode_correct
#print axioms OC22.Padding.padded_compiler

