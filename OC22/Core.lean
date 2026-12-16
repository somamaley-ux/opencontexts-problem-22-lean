import OC22.Profiles
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace OC22
open scoped BigOperators

/-! The register uses column vectors, including a fresh coordinate z.
Letter lists are chronological. The leftmost letter acts first.
The vector spaces here are over the reals. No computability property is
assumed of a real number. -/

abbrev Vec (I : Type) := I → ℝ

variable {A I : Type} [Fintype I] [DecidableEq I]

def weight (I : Type) [Fintype I] : Vec I →ₗ[ℝ] ℝ :=
  ∑ i : I, LinearMap.proj i

omit [DecidableEq I] in
@[simp] theorem weight_apply (x : Vec I) : weight I x = ∑ i, x i := by
  simp [weight, LinearMap.sum_apply]

def unitVec (i : I) : Vec I := Pi.single i 1

def Law (x : Vec I) : Prop := (∀ i, 0 ≤ x i) ∧ weight I x = 1

theorem unit_law (i : I) : Law (unitVec i) := by
  constructor
  · intro j
    simp [unitVec, Pi.single_apply]
    split <;> norm_num
  · simp [unitVec, Pi.single_apply]

structure Machine (A I : Type) [Fintype I] [DecidableEq I] where
  z : I
  l : ℝ
  lo : 0 < l
  hi : l < 1
  B : A → Vec I →ₗ[ℝ] Vec I
  prob : ∀ a x, Law x → Law (B a x)
  dead : ∀ a, B a (unitVec z) = unitVec z
  f : Vec I →ₗ[ℝ] ℝ
  valid : ∀ x, Law x → 0 ≤ f x ∧ f x ≤ 1
  reject : f (unitVec z) = 0
  r : Vec I
  start : Law r

namespace Machine

variable (M : Machine A I)

def seed (i : I) : Vec I :=
  (1-M.l) • unitVec M.z + M.l • unitVec i

theorem seed_law (i : I) : Law (M.seed i) := by
  constructor
  · intro j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr M.hi.le) ((unit_law M.z).1 j))
      (mul_nonneg M.lo.le ((unit_law i).1 j))
  · rw [seed, map_add, map_smul, map_smul, (unit_law M.z).2, (unit_law i).2]
    simp

theorem seed_dead : M.seed M.z = unitVec M.z := by
  rw [seed, ← add_smul, sub_add_cancel, one_smul]

/-- All signed linear equations are determined by the named diluted basis. -/
theorem seed_ext {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : Vec I →ₗ[ℝ] E) (h : ∀ i, F (M.seed i) = G (M.seed i)) : F = G := by
  have hz := h M.z
  rw [seed_dead] at hz
  have hu : ∀ i, F (unitVec i) = G (unitVec i) := by
    intro i
    specialize h i
    rw [seed, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hz] at h
    exact (smul_right_inj M.lo.ne').mp (add_left_cancel h)
  apply LinearMap.ext
  intro x
  have hx : x = ∑ i, x i • unitVec i := by
    funext j
    simp [Finset.sum_apply, unitVec, Pi.single_apply]
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, map_smul, hu])

def run : List A → Vec I →ₗ[ℝ] Vec I
  | [] => LinearMap.id
  | a :: w => (run w).comp (M.B a)

@[simp] theorem first (a : A) (w : List A) (x : Vec I) :
    M.run (a :: w) x = M.run w (M.B a x) := rfl

@[simp] theorem empty (x : Vec I) : M.run [] x = x := rfl

theorem run_law (w : List A) (x : Vec I) (h : Law x) : Law (M.run w x) := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih => exact ih _ (M.prob a _ h)

theorem run_dead (w : List A) : M.run w (unitVec M.z) = unitVec M.z := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [first, M.dead, ih]

def Safe (x : Vec I) := ∀ w : List A, M.f (M.run w x) ≤ M.l

theorem seed_safe (i : I) : M.Safe (M.seed i) := by
  intro w
  rw [seed, map_add, map_smul, map_smul, run_dead, map_add, map_smul, map_smul,
    M.reject, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  exact mul_le_of_le_one_right M.lo.le (M.valid _ (M.run_law w _ (unit_law i))).2

theorem safe_next {x : Vec I} (h : M.Safe x) (a : A) : M.Safe (M.B a x) :=
  fun w => h (a :: w)

variable [Fintype A] [Nonempty A]

def rate (A : Type) [Fintype A] : ℝ := 1 / (2 * (Fintype.card A : ℝ))

theorem rate_pos : 0 < rate A :=
  div_pos one_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos))

/-- Signed output of the forced minus-minus event before applying a word.
The trace coefficient homogenizes the affine expression. -/
def target : Vec I →ₗ[ℝ] ℝ :=
  (1 / 64 : ℝ) • (M.l • weight I - M.f)

omit [Fintype A] [Nonempty A] in
theorem target_law {x : Vec I} (hx : Law x) :
    M.target x = (1/4) * Profiles.g (M.f x) M.l (-1) (-1) := by
  rw [Profiles.minus_minus]
  simp only [target, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hx.2]
  ring

/-- Observable consequences of the stochastic model. E may be a space of
signed measures, pos its positive cone, R the signed register assignment,
D the decoder followed by the joint-minus test. The action hypotheses
are solely on the named basis and the sink. In particular the record has
no hypothesis on positivity of the individual ordinary basis vectors,
no word equation, and no safety hypothesis. -/
structure Shadow (E : Type*) [AddCommGroup E] [Module ℝ E] where
  pos : E → Prop
  R : Vec I →ₗ[ℝ] E
  K : A → E →ₗ[ℝ] E
  D : E →ₗ[ℝ] ℝ
  S : E
  init : pos (R M.r)
  base : ∀ i, pos (R (M.seed i))
  preserve : ∀ a x, pos x → pos (K a x)
  detect : ∀ x, pos x → 0 ≤ D x
  sink : ∀ a, K a S = S
  dark : D S = 0
  letter : ∀ a i, K a (R (M.seed i)) =
    rate A • R (M.B a (M.seed i)) + (1-rate A) • S
  decode : ∀ i, D (R (M.seed i)) = M.target (M.seed i)

namespace Shadow
variable {M} {E : Type*} [AddCommGroup E] [Module ℝ E] (W : M.Shadow E)

/-- Apply the chronological word, then the decoder and the event. -/
def read : List A → E →ₗ[ℝ] ℝ
  | [] => W.D
  | a :: w => (read w).comp (W.K a)

omit [Nonempty A] in
theorem sink_zero (w : List A) : W.read w W.S = 0 := by
  induction w with
  | nil => exact W.dark
  | cons a w ih => rw [read, LinearMap.comp_apply, W.sink, ih]

omit [Nonempty A] in
theorem read_pos (w : List A) (x : E) (h : W.pos x) : 0 ≤ W.read w x := by
  induction w generalizing x with
  | nil => exact W.detect x h
  | cons a w ih => exact ih _ (W.preserve a _ h)

omit [Nonempty A] in
/-- The signed word identity follows from finitely many action equations. -/
theorem propagate (w : List A) :
    (W.read w).comp W.R = (rate A)^w.length • (M.target.comp (M.run w)) := by
  induction w with
  | nil =>
    apply M.seed_ext
    intro i
    simpa [read] using W.decode i
  | cons a w ih =>
    apply M.seed_ext
    intro i
    have hv := DFunLike.congr_fun ih (M.B a (M.seed i))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at hv
    rw [LinearMap.comp_apply, read, LinearMap.comp_apply, W.letter, map_add,
      map_smul, map_smul, W.sink_zero, hv, LinearMap.smul_apply, LinearMap.comp_apply,
      first, List.length_cons, pow_succ]
    simp only [smul_eq_mul]
    ring

theorem safe (W : M.Shadow E) : M.Safe M.r := by
  intro w
  have hx := W.read_pos w _ W.init
  change 0 ≤ ((W.read w).comp W.R) M.r at hx
  rw [W.propagate, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul,
    M.target_law (M.run_law _ _ M.start), ← mul_assoc] at hx
  exact (Profiles.survival (mul_pos (pow_pos rate_pos _) (by norm_num))).mp hx

end Shadow
end Machine
end OC22
#print axioms OC22.Machine.seed_ext
#print axioms OC22.Machine.Shadow.propagate
#print axioms OC22.Machine.Shadow.safe

