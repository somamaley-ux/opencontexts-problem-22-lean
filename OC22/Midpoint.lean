import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A finite certificate for the midpoint game. The scalar field is any linearly
ordered field. The hidden state type is arbitrary and finite.
-/

namespace Midpoint

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {Λ : Type*} [Fintype Λ]

def localScore (p n r s x y : F) : F :=
  p * (x + y) + n * (2 - x - y) + r * (x + 1 - y) + s * (1 - x + y)

theorem pointwise {p n r s x y : F}
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hxy : 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1) (h : p + n = r + s) :
    localScore p n r s x y ≤ 3 * (p + n) := by
  obtain ⟨hx, hx', hy, hy'⟩ := hxy
  have hx1 := sub_nonneg.mpr hx'
  have hy1 := sub_nonneg.mpr hy'
  have iden :
      3 * (p + n) - localScore p n r s x y =
        2 * (n*x*y + p*(1-x)*(1-y) + s*x*(1-y) + r*(1-x)*y) := by
    unfold localScore
    rw [show p = r + s - n by linarith]
    ring
  apply sub_nonneg.mp
  rw [iden]
  exact mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hn hx) hy)
      (mul_nonneg (mul_nonneg hp hx1) hy1)) (mul_nonneg (mul_nonneg hs hx) hy1))
        (mul_nonneg (mul_nonneg hr hx1) hy))

def score (p n r s x y : Λ → F) : F :=
  ∑ i, localScore (p i) (n i) (r i) (s i) (x i) (y i)

theorem finite_bound (p n r s x y : Λ → F)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (pn : ∑ i, p i = 1) (nn : ∑ i, n i = 1)
    (hxy : ∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ y i ∧ y i ≤ 1)
    (h : ∀ i, p i + n i = r i + s i) :
    score p n r s x y ≤ 6 := by
  calc
    _ ≤ ∑ i, 3 * (p i + n i) := Finset.sum_le_sum
        (fun i _ => pointwise (hp i) (hn i) (hr i) (hs i) (hxy i) (h i))
    _ = 6 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, pn, nn]; norm_num

/-- The first kernel index is the input. -/
def push (K : Λ → Λ → F) (p : Λ → F) (j : Λ) : F := ∑ i, p i * K i j

def mid (p n : Λ → F) (i : Λ) : F := (p i + n i) / 2

theorem fixed_midpoint (K : Λ → Λ → F) (p n : Λ → F)
    (h : push K (mid p n) = mid p n) (j : Λ) :
    p j + n j = push K p j + push K n j := by
  have he : push K (mid p n) j = (push K p j + push K n j) / 2 := by
    unfold push mid
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h] at he
  unfold mid at he
  linarith

theorem push_nonneg (K : Λ → Λ → F) (p : Λ → F)
    (hK : ∀ i j, 0 ≤ K i j) (hp : ∀ i, 0 ≤ p i) (j : Λ) :
    0 ≤ push K p j :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hK i j))

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem push_mass (K : Λ → Λ → F) (p : Λ → F)
    (hK : ∀ i, ∑ j, K i j = 1) (hp : ∑ i, p i = 1) :
    ∑ j, push K p j = 1 := by
  unfold push
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hK, mul_one]
  exact hp

theorem game_bound (K : Λ → Λ → F) (p n x y : Λ → F)
    (hK : ∀ i j, 0 ≤ K i j) (stoch : ∀ i, ∑ j, K i j = 1)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i)
    (pn : ∑ i, p i = 1) (nn : ∑ i, n i = 1)
    (hxy : ∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ y i ∧ y i ≤ 1)
    (h : push K (mid p n) = mid p n) :
    (∑ j, push K p j = 1) ∧ (∑ j, push K n j = 1) ∧
    score p n (push K p) (push K n) x y / 8 ≤ 3 / 4 := by
  refine ⟨push_mass K p stoch pn, push_mass K n stoch nn, ?_⟩
  have hb := finite_bound p n (push K p) (push K n) x y hp hn
    (push_nonneg K p hK hp) (push_nonneg K n hK hn) pn nn hxy (fixed_midpoint K p n h)
  linarith

theorem rational_witness :
    ((4 * ((1 + 3/5) / 2) + 4 * ((1 + 4/5) / 2)) / 8 : ℚ) = 17/20 ∧
    (17/20 : ℚ) > 3/4 ∧ (17/20 : ℚ) - 3/4 = 1/10 := by
  norm_num

/-- Mean plus-response for an ensemble. -/
def readout (p x : Λ → F) : F := ∑ i, p i * x i

/-- A contradiction from the eight scored probabilities alone. -/
theorem table_exclusion (K : Λ → Λ → F) (p n x y : Λ → F)
    (hK : ∀ i j, 0 ≤ K i j) (stoch : ∀ i, ∑ j, K i j = 1)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i)
    (pn : ∑ i, p i = 1) (nn : ∑ i, n i = 1)
    (hxy : ∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ y i ∧ y i ≤ 1)
    (h : push K (mid p n) = mid p n)
    (px : readout p x = 4/5) (py : readout p y = 4/5)
    (nx : readout n x = 1/5) (ny : readout n y = 1/5)
    (rx : readout (push K p) x = 9/10) (ry : readout (push K p) y = 1/10)
    (sx : readout (push K n) x = 1/10) (sy : readout (push K n) y = 9/10) :
    False := by
  obtain ⟨rn, sn, hb⟩ := game_bound K p n x y hK stoch hp hn pn nn hxy h
  unfold score localScore at hb
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul] at hb
  unfold readout at px py nx ny rx ry sx sy
  rw [px, py, nx, ny, rx, ry, sx, sy, nn, rn, sn] at hb
  norm_num at hb

namespace Four

/- The state order is Z+, Z-, X+, X-. The identity channel leaves each state
unchanged. K interchanges the two axes and leaves the signs unchanged. -/

def p (i : Fin 4) : ℚ := if i = 0 then 1 else 0
def n (i : Fin 4) : ℚ := if i = 1 then 1 else 0
def K (i j : Fin 4) : ℚ := if j = i + 2 then 1 else 0
def x (i : Fin 4) : ℚ :=
  if i = 0 then 4/5 else if i = 1 then 1/5 else if i = 2 then 9/10 else 1/10
def y (i : Fin 4) : ℚ :=
  if i = 0 then 4/5 else if i = 1 then 1/5 else if i = 2 then 1/10 else 9/10

theorem positive :
    (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ n i) ∧
    (∑ i, p i = 1) ∧ (∑ i, n i = 1) ∧
    (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j = 1) ∧
    (∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 ≤ y i ∧ y i ≤ 1) := by
  simp only [Fin.sum_univ_succ]
  decide +kernel

theorem baseline :
    readout p x = 4/5 ∧ readout p y = 4/5 ∧
    readout n x = 1/5 ∧ readout n y = 1/5 ∧
    readout (push K p) x = 9/10 ∧ readout (push K p) y = 1/10 ∧
    readout (push K n) x = 1/10 ∧ readout (push K n) y = 9/10 ∧
    readout (mid p n) x = 1/2 ∧ readout (mid p n) y = 1/2 ∧
    readout (push K (mid p n)) x = 1/2 ∧ readout (push K (mid p n)) y = 1/2 ∧
    score p n (push K p) (push K n) x y / 8 = 17/20 ∧
    push K (mid p n) 0 ≠ mid p n 0 := by
  simp only [score, readout, push, Fin.sum_univ_succ]
  decide +kernel

end Four

#print axioms table_exclusion
#print axioms Four.positive
#print axioms Four.baseline

#print axioms pointwise
#print axioms finite_bound
#print axioms fixed_midpoint
#print axioms game_bound
#print axioms rational_witness

end Midpoint
