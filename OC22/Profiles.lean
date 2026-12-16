import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Four weights on a pair of signs. All arithmetic works over an arbitrary
linearly ordered field. Only scalar, normalization and mixture facts are
asserted here. No language-theoretic or computability theorem is assumed.
-/

namespace Profiles

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def t (p l : F) := 1/2 + (p-l)/8
def g (p l u v : F) := (1 + (u+v) * t p l) / 4
def corrected (p l d u v : F) := g p l u v + u*v*d
def dead (l : F) := corrected 0 l (-l/16)
def ordinary (p l : F) := corrected p l ((1-l)/16)

def mass (f : F → F → F) := f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)
def first (f : F → F → F) := f 1 1 + f 1 (-1) - f (-1) 1 - f (-1) (-1)
def second (f : F → F → F) := f 1 1 - f 1 (-1) + f (-1) 1 - f (-1) (-1)
def parity (f : F → F → F) := f 1 1 - f 1 (-1) - f (-1) 1 + f (-1) (-1)
def nonnegative (f : F → F → F) : Prop :=
  0 ≤ f 1 1 ∧ 0 ≤ f 1 (-1) ∧ 0 ≤ f (-1) 1 ∧ 0 ≤ f (-1) (-1)

/-- The two signed marginals coincide. The product moment vanishes. -/
theorem moments (p l : F) :
    mass (g p l) = 1 ∧ first (g p l) = t p l ∧
    second (g p l) = t p l ∧ parity (g p l) = 0 := by
  unfold mass first second parity g
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- The parity correction changes only the product moment. -/
theorem corrected_moments (p l d : F) :
    mass (corrected p l d) = 1 ∧ first (corrected p l d) = t p l ∧
    second (corrected p l d) = t p l ∧ parity (corrected p l d) = 4*d := by
  unfold mass first second parity corrected g
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- On the four sign pairs the mass and three moments determine the weights. -/
theorem recovery (p l d : F) (f : F → F → F)
    (hm : mass f = 1) (hx : first f = t p l) (hy : second f = t p l)
    (hz : parity f = 4*d) :
    f 1 1 = corrected p l d 1 1 ∧
    f 1 (-1) = corrected p l d 1 (-1) ∧
    f (-1) 1 = corrected p l d (-1) 1 ∧
    f (-1) (-1) = corrected p l d (-1) (-1) := by
  unfold mass at hm
  unfold first at hx
  unfold second at hy
  unfold parity at hz
  unfold corrected g
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem minus_minus (p l : F) : g p l (-1) (-1) = (l-p)/16 := by
  unfold g t
  ring

variable {p l : F}

theorem bounds (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 < l) (hl' : l < 1) :
    3/8 < t p l ∧ t p l < 5/8 ∧ 2 * t p l ^ 2 < 25/32 ∧ 2 * t p l ^ 2 ≤ 1 := by
  have lo : 3/8 < t p l := by unfold t; linarith
  have hi : t p l < 5/8 := by unfold t; linarith
  have hsq : 2 * t p l ^ 2 < 25/32 := by
    have h₁ : 0 < 5/8 - t p l := by linarith
    have h₂ : 0 < 5/8 + t p l := by linarith
    nlinarith only [mul_pos h₁ h₂]
  exact ⟨lo, hi, hsq, by linarith⟩

theorem threshold (hp : 0 ≤ p) (hl' : l < 1) :
    nonnegative (g p l) ↔ p ≤ l := by
  unfold nonnegative
  rw [minus_minus]
  constructor
  · intro h
    linarith [h.2.2.2]
  · intro h
    unfold g t
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A strictly positive multiplier leaves the threshold unchanged. -/
theorem survival {a : F} (ha : 0 < a) :
    0 ≤ a * g p l (-1) (-1) ↔ p ≤ l := by
  rw [minus_minus]
  constructor
  · intro h
    by_contra hneg
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg ha (by linarith))
  · intro h
    exact mul_nonneg ha.le (by linarith)

theorem dead_profile (hl : 0 < l) (hl' : l < 1) :
    nonnegative (dead l) ∧ dead l (-1) (-1) = 0 ∧
    mass (dead l) = 1 ∧ first (dead l) = t 0 l ∧ second (dead l) = t 0 l := by
  obtain ⟨hm, hx, hy, _⟩ := corrected_moments 0 l (-l/16)
  refine ⟨?_, ?_, hm, hx, hy⟩
  · unfold nonnegative dead corrected g t
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · unfold dead corrected g t
    ring

theorem ordinary_profile (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 < l) (hl' : l < 1) :
    nonnegative (ordinary p l) ∧ ordinary p l (-1) (-1) = (1-p)/16 ∧
    mass (ordinary p l) = 1 ∧ first (ordinary p l) = t p l ∧
    second (ordinary p l) = t p l := by
  obtain ⟨hm, hx, hy, _⟩ := corrected_moments p l ((1-l)/16)
  refine ⟨?_, ?_, hm, hx, hy⟩
  · unfold nonnegative ordinary corrected g t
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · unfold ordinary corrected g t
    ring

theorem cancellation (p l u v : F) :
    (1-l) * dead l u v + l * ordinary p l u v =
    (1-l) * g 0 l u v + l * g p l u v := by
  unfold dead ordinary corrected
  ring

/-- Coordinatewise, the mixture is the original profile at weighted input. -/
theorem mixture (p l u v : F) :
    (1-l) * dead l u v + l * ordinary p l u v = g (l*p) l u v := by
  rw [cancellation]
  unfold g t
  ring

#print axioms moments
#print axioms corrected_moments
#print axioms recovery
#print axioms minus_minus
#print axioms bounds
#print axioms threshold
#print axioms survival
#print axioms dead_profile
#print axioms ordinary_profile
#print axioms cancellation
#print axioms mixture

end Profiles
