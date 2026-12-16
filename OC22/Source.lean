import OC22.Register
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A six-bit stochastic source for the register test

A Boolean digit encodes the ternary digit one or two. All formulas are real
embeddings of finite rational arithmetic. The mathematical reduction below
does not postulate a source decider or formalize a machine encoding of Lean
definitions. The computability premise at the end is explicit.
-/

noncomputable section
namespace OC22.Source
open OC22

abbrev Digits := List Bool

def digit (b : Bool) : ℝ := if b then 2 else 1

def frac : Digits → ℝ
  | [] => 0
  | b :: s => (digit b + frac s) / 3

def scale (s : Digits) : ℝ := (1/3 : ℝ)^s.length

@[simp] theorem scale_nil : scale [] = 1 := by simp [scale]
@[simp] theorem scale_cons (b : Bool) (s : Digits) :
    scale (b::s) = scale s / 3 := by simp [scale, pow_succ, div_eq_mul_inv]

theorem scale_append (s t : Digits) : scale (s ++ t) = scale s * scale t := by
  simp [scale,pow_add]

theorem frac_append (s t : Digits) : frac (s ++ t) = frac s + scale s * frac t := by
  induction s with
  | nil => simp [frac]
  | cons b s ih =>
    simp only [List.cons_append, frac, scale_cons, ih]
    ring

theorem bounds (s : Digits) : 0 < scale s ∧ 0 ≤ frac s ∧ frac s + scale s ≤ 1 := by
  induction s with
  | nil => simp [frac]
  | cons b s ih =>
    rcases ih with ⟨h1,h2,h3⟩
    rw [scale_cons, frac]
    have hd : 1 ≤ digit b ∧ digit b ≤ 2 := by cases b <;> norm_num [digit]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- No trailing zero digits are allowed. Unequal words are separated
even when they have different lengths. -/
theorem separation (s t : Digits) (hne : s ≠ t) :
    scale s * scale t ≤ |frac s - frac t| := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact (hne rfl).elim
    | cons b t =>
      obtain ⟨_, h2, h3⟩ := bounds t
      refine le_trans ?_ (neg_le_abs _)
      cases b <;> simp [frac,digit] <;> linarith
  | cons b s ih =>
    obtain ⟨hs1,hs2,hs3⟩ := bounds s
    cases t with
    | nil =>
      refine le_trans ?_ (le_abs_self _)
      cases b <;> simp [frac,digit] <;> linarith
    | cons c t =>
      obtain ⟨ht1,ht2,ht3⟩ := bounds t
      rw [scale_cons, scale_cons, frac, frac]
      by_cases he : b = c
      · subst c
        have hi := ih t (by intro eq; exact hne (by rw [eq]))
        rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
        nlinarith [mul_pos hs1 ht1]
      · have hst : scale s * scale t ≤ scale s :=
          mul_le_of_le_one_right hs1.le (by linarith)
        have hts : scale s * scale t ≤ scale t :=
          mul_le_of_le_one_left ht1.le (by linarith)
        cases b <;> cases c <;> try exact (he rfl).elim
        · refine le_trans ?_ (neg_le_abs _)
          simp [digit]
          linarith
        · refine le_trans ?_ (le_abs_self _)
          simp [digit]
          linarith

variable {A : Type}

structure Tiles (A : Type) where
  top : A → Digits
  bot : A → Digits

def Solves (T : Tiles A) (w : List A) : Prop :=
  w ≠ [] ∧ w.flatMap T.top = w.flatMap T.bot

def PCP (T : Tiles A) : Prop := ∃ w, Solves T w

def score (X Y : Digits) (e : ℝ) : ℝ :=
  1/2 + 1/8 * ((scale X * scale Y)^2 * e / 2 - (frac X - frac Y)^2)

theorem score_strict (X Y : Digits) : 1/2 < score X Y 1 ↔ X = Y := by
  have p := mul_pos (bounds X).1 (bounds Y).1
  unfold score
  constructor
  · intro h
    by_contra hne
    have hs := pow_le_pow_left₀ p.le (separation X Y hne) 2
    rw [sq_abs] at hs
    nlinarith [sq_pos_of_pos p]
  · intro h
    rw [h] at p ⊢
    nlinarith [sq_pos_of_pos p]

/-! The six independent registers are U₁,U₂,V₁,V₂,S,E in that order. -/

abbrev Slot := Fin 6
abbrev Bits := Slot → Bool
abbrev Means := Slot → ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def joint (p : Means) (x : Bits) : ℝ := ∏ i, coin (p i) (x i)

theorem joint_sum (p : Means) : ∑ x, joint p x = 1 := by
  unfold joint
  rw [← Fintype.prod_sum (κ := fun _ : Slot => Bool) (fun i => coin (p i))]
  simp [coin]

theorem joint_nonneg {p : Means} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : Bits) :
    0 ≤ joint p x := by
  apply Finset.prod_nonneg
  intro i _
  unfold coin
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

def slotTest (j : Slot) (i : Slot) (b : Bool) : ℝ :=
  if j = i then bit b else 1

theorem pair_moment (p : Means) (j k : Slot) (hne : j ≠ k) :
    ∑ x : Bits, joint p x * (bit (x j) * bit (x k)) = p j * p k := by
  let f : Slot → Bool → ℝ :=
    fun i b => coin (p i) b * (slotTest j i b * slotTest k i b)
  have h (i : Slot) : (∑ b, f i b) =
      (if j = i then p i else 1) * (if k = i then p i else 1) := by
    by_cases hj : j = i
    · subst i
      simp [f, slotTest, hne.symm, coin, bit]
    · by_cases hk : k = i
      · subst i
        simp [f, slotTest, hne, coin, bit]
      · simp [f,slotTest, hj, hk, coin]
  calc
    _ = ∑ x : Bits, ∏ i, f i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [f, joint, Finset.prod_mul_distrib, slotTest, Fintype.prod_ite_eq]
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Slot => Bool) f]
      simp only [h, Finset.prod_mul_distrib, Fintype.prod_ite_eq]

def reward (x : Bits) : ℝ :=
  1/2 + 1/8 * (bit (x 4) * bit (x 5) / 2 - bit (x 0) * bit (x 1) -
    bit (x 2) * bit (x 3) + 2 * (bit (x 0) * bit (x 2)))

theorem reward_bounds (x : Bits) : 0 ≤ reward x ∧ reward x ≤ 1 := by
  have H (i j : Slot) : 0 ≤ bit (x i) * bit (x j) ∧ bit (x i) * bit (x j) ≤ 1 := by
    cases x i <;> cases x j <;> norm_num [bit]
  unfold reward
  constructor <;> linarith [H 4 5, H 0 1, H 2 3, H 0 2]

theorem reward_expectation (p : Means) :
    ∑ x, joint p x * reward x =
      1/2 + 1/8 * (p 4 * p 5 / 2 - p 0 * p 1 - p 2 * p 3 + 2 * (p 0 * p 2)) := by
  calc
    _ = ∑ x : Bits, (joint p x * (1/2) + (1/8) *
        ((joint p x * (bit (x 4) * bit (x 5))) * (1/2) -
         joint p x * (bit (x 0) * bit (x 1)) -
         joint p x * (bit (x 2) * bit (x 3)) +
         2 * (joint p x * (bit (x 0) * bit (x 2))))) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold reward
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, joint_sum, one_mul,
          ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          pair_moment p 4 5 (by decide), pair_moment p 0 1 (by decide),
          pair_moment p 2 3 (by decide), pair_moment p 0 2 (by decide)]
      ring

/-- The update of each marginal is affine and leaves the unit interval invariant. -/
def update (s t : Digits) (i : Slot) (b : ℝ) : ℝ :=
  if i.val < 2 then frac s + scale s * b
  else if i.val < 4 then frac t + scale t * b
  else if i.val = 4 then (scale s * scale t)^2 * b
  else 1

theorem update_bounds (s t : Digits) (i : Slot) {b : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ update s t i b ∧ update s t i b ≤ 1 := by
  obtain ⟨hs, hfs, hss⟩ := bounds s
  obtain ⟨ht, hft, htt⟩ := bounds t
  have h0 := hb.1
  unfold update
  split
  · exact ⟨by positivity, by nlinarith⟩
  split
  · exact ⟨by positivity, by nlinarith⟩
  split
  · have h : scale s * scale t ≤ 1 :=
      (mul_le_of_le_one_left ht.le (by linarith)).trans (by linarith)
    exact ⟨by positivity, (mul_le_of_le_one_left hb.1 (pow_le_one₀ (by positivity) h)).trans hb.2⟩
  · norm_num

theorem coin_update (s t : Digits) (i : Slot) (b : ℝ) (y : Bool) :
    (∑ x : Bool, coin b x * coin (update s t i (bit x)) y) =
      coin (update s t i b) y := by
  cases y <;> simp [coin, bit, update] <;> split_ifs <;> ring

def row (s t : Digits) (x : Bits) : Bits → ℝ :=
  joint (fun i => update s t i (bit (x i)))

theorem row_prob (s t : Digits) (x : Bits) :
    (∀ y, 0 ≤ row s t x y) ∧ ∑ y, row s t x y = 1 := by
  refine ⟨joint_nonneg ?_, joint_sum _⟩
  intro i
  exact update_bounds s t i (by cases x i <;> norm_num [bit])

theorem independent (s t : Digits) (p : Means) (y : Bits) :
    (∑ x, joint p x * row s t x y) =
      joint (fun i => update s t i (p i)) y := by
  let f : Slot → Bool → ℝ := fun i b => coin (p i) b * coin (update s t i (bit b)) (y i)
  have h (x : Bits) : joint p x * row s t x y = ∏ i, f i (x i) := by
    simp only [f, joint, row, Finset.prod_mul_distrib]
  simp only [h]
  rw [← Fintype.prod_sum (κ := fun _ : Slot => Bool) f]
  simp only [f, coin_update, joint]

def encoded (s t : Digits) (e : ℝ) (i : Slot) : ℝ :=
  if i.val < 2 then frac s else if i.val < 4 then frac t else
  if i.val = 4 then (scale s * scale t)^2 else e

theorem encoded_step (s t u v : Digits) (e : ℝ) :
    (fun i => update s t i (encoded u v e i)) = encoded (s ++ u) (t ++ v) 1 := by
  funext i
  simp only [update, encoded, frac_append, scale_append]
  split_ifs <;> ring

theorem encoded_reward (s t : Digits) (e : ℝ) :
    ∑ x, joint (encoded s t e) x * reward x = score s t e := by
  rw [reward_expectation]
  norm_num [encoded, score]
  ring

/-- The fresh symbol none is the isolated rejecting state. -/
abbrev State := Option Bits

def state (p : Means) : Vec State
  | none => 0
  | some x => joint p x

def step (s t : Digits) : Vec State →ₗ[ℝ] Vec State :=
  LinearMap.pi (fun y => match y with
    | none => LinearMap.proj none
    | some u => ∑ x : Bits, row s t x u • (LinearMap.proj (some x)))

theorem step_dead (s t : Digits) (v : Vec State) : step s t v none = v none := rfl

theorem step_live (s t : Digits) (v : Vec State) (y : Bits) :
    step s t v (some y) = ∑ x : Bits, v (some x) * row s t x y := by
  simp only [step, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

theorem step_law (s t : Digits) (v : Vec State) (h : Law v) : Law (step s t v) := by
  constructor
  · rintro (_|y)
    · exact h.1 _
    · rw [step_live]
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (h.1 _) ((row_prob s t x).1 y))
  · rw [weight_apply, Fintype.sum_option, step_dead]
    simp only [step_live]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun x => (row_prob s t x).2, mul_one]
    simpa only [weight_apply, Fintype.sum_option] using h.2

theorem step_fixed (s t : Digits) : step s t (unitVec none) = unitVec none := by
  funext i
  cases i with
  | none => rfl
  | some y => simp [step_live, unitVec]

theorem step_product (s t : Digits) (p : Means) :
    step s t (state p) = state (fun i => update s t i (p i)) := by
  funext i
  cases i with
  | none => rfl
  | some y =>
    rw [step_live]
    exact independent s t p y

def output : Vec State →ₗ[ℝ] ℝ :=
  ∑ x : Bits, reward x • (LinearMap.proj (some x))

theorem read (v : Vec State) : output v = ∑ x : Bits, v (some x) * reward x := by
  simp only [output, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

theorem output_bounds (v : Vec State) (h : Law v) :
    0 ≤ output v ∧ output v ≤ 1 := by
  rw [read]
  constructor
  · exact Finset.sum_nonneg (fun x _ => mul_nonneg (h.1 _) (reward_bounds x).1)
  · calc
      _ ≤ ∑ x : Bits, v (some x) :=
        Finset.sum_le_sum (fun x _ => mul_le_of_le_one_right (h.1 _) (reward_bounds x).2)
      _ ≤ v none + ∑ x : Bits, v (some x) := le_add_of_nonneg_left (h.1 none)
      _ = 1 := by simpa only [weight_apply, Fintype.sum_option] using h.2

theorem start_law : Law (state (encoded [] [] 0)) := by
  constructor
  · rintro (_|y)
    · exact le_rfl
    · apply joint_nonneg
      intro i
      simp only [encoded,frac,scale_nil]
      split_ifs <;> norm_num
  · simp only [weight_apply, Fintype.sum_option, state, joint_sum, zero_add]

def machine (T : Tiles A) : Machine A State where
  z := none
  l := 1/2
  lo := by norm_num
  hi := by norm_num
  B a := step (T.top a) (T.bot a)
  prob _ := step_law _ _
  dead _ := step_fixed _ _
  f := output
  valid := output_bounds
  reject := by simp [read, unitVec]
  r := state (encoded [] [] 0)
  start := start_law

theorem run_snoc (T : Tiles A) (w : List A) (a : A) (v : Vec State) :
    (machine T).run (w ++ [a]) v = step (T.top a) (T.bot a) ((machine T).run w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons b w ih =>
    rw [List.cons_append, Machine.first, Machine.first, ih]

def marker : List A → ℝ
  | [] => 0
  | _ :: _ => 1

theorem full_word (T : Tiles A) (w : List A) :
    (machine T).run w (machine T).r =
      state (encoded (w.reverse.flatMap T.top) (w.reverse.flatMap T.bot) (marker w)) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have hm : marker (w ++ [a]) = 1 := by cases w <;> rfl
    rw [run_snoc, ih, step_product, encoded_step, hm]
    simp only [List.reverse_append, List.reverse_singleton, List.flatMap_append,
      List.flatMap_singleton]

theorem excess (T : Tiles A) (w : List A) :
    (machine T).f ((machine T).run w (machine T).r) =
      score (w.reverse.flatMap T.top) (w.reverse.flatMap T.bot) (marker w) := by
  rw [full_word]
  change output _ = _
  rw [read]
  exact encoded_reward _ _ _

theorem strict_iff (T : Tiles A) (w : List A) :
    (machine T).l < (machine T).f ((machine T).run w (machine T).r) ↔ Solves T w.reverse := by
  rw [excess]
  change (1 / 2 : ℝ) < _ ↔ _
  cases w with
  | nil => norm_num [Solves, marker, score, frac]
  | cons a w =>
    unfold Solves
    rw [List.reverse_ne_nil_iff, marker, score_strict]
    exact ⟨fun h => ⟨List.cons_ne_nil _ _, h⟩, And.right⟩

theorem safe_iff (T : Tiles A) : (machine T).Safe (machine T).r ↔ ¬ PCP T := by
  unfold Machine.Safe
  simp only [← not_lt, strict_iff]
  constructor
  · rintro h ⟨w,hw⟩
    exact h w.reverse (by simpa only [List.reverse_reverse] using hw)
  · intro hn w hw
    exact hn ⟨w.reverse, hw⟩

theorem register_no_pcp [Fintype A] [Nonempty A] (T : Tiles A) :
    Nonempty (machine T).RegisterModel ↔ ¬ PCP T := by
  rw [Machine.register_iff, safe_iff]

theorem shadow_no_pcp [Fintype A] [Nonempty A] (T : Tiles A) :
    (∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E),
      Nonempty ((machine T).Shadow E)) ↔ ¬ PCP T := by
  rw [Machine.shadow_iff, safe_iff]

theorem state_count : Fintype.card State = 65 := by
  simp [State, Bits, Slot]

end OC22.Source
end

namespace OC22.Source
open OC22

/-!
## A finite rational compiler

All the definitions in this section up through `compile` are executable.
The rational table gives an initial column, the letters indexed by source
then destination, an output row and the strict cutpoint. The dead coordinate
is always `none`.
-/

def fracQ : Digits → ℚ
  | [] => 0
  | b :: s => ((if b then 2 else 1) + fracQ s) / 3

def scaleQ (s : Digits) : ℚ := (1/3 : ℚ)^s.length

def bitQ (b : Bool) : ℚ := if b then 1 else 0

def jointQ (p : Slot → ℚ) (x : Bits) : ℚ :=
  ∏ i, if x i then p i else 1 - p i

def updateQ (s t : Digits) (i : Slot) (b : ℚ) : ℚ :=
  if i.val < 2 then fracQ s + scaleQ s * b
  else if i.val < 4 then fracQ t + scaleQ t * b
  else if i.val = 4 then (scaleQ s * scaleQ t)^2 * b
  else 1

def rewardQ (x : Bits) : ℚ :=
  1/2 + 1/8 * (bitQ (x 4) * bitQ (x 5) / 2 - bitQ (x 0) * bitQ (x 1) -
     bitQ (x 2) * bitQ (x 3) + 2 * (bitQ (x 0) * bitQ (x 2)))

def transQ (s t : Digits) : State → State → ℚ
  | none, none => 1
  | some x, some y => jointQ (fun i => updateQ s t i (bitQ (x i))) y
  | _, _ => 0

structure DataQ (A : Type) where
  init : State → ℚ
  trans : A → State → State → ℚ
  out : State → ℚ
  cut : ℚ

variable {A : Type}

def compile (T : Tiles A) : DataQ A where
  init x := match x with
    | none => 0
    | some y => jointQ (fun i => if i.val = 4 then 1 else 0) y
  trans a := transQ (T.top a) (T.bot a)
  out x := match x with
    | none => 0
    | some y => rewardQ y
  cut := 1/2

theorem frac_cast (s : Digits) : (fracQ s : ℝ) = frac s := by
  induction s with
  | nil => simp [fracQ, frac]
  | cons b s ih => cases b <;> norm_num [fracQ, frac, digit, ih]

theorem scale_cast (s : Digits) : (scaleQ s : ℝ) = scale s := by
  norm_num [scaleQ, scale]

theorem bit_cast (b : Bool) : (bitQ b : ℝ) = bit b := by cases b <;> simp [bitQ, bit]

theorem joint_cast (p : Slot → ℚ) (x : Bits) :
    (jointQ p x : ℝ) = joint (fun i => (p i : ℝ)) x := by
  unfold jointQ joint
  rw [Rat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> simp [coin]

theorem update_cast (s t : Digits) (i : Slot) (b : ℚ) :
    (updateQ s t i b : ℝ) = update s t i b := by
  unfold updateQ update
  split_ifs <;> simp [frac_cast, scale_cast]

theorem reward_cast (x : Bits) : (rewardQ x : ℝ) = reward x := by
  norm_num [rewardQ, reward, bit_cast]

theorem trans_cast (s t : Digits) (x y : State) :
    (transQ s t x y : ℝ) = step s t (unitVec x) y := by
  cases x with
  | none =>
    rw [step_fixed]
    cases y <;> simp [transQ, unitVec]
  | some x =>
    cases y with
    | none => simp [transQ, step_dead, unitVec]
    | some y =>
      rw [step_live]
      simp [transQ, joint_cast, update_cast, bit_cast, row, unitVec, Pi.single_apply, ite_mul]

def Presents (d : DataQ A) (M : Machine A State) : Prop :=
  M.z = none ∧ (d.cut : ℝ) = M.l ∧ (∀ x, (d.init x : ℝ) = M.r x) ∧
  (∀ a x y, (d.trans a x y : ℝ) = M.B a (unitVec x) y) ∧
  (∀ x, (d.out x : ℝ) = M.f (unitVec x))

theorem compile_correct (T : Tiles A) : Presents (compile T) (machine T) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change ((1 / 2 : ℚ) : ℝ) = 1 / 2
    norm_num
  · rintro (_|x)
    · exact Rat.cast_zero
    · change (jointQ (fun i => if i.val = 4 then 1 else 0) x : ℝ) = joint (encoded [] [] 0) x
      rw [joint_cast]
      congr 1
      funext i
      simp only [encoded, frac, scale_nil]
      split_ifs <;> norm_num <;> omega
  · intro a
    exact trans_cast _ _
  · rintro (_|x)
    · change ((0 : ℚ) : ℝ) = output (unitVec none)
      simp [read, unitVec]
    · change (rewardQ x : ℝ) = output (unitVec (some x))
      rw [reward_cast, read]
      simp [unitVec, Pi.single_apply, ite_mul]

theorem basis_ext {E : Type} [AddCommGroup E] [Module ℝ E]
    (F G : Vec State →ₗ[ℝ] E) (h : ∀ x, F (unitVec x) = G (unitVec x)) : F = G := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ i, x i • unitVec i := by
    funext j
    simp [Finset.sum_apply, unitVec, Pi.single_apply]
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, map_smul, h])

theorem presentation_unique {d : DataQ A} {M N : Machine A State}
    (hM : Presents d M) (hN : Presents d N) : M = N := by
  obtain ⟨zm,lm,rm,bm,fm⟩ := hM
  obtain ⟨zn,ln,rn,bn,fn'⟩ := hN
  have hz := zm.trans zn.symm
  have hl := lm.symm.trans ln
  have hr : M.r = N.r := funext fun x => (rm x).symm.trans (rn x)
  have hb : M.B = N.B := funext fun a => basis_ext _ _ fun x =>
    funext fun y => (bm a x y).symm.trans (bn a x y)
  have hf : M.f = N.f := basis_ext _ _ fun x => (fm x).symm.trans (fn' x)
  cases M
  cases N
  dsimp only at hz hl hr hb hf
  cases hz
  cases hl
  cases hr
  cases hb
  cases hf
  rfl

/-! Fixed-width recoding of an arbitrary finite symbol alphabet. -/

def alphabetCode {n : ℕ} (i : Fin n) : Digits :=
  (List.finRange n).map (fun j => decide (i = j))

theorem code_length {n : ℕ} (i : Fin n) : (alphabetCode i).length = n := by
  simp [alphabetCode]

theorem code_inj {n : ℕ} : Function.Injective (@alphabetCode n) := by
  intro i j h
  have hf := List.map_inj_left.mp h i (List.mem_finRange i)
  exact (show j = i by simpa using hf.symm).symm

theorem string_inj {n : ℕ} : Function.Injective (fun w : List (Fin n) => w.flatMap alphabetCode) := by
  intro u v huv
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v =>
      have h := congrArg List.length huv
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_append, code_length,
        List.length_nil] at h
      have := j.isLt
      omega
  | cons i u ih =>
    cases v with
    | nil =>
      have h := congrArg List.length huv
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_append, code_length,
        List.length_nil] at h
      have := i.isLt
      omega
    | cons j v =>
      simp only [List.flatMap_cons] at huv
      obtain ⟨hij, huv'⟩ := List.append_inj huv ((code_length i).trans (code_length j).symm)
      rw [code_inj hij, ih huv']

def recode {n : ℕ} (x y : A → List (Fin n)) : Tiles A where
  top a := (x a).flatMap alphabetCode
  bot a := (y a).flatMap alphabetCode

theorem recode_iff {n : ℕ} (x y : A → List (Fin n)) :
    PCP (recode x y) ↔ ∃ w : List A, w ≠ [] ∧ w.flatMap x = w.flatMap y := by
  unfold PCP Solves recode
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  simp only [← List.flatMap_assoc, string_inj.eq_iff]

/-- Exact-length search over all tile words, including length zero. -/
def words (k : ℕ) : ℕ → List (List (Fin k))
  | 0 => [[]]
  | n + 1 => (List.finRange k).flatMap fun i => (words k n).map (i :: ·)

theorem words_complete {k : ℕ} (w : List (Fin k)) : w ∈ words k w.length := by
  induction w with
  | nil => simp [words]
  | cons i w ih =>
    rw [List.length_cons, words, List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨w, ih, rfl⟩⟩

def testWord (T : Tiles A) (w : List A) : Bool :=
  (!w.isEmpty) && decide (w.flatMap T.top = w.flatMap T.bot)

theorem testWord_correct (T : Tiles A) (w : List A) : testWord T w = true ↔ Solves T w := by
  cases w <;> simp [testWord, Solves]

def search {k : ℕ} (T : Tiles (Fin k)) (n : ℕ) : Bool := (words k n).any (testWord T)

theorem search_iff {k : ℕ} (T : Tiles (Fin k)) : (∃ n, search T n = true) ↔ PCP T := by
  simp only [search, List.any_eq_true, testWord_correct]
  exact ⟨fun ⟨_, w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ => ⟨w.length, w, words_complete w, h⟩⟩

/-- On the image of the reduction, non-realizability has finite,
exhaustively searchable witnesses. -/
theorem no_model_search {k : ℕ} (T : Tiles (Fin (k+1))) :
    (¬ Nonempty (machine T).RegisterModel) ↔ ∃ n, search T n = true := by
  rw [register_no_pcp, not_not, search_iff]

/-!
## The computability boundary

`Board` ranges over all nonempty finite lists of binary dominoes indexed
by `Fin (n+1)`. Duplicates and empty halves are allowed. `Query` uses the
same alphabet and the 65-state rational format above. Only correctly
presented inputs are promised. No real-valued oracle occurs in `pull`.

This module ends at register realizability. Endpoint.lean continues to
physical experiments. For an actual
recursion-theoretic conclusion one must supply the undecidability of binary
PCP, coding of the finite data, and closure of the chosen program classes
under the displayed preprocessing and Boolean negation. Transferring a
physical test decider to `Correct` also requires the physical construction.
-/

abbrev Board := Σ n : ℕ, Tiles (Fin (n+1))
abbrev Query := Σ n : ℕ, DataQ (Fin (n+1))

def reduceBoard (b : Board) : Query := ⟨b.1, compile b.2⟩

/-- This is an equivalence of predicates on the finite rational data.
The presenting real machine exists and is unique. -/
theorem many_one (b : Board) :
    (∃ M : Machine (Fin (b.1+1)) State, Presents (reduceBoard b).2 M ∧
      Nonempty M.RegisterModel) ↔ ¬ PCP b.2 := by
  constructor
  · rintro ⟨M, hM, w⟩
    have he : M = machine b.2 := presentation_unique hM (compile_correct b.2)
    subst M
    exact (register_no_pcp b.2).mp w
  · intro h
    exact ⟨machine b.2, compile_correct b.2, (register_no_pcp b.2).mpr h⟩

/-! A direct rational search for an obstruction on every promised
input, including tables outside the image of the PCP compiler. -/

def advance (D : DataQ A) (a : A) (p : State → ℚ) (y : State) : ℚ :=
  ∑ x, p x * D.trans a x y

def evaluate (D : DataQ A) : List A → (State → ℚ) → ℚ
  | [], p => ∑ x, p x * D.out x
  | a :: w, p => evaluate D w (advance D a p)

def refute (q : Query) (n : ℕ) : Bool :=
  (words (q.1+1) n).any fun w => decide (q.2.cut < evaluate q.2 w q.2.init)

theorem basis_decomposition (v : Vec State) : v = ∑ x, v x • unitVec x := by
  funext j
  simp [Finset.sum_apply, unitVec, Pi.single_apply]

theorem advance_cast {D : DataQ A} {M : Machine A State} (h : Presents D M)
    (a : A) (p : State → ℚ) :
    (fun y => (advance D a p y : ℝ)) = M.B a (fun x => (p x : ℝ)) := by
  funext y
  have hv := basis_decomposition (fun x => (p x : ℝ))
  conv => rhs; rw [hv]
  simp only [advance, Rat.cast_sum, Rat.cast_mul, h.2.2.2.1, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem evaluate_cast {D : DataQ A} {M : Machine A State} (h : Presents D M)
    (w : List A) (p : State → ℚ) :
    (evaluate D w p : ℝ) = M.f (M.run w (fun x => (p x : ℝ))) := by
  induction w generalizing p with
  | nil =>
    rw [Machine.empty]
    have hv := basis_decomposition (fun x => (p x : ℝ))
    conv => rhs; rw [hv]
    simp only [evaluate, Rat.cast_sum, Rat.cast_mul, h.2.2.2.2, map_sum, map_smul, smul_eq_mul]
  | cons a w ih =>
    rw [evaluate, ih, advance_cast h, Machine.first]

theorem refute_iff {q : Query} {M : Machine (Fin (q.1+1)) State} (h : Presents q.2 M) :
    (∃ n, refute q n = true) ↔ ¬ Nonempty M.RegisterModel := by
  have hc (w : List (Fin (q.1+1))) :
      q.2.cut < evaluate q.2 w q.2.init ↔ M.l < M.f (M.run w M.r) := by
    rw [← Rat.cast_lt (K := ℝ), h.2.1, evaluate_cast h, funext h.2.2.1]
  rw [Machine.register_iff, Machine.Safe, not_forall]
  simp only [refute, List.any_eq_true, decide_eq_true_eq, hc, not_le]
  exact ⟨fun ⟨_, w, _, hw⟩ => ⟨w, hw⟩,
    fun ⟨w, hw⟩ => ⟨w.length, w, words_complete w, hw⟩⟩

theorem refute_reduction (b : Board) :
    (∃ n, refute (reduceBoard b) n = true) ↔ PCP b.2 := by
  rw [refute_iff (M := machine b.2) (compile_correct b.2)]
  exact (not_congr (register_no_pcp b.2)).trans not_not

def pull (d : Query → Bool) (b : Board) : Bool := !(d (reduceBoard b))

def Correct (d : Query → Bool) : Prop :=
  ∀ (q : Query) (M : Machine (Fin (q.1+1)) State), Presents q.2 M →
    (d q = true ↔ Nonempty M.RegisterModel)

def SolvesPCP (p : Board → Bool) : Prop := ∀ b, p b = true ↔ PCP b.2

theorem pull_correct {d : Query → Bool} (h : Correct d) : SolvesPCP (pull d) := by
  intro b
  have he : d (reduceBoard b) = true ↔ ¬ PCP b.2 :=
    (h (reduceBoard b) (machine b.2) (compile_correct b.2)).trans (register_no_pcp b.2)
  unfold pull
  cases hh : d (reduceBoard b) <;> simp [hh] at he ⊢ <;> exact he

theorem no_register_decider
    (programPCP : (Board → Bool) → Prop) (programReg : (Query → Bool) → Prop)
    (closed : ∀ d, programReg d → programPCP (pull d))
    (source : ¬ ∃ p, programPCP p ∧ SolvesPCP p) :
    ¬ ∃ d, programReg d ∧ Correct d := by
  rintro ⟨d, hd, h⟩
  exact source ⟨pull d, closed d hd, pull_correct h⟩

end OC22.Source

#print axioms OC22.Source.separation
#print axioms OC22.Source.independent
#print axioms OC22.Source.full_word
#print axioms OC22.Source.strict_iff
#print axioms OC22.Source.safe_iff
#print axioms OC22.Source.register_no_pcp
#print axioms OC22.Source.shadow_no_pcp
#print axioms OC22.Source.compile_correct
#print axioms OC22.Source.presentation_unique
#print axioms OC22.Source.recode_iff
#print axioms OC22.Source.no_model_search
#print axioms OC22.Source.refute_iff
#print axioms OC22.Source.many_one
#print axioms OC22.Source.refute_reduction
#print axioms OC22.Source.pull_correct
#print axioms OC22.Source.no_register_decider

