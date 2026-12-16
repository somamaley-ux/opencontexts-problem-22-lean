import OC22.Profiles
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
Finite background of Section 3. Register indices may be any finite
type. Each block is described by the register diagonal, qubit trace and two
Pauli moments, and sink weight. The model has exactly four sign labels in
addition to the register labels and sink. The sign extension is linear even
when its entries are signed. No positivity of an extrapolated preparation is
postulated.
-/

noncomputable section
namespace OC22.Background

open Profiles

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Hidden (I : Type) := I ⊕ (Bool × Bool) ⊕ Unit
abbrev Event (I : Type) := I ⊕ Bool ⊕ Unit

def Prob {A : Type} [Fintype A] (v : A → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

def atom {A : Type} [DecidableEq A] (i j : A) : ℝ := if i = j then 1 else 0

theorem prob_atom {A : Type} [DecidableEq A] [Fintype A] (i : A) : Prob (atom i) := by
  refine ⟨fun j => ?_, by simp [atom]⟩
  unfold atom
  split <;> norm_num

def mix {A : Type} (l : ℝ) (v w : A → ℝ) (i : A) : ℝ := (1-l)*v i + l*w i

theorem prob_mix {A : Type} [Fintype A] {v w : A → ℝ} {l : ℝ}
    (hl : 0 ≤ l) (hu : l ≤ 1) (hv : Prob v) (hw : Prob w) : Prob (mix l v w) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hv.1 i))
    (mul_nonneg hl (hw.1 i)), ?_⟩
  unfold mix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv.2, hw.2]
  ring

def basis (o : I) (l : ℝ) (i : I) := mix l (atom o) (atom i)

omit [Fintype I] in
theorem basis_zero (o : I) (l : ℝ) : basis o l o = atom o := by
  funext i
  unfold basis mix
  ring

theorem basis_prob (o : I) {l : ℝ} (hl : 0 < l) (hu : l < 1) (i : I) :
    Prob (basis o l i) := prob_mix hl.le hu.le (prob_atom o) (prob_atom i)

def push {A B : Type} [Fintype A] (K : A → B → ℝ) (v : A → ℝ) (j : B) :=
  ∑ i, v i * K i j

theorem push_prob {A B : Type} [Fintype A] [Fintype B] {v : A → ℝ} {K : A → B → ℝ}
    (hk : ∀ i, Prob (K i)) (hv : Prob v) : Prob (push K v) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hv.1 i) ((hk i).1 j), ?_⟩
  unfold push
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun i => (hk i).2, mul_one]
  exact hv.2

theorem push_atom {A B : Type} [Fintype A] [DecidableEq A]
    (K : A → B → ℝ) (i : A) : push K (atom i) = K i := by
  funext j
  simp [push, atom, ite_mul]

theorem bypass {A : Type} [Fintype A] [DecidableEq A] (v : A → ℝ) : push atom v = v := by
  funext i
  simp [push, atom, mul_ite]

theorem push_mix {A B : Type} [Fintype A] (K : A → B → ℝ) (l : ℝ) (v w : A → ℝ) :
    push K (mix l v w) = mix l (push K v) (push K w) := by
  funext j
  simp only [push, mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

def epsilon (k : ℕ) : ℝ := 1 / (2 * (k : ℝ))

theorem epsilon_valid {k : ℕ} (hk : 0 < k) : 0 < epsilon k ∧ epsilon k ≤ 1 := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp : 0 < 2 * (k : ℝ) := by linarith
  exact ⟨div_pos (by norm_num) hp, (div_le_one hp).mpr (by linarith)⟩

def q : ℝ := 1/4

def sign (u : Bool) : ℝ := if u then 1 else -1

def pack (v : I → ℝ) (h : ℝ → ℝ → ℝ) (s : ℝ) : Hidden I → ℝ
  | .inl i => v i
  | .inr (.inl (u,w)) => h (sign u) (sign w)
  | .inr (.inr _) => s

omit [DecidableEq I] in
theorem pack_prob (v : I → ℝ) (h : ℝ → ℝ → ℝ) (s : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hh : nonnegative h) (hs : 0 ≤ s)
    (ht : (∑ i, v i) + mass h + s = 1) : Prob (pack v h s) := by
  refine ⟨?_, ?_⟩
  · rintro (i | (⟨u,w⟩ | _))
    · exact hv i
    · cases u <;> cases w
      · exact hh.2.2.2
      · exact hh.2.2.1
      · exact hh.2.1
      · exact hh.1
    · exact hs
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_unique, pack, sign, ite_true, Bool.false_eq_true, ite_false]
    unfold mass at ht
    linarith

def reg (v : I → ℝ) : Hidden I → ℝ := pack v (fun _ _ => 0) 0
def qu (h : ℝ → ℝ → ℝ) : Hidden I → ℝ := pack (fun _ => 0) h 0
def sink : Hidden I → ℝ := atom (.inr (.inr ()))

omit [DecidableEq I] in
theorem reg_prob {v : I → ℝ} (hv : Prob v) : Prob (reg v) :=
  pack_prob _ _ _ hv.1 (by simp [nonnegative]) le_rfl (by simp [hv.2, mass])

omit [DecidableEq I] in
theorem qu_prob {h : ℝ → ℝ → ℝ} (hh : nonnegative h) (hm : mass h = 1) :
    Prob (qu (I := I) h) :=
  pack_prob _ _ _ (fun _ => le_rfl) hh le_rfl (by simp [hm])

theorem sink_prob : Prob (sink (I := I)) := prob_atom _

def weights (a x z u w : ℝ) := (a + u*x + w*z)/4

def encode (v : I → ℝ) (a x z s : ℝ) := pack v (weights a x z) s

omit [Fintype I] [DecidableEq I] in
theorem encode_linear {J : Type} [Fintype J] (c : J → ℝ)
    (v : J → I → ℝ) (a x z s : J → ℝ) (h : Hidden I) :
    ∑ j, c j * encode (v j) (a j) (x j) (z j) (s j) h =
    encode (fun i => ∑ j, c j * v j i) (∑ j, c j * a j) (∑ j, c j * x j)
      (∑ j, c j * z j) (∑ j, c j * s j) h := by
  rcases h with i | (⟨u,w⟩ | _)
  · rfl
  · simp only [encode, pack, weights, div_eq_mul_inv, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rfl

def eigen (axis plus : Bool) : Hidden I → ℝ :=
  qu (if axis then weights 1 (sign plus) 0 else weights 1 0 (sign plus))

omit [DecidableEq I] in
theorem eigen_prob (axis plus : Bool) : Prob (eigen (I := I) axis plus) := by
  apply qu_prob <;> cases axis <;> cases plus <;>
    norm_num [nonnegative, mass, weights, sign]

/-- Real quadratic form of the qubit block, in trace and Pauli coordinates. -/
def form (a x z r s : ℝ) := ((a+z)*r^2 + 2*x*r*s + (a-z)*s^2)/2

/-- The two copies are the real and imaginary parts of an arbitrary test vector. -/
theorem qubit_psd {x z : ℝ} (hs : x^2 + z^2 ≤ 1) (r s u w : ℝ) :
    0 ≤ form 1 x z r s + form 1 x z u w := by
  have aux (i j : ℝ) : 0 ≤ form 1 x z i j := by
    have h : 0 ≤ (1 - (x^2 + z^2)) * (i^2 + j^2) :=
      mul_nonneg (sub_nonneg.mpr hs) (add_nonneg (sq_nonneg i) (sq_nonneg j))
    unfold form
    nlinarith only [h, sq_nonneg ((1+z)*i+x*j), sq_nonneg (x*i+(1-z)*j)]
  exact add_nonneg (aux r s) (aux u w)

theorem decoder_psd {p l : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 < l) (hu : l < 1)
    (r s u w : ℝ) : 0 ≤ form 1 (t p l) (t p l) r s + form 1 (t p l) (t p l) u w := by
  apply qubit_psd
  linarith [(bounds hp hp' hl hu).2.2.2]

/- Two outcome menus, with identical noisy register and sink blocks. -/

def noisy (i j : I) : ℝ := q * atom i j + (1-q)/(Fintype.card I : ℝ)

theorem noisy_prob (i : I) : Prob (noisy i) := by
  have n : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨i⟩)
  refine ⟨fun j => add_nonneg (mul_nonneg (by norm_num [q]) ((prob_atom i).1 j))
    (div_nonneg (by norm_num [q]) n.le), ?_⟩
  unfold noisy
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (prob_atom i).2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ n.ne']
  ring

def resp (axis : Bool) : Hidden I → Event I → ℝ
  | .inl i, .inl j => noisy i j
  | .inl _, .inr _ => 0
  | .inr (.inl (u,w)), e => atom (.inr (.inl (if axis then u else w))) e
  | .inr (.inr _), e => atom (.inr (.inr ())) e

theorem resp_prob (axis : Bool) (h : Hidden I) : Prob (resp axis h) := by
  rcases h with i | (⟨u,w⟩ | _)
  · refine ⟨?_, ?_⟩
    · rintro (j|_)
      · exact (noisy_prob i).1 j
      · exact le_rfl
    · simp [Fintype.sum_sum_type, resp, (noisy_prob i).2]
  · exact prob_atom _
  · exact prob_atom _

def read (axis : Bool) (p : Hidden I → ℝ) := push (resp axis) p

def direct (axis : Bool) (v : I → ℝ) (a x z s : ℝ) : Event I → ℝ
  | .inl i => push noisy v i
  | .inr (.inl u) => (a + sign u * (if axis then x else z))/2
  | .inr (.inr _) => s

theorem read_pack (axis : Bool) (v : I → ℝ) (h : ℝ → ℝ → ℝ) (s : ℝ) :
    read axis (pack v h s) = direct axis v (mass h) (first h) (second h) s := by
  funext e
  unfold read push
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_bool]
  rcases e with i | (u|_)
  · simp [resp, pack, atom, direct, push]
  · cases u <;> cases axis <;>
      simp [resp, pack, atom, direct, sign, mass, first, second] <;> ring
  · simp [resp, pack, atom, direct]

omit [Fintype I] [DecidableEq I] in
theorem moments_weights (a x z : ℝ) :
    mass (weights a x z) = a ∧ first (weights a x z) = x ∧ second (weights a x z) = z := by
  unfold mass first second weights
  exact ⟨by ring, by ring, by ring⟩

theorem read_encode (axis : Bool) (v : I → ℝ) (a x z s : ℝ) :
    read axis (encode v a x z s) = direct axis v a x z s := by
  obtain ⟨ha,hx,hz⟩ := moments_weights a x z
  unfold encode
  rw [read_pack, ha, hx, hz]

theorem read_qu (axis : Bool) (p l d : ℝ) :
    read (I := I) axis (qu (corrected p l d)) = read axis (qu (g p l)) := by
  obtain ⟨hm,hx,hz,_⟩ := corrected_moments p l d
  obtain ⟨hm',hx',hz',_⟩ := moments p l
  unfold qu
  rw [read_pack, read_pack, hm, hx, hz, hm', hx', hz']

theorem reg_injective {v w : I → ℝ} (h : push noisy v = push noisy w) : v = w := by
  have mass_eq (u : I → ℝ) : ∑ i, push noisy u i = ∑ i, u i := by
    unfold push
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun i => (noisy_prob i).2, mul_one]
  have hv : ∑ i, v i = ∑ i, w i := by rw [← mass_eq, h, mass_eq]
  have calc' (u : I → ℝ) (i : I) :
      push noisy u i = q*u i + (∑ j, u j)*((1-q)/(Fintype.card I : ℝ)) := by
    simp only [push, noisy, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp [atom, mul_ite, mul_comm]
  funext i
  have hh := congrFun h i
  rw [calc', calc', hv] at hh
  unfold q at hh
  linarith

/- Markov kernels indexed by the input symbol. -/
def channel (C : I → Hidden I → ℝ) (z : I → ℝ) : Hidden I → Hidden I → ℝ
  | .inl i => C i
  | .inr (.inl _) => reg z
  | .inr (.inr _) => sink

theorem channel_prob {C : I → Hidden I → ℝ} {z : I → ℝ}
    (hc : ∀ i, Prob (C i)) (hz : Prob z) (h : Hidden I) :
    Prob (channel C z h) := by
  rcases h with i | (_|_)
  · exact hc i
  · exact reg_prob hz
  · exact sink_prob

theorem channel_sink (C : I → Hidden I → ℝ) (z : I → ℝ) :
    push (channel C z) sink = sink := by
  unfold sink
  rw [push_atom]
  rfl

theorem channel_reg (C : I → Hidden I → ℝ) (z v : I → ℝ) :
    push (channel C z) (reg v) = push C v := by
  funext j
  simp [push, Fintype.sum_sum_type, reg, pack, channel]

theorem channel_reset (C : I → Hidden I → ℝ) (z : I → ℝ) (h : ℝ → ℝ → ℝ)
    (hh : mass h = 1) : push (channel C z) (qu h) = reg z := by
  funext j
  simp only [push, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    qu, pack, channel, sign, ite_true, Bool.false_eq_true, ite_false,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  unfold mass at hh
  rw [← add_mul, ← add_mul, ← add_mul, ← add_assoc, hh, one_mul]

def letter (e : ℝ) (B : I → I → ℝ) (i : I) := mix e sink (reg (B i))

theorem letter_prob {e : ℝ} {B : I → I → ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hb : ∀ i, Prob (B i)) (i : I) : Prob (letter e B i) :=
  prob_mix he he' sink_prob (reg_prob (hb i))

theorem letter_action (e : ℝ) (B : I → I → ℝ) (z : I → ℝ)
    {v : I → ℝ} (hv : Prob v) :
    push (channel (letter e B) z) (reg v) = mix e sink (reg (push B v)) := by
  rw [channel_reg]
  funext j
  simp only [letter, push, mix, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hv.2,
    one_mul]
  rcases j with j | (⟨u,w⟩ | _)
  · simp [reg, pack, push, Finset.mul_sum, mul_left_comm]
  · simp [reg, pack]
  · simp [reg, pack]

/- The signed decoder names its output independently of the correction. -/

def target (p l : ℝ) : Hidden I → ℝ := mix q sink (qu (g p l))

theorem target_prob {p l : ℝ} (hp : 0 ≤ p) (hl : l < 1) (h : p ≤ l) :
    Prob (target (I := I) p l) :=
  prob_mix (by norm_num [q]) (by norm_num [q]) sink_prob
    (qu_prob ((threshold hp hl).mpr h) (moments p l).1)

def delta (o : I) (l : ℝ) (i : I) : ℝ := if i = o then -l/16 else (1-l)/16

def decoder (o : I) (l : ℝ) (f : I → ℝ) (i : I) :=
  mix q (sink (I := I)) (qu (corrected (f i) l (delta o l i)))

theorem decoder_prob (o : I) {l : ℝ} {f : I → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (ho : f o = 0)
    (hl : 0 < l) (hu : l < 1) (i : I) : Prob (decoder o l f i) := by
  apply prob_mix (by norm_num [q]) (by norm_num [q]) sink_prob
  apply qu_prob _ (corrected_moments _ _ _).1
  by_cases h : i = o
  · subst i
    rw [ho, delta, ite_eq_left rfl]
    exact (dead_profile hl hu).1
  · rw [delta, ite_eq_right h]
    exact (ordinary_profile (hf i).1 (hf i).2 hl hu).1

/-- This calculation does not assume that the acceptance weight is below the cutpoint. -/
theorem decoder_read (o : I) (l : ℝ) (f : I → ℝ) (axis : Bool) (i : I) :
    read axis (decoder o l f i) = read axis (target (f i) l) := by
  unfold read decoder target
  rw [push_mix, push_mix]
  exact congrArg (mix q (push (resp axis) sink)) (read_qu axis _ _ _)

theorem decoder_action (o : I) (l : ℝ) (f z : I → ℝ) (ho : f o = 0)
    {i : I} (hi : i ≠ o) :
    push (channel (decoder o l f) z) (reg (basis o l i)) = target (l*f i) l := by
  rw [channel_reg, basis, push_mix, push_atom, push_atom]
  unfold decoder delta
  rw [ho, ite_eq_left rfl, ite_eq_right hi]
  funext j
  rcases j with j | (⟨u,w⟩ | _)
  · simp [mix, target, qu, pack]
    ring
  · simp only [mix, target, qu, pack]
    have hh := mixture (f i) l (sign u) (sign w)
    unfold dead ordinary at hh
    exact by linarith only [congrArg (fun x => q*x) hh]
  · simp [mix, target, qu, pack]
    ring

theorem omitted_defect (o : I) (l : ℝ) (f z : I → ℝ) (ho : f o = 0)
    (u w : Bool) :
    let h : Hidden I := .inr (.inl (u,w))
    push (channel (decoder o l f) z) (reg (basis o l o)) h - target 0 l h =
      -(sign u * sign w) * l / 64 := by
  dsimp only
  rw [basis_zero, channel_reg, push_atom, decoder, ho, delta, ite_eq_left rfl]
  simp only [mix, target, qu, pack, corrected, q]
  ring

theorem target_basis_prob {l : ℝ} {f : I → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hl : 0 < l) (hu : l < 1) (i : I) :
    Prob (target (I := I) (l*f i) l) := by
  apply target_prob (mul_nonneg hl.le (hf i).1) hu
  exact mul_le_of_le_one_right hl.le (hf i).2

theorem push_twice {A B C : Type} [Fintype A] [Fintype B] (K : A → B → ℝ)
    (L : B → C → ℝ) (v : A → ℝ) :
    push L (push K v) = push (fun i => push L (K i)) v := by
  funext j
  simp only [push, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Same two measurement menus for *every* input law, including all independently
prepared output labels. No optimality or feasibility assumption enters here. -/
theorem same_table (o : I) (l : ℝ) (f z : I → ℝ) (axis : Bool) (v : Hidden I → ℝ) :
    read axis (push (channel (decoder o l f) z) v) =
    read axis (push (channel (fun i => target (f i) l) z) v) := by
  unfold read
  rw [push_twice, push_twice]
  apply congrArg (fun K => push K v)
  funext i
  rcases i with i | (_|_)
  · exact decoder_read o l f axis i
  · rfl
  · rfl

def acceptance (f v : I → ℝ) : ℝ := ∑ i, v i * f i

omit [DecidableEq I] in
theorem affine_g (f : I → ℝ) {v : I → ℝ} (hv : Prob v) (l u w : ℝ) :
    (∑ i, v i * g (f i) l u w) = g (acceptance f v) l u w := by
  have h (p : ℝ) : g p l u w = g 0 l u w + p*((u+w)/32) := by unfold g t; ring
  rw [h (acceptance f v)]
  simp_rw [show ∀ i, g (f i) l u w = _ from fun i => h (f i)]
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
    hv.2, one_mul, acceptance]

theorem target_push (f : I → ℝ) {v : I → ℝ} (hv : Prob v) (l : ℝ) :
    push (fun i => target (I := I) (f i) l) v = target (acceptance f v) l := by
  funext j
  simp only [target, push, mix, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
     hv.2, one_mul]
  rcases j with i | (⟨u,w⟩ | _)
  · simp [qu, pack]
  · simp only [qu, pack, mul_left_comm (v _) q, ← Finset.mul_sum, affine_g f hv]
  · simp [qu, pack]

theorem decoder_physical (o : I) (l : ℝ) (f z : I → ℝ) (axis : Bool)
    {v : I → ℝ} (hv : Prob v) :
    read axis (push (channel (decoder o l f) z) (reg v)) =
    read axis (target (acceptance f v) l) := by
  rw [same_table, channel_reg, target_push f hv]

theorem acceptance_basis (o : I) (l : ℝ) (f : I → ℝ) (ho : f o = 0) (i : I) :
    acceptance f (basis o l i) = l*f i := by
  simp [acceptance, basis, mix, add_mul, Finset.sum_add_distrib,
    atom, ite_mul, ho]

/- The physical table in register / trace / X / Z / sink coordinates. -/

structure Block (I : Type) where
  v : I → ℝ
  a : ℝ
  x : ℝ
  z : ℝ
  s : ℝ

def assignment (b : Block I) := encode b.v b.a b.x b.z b.s
def measure (axis : Bool) (b : Block I) := direct axis b.v b.a b.x b.z b.s

def Areg (v : I → ℝ) : Block I := ⟨v,0,0,0,0⟩
def S : Block I := ⟨fun _ => 0,0,0,0,1⟩
def eigenBlock (axis plus : Bool) : Block I :=
  ⟨fun _ => 0, 1, if axis then sign plus else 0, if axis then 0 else sign plus, 0⟩
def letterBlock (e : ℝ) (v : I → ℝ) : Block I := ⟨fun j => e*v j,0,0,0,1-e⟩
def decoderBlock (p l : ℝ) : Block I :=
  ⟨fun _ => 0, q, q*t p l, q*t p l, 1-q⟩

omit [Fintype I] [DecidableEq I] in
theorem assignment_reg (v : I → ℝ) : assignment (Areg v) = reg v := by
  funext h
  rcases h with i | (⟨_,_⟩ | _) <;> simp [assignment, encode, Areg, reg, pack, weights]

omit [Fintype I] in
theorem assignment_sink : assignment (S (I := I)) = sink := by
  funext h
  rcases h with i | (⟨_,_⟩ | ⟨⟩) <;> simp [assignment, encode, S, sink, pack, weights, atom]

omit [Fintype I] [DecidableEq I] in
theorem assignment_eigen (a b : Bool) : assignment (eigenBlock (I := I) a b) = eigen a b := by
  cases a <;> rfl

omit [Fintype I] in
theorem assignment_letter (e : ℝ) (v : I → ℝ) :
    assignment (letterBlock e v) = mix e sink (reg v) := by
  funext h
  rcases h with i | (⟨_,_⟩ | ⟨⟩) <;>
    simp [assignment, encode, letterBlock, reg, mix, sink, pack, weights, atom]

omit [Fintype I] in
theorem assignment_decoder (p l : ℝ) :
    assignment (decoderBlock (I := I) p l) = target p l := by
  funext h
  rcases h with i | (⟨_,_⟩ | ⟨⟩) <;>
    simp [assignment, encode, decoderBlock, target, qu, mix, sink, pack, weights, atom, g]
  ring

theorem measured (axis : Bool) (b : Block I) : read axis (assignment b) = measure axis b :=
  read_encode axis b.v b.a b.x b.z b.s

/-- Sector measurement followed by the indicated preparations. The qubit
block contributes only its trace on a non-bypass channel. -/
def laboratory (out : I → Block I) (reset : I → ℝ) (b : Block I) (axis : Bool) (e : Event I) :=
  (∑ i, b.v i * measure axis (out i) e) +
    b.a * measure axis (Areg reset) e + b.s * measure axis S e

theorem laboratory_match (out : I → Block I) (reset : I → ℝ)
    (C : I → Hidden I → ℝ) (axis : Bool)
    (hc : ∀ i, read axis (C i) = measure axis (out i)) (b : Block I) :
    read axis (push (channel C reset) (assignment b)) = laboratory out reset b axis := by
  funext e
  unfold read
  rw [push_twice]
  change (∑ h, assignment b h * read axis (channel C reset h) e) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  unfold laboratory
  rw [← measured axis (Areg reset), assignment_reg, ← measured axis S, assignment_sink]
  simp only [Fintype.sum_bool, Fintype.sum_unique, assignment, encode, pack, channel, hc,
    sign, ite_true, Bool.false_eq_true, ite_false, weights]
  ring

variable {J : Type} [Fintype J]

/-- The tag injection allocates different basis resets to each non-bypass
channel. State 0 is denoted by o. No language safety condition is assumed. -/
structure Data (I J : Type) [Fintype I] where
  o : I
  l : ℝ
  lo : 0 < l
  hi : l < 1
  r : I → ℝ
  initial : Prob r
  f : I → ℝ
  bounded : ∀ i, 0 ≤ f i ∧ f i ≤ 1
  reject : f o = 0
  B : J → I → I → ℝ
  stochastic : ∀ j i, Prob (B j i)
  tag : Option J → I
  distinct : Function.Injective tag

/-- Basis, start, sink, eigenstate and named channel output. -/
abbrev Prep (I J : Type) := I ⊕ Unit ⊕ Unit ⊕ (Bool × Bool) ⊕ (Option J × I)

namespace Data

variable (d : Data I J)

def rate (J : Type) [Fintype J] : ℝ := epsilon (Fintype.card J)

def reset (a : Option J) := basis d.o d.l (d.tag a)
def output : Option J → I → Block I
  | none, i => decoderBlock (d.f i) d.l
  | some a, i => letterBlock (rate J) (d.B a i)
def named : Prep I J → Block I
  | .inl i => Areg (basis d.o d.l i)
  | .inr (.inl _) => Areg d.r
  | .inr (.inr (.inl _)) => S
  | .inr (.inr (.inr (.inl (a,u)))) => eigenBlock a u
  | .inr (.inr (.inr (.inr (none,i)))) => decoderBlock (d.l*d.f i) d.l
  | .inr (.inr (.inr (.inr (some a,i)))) =>
    letterBlock (rate J) (push (d.B a) (basis d.o d.l i))

def namedOutput (a : Option J) (i : I) : Prep I J := .inr (.inr (.inr (.inr (a,i))))
def law (p : Prep I J) := assignment (d.named p)

def columns : Option J → I → Hidden I → ℝ
  | none => decoder d.o d.l d.f
  | some a => letter (rate J) (d.B a)

def kernel : Option (Option J) → Hidden I → Hidden I → ℝ
  | none => atom
  | some a => channel (d.columns a) (d.reset a)

def table (p : Prep I J) : Option (Option J) → Bool → Event I → ℝ
  | none, axis => measure axis (d.named p)
  | some a, axis => laboratory (d.output a) (d.reset a) (d.named p) axis

theorem table_match (p : Prep I J) (a : Option (Option J)) (axis : Bool) :
    read axis (push (d.kernel a) (d.law p)) = d.table p a axis := by
  cases a with
  | none =>
    rw [kernel, bypass]
    exact measured axis (d.named p)
  | some a =>
    apply laboratory_match (d.output a) (d.reset a) (d.columns a) axis _ (d.named p)
    intro i
    cases a with
    | none =>
      rw [columns, decoder_read, output, ← measured, assignment_decoder]
    | some a =>
      rw [columns, output, ← measured, assignment_letter]
      rfl

theorem sink_fixed (a : Option J) :
    push (d.kernel (some a)) (d.law (.inr (.inr (.inl ())))) = d.law (.inr (.inr (.inl ()))) := by
  simp only [law, named, assignment_sink, kernel, channel_sink]

theorem reset_eigen (a : Option J) (axis u : Bool) :
    push (d.kernel (some a)) (eigen axis u) = reg (d.reset a) := by
  apply channel_reset
  cases axis <;> exact (moments_weights _ _ _).1

theorem action_exact (a : Option J) (i : I) (h : a ≠ none ∨ i ≠ d.o) :
    push (d.kernel (some a)) (d.law (.inl i)) = d.law (namedOutput a i) := by
  cases a with
  | none =>
    simp only [kernel, law, namedOutput, named, columns, assignment_reg, assignment_decoder]
    exact decoder_action d.o d.l d.f _ d.reject (h.resolve_left (by simp))
  | some a =>
    simp only [kernel, law, namedOutput, named, columns, assignment_reg, assignment_letter]
    exact letter_action _ _ _ (basis_prob d.o d.lo d.hi i)

theorem omitted :
    push (d.kernel (some none)) (d.law (.inl d.o)) ≠ d.law (namedOutput none d.o) := by
  intro he
  simp only [kernel, law, namedOutput, named, columns, assignment_reg, assignment_decoder,
    d.reject, mul_zero] at he
  have h := omitted_defect d.o d.l d.f (d.reset none) d.reject false false
  simp only [he, sub_self, sign, Bool.false_eq_true, ite_false] at h
  linarith [d.lo]

variable [Nonempty J]

theorem law_prob (p : Prep I J) : Prob (d.law p) := by
  obtain ⟨he,he'⟩ := epsilon_valid (Fintype.card_pos (α := J))
  rcases p with i | (_ | (_ | (⟨a,u⟩ | ⟨_|a,i⟩)))
  · rw [law, named, assignment_reg]
    exact reg_prob (basis_prob _ d.lo d.hi _)
  · rw [law, named, assignment_reg]
    exact reg_prob d.initial
  · rw [law, named, assignment_sink]
    exact sink_prob
  · rw [law, named, assignment_eigen]
    exact eigen_prob a u
  · rw [law, named, assignment_decoder]
    exact target_basis_prob d.bounded d.lo d.hi i
  · rw [law, named, assignment_letter]
    exact prob_mix he.le he' sink_prob
      (reg_prob (push_prob (d.stochastic a) (basis_prob _ d.lo d.hi _)))

theorem kernel_prob (a : Option (Option J)) (h : Hidden I) : Prob (d.kernel a h) := by
  cases a with
  | none => exact prob_atom h
  | some a =>
    apply channel_prob _ (basis_prob d.o d.lo d.hi (d.tag a))
    cases a with
    | none => exact decoder_prob d.o d.bounded d.reject d.lo d.hi
    | some a =>
      obtain ⟨he,he'⟩ := epsilon_valid (Fintype.card_pos (α := J))
      exact letter_prob he.le he' (d.stochastic a)

theorem table_prob (p : Prep I J) (a : Option (Option J)) (axis : Bool) :
    Prob (d.table p a axis) := by
  rw [← d.table_match]
  exact push_prob (resp_prob axis) (push_prob (d.kernel_prob a) (d.law_prob p))

end Data

/- Identity audit. First, bypass tomography and signed preparation laws. -/

def combine {T : Type} [Fintype T] (c : T → ℝ) (b : T → Block I) : Block I :=
  ⟨fun i => ∑ j, c j * (b j).v i, ∑ j, c j * (b j).a,
   ∑ j, c j * (b j).x, ∑ j, c j * (b j).z, ∑ j, c j * (b j).s⟩

omit [DecidableEq I] [Fintype I] in
theorem combine_assignment {T : Type} [Fintype T] (c : T → ℝ) (b : T → Block I) :
    push (fun j => assignment (b j)) c = assignment (combine c b) := by
  funext h
  exact encode_linear c (fun j => (b j).v) (fun j => (b j).a) (fun j => (b j).x)
    (fun j => (b j).z) (fun j => (b j).s) h

theorem combine_measure {T : Type} [Fintype T] (c : T → ℝ) (b : T → Block I) (axis : Bool) :
    push (fun j => measure axis (b j)) c = measure axis (combine c b) := by
  simp_rw [← measured]
  unfold read
  rw [← push_twice, combine_assignment]

def ZeroBlock (b : Block I) := (∀ i, b.v i = 0) ∧ b.a = 0 ∧ b.x = 0 ∧ b.z = 0 ∧ b.s = 0

theorem measure_separates (b : Block I) (h : ∀ axis e, measure axis b e = 0) : ZeroBlock b := by
  have hv : push noisy b.v = push noisy (fun _ : I => 0) := by
    funext i
    have hi := h true (.inl i)
    change push noisy b.v i = 0 at hi
    rw [hi]
    simp [push]
  have hx := h true (.inr (.inl true))
  have hn := h true (.inr (.inl false))
  have hz := h false (.inr (.inl true))
  simp [measure, direct, sign] at hx hn hz
  exact ⟨fun i => congrFun (reg_injective hv) i, by linarith, by linarith, by linarith,
    h true (.inr (.inr ()))⟩

omit [DecidableEq I] [Fintype I] in
theorem assignment_zero (b : Block I) (h : ZeroBlock b) (j : Hidden I) :
    assignment b j = 0 := by
  obtain ⟨hv,ha,hx,hz,hs⟩ := h
  rcases j with i | (⟨_,_⟩ | _) <;> simp [assignment, encode, pack, weights, hv, ha, hx, hz, hs]

namespace Data
variable (d : Data I J)

theorem prep_null (c : Prep I J → ℝ)
    (h : ∀ axis e, (∑ p, c p * d.table p none axis e) = 0) : ZeroBlock (combine c d.named) := by
  apply measure_separates
  intro axis e
  rw [← combine_measure]
  exact h axis e

theorem prep_relations (c : Prep I J → ℝ)
    (h : ∀ axis e, (∑ p, c p * d.table p none axis e) = 0) (j : Hidden I) :
    (∑ p, c p * d.law p j) = 0 := by
  change push (fun p => assignment (d.named p)) c j = 0
  rw [combine_assignment]
  exact assignment_zero _ (d.prep_null c h) j

end Data

/- For an arbitrary real relation between events, its value on the four sign
points has no parity term. The two pairs of eigenstates then detect it. -/

def effect (w : Bool × Event I → ℝ) (h : Hidden I) :=
  ∑ e, w e * resp e.1 h e.2

def eval (w : Bool × Event I → ℝ) (v : Hidden I → ℝ) :=
  ∑ h, v h * effect w h

theorem eval_read (w : Bool × Event I → ℝ) (v : Hidden I → ℝ) :
    eval w v = ∑ e, w e * read e.1 v e.2 := by
  simp only [eval, effect, read, push, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem eval_reg (w : Bool × Event I → ℝ) (v : I → ℝ) :
    eval w (reg v) = ∑ i, v i * effect w (.inl i) := by
  simp [eval, reg, pack, Fintype.sum_sum_type]

theorem eval_basis (w : Bool × Event I → ℝ) (o : I) (l : ℝ) (i : I) :
    eval w (reg (basis o l i)) =
      (1-l)*effect w (.inl o) + l*effect w (.inl i) := by
  rw [eval_reg]
  simp [basis, mix, atom, add_mul, Finset.sum_add_distrib, ite_mul]

def signValue (w : Bool × Event I → ℝ) (u v : Bool) : ℝ := effect w (.inr (.inl (u,v)))

theorem effect_parity (w : Bool × Event I → ℝ) :
    signValue w true true + signValue w false false =
    signValue w true false + signValue w false true := by
  unfold signValue effect
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,e⟩ _
  cases a <;> simp [resp, add_comm]

theorem eigen_detect (w : Bool × Event I → ℝ) (h : ∀ a u, eval w (eigen a u) = 0)
    (u v : Bool) : signValue w u v = 0 := by
  have hx := h true true
  have hn := h true false
  have hz := h false true
  have hp := effect_parity w
  simp [eval, eigen, qu, pack, Fintype.sum_sum_type, Fintype.sum_prod_type, weights,
    sign] at hx hn hz
  unfold signValue at hp ⊢
  cases u <;> cases v <;> linarith

namespace Data
variable (d : Data I J)

theorem effect_relations (w : Bool × Event I → ℝ)
    (h : ∀ p, ∑ e, w e * d.table p none e.1 e.2 = 0) (j : Hidden I) :
    (∑ e, w e * resp e.1 j e.2) = 0 := by
  have hv (p : Prep I J) : eval w (d.law p) = 0 := by
    rw [eval_read]
    simp only [law, measured]
    exact h p
  change effect w j = 0
  rcases j with i | (⟨u,v⟩ | ⟨⟩)
  · have hi := hv (.inl i)
    have ho := hv (.inl d.o)
    simp only [law, named, assignment_reg, eval_basis] at hi ho
    have hz : effect w (.inl d.o) = 0 := by linarith
    rw [hz, mul_zero, zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_left d.lo.ne'
  · apply eigen_detect w _ u v
    intro a b
    have he := hv (.inr (.inr (.inr (.inl (a,b)))))
    rw [law, named, assignment_eigen] at he
    exact he
  · have he := hv (.inr (.inr (.inl ())))
    rw [law, named, assignment_sink] at he
    simpa [eval, sink, atom, ite_mul] using he

end Data

/- Distinct reset tags force independence even on one input and one test. -/
namespace Data

variable (d : Data I J)

def xplus : Prep I J := .inr (.inr (.inr (.inl (true,true))))

theorem reset_injective (c : Option J → ℝ) (h : ∀ i, push d.reset c i = 0)
    (a : Option J) : c a = 0 := by
  have ordinary_zero (b : Option J) (hb : d.tag b ≠ d.o) : c b = 0 := by
    have he := h (d.tag b)
    unfold push at he
    rw [Fintype.sum_eq_single b] at he
    · simp [reset, basis, mix, atom, Ne.symm hb] at he
      exact he.resolve_right d.lo.ne'
    · intro t ht
      have hd : d.tag t ≠ d.tag b := fun hh => ht (d.distinct hh)
      simp [reset, basis, mix, atom, Ne.symm hb, hd]
  by_cases ha : d.tag a = d.o
  · have he := h d.o
    unfold push at he
    rw [Fintype.sum_eq_single a] at he
    · simpa [reset, ha, basis_zero, atom] using he
    · intro b hb
      have hn : d.tag b ≠ d.o := fun hh => hb (d.distinct (hh.trans ha.symm))
      rw [ordinary_zero b hn, zero_mul]
  · exact ordinary_zero a ha

theorem plus_out (a : Option J) (e : Event I) :
    d.table xplus (some a) true e = measure true (Areg (d.reset a)) e := by
  rw [← table_match, law, xplus, named, assignment_eigen, reset_eigen,
    ← assignment_reg, measured]

theorem channel_independent (c : Option (Option J) → ℝ)
    (h : ∀ e, ∑ a, c a * d.table xplus a true e = 0) (j : Option (Option J)) :
    c j = 0 := by
  have h0 : c none = 0 := by
    have he := h (.inr (.inl true))
    rw [Fintype.sum_option] at he
    simp_rw [d.plus_out] at he
    simpa [xplus, table, named, measure, direct, eigenBlock, Areg, sign] using he
  cases j with
  | none => exact h0
  | some j =>
    apply d.reset_injective (fun a => c (some a)) _ j
    have hv : push noisy (push d.reset (fun a => c (some a))) =
        push noisy (fun _ : I => 0) := by
      rw [push_twice]
      funext i
      have he := h (.inl i)
      rw [Fintype.sum_option, h0, zero_mul, zero_add] at he
      simp_rw [d.plus_out] at he
      rw [show push noisy (fun _ : I => 0) i = 0 by simp [push]]
      exact he
    intro i
    exact congrFun (reg_injective hv) i

end Data

/- Quantum positivity on the actual direct sum. We use real entries throughout.
The two sign positions of Event I now index the computational qubit basis,
even when the final measurement is the X measurement. -/

def entry (b : Block I) : Event I → Event I → ℝ
  | .inl i, .inl j => if i = j then b.v i else 0
  | .inr (.inl u), .inr (.inl v) =>
    if u = v then (b.a + sign u * b.z)/2 else b.x/2
  | .inr (.inr _), .inr (.inr _) => b.s
  | _, _ => 0

omit [Fintype I] in
theorem entry_symm (b : Block I) (i j : Event I) : entry b i j = entry b j i := by
  rcases i with i | (u | ⟨⟩) <;> rcases j with j | (v | ⟨⟩) <;> try rfl
  · by_cases h : i = j
    · subst j; rfl
    · simp [entry, h, Ne.symm h]
  · by_cases h : u = v
    · subst v; rfl
    · simp [entry, h, Ne.symm h]

def Density (b : Block I) : Prop :=
  (∀ i, 0 ≤ b.v i) ∧ 0 ≤ b.s ∧ (∑ i, b.v i) + b.a + b.s = 1 ∧
  ∀ r s, 0 ≤ form b.a b.x b.z r s

theorem entry_trace (b : Block I) (hb : Density b) : ∑ i, entry b i i = 1 := by
  simp [Fintype.sum_sum_type, entry, sign]
  linarith [hb.2.2.1]

theorem entry_positive (b : Block I) (hb : Density b) (v : Event I → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * entry b i j * v j := by
  have ha : 0 ≤ ∑ i, v (.inl i) * b.v i * v (.inl i) := by
    apply Finset.sum_nonneg
    intro i _
    have h := mul_nonneg (hb.1 i) (sq_nonneg (v (.inl i)))
    nlinarith only [h]
  have hs := mul_nonneg hb.2.1 (sq_nonneg (v (.inr (.inr ()))))
  have hq := hb.2.2.2 (v (.inr (.inl true))) (v (.inr (.inl false)))
  unfold form at hq
  simp [Fintype.sum_sum_type, entry, sign, mul_ite, ite_mul]
  nlinarith only [ha, hs, hq]

omit [DecidableEq I] in
theorem density_reg {v : I → ℝ} (hv : Prob v) : Density (Areg v) :=
  ⟨hv.1,le_rfl,by simp [Areg, hv.2], by simp [Areg, form]⟩

omit [DecidableEq I] in
theorem density_sink : Density (S (I := I)) := by
  simp [Density, S, form]

omit [DecidableEq I] in
theorem density_eigen (axis plus : Bool) : Density (eigenBlock (I := I) axis plus) := by
  refine ⟨fun _ => le_rfl, le_rfl, by simp [eigenBlock], ?_⟩
  intro r s
  let b : Block I := eigenBlock axis plus
  have h : b.x^2 + b.z^2 ≤ 1 := by
    cases axis <;> cases plus <;> norm_num [b, eigenBlock, sign]
  have hq := qubit_psd h r s 0 0
  rw [show form 1 b.x b.z 0 0 = 0 by simp [form], add_zero] at hq
  exact hq

omit [DecidableEq I] in
theorem density_letter {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    {v : I → ℝ} (hv : Prob v) : Density (letterBlock e v) := by
  refine ⟨fun i => mul_nonneg he (hv.1 i), sub_nonneg.mpr he', ?_, by simp [letterBlock, form]⟩
  simp [letterBlock, ← Finset.mul_sum, hv.2]

omit [DecidableEq I] in
theorem density_decoder {p l : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hl : 0 < l) (hu : l < 1) :
    Density (decoderBlock (I := I) p l) := by
  refine ⟨fun _ => le_rfl, by norm_num [decoderBlock,q], by simp [decoderBlock], ?_⟩
  intro r s
  have h := decoder_psd hp hp' hl hu r s 0 0
  rw [show form 1 (t p l) (t p l) 0 0 = 0 by simp [form], add_zero] at h
  change 0 ≤ form q (q*t p l) (q*t p l) r s
  rw [show form q (q*t p l) (q*t p l) r s = q * form 1 (t p l) (t p l) r s by unfold form; ring]
  exact mul_nonneg (by norm_num [q]) h

namespace Data

variable (d : Data I J) [Nonempty J]

theorem named_density (p : Prep I J) : Density (d.named p) := by
  obtain ⟨he,he'⟩ := epsilon_valid (Fintype.card_pos (α := J))
  rcases p with i | (_ | (_ | (⟨a,u⟩ | ⟨_|a,i⟩)))
  · exact density_reg (basis_prob _ d.lo d.hi _)
  · exact density_reg d.initial
  · exact density_sink
  · exact density_eigen a u
  · exact density_decoder (mul_nonneg d.lo.le (d.bounded i).1)
      ((mul_le_of_le_one_right d.lo.le (d.bounded i).2).trans d.hi.le) d.lo d.hi
  · exact density_letter he.le he'
      (push_prob (d.stochastic a) (basis_prob _ d.lo d.hi i))

/-- The diagonal Choi blocks of each measure-and-prepare transformation. -/
def onSymbol (a : Option J) : Event I → Block I
  | .inl i => d.output a i
  | .inr (.inl _) => Areg (d.reset a)
  | .inr (.inr _) => S

theorem symbol_density (a : Option J) (i : Event I) : Density (d.onSymbol a i) := by
  rcases i with i | (_ | _)
  · cases a with
    | none => exact density_decoder (d.bounded i).1 (d.bounded i).2 d.lo d.hi
    | some j =>
      obtain ⟨he,he'⟩ := epsilon_valid (Fintype.card_pos (α := J))
      exact density_letter he.le he' (d.stochastic j i)
  · exact density_reg (basis_prob _ d.lo d.hi _)
  · exact density_sink

def choi (a : Option (Option J)) (i u j v : Event I) : ℝ :=
  match a with
  | none => atom i u * atom j v
  | some b => if i = j then entry (d.onSymbol b i) u v else 0

omit [Nonempty J] in
theorem choi_symm (a : Option (Option J)) (i u j v : Event I) :
    d.choi a i u j v = d.choi a j v i u := by
  cases a with
  | none => exact mul_comm _ _
  | some b =>
    by_cases h : i = j
    · subst j; simp [choi, entry_symm _ u v]
    · simp [choi, h, Ne.symm h]

theorem choi_trace (a : Option (Option J)) (i j : Event I) :
    ∑ u, d.choi a i u j u = atom i j := by
  cases a with
  | none => simp [choi, atom]
  | some b =>
    by_cases h : i = j
    · subst j
      simpa [choi, atom] using entry_trace _ (d.symbol_density b i)
    · simp [choi, atom, h]

def choiForm (a : Option (Option J)) (v : Event I → Event I → ℝ) :=
  ∑ i, ∑ u, ∑ j, ∑ w, v i u * d.choi a i u j w * v j w

theorem choi_positive (a : Option (Option J)) (v : Event I → Event I → ℝ) :
    0 ≤ d.choiForm a v := by
  cases a with
  | none =>
    have h : d.choiForm none v = (∑ i, v i i)^2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      simp [choiForm, choi, atom, ite_mul, mul_ite]
    rw [h]
    exact sq_nonneg _
  | some b =>
    unfold choiForm
    apply Finset.sum_nonneg
    intro i _
    simpa [choi, mul_ite, ite_mul, Finset.sum_ite_irrel] using
      entry_positive _ (d.symbol_density b i) (v i)

/-- Real symmetry, positivity for a real and imaginary test array and output
partial trace. This is the finite Choi certificate, including for the bypass. -/
theorem choi_certificate (a : Option (Option J)) :
    (∀ i u j v, d.choi a i u j v = d.choi a j v i u) ∧
    (∀ x y, 0 ≤ d.choiForm a x + d.choiForm a y) ∧
    (∀ i j, ∑ u, d.choi a i u j u = atom i j) :=
  ⟨d.choi_symm a, fun x y => add_nonneg (d.choi_positive a x) (d.choi_positive a y),
    d.choi_trace a⟩

end Data

/- The POVM and its direct trace pairing. -/

def observable (axis : Bool) : Event I → Block I
  | .inl j => Areg (fun i => noisy i j)
  | .inr (.inl u) => eigenBlock axis u
  | .inr (.inr _) => S

theorem observable_positive (axis : Bool) (e : Event I) (v : Event I → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * entry (observable axis e) i j * v j := by
  apply entry_positive
  rcases e with j | (u|⟨⟩)
  · apply density_reg
    have h (i : I) : noisy i j = noisy j i := by simp [noisy, atom, eq_comm]
    simp_rw [h]
    exact noisy_prob j
  · exact density_eigen axis u
  · exact density_sink

theorem observable_total (axis : Bool) (i j : Event I) :
    ∑ e, entry (observable axis e) i j = atom i j := by
  rcases i with i | (u | ⟨⟩) <;> rcases j with j | (v | ⟨⟩)
  · by_cases h : i = j
    · subst j
      simp [Fintype.sum_sum_type, observable, entry, Areg, S, eigenBlock, atom, (noisy_prob i).2]
    · simp [entry, h, atom]
  · simp [entry, atom]
  · simp [entry, atom]
  · simp [entry, atom]
  · cases u <;> cases v <;> cases axis <;>
      norm_num [Fintype.sum_sum_type, observable, entry, Areg, S, eigenBlock, atom, sign]
  · simp [entry, atom]
  · simp [entry, atom]
  · simp [entry, atom]
  · simp [Fintype.sum_sum_type, observable, entry, Areg, S, eigenBlock, atom]

theorem born (axis : Bool) (b : Block I) (e : Event I) :
    (∑ i, ∑ j, entry b i j * entry (observable axis e) j i) = measure axis b e := by
  rcases e with i | (u|⟨⟩)
  · simp [Fintype.sum_sum_type, observable, entry, Areg, mul_ite, ite_mul,
      measure, direct, push]
  · cases axis <;> cases u <;>
      simp [Fintype.sum_sum_type, observable, entry, eigenBlock, mul_ite, ite_mul,
        measure, direct, sign] <;> ring
  · simp [Fintype.sum_sum_type, observable, entry, S, measure, direct]

theorem sum_basis (o : I) (l : ℝ) (i : I) (u : I → ℝ) :
    (∑ j, basis o l i j * u j) = (1-l)*u o + l*u i := by
  simp [basis, mix, atom, add_mul, Finset.sum_add_distrib, ite_mul]

theorem trace_mixture {T : Type} [Fintype T] (p : T → ℝ)
    (b : T → Block I) (axis : Bool) (e : Event I) :
    (∑ u, ∑ v, (∑ i, p i * entry (b i) u v) * entry (observable axis e) v u) =
      ∑ i, p i * measure axis (b i) e := by
  simp_rw [Finset.sum_mul, mul_assoc]
  have inner (u : Event I) := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun v i => p i * (entry (b i) u v * entry (observable axis e) v u))
  simp_rw [inner]
  rw [Finset.sum_comm (f := fun u i => ∑ v, p i *
      (entry (b i) u v * entry (observable axis e) v u))]
  simp_rw [← Finset.mul_sum, born]

namespace Data

variable (d : Data I J)

/-- Unnormalized Choi convention, contraction over the input indices. -/
def evolve (a : Option (Option J)) (b : Block I) (u v : Event I) :=
  ∑ i, ∑ j, entry b i j * d.choi a i u j v

theorem evolve_none (b : Block I) (u v : Event I) :
    d.evolve none b u v = entry b u v := by
  simp [evolve, choi, atom, mul_ite]

theorem evolve_some (a : Option J) (b : Block I) (u v : Event I) :
    d.evolve (some a) b u v = ∑ i, entry b i i * entry (d.onSymbol a i) u v := by
  simp [evolve, choi, mul_ite]

theorem table_born (p : Prep I J) (a : Option (Option J)) (axis : Bool) (e : Event I) :
    (∑ u, ∑ v, d.evolve a (d.named p) u v * entry (observable axis e) v u) =
      d.table p a axis e := by
  cases a with
  | none =>
    simp_rw [d.evolve_none]
    exact born axis (d.named p) e
  | some a =>
    simp_rw [d.evolve_some]
    rw [trace_mixture (fun i => entry (d.named p) i i) (d.onSymbol a) axis e]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_unique, entry,
      onSymbol, table, laboratory, sign, ite_true, Bool.false_eq_true, ite_false]
    ring

theorem physical_sink (a : Option J) (u v : Event I) :
    d.evolve (some a) S u v = entry S u v := by
  rw [evolve_some]
  simp [Fintype.sum_sum_type, entry, S, onSymbol]

theorem evolve_register (a : Option J) (r : I → ℝ) (u v : Event I) :
    d.evolve (some a) (Areg r) u v = ∑ j, r j * entry (d.output a j) u v := by
  rw [evolve_some]
  simp [Fintype.sum_sum_type, entry, Areg, onSymbol]

/-- Every listed action, including the omitted one, is a matrix identity.
No inference from just the two terminal measurement settings is used. -/
theorem physical_action (a : Option J) (i : I) (u v : Event I) :
    d.evolve (some a) (d.named (.inl i)) u v = entry (d.named (namedOutput a i)) u v := by
  rw [named, evolve_register, sum_basis]
  cases a with
  | none =>
    rcases u with j | (x|⟨⟩) <;> rcases v with k | (y|⟨⟩) <;>
      simp [output, namedOutput, named, entry, decoderBlock, d.reject, t]
    · split <;> ring
    · ring
  | some a =>
    rcases u with j | (x|⟨⟩) <;> rcases v with k | (y|⟨⟩) <;>
      simp [output, namedOutput, named, entry, letterBlock, push, sum_basis]
    · split <;> ring
    · ring

end Data

/- Primitive relations, stated as exact equalities of null spaces. -/

theorem null_sum {U V : Type} [Fintype U] [Fintype V] (c : U → ℝ) (f : U → V → ℝ)
    (h : ∀ j, ∑ i, c i * f i j = 0) : ∑ i, c i * (∑ j, f i j) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [h]

omit [Fintype I] in
theorem entry_combine {T : Type} [Fintype T] (c : T → ℝ) (b : T → Block I) (i j : Event I) :
    ∑ a, c a * entry (b a) i j = entry (combine c b) i j := by
  rcases i with i | (u|⟨⟩) <;> rcases j with j | (v|⟨⟩) <;>
    simp [entry, combine, Finset.sum_ite_irrel]
  split <;> simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intros <;> ring

omit [Fintype I] in
theorem zero_entry (b : Block I) (h : ZeroBlock b) (u v : Event I) : entry b u v = 0 := by
  obtain ⟨hv,ha,hx,hz,hs⟩ := h
  rcases u with _ | (_|_) <;> rcases v with _ | (_|_) <;>
    simp [entry, hv, ha, hx, hz, hs]

/-- The computational diagonal reads the register response directly. -/
theorem obs_register (a : Bool) (e : Event I) (i : I) :
    entry (observable a e) (.inl i) (.inl i) = resp a (.inl i) e := by
  rcases e with _ | (_|_) <;> simp [entry, observable, Areg, S, eigenBlock, resp]

theorem obs_sink (a : Bool) (e : Event I) :
    entry (observable a e) (.inr (.inr ())) (.inr (.inr ())) = resp a (.inr (.inr ())) e := by
  rcases e with _ | (_|⟨⟩) <;> simp [entry, observable, Areg, S, eigenBlock, resp, atom]

theorem obs_diagonal (a : Bool) (e : Event I) (u : Bool) :
    entry (observable a e) (.inr (.inl u)) (.inr (.inl u)) =
    (resp a (.inr (.inl (true,u))) e + resp a (.inr (.inl (false,u))) e)/2 := by
  rcases e with _ | (v|⟨⟩)
  · simp [entry, observable, Areg, resp, atom]
  · cases a <;> cases u <;> cases v <;> norm_num [entry, observable, eigenBlock, sign, resp, atom]
  · simp [entry, observable, S, resp, atom]

theorem obs_cross (a : Bool) (e : Event I) (u v : Bool) (h : u ≠ v) :
    entry (observable a e) (.inr (.inl u)) (.inr (.inl v)) =
    (resp a (.inr (.inl (true,true))) e - resp a (.inr (.inl (false,true))) e)/2 := by
  rcases e with _ | (b|⟨⟩)
  · simp [entry, h, observable, Areg, resp, atom]
  · cases a <;> cases b <;> norm_num [entry, h, observable, eigenBlock, sign, resp, atom]
  · simp [entry, h, observable, S, resp, atom]

namespace Data
variable (d : Data I J)

/-- Preparation identities tested against every table column. -/
theorem prep_iff (c : Prep I J → ℝ) :
    (∀ a axis e, ∑ p, c p * d.table p a axis e = 0) ↔
    (∀ i j, ∑ p, c p * entry (d.named p) i j = 0) := by
  constructor
  · intro h i j
    rw [entry_combine]
    exact zero_entry _ (d.prep_null c (h none)) i j
  · intro h a axis e
    simp_rw [← table_born]
    apply null_sum
    intro u
    apply null_sum
    intro v
    simp only [← mul_assoc, ← Finset.sum_mul]
    suffices hm : (∑ p, c p * d.evolve a (d.named p) u v) = 0 by rw [hm, zero_mul]
    unfold evolve
    apply null_sum
    intro i
    apply null_sum
    intro j
    rw [show (∑ p, c p * (entry (d.named p) i j * d.choi a i u j v)) =
        (∑ p, c p * entry (d.named p) i j) * d.choi a i u j v by
      simp only [mul_assoc, Finset.sum_mul], h, zero_mul]

/-- Measurement identities, with both settings in the same list. -/
theorem effect_iff (w : Bool × Event I → ℝ) :
    (∀ p a, ∑ e, w e * d.table p a e.1 e.2 = 0) ↔
    (∀ i j, ∑ e, w e * entry (observable e.1 e.2) i j = 0) := by
  constructor
  · intro h i j
    have hz := d.effect_relations w (fun p => h p none)
    rcases i with i | (u|⟨⟩) <;> rcases j with j | (v|⟨⟩)
    · by_cases hij : i = j
      · subst j
        simp_rw [obs_register]
        exact hz _
      · simp [entry, hij]
    · simp [entry]
    · simp [entry]
    · simp [entry]
    · by_cases huv : u = v
      · subst v
        simp_rw [obs_diagonal]
        simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, mul_add,
          Finset.sum_add_distrib, hz, add_zero, zero_mul]
      · simp_rw [fun a (e : Event I) => obs_cross a e u v huv]
        simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, mul_sub,
          Finset.sum_sub_distrib, hz, sub_zero, zero_mul]
    · simp [entry]
    · simp [entry]
    · simp [entry]
    · rw [← hz (.inr (.inr ()))]
      refine Finset.sum_congr rfl fun e _ => congrArg (fun t => w e * t) ?_
      exact obs_sink e.1 e.2
  · intro h p a
    simp_rw [← table_born]
    apply null_sum
    intro u
    apply null_sum
    intro v
    simp_rw [mul_left_comm (w _) (d.evolve _ _ _ _)]
    rw [← Finset.mul_sum, h, mul_zero]

theorem channel_iff (c : Option (Option J) → ℝ) :
    (∀ p axis e, ∑ a, c a * d.table p a axis e = 0) ↔
    (∀ i u j v, ∑ a, c a * d.choi a i u j v = 0) := by
  constructor
  · intro h i u j v
    simp [d.channel_independent c (h xplus true)]
  · intro h p axis e
    simp_rw [← table_born]
    apply null_sum
    intro u
    apply null_sum
    intro v
    simp only [← mul_assoc, ← Finset.sum_mul]
    suffices hm : (∑ a, c a * d.evolve a (d.named p) u v) = 0 by rw [hm, zero_mul]
    unfold evolve
    apply null_sum
    intro i
    apply null_sum
    intro j
    simp_rw [mul_left_comm (c _) (entry _ _ _)]
    rw [← Finset.mul_sum, h, mul_zero]

end Data

/- Complete finite background certificate. Input-order convention: K a h h'
is the probability of h' conditional on h. The channel key none is the
bypass, some none is the decoder, and some (some j) is letter j.
The real coefficients include all rational instances. -/

namespace Data

variable (d : Data I J)

omit [DecidableEq I] in
theorem sizes :
    Fintype.card (Hidden I) = Fintype.card I + 5 ∧
    Fintype.card (Event I) = Fintype.card I + 3 ∧
    Fintype.card (Prep I J) =
      Fintype.card I + 6 + (Fintype.card J + 1) * Fintype.card I ∧
    Fintype.card (Option (Option J)) = Fintype.card J + 2 := by
  simp [Hidden, Event, Prep, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

structure Certificate : Prop where
  preparations : ∀ p, Prob (d.law p)
  kernels : ∀ a h, Prob (d.kernel a h)
  tests : ∀ axis h, Prob (resp (I := I) axis h)
  bypass_kernel : ∀ h, d.kernel none h = atom h
  predicted : ∀ p a axis, read axis (push (d.kernel a) (d.law p)) = d.table p a axis
  prep_preserved : ∀ c : Prep I J → ℝ,
    (∀ i j, ∑ p, c p * entry (d.named p) i j = 0) →
    ∀ h, ∑ p, c p * d.law p h = 0
  effect_preserved : ∀ w : Bool × Event I → ℝ,
    (∀ i j, ∑ e, w e * entry (observable e.1 e.2) i j = 0) →
    ∀ h, ∑ e, w e * resp e.1 h e.2 = 0
  channel_preserved : ∀ c : Option (Option J) → ℝ,
    (∀ i u j v, ∑ a, c a * d.choi a i u j v = 0) →
    ∀ h g, ∑ a, c a * d.kernel a h g = 0
  actions : ∀ a i, a ≠ none ∨ i ≠ d.o →
    push (d.kernel (some a)) (d.law (.inl i)) = d.law (namedOutput a i)
  fixes : ∀ a, push (d.kernel (some a)) sink = sink
  omitted_action : push (d.kernel (some none)) (d.law (.inl d.o)) ≠ d.law (namedOutput none d.o)

variable [Nonempty J]

/-- The parameterized construction is independent of the automaton language. -/
theorem background : Certificate d where
  preparations := d.law_prob
  kernels := d.kernel_prob
  tests := resp_prob
  bypass_kernel := fun _ => rfl
  predicted := d.table_match
  prep_preserved := fun c hc => d.prep_relations c ((d.prep_iff c).mpr hc none)
  effect_preserved := fun w hw =>
    d.effect_relations w (fun p => (d.effect_iff w).mpr hw p none)
  channel_preserved := by
    intro c hc h g
    have hz := d.channel_independent c ((d.channel_iff c).mpr hc xplus true)
    simp [hz]
  actions := d.action_exact
  fixes := fun a => channel_sink (d.columns a) (d.reset a)
  omitted_action := d.omitted

/-- One scalar table is computed both by contracting the physical matrices
and by composing the finite stochastic maps. -/
theorem same_experiment (p : Prep I J) (a : Option (Option J)) (axis : Bool) (e : Event I) :
    (∑ u, ∑ v, d.evolve a (d.named p) u v * entry (observable axis e) v u) =
      read axis (push (d.kernel a) (d.law p)) e := by
  rw [d.table_born, d.background.predicted]

end Data

#print axioms Data.background
#print axioms Data.same_experiment
#print axioms Data.sizes
#print axioms Data.physical_action
#print axioms Data.physical_sink
#print axioms Data.choi_certificate
#print axioms Data.named_density
#print axioms entry_positive
#print axioms entry_trace
#print axioms entry_symm
#print axioms observable_positive
#print axioms observable_total
#print axioms decoder_psd
#print axioms Data.prep_iff
#print axioms Data.effect_iff
#print axioms Data.channel_iff
#print axioms omitted_defect
#print axioms decoder_physical

end OC22.Background
