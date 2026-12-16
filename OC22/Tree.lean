import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The register of the prefix construction consists of a finite word and a leaf.
All sums are unconditional real sums, using counting weights. Deterministic
maps below act on whole input labels, keeping the lost mass at the sink.
-/

namespace OC22

abbrev Leaf (I : Type) := Sum (Bool × Bool) I

section Normalization

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I]

private theorem word_level_sum (A : Type) [Fintype A] [Nonempty A] :
    HasSum (fun w : List A =>
      (1 / 2 : ℝ) * (1 / (2 * (Fintype.card A : ℝ))) ^ w.length) 1 := by
  let e : (Σ n, List.Vector A n) ≃ List A :=
    Equiv.sigmaFiberEquiv (List.length (α := A))
  let eps : ℝ := 1 / (2 * (Fintype.card A : ℝ))
  have heps : (Fintype.card A : ℝ) * eps = 1 / 2 := by
    have hc : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    unfold eps
    field_simp
  let f : (Σ n, List.Vector A n) → ℝ := fun p => (1 / 2) * eps ^ p.1
  have level (n : ℕ) :
      HasSum (fun v : List.Vector A n => f ⟨n,v⟩) ((1 : ℝ) / 2 / 2 ^ n) := by
    have h : (∑ _v : List.Vector A n, (1 / 2 : ℝ) * eps ^ n) = 1 / 2 / 2 ^ n := by
      rw [Finset.sum_const, Finset.card_univ, card_vector, nsmul_eq_mul, Nat.cast_pow]
      calc
        _ = (1 / 2 : ℝ) * ((Fintype.card A : ℝ) * eps) ^ n := by rw [mul_pow]; ring
        _ = _ := by rw [heps, div_pow, one_pow]; ring
    rw [← h]
    exact hasSum_fintype _
  have hf : Summable f := by
    refine (summable_sigma_of_nonneg (f := f) ?_).mpr ⟨fun n => (level n).summable, ?_⟩
    · intro p
      dsimp [f, eps]
      positivity
    · simpa only [fun n => (level n).tsum_eq] using
        (hasSum_geometric_two' 1).summable
  refine e.hasSum_iff.mp (((hasSum_geometric_two' 1).sigma_of_hasSum level hf).congr_fun ?_)
  rintro ⟨n, v⟩
  change (1 / 2 : ℝ) * eps ^ v.val.length = (1 / 2 : ℝ) * eps ^ n
  rw [v.property]

/-- Half the mass comes from each species when each contributes one per word.
The total uses only the combined mass of two. -/
theorem tree_normalized (h : List A → Leaf I → ℝ)
    (hp : ∀ w i, 0 ≤ h w i) (ht : ∀ w, ∑ i, h w i = 2) :
    HasSum (fun x : List A × Leaf I =>
      (1 / 4 : ℝ) * (1 / (2 * (Fintype.card A : ℝ))) ^ x.1.length * h x.1 x.2) 1 := by
  let eps : ℝ := 1 / (2 * (Fintype.card A : ℝ))
  let f : List A × Leaf I → ℝ := fun x => (1 / 4) * eps ^ x.1.length * h x.1 x.2
  have level (w : List A) : ∑' i, f (w,i) = 1 / 2 * eps ^ w.length := by
    rw [tsum_fintype]
    dsimp [f]
    rw [← Finset.mul_sum, ht]
    ring
  have hf : Summable f := by
    refine (summable_prod_of_nonneg (f := f) ?_).mpr
      ⟨fun w => (hasSum_fintype _).summable, ?_⟩
    · intro x
      have hx := hp x.1 x.2
      change 0 ≤ (1 / 4 : ℝ) * eps ^ x.1.length * h x.1 x.2
      unfold eps
      positivity
    · simpa only [level] using (word_level_sum A).summable
  change HasSum f 1
  rw [hf.hasSum_iff, hf.tsum_prod]
  simp_rw [level]
  exact (word_level_sum A).tsum_eq

end Normalization

noncomputable section
open Classical

namespace Tree

abbrev Register (A I : Type) := List A × Leaf I
abbrev Signs := Bool × Bool

variable {A I : Type}

/-- The weight assigned to a single word and its leaf. -/
def mass [Fintype A] (h : List A → Leaf I → ℝ) (x : Register A I) : ℝ :=
  (1 / 4 : ℝ) * (1 / (2 * (Fintype.card A : ℝ))) ^ x.1.length * h x.1 x.2

theorem mass_nonneg [Fintype A] (h : List A → Leaf I → ℝ) (hp : ∀ w i, 0 ≤ h w i)
    (x : Register A I) : 0 ≤ mass h x := by
  have hx := hp x.1 x.2
  unfold mass
  positivity

/-- A deterministic transition as a nonnegative, normalized kernel. -/
def kernel {S T : Type} (k : S → T) (x : S) (y : T) : ℝ :=
  if k x = y then 1 else 0

theorem kernel_stochastic {S T : Type} (k : S → T) (x : S) :
    (∀ y, 0 ≤ kernel k x y) ∧ HasSum (kernel k x) 1 := by
  refine ⟨?_, hasSum_ite_eq' (k x) (1 : ℝ)⟩
  intro y
  unfold kernel
  split <;> norm_num

/-- For a map with exactly one preimage per live output, sum its live
preimages by injection, then send the entire remaining mass to none. -/
theorem push_unique {S T : Type} {p : S → ℝ} (hp : HasSum p 1)
    (k : S → Option T) (g : T → S) (hkg : ∀ x y, k x = some y ↔ x = g y)
    {r : T → ℝ} {b : ℝ} (ha : ∀ y, p (g y) = r y) (hs : HasSum r b)
    (z : Option T) :
    HasSum (fun x => p x * kernel k x z) (z.elim (1-b) r) := by
  have inv (y) : k (g y) = some y := (hkg _ _).mpr rfl
  cases z with
  | some y =>
    rw [Option.elim_some]
    refine (hasSum_ite_eq (g y) (r y)).congr_fun ?_
    intro x
    by_cases hx : x = g y
    · subst x
      simp [kernel, inv, ha]
    · simp [kernel, hkg, hx]
  | none =>
    have inj : Function.Injective g := by
      intro s t hst
      exact Option.some.inj ((inv s).symm.trans ((congrArg k hst).trans (inv t)))
    have live : HasSum (fun x => if k x = none then (0:ℝ) else p x) b := by
      refine (inj.hasSum_iff ?_).mp (hs.congr_fun ?_)
      · intro x h
        cases hk : k x with
        | none => simp
        | some y => exact (h ⟨y, ((hkg x y).mp hk).symm⟩).elim
      · intro y
        simp [inv, ha]
    refine (hp.sub live).congr_fun ?_
    intro x
    by_cases hx : k x = none <;> simp [kernel, hx]

/-- The initial letter is consumed exactly when it matches the gate. -/
def strip (a : A) : Register A I → Option (Register A I)
  | ([], _) => none
  | (b::w, i) => if b = a then some (w, i) else none

theorem strip_fiber (a : A) (x y : Register A I) :
    strip a x = some y ↔ x = (a::y.1, y.2) := by
  rcases x with ⟨_ | ⟨b,w⟩,i⟩ <;> rcases y with ⟨v,j⟩
  · simp [strip]
  · by_cases h : b = a <;> simp [strip,h]

/-- The decoder keeps precisely the empty-word sign leaves. -/
def decode : Register A I → Option Signs
  | ([], .inl r) => some r
  | _ => none

theorem decode_fiber (x : Register A I) (y : Signs) :
    decode x = some y ↔ x = ([], .inl y) := by
  rcases x with ⟨_ | ⟨b,w⟩,(r|i)⟩ <;> simp [decode]

variable [Fintype A] [Nonempty A] [Fintype I]

/-- The surviving law is the re-indexed register law times epsilon.
The missing mass is accounted for by the sink. -/
theorem strip_push (a : A) (h : List A → Leaf I → ℝ)
    (hp : ∀ w i, 0 ≤ h w i) (ht : ∀ w, ∑ i, h w i = 2)
    (z : Option (Register A I)) :
    HasSum (fun x => mass h x * kernel (strip a) x z)
      (z.elim (1 - 1 / (2 * (Fintype.card A : ℝ)))
        (fun y => (1 / (2 * (Fintype.card A : ℝ))) *
          mass (fun w => h (a::w)) y)) := by
  have hn : HasSum (mass h) 1 := tree_normalized h hp ht
  refine push_unique hn (strip a) (fun y => (a::y.1,y.2)) (strip_fiber a) ?_ ?_ z
  · intro y
    simp only [mass, List.length_cons, pow_succ]
    ring
  · have hshift : HasSum (mass (fun w => h (a::w))) 1 :=
      tree_normalized (fun w => h (a::w)) (fun w => hp (a::w)) (fun w => ht (a::w))
    simpa only [mul_one] using hshift.mul_left (1 / (2 * (Fintype.card A : ℝ)))

theorem decode_push (h : List A → Leaf I → ℝ)
    (hp : ∀ w i, 0 ≤ h w i) (ht : ∀ w, ∑ i, h w i = 2)
    (hs : ∑ r : Signs, h [] (.inl r) = 1) (z : Option Signs) :
    HasSum (fun x => mass h x * kernel decode x z)
      (z.elim (1 - 1 / 4) (fun r => (1 / 4 : ℝ) * h [] (.inl r))) := by
  have hn : HasSum (mass h) 1 := tree_normalized h hp ht
  refine push_unique hn decode (fun r => ([], .inl r)) decode_fiber ?_ ?_ z
  · intro y
    simp [mass]
  · have hh : HasSum (fun r : Signs => h [] (.inl r)) 1 := hs ▸ hasSum_fintype _
    simpa only [mul_one] using hh.mul_left (1 / 4 : ℝ)


/-- Isolate empty-word coordinate leaves for the readout. -/
def indexLeaf : Register A I → Option I
  | ([], .inr i) => some i
  | _ => none

omit [Fintype A] [Nonempty A] [Fintype I] in
theorem indexLeaf_fiber (x : Register A I) (i : I) :
    indexLeaf x = some i ↔ x = ([], .inr i) := by
  rcases x with ⟨_ | ⟨b,w⟩,(r|j)⟩ <;> simp [indexLeaf]

theorem index_push (h : List A → Leaf I → ℝ)
    (hp : ∀ w i, 0 ≤ h w i) (ht : ∀ w, ∑ i, h w i = 2)
    (hs : ∑ r : Signs, h [] (.inl r) = 1) (z : Option I) :
    HasSum (fun x => mass h x * kernel indexLeaf x z)
      (z.elim (1 - 1 / 4) (fun i => (1 / 4 : ℝ) * h [] (.inr i))) := by
  have hn : HasSum (mass h) 1 := tree_normalized h hp ht
  refine push_unique hn indexLeaf (fun i => ([], .inr i)) indexLeaf_fiber ?_ ?_ z
  · intro i
    simp [mass]
  · have hi : ∑ i : I, h [] (.inr i) = 1 := by
      have t := ht []
      unfold Leaf at t
      rw [Fintype.sum_sum_type] at t
      unfold Signs at hs
      linarith
    have hh : HasSum (fun i : I => h [] (.inr i)) 1 := hi ▸ hasSum_fintype _
    simpa only [mul_one] using hh.mul_left (1 / 4 : ℝ)

/-- The empty coordinate leaves report their indices. All other labels
in the register report an independent uniform index. -/
def readout (x : Register A I) (i : I) : ℝ :=
  kernel indexLeaf x (some i) + kernel indexLeaf x none / (Fintype.card I : ℝ)

omit [Fintype A] [Nonempty A] in
theorem readout_stochastic [Nonempty I] (x : Register A I) :
    (∀ i, 0 ≤ readout x i) ∧ ∑ i : I, readout x i = 1 := by
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_⟩
  · intro i
    exact add_nonneg ((kernel_stochastic indexLeaf x).1 _)
      (div_nonneg ((kernel_stochastic indexLeaf x).1 _) hc.le)
  · cases hx : indexLeaf x with
    | none =>
      simp [readout,kernel,hx, nsmul_eq_mul, hc.ne']
    | some j =>
      simp [readout,kernel,hx]

theorem readout_push (h : List A → Leaf I → ℝ)
    (hp : ∀ w i, 0 ≤ h w i) (ht : ∀ w, ∑ i, h w i = 2)
    (hs : ∑ r : Signs, h [] (.inl r) = 1) (i : I) :
    HasSum (fun x => mass h x * readout x i)
      ((1 / 4 : ℝ) * h [] (.inr i) + (1 - 1 / 4) / (Fintype.card I : ℝ)) := by
  have live := index_push h hp ht hs (some i)
  have rest := index_push h hp ht hs none
  refine (live.add (rest.div_const (Fintype.card I : ℝ))).congr_fun ?_
  intro x
  simp only [readout, mul_add, mul_div_assoc]


end Tree

namespace Tree

/-- Register, sink (none), and four qubit sites (some). -/
abbrev Site (A I : Type) := Register A I ⊕ Option Signs

variable {A I : Type}

theorem site_countable (A I : Type) [Fintype A] [Fintype I] :
    Countable (Site A I) := inferInstance

def regLaw (p : Register A I → ℝ) : Site A I → ℝ
  | .inl x => p x
  | .inr _ => 0

def signLaw (r : Signs → ℝ) : Site A I → ℝ
  | .inr (some i) => r i
  | _ => 0

def sink : Site A I := .inr none

/-- The normalized bypass, also used to present pure laws. -/
def bypass : Site A I → Site A I → ℝ := kernel id

theorem bypass_stochastic (x : Site A I) :
    (∀ y, 0 ≤ bypass x y) ∧ HasSum (bypass x) 1 := kernel_stochastic id x

theorem bypass_action (p : Site A I → ℝ) (y : Site A I) :
    HasSum (fun x => p x * bypass x y) (p y) := by
  refine (hasSum_ite_eq y (p y)).congr_fun ?_
  intro x
  by_cases hx : x = y <;> simp [bypass, kernel, hx]

/-- The register follows the deterministic body. The sink is fixed and
every qubit site resets to the specified register distribution. -/
def channel (body : Register A I → Site A I) (reset : Register A I → ℝ) :
    Site A I → Site A I → ℝ
  | .inl x => kernel body x
  | .inr none => bypass sink
  | .inr (.some _) => regLaw reset

theorem regLaw_normalized {p : Register A I → ℝ} (hp : HasSum p 1) :
    HasSum (regLaw p) 1 := by
  have hl : HasSum (regLaw p ∘ Sum.inl) 1 := hp
  have hr : HasSum (regLaw p ∘ Sum.inr) 0 := hasSum_zero
  simpa using HasSum.sum hl hr

theorem channel_stochastic (body : Register A I → Site A I)
    {reset : Register A I → ℝ} (hp : ∀ x, 0 ≤ reset x) (hn : HasSum reset 1)
    (x : Site A I) :
    (∀ y, 0 ≤ channel body reset x y) ∧ HasSum (channel body reset x) 1 := by
  rcases x with x | (_ | r)
  · exact kernel_stochastic body x
  · exact bypass_stochastic sink
  · refine ⟨?_, regLaw_normalized hn⟩
    rintro (y|y)
    · exact hp y
    · exact le_rfl

theorem channel_sink (body : Register A I → Site A I) (reset : Register A I → ℝ)
    (y : Site A I) :
    HasSum (fun x => bypass sink x * channel body reset x y) (bypass sink y) := by
  refine (hasSum_ite_eq sink (bypass sink y)).congr_fun ?_
  intro x
  by_cases hx : x = sink
  · subst x
    simp [bypass, kernel, sink, channel]
  · simp [bypass, kernel, hx, Ne.symm hx]

theorem channel_reset (body : Register A I → Site A I) (reset : Register A I → ℝ)
    (r : Signs → ℝ) (hn : ∑ i, r i = 1) (y : Site A I) :
    HasSum (fun x => signLaw r x * channel body reset x y) (regLaw reset y) := by
  let f : Site A I → ℝ := fun x => signLaw r x * channel body reset x y
  have hl : HasSum (f ∘ Sum.inl) 0 := by
    refine hasSum_zero.congr_fun ?_
    intro x
    simp [Function.comp, f, signLaw]
  have he : ∑ s : Option Signs, f (.inr s) = regLaw reset y := by
    rw [Fintype.sum_option]
    simp only [f, signLaw, channel, zero_mul, zero_add, ← Finset.sum_mul, hn, one_mul]
  have hr : HasSum (f ∘ Sum.inr) (regLaw reset y) := by
    rw [← he]
    exact hasSum_fintype _
  simpa only [zero_add] using HasSum.sum hl hr

theorem channel_reg (body : Register A I → Site A I) (reset : Register A I → ℝ)
    (p : Register A I → ℝ) (y : Site A I) (b : ℝ)
    (hb : HasSum (fun x => p x * kernel body x y) b) :
    HasSum (fun x => regLaw p x * channel body reset x y) b := by
  let f : Site A I → ℝ := fun x => regLaw p x * channel body reset x y
  have hl : HasSum (f ∘ Sum.inl) b := hb
  have hr : HasSum (f ∘ Sum.inr) 0 := by
    refine hasSum_zero.congr_fun ?_
    intro x
    simp [Function.comp, f, regLaw]
  simpa only [add_zero] using HasSum.sum hl hr

def letterBody (a : A) (x : Register A I) : Site A I :=
  (strip a x).elim sink Sum.inl

def decoderBody (x : Register A I) : Site A I := .inr (decode x)

variable [Fintype A] [Nonempty A] [Fintype I]

theorem letter_action (a : A) (h : List A → Leaf I → ℝ)
    (hp : ∀ w i, 0 ≤ h w i) (ht : ∀ w, ∑ i, h w i = 2)
    (reset : Register A I → ℝ) (y : Site A I) :
    HasSum (fun x => regLaw (mass h) x * channel (letterBody a) reset x y)
      ((1 / (2 * (Fintype.card A : ℝ))) * regLaw (mass (fun w => h (a::w))) y +
       (1 - 1 / (2 * (Fintype.card A : ℝ))) * bypass sink y) := by
  apply channel_reg
  rcases y with y | (_ | r)
  · simp only [regLaw, bypass, kernel, id_eq, sink, reduceCtorEq, ite_false, mul_zero, add_zero]
    refine (strip_push a h hp ht (some y)).congr_fun ?_
    intro x
    cases hx : strip a x <;> simp [kernel, letterBody, hx, sink]
  · simp only [regLaw, bypass, kernel, id_eq, sink, ite_true, mul_zero, zero_add, mul_one]
    refine (strip_push a h hp ht none).congr_fun ?_
    intro x
    cases hx : strip a x <;> simp [kernel, letterBody, hx, sink]
  · simp only [regLaw, bypass, kernel, id_eq, sink, Sum.inr.injEq, reduceCtorEq, ite_false,
      mul_zero, zero_add]
    refine hasSum_zero.congr_fun ?_
    intro x
    cases hx : strip a x <;> simp [letterBody, hx, sink]

theorem decoder_action (h : List A → Leaf I → ℝ)
    (hp : ∀ w i, 0 ≤ h w i) (ht : ∀ w, ∑ i, h w i = 2)
    (hs : ∑ r : Signs, h [] (.inl r) = 1)
    (reset : Register A I → ℝ) (y : Site A I) :
    HasSum (fun x => regLaw (mass h) x * channel decoderBody reset x y)
      ((1 / 4 : ℝ) * signLaw (fun r => h [] (.inl r)) y +
       (1 - 1 / 4 : ℝ) * bypass sink y) := by
  apply channel_reg
  rcases y with y | (_ | r)
  · simp [decoderBody, kernel, signLaw, bypass, sink]
  · simpa [signLaw, bypass, kernel, sink, decoderBody] using decode_push h hp ht hs none
  · simpa [signLaw, bypass, kernel, sink, decoderBody] using decode_push h hp ht hs (some r)


end Tree

namespace Tree

variable {A I : Type}

/-- The two tests share register and sink outcomes and have separate
qubit sign readouts. True selects the first axis. -/
abbrev Event (I : Type) := I ⊕ Bool ⊕ Unit

def signAt (axis : Bool) (r : Signs) : Bool := if axis then r.1 else r.2

def response [Fintype I] (axis : Bool) : Site A I → Event I → ℝ
  | .inl x, .inl i => readout x i
  | .inl _, .inr _ => 0
  | .inr none, y => kernel (fun _ : Unit => (.inr (.inr ()) : Event I)) () y
  | .inr (some r), y => kernel (fun s => (.inr (.inl (signAt axis s)) : Event I)) r y

theorem response_stochastic [Fintype I] [Nonempty I] (axis : Bool) (x : Site A I) :
    (∀ y, 0 ≤ response axis x y) ∧ ∑ y, response axis x y = 1 := by
  rcases x with x|(_|r)
  · refine ⟨?_,?_⟩
    · rintro (i|y)
      · exact (readout_stochastic x).1 i
      · exact le_rfl
    · rw [Fintype.sum_sum_type]
      simp only [response, Finset.sum_const_zero, add_zero]
      exact (readout_stochastic x).2
  · refine ⟨?_,?_⟩
    · intro y
      simp [response, kernel]
      split <;> norm_num
    · simp [response, kernel]
  · refine ⟨?_,?_⟩
    · intro y
      simp [response, kernel]
      split <;> norm_num
    · simp [response, kernel]

theorem signLaw_normalized (r : Signs → ℝ) (hn : ∑ i, r i = 1) :
    HasSum (signLaw (A := A) (I := I) r) 1 := by
  have hl : HasSum (signLaw (A := A) (I := I) r ∘ Sum.inl) 0 := hasSum_zero
  have hr : HasSum (signLaw (A := A) (I := I) r ∘ Sum.inr) 1 := by
    have hh := hasSum_fintype (signLaw (A := A) (I := I) r ∘ Sum.inr)
    simpa only [Fintype.sum_option, Function.comp_apply, signLaw, zero_add, hn] using hh
  simpa only [zero_add] using HasSum.sum hl hr

theorem response_register [Fintype A] [Nonempty A] [Fintype I]
    (axis : Bool) (h : List A → Leaf I → ℝ)
    (hp : ∀ w i, 0 ≤ h w i) (ht : ∀ w, ∑ i, h w i = 2)
    (hs : ∑ r : Signs, h [] (.inl r) = 1) (y : Event I) :
    HasSum (fun x => regLaw (mass h) x * response axis x y)
      (Sum.elim (fun i => (1 / 4 : ℝ) * h [] (.inr i) +
        (1 - 1 / 4) / (Fintype.card I : ℝ)) (fun _ => 0) y) := by
  let f : Site A I → ℝ := fun x => regLaw (mass h) x * response axis x y
  have hr : HasSum (f ∘ Sum.inr) 0 := by
    refine hasSum_zero.congr_fun ?_
    intro x
    simp [Function.comp, f, regLaw]
  have hl : HasSum (f ∘ Sum.inl)
      (Sum.elim (fun i => (1 / 4 : ℝ) * h [] (.inr i) +
        (1 - 1 / 4) / (Fintype.card I : ℝ)) (fun _ => 0) y) := by
    rcases y with i|y
    · exact readout_push h hp ht hs i
    · refine hasSum_zero.congr_fun ?_
      intro x
      simp [Function.comp, f, response]
  simpa only [add_zero] using HasSum.sum hl hr

theorem response_qubit [Fintype I] (axis : Bool) (r : Signs → ℝ) (y : Event I) :
    HasSum (fun x : Site A I => signLaw r x * response axis x y)
      (∑ i : Signs, if (.inr (.inl (signAt axis i)) : Event I) = y then r i else 0) := by
  let f : Site A I → ℝ := fun x => signLaw r x * response axis x y
  have hl : HasSum (f ∘ Sum.inl) 0 := by
    refine hasSum_zero.congr_fun ?_
    intro x
    simp [Function.comp, f, signLaw]
  have hr := hasSum_fintype (f ∘ Sum.inr)
  have hh := HasSum.sum hl hr
  simpa [f, Fintype.sum_option, signLaw, response, kernel, mul_ite] using hh

theorem response_sink [Fintype I] (axis : Bool) (y : Event I) :
    HasSum (fun x : Site A I => bypass sink x * response axis x y)
      (if (.inr (.inr ()) : Event I) = y then (1:ℝ) else 0) := by
  refine (hasSum_ite_eq sink _).congr_fun ?_
  intro x
  by_cases hx : x = sink
  · subst x
    simp [bypass, kernel, sink, response]
  · simp [bypass, kernel, hx, Ne.symm hx]


end Tree
end

#print axioms tree_normalized
#print axioms Tree.site_countable
#print axioms Tree.mass_nonneg
#print axioms Tree.strip_push
#print axioms Tree.decode_push
#print axioms Tree.readout_push
#print axioms Tree.bypass_stochastic
#print axioms Tree.bypass_action
#print axioms Tree.regLaw_normalized
#print axioms Tree.signLaw_normalized
#print axioms Tree.channel_stochastic
#print axioms Tree.channel_sink
#print axioms Tree.channel_reset
#print axioms Tree.letter_action
#print axioms Tree.decoder_action
#print axioms Tree.response_stochastic
#print axioms Tree.response_register
#print axioms Tree.response_qubit
#print axioms Tree.response_sink

end OC22

