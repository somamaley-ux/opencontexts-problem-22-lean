import OC22.Countable
import OC22.Background

/-!
One experiment for Sections 3.1, 3.3 and 3.4. A lift of a finite signed
law uses the tree only on its register part. The uncorrected finite decoder
is a calculation on signed vectors, not a stochastic map on every symbol.
The positive model below uses the actual tree kernels everywhere.
-/

noncomputable section
namespace OC22.Match
open OC22.Background

variable {A I : Type} [Fintype I] [DecidableEq I]
  (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)

omit [DecidableEq I] in
theorem prob_of_law {x : Vec I} (hx : Law x) : Prob x :=
  ⟨hx.1, by simpa only [weight_apply] using hx.2⟩

def data : Background.Data I A where
  o := M.z
  l := M.l
  lo := M.lo
  hi := M.hi
  r := M.r
  initial := prob_of_law M.start
  f i := M.f (unitVec i)
  bounded i := M.valid _ (unit_law i)
  reject := M.reject
  B a i := M.B a (unitVec i)
  stochastic a i := prob_of_law (M.prob a _ (unit_law i))
  tag := tag
  distinct := inj

omit [Fintype I] in
theorem unit_eq (i : I) : atom i = unitVec i := by
  funext j
  simp [unitVec, atom, Pi.single_apply, eq_comm]

theorem basis_eq (i : I) : basis M.z M.l i = M.seed i := by
  unfold basis
  rw [unit_eq, unit_eq]
  rfl

theorem reset_eq (a : Option A) : (data M tag inj).reset a = M.seed (tag a) :=
  basis_eq M (tag a)

theorem expand (x : Vec I) : x = ∑ i, x i • unitVec i := by
  funext j
  simp [Finset.sum_apply, unitVec, Pi.single_apply]

theorem letter_eq (a : A) (x : Vec I) :
    push ((data M tag inj).B a) x = M.B a x := by
  conv => rhs; rw [expand x, map_sum]
  funext i
  simp only [push, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

theorem accept_eq (x : Vec I) :
    acceptance (data M tag inj).f x = M.f x := by
  conv => rhs; rw [expand x, map_sum]
  simp only [acceptance, map_smul, smul_eq_mul]
  rfl

variable [Fintype A]

def lift : (Hidden I → ℝ) →ₗ[ℝ] (Tree.Site A I → ℝ) where
  toFun p h := match h with
    | .inl t => M.active (fun i => p (.inl i)) (.inl t)
    | .inr (some b) => p (.inr (.inl b))
    | .inr none => p (.inr (.inr ()))
  map_add' p r := by
    funext h
    rcases h with t | (_ | b)
    · exact congrFun (M.active.map_add (fun i => p (.inl i)) (fun i => r (.inl i))) (.inl t)
    · rfl
    · rfl
  map_smul' c p := by
    funext h
    rcases h with t | (_ | b)
    · exact congrFun (M.active.map_smul c (fun i => p (.inl i))) (.inl t)
    · rfl
    · rfl

theorem lift_reg (x : Vec I) : lift M (reg x) = M.active x := by
  funext h
  rcases h with t | (_|b) <;> rfl

theorem lift_qu (g : ℝ → ℝ → ℝ) :
    lift M (qu g) = Tree.signLaw (fun b => g (sign b.1) (sign b.2)) := by
  funext h
  rcases h with t | (_|b)
  · change M.active 0 (.inl t) = 0
    rw [map_zero]
    rfl
  · rfl
  · rcases b with ⟨_,_⟩; rfl

theorem lift_sink :
    lift M sink = Tree.bypass Tree.sink := by
  funext h
  rcases h with t | (_|b)
  · have hz : (fun i => sink (I := I) (.inl i)) = 0 := by
      funext i
      simp [sink, atom]
    change M.active (fun i => sink (.inl i)) (.inl t) = _
    rw [hz, map_zero]
    simp [Tree.bypass, Tree.kernel, Tree.sink]
  · simp [lift, Tree.bypass, Tree.kernel, Tree.sink, sink, atom]
  · simp [lift, Tree.bypass, Tree.kernel, Tree.sink, sink, atom]

theorem lift_mix (l : ℝ) (p r : Hidden I → ℝ) :
    lift M (mix l p r) = mix l (lift M p) (lift M r) := by
  change lift M ((1-l) • p + l • r) = (1-l) • lift M p + l • lift M r
  rw [map_add, map_smul, map_smul]

/-- Positive inputs to the lifting argument. No arbitrary pure register
symbol is declared safe. -/
inductive Good : (Hidden I → ℝ) → Prop where
  | register {x : Vec I} : Law x → M.Safe x → Good (reg x)
  | signs (g : ℝ → ℝ → ℝ) : Prob (qu (I := I) g) → Good (qu g)
  | absorbed : Good sink
  | blend {p r : Hidden I → ℝ} {l : ℝ} : 0 ≤ l → l ≤ 1 → Good p → Good r → Good (mix l p r)

omit [Fintype A] [DecidableEq I] in
theorem sign_total (g : ℝ → ℝ → ℝ) (hg : Prob (qu (I := I) g)) :
    ∑ b : Tree.Signs, g (sign b.1) (sign b.2) = 1 := by
  simpa [Fintype.sum_sum_type, Fintype.sum_prod_type, qu, pack] using hg.2

omit [Fintype A] [DecidableEq I] in
theorem sign_mass (g : ℝ → ℝ → ℝ) (hg : Prob (qu (I := I) g)) : Profiles.mass g = 1 := by
  have h := sign_total g hg
  simp [Fintype.sum_prod_type, sign] at h
  unfold Profiles.mass
  linarith

variable [Nonempty A]

theorem lift_prob {p : Hidden I → ℝ} (hp : Good M p) :
    Machine.Stoch (lift M p) := by
  induction hp with
  | register hx hs => rw [lift_reg]; exact M.active_prob hx hs
  | signs g hg =>
    rw [lift_qu]
    refine ⟨?_, Tree.signLaw_normalized _ (sign_total g hg)⟩
    rintro (t|(_|⟨u,v⟩))
    · exact le_rfl
    · exact le_rfl
    · exact hg.1 (.inr (.inl (u,v)))
  | absorbed => rw [lift_sink]; exact Tree.bypass_stochastic _
  | @blend p r l hl hu _ _ ip ir =>
    rw [lift_mix]
    refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (ip.1 i))
      (mul_nonneg hl (ir.1 i)), ?_⟩
    have hh := (ip.2.mul_left (1-l)).add (ir.2.mul_left l)
    rw [mul_one, mul_one, sub_add_cancel] at hh
    exact hh

omit [Fintype A] [Nonempty A] in
theorem good_target {x : Vec I} (hx : Law x) (hs : M.Safe x) :
    Good M (target (M.f x) M.l) := by
  apply Good.blend (by norm_num [q]) (by norm_num [q]) Good.absorbed
  exact Good.signs _ (qu_prob ((Profiles.threshold (M.valid x hx).1 M.hi).mpr (hs []))
    (Profiles.moments _ _).1)

theorem good_named (hs : M.Safe M.r) (p : Prep I A) : Good M ((data M tag inj).law p) := by
  rcases p with i | (_ | (_ | (⟨a,u⟩ | ⟨_|a,i⟩)))
  · rw [Data.law, Data.named, assignment_reg]
    change Good M (reg (basis M.z M.l i))
    rw [basis_eq]
    exact .register (M.seed_law i) (M.seed_safe i)
  · rw [Data.law, Data.named, assignment_reg]
    exact .register M.start hs
  · rw [Data.law, Data.named, assignment_sink]
    exact .absorbed
  · rw [Data.law, Data.named, assignment_eigen]
    exact .signs _ (eigen_prob a u)
  · rw [Data.law, Data.named, assignment_decoder, ← acceptance_basis _ _ _ (data M tag inj).reject,
      accept_eq]
    change Good M (target (M.f (basis M.z M.l i)) M.l)
    rw [basis_eq]
    exact good_target M (M.seed_law i) (M.seed_safe i)
  · rw [Data.law, Data.named, assignment_letter, letter_eq]
    change Good M (mix (Data.rate A) sink (reg (M.B a (basis M.z M.l i))))
    rw [basis_eq]
    obtain ⟨he,hu⟩ := epsilon_valid (Fintype.card_pos (α := A))
    exact .blend he.le hu .absorbed (.register (M.prob a _ (M.seed_law i))
      (M.safe_next (M.seed_safe i) a))

/-- A single signed linear map on all named laws preserves all their
relations. It is used as a probability law only on positive inputs. -/
def law (p : Prep I A) := lift M ((data M tag inj).law p)

theorem law_prob (hs : M.Safe M.r) (p : Prep I A) : Machine.Stoch (law M tag inj p) :=
  lift_prob M (good_named M tag inj hs p)

theorem lift_read {p : Hidden I → ℝ} (hp : Good M p) (a : Bool) (e : Event I) :
    HasSum (fun x => lift M p x * Tree.response a x e) (read a p e) := by
  induction hp with
  | @register x hx hs =>
    rw [lift_reg]
    have h := M.read a hx hs e
    convert h using 1
    have hn := (prob_of_law hx).2
    rcases e with i|e
    · simp [Background.read, reg, push, Fintype.sum_sum_type, resp, pack, noisy, q, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hn, atom, mul_ite, mul_comm]
    · simp [Background.read, reg, push, Fintype.sum_sum_type, resp, pack]
  | signs g hg =>
    rw [lift_qu]
    have h := Tree.response_qubit (A := A) a (fun b => g (sign b.1) (sign b.2)) e
    convert h using 1
    simp [Background.read, push, qu, pack, Fintype.sum_sum_type, Fintype.sum_prod_type,
      resp, atom, Tree.signAt, mul_ite]
  | absorbed =>
    rw [lift_sink, Background.read, sink, push_atom]
    convert Tree.response_sink (A := A) a e using 1
    rcases e with i|(u|⟨⟩) <;> simp [resp, atom]
  | @blend p r l _ _ _ _ ip ir =>
    rw [lift_mix, Background.read, push_mix]
    refine ((ip.mul_left (1-l)).add (ir.mul_left l)).congr_fun ?_
    intro x
    simp [mix, add_mul, mul_assoc]

/-- Uncorrected signed calculation on finite coordinates. The corresponding
positive channel is op on tree sites. -/
def reference : Option (Option A) → Hidden I → Hidden I → ℝ
  | none => atom
  | some none => channel (fun i => target ((data M tag inj).f i) M.l)
      ((data M tag inj).reset none)
  | some (some a) => (data M tag inj).kernel (some (some a))

def process : Option (Option A) → Tree.Site A I → Tree.Site A I → ℝ
  | none => Tree.bypass
  | some a => M.op tag a

theorem process_prob (a : Option (Option A)) (x : Tree.Site A I) :
    Machine.Stoch (process M tag a x) := by
  cases a with
  | none => exact Tree.bypass_stochastic _
  | some a => exact M.stochastic tag a x

omit [Nonempty A] in
theorem finite_read (p : Prep I A) (a : Option (Option A)) (axis : Bool) :
    read axis (push (reference M tag inj a) ((data M tag inj).law p)) =
      (data M tag inj).table p a axis := by
  rw [← Data.table_match]
  rcases a with _|(_|a)
  · rfl
  · exact (same_table M.z M.l (data M tag inj).f _ axis _).symm
  · rfl

omit [Nonempty A] in
theorem reference_sink (a : Option A) :
    push (reference M tag inj (some a)) sink = sink := by
  cases a <;> exact channel_sink _ _

omit [Nonempty A] in
theorem reference_reset (a : Option A) (g : ℝ → ℝ → ℝ) (hg : Prob (qu (I := I) g)) :
    push (reference M tag inj (some a)) (qu g) = reg (M.seed (tag a)) := by
  rw [← reset_eq M tag inj]
  cases a <;> exact channel_reset _ _ _ (sign_mass g hg)

omit [Nonempty A] in
theorem reference_decoder {x : Vec I} (hx : Law x) :
    push (reference M tag inj (some none)) (reg x) = target (M.f x) M.l := by
  rw [reference, channel_reg, target_push _ (prob_of_law hx), accept_eq]

omit [Nonempty A] in
theorem reference_letter (a : A) {x : Vec I} (hx : Law x) :
    push (reference M tag inj (some (some a))) (reg x) =
      mix (Machine.rate A) sink (reg (M.B a x)) := by
  rw [reference, Data.kernel, Data.columns, letter_action _ _ _ (prob_of_law hx), letter_eq]
  rfl

theorem after_good (a : Option (Option A)) {p : Hidden I → ℝ} (hp : Good M p) :
    Good M (push (reference M tag inj a) p) := by
  cases a with
  | none => rw [reference, bypass]; exact hp
  | some a =>
    induction hp with
    | register hx hs =>
      cases a with
      | none =>
        rw [reference_decoder _ _ _ hx]
        exact good_target M hx hs
      | some b =>
        rw [reference_letter _ _ _ b hx]
        obtain ⟨he,hu⟩ := epsilon_valid (Fintype.card_pos (α := A))
        exact .blend he.le hu .absorbed (.register (M.prob b _ hx) (M.safe_next hs b))
    | signs g hg =>
      rw [reference_reset _ _ _ a g hg]
      exact .register (M.seed_law _) (M.seed_safe _)
    | absorbed => rw [reference_sink]; exact .absorbed
    | blend hl hu _ _ ip ir => rw [push_mix]; exact .blend hl hu ip ir

theorem lift_push (a : Option (Option A)) {p : Hidden I → ℝ} (hp : Good M p)
    (y : Tree.Site A I) :
    HasSum (fun x => lift M p x * process M tag a x y)
      (lift M (push (reference M tag inj a) p) y) := by
  cases a with
  | none => rw [reference, bypass]; exact Tree.bypass_action _ _
  | some a =>
    induction hp with
    | @register x hx hs =>
      rw [lift_reg]
      cases a with
      | none =>
        rw [reference_decoder _ _ _ hx, target, lift_mix, lift_sink, lift_qu]
        have hh := M.decode tag hx hs y
        simp_rw [M.sign_formula hx] at hh
        rw [mix, add_comm]
        exact hh
      | some b =>
        rw [reference_letter _ _ _ b hx, lift_mix, lift_sink, lift_reg, mix, add_comm]
        exact M.evolve tag b hx hs y
    | signs g hg =>
      rw [reference_reset _ _ _ a g hg, lift_reg, lift_qu]
      exact Tree.channel_reset (a.elim Tree.decoderBody Tree.letterBody)
        (M.resets tag a) _ (sign_total g hg) y
    | absorbed =>
      rw [reference_sink, lift_sink]
      exact Tree.channel_sink (a.elim Tree.decoderBody Tree.letterBody) (M.resets tag a) y
    | @blend p r l _ _ _ _ ip ir =>
      rw [push_mix, lift_mix, lift_mix]
      refine ((ip.mul_left (1-l)).add (ir.mul_left l)).congr_fun ?_
      intro x
      simp [mix, add_mul, mul_assoc]

/-- The actual forward law on the countable space, with every column sum
specified as a HasSum rather than just an unconstrained tsum expression. -/
def after (p : Prep I A) (a : Option (Option A)) :=
  lift M (push (reference M tag inj a) ((data M tag inj).law p))

theorem after_prob (hs : M.Safe M.r) (p : Prep I A) (a : Option (Option A)) :
    Machine.Stoch (after M tag inj p a) :=
  lift_prob M (after_good M tag inj a (good_named M tag inj hs p))

theorem forward (hs : M.Safe M.r) (p : Prep I A) (a : Option (Option A)) (y : Tree.Site A I) :
    HasSum (fun x => law M tag inj p x * process M tag a x y) (after M tag inj p a y) :=
  lift_push M tag inj a (good_named M tag inj hs p) y

/-- All preparations, all channels (including identity), both axes and all outcomes. -/
theorem all_cells (hs : M.Safe M.r) (p : Prep I A)
    (a : Option (Option A)) (axis : Bool) (e : Event I) :
    HasSum (fun y => after M tag inj p a y * Tree.response axis y e)
      ((data M tag inj).table p a axis e) := by
  rw [← finite_read]
  exact lift_read M (after_good M tag inj a (good_named M tag inj hs p)) axis e

theorem same_table (hs : M.Safe M.r) (p : Prep I A)
    (a : Option (Option A)) (axis : Bool) (e : Event I) :
    (∑' y, (∑' x, law M tag inj p x * process M tag a x y) * Tree.response axis y e) =
      Background.read axis (push ((data M tag inj).kernel a) ((data M tag inj).law p)) e := by
  simp_rw [fun y => (forward M tag inj hs p a y).tsum_eq]
  rw [Data.table_match]
  exact (all_cells M tag inj hs p a axis e).tsum_eq

/- The uncorrected calculation enforces all basis identities, including
the decoder on the isolated rejecting symbol. -/
omit [Nonempty A] in
theorem full_basis (a : Option A) (i : I) :
    push (reference M tag inj (some a)) ((data M tag inj).law (.inl i)) =
      (data M tag inj).law (Data.namedOutput a i) := by
  cases a with
  | some b =>
    exact (data M tag inj).action_exact (some b) i (Or.inl (by simp))
  | none =>
    simp only [reference, Data.law, Data.named, Data.namedOutput, assignment_reg,
      assignment_decoder, channel_reg]
    rw [target_push _ (basis_prob _ (data M tag inj).lo (data M tag inj).hi i), acceptance_basis _ _ _ (data M tag inj).reject]
    rfl

theorem basis_action (a : Option A) (i : I) (y : Tree.Site A I) :
    HasSum (fun x => law M tag inj (.inl i) x * M.op tag a x y)
      (law M tag inj (Data.namedOutput a i) y) := by
  have h : Good M ((data M tag inj).law (.inl i)) := by
    rw [Data.law, Data.named, assignment_reg]
    change Good M (reg (basis M.z M.l i))
    rw [basis_eq]
    exact .register (M.seed_law i) (M.seed_safe i)
  have he := lift_push M tag inj (some a) h y
  rw [full_basis] at he
  exact he

omit [Nonempty A] in
theorem sink_action (a : Option A) (y : Tree.Site A I) :
    let s : Prep I A := .inr (.inr (.inl ()))
    HasSum (fun x => law M tag inj s x * M.op tag a x y) (law M tag inj s y) := by
  dsimp only [law, Data.law, Data.named]
  rw [assignment_sink, lift_sink]
  exact Tree.channel_sink (a.elim Tree.decoderBody Tree.letterBody) (M.resets tag a) y

/- Preserving every recomputed preparation relation by linearity on the
entire signed span, without assuming positivity on that span. -/
omit [Nonempty A] in
theorem prep_relations (c : Prep I A → ℝ)
    (h : ∀ axis e, ∑ p, c p * (data M tag inj).table p none axis e = 0)
    (y : Tree.Site A I) : ∑ p, c p * law M tag inj p y = 0 := by
  have hz : (∑ p, c p • (data M tag inj).law p) = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (data M tag inj).prep_relations c h i
  have ht := congrArg (fun v => lift M v y) hz
  simpa [map_sum, Finset.sum_apply, law] using ht

omit [Nonempty A] in
theorem channel_relations (c : Option (Option A) → ℝ)
    (h : ∀ e, ∑ a, c a * (data M tag inj).table Data.xplus a true e = 0)
    (x y : Tree.Site A I) : ∑ a, c a * process M tag a x y = 0 := by
  simp [(data M tag inj).channel_independent c h]

def coefficient (w : Bool × Event I → ℝ) (i : I) := w (true,.inl i) + w (false,.inl i)

omit [Nonempty A] [Fintype A] in
theorem coefficient_zero (w : Bool × Event I → ℝ)
    (h : ∀ t, ∑ e, w e * resp e.1 t e.2 = 0) : coefficient w = 0 := by
  apply reg_injective
  funext i
  have hz := h (.inl i)
  have hs (j : I) : noisy i j = noisy j i := by simp [noisy, atom, eq_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type, resp,
    mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib] at hz
  simp only [push, coefficient, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_mul]
  simpa only [hs] using hz

/- A register reading at a tree site need not be a stochastic mixture
of the noisy finite responses. Invertibility instead shows that the
two register coefficients of each event cancel. -/
omit [Nonempty A] in
theorem effect_relations (w : Bool × Event I → ℝ)
    (h : ∀ p, ∑ e, w e * (data M tag inj).table p none e.1 e.2 = 0)
    (x : Tree.Site A I) :
    ∑ e, w e * Tree.response e.1 x e.2 = 0 := by
  have hv := (data M tag inj).effect_relations w h
  rcases x with t | (_|⟨u,v⟩)
  · have hc := coefficient_zero w hv
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type, Tree.response,
      mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib, ← add_mul]
    apply Finset.sum_eq_zero
    intro i _
    exact mul_eq_zero_of_left (congrFun hc i) _
  · rw [← hv (.inr (.inr ()))]
    apply Finset.sum_congr rfl
    rintro ⟨a,e⟩ _
    rcases e with _|(_|⟨⟩) <;> simp [Tree.response, Tree.kernel, resp, atom]
  · rw [← hv (.inr (.inl (u,v)))]
    apply Finset.sum_congr rfl
    rintro ⟨a,e⟩ _
    rcases e with _|(b|⟨⟩) <;> simp [Tree.response, Tree.kernel, Tree.signAt, resp, atom]

omit [Nonempty A] [Fintype A] [DecidableEq I] in
theorem bounded_response [Nonempty I] (axis : Bool) (e : Event I) (y : Tree.Site A I) :
    0 ≤ Tree.response axis y e ∧ Tree.response axis y e ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := Tree.response_stochastic axis y
  refine ⟨h₁ e, ?_⟩
  rw [← h₂]
  exact Finset.single_le_sum (fun i _ => h₁ i) (Finset.mem_univ e)

omit [Nonempty A] [Fintype A] [DecidableEq I] in
theorem row_mean [Nonempty I] {p : Tree.Site A I → ℝ} (hp : Machine.Stoch p)
    (axis : Bool) (e : Event I) :
    let g := fun y => p y * Tree.response axis y e
    HasSum g (∑' y, g y) ∧ 0 ≤ (∑' y, g y) ∧ (∑' y, g y) ≤ 1 := by
  let g := fun y => p y * Tree.response axis y e
  have hn (y) : 0 ≤ g y := mul_nonneg (hp.1 y) (bounded_response axis e y).1
  have hu (y) : g y ≤ p y := mul_le_of_le_one_right (hp.1 y) (bounded_response axis e y).2
  have hs : Summable g := Summable.of_nonneg_of_le hn hu hp.2.summable
  exact ⟨hs.hasSum, tsum_nonneg hn, (hs.tsum_le_tsum hu hp.2.summable).trans_eq hp.2.tsum_eq⟩

/-- The same equality in the conditional-expectation order used in a PTM
experiment. All sums are convergent, in either order. -/
theorem expectation (hs : M.Safe M.r) (p : Prep I A)
    (a : Option (Option A)) (axis : Bool) (e : Event I) :
    HasSum (fun x => law M tag inj p x *
      ∑' y, process M tag a x y * Tree.response axis y e) ((data M tag inj).table p a axis e) := by
  let _ : Nonempty I := ⟨M.z⟩
  exact Machine.swap _ _ (fun y => Tree.response axis y e) _ _ _
    (law_prob M tag inj hs p) (process_prob M tag a)
    (fun y => (bounded_response axis e y).1)
    (fun x => (row_mean (process_prob M tag a x) axis e).2)
    (fun x => (row_mean (process_prob M tag a x) axis e).1)
    (forward M tag inj hs p a) (all_cells M tag inj hs p a axis e)

/-- Full positive countable realization on the very same physical data as
the finite background, including the previously omitted action. -/
structure Certificate : Prop where
  countable : Countable (Tree.Site A I)
  states : ∀ p, Machine.Stoch (law M tag inj p)
  channels : ∀ a x, Machine.Stoch (process M tag a x)
  strict : process M tag none = Tree.bypass
  response : ∀ axis (x : Tree.Site A I), Prob (Tree.response axis x)
  preparations : ∀ c : Prep I A → ℝ,
    (∀ i j, ∑ p, c p * entry ((data M tag inj).named p) i j = 0) →
    ∀ x, ∑ p, c p * law M tag inj p x = 0
  measurements : ∀ w : Bool × Event I → ℝ,
    (∀ i j, ∑ e, w e * entry (observable e.1 e.2) i j = 0) →
    ∀ x : Tree.Site A I, ∑ e, w e * Tree.response e.1 x e.2 = 0
  transformations : ∀ c : Option (Option A) → ℝ,
    (∀ i u j v, ∑ a, c a * (data M tag inj).choi a i u j v = 0) →
    ∀ x y, ∑ a, c a * process M tag a x y = 0
  basis : ∀ a i y, HasSum
    (fun x => law M tag inj (.inl i) x * M.op tag a x y)
    (law M tag inj (Data.namedOutput a i) y)
  absorbed : ∀ a y,
    let s : Prep I A := .inr (.inr (.inl ()))
    HasSum (fun x => law M tag inj s x * M.op tag a x y) (law M tag inj s y)
  predictions : ∀ p a axis e, HasSum (fun x => law M tag inj p x *
    ∑' y, process M tag a x y * Tree.response axis y e) ((data M tag inj).table p a axis e)

theorem full (hs : M.Safe M.r) : Certificate M tag inj where
  countable := Tree.site_countable A I
  states := law_prob M tag inj hs
  channels := process_prob M tag
  strict := rfl
  response := by
    let _ : Nonempty I := ⟨M.z⟩
    exact Tree.response_stochastic
  preparations := fun c hc =>
    prep_relations M tag inj c (((data M tag inj).prep_iff c).mpr hc none)
  measurements := fun w hw =>
    effect_relations M tag inj w (fun p => ((data M tag inj).effect_iff w).mpr hw p none)
  transformations := fun c hc =>
    channel_relations M tag inj c (((data M tag inj).channel_iff c).mpr hc Data.xplus true)
  basis := basis_action M tag inj
  absorbed := sink_action M tag inj
  predictions := expectation M tag inj hs

/-- Finite relaxed and countable full certificates for one unchanged table.
Only the full certificate uses safety. -/
theorem both (hs : M.Safe M.r) :
    Data.Certificate (data M tag inj) ∧ Certificate M tag inj :=
  ⟨(data M tag inj).background, full M tag inj hs⟩

#print axioms both
#print axioms full
#print axioms same_table
#print axioms all_cells
#print axioms expectation
#print axioms forward
#print axioms after_prob
#print axioms lift_prob
#print axioms basis_action
#print axioms sink_action
#print axioms prep_relations
#print axioms effect_relations
#print axioms channel_relations

end OC22.Match
