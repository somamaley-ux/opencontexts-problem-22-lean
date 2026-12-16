import OC22.Adjusted

/-!
The corrected register gives a positive lift of every named law, including
letter successors and independently prepared decoder outputs, without
requiring the automaton to be safe. Normalization and both readouts are
retained. The lift is linear on the whole signed span.
-/

noncomputable section
namespace OC22.Opt
open OC22.Background

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
  (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)

theorem lift_reg (x : Vec I) : lift M (reg x) = Tree.regLaw (rows M x) := by
  funext h
  rcases h with t | (_|b) <;> rfl

theorem lift_qu (g : ℝ → ℝ → ℝ) :
    lift M (qu g) = Tree.signLaw (fun b => g (sign b.1) (sign b.2)) := by
  funext h
  rcases h with t | (_|b)
  · change rows M 0 t = 0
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
    change rows M (fun i => sink (.inl i)) t = _
    rw [hz, map_zero]
    simp [Tree.bypass, Tree.kernel, Tree.sink]
  · simp [lift, Tree.bypass, Tree.kernel, Tree.sink, sink, atom]
  · simp [lift, Tree.bypass, Tree.kernel, Tree.sink, sink, atom]

theorem lift_mix (l : ℝ) (p r : Hidden I → ℝ) :
    lift M (mix l p r) = mix l (lift M p) (lift M r) := by
  change lift M ((1-l) • p + l • r) = (1-l) • lift M p + l • lift M r
  rw [map_add, map_smul, map_smul]

variable [Nonempty A]

theorem stochastic (iso : Conditional.Isolation M) (a : Option A) (x : Tree.Site A I) :
    Machine.Stoch (op M tag a x) := by
  have h : Machine.Stoch (rows M (M.seed (tag a))) :=
    (Conditional.optimalRegister iso).valid _ (.basis (tag a))
  exact Tree.channel_stochastic _ h.1 h.2 x

theorem lift_prob (iso : Conditional.Isolation M) {p : Hidden I → ℝ} (hp : Good M p) :
    Machine.Stoch (lift M p) := by
  induction hp with
  | @register x hx =>
    rw [lift_reg]
    have h : Machine.Stoch (rows M x) := (Conditional.optimalRegister iso).valid _ hx
    refine ⟨?_, Tree.regLaw_normalized h.2⟩
    rintro (t|_)
    · exact h.1 t
    · exact le_rfl
  | signs g hg =>
    rw [lift_qu]
    refine ⟨?_, Tree.signLaw_normalized _ (Match.sign_total g hg)⟩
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

theorem good_named (p : Prep I A) : Good M ((Match.data M tag inj).law p) := by
  rcases p with i | (_ | (_ | (⟨a,u⟩ | ⟨_|a,i⟩)))
  · rw [Data.law, Data.named, assignment_reg]
    change Good M (reg (basis M.z M.l i))
    rw [Match.basis_eq]
    exact .register (.basis i)
  · rw [Data.law, Data.named, assignment_reg]
    exact .register .initial
  · rw [Data.law, Data.named, assignment_sink]
    exact .absorbed
  · rw [Data.law, Data.named, assignment_eigen]
    exact .signs _ (eigen_prob a u)
  · rw [Data.law, Data.named, assignment_decoder, ← acceptance_basis _ _ _ (Match.data M tag inj).reject,
      Match.accept_eq]
    change Good M (target (M.f (basis M.z M.l i)) M.l)
    rw [Match.basis_eq]
    apply Good.blend (by norm_num [q]) (by norm_num [q]) Good.absorbed
    exact Good.signs _ (qu_prob
      ((Profiles.threshold (M.valid _ (M.seed_law i)).1 M.hi).mpr (M.seed_safe i []))
      (Profiles.moments _ _).1)
  · rw [Data.law, Data.named, assignment_letter, Match.letter_eq]
    change Good M (mix (Data.rate A) sink (reg (M.B a (basis M.z M.l i))))
    rw [Match.basis_eq]
    obtain ⟨he,hu⟩ := epsilon_valid (Fintype.card_pos (α := A))
    exact .blend he.le hu .absorbed (.register (.next (.basis i) a))

theorem lift_read (iso : Conditional.Isolation M) {p : Hidden I → ℝ}
    (hp : Good M p) (a : Bool) (e : Event I) :
    HasSum (fun x => lift M p x * Tree.response a x e) (Background.read a p e) := by
  induction hp with
  | @register x hx =>
    rw [lift_reg, rows, Conditional.adjustedR_apply M hx.law]
    have h := Conditional.corrected_readout iso
      (Conditional.admissible_shift (Conditional.accept_prob M) M.lo M.hi) hx a e
    convert h using 1
    have hn := (Match.prob_of_law hx.law).2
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

omit [Nonempty A] in
theorem prep_relations (c : Prep I A → ℝ)
    (h : ∀ axis e, ∑ p, c p * (Match.data M tag inj).table p none axis e = 0)
    (y : Tree.Site A I) : ∑ p, c p * law M tag inj p y = 0 := by
  have hz : (∑ p, c p • (Match.data M tag inj).law p) = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (Match.data M tag inj).prep_relations c h i
  have ht := congrArg (fun v => lift M v y) hz
  simpa [map_sum, Finset.sum_apply, law] using ht


#print axioms lift_reg
#print axioms lift_qu
#print axioms lift_sink
#print axioms lift_mix
#print axioms lift_prob
#print axioms stochastic
#print axioms good_named
#print axioms lift_read
#print axioms prep_relations

end OC22.Opt

