import OC22.Reference
import OC22.OptimalLift

/-! All cells and every required action of the cost-minimizing model. -/
noncomputable section
namespace OC22.Opt
open OC22.Background
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)
  (iso : Conditional.Isolation M)

omit [Nonempty A] in
theorem ref_reset (a : Option A) (g : ℝ → ℝ → ℝ) (hg : Prob (qu (I := I) g)) :
    push (ref M tag inj (some a)) (qu g) = reg (M.seed (tag a)) := by
  rw [← Match.reset_eq M tag inj]
  cases a <;> exact channel_reset _ _ _ (Match.sign_mass g hg)

omit [Nonempty A] in
theorem ref_sink (a : Option A) : push (ref M tag inj (some a)) sink = sink := by
  cases a <;> exact channel_sink _ _

include iso in
theorem after_good (a : Option (Option A)) {p : Hidden I → ℝ} (hp : Good M p) :
    Good M (push (ref M tag inj a) p) := by
  cases a with
  | none => rw [ref, bypass]; exact hp
  | some a =>
    induction hp with
    | @register x hx =>
      cases a with
      | none =>
        rw [ref_decoder M tag inj hx.law, out]
        apply Good.blend (by norm_num [q]) (by norm_num [q]) Good.absorbed
        apply Good.signs
        apply qu_prob _ (Profiles.corrected_moments _ _ _).1
        have h := Conditional.leaf_nonneg iso
          (Conditional.admissible_shift (Conditional.accept_prob M) M.lo M.hi) hx []
        exact ⟨h (.inl (true,true)), h (.inl (true,false)),
          h (.inl (false,true)), h (.inl (false,false))⟩
      | some b =>
        rw [show ref M tag inj (some (some b)) = Match.reference M tag inj (some (some b))
            from rfl, Match.reference_letter _ _ _ b hx.law]
        obtain ⟨he,hu⟩ := epsilon_valid (Fintype.card_pos (α := A))
        exact .blend he.le hu .absorbed (.register (hx.next b))
    | signs g hg =>
      rw [ref_reset _ _ _ a g hg]
      exact .register (.basis _)
    | absorbed => rw [ref_sink]; exact .absorbed
    | blend hl hu _ _ ip ir => rw [push_mix]; exact .blend hl hu ip ir

include iso in
theorem lift_push (a : Option (Option A)) {p : Hidden I → ℝ} (hp : Good M p)
    (y : Tree.Site A I) :
    HasSum (fun x => lift M p x * process M tag a x y)
      (lift M (push (ref M tag inj a) p) y) := by
  cases a with
  | none => rw [ref, bypass]; exact Tree.bypass_action _ _
  | some a =>
    induction hp with
    | @register x hx =>
      rw [lift_reg, rows, Conditional.adjustedR_apply M hx.law]
      have ha := Conditional.admissible_shift (Conditional.accept_prob M) M.lo M.hi
      cases a with
      | none =>
        rw [ref_decoder M tag inj hx.law, out, lift_mix, lift_sink, lift_qu, mix, add_comm]
        exact Conditional.corrected_decoder iso ha hx (rows M (M.seed (tag none))) y
      | some b =>
        rw [show ref M tag inj (some (some b)) = Match.reference M tag inj (some (some b))
            from rfl, Match.reference_letter _ _ _ b hx.law, lift_mix, lift_sink, lift_reg,
            rows, Conditional.adjustedR_apply M (hx.next b).law, mix, add_comm]
        exact Conditional.corrected_letter iso ha hx b (rows M (M.seed (tag (some b)))) y
    | signs g hg =>
      rw [ref_reset _ _ _ a g hg, lift_reg, lift_qu]
      exact Tree.channel_reset (a.elim Tree.decoderBody Tree.letterBody)
        (rows M (M.seed (tag a))) _ (Match.sign_total g hg) y
    | absorbed =>
      rw [ref_sink, lift_sink]
      exact Tree.channel_sink (a.elim Tree.decoderBody Tree.letterBody) (rows M (M.seed (tag a))) y
    | @blend p r l _ _ _ _ ip ir =>
      rw [push_mix, lift_mix, lift_mix]
      refine ((ip.mul_left (1-l)).add (ir.mul_left l)).congr_fun ?_
      intro x
      simp [mix, add_mul, mul_assoc]

include iso

theorem law_prob (p : Prep I A) : Machine.Stoch (law M tag inj p) :=
  lift_prob M iso (good_named M tag inj p)

theorem after_prob (p : Prep I A) (a : Option (Option A)) :
    Machine.Stoch (after M tag inj p a) :=
  lift_prob M iso (after_good M tag inj iso a (good_named M tag inj p))

theorem forward (p : Prep I A) (a : Option (Option A)) (y : Tree.Site A I) :
    HasSum (fun x => law M tag inj p x * process M tag a x y) (after M tag inj p a y) :=
  lift_push M tag inj iso a (good_named M tag inj p) y

theorem all_cells (p : Prep I A) (a : Option (Option A)) (axis : Bool) (e : Event I) :
    HasSum (fun y => after M tag inj p a y * Tree.response axis y e)
      ((Match.data M tag inj).table p a axis e) := by
  rw [← ref_table]
  exact lift_read M iso (after_good M tag inj iso a (good_named M tag inj p)) axis e

theorem basis_action (a : Option A) (i : I) (ok : a ≠ none ∨ i ≠ M.z)
    (y : Tree.Site A I) :
    HasSum (fun x => law M tag inj (.inl i) x * op M tag a x y)
      (law M tag inj (Data.namedOutput a i) y) := by
  have he := lift_push M tag inj iso (some a) (good_named M tag inj (.inl i)) y
  rw [ref_basis _ _ _ a i ok] at he
  exact he

theorem sink_action (a : Option A) (y : Tree.Site A I) :
    let s : Prep I A := PTM.sinkLabel
    HasSum (fun x => law M tag inj s x * op M tag a x y) (law M tag inj s y) := by
  have he := lift_push M tag inj iso (some a) (good_named M tag inj PTM.sinkLabel) y
  rw [show (Match.data M tag inj).law PTM.sinkLabel = sink from assignment_sink,
    ref_sink] at he
  dsimp only [law, PTM.sinkLabel, Data.law, Data.named]
  rw [assignment_sink]
  exact he

end OC22.Opt

