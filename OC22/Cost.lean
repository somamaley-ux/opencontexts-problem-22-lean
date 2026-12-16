import OC22.Adjusted

/-!
The decoder residual is carried by the four sign sites. Every measurable
event restricts to a Boolean mask on those sites, and every such mask is
realized by a measurable event. Thus the variation on the whole countable
space agrees exactly with the finite sign calculation.
-/

noncomputable section
namespace OC22.Opt
open OC22.Background OC22.Conditional
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  (M : Machine A I)

omit [Nonempty A] in
private theorem finite_weights {p : Hidden I → ℝ} (hp : Prob p)
    (hz : ∀ i, p (.inl i) = 0) :
    (∀ x, 0 ≤ lift M p x) ∧ HasSum (lift M p) 1 := by
  have hzero (x : Tree.Register A I) : lift M p (.inl x) = 0 := by
    change rows M (fun i => p (.inl i)) x = 0
    rw [show (fun i => p (.inl i)) = (0 : Vec I) from funext hz, map_zero]
    rfl
  constructor
  · rintro (x | (_ | b))
    · exact (hzero x).ge
    · exact hp.1 (.inr (.inr ()))
    · exact hp.1 (.inr (.inl b))
  · have hl : HasSum (lift M p ∘ Sum.inl) 0 := hasSum_zero.congr_fun hzero
    have hr : HasSum (lift M p ∘ Sum.inr) 1 := by
      have he : ∑ x : Option Tree.Signs, lift M p (.inr x) = 1 := by
        rw [Fintype.sum_option]
        have ht := hp.2
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at ht
        simp only [hz, Finset.sum_const_zero, zero_add, Fintype.sum_unique] at ht
        rw [add_comm]
        exact ht
      rw [← he]
      exact hasSum_fintype _
    simpa using HasSum.sum hl hr

private theorem residual (iso : Isolation M) (b : Tree.Signs) :
    lift M (out M (unitVec M.z)) (.inr (some b)) -
      lift M (target (M.f (unitVec M.z)) M.l) (.inr (some b)) =
      (optimalRegister iso).discrepancy b := by
  rw [Adjusted.difference]
  simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, out, target, mix, qu, pack,
    Profiles.corrected, Adjusted.amount, optimalRegister, bias_apply M (unit_law M.z),
    corr, q, Background.sign, Machine.sgn]
  ring

variable [MeasurableSpace (Tree.Site A I)]

private theorem event_residual (iso : Isolation M) (s : Set (Tree.Site A I))
    (hs : MeasurableSet s) (mask : Tree.Signs → Bool)
    (hm : ∀ b, mask b = true ↔ (.inr (some b) : Tree.Site A I) ∈ s) :
    (Atomic.law (lift M (out M (unitVec M.z)))).real s -
      (Atomic.law (lift M (target (M.f (unitVec M.z)) M.l))).real s =
      ∑ b, if mask b then (optimalRegister iso).discrepancy b else 0 := by
  let f := lift M (out M (unitVec M.z))
  let g := lift M (target (M.f (unitVec M.z)) M.l)
  have hf : (∀ x, 0 ≤ f x) ∧ HasSum f 1 := by
    apply finite_weights
    · unfold out
      apply prob_mix (by norm_num [q]) (by norm_num [q]) sink_prob
      apply qu_prob _ (Profiles.corrected_moments _ _ _).1
      rw [M.reject]
      simpa only [unitVec, Pi.single_eq_same, corr] using
        (admissible_shift (accept_prob M) M.lo M.hi).isolated
    · intro i
      simp [out, mix, sink, atom, qu, pack]
  have hg : (∀ x, 0 ≤ g x) ∧ HasSum g 1 := by
    apply finite_weights
    · rw [M.reject]
      exact target_prob le_rfl M.hi M.lo.le
    · intro i
      simp [target, mix, sink, atom, qu, pack]
  let D := fun x => s.indicator f x - s.indicator g x
  have hd : HasSum D ((Atomic.law f).real s - (Atomic.law g).real s) :=
    (Atomic.event hf.1 hf.2 s hs).sub (Atomic.event hg.1 hg.2 s hs)
  have hl : HasSum (D ∘ Sum.inl) 0 := by
    refine hasSum_zero.congr_fun ?_
    intro x
    have he : f (.inl x) = g (.inl x) := by
      simp [f, g, lift, out, target, mix, sink, atom, qu, pack]
    by_cases hx : (.inl x : Tree.Site A I) ∈ s <;> simp [D, hx, he]
  have hn : D (.inr none) = 0 := by
    have he : f (.inr none) = g (.inr none) := by
      simp [f, g, lift, out, target, mix, sink, atom, qu, pack]
    by_cases hx : (.inr none : Tree.Site A I) ∈ s <;> simp [D, hx, he]
  have hb (b : Tree.Signs) : D (.inr (some b)) =
      if mask b then (optimalRegister iso).discrepancy b else 0 := by
    by_cases hx : (.inr (some b) : Tree.Site A I) ∈ s
    · simp only [D, Set.indicator_of_mem hx, (hm b).mpr hx, ite_true]
      exact residual M iso b
    · simp [D, hx, hm]
  have hr := hasSum_fintype (D ∘ Sum.inr)
  have he := hd.unique (HasSum.sum hl hr)
  simpa only [zero_add, Fintype.sum_option, Function.comp_apply, hn, hb] using he

variable [MeasurableSingletonClass (Tree.Site A I)]

/-- Exact event variation of the adjusted decoder on the entire site space. -/
theorem cost (iso : Isolation M) :
    Conditional.variation (Atomic.law (lift M (out M (unitVec M.z))))
      (Atomic.law (lift M (Background.target (M.f (unitVec M.z)) M.l))) =
      Conditional.optimum (Conditional.accept M) (1/4) M.l := by
  classical
  rw [← optimal_distance iso, variation, Adjusted.distance]
  unfold iSup
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨⟨s,hs⟩,rfl⟩
    let mask := fun b => decide ((.inr (some b) : Tree.Site A I) ∈ s)
    exact ⟨mask, congrArg (fun x : ℝ => |x|) (event_residual M iso s hs mask
      (fun b => decide_eq_true_iff))⟩
  · rintro ⟨mask,rfl⟩
    let s : Set (Tree.Site A I) :=
      (fun b => (.inr (some b) : Tree.Site A I)) '' {b | mask b = true}
    have hs : MeasurableSet s := (Set.to_countable s).measurableSet
    have hm (b : Tree.Signs) : mask b = true ↔ (.inr (some b) : Tree.Site A I) ∈ s := by
      simp [s]
    exact ⟨⟨s, hs⟩, congrArg (fun x : ℝ => |x|) (event_residual M iso s hs mask hm)⟩

end OC22.Opt

#print axioms OC22.Opt.cost
