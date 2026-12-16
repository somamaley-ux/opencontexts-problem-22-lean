import OC22.Adjusted

/-!
# Corrected finite reference calculation

Only the decoder sign parity changes. The affine extension agrees on
every normalized register input, the two readouts are unchanged, and
the correction cancels on every required diluted basis input.
-/

noncomputable section
namespace OC22.Opt
open OC22.Background OC22.Conditional

variable {A I : Type} [Fintype I] [DecidableEq I]
  (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)

private theorem affine_corr {x : Vec I} (hx : Law x) :
    (∑ i, x i * corr M (unitVec i M.z)) = corr M (x M.z) := by
  let F := biasMap M (excess (accept M) M.l)
  have h : F x = ∑ i, x i * F (unitVec i) := by
    conv => lhs; rw [Match.expand x]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hh (i : I) : F (unitVec i) = 1/4 * corr M (unitVec i M.z) :=
    bias_apply M (unit_law i) _
  rw [show F x = 1/4 * corr M (x M.z) from bias_apply M hx _] at h
  simp only [hh, mul_left_comm (x _) (1/4 : ℝ), ← Finset.mul_sum] at h
  exact mul_left_cancel₀ (by norm_num : (1/4 : ℝ) ≠ 0) h.symm

private theorem affine_corrected {x : Vec I} (hx : Law x) (u w : ℝ) :
    (∑ i, x i * Profiles.corrected (M.f (unitVec i)) M.l (corr M (unitVec i M.z)) u w) =
    Profiles.corrected (M.f x) M.l (corr M (x M.z)) u w := by
  have hf : acceptance (fun i => M.f (unitVec i)) x = M.f x := by
    conv => rhs; rw [Match.expand x]
    simp only [acceptance, map_sum, map_smul, smul_eq_mul]
  simp only [Profiles.corrected, mul_add, Finset.sum_add_distrib, mul_left_comm (x _) (u*w),
    ← Finset.mul_sum, affine_corr M hx]
  rw [affine_g (fun i => M.f (unitVec i)) (Match.prob_of_law hx), hf]

variable [Fintype A]

theorem ref_decoder {x : Vec I} (hx : Law x) :
    push (ref M tag inj (some none)) (reg x) = out M x := by
  rw [ref, channel_reg]
  have hm := (Match.prob_of_law hx).2
  funext j
  simp only [out, push, mix, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm, one_mul]
  rcases j with i | (⟨u,w⟩ | _)
  · simp [qu, pack]
  · simp only [qu, pack, mul_left_comm (x _) q, ← Finset.mul_sum, affine_corrected M hx]
  · simp [qu, pack]

/-- The comparison holds for any input on the finite reference symbols,
including signed inputs. -/
theorem ref_read (v : Hidden I → ℝ) (a : Option (Option A)) (axis : Bool) :
    read axis (push (ref M tag inj a) v) =
      read axis (push (Match.reference M tag inj a) v) := by
  rcases a with _|(_|a)
  · rfl
  · unfold Background.read
    rw [push_twice, push_twice]
    apply congrArg (fun K => push K v)
    funext j
    rcases j with i|(_|_)
    · change push (resp axis) (out M (unitVec i)) =
        push (resp axis) (target (M.f (unitVec i)) M.l)
      rw [out, target, push_mix, push_mix]
      exact congrArg (mix q (push (resp axis) sink)) (read_qu axis _ _ _)
    · rfl
    · rfl
  · rfl

theorem ref_table (p : Prep I A) (a : Option (Option A)) (axis : Bool) :
    read axis (push (ref M tag inj a) ((Match.data M tag inj).law p)) =
      (Match.data M tag inj).table p a axis := by
  rw [ref_read, Match.finite_read]

omit [Fintype A] in
theorem out_seed {i : I} (hi : i ≠ M.z) :
    out M (M.seed i) = target (M.f (M.seed i)) M.l := by
  have hz : M.seed i M.z = 1-M.l := by
    simp [Machine.seed, unitVec, Ne.symm hi]
  have hc : corr M (1-M.l) = 0 :=
    (admissible_shift (accept_prob M) M.lo M.hi).cancellation
  have he : Profiles.corrected (M.f (M.seed i)) M.l 0 = Profiles.g (M.f (M.seed i)) M.l := by
    funext u w
    simp [Profiles.corrected]
  rw [out, hz, hc, he]
  rfl

theorem ref_basis (a : Option A) (i : I) (ok : a ≠ none ∨ i ≠ M.z) :
    push (ref M tag inj (some a)) ((Match.data M tag inj).law (.inl i)) =
      (Match.data M tag inj).law (Data.namedOutput a i) := by
  rw [← Match.full_basis]
  cases a with
  | some b => rfl
  | none =>
    have hi : i ≠ M.z := ok.resolve_left (by simp)
    have he : (Match.data M tag inj).law (.inl i) = reg (M.seed i) := by
      rw [Data.law, Data.named, assignment_reg, ← Match.basis_eq]
      rfl
    rw [he, ref_decoder M tag inj (M.seed_law i),
      Match.reference_decoder M tag inj (M.seed_law i), out_seed M hi]

end OC22.Opt

#print axioms OC22.Opt.ref_decoder
#print axioms OC22.Opt.ref_read
#print axioms OC22.Opt.ref_table
#print axioms OC22.Opt.ref_basis
