import OC22.OptimalModel
import OC22.Cost

/-! The sharp defect with every background action exact.
The measurable lower bound allows any universe. A countable space
suffices for the minimizing model. -/
noncomputable section
namespace OC22.Opt
open OC22.Background OC22.Conditional
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)
  (iso : Isolation M)

omit [Nonempty A] in
theorem actual_law :
    after M tag inj (.inl M.z) (some none) = lift M (out M (unitVec M.z)) := by
  rw [after, Data.law, Data.named, assignment_reg]
  change lift M (push _ (reg (basis M.z M.l M.z))) = _
  rw [Match.basis_eq, Machine.seed_dead, ref_decoder M tag inj (unit_law M.z)]

omit [Nonempty A] in
theorem target_law :
    law M tag inj (Data.namedOutput none M.z) =
      lift M (Background.target (M.f (unitVec M.z)) M.l) := by
  rw [law, Data.law, Data.namedOutput, Data.named, assignment_decoder]
  change lift M (Background.target (M.l * M.f (unitVec M.z)) M.l) = _
  rw [M.reject, mul_zero]

include iso in
theorem attained [MeasurableSpace (Tree.Site A I)] [MeasurableSingletonClass (Tree.Site A I)] :
    (treeModel M tag inj iso).error = optimum (accept M) (1/4) M.l := by
  change variation (Atomic.law (after M tag inj (.inl M.z) (some none)))
    (Atomic.law (law M tag inj (Data.namedOutput none M.z))) = _
  rw [actual_law, target_law]
  exact cost M iso

def errors : Set ℝ := {d | ∃ (Ω : Type) (_ : MeasurableSpace Ω)
  (P : PTM.Relaxed (Match.data M tag inj) Ω), P.error = d}

include iso in
theorem minimum : IsLeast (errors M tag inj)
    ((1/4)*M.l / (8*(1-M.l)) * max ((⨆ w, accept M w) - M.l) 0) := by
  constructor
  · let _ : MeasurableSpace (Tree.Site A I) := ⊤
    let _ : MeasurableSingletonClass (Tree.Site A I) := ⟨fun _ => trivial⟩
    exact ⟨Tree.Site A I, inferInstance, treeModel M tag inj iso, attained M tag inj iso⟩
  · rintro d ⟨Ω, inst, P, rfl⟩
    exact PTM.Relaxed.lower_bound M tag inj P iso

include iso in
/-- Applying the formula to a delimiter implementation. Its value-set
equivalence to finite trial lists is an explicit premise. -/
theorem gap {W : Type*} {P : W → ℝ} {c : ℝ} (half : M.l = 1/2)
    (hP : ∀ w, 0 ≤ P w ∧ P w ≤ 1) (hc : 0 < c) (hc' : c < 1)
    (encoding : Set.range (accept M) = Set.range (Amplification.success P c)) :
    ((∀ w, P w ≤ c) → IsLeast (errors M tag inj) 0) ∧
    ((∃ w, c < P w) → IsLeast (errors M tag inj) (1/64)) :=
  transferred_gap half hP hc hc' encoding (minimum M tag inj iso)

#print axioms minimum
#print axioms gap
end OC22.Opt

