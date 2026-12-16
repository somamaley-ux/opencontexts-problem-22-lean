import OC22.Experiment

/-!
A preparation relation is a linear dependence among the embedded named
matrices. The corresponding expectations therefore factor through their
span. The extension beyond that span carries no positivity requirement.
-/

noncomputable section
namespace OC22.PTM
open OC22.Background

section Families
variable {J X Y : Type*} [Fintype J]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private def combinations (x : J → X) : (J → ℝ) →ₗ[ℝ] X :=
  ∑ j, (LinearMap.proj j).smulRight (x j)

private theorem combinations_apply (x : J → X) (c : J → ℝ) :
    combinations x c = ∑ j, c j • x j := by
  simp [combinations, LinearMap.sum_apply]

/-- The extension criterion uses every real dependence among a finite
family of generators. It does not assume that the family is a basis. -/
theorem extension_iff (x : J → X) (y : J → Y) :
    (∃ L : X →ₗ[ℝ] Y, ∀ j, L (x j) = y j) ↔
      ∀ c : J → ℝ, (∑ j, c j • x j) = 0 → (∑ j, c j • y j) = 0 := by
  constructor
  · rintro ⟨L, hL⟩ c hc
    simpa only [map_sum, map_smul, hL, map_zero] using congrArg L hc
  intro h
  let F := combinations x
  let G := combinations y
  have hk : F.rangeRestrict.ker ≤ G.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro c hc
    simp only [LinearMap.mem_ker, F, G, combinations_apply] at hc ⊢
    exact h c hc
  have hs : Function.Surjective F.rangeRestrict :=
    LinearMap.range_eq_top.mp F.range_rangeRestrict
  let H : F.range →ₗ[ℝ] Y := LinearMap.liftOfSurjective hs ⟨G, hk⟩
  obtain ⟨L, hL⟩ := H.exists_extend
  have hcomp (c : J → ℝ) : L (F c) = G c := by
    calc
      L (F c) = H (F.rangeRestrict c) := LinearMap.ext_iff.mp hL (F.rangeRestrict c)
      _ = G c := LinearMap.equivOfSurjective_apply hs hk
  classical
  refine ⟨L, fun j => ?_⟩
  simpa [F, G, combinations_apply, Pi.single_apply] using hcomp (Pi.single j 1)

end Families

/-- The primitive preparation identities give a single signed linear map
whose values on named preparations agree on all bounded measurable effects. -/
theorem extension {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    {Ω : Type*} [MeasurableSpace Ω] {d : Background.Data I A} (P : Model d Ω) :
    ∃ L : MatrixSpace I →ₗ[ℝ] (Effect Ω → ℝ),
      ∀ p, L (embed (d.named p)) = avg (P.μ p) := by
  apply (extension_iff (fun p => embed (d.named p)) (fun p => avg (P.μ p))).mpr
  intro c hc
  have he (i j : Event I) : ∑ p, c p * entry (d.named p) i j = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, embed]
      using congrFun (congrFun hc i) j
  funext t
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using P.prep c he t

end OC22.PTM

#print axioms OC22.PTM.extension_iff
#print axioms OC22.PTM.extension
