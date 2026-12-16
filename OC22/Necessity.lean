import OC22.Extension
import OC22.Axis

/-! Recover the signed extension and all finite inputs of the measurable
obstruction directly from a model of the physical table. -/
noncomputable section
namespace OC22.PTM
open OC22.Background MeasureTheory
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
variable {Ω : Type*} [MeasurableSpace Ω]

def regMat : Vec I →ₗ[ℝ] MatrixSpace I where
  toFun v := embed (Areg v)
  map_add' x y := by
    funext i j
    rcases i with i | (u | ⟨⟩) <;> rcases j with j | (v | ⟨⟩) <;>
      simp [embed, entry, Areg]
    split <;> simp
  map_smul' c x := by
    funext i j
    rcases i with i | (u | ⟨⟩) <;> rcases j with j | (v | ⟨⟩) <;>
      simp [embed, entry, Areg, mul_ite]

def qMat : (ℝ × ℝ × ℝ) →ₗ[ℝ] MatrixSpace I where
  toFun r := embed ⟨fun _ => 0, r.1, r.2.1, r.2.2, 0⟩
  map_add' x y := by
    funext i j
    rcases i with i | (u | ⟨⟩) <;> rcases j with j | (v | ⟨⟩) <;>
      simp [embed, entry]
    split <;> ring
  map_smul' c x := by
    funext i j
    rcases i with i | (u | ⟨⟩) <;> rcases j with j | (v | ⟨⟩) <;>
      simp [embed, entry]
    split <;> ring

omit [Fintype I] in
theorem split_letter (e : ℝ) (v : Vec I) :
    embed (letterBlock e v) = e • regMat v + (1-e) • embed S := by
  funext i j
  rcases i with i | (u | ⟨⟩) <;> rcases j with j | (w | ⟨⟩) <;>
    simp [embed, entry, regMat, Areg, S, letterBlock, mul_ite]

omit [Fintype I] in
theorem split_decoder (p l : ℝ) : embed (decoderBlock (I := I) p l) =
    q • qMat (1,Profiles.t p l,Profiles.t p l) + (1-q) • embed S := by
  funext i j
  rcases i with i | (u | ⟨⟩) <;> rcases j with j | (w | ⟨⟩) <;>
    simp [embed, entry, qMat, S, decoderBlock]
  split <;> ring

variable {d : Data I A} (P : Model d Ω)
variable (L : MatrixSpace I →ₗ[ℝ] (Effect Ω → ℝ))
  (hL : ∀ p, L (embed (d.named p)) = avg (P.μ p))

include hL in
theorem x_law (b : Bool) : L (qMat (1,Forced.sign b,0)) =
    avg (P.μ (qubitLabel true b)) := hL (qubitLabel true b)

include hL in
theorem z_law (b : Bool) : L (qMat (1,0,Forced.sign b)) =
    avg (P.μ (qubitLabel false b)) := hL (qubitLabel false b)

include hL in
theorem midpoint : P.μ (qubitLabel true true) + P.μ (qubitLabel true false) =
    P.μ (qubitLabel false true) + P.μ (qubitLabel false false) := by
  let hp (p : Prep I A) := P.prob p
  apply Measure.ext
  intro E hE
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (_ + _ : Measure Ω).real E = (_ + _ : Measure Ω).real E
  rw [measureReal_add_apply, measureReal_add_apply, ← avg_hit _ E hE, ← avg_hit _ E hE,
    ← avg_hit _ E hE, ← avg_hit _ E hE, ← x_law P L hL, ← x_law P L hL,
    ← z_law P L hL, ← z_law P L hL, ← Pi.add_apply, ← Pi.add_apply, ← map_add,
    ← map_add, ← map_add, ← map_add]
  simp [Forced.sign, Prod.mk_add_mk]

variable [Nonempty A]
def measuredOf (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)
    (Q : Model (Match.data M tag inj) Ω)
    (F : MatrixSpace I →ₗ[ℝ] (Effect Ω → ℝ))
    (hf : ∀ p, F (embed ((Match.data M tag inj).named p)) = avg (Q.μ p)) :
    M.Measured Ω where
  D := axes Q (midpoint Q F hf)
  init := Q.μ initialLabel
  probI := Q.prob _
  base i := Q.μ (.inl i)
  probB i := Q.prob _
  R := F.comp regMat
  initial := hf initialLabel
  fixed i := by rw [← Match.basis_eq M i]; exact hf (.inl i)
  T a := Q.K (some a)
  decoder := Q.K none
  sink a := Q.sink (some a)
  sinkD := Q.sink none
  act a i t := by
    have hS : F (embed S) = avg (Q.μ sinkLabel) := hf sinkLabel
    rw [Q.action, ← hf]
    change F (embed (letterBlock (Data.rate A)
      (push ((Match.data M tag inj).B a) (basis M.z M.l i)))) t = _
    rw [Match.letter_eq, Match.basis_eq, split_letter, map_add, map_smul, map_smul, hS]
    rfl
  target i E hE := by
    have hS : F (embed S) = avg (Q.μ sinkLabel) := hf sinkLabel
    have hseed : M.f (M.seed i) = M.l * M.f (unitVec i) := by
      simp [Machine.seed, map_add, map_smul, M.reject]
    let D := axes Q (midpoint Q F hf)
    let G : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (Effect.hit E hE)).comp (F.comp qMat)
    have hR : G (1,Profiles.t (M.f (M.seed i)) M.l,Profiles.t (M.f (M.seed i)) M.l) =
        D.R (M.f (M.seed i)) M.l E := by
      apply D.signed_at E G
      · intro b
        exact (congrFun (x_law Q F hf b) (Effect.hit E hE)).trans (avg_hit _ _ _)
      · intro b
        exact (congrFun (z_law Q F hf b) (Effect.hit E hE)).trans (avg_hit _ _ _)
    rw [Q.action, ← hf]
    change F (embed (decoderBlock (M.l * M.f (unitVec i)) M.l)) (Effect.hit E hE) =
      q * D.R (M.f (M.seed i)) M.l E + (1-q) * (Q.μ sinkLabel).real E
    rw [← hseed, split_decoder, map_add, map_smul, map_smul, hS, ← hR, ← avg_hit _ E hE]
    rfl

theorem model_safe (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)
    (Q : Model (Match.data M tag inj) Ω) : M.Safe M.r := by
  obtain ⟨F,hf⟩ := extension Q
  exact (measuredOf M tag inj Q F hf).safe

#print axioms model_safe
end OC22.PTM

