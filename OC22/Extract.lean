import OC22.Necessity
import OC22.Conditional

/-!
The conditional comparison on the same physical table. Only the decoder
equation at the isolated input is omitted. The measure actual represents
its ordinary pushforward on every bounded measurable test. Agreement
with the independently named output on the two terminal measurements
follows from the data. No equality of the two laws is required.
-/
noncomputable section
namespace OC22.PTM
open OC22.Background MeasureTheory
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]

structure Relaxed (d : Data I A) (Ω : Type*) [MeasurableSpace Ω] where
  μ : Prep I A → Measure Ω
  prob : ∀ p, IsProbabilityMeasure (μ p)
  K : Option A → Gate Ω
  y : Bool → Event I → Effect Ω
  normalized : ∀ a x, ∑ e, (y a e).val x = 1
  prep : ∀ c : Prep I A → ℝ, (∀ i j, ∑ p, c p * entry (d.named p) i j = 0) →
    ∀ t, ∑ p, c p * avg (μ p) t = 0
  channels : ∀ c : Option (Option A) → ℝ, (∀ i u j v, ∑ a, c a * d.choi a i u j v = 0) →
    ∀ t x, ∑ a, c a * (pull K a t).val x = 0
  effects : ∀ w : Bool × Event I → ℝ,
    (∀ i j, ∑ e, w e * entry (observable e.1 e.2) i j = 0) →
    ∀ x, ∑ e, w e * (y e.1 e.2).val x = 0
  table : ∀ p a axis e, avg (μ p) (pull K a (y axis e)) = d.table p a axis e
  action : ∀ a i, a ≠ none ∨ i ≠ d.o → ∀ t, avg (μ (.inl i)) ((K a).pull t) =
    avg (μ (Data.namedOutput a i)) t
  sink : ∀ a t, avg (μ sinkLabel) ((K a).pull t) = avg (μ sinkLabel) t
  actual : Measure Ω
  probA : IsProbabilityMeasure actual
  pushed : ∀ t, avg (μ (.inl d.o)) ((K none).pull t) = avg actual t

namespace Relaxed

/-- The primitive preparation identities give a single signed linear map
whose values on named preparations agree on all bounded measurable effects. -/
theorem extension {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    {Ω : Type*} [MeasurableSpace Ω] {d : Background.Data I A} (P : Relaxed d Ω) :
    ∃ L : MatrixSpace I →ₗ[ℝ] (Effect Ω → ℝ),
      ∀ p, L (embed (d.named p)) = avg (P.μ p) := by
  apply (extension_iff (fun p => embed (d.named p)) (fun p => avg (P.μ p))).mpr
  intro c hc
  have he (i j : Event I) : ∑ p, c p * entry (d.named p) i j = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, embed]
      using congrFun (congrFun hc i) j
  funext t
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using P.prep c he t


section Axis
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
  {Ω : Type*} [MeasurableSpace Ω] {d : Background.Data I A} (P : Relaxed d Ω)

private theorem qubit_bound (a : Bool) (x : Ω) :
    (P.y a (.inr (.inl true))).val x + (P.y a (.inr (.inl false))).val x ≤ 1 := by
  have hn := P.normalized a x
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool] at hn
  have hr : 0 ≤ ∑ i : I, (P.y a (.inl i)).val x :=
    Finset.sum_nonneg fun i _ => ((P.y a (.inl i)).property.2 x).1
  have hs : 0 ≤ ∑ j : Unit, (P.y a (.inr (.inr j))).val x :=
    Finset.sum_nonneg fun j _ => ((P.y a (.inr (.inr j))).property.2 x).1
  linarith only [hn, hr, hs]

private theorem qubit_read (p : Prep I A) (a b : Bool) :
    (∫ x, (P.y a (.inr (.inl b))).val x ∂P.μ p) =
      d.table p none a (.inr (.inl b)) :=
  P.table p none a (.inr (.inl b))

/-- An axis is an actual pair of input laws and the two corresponding
response functions in the given model. -/
def qubitAxis (a : Bool) : Forced.Axis Ω where
  state b := P.μ (qubitLabel a b)
  prob b := P.prob _
  response b := (P.y a (.inr (.inl b))).val
  meas b := (P.y a (.inr (.inl b))).property.1
  nonneg b x := ((P.y a (.inr (.inl b))).property.2 x).1
  total_le := qubit_bound P a
  perfect := by
    intro b
    rw [qubit_read]
    cases a <;> cases b <;> norm_num [Data.table, qubitLabel, Data.named,
      Background.measure, direct, eigenBlock, Background.sign]

/-- The experiment required by the signed obstruction, obtained solely
from the PTM model and the common midpoint equality. -/
def axes
    (mid : P.μ (qubitLabel true true) + P.μ (qubitLabel true false) =
      P.μ (qubitLabel false true) + P.μ (qubitLabel false false)) :
    Forced.Experiment Ω where
  X := qubitAxis P true
  Z := qubitAxis P false
  midpoint := mid
  cross := by
    intro u v
    change (∫ x, (P.y false (.inr (.inl v))).val x ∂P.μ (qubitLabel true u)) = 1/2
    rw [qubit_read]
    simp [Data.table, qubitLabel, Data.named, Background.measure, direct, eigenBlock]
  sink := P.μ sinkLabel
  sink_prob := P.prob _
  sink_zero := by
    change (∫ x, (P.y true (.inr (.inl false))).val x ∂P.μ sinkLabel) = 0
    rw [qubit_read]
    simp [Data.table, sinkLabel, Data.named, Background.measure, direct, S]


end Axis

section Linear
variable {Ω : Type*} [MeasurableSpace Ω]
variable {d : Data I A} (P : Relaxed d Ω)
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


end Linear

variable {Ω : Type*} [MeasurableSpace Ω] {d : Data I A}

/-- Every terminal event agrees. This proof uses the channel action as
an operator identity and both occurrences of the observed table. -/
theorem read_match (P : Relaxed d Ω) (axis : Bool) (e : Event I) :
    avg P.actual (P.y axis e) = avg (P.μ (Data.namedOutput none d.o)) (P.y axis e) := by
  rw [← P.pushed]
  have ha := P.table (.inl d.o) (some none) axis e
  have hn := P.table (Data.namedOutput none d.o) none axis e
  rw [← d.table_born] at ha hn
  simp_rw [d.physical_action] at ha
  simp_rw [d.evolve_none] at hn
  exact ha.trans hn.symm

def error (P : Relaxed d Ω) :=
  Conditional.variation P.actual (P.μ (Data.namedOutput none d.o))

variable (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)
  (P : Relaxed (Match.data M tag inj) Ω)

/-- The finite background equations and the exact target law are obtained
from one linear extension of the assignment on all named preparations. -/
def partialOf (F : MatrixSpace I →ₗ[ℝ] (Effect Ω → ℝ))
    (hf : ∀ p, F (embed ((Match.data M tag inj).named p)) = avg (P.μ p)) :
    Conditional.PartialModel M Ω where
  D := axes P (midpoint P F hf)
  init := P.μ initialLabel
  base i := P.μ (.inl i)
  R := F.comp regMat
  initial := hf initialLabel
  fixed i := by rw [← Match.basis_eq M i]; exact hf (.inl i)
  Q e := (LinearMap.proj e).comp (F.comp qMat)
  eigenX e b := congrFun (x_law P F hf b) e
  eigenZ e b := congrFun (z_law P F hf b) e
  K a := P.K (some a)
  decoder := P.K none
  sink a := P.sink (some a)
  sinkD := P.sink none
  act a i e := by
    have hS : F (embed S) = avg (P.μ sinkLabel) := hf sinkLabel
    rw [P.action (some a) i (Or.inl (by simp)), ← hf]
    change F (embed (letterBlock (Data.rate A)
      (push ((Match.data M tag inj).B a) (basis M.z M.l i)))) e = _
    rw [Match.letter_eq, Match.basis_eq, split_letter, map_add, map_smul, map_smul, hS]
    rfl
  named i := P.μ (Data.namedOutput none i)
  actual := P.actual
  probN := P.prob _
  probA := P.probA
  nominal i e := by
    have hS : F (embed S) = avg (P.μ sinkLabel) := hf sinkLabel
    have hseed : M.f (M.seed i) = M.l * M.f (unitVec i) := by
      simp [Machine.seed, map_add, map_smul, M.reject]
    rw [← hf]
    change F (embed (decoderBlock (M.l * M.f (unitVec i)) M.l)) e = _
    rw [← hseed, split_decoder, map_add, map_smul, map_smul, hS]
    rfl
  exactBasis i hi := P.action none i (Or.inr hi)
  pushed := P.pushed
  readX := P.read_match true (.inr (.inl false))
  readZ := P.read_match false (.inr (.inl false))

theorem extract : ∃ B : Conditional.PartialModel M Ω, B.error = P.error := by
  obtain ⟨F,hf⟩ := extension P
  exact ⟨partialOf M tag inj P F hf, rfl⟩

theorem lower_bound [Nonempty A] (iso : Conditional.Isolation M) :
    Conditional.optimum (Conditional.accept M) (1/4) M.l ≤ P.error := by
  obtain ⟨B,hB⟩ := extract M tag inj P
  rw [← hB]
  exact B.lower_bound iso

#print axioms extension
#print axioms read_match
#print axioms partialOf
#print axioms extract
#print axioms lower_bound

end Relaxed
end OC22.PTM

