import OC22.Experiment

/-!
Recover the two qubit axes from the actual bypass rows of an arbitrary
measurable PTM model. The only supplied preparation equality is the
midpoint. The two qubit outcomes may have total less than one off their
sector, so no conditioning or discard rule is used.
-/

noncomputable section

namespace OC22.PTM
open OC22.Background MeasureTheory

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
  {Ω : Type*} [MeasurableSpace Ω] {d : Background.Data I A} (P : Model d Ω)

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

variable (mid : P.μ (qubitLabel true true) + P.μ (qubitLabel true false) =
  P.μ (qubitLabel false true) + P.μ (qubitLabel false false))

@[simp] theorem axes_X_state (b : Bool) :
    (axes P mid).X.state b = P.μ (qubitLabel true b) := rfl

@[simp] theorem axes_Z_state (b : Bool) :
    (axes P mid).Z.state b = P.μ (qubitLabel false b) := rfl

@[simp] theorem axes_sink : (axes P mid).sink = P.μ sinkLabel := rfl

theorem axes_X_response (b : Bool) :
    (axes P mid).X.response b = (P.y true (.inr (.inl b))).val := rfl

theorem axes_Z_response (b : Bool) :
    (axes P mid).Z.response b = (P.y false (.inr (.inl b))).val := rfl

#print axioms qubitAxis
#print axioms axes

end OC22.PTM

