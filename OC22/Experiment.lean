import OC22.Match
import OC22.Reduction

/-! The unrestricted measurable comparison on the actual finite data.
The bypass acts identically on every bounded measurable test, so also on
all indicators. The remaining actions are imposed on every bounded effect.
Each primitive relation is quantified over its whole coefficient space. -/
noncomputable section
namespace OC22.PTM
open OC22.Background MeasureTheory
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
variable {Ω : Type*} [MeasurableSpace Ω]

def pull (K : Option A → Gate Ω) : Option (Option A) → Effect Ω → Effect Ω
  | none => id
  | some a => (K a).pull

def sinkLabel : Prep I A := .inr (.inr (.inl ()))
def initialLabel : Prep I A := .inr (.inl ())
def qubitLabel (a b : Bool) : Prep I A := .inr (.inr (.inr (.inl (a,b))))

structure Model (d : Data I A) (Ω : Type*) [MeasurableSpace Ω] where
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
  action : ∀ a i t, avg (μ (.inl i)) ((K a).pull t) =
    avg (μ (Data.namedOutput a i)) t
  sink : ∀ a t, avg (μ sinkLabel) ((K a).pull t) = avg (μ sinkLabel) t

abbrev MatrixSpace (I : Type) := Event I → Event I → ℝ
def embed (b : Block I) : MatrixSpace I := entry b

end OC22.PTM

