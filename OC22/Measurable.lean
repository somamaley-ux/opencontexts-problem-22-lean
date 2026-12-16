import OC22.Register
import OC22.Forced

/-! From measurable laws to the signed linear obstruction of Section 3.2.
Here a stochastic kernel is specified by its probability measures and the
measurability of the expectation of every [0,1]-valued measurable effect.
A bounded effect need not be a member of the finite terminal menu. -/
noncomputable section
namespace OC22
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω]

def Effect (Ω : Type*) [MeasurableSpace Ω] :=
  {h : Ω → ℝ // Measurable h ∧ ∀ x, 0 ≤ h x ∧ h x ≤ 1}

def Effect.hit (s : Set Ω) (hs : MeasurableSet s) : Effect Ω :=
  ⟨s.indicator (fun _ => (1:ℝ)), measurable_const.indicator hs,
  fun x => by by_cases h : x ∈ s <;> simp [h]⟩

def avg (μ : Measure Ω) (t : Effect Ω) := ∫ x, t.val x ∂μ

theorem avg_nn (μ : Measure Ω) (t : Effect Ω) : 0 ≤ avg μ t :=
  integral_nonneg (fun x => (t.property.2 x).1)

theorem avg_le (μ : Measure Ω) [IsProbabilityMeasure μ] (t : Effect Ω) : avg μ t ≤ 1 := by
  have h : Integrable t.val μ := by
    apply (integrable_const (1:ℝ)).mono' t.property.1.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (t.property.2 x).1]
      exact (t.property.2 x).2
  simpa [avg] using integral_mono h (integrable_const (1:ℝ)) (fun x => (t.property.2 x).2)

theorem avg_hit (μ : Measure Ω) (s : Set Ω) (hs : MeasurableSet s) :
    avg μ (Effect.hit s hs) = μ.real s := by
  simp [avg, Effect.hit, integral_indicator hs]

structure Gate (Ω : Type*) [MeasurableSpace Ω] where
  law : Ω → Measure Ω
  prob : ∀ x, IsProbabilityMeasure (law x)
  measurable : ∀ t : Effect Ω, Measurable (fun x => avg (law x) t)

def Gate.pull (K : Gate Ω) (t : Effect Ω) : Effect Ω :=
  ⟨fun x => avg (K.law x) t, K.measurable t, fun x => by
    have : IsProbabilityMeasure (K.law x) := K.prob x
    exact ⟨avg_nn _ t, avg_le _ t⟩⟩

namespace Machine

variable {A I : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [Nonempty A] (M : Machine A I)

/-- The part of a measurable model used in the obstruction. R is the signed
linear extension in expectation coordinates. It is constrained only on the
named initial distribution and diluted basis. The decoder action is imposed
on the named basis as an equality of measures on all measurable sets,
never as a constraint on words. -/
structure Measured (Ω : Type*) [MeasurableSpace Ω] where
  D : Forced.Experiment Ω
  init : Measure Ω
  probI : IsProbabilityMeasure init
  base : I → Measure Ω
  probB : ∀ i, IsProbabilityMeasure (base i)
  R : Vec I →ₗ[ℝ] (Effect Ω → ℝ)
  initial : R M.r = avg init
  fixed : ∀ i, R (M.seed i) = avg (base i)
  T : A → Gate Ω
  decoder : Gate Ω
  sink : ∀ a t, avg D.sink ((T a).pull t) = avg D.sink t
  sinkD : ∀ t, avg D.sink (decoder.pull t) = avg D.sink t
  act : ∀ a i t, avg (base i) ((T a).pull t) =
    rate A * R (M.B a (M.seed i)) t + (1-rate A) * avg D.sink t
  target : ∀ i s (hs : MeasurableSet s),
    avg (base i) (decoder.pull (Effect.hit s hs)) =
      1/4 * D.R (M.f (M.seed i)) M.l s + (1-1/4) * D.sink.real s

variable {M}
def Measured.shadow (P : M.Measured Ω) : M.Shadow (Effect Ω → ℝ) where
  pos v := ∀ t, 0 ≤ v t
  R := P.R
  K a := LinearMap.pi fun t => LinearMap.proj ((P.T a).pull t)
  S := avg P.D.sink
  D := LinearMap.proj (P.decoder.pull (Effect.hit P.D.bad P.D.measurable_bad))
  init := by rw [P.initial]; exact avg_nn _
  base i := by rw [P.fixed]; exact avg_nn _
  preserve a x h t := h ((P.T a).pull t)
  detect x h := h _
  sink a := funext (P.sink a)
  dark := by rw [LinearMap.proj_apply, P.sinkD, avg_hit, P.D.sink_bad]
  letter a i := by
    rw [P.fixed]
    exact funext (P.act a i)
  decode i := by
    rw [LinearMap.proj_apply, P.fixed, P.target, P.D.decoder_bad, M.target_law (M.seed_law i)]

theorem Measured.safe (P : M.Measured Ω) : M.Safe M.r := P.shadow.safe
theorem Measured.normal_form (P : M.Measured Ω) : Nonempty M.RegisterModel :=
  M.register_iff.mpr P.safe

end Machine
end OC22
#print axioms OC22.Machine.Measured.safe
#print axioms OC22.Machine.Measured.normal_form

