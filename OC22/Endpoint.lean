import OC22.Necessity
import OC22.Existence
import OC22.Padding

/-! The same physical experiment, with a single action restored.
No computability assumption is used for the two equivalences. -/
noncomputable section
namespace OC22.PTM
open OC22.Background
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]

def Realized (d : Data I A) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω), Nonempty (Model d Ω)

theorem model_iff (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag) :
    Realized (Match.data M tag inj) ↔ M.Safe M.r := by
  constructor
  · rintro ⟨Ω, inst, ⟨P⟩⟩
    exact model_safe M tag inj P
  · exact exists_model M tag inj

/-- The background and the two externally specified alternatives use a
single finite set of preparations, channels, effects and observed cells. -/
theorem comparison (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag) :
    (Match.data M tag inj).Certificate ∧
      (Realized (Match.data M tag inj) ↔ M.Safe M.r) :=
  ⟨(Match.data M tag inj).background, model_iff M tag inj⟩

variable [DecidableEq A]

/-- The decoder resets to the original absorbing rejecting state. Each letter uses
one fresh rejecting state. One additional padded coordinate is unused. -/
def resetLabel (M : Machine A I) : Option A → I ⊕ Option A
  | none => .inl M.z
  | some a => .inr (some a)

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem reset_injective (M : Machine A I) : Function.Injective (resetLabel M) := by
  intro a b
  cases a <;> cases b <;> simp [resetLabel]

def instanceOf (M : Machine A I) : Data (I ⊕ Option A) A :=
  Match.data (Padding.pad M) (resetLabel M) (reset_injective M)

theorem faithful (M : Machine A I) :
    Realized (instanceOf M) ↔ M.Safe M.r :=
  (model_iff _ _ _).trans (Padding.safe_iff M)

theorem physical_PCP (T : Source.Tiles A) :
    (instanceOf (Source.machine T)).Certificate ∧
    (Realized (instanceOf (Source.machine T)) ↔ ¬ Source.PCP T) :=
  ⟨Data.background _, (faithful _).trans (Source.safe_iff T)⟩

theorem physical_alphabet {n : ℕ} (x y : A → List (Fin n)) :
    Realized (instanceOf (Source.machine (Source.recode x y))) ↔
      ¬ ∃ w : List A, w ≠ [] ∧ w.flatMap x = w.flatMap y :=
  (physical_PCP _).2.trans (not_congr (Source.recode_iff x y))

open Source

/-- The computably presented subfamily admits rational negative witnesses. -/
theorem physical_refute {q : Query} {M : Machine (Fin (q.1+1)) State}
    (h : Presents q.2 M) :
    (∃ n, refute q n = true) ↔ ¬ Realized (instanceOf M) := by
  rw [refute_iff h, Machine.register_iff, faithful]

/-- Correctness on the physical family indexed by finite rational programs.
No assumption on a program outside the promise is needed. -/
def PhysicalCorrect (d : Query → Bool) : Prop :=
  ∀ (q : Query) (M : Machine (Fin (q.1+1)) State), Presents q.2 M →
    (d q = true ↔ Realized (instanceOf M))

theorem pullback {d : Query → Bool} (h : PhysicalCorrect d) : Correct d := by
  intro q M hm
  rw [h q M hm, faithful, Machine.register_iff]

/-- Both the source impossibility and closure under the particular input
compiler followed by Boolean negation are hypotheses of this theorem. -/
theorem no_family_decider
    (programPCP : (Board → Bool) → Prop) (programFamily : (Query → Bool) → Prop)
    (closed : ∀ d, programFamily d → programPCP (Source.pull d))
    (source : ¬ ∃ p, programPCP p ∧ SolvesPCP p) :
    ¬ ∃ d, programFamily d ∧ PhysicalCorrect d := by
  rintro ⟨d, hd, h⟩
  exact no_register_decider programPCP programFamily closed source ⟨d, hd, pullback h⟩

#print axioms model_iff
#print axioms comparison
#print axioms physical_PCP
#print axioms physical_alphabet
#print axioms physical_refute
#print axioms no_family_decider
end OC22.PTM

