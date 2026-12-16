import OC22.Extract
import OC22.Existence
noncomputable section
namespace OC22.Opt
open OC22.Background OC22.Conditional
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  (M : Machine A I) (tag : Option A → I) (inj : Function.Injective tag)

def corr := shift (excess (accept M) M.l) M.l
def out (x : Vec I) : Hidden I → ℝ :=
  mix q sink (qu (Profiles.corrected (M.f x) M.l (corr M (x M.z))))
def ref : Option (Option A) → Hidden I → Hidden I → ℝ
  | none => atom
  | some none => channel (fun i => out M (unitVec i)) ((Match.data M tag inj).reset none)
  | some (some a) => (Match.data M tag inj).kernel (some (some a))

def rows := adjustedR M (excess (accept M) M.l)
def op (a : Option A) : Tree.Site A I → Tree.Site A I → ℝ :=
  Tree.channel (a.elim Tree.decoderBody Tree.letterBody) (rows M (M.seed (tag a)))
def process : Option (Option A) → Tree.Site A I → Tree.Site A I → ℝ
  | none => Tree.bypass
  | some a => op M tag a

def lift : (Hidden I → ℝ) →ₗ[ℝ] (Tree.Site A I → ℝ) where
  toFun p h := match h with
    | .inl t => rows M (fun i => p (.inl i)) t
    | .inr (some b) => p (.inr (.inl b))
    | .inr none => p (.inr (.inr ()))
  map_add' p r := by
    funext h
    rcases h with t | (_ | b)
    · exact congrFun ((rows M).map_add (fun i => p (.inl i)) (fun i => r (.inl i))) t
    · rfl
    · rfl
  map_smul' c p := by
    funext h
    rcases h with t | (_ | b)
    · exact congrFun ((rows M).map_smul c (fun i => p (.inl i))) t
    · rfl
    · rfl

def law (p : Prep I A) := lift M ((Match.data M tag inj).law p)
def after (p : Prep I A) (a : Option (Option A)) :=
  lift M (push (ref M tag inj a) ((Match.data M tag inj).law p))

inductive Good : (Hidden I → ℝ) → Prop where
  | register {x : Vec I} : Named M x → Good (reg x)
  | signs (g : ℝ → ℝ → ℝ) : Prob (qu (I := I) g) → Good (qu g)
  | absorbed : Good sink
  | blend {p r : Hidden I → ℝ} {l : ℝ} : 0 ≤ l → l ≤ 1 → Good p → Good r → Good (mix l p r)

end OC22.Opt

