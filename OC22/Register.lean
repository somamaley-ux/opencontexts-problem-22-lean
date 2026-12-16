import OC22.Core
import OC22.Tree

noncomputable section
namespace OC22.Machine

variable {A I : Type} [Fintype I] [DecidableEq I] (M : Machine A I)

def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Sign coordinates written homogeneously on arbitrary register vectors. -/
def signRow (b : Bool × Bool) : Vec I →ₗ[ℝ] ℝ :=
  (1/4 : ℝ) • (weight I + (sgn b.1 + sgn b.2) •
    ((1/2 : ℝ) • weight I + (1/8 : ℝ) • (M.f - M.l • weight I)))

theorem sign_formula {x : Vec I} (hx : Law x) (b : Bool × Bool) :
    M.signRow b x = Profiles.g (M.f x) M.l (sgn b.1) (sgn b.2) := by
  simp only [signRow, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_eq_mul, hx.2, Profiles.g, Profiles.t]
  ring

/-- Each word carries two species, a sign distribution and an index distribution. -/
def rows (w : List A) : Leaf I → Vec I →ₗ[ℝ] ℝ
  | .inl b => (M.signRow b).comp (M.run w)
  | .inr i => (LinearMap.proj i).comp (M.run w)

theorem row_positive {x : Vec I} (h : Law x) (s : M.Safe x) (w : List A) (y : Leaf I) :
    0 ≤ M.rows w y x := by
  have hw := M.run_law w x h
  rcases y with ⟨b,c⟩ | i
  · rw [rows, LinearMap.comp_apply, M.sign_formula hw]
    have hp := (Profiles.threshold (M.valid _ hw).1 M.hi).mpr (s w)
    cases b <;> cases c
    · exact hp.2.2.2
    · exact hp.2.2.1
    · exact hp.2.1
    · exact hp.1
  · exact hw.1 i

theorem rows_sum {x : Vec I} (h : Law x) (w : List A) : (∑ i, M.rows w i x) = 2 := by
  have hw := M.run_law w x h
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hi := hw.2
  rw [weight_apply] at hi
  simp only [Fintype.sum_bool, rows, LinearMap.comp_apply, LinearMap.proj_apply, hi,
    M.sign_formula hw, sgn, ↓reduceIte, Bool.false_eq_true, Profiles.g]
  ring

variable [Fintype A]

abbrev Tape (A I : Type) := List A × Leaf I

def register : Vec I →ₗ[ℝ] (Tape A I → ℝ) :=
  LinearMap.pi (fun p => ((1/4) * rate A ^ p.1.length) • M.rows p.1 p.2)

theorem entry (x : Vec I) (p : Tape A I) :
    M.register x p = (1/4) * rate A ^ p.1.length * M.rows p.1 p.2 x := by
  simp [register]

theorem strip (a : A) (x : Vec I) (w : List A) (y : Leaf I) :
    M.register x (a :: w,y) = rate A * M.register (M.B a x) (w,y) := by
  rw [entry, entry]
  cases y <;> simp only [List.length_cons, pow_succ, rows, LinearMap.comp_apply, first] <;> ring

theorem decode_all (x : Vec I) (b : Bool × Bool) :
    M.register x ([], .inl b) = (1/4)*M.signRow b x := by
  simp [entry, rows]

theorem index (x : Vec I) (i : I) :
    M.register x ([], .inr i) = (1/4)*x i := by
  simp [entry, rows]

theorem detect_all (x : Vec I) :
    M.register x ([], .inl (false,false)) = M.target x := by
  rw [decode_all]
  simp [signRow, target, sgn]
  ring

theorem positive [Nonempty A] {x : Vec I} (h : Law x) (s : M.Safe x) :
    ∀ p, 0 ≤ M.register x p := by
  intro p
  rw [entry]
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg rate_pos.le _))
    (M.row_positive h s _ _)


/-- Conditions on a normalized register part of the proposed countable
realization. No safety premise or conditions on long words of the input
automaton occur in this record. R sends signed inputs to register weights.
The sink is outside this subdistribution and hence projects to zero. -/
structure RegisterModel where
  R : Vec I →ₗ[ℝ] (Tape A I → ℝ)
  init : (∀ p, 0 ≤ R M.r p) ∧ HasSum (R M.r) 1
  base : ∀ i, (∀ p, 0 ≤ R (M.seed i) p) ∧ HasSum (R (M.seed i)) 1
  outputs : ∀ a i, (∀ p, 0 ≤ R (M.B a (M.seed i)) p) ∧ HasSum (R (M.B a (M.seed i))) 1
  letter : ∀ a i w y, R (M.seed i) (a :: w, y) = rate A * R (M.B a (M.seed i)) (w, y)
  decoder : ∀ i b, R (M.seed i) ([], .inl b) = 1/4 * M.signRow b (M.seed i)
  index : ∀ i x, R x ([], .inr i) = 1/4 * x i

/-- Restrict a measure to the register. All discarded mass enters the sink,
which is fixed and never contributes to the minus-minus signal. -/
def extract (W : M.RegisterModel) : M.Shadow (Tape A I → ℝ) where
  pos x := ∀ p, 0 ≤ x p
  R := W.R
  K a := LinearMap.pi (fun p => LinearMap.proj (a :: p.1, p.2))
  D := LinearMap.proj (([], Sum.inl (false, false)) : Tape A I)
  S := 0
  init := W.init.1
  base i := (W.base i).1
  preserve a x h p := h (a :: p.1,p.2)
  detect x h := h ([], .inl (false, false))
  sink a := map_zero _
  dark := rfl
  letter a i := by
    rw [smul_zero, add_zero]
    funext p
    exact W.letter a i p.1 p.2
  decode i := by
    rw [LinearMap.proj_apply, W.decoder, ← M.decode_all, M.detect_all]

/-- Every extracted program, including one on an arbitrary measurable
space via the signed measure interpretation of Shadow, passes the safety test. -/
theorem safety_of_model [Nonempty A] (W : M.RegisterModel) : M.Safe M.r :=
  (M.extract W).safe

/- The same register basis controls a noisy readout. Empty index labels
announce their type, all other labels give the uniform distribution. -/

def ans (i : I) : Tape A I → ℝ
  | ([], .inr j) => if j = i then 1 else 0
  | _ => 1 / (Fintype.card I : ℝ)

omit [Fintype A] in
theorem ans_nonnegative (i : I) (p : Tape A I) : 0 ≤ ans i p := by
  rcases p with ⟨_|⟨a,w⟩, s|j⟩ <;> simp [ans]; positivity

omit [Fintype A] in
theorem ans_sum [Nonempty I] (p : Tape A I) : ∑ i, ans i p = 1 := by
  have hp : (Fintype.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rcases p with ⟨_|⟨a,w⟩, s|j⟩ <;> simp [ans, hp]

/-- A direct countable sum. No interchange of two infinite sums is needed. -/
theorem readout (W : M.RegisterModel) (x : Vec I) (hx : Law x)
    (ht : HasSum (W.R x) 1) (i : I) :
    HasSum (fun p => W.R x p * ans i p)
      (1/4 * x i + (1-1/4) * (1 / (Fintype.card I : ℝ))) := by
  classical
  let c : ℝ := 1 / (Fintype.card I : ℝ)
  let d := fun j : I => (if j = i then (1:ℝ) else 0) - c
  let m := fun j : I => (1/4)*x j*d j
  have corr : HasSum (fun p : Tape A I => ∑ j, if p = ([], .inr j) then m j else 0)
      (∑ j, m j) :=
    hasSum_sum (a := m) (s := Finset.univ) (f := fun j (p : Tape A I) => if p = ([], .inr j) then m j else 0)
      (fun j _ => hasSum_ite_eq (([], Sum.inr j) : Tape A I) (m j))
  have hm : (∑ j, m j) = 1/4*x i - 1/4*c := by
    have hh := hx.2
    rw [weight_apply] at hh
    simp only [m, d, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, hh]
  have key := (ht.mul_right c).add corr
  have equality : (fun p => W.R x p * ans i p) = (fun p => W.R x p * c +
      ∑ j, if p = ([], .inr j) then m j else 0) := by
    funext p
    rcases p with ⟨_|⟨a,w⟩, s|j⟩ <;> simp [ans, c, W.index, m, d]
    split <;> ring
  rw [equality]
  rw [hm] at key
  convert key using 1
  unfold c
  ring

variable [Nonempty A]

/-- A normalized law on the disjoint union of all word labels. -/
theorem normalized {x : Vec I} (hx : Law x) (hs : M.Safe x) :
    HasSum (M.register x) 1 := by
  have t := OC22.tree_normalized (fun w i => M.rows w i x)
    (M.row_positive hx hs) (M.rows_sum hx)
  simpa only [show M.register x =
      (fun p => (1/4) * rate A ^ p.1.length * M.rows p.1 p.2 x) from
      funext (M.entry x), rate] using t

/-- Explicit countable witness. The action on a register is deterministic
prefix deletion, with every unmatched label going to the sink. -/
def build (h : M.Safe M.r) : M.RegisterModel where
  R := M.register
  init := ⟨M.positive M.start h, M.normalized M.start h⟩
  base i := ⟨M.positive (M.seed_law i) (M.seed_safe i),
    M.normalized (M.seed_law i) (M.seed_safe i)⟩
  outputs a i := by
    have h1 := M.prob a _ (M.seed_law i)
    have h2 := M.safe_next (M.seed_safe i) a
    exact ⟨M.positive h1 h2, M.normalized h1 h2⟩
  letter a i := M.strip a (M.seed i)
  decoder i := M.decode_all (M.seed i)
  index i x := M.index x i

theorem register_iff : Nonempty M.RegisterModel ↔ M.Safe M.r :=
  ⟨fun ⟨w⟩ => M.safety_of_model w, fun h => ⟨M.build h⟩⟩

/-- Exact equivalence between the ordered linear obstruction, the
countable register realization and the strict cutpoint condition. -/
theorem shadow_iff :
    (∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E), Nonempty (M.Shadow E)) ↔ M.Safe M.r := by
  constructor
  · rintro ⟨E, ag, m, W⟩
    exact W.some.safe
  · intro hs
    exact ⟨Tape A I → ℝ, inferInstance, inferInstance, ⟨M.extract (M.build hs)⟩⟩

end OC22.Machine

#print axioms OC22.Machine.register_iff
#print axioms OC22.Machine.shadow_iff
#print axioms OC22.Machine.readout
#print axioms OC22.Machine.decode_all
#print axioms OC22.Machine.normalized
#print axioms OC22.Machine.ans_sum
#print axioms OC22.Machine.ans_nonnegative

