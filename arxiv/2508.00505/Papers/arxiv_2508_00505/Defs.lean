module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Erika Ábrahám, "A Variant
   of Non-uniform Cylindrical Algebraic Decomposition for Real Quantifier Elimination",
   arXiv:2508.00505, https://arxiv.org/abs/2508.00505. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Geometry.RealAlgebraic.SignInvariant

/-!
# Definitions for Complete Non-uniform Cylindrical Algebraic Decomposition

This module formalizes the core definitions of Nalbach and Ábrahám (*A Variant of Non-uniform
Cylindrical Algebraic Decomposition for Real Quantifier Elimination*, `arXiv:2508.00505`),
Sections 2–4:

## Main definitions

* Prefix projections `projPrefix`, `projSet`, and cylinder/section/sector constructions
  `cylinderSet`, `sectionOver`, `sectorOver`, `intervalOver` (Section 2, `main.tex:399-400`).
* Rational polynomials in ordered variables `x₁ ≺ ⋯ ≺ xₙ`: evaluation `evalQ`, polynomial level
  `polyLevel`, univariate specialization `specializeLast`, real root set `realRoots`,
  sign-invariance `SignInvariantPoly` (reusing `TauCeti.SignInvariant`), and inclusion-maximal
  `P`-sign-invariant cell `maxSignInvariantCell` `C(P, s)` (`main.tex:403-410, 583`).
* Real-algebraic constraints `Constraint`, quantifier-free formulas `QFFormula`, prenex normal form
  formulas `PrenexFormula`, partial substitution `partialEval`, and implicants `IsImplicant`
  (Definition 2.1, `main.tex:412-428`).
* Cells, decompositions, rational-semialgebraic sets `IsQSemialgebraic`, cylindrical
  decompositions, CADs, and CAlCs (Definitions 2.2–2.3, `main.tex:441-505`), including both the
  literal subset wording `IsMinimalCoveringLiteral` and the intended proper-subset repair
  `IsMinimalCovering`.
* Local cylindricity `IsLocallyCylindrical` and `IsLocallyCylindricalAbove` (Definition 2.4,
  `main.tex:516-519`).
* Indexed root expressions `IndexedRootExpr`, symbolic intervals `SymbolicInterval`, and symbolic
  boxes `SymbolicBox` (Definition 2.5, `main.tex:523-529`).
* Non-uniform cylindrical algebraic decompositions `IsNuCAD`, NuCAD over a base projection
  `IsNuCADOver`, and the recursive NuCAD data structure `NuCADNode` / `NuCADTree` with its cell
  and truth-set semantics (Definitions 3.1, 3.2, and 4.1, `main.tex:632-655, 970-972`).
-/

public section

open Set Polynomial

namespace Papers.arxiv_2508_00505

/-! ### Coordinates, projections, and cylinder constructions -/

/-- Prefix projection `s_{[i]} = (s₁, …, sᵢ)` keeping the first `i` coordinates of `s ∈ ℝʲ`. -/
@[expose]
def projPrefix {j : ℕ} (i : ℕ) (h : i ≤ j) (s : Fin j → ℝ) : Fin i → ℝ :=
  fun k ↦ s (Fin.castLE h k)

/-- Projection of a set `R ⊆ ℝʲ` onto the first `i` coordinates (`R_{[i]}`). -/
@[expose]
def projSet {j : ℕ} (i : ℕ) (h : i ≤ j) (R : Set (Fin j → ℝ)) : Set (Fin i → ℝ) :=
  projPrefix i h '' R

/-- The cylinder `R × ℝ` over `R ⊆ ℝⁱ` embedded in `ℝⁱ⁺¹` with the new coordinate last. -/
@[expose]
def cylinderSet {i : ℕ} (R : Set (Fin i → ℝ)) : Set (Fin (i + 1) → ℝ) :=
  Fin.init ⁻¹' R

/-- The section `R × [f, f]` over `R ⊆ ℝⁱ`, i.e., the graph of `f : R → ℝ` in `ℝⁱ⁺¹`. -/
@[expose]
def sectionOver {i : ℕ} (R : Set (Fin i → ℝ)) (f : R → ℝ) : Set (Fin (i + 1) → ℝ) :=
  {y | ∃ h : Fin.init y ∈ R, y (Fin.last i) = f ⟨Fin.init y, h⟩}

/-- An open sector over `R ⊆ ℝⁱ`, allowing optional lower bound `lo` (`-∞` if `none`) and optional
upper bound `hi` (`+∞` if `none`). -/
@[expose]
def sectorOver {i : ℕ} (R : Set (Fin i → ℝ))
    (lo hi : Option (R → ℝ)) : Set (Fin (i + 1) → ℝ) :=
  {y | ∃ h : Fin.init y ∈ R,
    (∀ f, lo = some f → f ⟨Fin.init y, h⟩ < y (Fin.last i)) ∧
    (∀ g, hi = some g → y (Fin.last i) < g ⟨Fin.init y, h⟩)}

/-- A bounded open sector `R × (f, g)` over `R ⊆ ℝⁱ` (Section 2, `main.tex:400, 450`). -/
@[expose]
def boundedSectorOver {i : ℕ} (R : Set (Fin i → ℝ)) (f g : R → ℝ) : Set (Fin (i + 1) → ℝ) :=
  sectorOver R (some f) (some g)

/-- A generalized interval bundle over `R ⊆ ℝⁱ`, supporting open, closed, half-open, and
unbounded bounds (`R × (f, g)`, `R × [f, g]`, `R × (f, g]`, `R × [f, g)`, `main.tex:400`). -/
@[expose]
def intervalOver {i : ℕ} (R : Set (Fin i → ℝ))
    (lo : Option ((R → ℝ) × Bool)) (hi : Option ((R → ℝ) × Bool)) : Set (Fin (i + 1) → ℝ) :=
  {y | ∃ h : Fin.init y ∈ R,
    (∀ p, lo = some p →
      if p.2 then p.1 ⟨Fin.init y, h⟩ ≤ y (Fin.last i)
      else p.1 ⟨Fin.init y, h⟩ < y (Fin.last i)) ∧
    (∀ q, hi = some q →
      if q.2 then y (Fin.last i) ≤ q.1 ⟨Fin.init y, h⟩
      else y (Fin.last i) < q.1 ⟨Fin.init y, h⟩)}

/-- A point `y` lies in `cylinderSet R` iff its prefix `Fin.init y` lies in `R`. -/
@[simp]
theorem mem_cylinderSet {i : ℕ} {R : Set (Fin i → ℝ)} {y : Fin (i + 1) → ℝ} :
    y ∈ cylinderSet R ↔ Fin.init y ∈ R :=
  Iff.rfl

/-- `projPrefix` at `i = j` is the identity function. -/
@[simp]
theorem projPrefix_self {j : ℕ} (s : Fin j → ℝ) : projPrefix j le_rfl s = s := by
  ext k
  rfl

/-- `projPrefix` from `i + 1` to `i` equals `Fin.init`. -/
theorem projPrefix_eq_init {i : ℕ} (s : Fin (i + 1) → ℝ) :
    projPrefix i (Nat.le_succ i) s = Fin.init s := by
  ext k
  rfl

/-- `projSet` at `i = j` is the set itself. -/
@[simp]
theorem projSet_self {j : ℕ} (R : Set (Fin j → ℝ)) : projSet j le_rfl R = R := by
  simp [projSet]

/-- `projPrefix` is continuous. -/
@[fun_prop]
theorem continuous_projPrefix {i j : ℕ} (h : i ≤ j) : Continuous (projPrefix i h) :=
  continuous_pi fun k ↦ continuous_apply (Fin.castLE h k)

/-- `projPrefix` composes transitively. -/
theorem projPrefix_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (s : Fin k → ℝ) :
    projPrefix i hij (projPrefix j hjk s) = projPrefix i (hij.trans hjk) s :=
  rfl

/-- `projSet` composes transitively. -/
theorem projSet_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (R : Set (Fin k → ℝ)) :
    projSet i hij (projSet j hjk R) = projSet i (hij.trans hjk) R := by
  ext x
  simp only [projSet, mem_image, exists_exists_and_eq_and]
  rfl

/-- Prefix projection of `Fin.snoc s r` back to `i` recovers `s`. -/
@[simp]
theorem projPrefix_snoc {i : ℕ} (s : Fin i → ℝ) (r : ℝ) :
    projPrefix i (Nat.le_succ i) (Fin.snoc s r) = s := by
  rw [projPrefix_eq_init, Fin.init_snoc]

/-! ### Polynomials in ordered variables `x₁ ≺ ⋯ ≺ xₙ` -/

/-- Evaluate a rational polynomial `p ∈ ℚ[x₁, …, xₙ]` at a real point `s ∈ ℝⁿ`. -/
@[expose]
noncomputable def evalQ {n : ℕ} (s : Fin n → ℝ) (p : MvPolynomial (Fin n) ℚ) : ℝ :=
  MvPolynomial.eval₂ (Rat.castHom ℝ) s p

/-- Embed a rational polynomial in `ℚ[x₁, …, xᵢ]` into `ℚ[x₁, …, xⱼ]` for `i ≤ j`. -/
@[expose]
noncomputable def embedPoly {i j : ℕ} (h : i ≤ j) (p : MvPolynomial (Fin i) ℚ) :
    MvPolynomial (Fin j) ℚ :=
  MvPolynomial.rename (Fin.castLE h) p

/-- Embed a rational polynomial in `ℚ[x₁, …, xᵢ]` into `ℚ[x₁, …, xᵢ₊₁]`. -/
@[expose]
noncomputable def liftPoly {i : ℕ} (p : MvPolynomial (Fin i) ℚ) :
    MvPolynomial (Fin (i + 1)) ℚ :=
  MvPolynomial.rename Fin.castSucc p

/-- The level of a polynomial `p ∈ ℚ[x₁, …, xₙ]`: `0` if `p` is constant, otherwise the largest
1-based index of a variable occurring in `p` (`main.tex:403`). -/
noncomputable def polyLevel {n : ℕ} (p : MvPolynomial (Fin n) ℚ) : ℕ := by
  classical
  exact p.vars.sup (fun k : Fin n ↦ k.val + 1)

/-- View `p ∈ ℚ[x₁, …, xᵢ₊₁]` as a univariate polynomial in the top variable `xᵢ₊₁` over
`ℚ[x₁, …, xᵢ]` using `MvPolynomial.finSuccEquiv'`. -/
@[expose]
noncomputable def toLastPoly {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℚ) :
    (MvPolynomial (Fin i) ℚ)[X] :=
  MvPolynomial.finSuccEquiv' ℚ (Fin.last i) p

/-- Specialize the first `i` variables of `p ∈ ℚ[x₁, …, xᵢ₊₁]` to `s ∈ ℝⁱ`, yielding a univariate
real polynomial `p(s) ∈ ℝ[X]` in the last variable `xᵢ₊₁` (`main.tex:407`). -/
@[expose]
noncomputable def specializeLast {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin (i + 1)) ℚ) :
    ℝ[X] :=
  (toLastPoly p).map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s)

/-- `p ∈ ℚ[x₁, …, xᵢ₊₁]` is nullified over `s ∈ ℝⁱ` iff `p(s)` is the zero polynomial
(`main.tex:409`). -/
def IsNullifiedOver {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin (i + 1)) ℚ) : Prop :=
  specializeLast s p = 0

/-- The finite set of distinct real roots of a univariate real polynomial `q ∈ ℝ[X]`
(`main.tex:405`). Note that the zero polynomial has empty root finset. -/
noncomputable def realRoots (q : ℝ[X]) : Finset ℝ := by
  classical
  exact q.roots.toFinset

/-- The distinct real roots of `q ∈ ℝ[X]` sorted in strictly increasing order. -/
noncomputable def sortedRealRoots (q : ℝ[X]) : List ℝ :=
  (realRoots q).sort (· ≤ ·)

/-- A rational polynomial `p ∈ ℚ[x₁, …, xᵢ]` is sign-invariant on `R ⊆ ℝⁱ`, defined via
`TauCeti.SignInvariant` (`main.tex:408`). -/
@[expose]
def SignInvariantPoly {i : ℕ} (p : MvPolynomial (Fin i) ℚ) (R : Set (Fin i → ℝ)) : Prop :=
  TauCeti.SignInvariant (fun s ↦ evalQ s p) R

/-- The set of points in `ℝⁱ` where every polynomial `p ∈ P` has the same sign as at `s`. -/
@[expose]
def signEqSet {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) : Set (Fin i → ℝ) :=
  {x | ∀ p ∈ P, SignType.sign (evalQ x p) = SignType.sign (evalQ s p)}

/-- The inclusion-maximal `P`-sign-invariant cell `C(P, s) ⊆ ℝⁱ` containing `s`
(`main.tex:583`), realized as the connected component of `s` in `signEqSet P s`. -/
@[expose]
noncomputable def maxSignInvariantCell {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ))
    (s : Fin i → ℝ) : Set (Fin i → ℝ) :=
  connectedComponentIn (signEqSet P s) s

/-- Evaluating `specializeLast s p` at `r` equals evaluating `p` at `Fin.snoc s r`. -/
theorem eval_specializeLast {i : ℕ} (s : Fin i → ℝ) (r : ℝ)
    (p : MvPolynomial (Fin (i + 1)) ℚ) :
    (specializeLast s p).eval r = evalQ (Fin.snoc s r) p := by
  unfold specializeLast toLastPoly evalQ
  rw [MvPolynomial.polynomial_eval_map_finSuccEquiv', Fin.insertNth_last]
  rfl

/-- Evaluating an embedded polynomial `embedPoly h p` at `s` equals evaluating `p` at
`projPrefix i h s`. -/
theorem evalQ_embedPoly {i j : ℕ} (h : i ≤ j) (s : Fin j → ℝ) (p : MvPolynomial (Fin i) ℚ) :
    evalQ s (embedPoly h p) = evalQ (projPrefix i h s) p := by
  unfold evalQ embedPoly projPrefix
  rw [MvPolynomial.eval₂_rename]
  rfl

/-- Evaluating a lifted polynomial `liftPoly p` at `y` equals evaluating `p` at `Fin.init y`. -/
theorem evalQ_liftPoly {i : ℕ} (y : Fin (i + 1) → ℝ) (p : MvPolynomial (Fin i) ℚ) :
    evalQ y (liftPoly p) = evalQ (Fin.init y) p := by
  unfold evalQ liftPoly
  rw [MvPolynomial.eval₂_rename]
  rfl

/-- `polyLevel p ≤ j` iff every variable occurring in `p` has index strictly below `j`. -/
theorem polyLevel_le_iff {n : ℕ} {p : MvPolynomial (Fin n) ℚ} {j : ℕ} :
    polyLevel p ≤ j ↔ ∀ k ∈ p.vars, k.val < j := by
  classical
  simp only [polyLevel, Finset.sup_le_iff]
  exact ⟨fun h k hk ↦ Nat.lt_of_succ_le (h k hk), fun h k hk ↦ Nat.succ_le_of_lt (h k hk)⟩

/-- For `p ∈ ℚ[x₁, …, xₖ₊₁]`, `polyLevel p = k + 1` iff `Fin.last k` occurs in `p.vars`. -/
theorem polyLevel_eq_succ_iff {k : ℕ} {p : MvPolynomial (Fin (k + 1)) ℚ} :
    polyLevel p = k + 1 ↔ Fin.last k ∈ p.vars := by
  classical
  have hle : polyLevel p ≤ k + 1 := polyLevel_le_iff.2 fun i _ ↦ i.isLt
  constructor
  · intro heq
    by_contra hnot
    have hlt : polyLevel p ≤ k := polyLevel_le_iff.2 fun i hi ↦ by
      have hne : i ≠ Fin.last k := fun h ↦ hnot (h ▸ hi)
      have := i.isLt
      have : i.val ≠ k := fun hv ↦ hne (Fin.ext hv)
      omega
    omega
  · intro hmem
    refine le_antisymm hle ?_
    have := Finset.le_sup (f := fun i : Fin (k + 1) ↦ i.val + 1) hmem
    simpa [polyLevel] using this

/-- If `evalQ` is evaluated at two points agreeing on variables `< j` and `polyLevel p ≤ j`, the
evaluations agree. -/
theorem evalQ_eq_of_polyLevel_le {n j : ℕ} {p : MvPolynomial (Fin n) ℚ} (hp : polyLevel p ≤ j)
    {s t : Fin n → ℝ} (hst : ∀ k : Fin n, k.val < j → s k = t k) :
    evalQ s p = evalQ t p := by
  unfold evalQ
  refine MvPolynomial.eval₂_congr (Rat.castHom ℝ) s t fun {k c} hkc hc ↦ ?_
  have hk : k ∈ p.vars := by
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
    exact ⟨c, hc, hkc⟩
  exact hst k (polyLevel_le_iff.1 hp k hk)

/-! ### Constraints, formulas, prenex normal form, and implicants (Definition 2.1) -/

/-- Comparison operators for polynomial constraints `p ~ 0` (`main.tex:412`). -/
inductive RelOp : Type
  | eq
  | le
  | ge
  | ne
  | lt
  | gt
  deriving DecidableEq, Repr

/-- Semantics of a comparison operator against `0`. -/
@[expose]
def RelOp.eval : RelOp → ℝ → Prop
  | .eq, r => r = 0
  | .le, r => r ≤ 0
  | .ge, r => r ≥ 0
  | .ne, r => r ≠ 0
  | .lt, r => r < 0
  | .gt, r => r > 0

/-- A polynomial constraint `p ~ 0` with `p ∈ ℚ[x₁, …, xₙ]` (`main.tex:412`). -/
@[ext]
structure Constraint (n : ℕ) where
  /-- The rational polynomial on the left-hand side of `p ~ 0`. -/
  poly : MvPolynomial (Fin n) ℚ
  /-- The comparison relation against `0`. -/
  op : RelOp

/-- Evaluate a polynomial constraint `p ~ 0` at `s ∈ ℝⁿ`. -/
@[expose]
def Constraint.eval {n : ℕ} (c : Constraint n) (s : Fin n → ℝ) : Prop :=
  c.op.eval (evalQ s c.poly)

/-- Lift a constraint from `i` variables to `j` variables (`i ≤ j`). -/
@[expose]
noncomputable def Constraint.embed {i j : ℕ} (h : i ≤ j) (c : Constraint i) : Constraint j :=
  ⟨embedPoly h c.poly, c.op⟩

/-- Quantifier-free real-algebraic formulas over `ℚ[x₁, …, xₙ]` (`main.tex:414`). -/
inductive QFFormula (n : ℕ) : Type
  | tt
  | ff
  | atom (c : Constraint n)
  | not (φ : QFFormula n)
  | and (φ ψ : QFFormula n)
  | or (φ ψ : QFFormula n)

/-- Evaluate a quantifier-free formula at `s ∈ ℝⁿ`. -/
@[expose]
def QFFormula.eval {n : ℕ} : QFFormula n → (Fin n → ℝ) → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .atom c, s => c.eval s
  | .not φ, s => ¬ φ.eval s
  | .and φ ψ, s => φ.eval s ∧ ψ.eval s
  | .or φ ψ, s => φ.eval s ∨ ψ.eval s

/-- The solution set `{s ∈ ℝⁿ | φ(s)}` of a quantifier-free formula `φ` (`main.tex:446`). -/
@[expose]
def QFFormula.solutionSet {n : ℕ} (φ : QFFormula n) : Set (Fin n → ℝ) :=
  {s | φ.eval s}

/-- The finite set of atomic constraints occurring in a quantifier-free formula. -/
noncomputable def QFFormula.constraints {n : ℕ} : QFFormula n → Finset (Constraint n) := by
  classical
  intro φ
  match φ with
  | .tt => exact ∅
  | .ff => exact ∅
  | .atom c => exact {c}
  | .not φ => exact φ.constraints
  | .and φ ψ => exact φ.constraints ∪ ψ.constraints
  | .or φ ψ => exact φ.constraints ∪ ψ.constraints

/-- The finite set of polynomials occurring in a quantifier-free formula. -/
noncomputable def QFFormula.polys {n : ℕ} (φ : QFFormula n) : Finset (MvPolynomial (Fin n) ℚ) := by
  classical
  exact φ.constraints.image Constraint.poly

/-- Lift a quantifier-free formula from `i` variables to `j` variables (`i ≤ j`). -/
@[expose]
noncomputable def QFFormula.embed {i j : ℕ} (h : i ≤ j) : QFFormula i → QFFormula j
  | .tt => .tt
  | .ff => .ff
  | .atom c => .atom (c.embed h)
  | .not φ => .not (φ.embed h)
  | .and φ ψ => .and (φ.embed h) (ψ.embed h)
  | .or φ ψ => .or (φ.embed h) (ψ.embed h)

/-- Extend `s ∈ ℝʲ` to `ℝⁿ` (`j ≤ n`) by padding remaining coordinates with `0`. -/
@[expose]
def padZero {j n : ℕ} (s : Fin j → ℝ) : Fin n → ℝ :=
  fun k ↦ if hk : k.val < j then s ⟨k.val, hk⟩ else 0

/-- Partial substitution `φ[s]` replacing each constraint `p ~ 0` with `polyLevel p ≤ j` by its
Boolean value at `s ∈ ℝʲ`, leaving higher-level constraints untouched (`main.tex:410, 414`). -/
noncomputable def QFFormula.partialEval {j n : ℕ} (s : Fin j → ℝ) :
    QFFormula n → QFFormula n := by
  classical
  intro φ
  match φ with
  | .tt => exact .tt
  | .ff => exact .ff
  | .atom c =>
    exact if polyLevel c.poly ≤ j then
      if c.eval (padZero s) then .tt else .ff
    else .atom c
  | .not φ => exact .not (φ.partialEval s)
  | .and φ ψ => exact .and (φ.partialEval s) (ψ.partialEval s)
  | .or φ ψ => exact .or (φ.partialEval s) (ψ.partialEval s)

/-- Quantifier kind (`∃` or `∀`). -/
inductive Quantifier : Type
  | existsQ
  | forallQ
  deriving DecidableEq, Repr

/-- A real-algebraic formula in prenex normal form `Q_{k+1} x_{k+1} ⋯ Qₙ xₙ. φ̄` with `k` free
variables (`main.tex:416`). -/
inductive PrenexFormula : ℕ → Type
  | qf {n : ℕ} (matrix : QFFormula n) : PrenexFormula n
  | quant {k : ℕ} (q : Quantifier) (body : PrenexFormula (k + 1)) : PrenexFormula k

/-- The total number of variables (free plus quantified) of a prenex formula. -/
@[expose]
def PrenexFormula.totalVars : {k : ℕ} → PrenexFormula k → ℕ
  | n, .qf _ => n
  | _, .quant _ body => body.totalVars

/-- The number of free variables is at most the total number of variables. -/
theorem PrenexFormula.le_totalVars : {k : ℕ} → (φ : PrenexFormula k) → k ≤ φ.totalVars
  | _, .qf _ => le_rfl
  | _, .quant _ body => Nat.le_of_succ_le body.le_totalVars

/-- The quantifier-free matrix of a prenex formula. -/
@[expose]
def PrenexFormula.matrix : {k : ℕ} → (φ : PrenexFormula k) → QFFormula φ.totalVars
  | _, .qf m => m
  | _, .quant _ body => body.matrix

/-- The number of quantifiers in the prefix of a prenex formula. -/
@[expose]
def PrenexFormula.quantDepth : {k : ℕ} → PrenexFormula k → ℕ
  | _, .qf _ => 0
  | _, .quant _ body => body.quantDepth + 1

/-- Semantics of a prenex formula at an assignment `s ∈ ℝᵏ` to its `k` free variables. -/
@[expose]
def PrenexFormula.eval : {k : ℕ} → PrenexFormula k → (Fin k → ℝ) → Prop
  | _, .qf m, s => m.eval s
  | _, .quant .existsQ body, s => ∃ r : ℝ, body.eval (Fin.snoc s r)
  | _, .quant .forallQ body, s => ∀ r : ℝ, body.eval (Fin.snoc s r)

/-- Partial substitution `φ[s]` for a prenex formula, replacing constraints of level `≤ j` in the
matrix by their truth values at `s ∈ ℝʲ` (`main.tex:414`). -/
noncomputable def PrenexFormula.partialEval {j : ℕ} (s : Fin j → ℝ) :
    {k : ℕ} → PrenexFormula k → PrenexFormula k
  | _, .qf m => .qf (m.partialEval s)
  | _, .quant q body => .quant q (body.partialEval s)

/-- A prenex formula is valid (`φ ≡ true`) iff it holds for every assignment to its free
variables. -/
@[expose]
def PrenexFormula.IsValid {k : ℕ} (φ : PrenexFormula k) : Prop :=
  ∀ s : Fin k → ℝ, φ.eval s

/-- A prenex formula is unsatisfiable (`φ ≡ false`) iff it fails for every assignment to its free
variables. -/
@[expose]
def PrenexFormula.IsUnsat {k : ℕ} (φ : PrenexFormula k) : Prop :=
  ∀ s : Fin k → ℝ, ¬ φ.eval s

/-- A formula `φ` is truth-invariant on `R ⊆ ℝᵏ` if `φ(s') ↔ φ(s'')` for all `s', s'' ∈ R`
(`main.tex:415`). -/
@[expose]
def TruthInvariant {k : ℕ} (φ : PrenexFormula k) (R : Set (Fin k → ℝ)) : Prop :=
  ∀ s' ∈ R, ∀ s'' ∈ R, (φ.eval s' ↔ φ.eval s'')

/-- Quantifier block wrapping `m` identical quantifiers `q` around a prenex formula. -/
@[expose]
def PrenexFormula.addQuantBlock (q : Quantifier) :
    {k : ℕ} → (m : ℕ) → PrenexFormula (k + m) → PrenexFormula k
  | _, 0, ψ => ψ
  | k, m + 1, ψ => .quant q (addQuantBlock q m (by
      have h : k + 1 + m = k + (m + 1) := by omega
      exact h ▸ ψ))

/-- **Definition 2.1 (Implicant)** (`main.tex:422-428`).
For `j ≤ k`, `s ∈ ℝʲ`, and a formula `φ` with `k` free variables, a quantifier-free formula
`ψ` over `x₁, …, xⱼ` is an *implicant of `φ` with respect to `s`* if every constraint of `ψ`
(embedded into `φ.totalVars`) occurs in `φ.matrix` (hence has level `≤ j`), `ψ(s)` holds, and
either `ψ ⇒ φ` or `ψ ⇒ ¬φ`. -/
def IsImplicant {j k : ℕ} (h : j ≤ k) (s : Fin j → ℝ) (φ : PrenexFormula k)
    (ψ : QFFormula j) : Prop :=
  (∀ c ∈ ψ.constraints, c.embed (h.trans φ.le_totalVars) ∈ φ.matrix.constraints) ∧
  ψ.eval s ∧
  ((∀ x : Fin k → ℝ, ψ.eval (projPrefix j h x) → φ.eval x) ∨
   (∀ x : Fin k → ℝ, ψ.eval (projPrefix j h x) → ¬ φ.eval x))

/-! ### Cells, decompositions, CAD, CAlC, and local cylindricity (Definitions 2.2–2.4) -/

/-- An `i`-dimensional cell is a nonempty connected subset of `ℝⁱ`
(Definition 2.2, `main.tex:444`). -/
@[expose]
def IsCell {i : ℕ} (R : Set (Fin i → ℝ)) : Prop :=
  IsConnected R

/-- A subset of `ℝⁱ` is rational-semialgebraic if it is the solution set of a quantifier-free
formula over `ℚ[x₁, …, xᵢ]` (Definition 2.2, `main.tex:446`). -/
def IsQSemialgebraic {i : ℕ} (R : Set (Fin i → ℝ)) : Prop :=
  ∃ φ : QFFormula i, φ.solutionSet = R

/-- A decomposition of `R ⊆ ℝⁱ` is a finite set `D` of pairwise disjoint `i`-dimensional cells
whose union is `R` (Definition 2.2, `main.tex:445`, generalized to a subset `R` for
Definition 3.1). -/
def IsDecompositionOf {i : ℕ} (R : Set (Fin i → ℝ)) (D : Set (Set (Fin i → ℝ))) : Prop :=
  D.Finite ∧ (∀ C ∈ D, IsCell C) ∧ D.PairwiseDisjoint id ∧ ⋃₀ D = R

/-- A decomposition of `ℝⁱ` (Definition 2.2, `main.tex:445`). -/
@[expose]
def IsDecomposition {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsDecompositionOf Set.univ D

/-- A cylindrical decomposition of `R ⊆ ℝⁱ`: a decomposition of `R` whose levelwise projections
`{C_{[k]} | C ∈ D}` form decompositions of `R_{[k]}` down to level `1` (Definition 2.2,
`main.tex:447`, extended to subsets `R` as used in Definition 3.1). -/
def IsCylindricalOver : {i : ℕ} → Set (Fin i → ℝ) → Set (Set (Fin i → ℝ)) → Prop
  | 0, R, D => IsDecompositionOf R D
  | 1, R, D => IsDecompositionOf R D
  | _ + 2, R, D =>
      IsDecompositionOf R D ∧ IsCylindricalOver (Fin.init '' R) (Set.image Fin.init '' D)

/-- A cylindrical decomposition of `ℝⁱ` (Definition 2.2, `main.tex:447`). -/
@[expose]
def IsCylindrical {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsCylindricalOver Set.univ D

/-- **Definition 2.2 (Cylindrical Algebraic Decomposition)** (`main.tex:441-452`): a cylindrical
decomposition of `ℝⁱ` whose cells are semialgebraic. -/
def IsPaperCAD {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsCylindrical D ∧ ∀ C ∈ D, IsQSemialgebraic C

/-- A decomposition `D` of `ℝⁿ` is sign-invariant for `P ⊆ ℚ[x₁, …, xₙ]` if every `p ∈ P` is
sign-invariant on every cell `C ∈ D` (Definition 2.2, `main.tex:449`). -/
def IsSignInvariantFor {n : ℕ} (D : Set (Set (Fin n → ℝ)))
    (P : Finset (MvPolynomial (Fin n) ℚ)) : Prop :=
  ∀ p ∈ P, ∀ C ∈ D, SignInvariantPoly p C

/-- A covering of `ℝⁱ` is a finite set of `i`-dimensional cells whose union is `ℝⁱ`
(Definition 2.3, `main.tex:499`). -/
def IsCovering {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  D.Finite ∧ (∀ C ∈ D, IsCell C) ∧ ⋃₀ D = Set.univ

/-- Literal subset wording of minimality from `main.tex:500` ("there does not exist a covering
`D'ᵢ ⊆ Dᵢ` of `ℝⁱ`"), which is vacuously unsatisfiable because `Dᵢ ⊆ Dᵢ`; recorded here for the
formal counterexample in `Preliminaries.lean`. -/
def IsMinimalCoveringLiteral {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsCovering D ∧ ¬ ∃ D', D' ⊆ D ∧ IsCovering D'

/-- Repaired minimal covering (Definition 2.3, `main.tex:500`): a covering `D` of `ℝⁱ` with no
strict subcovering `D' ⊂ D`. -/
def IsMinimalCovering {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsCovering D ∧ ¬ ∃ D', D' ⊂ D ∧ IsCovering D'

/-- A cylindrical covering of `ℝⁱ` (Definition 2.3, `main.tex:501`). -/
def IsCylindricalCovering : {i : ℕ} → Set (Set (Fin i → ℝ)) → Prop
  | 0, D => IsCovering D
  | 1, D => IsCovering D
  | _ + 2, D =>
      IsCovering D ∧ IsMinimalCovering (Set.image Fin.init '' D) ∧
        IsCylindricalCovering (Set.image Fin.init '' D)

/-- **Definition 2.3 (Cylindrical Algebraic Covering, CAlC)** (`main.tex:496-505`). -/
def IsCAlC {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsCylindricalCovering D ∧ ∀ C ∈ D, IsQSemialgebraic C

/-- A CAlC (or decomposition) `D` of `ℝⁿ` is truth-invariant for `φ` if `φ` is truth-invariant on
every cell `C ∈ D` (`main.tex:503`). -/
def IsTruthInvariantFor {n : ℕ} (D : Set (Set (Fin n → ℝ))) (φ : PrenexFormula n) : Prop :=
  ∀ C ∈ D, TruthInvariant φ C

/-- A subset `R ⊆ ℝⁱ⁺¹` is a single section or (possibly unbounded) open sector over its
projection `Fin.init '' R` with continuous strictly ordered bounding function(s). -/
def IsSectionOrSector {i : ℕ} (R : Set (Fin (i + 1) → ℝ)) : Prop :=
  let B := Fin.init '' R
  (∃ f : B → ℝ, Continuous f ∧ R = sectionOver B f) ∨
  (∃ lo hi : Option (B → ℝ),
    (∀ f, lo = some f → Continuous f) ∧
    (∀ g, hi = some g → Continuous g) ∧
    (∀ f g, lo = some f → hi = some g → ∀ x, f x < g x) ∧
    R = sectorOver B lo hi)

/-- **Definition 2.4 (Local Cylindricity)** (`main.tex:516-519`): a set `R ⊆ ℝⁱ` is locally
cylindrical if `i ≤ 1`, or `i > 1` and `R` is a section or open sector over `R_{[i-1]}` which is
itself locally cylindrical. -/
def IsLocallyCylindrical : {i : ℕ} → Set (Fin i → ℝ) → Prop
  | 0, _ => True
  | 1, _ => True
  | _ + 2, R => IsSectionOrSector R ∧ IsLocallyCylindrical (Fin.init '' R)

/-- Local cylindricity above level `base`: for `base ≤ i`, every coordinate from `base + 1` up to
`i` is a section or open sector over its projection. When `base = 0` this coincides with
`IsLocallyCylindrical`. -/
def IsLocallyCylindricalAbove (base : ℕ) : {i : ℕ} → base ≤ i → Set (Fin i → ℝ) → Prop
  | i, h, R =>
      if hlt : base < i then
        match i, h, hlt, R with
        | _ + 1, _, hlt', R' =>
            IsSectionOrSector R' ∧
              IsLocallyCylindricalAbove base (Nat.lt_succ_iff.mp hlt') (Fin.init '' R')
      else
        True

/-! ### Indexed root expressions, symbolic intervals, and symbolic boxes (Definition 2.5) -/

/-- **Definition 2.5 (Indexed Root Expression)** (`main.tex:523-525`): an indexed root expression
of level `k + 1` consists of a polynomial `p ∈ ℚ[x₁, …, xₖ₊₁]` of level `k + 1` and a positive
root index `idx ≥ 1` (`j ∈ ℕ_{>0}`). -/
@[ext]
structure IndexedRootExpr (k : ℕ) where
  /-- Defining polynomial of level `k + 1`. -/
  poly : MvPolynomial (Fin (k + 1)) ℚ
  /-- The polynomial has level `k + 1` (depends on `xₖ₊₁`). -/
  level_eq : polyLevel poly = k + 1
  /-- 1-based root index `j ∈ ℕ_{>0}`. -/
  idx : ℕ
  /-- Positivity of the 1-based root index. -/
  idx_pos : 0 < idx

/-- Evaluate an indexed root expression of level `k + 1` at `s ∈ ℝᵏ`: returns `some r` where `r`
is the `idx`-th smallest real root of `p(s)` if `p(s)` is non-nullified and has at least `idx`
distinct real roots, and `none` (`undef`) otherwise (`main.tex:524`). -/
noncomputable def IndexedRootExpr.eval {k : ℕ} (e : IndexedRootExpr k) (s : Fin k → ℝ) :
    Option ℝ :=
  (sortedRealRoots (specializeLast s e.poly))[e.idx - 1]?

/-- Lower bound of a symbolic interval of level `k + 1`: either `-∞` or a finite indexed root
expression together with a closedness flag (`true` for `[`, `false` for `(`). -/
inductive LowerBound (k : ℕ) : Type
  | negInf
  | finite (expr : IndexedRootExpr k) (closed : Bool)

/-- Upper bound of a symbolic interval of level `k + 1`: either `+∞` or a finite indexed root
expression together with a closedness flag (`true` for `]`, `false` for `)`). -/
inductive UpperBound (k : ℕ) : Type
  | posInf
  | finite (expr : IndexedRootExpr k) (closed : Bool)

/-- **Definition 2.5 (Symbolic Interval)** (`main.tex:526-527`): a symbolic interval of level
`k + 1`, representing `(l, u)`, `[l, u]`, `[l, u)`, or `(l, u]` with `l` an indexed root
expression or `-∞`, and `u` an indexed root expression or `+∞`. -/
@[ext]
structure SymbolicInterval (k : ℕ) where
  /-- Lower bound of the symbolic interval. -/
  lower : LowerBound k
  /-- Upper bound of the symbolic interval. -/
  upper : UpperBound k

/-- The full unbounded symbolic interval `(-∞, +∞)` of level `k + 1`. -/
@[expose]
def SymbolicInterval.univ (k : ℕ) : SymbolicInterval k :=
  ⟨.negInf, .posInf⟩

/-- A point (section) symbolic interval `[e, e]` of level `k + 1`. -/
@[expose]
def SymbolicInterval.sectionInterval {k : ℕ} (e : IndexedRootExpr k) : SymbolicInterval k :=
  ⟨.finite e true, .finite e true⟩

/-- Whether a symbolic interval has strictly open lower and upper bounds (a sector). -/
@[expose]
def SymbolicInterval.isOpenSector {k : ℕ} (I : SymbolicInterval k) : Bool :=
  let loOpen := match I.lower with
    | .negInf => true
    | .finite _ c => !c
  let hiOpen := match I.upper with
    | .posInf => true
    | .finite _ c => !c
  loOpen && hiOpen

/-- Whether a symbolic interval is a section `[e, e]`. -/
@[expose]
def SymbolicInterval.isSection {k : ℕ} (I : SymbolicInterval k) : Prop :=
  ∃ e : IndexedRootExpr k, I = SymbolicInterval.sectionInterval e

/-- The finite set of defining polynomials of a symbolic interval (`main.tex:526`). -/
noncomputable def SymbolicInterval.definingPolys {k : ℕ} (I : SymbolicInterval k) :
    Finset (MvPolynomial (Fin (k + 1)) ℚ) := by
  classical
  let loSet : Finset (MvPolynomial (Fin (k + 1)) ℚ) := match I.lower with
    | .negInf => ∅
    | .finite e _ => {e.poly}
  let hiSet : Finset (MvPolynomial (Fin (k + 1)) ℚ) := match I.upper with
    | .posInf => ∅
    | .finite e _ => {e.poly}
  exact loSet ∪ hiSet

/-- Check whether `r : ℝ` satisfies a lower bound at `s ∈ ℝᵏ`. -/
noncomputable def LowerBound.satisfies {k : ℕ} (lb : LowerBound k) (s : Fin k → ℝ) (r : ℝ) :
    Prop :=
  match lb with
  | .negInf => True
  | .finite e closed =>
      ∃ l : ℝ, e.eval s = some l ∧ (if closed then l ≤ r else l < r)

/-- Check whether `r : ℝ` satisfies an upper bound at `s ∈ ℝᵏ`. -/
noncomputable def UpperBound.satisfies {k : ℕ} (ub : UpperBound k) (s : Fin k → ℝ) (r : ℝ) :
    Prop :=
  match ub with
  | .posInf => True
  | .finite e closed =>
      ∃ u : ℝ, e.eval s = some u ∧ (if closed then r ≤ u else r < u)

/-- The 1D real fiber of a symbolic interval `I` over a base point `s ∈ ℝᵏ`. -/
noncomputable def SymbolicInterval.fiber {k : ℕ} (I : SymbolicInterval k) (s : Fin k → ℝ) :
    Set ℝ :=
  {r | I.lower.satisfies s r ∧ I.upper.satisfies s r}

/-- Extend a base set `B ⊆ ℝᵏ` by a symbolic interval `I` of level `k + 1` (`B × I`,
`main.tex:529`). -/
noncomputable def extSet {k : ℕ} (B : Set (Fin k → ℝ)) (I : SymbolicInterval k) :
    Set (Fin (k + 1) → ℝ) :=
  {y | Fin.init y ∈ B ∧ y (Fin.last k) ∈ I.fiber (Fin.init y)}

/-- A tuple of symbolic intervals `(I_{base+1}, …, I_{top})` from level `base + 1` through `top`. -/
inductive SymbolicBox (base : ℕ) : ℕ → Type
  | nil : SymbolicBox base base
  | snoc {k : ℕ} (init : SymbolicBox base k) (last : SymbolicInterval k) :
      SymbolicBox base (k + 1)

/-- The full unbounded symbolic box `((-∞, ∞), …, (-∞, ∞))` from `base + 1` to `top`. -/
@[expose]
def SymbolicBox.univ (base : ℕ) : (top : ℕ) → base ≤ top → SymbolicBox base top
  | top, h =>
      if hlt : base < top then
        match top, h, hlt with
        | k + 1, _, hlt' =>
            .snoc (SymbolicBox.univ base k (Nat.lt_succ_iff.mp hlt')) (SymbolicInterval.univ k)
      else
        have heq : base = top := le_antisymm h (Nat.le_of_not_lt hlt)
        heq ▸ .nil

/-- Semantics of a symbolic box over a base set `B ⊆ ℝ^{base}`:
`B × I_{base+1} × ⋯ × I_{top}` (`main.tex:529, 540, 808-809`). -/
noncomputable def SymbolicBox.boxSet {base : ℕ} (B : Set (Fin base → ℝ)) :
    {top : ℕ} → SymbolicBox base top → Set (Fin top → ℝ)
  | _, .nil => B
  | _, .snoc init last => extSet (init.boxSet B) last

/-- All defining polynomials occurring in a symbolic box, lifted to level `top`
(`main.tex:818-823`). -/
noncomputable def SymbolicBox.definingPolys {base : ℕ} :
    {top : ℕ} → SymbolicBox base top → Finset (MvPolynomial (Fin top) ℚ) := by
  classical
  intro top box
  match box with
  | .nil => exact ∅
  | .snoc init last => exact init.definingPolys.image liftPoly ∪ last.definingPolys

/-- The length `base ≤ top` witnessed by any `SymbolicBox base top`. -/
theorem SymbolicBox.le_top {base : ℕ} : {top : ℕ} → SymbolicBox base top → base ≤ top
  | _, .nil => le_rfl
  | _, .snoc init _ => Nat.le_succ_of_le init.le_top

/-! ### Non-uniform CAD and NuCAD data structure (Definitions 3.1, 3.2, and 4.1) -/

/-- **Definition 3.1 (Non-uniform CAD)** (`main.tex:632-635`): an algebraic decomposition `D` of
an algebraic cell `R ⊆ ℝⁱ` into locally cylindrical cells admitting a finite partition into blocks
whose block unions form a cylindrical decomposition of `R`, with each block either a singleton or
recursively a NuCAD of its union. -/
inductive IsNuCAD {i : ℕ} : Set (Fin i → ℝ) → Set (Set (Fin i → ℝ)) → Prop
  | single {R : Set (Fin i → ℝ)} :
      IsCell R → IsQSemialgebraic R → IsLocallyCylindrical R → IsNuCAD R {R}
  | refine {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))}
      (M : Set (Set (Fin i → ℝ)))
      (sub : Set (Fin i → ℝ) → Set (Set (Fin i → ℝ))) :
      IsCylindricalOver R M →
      (∀ C ∈ M, IsQSemialgebraic C ∧ IsLocallyCylindrical C) →
      (∀ C ∈ M, IsNuCAD C (sub C)) →
      D = ⋃ C ∈ M, sub C →
      IsNuCAD R D

/-- Variant of Definition 3.1 where cells are locally cylindrical *above* level `base` (used for
Algorithm 5 over an arbitrary connected semialgebraic base cell `C(P, s) ⊆ ℝ^{base}`). When
`base = 0`, this is equivalent to `IsNuCAD`. -/
inductive IsNuCADAbove (base : ℕ) {i : ℕ} (h : base ≤ i) :
    Set (Fin i → ℝ) → Set (Set (Fin i → ℝ)) → Prop
  | single {R : Set (Fin i → ℝ)} :
      IsCell R → IsQSemialgebraic R → IsLocallyCylindricalAbove base h R →
        IsNuCADAbove base h R {R}
  | refine {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))}
      (M : Set (Set (Fin i → ℝ)))
      (sub : Set (Fin i → ℝ) → Set (Set (Fin i → ℝ))) :
      IsCylindricalOver R M →
      (∀ C ∈ M, IsQSemialgebraic C ∧ IsLocallyCylindricalAbove base h C) →
      (∀ C ∈ M, IsNuCADAbove base h C (sub C)) →
      D = ⋃ C ∈ M, sub C →
      IsNuCADAbove base h R D

/-- **Definition 4.1 (NuCAD over a cell)** (`main.tex:970-972`): a NuCAD `D` of `R ⊆ ℝ^{i'}` such
that every cell `R' ∈ D` projects onto `R_{[i]}`. -/
def IsNuCADOver {i' : ℕ} (i : ℕ) (h : i ≤ i') (R : Set (Fin i' → ℝ))
    (D : Set (Set (Fin i' → ℝ))) : Prop :=
  IsNuCAD R D ∧ ∀ R' ∈ D, projSet i h R' = projSet i h R

/-- NuCAD above level `i` whose cells all project onto `R_{[i]}` (the exact invariant satisfied by
Algorithm 5 Version B over an arbitrary base `C(P, s)`). -/
def IsNuCADAboveOver {i' : ℕ} (i : ℕ) (h : i ≤ i') (R : Set (Fin i' → ℝ))
    (D : Set (Set (Fin i' → ℝ))) : Prop :=
  IsNuCADAbove i h R D ∧ ∀ R' ∈ D, projSet i h R' = projSet i h R

mutual
/-- **Definition 3.2 (NuCAD Data Structure)** (`main.tex:651-653`): recursive tree node at level
`lvl` (`base ≤ lvl ≤ top`) with respect to base level `base` and global level `top`.
A node is either a Boolean truth label (`leaf b`), a finite list of `(I_{lvl+1}, child)` branches
stepping from level `lvl` to `lvl + 1` (`branch`), or a refinement node resetting the level to
`base + 1` (`refine`). -/
inductive NuCADNode (base top : ℕ) : ℕ → Type
  | leaf {lvl : ℕ} (b : Bool) : NuCADNode base top lvl
  | branch {lvl : ℕ} (hlt : lvl < top)
      (children : NuCADBranches base top lvl) :
      NuCADNode base top lvl
  | refine (hlt : base < top)
      (children : NuCADBranches base top base) :
      NuCADNode base top top

/-- Finite list of `(symbolic interval, child node)` pairs at level `lvl` in a NuCAD data
structure (Definition 3.2, `main.tex:651-653`). -/
inductive NuCADBranches (base top : ℕ) : ℕ → Type
  | nil {lvl : ℕ} : NuCADBranches base top lvl
  | cons {lvl : ℕ} (interval : SymbolicInterval lvl) (child : NuCADNode base top (lvl + 1))
      (rest : NuCADBranches base top lvl) : NuCADBranches base top lvl
end

/-- A NuCAD tree over levels `base + 1, …, top` is a `NuCADNode base top base`. -/
abbrev NuCADTree (base top : ℕ) : Type :=
  NuCADNode base top base

mutual
/-- Denotation of a `NuCADNode` as a finite list of `(cell, truthLabel)` pairs in `ℝ^{top}`,
evaluated over base region `B ⊆ ℝ^{base}` and current accumulated region `S ⊆ ℝ^{lvl}`. -/
noncomputable def NuCADNode.denoteLabeledCells {base top : ℕ} (B : Set (Fin base → ℝ)) :
    {lvl : ℕ} → (h : lvl ≤ top) → Set (Fin lvl → ℝ) → NuCADNode base top lvl →
      List (Set (Fin top → ℝ) × Bool)
  | lvl, h, S, .leaf b => [(projPrefix lvl h ⁻¹' S, b)]
  | _, _, S, .branch hlt children =>
      NuCADBranches.denoteLabeledCells B hlt S children
  | _, _, S, .refine hlt children =>
      (NuCADBranches.denoteLabeledCells B hlt B children).map fun q ↦ (q.1 ∩ S, q.2)

/-- Denotation of a branch list `NuCADBranches` over base `B` and current region `S`. -/
noncomputable def NuCADBranches.denoteLabeledCells {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (hlt : lvl < top) (S : Set (Fin lvl → ℝ)) :
    NuCADBranches base top lvl → List (Set (Fin top → ℝ) × Bool)
  | .nil => []
  | .cons I child rest =>
      child.denoteLabeledCells B hlt (extSet S I) ++
        rest.denoteLabeledCells B hlt S
end

/-- The set of cells represented by a `NuCADNode` over base `B` and current region `S`. -/
noncomputable def NuCADNode.denoteCells {base top : ℕ} (B : Set (Fin base → ℝ))
    {lvl : ℕ} (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (t : NuCADNode base top lvl) :
    Set (Set (Fin top → ℝ)) :=
  {C | ∃ b : Bool, (C, b) ∈ t.denoteLabeledCells B h S}

/-- The union of all `true`-labeled leaf cells of a `NuCADNode`. -/
noncomputable def NuCADNode.trueSet {base top : ℕ} (B : Set (Fin base → ℝ))
    {lvl : ℕ} (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (t : NuCADNode base top lvl) :
    Set (Fin top → ℝ) :=
  ⋃₀ {C | (C, true) ∈ t.denoteLabeledCells B h S}

/-- The union of all `false`-labeled leaf cells of a `NuCADNode`. -/
noncomputable def NuCADNode.falseSet {base top : ℕ} (B : Set (Fin base → ℝ))
    {lvl : ℕ} (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (t : NuCADNode base top lvl) :
    Set (Fin top → ℝ) :=
  ⋃₀ {C | (C, false) ∈ t.denoteLabeledCells B h S}

/-- Every labeled cell in `t.denoteLabeledCells B h S` satisfies the truth-invariance label for
`φ`: `x ∈ C → (φ.eval x ↔ b = true)`. -/
def NuCADNode.RepresentsTruth {base top : ℕ} (B : Set (Fin base → ℝ))
    {lvl : ℕ} (h : lvl ≤ top) (S : Set (Fin lvl → ℝ))
    (t : NuCADNode base top lvl) (φ : PrenexFormula top) : Prop :=
  ∀ C b, (C, b) ∈ t.denoteLabeledCells B h S → ∀ x ∈ C, (φ.eval x ↔ b = true)

/-! ### Semantic API lemmas for encapsulated definitions -/

/-- `realRoots q` equals `q.roots.toFinset` under classical decidable equality. -/
theorem realRoots_eq_toFinset [DecidableEq ℝ] (q : ℝ[X]) :
    realRoots q = q.roots.toFinset := by
  unfold realRoots
  ext x
  simp

/-- The zero polynomial has no real roots in `realRoots`. -/
@[simp]
theorem realRoots_zero : realRoots (0 : ℝ[X]) = ∅ := by
  classical
  rw [realRoots_eq_toFinset]
  simp

/-- Membership in `realRoots q` means `q ≠ 0` and `q.IsRoot r`. -/
theorem mem_realRoots_iff {q : ℝ[X]} {r : ℝ} :
    r ∈ realRoots q ↔ q ≠ 0 ∧ q.IsRoot r := by
  classical
  rw [realRoots_eq_toFinset, Multiset.mem_toFinset, Polynomial.mem_roots']

/-- `sortedRealRoots q` is duplicate-free. -/
theorem sortedRealRoots_nodup (q : ℝ[X]) : (sortedRealRoots q).Nodup :=
  (realRoots q).sort_nodup (· ≤ ·)

/-- `sortedRealRoots q` is strictly increasing. -/
theorem sortedRealRoots_pairwise_lt (q : ℝ[X]) : (sortedRealRoots q).Pairwise (· < ·) := by
  have hnd := sortedRealRoots_nodup q
  have hle : (sortedRealRoots q).Pairwise (· ≤ ·) := (realRoots q).pairwise_sort (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij)
    ((List.nodup_iff_injective_getElem.1 hnd).ne
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (Fin.ne_of_val_ne hij.ne))

/-- Membership in `sortedRealRoots q` agrees with `realRoots q`. -/
theorem mem_sortedRealRoots_iff {q : ℝ[X]} {r : ℝ} :
    r ∈ sortedRealRoots q ↔ r ∈ realRoots q :=
  (realRoots q).mem_sort (· ≤ ·)

/-- Length of `sortedRealRoots q` equals `(realRoots q).card`. -/
@[simp]
theorem sortedRealRoots_length (q : ℝ[X]) :
    (sortedRealRoots q).length = (realRoots q).card :=
  (realRoots q).length_sort (· ≤ ·)

/-- Indexed root evaluation looks up `(e.idx - 1)` in `sortedRealRoots (specializeLast s e.poly)`.
-/
theorem indexedRootExpr_eval_eq {k : ℕ} (e : IndexedRootExpr k) (s : Fin k → ℝ) :
    e.eval s = (sortedRealRoots (specializeLast s e.poly))[e.idx - 1]? := by
  rfl

/-- Lower bound `-∞` is always satisfied. -/
@[simp]
theorem lowerBound_satisfies_negInf {k : ℕ} (s : Fin k → ℝ) (r : ℝ) :
    (LowerBound.negInf : LowerBound k).satisfies s r ↔ True := by
  rfl

/-- Characterization of a finite lower bound. -/
theorem lowerBound_satisfies_finite_iff {k : ℕ} (e : IndexedRootExpr k) (closed : Bool)
    (s : Fin k → ℝ) (r : ℝ) :
    (LowerBound.finite e closed).satisfies s r ↔
      ∃ l : ℝ, e.eval s = some l ∧ (if closed then l ≤ r else l < r) := by
  rfl

/-- Upper bound `+∞` is always satisfied. -/
@[simp]
theorem upperBound_satisfies_posInf {k : ℕ} (s : Fin k → ℝ) (r : ℝ) :
    (UpperBound.posInf : UpperBound k).satisfies s r ↔ True := by
  rfl

/-- Characterization of a finite upper bound. -/
theorem upperBound_satisfies_finite_iff {k : ℕ} (e : IndexedRootExpr k) (closed : Bool)
    (s : Fin k → ℝ) (r : ℝ) :
    (UpperBound.finite e closed).satisfies s r ↔
      ∃ u : ℝ, e.eval s = some u ∧ (if closed then r ≤ u else r < u) := by
  rfl

/-- Membership in `I.fiber s`. -/
theorem mem_fiber_iff {k : ℕ} (I : SymbolicInterval k) (s : Fin k → ℝ) (r : ℝ) :
    r ∈ I.fiber s ↔ I.lower.satisfies s r ∧ I.upper.satisfies s r := by
  rfl

/-- Membership in `extSet B I`. -/
theorem mem_extSet_iff {k : ℕ} (B : Set (Fin k → ℝ)) (I : SymbolicInterval k)
    (y : Fin (k + 1) → ℝ) :
    y ∈ extSet B I ↔ Fin.init y ∈ B ∧ y (Fin.last k) ∈ I.fiber (Fin.init y) := by
  rfl

/-- Empty symbolic box yields the base set `B`. -/
@[simp]
theorem SymbolicBox.boxSet_nil {base : ℕ} (B : Set (Fin base → ℝ)) :
    (SymbolicBox.nil : SymbolicBox base base).boxSet B = B := by
  rfl

/-- Appending a symbolic interval extends the box set via `extSet`. -/
@[simp]
theorem SymbolicBox.boxSet_snoc {base k : ℕ} (B : Set (Fin base → ℝ))
    (init : SymbolicBox base k) (last : SymbolicInterval k) :
    (init.snoc last).boxSet B = extSet (init.boxSet B) last := by
  rfl

/-- Defining polynomials of the empty symbolic box. -/
@[simp]
theorem SymbolicBox.definingPolys_nil {base : ℕ} :
    (SymbolicBox.nil : SymbolicBox base base).definingPolys = ∅ := by
  rfl

/-- Defining polynomials of `init.snoc last`. -/
theorem SymbolicBox.definingPolys_snoc {base k : ℕ}
    [DecidableEq (MvPolynomial (Fin (k + 1)) ℚ)]
    (init : SymbolicBox base k) (last : SymbolicInterval k) :
    (init.snoc last).definingPolys = init.definingPolys.image liftPoly ∪ last.definingPolys := by
  ext p
  conv_lhs => unfold SymbolicBox.definingPolys
  simp

/-- Defining polynomials of `SymbolicInterval.univ k`. -/
@[simp]
theorem SymbolicInterval.definingPolys_univ (k : ℕ) :
    (SymbolicInterval.univ k).definingPolys = ∅ := by
  unfold SymbolicInterval.definingPolys SymbolicInterval.univ
  ext p
  simp

/-- Membership in `I.definingPolys`. -/
theorem SymbolicInterval.mem_definingPolys_iff {k : ℕ} (I : SymbolicInterval k)
    (p : MvPolynomial (Fin (k + 1)) ℚ) :
    p ∈ I.definingPolys ↔
      (∃ e c, I.lower = .finite e c ∧ p = e.poly) ∨
      (∃ e c, I.upper = .finite e c ∧ p = e.poly) := by
  unfold SymbolicInterval.definingPolys
  rcases I with ⟨lo, hi⟩
  cases lo <;> cases hi <;> simp

/-- Characterization of `IsQSemialgebraic`. -/
theorem isQSemialgebraic_iff {i : ℕ} {R : Set (Fin i → ℝ)} :
    IsQSemialgebraic R ↔ ∃ φ : QFFormula i, φ.solutionSet = R := by
  rfl

/-- Characterization of `IsDecompositionOf`. -/
theorem isDecompositionOf_iff {i : ℕ} {R : Set (Fin i → ℝ)} {D : Set (Set (Fin i → ℝ))} :
    IsDecompositionOf R D ↔
      D.Finite ∧ (∀ C ∈ D, IsCell C) ∧ D.PairwiseDisjoint id ∧ ⋃₀ D = R := by
  rfl

/-- Characterization of `IsCovering`. -/
theorem isCovering_iff {i : ℕ} {D : Set (Set (Fin i → ℝ))} :
    IsCovering D ↔ D.Finite ∧ (∀ C ∈ D, IsCell C) ∧ ⋃₀ D = Set.univ := by
  rfl

/-- Characterization of `IsMinimalCoveringLiteral`. -/
theorem isMinimalCoveringLiteral_iff {i : ℕ} {D : Set (Set (Fin i → ℝ))} :
    IsMinimalCoveringLiteral D ↔ IsCovering D ∧ ¬ ∃ D', D' ⊆ D ∧ IsCovering D' := by
  rfl

/-- Characterization of `IsMinimalCovering`. -/
theorem isMinimalCovering_iff {i : ℕ} {D : Set (Set (Fin i → ℝ))} :
    IsMinimalCovering D ↔ IsCovering D ∧ ¬ ∃ D', D' ⊂ D ∧ IsCovering D' := by
  rfl

/-- Characterization of `IsCAlC`. -/
theorem isCAlC_iff {i : ℕ} {D : Set (Set (Fin i → ℝ))} :
    IsCAlC D ↔ IsCylindricalCovering D ∧ ∀ C ∈ D, IsQSemialgebraic C := by
  rfl

/-- Characterization of `IsImplicant`. -/
theorem isImplicant_iff {j k : ℕ} {h : j ≤ k} {s : Fin j → ℝ} {φ : PrenexFormula k}
    {ψ : QFFormula j} :
    IsImplicant h s φ ψ ↔
      (∀ c ∈ ψ.constraints, c.embed (h.trans φ.le_totalVars) ∈ φ.matrix.constraints) ∧
      ψ.eval s ∧
      ((∀ x : Fin k → ℝ, ψ.eval (projPrefix j h x) → φ.eval x) ∨
       (∀ x : Fin k → ℝ, ψ.eval (projPrefix j h x) → ¬ φ.eval x)) := by
  rfl

/-- Characterization of `IsSectionOrSector`. -/
theorem isSectionOrSector_iff {i : ℕ} {R : Set (Fin (i + 1) → ℝ)} :
    IsSectionOrSector R ↔
      (∃ f : (Fin.init '' R) → ℝ, Continuous f ∧ R = sectionOver (Fin.init '' R) f) ∨
      (∃ lo hi : Option ((Fin.init '' R) → ℝ),
        (∀ f, lo = some f → Continuous f) ∧
        (∀ g, hi = some g → Continuous g) ∧
        (∀ f g, lo = some f → hi = some g → ∀ x, f x < g x) ∧
        R = sectorOver (Fin.init '' R) lo hi) := by
  rfl

/-- Local cylindricity at `0` is always true. -/
@[simp]
theorem isLocallyCylindrical_zero (R : Set (Fin 0 → ℝ)) : IsLocallyCylindrical R ↔ True := by
  rfl

/-- Local cylindricity at `1` is always true. -/
@[simp]
theorem isLocallyCylindrical_one (R : Set (Fin 1 → ℝ)) : IsLocallyCylindrical R ↔ True := by
  rfl

/-- Local cylindricity at `k + 2`. -/
theorem isLocallyCylindrical_succ_succ {k : ℕ} (R : Set (Fin (k + 2) → ℝ)) :
    IsLocallyCylindrical R ↔ IsSectionOrSector R ∧ IsLocallyCylindrical (Fin.init '' R) := by
  rfl

/-- Local cylindricity above `base` at `base` is always true. -/
@[simp]
theorem isLocallyCylindricalAbove_self {base : ℕ} (R : Set (Fin base → ℝ)) :
    IsLocallyCylindricalAbove base le_rfl R ↔ True := by
  unfold IsLocallyCylindricalAbove
  simp

/-- Local cylindricity above `base` at `k + 1` when `base ≤ k`. -/
theorem isLocallyCylindricalAbove_succ_iff {base k : ℕ} (h : base ≤ k)
    (R : Set (Fin (k + 1) → ℝ)) :
    IsLocallyCylindricalAbove base (Nat.le_succ_of_le h) R ↔
      IsSectionOrSector R ∧ IsLocallyCylindricalAbove base h (Fin.init '' R) := by
  conv_lhs => unfold IsLocallyCylindricalAbove
  have hlt : base < k + 1 := Nat.lt_succ_of_le h
  simp [hlt]

/-- Cylindrical decomposition over `R` at `0` coincides with `IsDecompositionOf`. -/
@[simp]
theorem isCylindricalOver_zero {R : Set (Fin 0 → ℝ)} {D : Set (Set (Fin 0 → ℝ))} :
    IsCylindricalOver R D ↔ IsDecompositionOf R D := by
  rfl

/-- Cylindrical decomposition over `R` at `1` coincides with `IsDecompositionOf`. -/
@[simp]
theorem isCylindricalOver_one {R : Set (Fin 1 → ℝ)} {D : Set (Set (Fin 1 → ℝ))} :
    IsCylindricalOver R D ↔ IsDecompositionOf R D := by
  rfl

/-- Cylindrical decomposition over `R` at `k + 2`. -/
theorem isCylindricalOver_succ_succ {k : ℕ} {R : Set (Fin (k + 2) → ℝ)}
    {D : Set (Set (Fin (k + 2) → ℝ))} :
    IsCylindricalOver R D ↔
      IsDecompositionOf R D ∧ IsCylindricalOver (Fin.init '' R) (Set.image Fin.init '' D) := by
  rfl

/-- Cylindrical covering at `1` coincides with `IsCovering`. -/
@[simp]
theorem isCylindricalCovering_one {D : Set (Set (Fin 1 → ℝ))} :
    IsCylindricalCovering D ↔ IsCovering D := by
  rfl

/-- Characterization of `IsNuCADOver`. -/
theorem isNuCADOver_iff {i i' : ℕ} {h : i ≤ i'} {R : Set (Fin i' → ℝ)}
    {D : Set (Set (Fin i' → ℝ))} :
    IsNuCADOver i h R D ↔ IsNuCAD R D ∧ ∀ R' ∈ D, projSet i h R' = projSet i h R := by
  rfl

/-- Characterization of `IsNuCADAboveOver`. -/
theorem isNuCADAboveOver_iff {i i' : ℕ} {h : i ≤ i'} {R : Set (Fin i' → ℝ)}
    {D : Set (Set (Fin i' → ℝ))} :
    IsNuCADAboveOver i h R D ↔
      IsNuCADAbove i h R D ∧ ∀ R' ∈ D, projSet i h R' = projSet i h R := by
  rfl

/-- Constraints of `.tt`. -/
@[simp]
theorem QFFormula.constraints_tt {n : ℕ} : (QFFormula.tt : QFFormula n).constraints = ∅ := by
  rfl

/-- Constraints of `.ff`. -/
@[simp]
theorem QFFormula.constraints_ff {n : ℕ} : (QFFormula.ff : QFFormula n).constraints = ∅ := by
  rfl

/-- Constraints of `.atom c`. -/
@[simp]
theorem QFFormula.constraints_atom {n : ℕ} (c : Constraint n) :
    (QFFormula.atom c).constraints = {c} := by
  rfl

/-- Constraints of `.not φ`. -/
@[simp]
theorem QFFormula.constraints_not {n : ℕ} (φ : QFFormula n) :
    (QFFormula.not φ).constraints = φ.constraints := by
  rfl

/-- Membership in constraints of `.and φ ψ`. -/
theorem QFFormula.mem_constraints_and {n : ℕ} (φ ψ : QFFormula n) (c : Constraint n) :
    c ∈ (QFFormula.and φ ψ).constraints ↔ c ∈ φ.constraints ∨ c ∈ ψ.constraints := by
  conv_lhs => unfold QFFormula.constraints
  simp

/-- Membership in constraints of `.or φ ψ`. -/
theorem QFFormula.mem_constraints_or {n : ℕ} (φ ψ : QFFormula n) (c : Constraint n) :
    c ∈ (QFFormula.or φ ψ).constraints ↔ c ∈ φ.constraints ∨ c ∈ ψ.constraints := by
  conv_lhs => unfold QFFormula.constraints
  simp

/-- Membership in `φ.polys`. -/
theorem QFFormula.mem_polys_iff {n : ℕ} (φ : QFFormula n) (p : MvPolynomial (Fin n) ℚ) :
    p ∈ φ.polys ↔ ∃ c ∈ φ.constraints, c.poly = p := by
  unfold QFFormula.polys
  simp

/-- Partial evaluation of `.tt`. -/
@[simp]
theorem QFFormula.partialEval_tt {j n : ℕ} (s : Fin j → ℝ) :
    (QFFormula.tt : QFFormula n).partialEval s = .tt := by
  rfl

/-- Partial evaluation of `.ff`. -/
@[simp]
theorem QFFormula.partialEval_ff {j n : ℕ} (s : Fin j → ℝ) :
    (QFFormula.ff : QFFormula n).partialEval s = .ff := by
  rfl

/-- Partial evaluation of `.not φ`. -/
@[simp]
theorem QFFormula.partialEval_not {j n : ℕ} (s : Fin j → ℝ) (φ : QFFormula n) :
    (QFFormula.not φ).partialEval s = .not (φ.partialEval s) := by
  rfl

/-- Partial evaluation of `.and φ ψ`. -/
@[simp]
theorem QFFormula.partialEval_and {j n : ℕ} (s : Fin j → ℝ) (φ ψ : QFFormula n) :
    (QFFormula.and φ ψ).partialEval s = .and (φ.partialEval s) (ψ.partialEval s) := by
  rfl

/-- Partial evaluation of `.or φ ψ`. -/
@[simp]
theorem QFFormula.partialEval_or {j n : ℕ} (s : Fin j → ℝ) (φ ψ : QFFormula n) :
    (QFFormula.or φ ψ).partialEval s = .or (φ.partialEval s) (ψ.partialEval s) := by
  rfl

/-- Partial evaluation of `.atom c` when `polyLevel c.poly ≤ j` and `c.eval (padZero s)` holds. -/
theorem QFFormula.partialEval_atom_of_le_pos {j n : ℕ} (s : Fin j → ℝ) (c : Constraint n)
    (hlev : polyLevel c.poly ≤ j) (hev : c.eval (padZero s)) :
    (QFFormula.atom c).partialEval s = .tt := by
  unfold QFFormula.partialEval
  simp [hlev, hev]

/-- Partial evaluation of `.atom c` when `polyLevel c.poly ≤ j` and `c.eval (padZero s)` fails. -/
theorem QFFormula.partialEval_atom_of_le_neg {j n : ℕ} (s : Fin j → ℝ) (c : Constraint n)
    (hlev : polyLevel c.poly ≤ j) (hev : ¬ c.eval (padZero s)) :
    (QFFormula.atom c).partialEval s = .ff := by
  unfold QFFormula.partialEval
  simp [hlev, hev]

/-- Partial evaluation of `.atom c` when `j < polyLevel c.poly`. -/
theorem QFFormula.partialEval_atom_of_gt {j n : ℕ} (s : Fin j → ℝ) (c : Constraint n)
    (hlev : ¬ polyLevel c.poly ≤ j) :
    (QFFormula.atom c).partialEval s = .atom c := by
  unfold QFFormula.partialEval
  simp [hlev]

/-- Partial evaluation of a quantifier-free prenex formula. -/
@[simp]
theorem PrenexFormula.partialEval_qf {j n : ℕ} (s : Fin j → ℝ) (m : QFFormula n) :
    (PrenexFormula.qf m).partialEval s = .qf (m.partialEval s) := by
  rfl

/-- Partial evaluation of a quantified prenex formula. -/
@[simp]
theorem PrenexFormula.partialEval_quant {j k : ℕ} (s : Fin j → ℝ) (q : Quantifier)
    (body : PrenexFormula (k + 1)) :
    (PrenexFormula.quant q body).partialEval s = .quant q (body.partialEval s) := by
  rfl

/-- Denotation of a leaf node. -/
@[simp]
theorem NuCADNode.denoteLabeledCells_leaf {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (b : Bool) :
    (NuCADNode.leaf b : NuCADNode base top lvl).denoteLabeledCells B h S =
      [(projPrefix lvl h ⁻¹' S, b)] := by
  rfl

/-- Denotation of a branch node. -/
@[simp]
theorem NuCADNode.denoteLabeledCells_branch {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (hlt : lvl < top)
    (children : NuCADBranches base top lvl) :
    (NuCADNode.branch hlt children).denoteLabeledCells B h S =
      children.denoteLabeledCells B hlt S := by
  rfl

/-- Denotation of a refine node. -/
@[simp]
theorem NuCADNode.denoteLabeledCells_refine {base top : ℕ} (B : Set (Fin base → ℝ))
    (S : Set (Fin top → ℝ)) (hlt : base < top)
    (children : NuCADBranches base top base) :
    (NuCADNode.refine hlt children).denoteLabeledCells B le_rfl S =
      (children.denoteLabeledCells B hlt B).map fun q ↦ (q.1 ∩ S, q.2) := by
  rfl

/-- Denotation of empty branches. -/
@[simp]
theorem NuCADBranches.denoteLabeledCells_nil {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (hlt : lvl < top) (S : Set (Fin lvl → ℝ)) :
    (NuCADBranches.nil : NuCADBranches base top lvl).denoteLabeledCells B hlt S = [] := by
  rfl

/-- Denotation of cons branches. -/
@[simp]
theorem NuCADBranches.denoteLabeledCells_cons {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (hlt : lvl < top) (S : Set (Fin lvl → ℝ)) (I : SymbolicInterval lvl)
    (child : NuCADNode base top (lvl + 1)) (rest : NuCADBranches base top lvl) :
    (NuCADBranches.cons I child rest).denoteLabeledCells B hlt S =
      child.denoteLabeledCells B hlt (extSet S I) ++ rest.denoteLabeledCells B hlt S := by
  rfl

/-- Characterization of `denoteCells`. -/
theorem NuCADNode.mem_denoteCells_iff {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (t : NuCADNode base top lvl)
    (C : Set (Fin top → ℝ)) :
    C ∈ t.denoteCells B h S ↔ ∃ b : Bool, (C, b) ∈ t.denoteLabeledCells B h S := by
  rfl

/-- Characterization of `trueSet`. -/
theorem NuCADNode.mem_trueSet_iff {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (t : NuCADNode base top lvl)
    (x : Fin top → ℝ) :
    x ∈ t.trueSet B h S ↔ ∃ C, (C, true) ∈ t.denoteLabeledCells B h S ∧ x ∈ C := by
  rfl

/-- Characterization of `falseSet`. -/
theorem NuCADNode.mem_falseSet_iff {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (t : NuCADNode base top lvl)
    (x : Fin top → ℝ) :
    x ∈ t.falseSet B h S ↔ ∃ C, (C, false) ∈ t.denoteLabeledCells B h S ∧ x ∈ C := by
  rfl

/-- Characterization of `RepresentsTruth`. -/
theorem NuCADNode.representsTruth_iff {base top lvl : ℕ} (B : Set (Fin base → ℝ))
    (h : lvl ≤ top) (S : Set (Fin lvl → ℝ)) (t : NuCADNode base top lvl)
    (φ : PrenexFormula top) :
    t.RepresentsTruth B h S φ ↔
      ∀ C b, (C, b) ∈ t.denoteLabeledCells B h S → ∀ x ∈ C, (φ.eval x ↔ b = true) := by
  rfl

/-- Coordinatewise application of `projPrefix`. -/
theorem projPrefix_apply {i j : ℕ} (h : i ≤ j) (s : Fin j → ℝ) (m : Fin i) :
    projPrefix i h s m = s (Fin.castLE h m) := by rfl

/-- `projSet` as the image under `projPrefix`. -/
theorem projSet_eq_image {i j : ℕ} (h : i ≤ j) (R : Set (Fin j → ℝ)) :
    projSet i h R = projPrefix i h '' R := by rfl

/-- Membership in `sectionOver B f`. -/
theorem mem_sectionOver_iff {i : ℕ} (B : Set (Fin i → ℝ)) (f : B → ℝ) (y : Fin (i + 1) → ℝ) :
    y ∈ sectionOver B f ↔ ∃ h : Fin.init y ∈ B, y (Fin.last i) = f ⟨Fin.init y, h⟩ := by rfl

/-- Membership in `sectorOver B lo hi`. -/
theorem mem_sectorOver_iff {i : ℕ} (B : Set (Fin i → ℝ)) (lo hi : Option (B → ℝ))
    (y : Fin (i + 1) → ℝ) :
    y ∈ sectorOver B lo hi ↔
      ∃ h : Fin.init y ∈ B,
        (∀ f, lo = some f → f ⟨Fin.init y, h⟩ < y (Fin.last i)) ∧
        (∀ g, hi = some g → y (Fin.last i) < g ⟨Fin.init y, h⟩) := by rfl

/-- Evaluation of a rational polynomial as `MvPolynomial.eval₂ (Rat.castHom ℝ)`. -/
theorem evalQ_eq_eval₂ {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin i) ℚ) :
    evalQ s p = MvPolynomial.eval₂ (Rat.castHom ℝ) s p := by rfl

/-- Evaluation of a variable `X k` under `evalQ`. -/
@[simp] theorem evalQ_X {i : ℕ} (s : Fin i → ℝ) (k : Fin i) :
    evalQ s (MvPolynomial.X k) = s k := by simp [evalQ]

/-- Evaluation of a constant `C c` under `evalQ`. -/
@[simp] theorem evalQ_C {i : ℕ} (s : Fin i → ℝ) (c : ℚ) :
    evalQ s (MvPolynomial.C c) = (c : ℝ) := by simp [evalQ]

/-- `embedPoly` as `MvPolynomial.rename (Fin.castLE h)`. -/
theorem embedPoly_eq_rename {i j : ℕ} (h : i ≤ j) (p : MvPolynomial (Fin i) ℚ) :
    embedPoly h p = MvPolynomial.rename (Fin.castLE h) p := by rfl

/-- `liftPoly` as `MvPolynomial.rename Fin.castSucc`. -/
theorem liftPoly_eq_rename {i : ℕ} (p : MvPolynomial (Fin i) ℚ) :
    liftPoly p = MvPolynomial.rename Fin.castSucc p := by rfl

/-- `toLastPoly` as `MvPolynomial.finSuccEquiv' ℚ (Fin.last i)`. -/
theorem toLastPoly_eq {i : ℕ} (p : MvPolynomial (Fin (i + 1)) ℚ) :
    toLastPoly p = MvPolynomial.finSuccEquiv' ℚ (Fin.last i) p := by rfl

/-- `specializeLast` as coefficientwise evaluation of `toLastPoly`. -/
theorem specializeLast_eq {i : ℕ} (s : Fin i → ℝ) (p : MvPolynomial (Fin (i + 1)) ℚ) :
    specializeLast s p = (toLastPoly p).map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) s) := by rfl

/-- Characterization of `SignInvariantPoly`. -/
theorem signInvariantPoly_iff {i : ℕ} (p : MvPolynomial (Fin i) ℚ) (R : Set (Fin i → ℝ)) :
    SignInvariantPoly p R ↔ TauCeti.SignInvariant (fun s ↦ evalQ s p) R := by rfl

/-- Membership in `signEqSet P s`. -/
theorem mem_signEqSet_iff {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ)) (s x : Fin i → ℝ) :
    x ∈ signEqSet P s ↔ ∀ p ∈ P, SignType.sign (evalQ x p) = SignType.sign (evalQ s p) := by rfl

/-- `maxSignInvariantCell` as the connected component of `s` in `signEqSet P s`. -/
theorem maxSignInvariantCell_eq {i : ℕ} (P : Finset (MvPolynomial (Fin i) ℚ)) (s : Fin i → ℝ) :
    maxSignInvariantCell P s = connectedComponentIn (signEqSet P s) s := by rfl

/-- Evaluation of `RelOp.lt`. -/
@[simp] theorem RelOp.eval_lt (r : ℝ) : RelOp.lt.eval r ↔ r < 0 := by rfl
/-- Evaluation of `RelOp.le`. -/
@[simp] theorem RelOp.eval_le (r : ℝ) : RelOp.le.eval r ↔ r ≤ 0 := by rfl
/-- Evaluation of `RelOp.gt`. -/
@[simp] theorem RelOp.eval_gt (r : ℝ) : RelOp.gt.eval r ↔ 0 < r := by rfl
/-- Evaluation of `RelOp.ge`. -/
@[simp] theorem RelOp.eval_ge (r : ℝ) : RelOp.ge.eval r ↔ 0 ≤ r := by rfl
/-- Evaluation of `RelOp.eq`. -/
@[simp] theorem RelOp.eval_eq (r : ℝ) : RelOp.eq.eval r ↔ r = 0 := by rfl
/-- Evaluation of `RelOp.ne`. -/
@[simp] theorem RelOp.eval_ne (r : ℝ) : RelOp.ne.eval r ↔ r ≠ 0 := by rfl

/-- Evaluation of an atomic polynomial constraint. -/
@[simp] theorem Constraint.eval_iff {n : ℕ} (c : Constraint n) (s : Fin n → ℝ) :
    c.eval s ↔ c.op.eval (evalQ s c.poly) := by rfl

/-- Embedding a constraint lifts its polynomial and preserves its relation operator. -/
@[simp] theorem Constraint.embed_mk {i j : ℕ} (h : i ≤ j) (p : MvPolynomial (Fin i) ℚ)
    (op : RelOp) : (Constraint.mk p op).embed h = ⟨embedPoly h p, op⟩ := by rfl

/-- Polynomial field of an embedded constraint. -/
@[simp] theorem Constraint.embed_poly {i j : ℕ} (h : i ≤ j) (c : Constraint i) :
    (c.embed h).poly = embedPoly h c.poly := by rfl

/-- Operator field of an embedded constraint. -/
@[simp] theorem Constraint.embed_op {i j : ℕ} (h : i ≤ j) (c : Constraint i) :
    (c.embed h).op = c.op := by rfl

/-- Evaluation of `QFFormula.tt`. -/
@[simp] theorem QFFormula.eval_tt {n : ℕ} (s : Fin n → ℝ) :
    (QFFormula.tt : QFFormula n).eval s ↔ True := by rfl
/-- Evaluation of `QFFormula.ff`. -/
@[simp] theorem QFFormula.eval_ff {n : ℕ} (s : Fin n → ℝ) :
    (QFFormula.ff : QFFormula n).eval s ↔ False := by rfl
/-- Evaluation of `QFFormula.atom`. -/
@[simp] theorem QFFormula.eval_atom {n : ℕ} (c : Constraint n) (s : Fin n → ℝ) :
    (QFFormula.atom c).eval s ↔ c.eval s := by rfl
/-- Evaluation of `QFFormula.not`. -/
@[simp] theorem QFFormula.eval_not {n : ℕ} (φ : QFFormula n) (s : Fin n → ℝ) :
    (QFFormula.not φ).eval s ↔ ¬ φ.eval s := by rfl
/-- Evaluation of `QFFormula.and`. -/
theorem QFFormula.eval_and {n : ℕ} (φ ψ : QFFormula n) (s : Fin n → ℝ) :
    (QFFormula.and φ ψ).eval s ↔ φ.eval s ∧ ψ.eval s := by rfl
/-- Evaluation of `QFFormula.or`. -/
theorem QFFormula.eval_or {n : ℕ} (φ ψ : QFFormula n) (s : Fin n → ℝ) :
    (QFFormula.or φ ψ).eval s ↔ φ.eval s ∨ ψ.eval s := by rfl

/-- Membership in `QFFormula.solutionSet`. -/
@[simp] theorem QFFormula.mem_solutionSet_iff {n : ℕ} (φ : QFFormula n) (s : Fin n → ℝ) :
    s ∈ φ.solutionSet ↔ φ.eval s := by rfl

/-- Embedding of `QFFormula.tt`. -/
@[simp] theorem QFFormula.embed_tt {i j : ℕ} (h : i ≤ j) :
    (QFFormula.tt : QFFormula i).embed h = .tt := by rfl
/-- Embedding of `QFFormula.ff`. -/
@[simp] theorem QFFormula.embed_ff {i j : ℕ} (h : i ≤ j) :
    (QFFormula.ff : QFFormula i).embed h = .ff := by rfl
/-- Embedding of `QFFormula.atom`. -/
@[simp] theorem QFFormula.embed_atom {i j : ℕ} (h : i ≤ j) (c : Constraint i) :
    (QFFormula.atom c).embed h = .atom (c.embed h) := by rfl
/-- Embedding of `QFFormula.not`. -/
@[simp] theorem QFFormula.embed_not {i j : ℕ} (h : i ≤ j) (φ : QFFormula i) :
    (QFFormula.not φ).embed h = .not (φ.embed h) := by rfl
/-- Embedding of `QFFormula.and`. -/
@[simp] theorem QFFormula.embed_and {i j : ℕ} (h : i ≤ j) (φ ψ : QFFormula i) :
    (QFFormula.and φ ψ).embed h = .and (φ.embed h) (ψ.embed h) := by rfl
/-- Embedding of `QFFormula.or`. -/
@[simp] theorem QFFormula.embed_or {i j : ℕ} (h : i ≤ j) (φ ψ : QFFormula i) :
    (QFFormula.or φ ψ).embed h = .or (φ.embed h) (ψ.embed h) := by rfl

/-- Coordinatewise application of `padZero`. -/
theorem padZero_apply {j n : ℕ} (s : Fin j → ℝ) (k : Fin n) :
    padZero s k = if hk : k.val < j then s ⟨k.val, hk⟩ else 0 := by rfl

/-- Evaluation of a quantifier-free prenex formula. -/
@[simp] theorem PrenexFormula.eval_qf {n : ℕ} (m : QFFormula n) (s : Fin n → ℝ) :
    (PrenexFormula.qf m).eval s ↔ m.eval s := by rfl

/-- Evaluation of an existentially quantified prenex formula. -/
theorem PrenexFormula.eval_quant_exists {k : ℕ} (body : PrenexFormula (k + 1)) (s : Fin k → ℝ) :
    (PrenexFormula.quant .existsQ body).eval s ↔ ∃ r : ℝ, body.eval (Fin.snoc s r) := by rfl

/-- Evaluation of a universally quantified prenex formula. -/
theorem PrenexFormula.eval_quant_forall {k : ℕ} (body : PrenexFormula (k + 1)) (s : Fin k → ℝ) :
    (PrenexFormula.quant .forallQ body).eval s ↔ ∀ r : ℝ, body.eval (Fin.snoc s r) := by rfl

/-- Lower bound of `SymbolicInterval.univ`. -/
@[simp] theorem SymbolicInterval.univ_lower (k : ℕ) :
    (SymbolicInterval.univ k).lower = .negInf := by rfl
/-- Upper bound of `SymbolicInterval.univ`. -/
@[simp] theorem SymbolicInterval.univ_upper (k : ℕ) :
    (SymbolicInterval.univ k).upper = .posInf := by rfl
/-- Lower bound of `SymbolicInterval.sectionInterval`. -/
@[simp] theorem SymbolicInterval.sectionInterval_lower {k : ℕ} (e : IndexedRootExpr k) :
    (SymbolicInterval.sectionInterval e).lower = .finite e true := by rfl
/-- Upper bound of `SymbolicInterval.sectionInterval`. -/
@[simp] theorem SymbolicInterval.sectionInterval_upper {k : ℕ} (e : IndexedRootExpr k) :
    (SymbolicInterval.sectionInterval e).upper = .finite e true := by rfl

/-- Characterization of `SymbolicInterval.isOpenSector`. -/
theorem SymbolicInterval.isOpenSector_eq {k : ℕ} (I : SymbolicInterval k) :
    I.isOpenSector =
      ((match I.lower with | .negInf => true | .finite _ c => !c) &&
       (match I.upper with | .posInf => true | .finite _ c => !c)) := by rfl

/-- `SymbolicInterval.univ` is an open sector. -/
@[simp] theorem SymbolicInterval.isOpenSector_univ (k : ℕ) :
    (SymbolicInterval.univ k).isOpenSector = true := by rfl
/-- A section interval is not an open sector. -/
@[simp] theorem SymbolicInterval.isOpenSector_sectionInterval {k : ℕ} (e : IndexedRootExpr k) :
    (SymbolicInterval.sectionInterval e).isOpenSector = false := by rfl

/-- `SymbolicBox.univ` at equal levels is `SymbolicBox.nil`. -/
theorem SymbolicBox.univ_self (base : ℕ) : SymbolicBox.univ base base le_rfl = .nil := by
  unfold SymbolicBox.univ; simp

/-- `SymbolicBox.univ` at `k + 1` snocs `SymbolicInterval.univ k`. -/
theorem SymbolicBox.univ_succ {base k : ℕ} (h : base ≤ k) :
    SymbolicBox.univ base (k + 1) (Nat.le_succ_of_le h) =
      .snoc (SymbolicBox.univ base k h) (SymbolicInterval.univ k) := by
  conv_lhs => unfold SymbolicBox.univ
  simp [Nat.lt_succ_of_le h]

end Papers.arxiv_2508_00505
