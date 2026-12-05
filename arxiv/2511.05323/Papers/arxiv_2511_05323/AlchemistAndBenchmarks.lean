module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Lichtner, Pascal Bergsträßer, Moses
   Ganardi, Anthony W. Lin, Georg Zetzsche, "Fast Ramsey Quantifier Elimination in LIRA (with
   applications to liveness checking)", arXiv:2511.05323, https://arxiv.org/abs/2511.05323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05323.LiraSyntax
public import Mathlib.Data.Fin.VecNotation
import Cslib.Foundations.Relation.Termination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alchemist Transpilation, McCarthy 91 Termination, and Benchmark Formulas

This module formalizes the remaining mathematical content of Lichtner, Bergsträßer, Ganardi,
Lin, and Zetzsche (`arXiv:2511.05323`):

1. **Section 2.1 & Appendix F (Alchemist, `main.tex:208-221`, `main.tex:633-695`)**:
   Affine linear transformation encoding in existential LIA, an Armoise set-expression AST and
   transpiler into first-order LIA with full soundness, and exact semantic verification of the
   Appendix F ternary Armoise relation against its transpiled SMT-LIB formula `R(x, y, z)`.
2. **Section 3.1 (McCarthy 91, `main.tex:316-323`)**:
   The McCarthy 91 specification and uniqueness, its stack-counter transition relation, global
   termination (`Relation.Terminating`), and absence of an infinite clique for all `n ≥ 0`
   (matching Table 1, `main.tex:337`).
3. **Appendices A, C, D (`main.tex:463-471`, `main.tex:585-605`)**:
   Exact satisfiability/unsatisfiability characterizations for all six elimination and comparison
   benchmark families (Sorted Chain, Average, Cyclic Dependency, Bounding Box, Comparison Real
   `average_eq_real`, Comparison Integer `linear_average_eq_int`) over `ℤ` and `ℝ`, including the
   `D = 100` Table 1 instances.

## Main results

* `Papers.arxiv_2511_05323.mem_affineImage_iff`: Affine linear transformation membership
  equivalence (`main.tex:211-213`).
* `Papers.arxiv_2511_05323.alchemistCompile_sound`: Soundness of Armoise-to-LIA transpilation.
* `Papers.arxiv_2511_05323.appendixF_armoise_iff_smtLib`: Exact equivalence of the Appendix F
  Armoise set definition and its transpiled SMT-LIB formula (`main.tex:649-695`).
* `Papers.arxiv_2511_05323.mccarthy91_terminating`,
  `Papers.arxiv_2511_05323.mccarthy91_no_infinite_clique`,
  `Papers.arxiv_2511_05323.mccarthy91_unique`: McCarthy 91 termination, absence of infinite
  clique, and closed-form specification (`main.tex:316-323`).
* `Papers.arxiv_2511_05323.sortedChainInt_iff`, `sortedChainReal_iff`, `averageInt_iff`,
  `averageReal_iff`, `cyclicDependencyInt_iff`, `cyclicDependencyReal_iff`, `not_boundingBoxInt`,
  `not_boundingBoxReal`, `comparisonRealGe_iff`, `not_comparisonIntEq`: Complete satisfiability
  classifications for Appendices A, C, and D.
-/

public section

namespace Papers.arxiv_2511_05323

/-! ### Section 2.1: Alchemist — Affine Linear Transformations & Armoise Transpilation -/

/-- Affine linear transformation `s • S + c := { s • v + c | v ∈ S }` of a set of integer vectors
(`main.tex:211-212`). -/
def affineImage {k : ℕ} (s : ℤ) (c : Fin k → ℤ) (S : Set (Fin k → ℤ)) : Set (Fin k → ℤ) :=
  {x | ∃ v ∈ S, x = s • v + c}

/-- Exact existential LIA characterization of membership in an affine linear transformation
(`main.tex:212-213`): `x ∈ s • S + c ↔ ∃ y, x = s • y + c ∧ y ∈ S`. -/
theorem mem_affineImage_iff {k : ℕ} (s : ℤ) (c : Fin k → ℤ) (S : Set (Fin k → ℤ))
    (x : Fin k → ℤ) :
    x ∈ affineImage s c S ↔ ∃ y : Fin k → ℤ, x = s • y + c ∧ y ∈ S := by
  simp only [affineImage, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hx⟩ => ⟨v, hx, hv⟩, fun ⟨y, hx, hy⟩ => ⟨y, hy, hx⟩⟩

/-- Elimination of the existential quantifier for `s • ℤ^k + c` via divisibility constraints. -/
theorem mem_affineImage_univ_iff {k : ℕ} (s : ℤ) (c : Fin k → ℤ) (x : Fin k → ℤ) :
    x ∈ affineImage s c Set.univ ↔ ∀ i : Fin k, s ∣ (x i - c i) := by
  rw [mem_affineImage_iff]
  constructor
  · rintro ⟨y, rfl, -⟩ i
    refine ⟨y i, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro hdvd
    choose y hy using hdvd
    refine ⟨y, funext fun i => ?_, trivial⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hy i]

/-- First-order LIA formulas over `Fin k → ℤ` (target language of Alchemist, `main.tex:213`). -/
inductive FoLiaFormula : ℕ → Type where
  | qf {k : ℕ} (φ : QfLiraFormula (Fin k) Empty) : FoLiaFormula k
  | not {k : ℕ} (φ : FoLiaFormula k) : FoLiaFormula k
  | and {k : ℕ} (φ ψ : FoLiaFormula k) : FoLiaFormula k
  | or {k : ℕ} (φ ψ : FoLiaFormula k) : FoLiaFormula k
  | existsAffine {k : ℕ} (s : ℤ) (c : Fin k → ℤ) (φ : FoLiaFormula k) : FoLiaFormula k

/-- Semantics of a `FoLiaFormula k` at `x : Fin k → ℤ`. -/
def FoLiaFormula.eval : ∀ {k : ℕ}, FoLiaFormula k → (Fin k → ℤ) → Prop
  | _, .qf φ, x => φ.eval x Empty.elim
  | _, .not φ, x => ¬ φ.eval x
  | _, .and φ ψ, x => φ.eval x ∧ ψ.eval x
  | _, .or φ ψ, x => φ.eval x ∨ ψ.eval x
  | _, .existsAffine s c φ, x => ∃ y, x = s • y + c ∧ φ.eval y

/-- Armoise subset expressions over `ℤ^k` supported by Alchemist (`main.tex:208-221`,
`main.tex:649-667`). -/
inductive ArmoiseExpr (k : ℕ) where
  | univ
  | natVec
  | singleton (c : Fin k → ℤ)
  | affine (s : ℤ) (c : Fin k → ℤ) (e : ArmoiseExpr k)
  | comprehension (e : ArmoiseExpr k) (guard : QfLiraFormula (Fin k) Empty)
  | union (e₁ e₂ : ArmoiseExpr k)
  | inter (e₁ e₂ : ArmoiseExpr k)
  | diff (e₁ e₂ : ArmoiseExpr k)

/-- Denotational semantics of an `ArmoiseExpr k` as a subset of `ℤ^k`. -/
def ArmoiseExpr.denote {k : ℕ} : ArmoiseExpr k → Set (Fin k → ℤ)
  | .univ => Set.univ
  | .natVec => {x | ∀ i : Fin k, 0 ≤ x i}
  | .singleton c => {c}
  | .affine s c e => affineImage s c e.denote
  | .comprehension e guard => {x ∈ e.denote | guard.eval x Empty.elim}
  | .union e₁ e₂ => e₁.denote ∪ e₂.denote
  | .inter e₁ e₂ => e₁.denote ∩ e₂.denote
  | .diff e₁ e₂ => e₁.denote \ e₂.denote

/-- Quantifier-free LIA formula expressing `∀ i : Fin k, 0 ≤ x i` (`natVec`). -/
def natVecFormula (k : ℕ) : QfLiraFormula (Fin k) Empty :=
  QfLiraFormula.bigAnd
    ((List.finRange k).map fun i =>
      .atom (.le ⟨fun j => if j = i then -1 else 0, Empty.elim, 0⟩))

/-- Quantifier-free LIA formula expressing `x = c` (`singleton c`). -/
def eqVecFormula {k : ℕ} (c : Fin k → ℤ) : QfLiraFormula (Fin k) Empty :=
  QfLiraFormula.bigAnd
    ((List.finRange k).map fun i =>
      .atom (.eq ⟨fun j => if j = i then 1 else 0, Empty.elim, (c i : ℚ)⟩))

/-- Alchemist transpiler from Armoise expressions to LIA formulas (`main.tex:211-213`). -/
def alchemistCompile {k : ℕ} : ArmoiseExpr k → FoLiaFormula k
  | .univ => .qf .top
  | .natVec => .qf (natVecFormula k)
  | .singleton c => .qf (eqVecFormula c)
  | .affine s c e => .existsAffine s c (alchemistCompile e)
  | .comprehension e guard => .and (alchemistCompile e) (.qf guard)
  | .union e₁ e₂ => .or (alchemistCompile e₁) (alchemistCompile e₂)
  | .inter e₁ e₂ => .and (alchemistCompile e₁) (alchemistCompile e₂)
  | .diff e₁ e₂ => .and (alchemistCompile e₁) (.not (alchemistCompile e₂))

private theorem eval_natVecFormula {k : ℕ} (x : Fin k → ℤ) :
    (natVecFormula k).eval x Empty.elim ↔ ∀ i : Fin k, 0 ≤ x i := by
  unfold natVecFormula
  rw [QfLiraFormula.eval_bigAnd]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  simp only [QfLiraFormula.eval_atom, QfLiraAtom.eval_le, QfLinExpr.evalDiff_eq,
    apply_ite (Rat.cast (K := ℝ)), Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul,
    neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_zero, neg_nonpos]
  exact_mod_cast Iff.rfl

private theorem eval_eqVecFormula {k : ℕ} (c x : Fin k → ℤ) :
    (eqVecFormula c).eval x Empty.elim ↔ x = c := by
  unfold eqVecFormula
  rw [QfLiraFormula.eval_bigAnd]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro h
    funext i
    have hi := h i
    simp only [QfLiraFormula.eval_atom, QfLiraAtom.eval_eq, QfLinExpr.evalDiff_eq,
      apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, Rat.cast_intCast, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_eq_zero, Int.cast_inj] at hi
    exact hi
  · rintro rfl i
    simp [QfLinExpr.evalDiff_eq, apply_ite (Rat.cast (K := ℝ)), ite_mul, Finset.sum_ite_eq']

/-- **Alchemist Transpilation Soundness (`main.tex:208-221`)**:
every Armoise expression `e` compiles to a semantically equivalent LIA formula. -/
theorem alchemistCompile_sound {k : ℕ} (e : ArmoiseExpr k) (x : Fin k → ℤ) :
    (alchemistCompile e).eval x ↔ x ∈ e.denote := by
  induction e generalizing x with
  | univ => simp [alchemistCompile, FoLiaFormula.eval, ArmoiseExpr.denote]
  | natVec =>
    simp only [alchemistCompile, FoLiaFormula.eval, ArmoiseExpr.denote, Set.mem_ofPred_eq]
    exact eval_natVecFormula x
  | singleton c =>
    simp only [alchemistCompile, FoLiaFormula.eval, ArmoiseExpr.denote, Set.mem_singleton_iff]
    exact eval_eqVecFormula c x
  | affine s c e ih =>
    simp only [alchemistCompile, FoLiaFormula.eval, ArmoiseExpr.denote, mem_affineImage_iff, ih]
  | comprehension e guard ih =>
    simp only [alchemistCompile, FoLiaFormula.eval, ArmoiseExpr.denote, Set.mem_ofPred_eq, ih]
  | union e₁ e₂ ih₁ ih₂ =>
    simp only [alchemistCompile, FoLiaFormula.eval, ArmoiseExpr.denote, Set.mem_union, ih₁, ih₂]
  | inter e₁ e₂ ih₁ ih₂ =>
    simp only [alchemistCompile, FoLiaFormula.eval, ArmoiseExpr.denote, Set.mem_inter_iff, ih₁, ih₂]
  | diff e₁ e₂ ih₁ ih₂ =>
    simp only [alchemistCompile, FoLiaFormula.eval, ArmoiseExpr.denote, Set.mem_sdiff, ih₁, ih₂]

/-! ### Appendix F: Concrete Armoise Example and SMT-LIB Transpilation (`main.tex:633-695`) -/

/-- Guard `x₁ + x₂ + x₃ < 20` from Appendix F (`main.tex:659`). -/
def appendixFSumGuard : QfLiraFormula (Fin 3) Empty :=
  .atom (.lt ⟨fun _ => 1, Empty.elim, 20⟩)

/-- The concrete Armoise ternary relation `evensLarger20oddsSmaller20` from Appendix F
(`main.tex:650-666`). -/
def appendixFArmoiseExpr : ArmoiseExpr 3 :=
  let base : ArmoiseExpr 3 := .natVec
  let evens : ArmoiseExpr 3 := .affine 2 0 .univ
  let odds : ArmoiseExpr 3 := .affine 1 ![1, 1, 1] evens
  let sumSmaller20 : ArmoiseExpr 3 := .comprehension base appendixFSumGuard
  let evensLarger20 : ArmoiseExpr 3 := .diff evens sumSmaller20
  let oddsSmaller20 : ArmoiseExpr 3 := .inter odds sumSmaller20
  .union evensLarger20 oddsSmaller20

/-- Verification that `base := nat * (1,0,0) + nat * (0,1,0) + nat * (0,0,1)` (`main.tex:652`)
equals `ArmoiseExpr.natVec.denote`. -/
theorem appendixF_base_eq_natVec :
    {v : Fin 3 → ℤ | ∃ a b c : ℕ,
      v = (a : ℤ) • ![1, 0, 0] + (b : ℤ) • ![0, 1, 0] + (c : ℤ) • ![0, 0, 1]} =
    (ArmoiseExpr.natVec : ArmoiseExpr 3).denote := by
  ext v
  simp only [Set.mem_ofPred_eq, ArmoiseExpr.denote]
  constructor
  · rintro ⟨a, b, c, rfl⟩ i
    fin_cases i <;> simp
  · intro hv
    refine ⟨(v 0).toNat, (v 1).toNat, (v 2).toNat, ?_⟩
    funext i
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    fin_cases i <;> simp <;> omega

/-- Exact semantics of the transpiled SMT-LIB formula `R(x, y, z)` from Appendix F
(`main.tex:671-695`), using SMT-LIB Euclidean modulo (`%` = `Int.emod`). -/
def appendixFSmtLibR (x y z : ℤ) : Prop :=
  True ∧
    (((x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 ∧ True) ∧
      ¬ ((x ≥ 0 ∧ y ≥ 0 ∧ z ≥ 0) ∧
         (1 * (1 * x - 0) + 1 * (1 * y - 0) + 1 * (1 * z - 0) < 1 * 20))) ∨
     ((x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧ True) ∧
      ((x ≥ 0 ∧ y ≥ 0 ∧ z ≥ 0) ∧
       (1 * (1 * x - 0) + 1 * (1 * y - 0) + 1 * (1 * z - 0) < 1 * 20))))

/-- **Appendix F Transpilation Equivalence (`main.tex:649-695`)**:
the Armoise ternary relation `evensLarger20oddsSmaller20` is semantically equivalent to the
transpiled SMT-LIB formula `R(x, y, z)`. -/
theorem appendixF_armoise_iff_smtLib (x y z : ℤ) :
    ![x, y, z] ∈ appendixFArmoiseExpr.denote ↔ appendixFSmtLibR x y z := by
  have hfin3 : ∀ (P : Fin 3 → Prop), (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := fun P =>
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  have hevens : ∀ a b c : ℤ,
      ![a, b, c] ∈ affineImage 2 0 Set.univ ↔
        a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 := by
    intro a b c
    rw [mem_affineImage_univ_iff, hfin3]
    simp only [Pi.zero_apply, sub_zero, Int.dvd_iff_emod_eq_zero]
    rfl
  have hodds : ∀ a b c : ℤ,
      ![a, b, c] ∈ affineImage 1 ![1, 1, 1] (affineImage 2 0 Set.univ) ↔
        a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
    intro a b c
    rw [mem_affineImage_iff]
    constructor
    · rintro ⟨w, hw, hwev⟩
      have h0 : a = w 0 + 1 := by simpa using congr_fun hw 0
      have h1 : b = w 1 + 1 := by simpa using congr_fun hw 1
      have h2 : c = w 2 + 1 := by simpa using congr_fun hw 2
      have hweq : w = ![w 0, w 1, w 2] := by
        funext i; fin_cases i <;> rfl
      rw [hweq] at hwev
      obtain ⟨e0, e1, e2⟩ := (hevens (w 0) (w 1) (w 2)).mp hwev
      omega
    · rintro ⟨ha, hb, hc⟩
      refine ⟨![a - 1, b - 1, c - 1], ?_,
        (hevens (a - 1) (b - 1) (c - 1)).mpr ⟨by omega, by omega, by omega⟩⟩
      funext i
      fin_cases i <;> simp
  have hsum :
      ![x, y, z] ∈ {v : Fin 3 → ℤ | v ∈ (ArmoiseExpr.natVec : ArmoiseExpr 3).denote ∧
        appendixFSumGuard.eval v Empty.elim} ↔
        (x ≥ 0 ∧ y ≥ 0 ∧ z ≥ 0) ∧ x + y + z < 20 := by
    simp only [Set.mem_ofPred_eq, ArmoiseExpr.denote, hfin3, appendixFSumGuard,
      QfLiraFormula.eval_atom, QfLiraAtom.eval_lt, QfLinExpr.evalDiff_eq, Fin.sum_univ_three,
      Rat.cast_one, one_mul, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Rat.cast_ofNat]
    have hlt : ((x : ℝ) + (y : ℝ) + (z : ℝ) - 20 < 0) ↔ x + y + z < 20 := by
      have hcast : ((x + y + z : ℤ) : ℝ) < (20 : ℝ) ↔ x + y + z < 20 := by exact_mod_cast Iff.rfl
      push_cast at hcast
      exact ⟨fun h => hcast.mp (by linarith), fun h => by linarith [hcast.mpr h]⟩
    change ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∧ ((x : ℝ) + (y : ℝ) + (z : ℝ) - 20 < 0)) ↔ _
    rw [hlt]
  change (![x, y, z] ∈ affineImage 2 0 Set.univ ∧
        ![x, y, z] ∉ {v | v ∈ (ArmoiseExpr.natVec : ArmoiseExpr 3).denote ∧
          appendixFSumGuard.eval v Empty.elim}) ∨
      (![x, y, z] ∈ affineImage 1 ![1, 1, 1] (affineImage 2 0 Set.univ) ∧
        ![x, y, z] ∈ {v | v ∈ (ArmoiseExpr.natVec : ArmoiseExpr 3).denote ∧
          appendixFSumGuard.eval v Empty.elim}) ↔ appendixFSmtLibR x y z
  rw [hevens, hodds, hsum]
  unfold appendixFSmtLibR
  have harith : (1 * (1 * x - 0) + 1 * (1 * y - 0) + 1 * (1 * z - 0) < 1 * 20) ↔
      x + y + z < 20 := by omega
  simp only [harith, true_and, and_true]

/-- Exact characterization of `appendixFSmtLibR`: either all three coordinates are even and not
all nonnegative with sum `< 20`, or all three are odd, nonnegative, and have sum `< 20`. -/
theorem appendixFSmtLibR_iff (x y z : ℤ) :
    appendixFSmtLibR x y z ↔
      ((x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0) ∧ ¬ ((x ≥ 0 ∧ y ≥ 0 ∧ z ≥ 0) ∧ x + y + z < 20)) ∨
      ((x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1) ∧ ((x ≥ 0 ∧ y ≥ 0 ∧ z ≥ 0) ∧ x + y + z < 20)) := by
  unfold appendixFSmtLibR
  have harith : (1 * (1 * x - 0) + 1 * (1 * y - 0) + 1 * (1 * z - 0) < 1 * 20) ↔
      x + y + z < 20 := by omega
  simp only [harith, true_and, and_true]

/-- Direct corollary tying `alchemistCompile` on Appendix F to the published SMT-LIB formula. -/
theorem appendixF_alchemist_iff_smtLib (x y z : ℤ) :
    (alchemistCompile appendixFArmoiseExpr).eval ![x, y, z] ↔ appendixFSmtLibR x y z :=
  (alchemistCompile_sound appendixFArmoiseExpr ![x, y, z]).trans
    (appendixF_armoise_iff_smtLib x y z)

/-! ### Section 3.1: McCarthy 91 Function and Termination (`main.tex:316-323`) -/

/-- Closed-form McCarthy 91 function (`main.tex:318-322`): `n - 10` for `n > 100` and `91` for
`n ≤ 100`. -/
def mccarthy91 (n : ℤ) : ℤ :=
  if n > 100 then n - 10 else 91

/-- `mccarthy91` satisfies the recursive definition in Section 3.1 (`main.tex:318-322`). -/
theorem mccarthy91_rec (n : ℤ) :
    mccarthy91 n = if n > 100 then n - 10 else mccarthy91 (mccarthy91 (n + 11)) := by
  unfold mccarthy91
  split_ifs <;> omega

/-- `mccarthy91` is the unique total function `ℤ → ℤ` satisfying the McCarthy 91 recursion. -/
theorem mccarthy91_unique (f : ℤ → ℤ)
    (hf : ∀ n, f n = if n > 100 then n - 10 else f (f (n + 11))) :
    f = mccarthy91 := by
  funext n
  suffices h : ∀ k : ℕ, ∀ m : ℤ, (101 - m).toNat ≤ k → f m = mccarthy91 m from
    h (101 - n).toNat n le_rfl
  intro k
  induction k with
  | zero =>
    intro m hm
    have hgt : m > 100 := by omega
    rw [hf m, mccarthy91]
    simp only [hgt, ↓reduceIte]
  | succ k ih =>
    intro m hm
    by_cases hgt : m > 100
    · rw [hf m, mccarthy91]
      simp only [hgt, ↓reduceIte]
    · rw [hf m]
      simp only [hgt, ↓reduceIte]
      have h1 : (101 - (m + 11)).toNat ≤ k := by omega
      rw [ih (m + 11) h1]
      unfold mccarthy91
      by_cases h11 : m + 11 > 100
      · simp only [h11, ↓reduceIte]
        have h2 : (101 - (m + 11 - 10)).toNat ≤ k := by omega
        rw [ih (m + 11 - 10) h2, mccarthy91]
        simp only [hgt, ↓reduceIte]
        split_ifs <;> omega
      · simp only [h11, ↓reduceIte]
        have h2 : (101 - 91 : ℤ).toNat ≤ k := by omega
        have h91 : f 91 = mccarthy91 91 := ih 91 h2
        rw [h91, mccarthy91]
        simp only [hgt, ↓reduceIte]
        norm_num

/-- Standard stack-counter transition relation for the McCarthy 91 function (`main.tex:316-323`):
state `(n, c) : ℤ × ℕ` represents current argument `n` and remaining nested `M`-calls `c`. -/
inductive McCarthy91Step : (ℤ × ℕ) → (ℤ × ℕ) → Prop where
  | push {n : ℤ} {c : ℕ} (hn : n ≤ 100) : McCarthy91Step (n, c + 1) (n + 11, c + 2)
  | pop {n : ℤ} {c : ℕ} (hn : n > 100) : McCarthy91Step (n, c + 1) (n - 10, c)

/-- Strictly decreasing natural-number ranking function `21 * c + 2 * (111 - n).toNat` for
`McCarthy91Step`. -/
def mccarthy91Rank (s : ℤ × ℕ) : ℕ :=
  21 * s.2 + 2 * (111 - s.1).toNat

theorem mccarthy91Rank_lt_of_step {s t : ℤ × ℕ} (h : McCarthy91Step s t) :
    mccarthy91Rank t < mccarthy91Rank s := by
  cases h with
  | push hn =>
    simp only [mccarthy91Rank]
    omega
  | pop hn =>
    simp only [mccarthy91Rank]
    omega

/-- **Global termination of the McCarthy 91 transition system (`main.tex:316-323`)**:
`Relation.Terminating McCarthy91Step` holds unconditionally across all states `(n, c) ∈ ℤ × ℕ`. -/
theorem mccarthy91_terminating : Relation.Terminating McCarthy91Step := by
  rw [Relation.Terminating.iff_isEmpty_chain]
  refine ⟨fun ⟨f, hstep⟩ => ?_⟩
  have hdec : ∀ k : ℕ, mccarthy91Rank (f (k + 1)) < mccarthy91Rank (f k) :=
    fun k => mccarthy91Rank_lt_of_step (hstep k)
  have hbound : ∀ k : ℕ, mccarthy91Rank (f k) + k ≤ mccarthy91Rank (f 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := hdec k
      omega
  have := hbound (mccarthy91Rank (f 0) + 1)
  omega

/-- **Absence of infinite clique for McCarthy 91 (`main.tex:323`, Table 1: SAT = False)**:
for every `n ≥ 0` (in fact every `n : ℤ`), the reachability relation
`R = Relation.TransGen McCarthy91Step` has neither an infinite clique reachable from `(n, 1)` nor
a reachable cycle. -/
theorem mccarthy91_no_infinite_clique (n : ℤ) (_hn : 0 ≤ n) :
    let R := Relation.TransGen McCarthy91Step
    ¬ RamseyExists (fun x y => R (n, 1) x ∧ R x y) ∧
    ¬ ∃ y, R (n, 1) y ∧ R y y := by
  intro R
  have hterm : TerminatesFrom (fun s => s = (n, 1)) McCarthy91Step := by
    rw [terminatesFrom_iff_no_inf_run]
    rintro ⟨f, -, hstep⟩
    exact (Relation.Terminating.iff_isEmpty_chain.mp mccarthy91_terminating).false ⟨f, hstep⟩
  have hiff := (terminatesFrom_iff_not_ramsey_and_not_cycle
    (fun s => s = (n, 1)) McCarthy91Step).mp hterm
  refine ⟨?_, ?_⟩
  · intro hram
    exact hiff.1 ⟨(n, 1), rfl, hram⟩
  · rintro ⟨y, h1, h2⟩
    exact hiff.2 ⟨(n, 1), y, rfl, h1, h2⟩

/-! ### Appendices A, C, D: Benchmark and Comparison Formulas (`main.tex:463-471, 585-605`) -/

/-- Appendix A — Sorted Chain (`main.tex:467`):
`⋀_{i=0}^{D-1} (y_i > x_i) ∧ ⋀_{i=0}^{D-2} (y_i < y_{i+1})`. -/
def sortedChainRel {K : Type*} [LT K] (D : ℕ) (x y : Fin D → K) : Prop :=
  (∀ i : Fin D, y i > x i) ∧
  (∀ i : Fin D, ∀ h : i.1 + 1 < D, y i < y ⟨i.1 + 1, h⟩)

/-- Appendix A — Average (`main.tex:468`):
`⋀_{i=0}^{D-1} (D · y_i > ∑_{j=0}^{D-1} x_j)`. -/
def averageRel {K : Type*} [AddCommMonoid K] [LT K] (D : ℕ) (x y : Fin D → K) : Prop :=
  ∀ i : Fin D, D • y i > ∑ j : Fin D, x j

/-- Appendix A — Cyclic Dependency (`main.tex:469`):
`(y_0 > y_{D-1}) ∧ ⋀_{i=1}^{D-1} (y_i > x_i + y_{i-1})`. -/
def cyclicDependencyRel {K : Type*} [Add K] [LT K] (D : ℕ) (x y : Fin D → K) : Prop :=
  (∀ h : 0 < D, y ⟨0, h⟩ > y ⟨D - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧
  (∀ i : Fin D, ∀ h : 0 < i.1, y i > x i + y ⟨i.1 - 1, by omega⟩)

/-- Appendix A — Bounding Box (`main.tex:470`):
`⋀_{i=0}^{D-1} (x_i < z_{1,i} < y_i < z_{2,i})`. -/
def boundingBoxRel {K : Type*} [LT K] {D : ℕ} (z₁ z₂ x y : Fin D → K) : Prop :=
  ∀ i : Fin D, x i < z₁ i ∧ z₁ i < y i ∧ y i < z₂ i

/-- Appendix C — Real comparison formula (`main.tex:588`, Table 1 `average_eq_real`):
`⋀_{i=0}^{D-1} (D · y_i ≥ ∑_{j=0}^{D-1} x_j)`. -/
def comparisonAverageGeReal (D : ℕ) (x y : Fin D → ℝ) : Prop :=
  ∀ i : Fin D, (D : ℝ) * y i ≥ ∑ j : Fin D, x j

/-- Appendix C — Integer comparison formula (`main.tex:589`, Table 1 `linear_average_eq_int`):
`⋀_{i=0}^{D-1} (D · y_i = ∑_{j=0}^{D-1} x_j)`. -/
def comparisonAverageEqInt (D : ℕ) (x y : Fin D → ℤ) : Prop :=
  ∀ i : Fin D, (D : ℤ) * y i = ∑ j : Fin D, x j

/-- Sorted Chain over `ℤ` (`main.tex:467`) is satisfiable iff `1 ≤ D`. -/
theorem sortedChainInt_iff (D : ℕ) :
    RamseyExists (sortedChainRel (K := ℤ) D) ↔ 1 ≤ D := by
  constructor
  · intro h
    by_contra hlt
    have h0 : D = 0 := by omega
    subst h0
    exact not_ramseyExists_of_finite _ h
  · intro hD
    rw [ramseyExists_iff]
    refine ⟨fun n i => (n : ℤ) + (i.1 : ℤ), ?_, ?_⟩
    · intro n m h
      have h0 := congr_fun h ⟨0, hD⟩
      simp only [Nat.cast_zero, add_zero] at h0
      exact Int.ofNat.inj h0
    · intro n m hnm
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · simp; omega
      · simp

/-- Sorted Chain over `ℝ` (`main.tex:467`) is satisfiable iff `1 ≤ D`. -/
theorem sortedChainReal_iff (D : ℕ) :
    RamseyExists (sortedChainRel (K := ℝ) D) ↔ 1 ≤ D := by
  constructor
  · intro h
    by_contra hlt
    have h0 : D = 0 := by omega
    subst h0
    exact not_ramseyExists_of_finite _ h
  · intro hD
    rw [ramseyExists_iff]
    refine ⟨fun n i => (n : ℝ) + (i.1 : ℝ), ?_, ?_⟩
    · intro n m h
      have h0 := congr_fun h ⟨0, hD⟩
      simp only [Nat.cast_zero, add_zero, Nat.cast_inj] at h0
      exact h0
    · intro n m hnm
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · have hnmR : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm
        linarith
      · simp only [Nat.cast_add, Nat.cast_one]
        linarith

/-- Average over `ℤ` (`main.tex:468`) is satisfiable iff `1 ≤ D`. -/
theorem averageInt_iff (D : ℕ) :
    RamseyExists (averageRel (K := ℤ) D) ↔ 1 ≤ D := by
  constructor
  · intro h
    by_contra hlt
    have h0 : D = 0 := by omega
    subst h0
    exact not_ramseyExists_of_finite _ h
  · intro hD
    rw [ramseyExists_iff]
    refine ⟨fun n _ => (n : ℤ), ?_, ?_⟩
    · intro n m h
      have h0 := congr_fun h ⟨0, hD⟩
      exact Int.ofNat.inj h0
    · intro n m hnm i
      simp only [nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hnm) (Int.natCast_pos.mpr hD)

/-- Average over `ℝ` (`main.tex:468`) is satisfiable iff `1 ≤ D`. -/
theorem averageReal_iff (D : ℕ) :
    RamseyExists (averageRel (K := ℝ) D) ↔ 1 ≤ D := by
  constructor
  · intro h
    by_contra hlt
    have h0 : D = 0 := by omega
    subst h0
    exact not_ramseyExists_of_finite _ h
  · intro hD
    rw [ramseyExists_iff]
    refine ⟨fun n _ => (n : ℝ), ?_, ?_⟩
    · intro n m h
      exact Nat.cast_injective (congr_fun h ⟨0, hD⟩)
    · intro n m hnm i
      simp only [nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hnm) (Nat.cast_pos.mpr hD)

/-- Cyclic Dependency over `ℤ` (`main.tex:469`) is satisfiable iff `2 ≤ D`. -/
theorem cyclicDependencyInt_iff (D : ℕ) :
    RamseyExists (cyclicDependencyRel (K := ℤ) D) ↔ 2 ≤ D := by
  constructor
  · intro h
    by_contra hlt
    have hcases : D = 0 ∨ D = 1 := by omega
    rcases hcases with rfl | rfl
    · exact not_ramseyExists_of_finite _ h
    · obtain ⟨a, _, hcl⟩ := ramseyExists_iff.mp h
      have h01 := (hcl 0 1 Nat.zero_lt_one).1 Nat.zero_lt_one
      exact lt_irrefl _ h01
  · intro hD
    rw [ramseyExists_iff]
    refine ⟨fun n i => -((n : ℤ) + 2) - (i.1 : ℤ), ?_, ?_⟩
    · intro n m h
      have h0 := congr_fun h ⟨0, by omega⟩
      simp only [Nat.cast_zero, sub_zero] at h0
      omega
    · intro n m _
      refine ⟨fun _ => ?_, fun i hi => ?_⟩
      · simp only [Nat.cast_zero, sub_zero]
        omega
      · have hsub : ((i.1 - 1 : ℕ) : ℤ) = (i.1 : ℤ) - 1 := by omega
        simp only [hsub]
        omega

/-- Cyclic Dependency over `ℝ` (`main.tex:469`) is satisfiable iff `2 ≤ D`. -/
theorem cyclicDependencyReal_iff (D : ℕ) :
    RamseyExists (cyclicDependencyRel (K := ℝ) D) ↔ 2 ≤ D := by
  constructor
  · intro h
    by_contra hlt
    have hcases : D = 0 ∨ D = 1 := by omega
    rcases hcases with rfl | rfl
    · exact not_ramseyExists_of_finite _ h
    · obtain ⟨a, _, hcl⟩ := ramseyExists_iff.mp h
      have h01 := (hcl 0 1 Nat.zero_lt_one).1 Nat.zero_lt_one
      exact lt_irrefl _ h01
  · intro hD
    rw [ramseyExists_iff]
    refine ⟨fun n i => -((n : ℝ) + 2) - (i.1 : ℝ), ?_, ?_⟩
    · intro n m h
      have h0 := congr_fun h ⟨0, by omega⟩
      simp only [Nat.cast_zero, sub_zero] at h0
      have hEq : (n : ℝ) = (m : ℝ) := by linarith
      exact Nat.cast_injective hEq
    · intro n m _
      refine ⟨fun _ => ?_, fun i hi => ?_⟩
      · have hD1 : (1 : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ D - 1 by omega)
        simp only [Nat.cast_zero, sub_zero]
        linarith
      · have hsub : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
          have : (i.1 - 1) + 1 = i.1 := Nat.sub_add_cancel hi
          have hR : ((i.1 - 1 : ℕ) : ℝ) + 1 = (i.1 : ℝ) := by exact_mod_cast this
          linarith
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hiR : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi
        simp only [hsub]
        linarith

/-- Bounding Box (`main.tex:470`) is unsatisfiable over any linear order (in particular `ℤ` and `ℝ`)
for every dimension `D : ℕ`. -/
theorem not_boundingBox {K : Type*} [LinearOrder K] (D : ℕ) :
    ¬ ∃ z₁ z₂ : Fin D → K, RamseyExists (boundingBoxRel z₁ z₂) := by
  rintro ⟨z₁, z₂, hram⟩
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact not_ramseyExists_of_finite _ hram
  · obtain ⟨a, _, hcl⟩ := ramseyExists_iff.mp hram
    have h01 := (hcl 0 1 (by omega)) ⟨0, hD⟩
    have h12 := (hcl 1 2 (by omega)) ⟨0, hD⟩
    exact lt_asymm h01.2.1 h12.1

/-- Bounding Box over `ℤ` (`main.tex:470`) is unsatisfiable for every `D`. -/
theorem not_boundingBoxInt (D : ℕ) :
    ¬ ∃ z₁ z₂ : Fin D → ℤ, RamseyExists (boundingBoxRel z₁ z₂) :=
  not_boundingBox D

/-- Bounding Box over `ℝ` (`main.tex:470`) is unsatisfiable for every `D`. -/
theorem not_boundingBoxReal (D : ℕ) :
    ¬ ∃ z₁ z₂ : Fin D → ℝ, RamseyExists (boundingBoxRel z₁ z₂) :=
  not_boundingBox D

/-- Comparison real formula (`main.tex:588`, Table 1 `average_eq_real`) is satisfiable iff
`1 ≤ D`. -/
theorem comparisonRealGe_iff (D : ℕ) :
    RamseyExists (comparisonAverageGeReal D) ↔ 1 ≤ D := by
  constructor
  · intro h
    by_contra hlt
    have h0 : D = 0 := by omega
    subst h0
    exact not_ramseyExists_of_finite _ h
  · intro hD
    exact (averageReal_iff D).mpr hD |>.mono fun x y h i => by
      have hi := h i
      simp only [nsmul_eq_mul] at hi
      exact le_of_lt hi

/-- Table 1 (`main.tex:604`): `average_eq_real` for `D = 100` is satisfiable (`Sat`). -/
theorem comparisonRealGe_100 : RamseyExists (comparisonAverageGeReal 100) :=
  (comparisonRealGe_iff 100).mpr (by omega)

/-- Comparison integer formula (`main.tex:589`, Table 1 `linear_average_eq_int`) is unsatisfiable
for every dimension `D : ℕ`. -/
theorem not_comparisonIntEq (D : ℕ) :
    ¬ RamseyExists (comparisonAverageEqInt D) := by
  intro hram
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact not_ramseyExists_of_finite _ hram
  · obtain ⟨a, ha, hcl⟩ := ramseyExists_iff.mp hram
    have h01 := hcl 0 1 (by omega)
    have h12 := hcl 1 2 (by omega)
    have hsum1 : (D : ℤ) * (∑ j : Fin D, a 1 j) = (D : ℤ) * (∑ j : Fin D, a 0 j) := by
      calc
        (D : ℤ) * (∑ j : Fin D, a 1 j) = ∑ j : Fin D, (D : ℤ) * a 1 j := Finset.mul_sum ..
        _ = ∑ _j : Fin D, ∑ r : Fin D, a 0 r := Finset.sum_congr rfl fun j _ => h01 j
        _ = (D : ℤ) * (∑ r : Fin D, a 0 r) := by simp
    have hDne : (D : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hD.ne'
    have hsumEq : ∑ j : Fin D, a 1 j = ∑ j : Fin D, a 0 j := mul_left_cancel₀ hDne hsum1
    have ha12 : a 1 = a 2 := by
      funext i
      have h1 := h01 i
      have h2 := h12 i
      rw [hsumEq] at h2
      exact mul_left_cancel₀ hDne (h1.trans h2.symm)
    exact absurd (ha ha12) (by omega)

/-- Table 1 (`main.tex:602`): `linear_average_eq_int` for `D = 100` is unsatisfiable (`Unsat`). -/
theorem not_comparisonIntEq_100 : ¬ RamseyExists (comparisonAverageEqInt 100) :=
  not_comparisonIntEq 100

end Papers.arxiv_2511_05323
