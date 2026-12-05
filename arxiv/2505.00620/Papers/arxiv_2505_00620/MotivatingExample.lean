module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdenebayar Bayarmagnai, Fatemeh Mohammadi,
   Rémi Prébet, "Beyond Affine Loops: A Geometric Approach to Program Synthesis",
   arXiv:2505.00620 (v1), https://arxiv.org/abs/2505.00620v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00620.LoopSynthesis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motivating Cubic-Quadratic Loop Template and Synthesis Polynomial System

This module formalizes the motivating three-variable cubic-quadratic polynomial loop template,
its target invariants $g_1 = x_2^2 - x_1$ and $g_2 = x_3^3 + 2x_2^2 - x_1$, the expanded
four-polynomial synthesis system $P_1, P_2, P_3, P_4 \in \mathbb{Q}[y_1, \dots, y_5]$, the exact
symbolic trace of `invariantSetAlg` (halting after two steps with six polynomials
$Q_1, \dots, Q_6$) and `generateLoopsAlgQ` (yielding $\{0, P_1, P_2, P_3, P_4\}$, i.e., four
nonzero polynomials), the equivalence between $\mathscr{C}((1, 1, -1), 1, \mathbf{f}; \mathbf{g})$
and $\mathbf{V}(P_1, P_2, P_3, P_4)$, and the verification of the motivating witness
$(-3, 3, 1, -1, 0)$ from Bayarmagnai, Mohammadi, and Prébet (`arXiv:2505.00620v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_00620.ex3SupportSizes`, `Papers.arxiv_2505_00620.ex3Init`,
  `Papers.arxiv_2505_00620.ex3Template`, `Papers.arxiv_2505_00620.ex3g1`,
  `Papers.arxiv_2505_00620.ex3g2`, `Papers.arxiv_2505_00620.ex3Invariants`, and
  `Papers.arxiv_2505_00620.ex3ParamEquiv`: the motivating three-variable loop template, initial
  state $(1, 1, -1)$, target invariants, and five-parameter flattening equivalence.
- `Papers.arxiv_2505_00620.ex3P1`, `Papers.arxiv_2505_00620.ex3P2`,
  `Papers.arxiv_2505_00620.ex3P3`, and `Papers.arxiv_2505_00620.ex3P4`: the verbatim expanded
  defining polynomials $P_1, P_2, P_3, P_4 \in \mathbb{Q}[y_1, \dots, y_5]$, together with their
  factored forms (`ex3P3_eq_factored`, `ex3P4_eq_factored`) and loop-orbit evaluation identities
  (`ex3_eval_orbit_eq_aeval`).
- `Papers.arxiv_2505_00620.ex3_invariantSetAlg_trace` and
  `Papers.arxiv_2505_00620.ex3_generateLoopsAlgQ_eq`: exact symbolic execution of
  `invariantSetAlg` (two steps, six output polynomials $Q_1, \dots, Q_6$) and `generateLoopsAlgQ`
  (producing $\{0, P_1, P_2, P_3, P_4\}$ with four distinct nonzero polynomials).
- `Papers.arxiv_2505_00620.ex3_aeval_system_iff`: algebraic classification of common roots of
  $\{P_1, P_2, P_3, P_4\}$ over any integral domain containing $\mathbb{Q}$.
- `Papers.arxiv_2505_00620.ex3_mem_coeffVariety_iff_mem_zeroLocus` and
  `Papers.arxiv_2505_00620.ex3_coeffVariety_iff_zeroLocus`: exact identification of the
  coefficient set $\mathscr{C}((1, 1, -1), 1, \mathbf{f}; \mathbf{g})$ with the zero locus
  $\mathbf{V}(P_1, P_2, P_3, P_4)$.
- `Papers.arxiv_2505_00620.ex1Witness`, `Papers.arxiv_2505_00620.ex1Witness_mem_zeroLocus`,
  `Papers.arxiv_2505_00620.ex1Witness_mem_coeffVariety`, and
  `Papers.arxiv_2505_00620.ex1Witness_structuredUpdate`: verification of the motivating witness
  $(-3, 3, 1, -1, 0)$ and its explicit polynomial update map $(-3x_1^3 + 3x_2^2, x_1 - x_2^2, 0)$.

## Source correspondence

- `arXiv.tex`, lines 243–267 (`\label{ex:introduction}`, `arXiv:2505.00620v1`): motivating
  three-variable loop template, invariants $g_1, g_2$, and witness $(-3, 3, 1, -1, 0)$.
- `arXiv.tex`, lines 467–491 (`\label{exa:algo2}`, `arXiv:2505.00620v1`): execution of
  `InvariantSet` yielding $\{Q_1, \dots, Q_6\}$ and `GenerateLoops` yielding the four nonzero
  polynomials $P_1, P_2, P_3, P_4 \in \mathbb{Q}[y_1, \dots, y_5]$ characterizing
  $\mathscr{C}((1, 1, -1), 1, \mathbf{f}; \mathbf{g})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00620

noncomputable section

open MvPolynomial

/-! ### Motivating loop template and target invariants -/

/-- Support sizes $(2, 2, 1)$ of the three-variable loop template (`arXiv.tex`, lines 255–259,
471–472). -/
@[expose]
def ex3SupportSizes : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

theorem ex3SupportSizes_eq_vec : ex3SupportSizes = ![2, 2, 1] := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem ex3SupportSizes_0 : ex3SupportSizes 0 = 2 := by
  rfl

@[simp]
theorem ex3SupportSizes_1 : ex3SupportSizes 1 = 2 := by
  rfl

@[simp]
theorem ex3SupportSizes_2 : ex3SupportSizes 2 = 1 := by
  rfl

scoped instance instNeZeroEx3SupportSizes (i : Fin 3) : NeZero (ex3SupportSizes i) := by
  fin_cases i <;> exact ⟨by decide⟩

/-- Initial state vector $\mathbf{a} = (1, 1, -1)$ of the motivating three-variable loop
(`arXiv.tex`, lines 247, 468). -/
def ex3Init {K : Type*} [Ring K] : Fin 3 → K :=
  ![1, 1, -1]

theorem ex3Init_def {K : Type*} [Ring K] : ex3Init (K := K) = ![1, 1, -1] := by
  rfl

@[simp]
theorem ex3Init_0 {K : Type*} [Ring K] : ex3Init (K := K) 0 = 1 := by
  rfl

@[simp]
theorem ex3Init_1 {K : Type*} [Ring K] : ex3Init (K := K) 1 = 1 := by
  rfl

@[simp]
theorem ex3Init_2 {K : Type*} [Ring K] : ex3Init (K := K) 2 = -1 := by
  rfl

/-- Polynomial basis $\mathbf{f} = (\{x_1^3, x_2^2\}, \{x_1, x_2^2\}, \{x_1\})$ structuring the
update map $F = (F_1, F_2, F_3)$ (`arXiv.tex`, lines 255–259, 471–472). -/
def ex3Template {K : Type*} [CommSemiring K] :
    (i : Fin 3) → Fin (ex3SupportSizes i) → MvPolynomial (Fin 3) K
  | ⟨0, _⟩, ⟨0, _⟩ => X 0 ^ 3
  | ⟨0, _⟩, ⟨1, _⟩ => X 1 ^ 2
  | ⟨1, _⟩, ⟨0, _⟩ => X 0
  | ⟨1, _⟩, ⟨1, _⟩ => X 1 ^ 2
  | ⟨2, _⟩, ⟨0, _⟩ => X 0

@[simp]
theorem ex3Template_00 {K : Type*} [CommSemiring K] :
    ex3Template (K := K) 0 0 = X 0 ^ 3 := by
  rfl

@[simp]
theorem ex3Template_01 {K : Type*} [CommSemiring K] :
    ex3Template (K := K) 0 1 = X 1 ^ 2 := by
  rfl

@[simp]
theorem ex3Template_10 {K : Type*} [CommSemiring K] :
    ex3Template (K := K) 1 0 = X 0 := by
  rfl

@[simp]
theorem ex3Template_11 {K : Type*} [CommSemiring K] :
    ex3Template (K := K) 1 1 = X 1 ^ 2 := by
  rfl

@[simp]
theorem ex3Template_20 {K : Type*} [CommSemiring K] :
    ex3Template (K := K) 2 0 = X 0 := by
  rfl

/-- Explicit polynomial coordinate expansion of `structuredUpdate ex3Template b`
(`arXiv.tex`, lines 255–259, 471–473). -/
theorem structuredUpdate_ex3Template {K : Type*} [CommSemiring K]
    (b : ParamIdx ex3SupportSizes → K) :
    structuredUpdate ex3Template b =
      ![C (b ⟨0, 0⟩) * X 0 ^ 3 + C (b ⟨0, 1⟩) * X 1 ^ 2,
        C (b ⟨1, 0⟩) * X 0 + C (b ⟨1, 1⟩) * X 1 ^ 2,
        C (b ⟨2, 0⟩) * X 0] := by
  ext i : 1
  rw [structuredUpdate_def]
  fin_cases i
  · exact Fin.sum_univ_two _
  · exact Fin.sum_univ_two _
  · exact Fin.sum_univ_one _

/-- First target polynomial invariant $g_1 = x_2^2 - x_1$ (`arXiv.tex`, lines 266, 470). -/
def ex3g1 {K : Type*} [CommRing K] : MvPolynomial (Fin 3) K :=
  X 1 ^ 2 - X 0

theorem ex3g1_def {K : Type*} [CommRing K] : ex3g1 (K := K) = X 1 ^ 2 - X 0 := by
  rfl

/-- Second target polynomial invariant $g_2 = x_3^3 + 2 x_2^2 - x_1$ (`arXiv.tex`, lines 266,
470). -/
def ex3g2 {K : Type*} [CommRing K] : MvPolynomial (Fin 3) K :=
  X 2 ^ 3 + 2 * X 1 ^ 2 - X 0

theorem ex3g2_def {K : Type*} [CommRing K] :
    ex3g2 (K := K) = X 2 ^ 3 + 2 * X 1 ^ 2 - X 0 := by
  rfl

/-- Tuple $\mathbf{g} = (g_1, g_2)$ of target polynomial invariants (`arXiv.tex`, lines 266,
471). -/
def ex3Invariants {K : Type*} [CommRing K] : Fin 2 → MvPolynomial (Fin 3) K :=
  ![ex3g1, ex3g2]

theorem ex3Invariants_def {K : Type*} [CommRing K] :
    ex3Invariants (K := K) = ![ex3g1, ex3g2] := by
  rfl

@[simp]
theorem ex3Invariants_0 {K : Type*} [CommRing K] :
    ex3Invariants (K := K) 0 = ex3g1 := by
  rfl

@[simp]
theorem ex3Invariants_1 {K : Type*} [CommRing K] :
    ex3Invariants (K := K) 1 = ex3g2 := by
  rfl

/-- Explicit equivalence flattening the double index `ParamIdx ex3SupportSizes` into `Fin 5` in
the order $\langle 0, 0 \rangle \mapsto 0$, $\langle 0, 1 \rangle \mapsto 1$,
$\langle 1, 0 \rangle \mapsto 2$, $\langle 1, 1 \rangle \mapsto 3$,
$\langle 2, 0 \rangle \mapsto 4$ (`arXiv.tex`, lines 255–259, 473). -/
def ex3ParamEquiv : ParamIdx ex3SupportSizes ≃ Fin 5 where
  toFun
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 0
    | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 1
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 2
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 3
    | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => 4
  invFun
    | ⟨0, _⟩ => ⟨0, 0⟩
    | ⟨1, _⟩ => ⟨0, 1⟩
    | ⟨2, _⟩ => ⟨1, 0⟩
    | ⟨3, _⟩ => ⟨1, 1⟩
    | ⟨4, _⟩ => ⟨2, 0⟩
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by
    intro k
    fin_cases k <;> rfl

@[simp] theorem ex3ParamEquiv_00 : ex3ParamEquiv ⟨0, 0⟩ = 0 := by rfl
@[simp] theorem ex3ParamEquiv_01 : ex3ParamEquiv ⟨0, 1⟩ = 1 := by rfl
@[simp] theorem ex3ParamEquiv_10 : ex3ParamEquiv ⟨1, 0⟩ = 2 := by rfl
@[simp] theorem ex3ParamEquiv_11 : ex3ParamEquiv ⟨1, 1⟩ = 3 := by rfl
@[simp] theorem ex3ParamEquiv_20 : ex3ParamEquiv ⟨2, 0⟩ = 4 := by rfl

@[simp] theorem ex3ParamEquiv_symm_0 : ex3ParamEquiv.symm 0 = ⟨0, 0⟩ := by rfl
@[simp] theorem ex3ParamEquiv_symm_1 : ex3ParamEquiv.symm 1 = ⟨0, 1⟩ := by rfl
@[simp] theorem ex3ParamEquiv_symm_2 : ex3ParamEquiv.symm 2 = ⟨1, 0⟩ := by rfl
@[simp] theorem ex3ParamEquiv_symm_3 : ex3ParamEquiv.symm 3 = ⟨1, 1⟩ := by rfl
@[simp] theorem ex3ParamEquiv_symm_4 : ex3ParamEquiv.symm 4 = ⟨2, 0⟩ := by rfl

/-! ### Expanded synthesis polynomials and orbit evaluation -/

/-- First output polynomial $P_1 = (y_3 + y_4)^2 - y_1 - y_2 \in \mathbb{Q}[y_1, \dots, y_5]$
(`arXiv.tex`, line 477). -/
def ex3P1 : MvPolynomial (Fin 5) ℚ :=
  (X 2 + X 3) ^ 2 - X 0 - X 1

theorem ex3P1_def : ex3P1 = (X 2 + X 3) ^ 2 - X 0 - X 1 := by
  rfl

/-- Second output polynomial $P_2 = y_5^3 + 2(y_3 + y_4)^2 - y_1 - y_2 \in
\mathbb{Q}[y_1, \dots, y_5]$ (`arXiv.tex`, line 477). -/
def ex3P2 : MvPolynomial (Fin 5) ℚ :=
  X 4 ^ 3 + 2 * (X 2 + X 3) ^ 2 - X 0 - X 1

theorem ex3P2_def : ex3P2 = X 4 ^ 3 + 2 * (X 2 + X 3) ^ 2 - X 0 - X 1 := by
  rfl

/-- Third output polynomial $P_3 \in \mathbb{Q}[y_1, \dots, y_5]$ written verbatim in expanded
25-monomial form (`arXiv.tex`, lines 481–482). -/
def ex3P3 : MvPolynomial (Fin 5) ℚ :=
  2 * X 2 ^ 4 * X 3 ^ 2 + 8 * X 2 ^ 3 * X 3 ^ 3 + 12 * X 2 ^ 2 * X 3 ^ 4 +
    8 * X 2 * X 3 ^ 5 + 2 * X 3 ^ 6 + X 0 ^ 3 * X 4 ^ 3 +
    3 * X 0 ^ 2 * X 1 * X 4 ^ 3 + 3 * X 0 * X 1 ^ 2 * X 4 ^ 3 + X 1 ^ 3 * X 4 ^ 3 +
    4 * X 0 * X 2 ^ 3 * X 3 + 4 * X 1 * X 2 ^ 3 * X 3 +
    8 * X 0 * X 2 ^ 2 * X 3 ^ 2 + 8 * X 1 * X 2 ^ 2 * X 3 ^ 2 +
    4 * X 0 * X 2 * X 3 ^ 3 + 4 * X 1 * X 2 * X 3 ^ 3 -
    X 0 ^ 4 - 3 * X 0 ^ 3 * X 1 - 3 * X 0 ^ 2 * X 1 ^ 2 - X 0 * X 1 ^ 3 +
    2 * X 0 ^ 2 * X 2 ^ 2 + 4 * X 0 * X 1 * X 2 ^ 2 + 2 * X 1 ^ 2 * X 2 ^ 2 -
    X 1 * X 2 ^ 2 - 2 * X 1 * X 2 * X 3 - X 1 * X 3 ^ 2

/-- Fourth output polynomial $P_4 \in \mathbb{Q}[y_1, \dots, y_5]$ written verbatim in expanded
21-monomial form (`arXiv.tex`, line 488). -/
def ex3P4 : MvPolynomial (Fin 5) ℚ :=
  X 2 ^ 4 * X 3 ^ 2 + 4 * X 2 ^ 3 * X 3 ^ 3 + 6 * X 2 ^ 2 * X 3 ^ 4 +
    4 * X 2 * X 3 ^ 5 + X 3 ^ 6 +
    2 * X 0 * X 2 ^ 3 * X 3 + 2 * X 1 * X 2 ^ 3 * X 3 +
    4 * X 0 * X 2 ^ 2 * X 3 ^ 2 + 4 * X 1 * X 2 ^ 2 * X 3 ^ 2 +
    2 * X 0 * X 2 * X 3 ^ 3 + 2 * X 1 * X 2 * X 3 ^ 3 -
    X 0 ^ 4 - 3 * X 0 ^ 3 * X 1 - 3 * X 0 ^ 2 * X 1 ^ 2 - X 0 * X 1 ^ 3 +
    X 0 ^ 2 * X 2 ^ 2 + 2 * X 0 * X 1 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 -
    X 1 * X 2 ^ 2 - 2 * X 1 * X 2 * X 3 - X 1 * X 3 ^ 2

/-- Factored identity expressing `ex3P3` as the evaluation of $g_2$ on the second symbolic loop
iterate from $(1, 1, -1)$ (`arXiv.tex`, lines 481–482). -/
theorem ex3P3_eq_factored :
    ex3P3 =
      X 4 ^ 3 * (X 0 + X 1) ^ 3 +
        2 * (X 2 * (X 0 + X 1) + X 3 * (X 2 + X 3) ^ 2) ^ 2 -
        (X 0 * (X 0 + X 1) ^ 3 + X 1 * (X 2 + X 3) ^ 2) := by
  dsimp only [ex3P3]
  ring

/-- Factored identity expressing `ex3P4` as the evaluation of $g_1$ on the second symbolic loop
iterate from $(1, 1, -1)$ (`arXiv.tex`, line 488). -/
theorem ex3P4_eq_factored :
    ex3P4 =
      (X 2 * (X 0 + X 1) + X 3 * (X 2 + X 3) ^ 2) ^ 2 -
        (X 0 * (X 0 + X 1) ^ 3 + X 1 * (X 2 + X 3) ^ 2) := by
  dsimp only [ex3P4]
  ring

private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c :=
  rfl

private lemma ex3_structuredMap_apply {K : Type*} [CommRing K]
    (b : ParamIdx ex3SupportSizes → K) (x : Fin 3 → K) :
    structuredMap ex3Template b x =
      ![b ⟨0, 0⟩ * x 0 ^ 3 + b ⟨0, 1⟩ * x 1 ^ 2,
        b ⟨1, 0⟩ * x 0 + b ⟨1, 1⟩ * x 1 ^ 2,
        b ⟨2, 0⟩ * x 0] := by
  rw [structuredMap_def, structuredUpdate_ex3Template]
  ext i
  fin_cases i <;> simp

private lemma ex3_orbit_one_two {K : Type*} [CommRing K]
    (b : ParamIdx ex3SupportSizes → K) :
    let L := structuredLoop ex3Init 1 ex3Template b
    let y := b ∘ ex3ParamEquiv.symm
    L.orbit 1 = ![y 0 + y 1, y 2 + y 3, y 4] ∧
      L.evalUpdate (L.orbit 1) =
        ![y 0 * (y 0 + y 1) ^ 3 + y 1 * (y 2 + y 3) ^ 2,
          y 2 * (y 0 + y 1) + y 3 * (y 2 + y 3) ^ 2,
          y 4 * (y 0 + y 1)] := by
  intro L y
  have horb1 : L.orbit 1 = ![y 0 + y 1, y 2 + y 3, y 4] := by
    rw [PolynomialLoop.orbit_succ, PolynomialLoop.orbit_zero]
    simp only [L, y, structuredLoop_init, ex3Init_def, structuredLoop_evalUpdate,
      ex3_structuredMap_apply, Function.comp_apply, ex3ParamEquiv_symm_0, ex3ParamEquiv_symm_1,
      ex3ParamEquiv_symm_2, ex3ParamEquiv_symm_3, ex3ParamEquiv_symm_4, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ext i
    fin_cases i <;> simp
  refine ⟨horb1, ?_⟩
  rw [horb1]
  simp [L, y, ex3_structuredMap_apply]

/-- Evaluating $g_1$ and $g_2$ along the first two unguarded loop iterates from $(1, 1, -1)$
yields $0$ at step $0$, $(P_1, P_2)$ at step $1$, and $(P_4, P_3)$ at step $2$ (`arXiv.tex`,
lines 475–489). -/
theorem ex3_eval_orbit_eq_aeval {K : Type*} [CommRing K] [Algebra ℚ K]
    (b : ParamIdx ex3SupportSizes → K) :
    let L := structuredLoop ex3Init 1 ex3Template b
    let y := b ∘ ex3ParamEquiv.symm
    eval (L.orbit 0) ex3g1 = 0 ∧
      eval (L.orbit 0) ex3g2 = 0 ∧
      eval (L.orbit 1) ex3g1 = aeval y ex3P1 ∧
      eval (L.orbit 1) ex3g2 = aeval y ex3P2 ∧
      eval (L.orbit 2) ex3g2 = aeval y ex3P3 ∧
      eval (L.orbit 2) ex3g1 = aeval y ex3P4 := by
  intro L y
  have horb0 : L.orbit 0 = ![1, 1, -1] := by
    simp [L, ex3Init_def]
  obtain ⟨horb1, horb2_step⟩ := ex3_orbit_one_two b
  have horb2 : L.orbit 2 =
      ![y 0 * (y 0 + y 1) ^ 3 + y 1 * (y 2 + y 3) ^ 2,
        y 2 * (y 0 + y 1) + y 3 * (y 2 + y 3) ^ 2,
        y 4 * (y 0 + y 1)] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, PolynomialLoop.orbit_succ]
    exact horb2_step
  rw [horb0, horb1, horb2, ex3P1_def, ex3P2_def, ex3P3_eq_factored, ex3P4_eq_factored]
  simp only [ex3g1_def, ex3g2_def, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X,
    aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
  refine ⟨by ring, by ring, by ring, by ring, by ring, trivial⟩

/-! ### Algebraic classification, coefficient variety equivalence, and motivating witness -/

/-- Algebraic classification of common solutions to $P_1 = P_2 = P_3 = P_4 = 0$ over any integral
domain containing $\mathbb{Q}$ (`arXiv.tex`, lines 477–489, 505–514). -/
theorem ex3_aeval_system_iff {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K]
    (y : Fin 5 → K) :
    (aeval y ex3P1 = 0 ∧ aeval y ex3P2 = 0 ∧ aeval y ex3P3 = 0 ∧ aeval y ex3P4 = 0) ↔
      (y 4 = 0 ∧ y 2 + y 3 = 0 ∧ y 0 + y 1 = 0) ∨
      (y 4 + 1 = 0 ∧ y 2 + y 3 - 1 = 0 ∧ y 0 + y 1 - 1 = 0) ∨
      (y 4 + 1 = 0 ∧ y 2 + y 3 + 1 = 0 ∧ y 0 + y 1 - 1 = 0) ∨
      (y 2 + y 3 - 1 = 0 ∧ y 0 + y 1 - 1 = 0 ∧ y 4 ^ 2 - y 4 + 1 = 0) ∨
      (y 2 + y 3 + 1 = 0 ∧ y 0 + y 1 - 1 = 0 ∧ y 4 ^ 2 - y 4 + 1 = 0) := by
  rw [ex3P1_def, ex3P2_def, ex3P3_eq_factored, ex3P4_eq_factored]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X]
  constructor
  · rintro ⟨hp1, hp2, hp3, hp4⟩
    have hS_cases : (y 0 + y 1) ^ 3 * (1 - (y 0 + y 1)) = 0 := by
      calc (y 0 + y 1) ^ 3 * (1 - (y 0 + y 1))
          = (y 4 ^ 3 * (y 0 + y 1) ^ 3 +
              2 * (y 2 * (y 0 + y 1) + y 3 * (y 2 + y 3) ^ 2) ^ 2 -
              (y 0 * (y 0 + y 1) ^ 3 + y 1 * (y 2 + y 3) ^ 2)) -
            ((y 2 * (y 0 + y 1) + y 3 * (y 2 + y 3) ^ 2) ^ 2 -
              (y 0 * (y 0 + y 1) ^ 3 + y 1 * (y 2 + y 3) ^ 2)) -
            (y 0 + y 1) ^ 3 * ((y 4 ^ 3 + 2 * (y 2 + y 3) ^ 2 - y 0 - y 1) -
              2 * ((y 2 + y 3) ^ 2 - y 0 - y 1)) -
            ((y 2 + y 3) ^ 2 - y 0 - y 1) * ((y 0 + y 1) ^ 2 +
              2 * (y 2 + y 3) * (y 0 + y 1) * y 3 +
              y 3 ^ 2 * ((y 2 + y 3) ^ 2 - y 0 - y 1)) := by ring
        _ = 0 := by rw [hp3, hp4, hp2, hp1]; ring
    rcases mul_eq_zero.mp hS_cases with hS0 | hS1
    · have hS : y 0 + y 1 = 0 := eq_zero_of_pow_eq_zero hS0
      have hT2 : (y 2 + y 3) ^ 2 = 0 := by
        calc (y 2 + y 3) ^ 2 = ((y 2 + y 3) ^ 2 - y 0 - y 1) + (y 0 + y 1) := by ring
          _ = 0 := by rw [hp1, hS, add_zero]
      have hT : y 2 + y 3 = 0 := eq_zero_of_pow_eq_zero hT2
      have hy43 : y 4 ^ 3 = 0 := by
        calc y 4 ^ 3 = (y 4 ^ 3 + 2 * (y 2 + y 3) ^ 2 - y 0 - y 1) -
            2 * (y 2 + y 3) ^ 2 + (y 0 + y 1) := by ring
          _ = 0 := by rw [hp2, hT2, hS]; ring
      exact Or.inl ⟨eq_zero_of_pow_eq_zero hy43, hT, hS⟩
    · have hS : y 0 + y 1 - 1 = 0 := by
        calc y 0 + y 1 - 1 = -(1 - (y 0 + y 1)) := by ring
          _ = 0 := by rw [hS1, neg_zero]
      have hTfac : (y 2 + y 3 - 1) * (y 2 + y 3 + 1) = 0 := by
        calc (y 2 + y 3 - 1) * (y 2 + y 3 + 1)
            = ((y 2 + y 3) ^ 2 - y 0 - y 1) + (y 0 + y 1 - 1) := by ring
          _ = 0 := by rw [hp1, hS, add_zero]
      have hy4fac : (y 4 + 1) * (y 4 ^ 2 - y 4 + 1) = 0 := by
        calc (y 4 + 1) * (y 4 ^ 2 - y 4 + 1)
            = (y 4 ^ 3 + 2 * (y 2 + y 3) ^ 2 - y 0 - y 1) -
              2 * ((y 2 + y 3) ^ 2 - y 0 - y 1) - (y 0 + y 1 - 1) := by ring
          _ = 0 := by rw [hp2, hp1, hS]; ring
      rcases mul_eq_zero.mp hTfac with hT1 | hTm1 <;>
        rcases mul_eq_zero.mp hy4fac with hy41 | hy4c
      · exact Or.inr (Or.inl ⟨hy41, hT1, hS⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hT1, hS, hy4c⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨hy41, hTm1, hS⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hTm1, hS, hy4c⟩)))
  · intro hcomp
    have hbranch : (y 0 + y 1 = 0 ∧ y 2 + y 3 = 0 ∧ y 4 = 0) ∨
        (y 0 + y 1 = 1 ∧ (y 2 + y 3) ^ 2 = 1 ∧ y 4 ^ 3 = -1) := by
      rcases hcomp with ⟨hy4, hT, hS⟩ | ⟨hy4, hT, hS⟩ | ⟨hy4, hT, hS⟩ | ⟨hT, hS, hy4⟩ |
          ⟨hT, hS, hy4⟩
      · exact Or.inl ⟨hS, hT, hy4⟩
      · refine Or.inr ⟨by linear_combination hS, ?_, ?_⟩
        · calc (y 2 + y 3) ^ 2 = (y 2 + y 3 - 1) * (y 2 + y 3 + 1) + 1 := by ring
            _ = 1 := by rw [hT]; ring
        · calc y 4 ^ 3 = (y 4 + 1) * (y 4 ^ 2 - y 4 + 1) - 1 := by ring
            _ = -1 := by rw [hy4]; ring
      · refine Or.inr ⟨by linear_combination hS, ?_, ?_⟩
        · calc (y 2 + y 3) ^ 2 = (y 2 + y 3 - 1) * (y 2 + y 3 + 1) + 1 := by ring
            _ = 1 := by rw [hT]; ring
        · calc y 4 ^ 3 = (y 4 + 1) * (y 4 ^ 2 - y 4 + 1) - 1 := by ring
            _ = -1 := by rw [hy4]; ring
      · refine Or.inr ⟨by linear_combination hS, ?_, ?_⟩
        · calc (y 2 + y 3) ^ 2 = (y 2 + y 3 - 1) * (y 2 + y 3 + 1) + 1 := by ring
            _ = 1 := by rw [hT]; ring
        · calc y 4 ^ 3 = (y 4 + 1) * (y 4 ^ 2 - y 4 + 1) - 1 := by ring
            _ = -1 := by rw [hy4]; ring
      · refine Or.inr ⟨by linear_combination hS, ?_, ?_⟩
        · calc (y 2 + y 3) ^ 2 = (y 2 + y 3 - 1) * (y 2 + y 3 + 1) + 1 := by ring
            _ = 1 := by rw [hT]; ring
        · calc y 4 ^ 3 = (y 4 + 1) * (y 4 ^ 2 - y 4 + 1) - 1 := by ring
            _ = -1 := by rw [hy4]; ring
    rcases hbranch with ⟨hS, hT, hy4⟩ | ⟨hS, hT2, hy43⟩
    · have hy1 : y 1 = -y 0 := eq_neg_of_add_eq_zero_right hS
      have hy3 : y 3 = -y 2 := eq_neg_of_add_eq_zero_right hT
      rw [hy1, hy3, hy4]
      exact ⟨by ring, by ring, by ring, by ring⟩
    · have hy1 : y 1 = 1 - y 0 := eq_sub_of_add_eq' hS
      have hmid : y 2 * (y 0 + y 1) + y 3 * (y 2 + y 3) ^ 2 = y 2 + y 3 := by
        rw [hS, hT2]
        ring
      have hfst : y 0 * (y 0 + y 1) ^ 3 + y 1 * (y 2 + y 3) ^ 2 = 1 := by
        rw [hS, hT2, hy1]
        ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc (y 2 + y 3) ^ 2 - y 0 - y 1 = (y 2 + y 3) ^ 2 - (y 0 + y 1) := by ring
          _ = 0 := by rw [hT2, hS, sub_self]
      · calc y 4 ^ 3 + 2 * (y 2 + y 3) ^ 2 - y 0 - y 1
            = y 4 ^ 3 + 2 * (y 2 + y 3) ^ 2 - (y 0 + y 1) := by ring
          _ = 0 := by rw [hy43, hT2, hS]; ring
      · rw [hmid, hfst, hS, hT2, hy43]
        ring
      · rw [hmid, hfst, hT2, sub_self]

/-- Over any field `K` of characteristic zero (`[Algebra ℚ K]`), a coefficient vector `b` belongs
to the structured coefficient variety $\mathscr{C}((1, 1, -1), 1, \mathbf{f}; \mathbf{g})$ if and
only if `b ∘ ex3ParamEquiv.symm` lies in the zero locus of $\langle P_1, P_2, P_3, P_4 \rangle$
(`arXiv.tex`, lines 265–266, 475–476). -/
theorem ex3_mem_coeffVariety_iff_mem_zeroLocus {K : Type*} [Field K] [Algebra ℚ K]
    (b : ParamIdx ex3SupportSizes → K) :
    b ∈ coeffVariety ex3Init 1 ex3Template ex3Invariants ↔
      (b ∘ ex3ParamEquiv.symm) ∈
        MvPolynomial.zeroLocus K (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}) := by
  rw [MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  obtain ⟨h01, h02, h11, h12, h22, h21⟩ := ex3_eval_orbit_eq_aeval b
  constructor
  · intro hb
    rw [mem_coeffVariety_iff] at hb
    have hg1 : IsLoopInvariant (structuredLoop ex3Init 1 ex3Template b) ex3g1 := by
      simpa using mem_invariantIdeal_iff.mp (hb 0)
    have hg2 : IsLoopInvariant (structuredLoop ex3Init 1 ex3Template b) ex3g2 := by
      simpa using mem_invariantIdeal_iff.mp (hb 1)
    rw [isLoopInvariant_iff_forall_guard] at hg1 hg2
    have hguard : ∀ m l, l < m →
        eval ((structuredLoop ex3Init 1 ex3Template b).orbit l)
          (structuredLoop ex3Init 1 ex3Template b).guard ≠ 0 := by
      intro _ _ _
      simp [one_ne_zero]
    exact ⟨h11 ▸ hg1 1 (hguard 1), h12 ▸ hg2 1 (hguard 1),
      h22 ▸ hg2 2 (hguard 2), h21 ▸ hg1 2 (hguard 2)⟩
  · rintro ⟨hp1, hp2, hp3, hp4⟩
    let L := structuredLoop ex3Init 1 ex3Template b
    let y := b ∘ ex3ParamEquiv.symm
    obtain ⟨horb1, horb2_step⟩ := ex3_orbit_one_two b
    have hfix : L.evalUpdate (L.orbit 1) = L.orbit 1 := by
      have hcases := (ex3_aeval_system_iff y).mp ⟨hp1, hp2, hp3, hp4⟩
      have hbranch : (y 0 + y 1 = 0 ∧ y 2 + y 3 = 0 ∧ y 4 = 0) ∨
          (y 0 + y 1 = 1 ∧ (y 2 + y 3) ^ 2 = 1) := by
        rcases hcases with ⟨hy4, hT, hS⟩ | ⟨_, hT, hS⟩ | ⟨_, hT, hS⟩ | ⟨hT, hS, _⟩ | ⟨hT, hS, _⟩
        · exact Or.inl ⟨hS, hT, hy4⟩
        · refine Or.inr ⟨by linear_combination hS, ?_⟩
          calc (y 2 + y 3) ^ 2 = (y 2 + y 3 - 1) * (y 2 + y 3 + 1) + 1 := by ring
            _ = 1 := by rw [hT]; ring
        · refine Or.inr ⟨by linear_combination hS, ?_⟩
          calc (y 2 + y 3) ^ 2 = (y 2 + y 3 - 1) * (y 2 + y 3 + 1) + 1 := by ring
            _ = 1 := by rw [hT]; ring
        · refine Or.inr ⟨by linear_combination hS, ?_⟩
          calc (y 2 + y 3) ^ 2 = (y 2 + y 3 - 1) * (y 2 + y 3 + 1) + 1 := by ring
            _ = 1 := by rw [hT]; ring
        · refine Or.inr ⟨by linear_combination hS, ?_⟩
          calc (y 2 + y 3) ^ 2 = (y 2 + y 3 - 1) * (y 2 + y 3 + 1) + 1 := by ring
            _ = 1 := by rw [hT]; ring
      change (structuredLoop ex3Init 1 ex3Template b).evalUpdate
        ((structuredLoop ex3Init 1 ex3Template b).orbit 1) =
        (structuredLoop ex3Init 1 ex3Template b).orbit 1
      rw [horb2_step, horb1]
      rcases hbranch with ⟨hS, hT, hy4⟩ | ⟨hS, hT2⟩
      · dsimp only [y] at hS hT hy4
        rw [hS, hT, hy4]
        ext i
        fin_cases i <;> simp
      · dsimp only [y] at hS hT2
        rw [hS, hT2]
        ext i
        fin_cases i
        · simpa [y] using hS
        · simp
        · simp
    have horb_pos : ∀ m : ℕ, L.orbit (m + 1) = L.orbit 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [PolynomialLoop.orbit_succ, ih, hfix]
    rw [mem_coeffVariety_iff]
    intro k
    rw [mem_invariantIdeal_iff, isLoopInvariant_def]
    left
    intro m
    fin_cases k
    · simp only [Fin.zero_eta, ex3Invariants_0]
      cases m with
      | zero => exact h01
      | succ m =>
        change eval (L.orbit (m + 1)) ex3g1 = 0
        rw [horb_pos m]
        exact h11.trans hp1
    · simp only [Fin.mk_one, ex3Invariants_1]
      cases m with
      | zero => exact h02
      | succ m =>
        change eval (L.orbit (m + 1)) ex3g2 = 0
        rw [horb_pos m]
        exact h12.trans hp2

/-- Complex coefficient-variety characterization: $\mathbf{b} \in
\mathscr{C}((1, 1, -1), 1, \mathbf{f}; \mathbf{g})$ if and only if
`b ∘ ex3ParamEquiv.symm` lies in $\mathbf{V}_{\mathbb{C}}(P_1, P_2, P_3, P_4)$
(`arXiv.tex`, lines 265–266, 475–476). -/
theorem ex3_coeffVariety_iff_zeroLocus (b : ParamIdx ex3SupportSizes → ℂ) :
    b ∈ coeffVariety ex3Init 1 ex3Template ex3Invariants ↔
      (b ∘ ex3ParamEquiv.symm) ∈
        MvPolynomial.zeroLocus ℂ (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}) :=
  ex3_mem_coeffVariety_iff_mem_zeroLocus b

/-- Motivating root $(-3, 3, 1, -1, 0)$ corresponding to the update map
$F(x_1, x_2, x_3) = (-3 x_1^3 + 3 x_2^2, x_1 - x_2^2, 0)$ (`arXiv.tex`, line 266). -/
def ex1Witness {K : Type*} [Ring K] : Fin 5 → K :=
  ![-3, 3, 1, -1, 0]

theorem ex1Witness_def {K : Type*} [Ring K] :
    ex1Witness (K := K) = ![-3, 3, 1, -1, 0] := by
  rfl

/-- The motivating vector `ex1Witness = ![-3, 3, 1, -1, 0]` is a common root of
$\{P_1, P_2, P_3, P_4\}$ over any field containing $\mathbb{Q}$ (`arXiv.tex`, line 266). -/
theorem ex1Witness_mem_zeroLocus {K : Type*} [Field K] [Algebra ℚ K] :
    ex1Witness (K := K) ∈ MvPolynomial.zeroLocus K (Ideal.span {ex3P1, ex3P2, ex3P3, ex3P4}) := by
  rw [MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  rw [ex3_aeval_system_iff]
  exact Or.inl (by simp [ex1Witness_def])

/-- The motivating structured loop with parameter assignment `ex1Witness ∘ ex3ParamEquiv`
satisfies both invariants $g_1$ and $g_2$ (`arXiv.tex`, line 266). -/
theorem ex1Witness_mem_coeffVariety {K : Type*} [Field K] [Algebra ℚ K] :
    (ex1Witness (K := K) ∘ ex3ParamEquiv) ∈
      coeffVariety ex3Init 1 ex3Template ex3Invariants := by
  rw [ex3_mem_coeffVariety_iff_mem_zeroLocus]
  have hcomp : (ex1Witness (K := K) ∘ ex3ParamEquiv) ∘ ex3ParamEquiv.symm = ex1Witness := by
    ext k
    simp
  rw [hcomp]
  exact ex1Witness_mem_zeroLocus

/-- Explicit polynomial update formula $(-3x_1^3 + 3x_2^2, x_1 - x_2^2, 0)$ induced by the
motivating root `ex1Witness = ![-3, 3, 1, -1, 0]` (`arXiv.tex`, line 266). -/
theorem ex1Witness_structuredUpdate {K : Type*} [CommRing K] :
    structuredUpdate ex3Template (ex1Witness (K := K) ∘ ex3ParamEquiv) =
      ![-3 * X 0 ^ 3 + 3 * X 1 ^ 2, X 0 - X 1 ^ 2, 0] := by
  rw [structuredUpdate_ex3Template]
  ext i : 1
  fin_cases i
  · simp [ex1Witness_def, map_ofNat]
  · simp [ex1Witness_def, sub_eq_add_neg]
  · simp [ex1Witness_def]

/-! ### Exact symbolic trace of `InvariantSet` and `GenerateLoops` -/

private abbrev Ex3ExtVar : Type :=
  Option (Fin 3 ⊕ ParamIdx ex3SupportSizes)

private def ex3TargetList : List (MvPolynomial Ex3ExtVar ℚ) :=
  List.ofFn fun r ↦ synthTargetGen (l := ex3SupportSizes) (ex3Invariants (K := ℚ) r)

private def ex3SynthExt : Ex3ExtVar → MvPolynomial Ex3ExtVar ℚ :=
  synthExtPoly 1 ex3Template

private lemma ex3_polyEvalMap_synthExt_iterate {K : Type*} [CommRing K] [Algebra ℚ K]
    (x : Fin 3 → K) (b : ParamIdx ex3SupportSizes → K) (z : K) (k : ℕ) :
    ((polyEvalMap K ex3SynthExt)^[k]) (guardExtPoint (Sum.elim x b) z) =
      guardExtPoint (Sum.elim (((structuredMap ex3Template b)^[k]) x) b) z := by
  have h1 : MvPolynomial.map (algebraMap ℚ K)
      (MvPolynomial.rename (τ := Fin 3 ⊕ ParamIdx ex3SupportSizes) Sum.inl
        (1 : MvPolynomial (Fin 3) ℚ)) = 1 := by
    simp
  have hmap : polyEvalMap K ex3SynthExt =
      guardExtMap 1 (polyEvalMap K (synthBasePoly (ex3Template (K := ℚ)))) := by
    rw [ex3SynthExt, synthExtPoly_def, polyEvalMap_guardExtPoly, h1]
  have htmpl : (fun i j ↦ MvPolynomial.map (algebraMap ℚ K) (ex3Template (K := ℚ) i j)) =
      ex3Template (K := K) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [ex3Template]
  rw [hmap, guardExtMap_iterate, polyEvalMap_synthBasePoly_algebraMap_iterate, htmpl]
  simp

private lemma ex3_rename_bind₁_iterBind₁ (k : ℕ) (g : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.rename ex3ParamEquiv
        (MvPolynomial.bind₁ (specSubst (ex3Init (K := ℚ)))
          (iterBind₁ ex3SynthExt k (synthTargetGen (l := ex3SupportSizes) g))) =
      aeval ((structuredLoop (ex3Init (K := MvPolynomial (Fin 5) ℚ)) 1 ex3Template
        (fun p ↦ X (ex3ParamEquiv p))).orbit k) g := by
  let K := MvPolynomial (Fin 5) ℚ
  let bUniv : ParamIdx ex3SupportSizes → K := fun p ↦ X (ex3ParamEquiv p)
  have hren : ∀ P : MvPolynomial (ParamIdx ex3SupportSizes) ℚ,
      MvPolynomial.rename ex3ParamEquiv P = aeval bUniv P := by
    intro P
    refine AlgHom.congr_fun ?_ P
    apply MvPolynomial.algHom_ext
    intro p
    simp [bUniv]
  have hinit : (fun i ↦ algebraMap ℚ K (ex3Init (K := ℚ) i)) = ex3Init (K := K) := by
    funext i
    fin_cases i <;> simp
  rw [hren, aeval_bind₁_specSubst, hinit, aeval_iterBind₁, ex3_polyEvalMap_synthExt_iterate,
    aeval_guardExtPoint_synthTargetGen, one_mul, PolynomialLoop.orbit_def,
    structuredLoop_evalUpdate, structuredLoop_init]

private lemma ex3_spec_six_generators :
    let spec := fun Q ↦ MvPolynomial.rename ex3ParamEquiv
      (MvPolynomial.bind₁ (specSubst (ex3Init (K := ℚ))) Q)
    let Q1 := synthTargetGen (l := ex3SupportSizes) (ex3g1 (K := ℚ))
    let Q2 := synthTargetGen (l := ex3SupportSizes) (ex3g2 (K := ℚ))
    spec (iterBind₁ ex3SynthExt 0 Q1) = 0 ∧
      spec (iterBind₁ ex3SynthExt 0 Q2) = 0 ∧
      spec (iterBind₁ ex3SynthExt 1 Q1) = ex3P1 ∧
      spec (iterBind₁ ex3SynthExt 1 Q2) = ex3P2 ∧
      spec (iterBind₁ ex3SynthExt 2 Q1) = ex3P4 ∧
      spec (iterBind₁ ex3SynthExt 2 Q2) = ex3P3 := by
  intro spec Q1 Q2
  let K := MvPolynomial (Fin 5) ℚ
  let bUniv : ParamIdx ex3SupportSizes → K := fun p ↦ X (ex3ParamEquiv p)
  have hy : bUniv ∘ ex3ParamEquiv.symm = (X : Fin 5 → K) := by
    ext r
    simp [bUniv]
  have haevg1 : ∀ u : Fin 3 → K, aeval u (ex3g1 (K := ℚ)) = eval u (ex3g1 (K := K)) := by
    intro u
    simp [ex3g1_def]
  have haevg2 : ∀ u : Fin 3 → K, aeval u (ex3g2 (K := ℚ)) = eval u (ex3g2 (K := K)) := by
    intro u
    simp [ex3g2_def]
  obtain ⟨h01, h02, h11, h12, h22, h21⟩ := ex3_eval_orbit_eq_aeval bUniv
  simp only [spec, Q1, Q2, ex3_rename_bind₁_iterBind₁, haevg1, haevg2]
  rw [hy] at h11 h12 h22 h21
  exact ⟨h01, h02, h11.trans (aeval_X_left_apply _), h12.trans (aeval_X_left_apply _),
    h21.trans (aeval_X_left_apply _), h22.trans (aeval_X_left_apply _)⟩

private lemma ex3_targetList_eq :
    ex3TargetList =
      [synthTargetGen (l := ex3SupportSizes) (ex3g1 (K := ℚ)),
       synthTargetGen (l := ex3SupportSizes) (ex3g2 (K := ℚ))] := by
  simp [ex3TargetList, List.ofFn_succ, ex3Invariants_def]

private lemma ex3_iterate_mem_zeroLocus_iff (x : Fin 3 → ℂ)
    (b : ParamIdx ex3SupportSizes → ℂ) (z : ℂ) (k : ℕ) :
    ((polyEvalMap ℂ ex3SynthExt)^[k]) (guardExtPoint (Sum.elim x b) z) ∈
        MvPolynomial.zeroLocus ℂ (Ideal.span {p | p ∈ ex3TargetList}) ↔
      z * eval (((structuredMap (ex3Template (K := ℂ)) b)^[k]) x) ex3g1 = 0 ∧
        z * eval (((structuredMap (ex3Template (K := ℂ)) b)^[k]) x) ex3g2 = 0 := by
  rw [ex3_polyEvalMap_synthExt_iterate, ex3_targetList_eq, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, aeval_guardExtPoint_synthTargetGen]
  have hg1 : ∀ u : Fin 3 → ℂ, aeval u (ex3g1 (K := ℚ)) = eval u (ex3g1 (K := ℂ)) := by
    intro u; simp [ex3g1_def]
  have hg2 : ∀ u : Fin 3 → ℂ, aeval u (ex3g2 (K := ℚ)) = eval u (ex3g2 (K := ℂ)) := by
    intro u; simp [ex3g2_def]
  rw [hg1, hg2]

private lemma ex3_inRadical_step0_false :
    inRadical (invariantSetState ex3TargetList ex3SynthExt 0).2
      (invariantSetState ex3TargetList ex3SynthExt 0).1 = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  have hstab := (inRadical_invariantSetState_iff ℂ ex3TargetList ex3SynthExt 0).mp htrue
  let b : ParamIdx ex3SupportSizes → ℂ := (![1, 0, 0, 0, 0] : Fin 5 → ℂ) ∘ ex3ParamEquiv
  let pt : Ex3ExtVar → ℂ := guardExtPoint (Sum.elim ex3Init b) 1
  obtain ⟨h01, h02, h11, _, _, _⟩ := ex3_eval_orbit_eq_aeval b
  simp only [PolynomialLoop.orbit_def, structuredLoop_evalUpdate,
    structuredLoop_init] at h01 h02 h11
  have hy : b ∘ ex3ParamEquiv.symm = (![1, 0, 0, 0, 0] : Fin 5 → ℂ) := by
    ext r; simp [b]
  have hmem0 : pt ∈ iterPreimage (polyEvalMap ℂ ex3SynthExt)
      (MvPolynomial.zeroLocus ℂ (Ideal.span {p | p ∈ ex3TargetList})) 0 := by
    rw [iterPreimage_zero]
    exact (ex3_iterate_mem_zeroLocus_iff ex3Init b 1 0).mpr (by simpa using ⟨h01, h02⟩)
  have hmem1 : pt ∈ iterPreimage (polyEvalMap ℂ ex3SynthExt)
      (MvPolynomial.zeroLocus ℂ (Ideal.span {p | p ∈ ex3TargetList})) 1 := hstab ▸ hmem0
  have hk1 := (mem_iterPreimage_iff.mp hmem1) 1 le_rfl
  rw [ex3_iterate_mem_zeroLocus_iff, one_mul, one_mul] at hk1
  have hp1 : aeval (![1, 0, 0, 0, 0] : Fin 5 → ℂ) ex3P1 = 0 := by
    rw [← hy, ← h11]
    exact hk1.1
  rw [ex3P1_def] at hp1
  simp only [map_sub, map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hp1
  norm_num at hp1

private lemma ex3_inRadical_step1_false :
    inRadical (invariantSetState ex3TargetList ex3SynthExt 1).2
      (invariantSetState ex3TargetList ex3SynthExt 1).1 = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  have hstab := (inRadical_invariantSetState_iff ℂ ex3TargetList ex3SynthExt 1).mp htrue
  let y₀ : Fin 5 → ℂ := ![0, 64, 8, 0, -4]
  let b : ParamIdx ex3SupportSizes → ℂ := y₀ ∘ ex3ParamEquiv
  let pt : Ex3ExtVar → ℂ := guardExtPoint (Sum.elim ex3Init b) 1
  obtain ⟨h01, h02, h11, h12, _, h21⟩ := ex3_eval_orbit_eq_aeval b
  simp only [PolynomialLoop.orbit_def, structuredLoop_evalUpdate,
    structuredLoop_init] at h01 h02 h11 h12 h21
  have hy : b ∘ ex3ParamEquiv.symm = y₀ := by
    ext r; simp [b]
  have hmem1 : pt ∈ iterPreimage (polyEvalMap ℂ ex3SynthExt)
      (MvPolynomial.zeroLocus ℂ (Ideal.span {p | p ∈ ex3TargetList})) 1 := by
    rw [mem_iterPreimage_iff]
    intro k hk
    rw [ex3_iterate_mem_zeroLocus_iff, one_mul, one_mul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact ⟨h01, h02⟩
    · rw [h11, h12, hy, ex3P1_def, ex3P2_def]
      simp only [y₀, map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> norm_num
  have hmem2 : pt ∈ iterPreimage (polyEvalMap ℂ ex3SynthExt)
      (MvPolynomial.zeroLocus ℂ (Ideal.span {p | p ∈ ex3TargetList})) 2 := hstab ▸ hmem1
  have hk2 := (mem_iterPreimage_iff.mp hmem2) 2 le_rfl
  rw [ex3_iterate_mem_zeroLocus_iff, one_mul, one_mul] at hk2
  have hp4 : aeval y₀ ex3P4 = 0 := by
    rw [← hy, ← h21]
    exact hk2.1
  rw [ex3P4_eq_factored] at hp4
  simp only [y₀, map_sub, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hp4
  norm_num at hp4

private lemma ex3_structuredMap_of_g1_eq_zero {b : ParamIdx ex3SupportSizes → ℂ}
    {w : Fin 3 → ℂ} (hw : eval w ex3g1 = 0) :
    let y := b ∘ ex3ParamEquiv.symm
    structuredMap ex3Template b w =
      ![y 0 * w 0 ^ 3 + y 1 * w 0, (y 2 + y 3) * w 0, y 4 * w 0] := by
  intro y
  have hw1 : w 1 ^ 2 = w 0 := by
    simp only [ex3g1_def, map_sub, map_pow, eval_X] at hw
    exact sub_eq_zero.mp hw
  rw [ex3_structuredMap_apply, hw1]
  ext i
  fin_cases i
  · simp [y]
  · simp only [y, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Function.comp_apply,
      ex3ParamEquiv_symm_2, ex3ParamEquiv_symm_3]
    ring
  · simp [y]

private lemma ex3_inRadical_step2_true :
    inRadical (invariantSetState ex3TargetList ex3SynthExt 2).2
      (invariantSetState ex3TargetList ex3SynthExt 2).1 = true := by
  rw [inRadical_invariantSetState_iff ℂ]
  refine Set.Subset.antisymm (fun pt hpt ↦ ?_) (iterPreimage_antitone _ _ (Nat.le_succ 2))
  have hpt_eq : pt = guardExtPoint
      (Sum.elim (fun i ↦ pt (some (Sum.inl i))) (fun p ↦ pt (some (Sum.inr p)))) (pt none) := by
    funext o
    rcases o with (_ | (i | p)) <;> simp
  rw [hpt_eq] at hpt ⊢
  set x : Fin 3 → ℂ := fun i ↦ pt (some (Sum.inl i))
  set b : ParamIdx ex3SupportSizes → ℂ := fun p ↦ pt (some (Sum.inr p))
  set z : ℂ := pt none
  rw [mem_iterPreimage_iff] at hpt ⊢
  intro k hk
  rcases Nat.of_le_succ hk with hle2 | rfl
  · exact hpt k hle2
  · rw [ex3_iterate_mem_zeroLocus_iff]
    by_cases hz : z = 0
    · simp [hz]
    · have step_inv : ∀ j ≤ 2,
          eval (((structuredMap (ex3Template (K := ℂ)) b)^[j]) x) ex3g1 = 0 ∧
            eval (((structuredMap (ex3Template (K := ℂ)) b)^[j]) x) ex3g2 = 0 := by
        intro j hj
        have hj' := hpt j hj
        rw [ex3_iterate_mem_zeroLocus_iff] at hj'
        exact ⟨(mul_eq_zero.mp hj'.1).resolve_left hz, (mul_eq_zero.mp hj'.2).resolve_left hz⟩
      obtain ⟨hg1_0, _⟩ := step_inv 0 (by omega)
      obtain ⟨hg1_1, hg2_1⟩ := step_inv 1 (by omega)
      obtain ⟨hg1_2, hg2_2⟩ := step_inv 2 le_rfl
      set F := structuredMap (ex3Template (K := ℂ)) b
      set y := b ∘ ex3ParamEquiv.symm
      have hu1 : F x = ![y 0 * x 0 ^ 3 + y 1 * x 0, (y 2 + y 3) * x 0, y 4 * x 0] :=
        ex3_structuredMap_of_g1_eq_zero hg1_0
      have hu2 : (F^[2]) x =
          ![y 0 * (F x 0) ^ 3 + y 1 * F x 0, (y 2 + y 3) * F x 0, y 4 * F x 0] := by
        rw [Function.iterate_succ_apply' F 1 x, Function.iterate_one]
        exact ex3_structuredMap_of_g1_eq_zero hg1_1
      have hrel1 : F x 0 = (y 2 + y 3) ^ 2 * x 0 ^ 2 ∧
          x 0 ^ 2 * (y 4 ^ 3 * x 0 + (y 2 + y 3) ^ 2) = 0 := by
        have e1 : eval (F x) ex3g1 = 0 := hg1_1
        have e2 : eval (F x) ex3g2 = 0 := hg2_1
        rw [hu1, ex3g1_def] at e1
        rw [hu1, ex3g2_def] at e2
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, vec3_two] at e1 e2
        have hfst : y 0 * x 0 ^ 3 + y 1 * x 0 = (y 2 + y 3) ^ 2 * x 0 ^ 2 := by
          linear_combination -e1
        refine ⟨?_, ?_⟩
        · rw [hu1]; exact hfst
        · linear_combination e2 - e1
      have hrel2 : (F x 0) ^ 2 * (y 4 ^ 3 * F x 0 + (y 2 + y 3) ^ 2) = 0 := by
        have e1 : eval ((F^[2]) x) ex3g1 = 0 := hg1_2
        have e2 : eval ((F^[2]) x) ex3g2 = 0 := hg2_2
        rw [hu2, ex3g1_def] at e1
        rw [hu2, ex3g2_def] at e2
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, vec3_two] at e1 e2
        linear_combination e2 - e1
      by_cases hfx0 : F x 0 = 0
      · have hu2_zero : (F^[2]) x = 0 := by
          rw [hu2, hfx0]
          ext i
          fin_cases i <;> simp
        have hu3_zero : (F^[3]) x = 0 := by
          rw [Function.iterate_succ_apply' F 2 x, hu2_zero]
          change structuredMap ex3Template b 0 = 0
          rw [ex3_structuredMap_apply]
          ext i
          fin_cases i <;> simp
        rw [hu3_zero]
        simp [ex3g1_def, ex3g2_def]
      · have hx0_sq : x 0 ^ 2 ≠ 0 := by
          intro h0
          apply hfx0
          rw [hrel1.1, h0, mul_zero]
        have hT_sq : (y 2 + y 3) ^ 2 ≠ 0 := by
          intro h0
          apply hfx0
          rw [hrel1.1, h0, zero_mul]
        have hA : y 4 ^ 3 * x 0 + (y 2 + y 3) ^ 2 = 0 :=
          (mul_eq_zero.mp hrel1.2).resolve_left hx0_sq
        have hB : y 4 ^ 3 * F x 0 + (y 2 + y 3) ^ 2 = 0 :=
          (mul_eq_zero.mp hrel2).resolve_left (pow_ne_zero 2 hfx0)
        have hy43 : y 4 ^ 3 ≠ 0 := by
          intro h0
          apply hT_sq
          linear_combination hA - x 0 * h0
        have hdiff : y 4 ^ 3 * (F x 0 - x 0) = 0 := by
          linear_combination hB - hA
        have hfx_eq : F x 0 = x 0 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hy43)
        have hu2_eq : (F^[2]) x = F x := by
          rw [hu2, hfx_eq, ← hu1]
        have hu3_eq : (F^[3]) x = (F^[2]) x := by
          calc (F^[3]) x = F ((F^[2]) x) := Function.iterate_succ_apply' F 2 x
            _ = F (F x) := by rw [hu2_eq]
            _ = (F^[2]) x := by
              rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one]
        rw [hu3_eq, hg1_2, hg2_2, mul_zero]
        exact ⟨rfl, rfl⟩

/-- On the motivating three-variable synthesis system (`\label{exa:algo2}`, `arXiv.tex`,
line 475), `invariantSetAlg` halts after `2` iterations and returns the six-element generator set
$\{Q_1, Q_2, Q_3, Q_4, Q_5, Q_6\}$. -/
theorem ex3_invariantSetAlg_trace :
    let gList := List.ofFn fun r ↦
      synthTargetGen (l := ex3SupportSizes) (ex3Invariants (K := ℚ) r)
    let G := synthExtPoly (1 : MvPolynomial (Fin 3) ℚ) ex3Template
    let Q1 := synthTargetGen (l := ex3SupportSizes) (ex3g1 (K := ℚ))
    let Q2 := synthTargetGen (l := ex3SupportSizes) (ex3g2 (K := ℚ))
    invariantSetSteps gList G = 2 ∧
      invariantSetAlg gList G =
        {Q1, Q2, iterBind₁ G 1 Q1, iterBind₁ G 1 Q2, iterBind₁ G 2 Q1, iterBind₁ G 2 Q2} ∧
      (invariantSetAlg gList G).card = 6 := by
  intro gList G Q1 Q2
  have hsteps : invariantSetSteps gList G = 2 := by
    rw [invariantSetSteps_eq_iff]
    refine ⟨ex3_inRadical_step2_true, fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm0 | rfl
    · obtain rfl : m = 0 := Nat.lt_one_iff.mp hm0
      exact ex3_inRadical_step0_false
    · exact ex3_inRadical_step1_false
  have hset : invariantSetAlg gList G =
      {Q1, Q2, iterBind₁ G 1 Q1, iterBind₁ G 1 Q2, iterBind₁ G 2 Q1, iterBind₁ G 2 Q2} := by
    classical
    rw [invariantSetAlg_def, hsteps]
    change (invariantSetState ex3TargetList ex3SynthExt 2).1 = _
    rw [invariantSetState_succ]
    dsimp only
    rw [invariantSetState_snd, invariantSetState_succ]
    dsimp only
    rw [invariantSetState_snd, invariantSetState_zero]
    dsimp only
    rw [ex3_targetList_eq]
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    change ((p = Q1 ∨ p = Q2) ∨ p = iterBind₁ G 1 Q1 ∨ p = iterBind₁ G 1 Q2) ∨
        p = iterBind₁ G 2 Q1 ∨ p = iterBind₁ G 2 Q2 ↔ _
    tauto
  refine ⟨hsteps, hset, ?_⟩
  rw [hset]
  let spec : MvPolynomial Ex3ExtVar ℚ → MvPolynomial (Fin 5) ℚ := fun Q ↦
    MvPolynomial.rename ex3ParamEquiv (MvPolynomial.bind₁ (specSubst (ex3Init (K := ℚ))) Q)
  obtain ⟨hs01, hs02, hs11, hs12, hs21, hs22⟩ := ex3_spec_six_generators
  let v : Fin 5 → ℚ := ![0, 0, 0, 2, 1]
  have hv1 : eval v ex3P1 = 4 := by
    rw [ex3P1_def]; simp [v]; norm_num
  have hv2 : eval v ex3P2 = 9 := by
    rw [ex3P2_def]; simp [v]; norm_num
  have hv4 : eval v ex3P4 = 64 := by
    rw [ex3P4_eq_factored]; simp [v]; norm_num
  have hv3 : eval v ex3P3 = 128 := by
    rw [ex3P3_eq_factored]; simp [v]; norm_num
  have hev : ∀ (A B : MvPolynomial Ex3ExtVar ℚ), eval v (spec A) ≠ eval v (spec B) → A ≠ B := by
    intro A B hne hAB
    exact hne (by rw [hAB])
  have hQ12 : Q1 ≠ Q2 := by
    intro hEq
    let u : Ex3ExtVar → ℚ := guardExtPoint (Sum.elim ![0, 0, 1] 0) 1
    have hu := congrArg (MvPolynomial.eval u) hEq
    simp [u, Q1, Q2, synthTargetGen_def, ex3g1_def, ex3g2_def, MvPolynomial.eval_rename] at hu
  have h01' : eval v (spec Q1) = 0 := by simpa [iterBind₁_zero] using congrArg (eval v) hs01
  have h02' : eval v (spec Q2) = 0 := by simpa [iterBind₁_zero] using congrArg (eval v) hs02
  have h11' : eval v (spec (iterBind₁ G 1 Q1)) = 4 := (congrArg (eval v) hs11).trans hv1
  have h12' : eval v (spec (iterBind₁ G 1 Q2)) = 9 := (congrArg (eval v) hs12).trans hv2
  have h21' : eval v (spec (iterBind₁ G 2 Q1)) = 64 := (congrArg (eval v) hs21).trans hv4
  have h22' : eval v (spec (iterBind₁ G 2 Q2)) = 128 := (congrArg (eval v) hs22).trans hv3
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact hev (iterBind₁ G 2 Q1) (iterBind₁ G 2 Q2) (by rw [h21', h22']; norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hev (iterBind₁ G 1 Q2) (iterBind₁ G 2 Q1) (by rw [h12', h21']; norm_num),
      hev (iterBind₁ G 1 Q2) (iterBind₁ G 2 Q2) (by rw [h12', h22']; norm_num)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hev (iterBind₁ G 1 Q1) (iterBind₁ G 1 Q2) (by rw [h11', h12']; norm_num),
      hev (iterBind₁ G 1 Q1) (iterBind₁ G 2 Q1) (by rw [h11', h21']; norm_num),
      hev (iterBind₁ G 1 Q1) (iterBind₁ G 2 Q2) (by rw [h11', h22']; norm_num)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hev Q2 (iterBind₁ G 1 Q1) (by rw [h02', h11']; norm_num),
      hev Q2 (iterBind₁ G 1 Q2) (by rw [h02', h12']; norm_num),
      hev Q2 (iterBind₁ G 2 Q1) (by rw [h02', h21']; norm_num),
      hev Q2 (iterBind₁ G 2 Q2) (by rw [h02', h22']; norm_num)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hQ12, hev Q1 (iterBind₁ G 1 Q1) (by rw [h01', h11']; norm_num),
      hev Q1 (iterBind₁ G 1 Q2) (by rw [h01', h12']; norm_num),
      hev Q1 (iterBind₁ G 2 Q1) (by rw [h01', h21']; norm_num),
      hev Q1 (iterBind₁ G 2 Q2) (by rw [h01', h22']; norm_num)⟩

/-- On the motivating three-variable loop synthesis input (`\label{ex:introduction}` and
`\label{exa:algo2}`, `arXiv.tex`, lines 265–266, 475–489), `generateLoopsAlgQ` produces
`{0, ex3P1, ex3P2, ex3P3, ex3P4}` after flattening parameter indices along `ex3ParamEquiv`,
leaving the four distinct nonzero defining polynomials `{ex3P1, ex3P2, ex3P3, ex3P4}`. -/
theorem ex3_generateLoopsAlgQ_eq :
    let out := (generateLoopsAlgQ ex3Init 1 ex3Template ex3Invariants).image
      (MvPolynomial.rename ex3ParamEquiv)
    out = {0, ex3P1, ex3P2, ex3P3, ex3P4} ∧
      out.erase 0 = {ex3P1, ex3P2, ex3P3, ex3P4} ∧
      (out.erase 0).card = 4 := by
  intro out
  obtain ⟨_, hset, _⟩ := ex3_invariantSetAlg_trace
  obtain ⟨hs01, hs02, hs11, hs12, hs21, hs22⟩ := ex3_spec_six_generators
  dsimp only [ex3SynthExt] at hs01 hs02 hs11 hs12 hs21 hs22
  have hout : out = {0, ex3P1, ex3P2, ex3P3, ex3P4} := by
    rw [← Finset.coe_inj]
    dsimp only [out]
    rw [Finset.coe_image, generateLoopsAlgQ_def, coe_generateLoopsAlg, Set.image_image, hset]
    have h01' : MvPolynomial.rename ex3ParamEquiv (MvPolynomial.bind₁ (specSubst ex3Init)
        (synthTargetGen (l := ex3SupportSizes) (ex3g1 (K := ℚ)))) = 0 := by
      simpa [iterBind₁_zero] using hs01
    have h02' : MvPolynomial.rename ex3ParamEquiv (MvPolynomial.bind₁ (specSubst ex3Init)
        (synthTargetGen (l := ex3SupportSizes) (ex3g2 (K := ℚ)))) = 0 := by
      simpa [iterBind₁_zero] using hs02
    ext P
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [h01', h02', hs11, hs12, hs21, hs22]
    tauto
  let v : Fin 5 → ℚ := ![0, 0, 0, 2, 1]
  have hv0 : eval v (0 : MvPolynomial (Fin 5) ℚ) = 0 := by simp
  have hv1 : eval v ex3P1 = 4 := by rw [ex3P1_def]; simp [v]; norm_num
  have hv2 : eval v ex3P2 = 9 := by rw [ex3P2_def]; simp [v]; norm_num
  have hv4 : eval v ex3P4 = 64 := by rw [ex3P4_eq_factored]; simp [v]; norm_num
  have hv3 : eval v ex3P3 = 128 := by rw [ex3P3_eq_factored]; simp [v]; norm_num
  have hne : ∀ (A B : MvPolynomial (Fin 5) ℚ), eval v A ≠ eval v B → A ≠ B := by
    intro A B h hAB
    exact h (by rw [hAB])
  have h0not : (0 : MvPolynomial (Fin 5) ℚ) ∉ ({ex3P1, ex3P2, ex3P3, ex3P4} : Finset _) := by
    simp [hne 0 ex3P1 (by rw [hv0, hv1]; norm_num),
      hne 0 ex3P2 (by rw [hv0, hv2]; norm_num),
      hne 0 ex3P3 (by rw [hv0, hv3]; norm_num),
      hne 0 ex3P4 (by rw [hv0, hv4]; norm_num)]
  have herase : out.erase 0 = {ex3P1, ex3P2, ex3P3, ex3P4} := by
    rw [hout, Finset.erase_insert h0not]
  refine ⟨hout, herase, ?_⟩
  rw [herase, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne ex3P3 ex3P4 (by rw [hv3, hv4]; norm_num)]
  · simp [hne ex3P2 ex3P3 (by rw [hv2, hv3]; norm_num),
      hne ex3P2 ex3P4 (by rw [hv2, hv4]; norm_num)]
  · simp [hne ex3P1 ex3P2 (by rw [hv1, hv2]; norm_num),
      hne ex3P1 ex3P3 (by rw [hv1, hv3]; norm_num),
      hne ex3P1 ex3P4 (by rw [hv1, hv4]; norm_num)]

end

end Papers.arxiv_2505_00620
