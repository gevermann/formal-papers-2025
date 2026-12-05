module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Mukherjee, Suvra Kanti
   Chakraborty, Arpita Das, "Spectra of T-vertex and T-edge neighbourhood corona of Two Graphs",
   arXiv:2509.12342, https://arxiv.org/abs/2509.12342. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12342.BlockMatrices

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectra of the T-Vertex Neighbourhood Corona

This module formalizes Section 2.1 of Mukherjee, Chakraborty, and Das, *Spectra of T-vertex and
T-edge neighbourhood corona of Two Graphs* (`arXiv:2509.12342v1`), establishing the repaired
adjacency and Laplacian characteristic polynomial evaluations of `tVertexNbrCorona G₁ G₂`
($G_1 \boxdot_T G_2$) for an `r₁`-regular graph `G₁` and an arbitrary graph `G₂`, together with
explicit counterexamples on `K₃` and `K₁` recording the literal formula discrepancies in the source.

## Main declarations

- **Theorem 1 (`\label{t1}`, repaired)**: `tVertexAdjCharpolyFormula`,
  `tVertexAdjCharpolyFormula_def`, `charpoly_eval_adjMatrix_tVertexNbrCorona`,
  `charpoly_eval_adjMatrix_tVertexNbrCorona_eq_formula`.
- **Theorem 2 (`\label{t2}`, repaired)**: `charpoly_eval_lapMatrix_tVertexNbrCorona`.
- **Literal-statement counterexamples**: `literal_thm1_false_completeGraph_three_one`,
  `literal_thm2_false_completeGraph_three_one`.

## Source correspondence

- `main__2_.tex` (`arXiv:2509.12342v1`), Section 2.1:
  - Theorem 1 (`\label{t1}`, lines 123–181): adjacency characteristic polynomial of
    $G_1 \boxdot_T G_2$.
  - Theorem 2 (`\label{t2}`, lines 199–260): Laplacian characteristic polynomial of
    $G_1 \boxdot_T G_2$.

## Formalization notes

- **Theorem 1 (`main__2_.tex`, lines 126–130 vs. line 178)**: the theorem statement omits the
  factor $\prod_{j=1}^{n_2} (x - \lambda_j(G_2))^{n_1}$ that appears in the proof (lines 143
  and 178); `literal_thm1_false_completeGraph_three_one` records the literal counterexample on
  `K₃` and `K₁` at `x = 2` (factor `2^3 = 8` discrepancy).
- **Theorem 2 (`main__2_.tex`, lines 202–205, 257 vs. line 249)**: the theorem statement (and
  final summary line) writes `(Rᵀ + Γ_{L(G₂)}(x - 2r₁) Rᵀ A(G₁))` instead of
  `(Rᵀ - Γ_{L(G₂)}(x - 2r₁) Rᵀ A(G₁))`, prints `\mu_i(G₂)` inside `\prod_{j=2}^{n₂}`, and
  tacitly requires `n₂ ≥ 1` (`[Nonempty V₂]`); `literal_thm2_false_completeGraph_three_one`
  records the literal counterexample with the `+` sign on `K₃` and `K₁` at `x = 1`.
-/

public section

namespace Papers.arxiv_2509_12342

open Matrix SimpleGraph
open scoped Matrix Kronecker Papers.arxiv_2509_12342

/-! ### 1. Private Block-Contraction and Schur-Complement Helpers -/

section Helpers

private lemma fromBlocks_sub {m n R : Type*} [Sub R]
    (A₁ A₂ : Matrix m m R) (B₁ B₂ : Matrix m n R) (C₁ C₂ : Matrix n m R)
    (D₁ D₂ : Matrix n n R) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> rfl

private lemma adjMatrix_tVertexNbrCorona_sub_eq {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype G₁.edgeSet]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₁.lineGraph.Adj]
    [DecidableRel (tVertexNbrCorona G₁ G₂).Adj] (x : ℝ) :
    x • (1 : Matrix ((V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)) ((V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)) ℝ) -
        (tVertexNbrCorona G₁ G₂).adjMatrix ℝ =
      Matrix.fromBlocks
        (Matrix.fromBlocks (x • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ)
          (-edgeIncSetMatrix G₁ ℝ)
          (-(edgeIncSetMatrix G₁ ℝ)ᵀ)
          (x • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - G₁.lineGraph.adjMatrix ℝ))
        (-sumKronOnesRight (G₁.adjMatrix ℝ) (edgeIncSetMatrix G₁ ℝ)ᵀ V₂)
        (-(sumKronOnesRight (G₁.adjMatrix ℝ) (edgeIncSetMatrix G₁ ℝ)ᵀ V₂)ᵀ)
        ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ)) := by
  rw [adjMatrix_tVertexNbrCorona G₁ G₂ ℝ]
  ext ((u | e₁) | ⟨i, u₂⟩) ((v | e₂) | ⟨j, v₂⟩) <;> simp [Matrix.one_apply, Prod.ext_iff]
  by_cases hij : i = j <;> by_cases huv : u₂ = v₂ <;> simp [hij, huv]

private lemma lapMatrix_tVertexNbrCorona_sub_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel G₁.lineGraph.Adj] [DecidableRel (tVertexNbrCorona G₁ G₂).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (x : ℝ) :
    x • (1 : Matrix ((V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)) ((V₁ ⊕ G₁.edgeSet) ⊕ (V₁ × V₂)) ℝ) -
        (tVertexNbrCorona G₁ G₂).lapMatrix ℝ =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          ((x - (r₁ : ℝ) * (1 + (Fintype.card V₂ : ℝ))) • (1 : Matrix V₁ V₁ ℝ) -
            G₁.lapMatrix ℝ)
          (edgeIncSetMatrix G₁ ℝ)
          ((edgeIncSetMatrix G₁ ℝ)ᵀ)
          ((x - 2 * (Fintype.card V₂ : ℝ) - 2 * (r₁ : ℝ)) •
              (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) + G₁.lineGraph.adjMatrix ℝ))
        (sumKronOnesRight (G₁.adjMatrix ℝ) (edgeIncSetMatrix G₁ ℝ)ᵀ V₂)
        ((sumKronOnesRight (G₁.adjMatrix ℝ) (edgeIncSetMatrix G₁ ℝ)ᵀ V₂)ᵀ)
        ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ
          ((x - 2 * (r₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ)) := by
  rw [lapMatrix_tVertexNbrCorona_of_regular G₂ hG₁ ℝ]
  ext ((u | e₁) | ⟨i, u₂⟩) ((v | e₂) | ⟨j, v₂⟩)
  · by_cases huv : u = v <;> simp [huv, sub_smul]; ring
  · simp
  · simp
  · simp
  · by_cases he : e₁ = e₂ <;> simp [he]; ring
  · simp
  · simp
  · simp
  · by_cases hij : i = j <;> by_cases huv : u₂ = v₂ <;> simp [hij, huv]
    ring

private lemma sumKronOnesRight_adj_contraction {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) [Fintype G₁.edgeSet]
    [DecidableRel G₁.Adj] (Q : Matrix V₂ V₂ ℝ) :
    sumKronOnesRight (G₁.adjMatrix ℝ) (edgeIncSetMatrix G₁ ℝ)ᵀ V₂ *
        ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ Q) *
        (sumKronOnesRight (G₁.adjMatrix ℝ) (edgeIncSetMatrix G₁ ℝ)ᵀ V₂)ᵀ =
      let γ : ℝ := ∑ u : V₂, ∑ v : V₂, Q u v
      let R : Matrix V₁ G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
      Matrix.fromBlocks (γ • (G₁.adjMatrix ℝ ^ 2)) (γ • (G₁.adjMatrix ℝ * R))
        (γ • (Rᵀ * G₁.adjMatrix ℝ)) (γ • (Rᵀ * R)) := by
  rw [sumKronOnesRight_mul_one_kronecker_mul_transpose]
  have hA : (G₁.adjMatrix ℝ)ᵀ = G₁.adjMatrix ℝ := SimpleGraph.transpose_adjMatrix G₁
  rw [hA, Matrix.transpose_transpose, ← sq]

private lemma transpose_edgeIncSetMatrix_mul_self_sub_lineGraph {V₁ : Type*} [Fintype V₁]
    [DecidableEq V₁] (G₁ : SimpleGraph V₁) [Fintype G₁.edgeSet] [DecidableRel G₁.lineGraph.Adj] :
    G₁.lineGraph.adjMatrix ℝ =
      (edgeIncSetMatrix G₁ ℝ)ᵀ * edgeIncSetMatrix G₁ ℝ -
        (2 : ℝ) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) :=
  eq_sub_of_add_eq (transpose_edgeIncSetMatrix_mul_self G₁ ℝ).symm

end Helpers

/-! ### 2. Theorem 1: Adjacency Spectrum of `tVertexNbrCorona` -/

section TheoremOne

/-- Repaired Theorem 1 formula for the adjacency characteristic polynomial of
`tVertexNbrCorona G₁ G₂` evaluated at `x : ℝ`. -/
noncomputable def tVertexAdjCharpolyFormula {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : ℕ) (x : ℝ) : ℝ :=
  let γ : ℝ := (G₂.adjMatrix ℝ).coronalAt x
  let R : Matrix V₁ G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
  let n₁ : ℕ := Fintype.card V₁
  let m₁ : ℕ := Fintype.card G₁.edgeSet
  let n₂ : ℕ := Fintype.card V₂
  (∏ j : Fin n₂, (x - G₂.adjEigenvalues j) ^ n₁) *
    (x + 2) ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
    (∏ i : Fin n₁, (x + 2 - (1 + γ) * (G₁.adjEigenvalues i + (r₁ : ℝ)))) *
    ((x • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ - γ • (G₁.adjMatrix ℝ ^ 2)) -
      ((1 : Matrix V₁ V₁ ℝ) + γ • G₁.adjMatrix ℝ) * R *
        ((x + 2) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - (1 + γ) • (Rᵀ * R))⁻¹ *
        Rᵀ * ((1 : Matrix V₁ V₁ ℝ) + γ • G₁.adjMatrix ℝ)).det

/-- Definitional expansion of `tVertexAdjCharpolyFormula`. -/
theorem tVertexAdjCharpolyFormula_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (r₁ : ℕ) (x : ℝ) :
    tVertexAdjCharpolyFormula G₁ G₂ r₁ x =
      let γ : ℝ := (G₂.adjMatrix ℝ).coronalAt x
      let R : Matrix V₁ G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
      let n₁ : ℕ := Fintype.card V₁
      let m₁ : ℕ := Fintype.card G₁.edgeSet
      let n₂ : ℕ := Fintype.card V₂
      (∏ j : Fin n₂, (x - G₂.adjEigenvalues j) ^ n₁) *
        (x + 2) ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
        (∏ i : Fin n₁, (x + 2 - (1 + γ) * (G₁.adjEigenvalues i + (r₁ : ℝ)))) *
        ((x • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ - γ • (G₁.adjMatrix ℝ ^ 2)) -
          ((1 : Matrix V₁ V₁ ℝ) + γ • G₁.adjMatrix ℝ) * R *
            ((x + 2) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - (1 + γ) • (Rᵀ * R))⁻¹ *
            Rᵀ * ((1 : Matrix V₁ V₁ ℝ) + γ • G₁.adjMatrix ℝ)).det := by
  rfl

/-- **Theorem 1 (`\label{t1}`, repaired)**: adjacency characteristic polynomial evaluation of the
T-vertex neighbourhood corona `tVertexNbrCorona G₁ G₂` when `G₁` is `r₁`-regular and the Schur
blocks `(x•1 - A(G₂))` and `(x+2)•1 - (1 + Γ_{A(G₂)}(x)) Rᵀ R` are invertible. -/
theorem charpoly_eval_adjMatrix_tVertexNbrCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (tVertexNbrCorona G₁ G₂).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) {x : ℝ} (hx2 : x + 2 ≠ 0)
    (hG2 : IsUnit (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ))
    (hSub : ∀ i : Fin (Fintype.card V₁),
      x + 2 - (1 + (G₂.adjMatrix ℝ).coronalAt x) * (G₁.adjEigenvalues i + (r₁ : ℝ)) ≠ 0) :
    let γ : ℝ := (G₂.adjMatrix ℝ).coronalAt x
    let R : Matrix V₁ G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
    let n₁ : ℕ := Fintype.card V₁
    let m₁ : ℕ := Fintype.card G₁.edgeSet
    let n₂ : ℕ := Fintype.card V₂
    ((tVertexNbrCorona G₁ G₂).adjMatrix ℝ).charpoly.eval x =
      (∏ j : Fin n₂, (x - G₂.adjEigenvalues j) ^ n₁) *
        (x + 2) ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
        (∏ i : Fin n₁, (x + 2 - (1 + γ) * (G₁.adjEigenvalues i + (r₁ : ℝ)))) *
        ((x • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ - γ • (G₁.adjMatrix ℝ ^ 2)) -
          ((1 : Matrix V₁ V₁ ℝ) + γ • G₁.adjMatrix ℝ) * R *
            ((x + 2) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - (1 + γ) • (Rᵀ * R))⁻¹ *
            Rᵀ * ((1 : Matrix V₁ V₁ ℝ) + γ • G₁.adjMatrix ℝ)).det := by
  let _ : DecidableRel G₁.lineGraph.Adj := instDecidableRelLineGraphAdj
  dsimp only
  set γ : ℝ := (G₂.adjMatrix ℝ).coronalAt x
  set R : Matrix V₁ G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
  set n₁ : ℕ := Fintype.card V₁
  set m₁ : ℕ := Fintype.card G₁.edgeSet
  set n₂ : ℕ := Fintype.card V₂
  rw [eval_charpoly_eq_det_sub, adjMatrix_tVertexNbrCorona_sub_eq G₁ G₂ x,
    Matrix.det_fromBlocks_of_isUnit_bottomRight _ _ _ (Matrix.isUnit_one_kronecker hG2)]
  have hdet22 :
      ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ)).det =
        ∏ j : Fin n₂, (x - G₂.adjEigenvalues j) ^ n₁ := by
    rw [Matrix.det_one_kronecker, G₂.det_sub_adjMatrix_eq_prod x, Finset.prod_pow]
  rw [hdet22, Matrix.inv_one_kronecker]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [sumKronOnesRight_adj_contraction G₁ ((x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ)⁻¹)]
  have hcor :
      (∑ u : V₂, ∑ v : V₂, (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ)⁻¹ u v) = γ := by
    rw [← Matrix.coronalAt_def]
  dsimp only
  rw [hcor]
  set S₁₁ : Matrix V₁ V₁ ℝ :=
    x • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ - γ • (G₁.adjMatrix ℝ ^ 2)
  set C₁ : Matrix V₁ V₁ ℝ := (1 : Matrix V₁ V₁ ℝ) + γ • G₁.adjMatrix ℝ
  set S₂₂ : Matrix G₁.edgeSet G₁.edgeSet ℝ :=
    (x + 2) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - (1 + γ) • (Rᵀ * R)
  have hS :
      Matrix.fromBlocks (x • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ) (-R) (-Rᵀ)
            (x • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - G₁.lineGraph.adjMatrix ℝ) -
          Matrix.fromBlocks (γ • (G₁.adjMatrix ℝ ^ 2)) (γ • (G₁.adjMatrix ℝ * R))
            (γ • (Rᵀ * G₁.adjMatrix ℝ)) (γ • (Rᵀ * R)) =
        Matrix.fromBlocks S₁₁ (-(C₁ * R)) (-(Rᵀ * C₁)) S₂₂ := by
    have h12 : -R - γ • (G₁.adjMatrix ℝ * R) = -(C₁ * R) := by
      simp only [C₁, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]; abel
    have h21 : -Rᵀ - γ • (Rᵀ * G₁.adjMatrix ℝ) = -(Rᵀ * C₁) := by
      simp only [C₁, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]; abel
    have h22 :
        (x • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - G₁.lineGraph.adjMatrix ℝ) - γ • (Rᵀ * R) =
          S₂₂ := by
      rw [transpose_edgeIncSetMatrix_mul_self_sub_lineGraph G₁]
      ext e₁ e₂; by_cases he : e₁ = e₂ <;> simp [S₂₂, he] <;> ring
    rw [fromBlocks_sub, show (x • (1 : Matrix V₁ V₁ ℝ) - G₁.adjMatrix ℝ) -
        γ • (G₁.adjMatrix ℝ ^ 2) = S₁₁ from rfl, h12, h21, h22]
  have hdetS22 :
      S₂₂.det = (x + 2) ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
        ∏ i : Fin n₁, (x + 2 - (1 + γ) * (G₁.adjEigenvalues i + (r₁ : ℝ))) :=
    det_smul_one_sub_smul_transpose_edgeIncSetMatrix_mul_self hG₁ hx2 (1 + γ)
  have hUnitS22 : IsUnit S₂₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdetS22]
    exact mul_ne_zero (zpow_ne_zero _ hx2) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hSub i)
  rw [hS, Matrix.det_fromBlocks_of_isUnit_bottomRight _ _ _ hUnitS22, hdetS22]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, S₁₁, C₁, S₂₂]
  ring

/-- Repaired Theorem 1 expressed via `tVertexAdjCharpolyFormula`. -/
theorem charpoly_eval_adjMatrix_tVertexNbrCorona_eq_formula {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (tVertexNbrCorona G₁ G₂).Adj] {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    {x : ℝ} (hx2 : x + 2 ≠ 0) (hG2 : IsUnit (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ))
    (hSub : ∀ i : Fin (Fintype.card V₁),
      x + 2 - (1 + (G₂.adjMatrix ℝ).coronalAt x) * (G₁.adjEigenvalues i + (r₁ : ℝ)) ≠ 0) :
    ((tVertexNbrCorona G₁ G₂).adjMatrix ℝ).charpoly.eval x =
      tVertexAdjCharpolyFormula G₁ G₂ r₁ x := by
  rw [tVertexAdjCharpolyFormula_def]
  exact charpoly_eval_adjMatrix_tVertexNbrCorona G₁ G₂ hG₁ hx2 hG2 hSub

end TheoremOne

/-! ### 3. Theorem 2: Laplacian Spectrum of `tVertexNbrCorona` -/

section TheoremTwo

/-- **Theorem 2 (`\label{t2}`, repaired)**: Laplacian characteristic polynomial evaluation of
`tVertexNbrCorona G₁ G₂` when `G₁` is `r₁`-regular, `V₂` is nonempty, and the Schur blocks
`((x - 2r₁)•1 - L(G₂))` and `a•1 + (1 - γ)•(Rᵀ*R)` are invertible. -/
theorem charpoly_eval_lapMatrix_tVertexNbrCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (tVertexNbrCorona G₁ G₂).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) {x : ℝ}
    (ha : x - 2 - 2 * (Fintype.card V₂ : ℝ) - 2 * (r₁ : ℝ) ≠ 0)
    (hG2 : IsUnit ((x - 2 * (r₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ))
    (hSub : ∀ i : Fin (Fintype.card V₁),
      x ^ 2 - (2 + 2 * (Fintype.card V₂ : ℝ) + 2 * (r₁ : ℝ) + G₁.lapEigenvaluesAsc i) * x +
        2 * (r₁ : ℝ) * (2 + 2 * (Fintype.card V₂ : ℝ) + 2 * (r₁ : ℝ)) +
        (2 * (r₁ : ℝ) + (Fintype.card V₂ : ℝ)) *
          (G₁.lapEigenvaluesAsc i - 2 * (r₁ : ℝ)) ≠ 0) :
    let n₁ : ℕ := Fintype.card V₁
    let m₁ : ℕ := Fintype.card G₁.edgeSet
    let n₂ : ℕ := Fintype.card V₂
    let a : ℝ := x - 2 - 2 * (n₂ : ℝ) - 2 * (r₁ : ℝ)
    let γ : ℝ := (G₂.lapMatrix ℝ).coronalAt (x - 2 * (r₁ : ℝ))
    let R : Matrix V₁ G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
    ((tVertexNbrCorona G₁ G₂).lapMatrix ℝ).charpoly.eval x =
      a ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
        (∏ j : Fin (n₂ - 1),
          (x - 2 * (r₁ : ℝ) - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^ n₁) *
        (∏ i : Fin n₁,
          (x ^ 2 - (2 + 2 * (n₂ : ℝ) + 2 * (r₁ : ℝ) + G₁.lapEigenvaluesAsc i) * x +
            2 * (r₁ : ℝ) * (2 + 2 * (n₂ : ℝ) + 2 * (r₁ : ℝ)) +
            (2 * (r₁ : ℝ) + (n₂ : ℝ)) * (G₁.lapEigenvaluesAsc i - 2 * (r₁ : ℝ)))) *
        (((x - (r₁ : ℝ) * (1 + (n₂ : ℝ))) • (1 : Matrix V₁ V₁ ℝ) - G₁.lapMatrix ℝ -
            γ • (G₁.adjMatrix ℝ ^ 2)) -
          (R - γ • (G₁.adjMatrix ℝ * R)) *
            (a • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) + (1 - γ) • (Rᵀ * R))⁻¹ *
            (Rᵀ - γ • (Rᵀ * G₁.adjMatrix ℝ))).det := by
  let _ : DecidableRel G₁.lineGraph.Adj := instDecidableRelLineGraphAdj
  dsimp only
  set n₁ : ℕ := Fintype.card V₁
  set m₁ : ℕ := Fintype.card G₁.edgeSet
  set n₂ : ℕ := Fintype.card V₂
  set a : ℝ := x - 2 - 2 * (n₂ : ℝ) - 2 * (r₁ : ℝ)
  set γ : ℝ := (G₂.lapMatrix ℝ).coronalAt (x - 2 * (r₁ : ℝ))
  set R : Matrix V₁ G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
  have hx2r : x - 2 * (r₁ : ℝ) ≠ 0 := G₂.ne_zero_of_isUnit_sub_lapMatrix hG2
  have hγ : γ = (n₂ : ℝ) / (x - 2 * (r₁ : ℝ)) := G₂.coronalAt_lapMatrix hG2 hx2r
  rw [eval_charpoly_eq_det_sub, lapMatrix_tVertexNbrCorona_sub_eq G₂ hG₁ x,
    Matrix.det_fromBlocks_of_isUnit_bottomRight _ _ _ (Matrix.isUnit_one_kronecker hG2)]
  have hdet22 :
      ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ
          ((x - 2 * (r₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ)).det =
        (x - 2 * (r₁ : ℝ)) ^ n₁ *
          ∏ j : Fin (n₂ - 1),
            (x - 2 * (r₁ : ℝ) - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^ n₁ := by
    rw [Matrix.det_one_kronecker, G₂.det_sub_lapMatrix_eq_mul_prod_tail (x - 2 * (r₁ : ℝ)),
      mul_pow, Finset.prod_pow]
  rw [hdet22, Matrix.inv_one_kronecker,
    sumKronOnesRight_adj_contraction G₁
      (((x - 2 * (r₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ)⁻¹)]
  have hcor :
      (∑ u : V₂, ∑ v : V₂,
          ((x - 2 * (r₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ)⁻¹ u v) = γ := by
    rw [← Matrix.coronalAt_def]
  dsimp only
  rw [hcor]
  set S₁₁ : Matrix V₁ V₁ ℝ :=
    (x - (r₁ : ℝ) * (1 + (n₂ : ℝ))) • (1 : Matrix V₁ V₁ ℝ) - G₁.lapMatrix ℝ -
      γ • (G₁.adjMatrix ℝ ^ 2)
  set S₁₂ : Matrix V₁ G₁.edgeSet ℝ := R - γ • (G₁.adjMatrix ℝ * R)
  set S₂₁ : Matrix G₁.edgeSet V₁ ℝ := Rᵀ - γ • (Rᵀ * G₁.adjMatrix ℝ)
  set S₂₂ : Matrix G₁.edgeSet G₁.edgeSet ℝ :=
    a • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) + (1 - γ) • (Rᵀ * R)
  have hS :
      Matrix.fromBlocks
            ((x - (r₁ : ℝ) * (1 + (n₂ : ℝ))) • (1 : Matrix V₁ V₁ ℝ) - G₁.lapMatrix ℝ)
            R Rᵀ
            ((x - 2 * (n₂ : ℝ) - 2 * (r₁ : ℝ)) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) +
              G₁.lineGraph.adjMatrix ℝ) -
          Matrix.fromBlocks (γ • (G₁.adjMatrix ℝ ^ 2)) (γ • (G₁.adjMatrix ℝ * R))
            (γ • (Rᵀ * G₁.adjMatrix ℝ)) (γ • (Rᵀ * R)) =
        Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ := by
    have h22 :
        ((x - 2 * (n₂ : ℝ) - 2 * (r₁ : ℝ)) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) +
            G₁.lineGraph.adjMatrix ℝ) - γ • (Rᵀ * R) = S₂₂ := by
      rw [transpose_edgeIncSetMatrix_mul_self_sub_lineGraph G₁]
      ext e₁ e₂; by_cases he : e₁ = e₂ <;> simp [S₂₂, a, he] <;> ring
    rw [fromBlocks_sub, h22]
  have hS₂₂_rewrite : S₂₂ = a • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - (γ - 1) • (Rᵀ * R) := by
    ext e₁ e₂; by_cases he : e₁ = e₂ <;> simp [S₂₂, he] <;> ring
  have hdetS22 :
      S₂₂.det = a ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
        ∏ i : Fin n₁, (a - (γ - 1) * (G₁.adjEigenvalues i + (r₁ : ℝ))) := by
    rw [hS₂₂_rewrite]
    exact det_smul_one_sub_smul_transpose_edgeIncSetMatrix_mul_self hG₁ ha (γ - 1)
  have hfactor (i : Fin n₁) :
      (x - 2 * (r₁ : ℝ)) * (a - (γ - 1) * (G₁.adjEigenvalues i + (r₁ : ℝ))) =
        x ^ 2 - (2 + 2 * (n₂ : ℝ) + 2 * (r₁ : ℝ) + G₁.lapEigenvaluesAsc i) * x +
          2 * (r₁ : ℝ) * (2 + 2 * (n₂ : ℝ) + 2 * (r₁ : ℝ)) +
          (2 * (r₁ : ℝ) + (n₂ : ℝ)) * (G₁.lapEigenvaluesAsc i - 2 * (r₁ : ℝ)) := by
    have hμ : G₁.lapEigenvaluesAsc i = (r₁ : ℝ) - G₁.adjEigenvalues i :=
      hG₁.lapEigenvaluesAsc_eq_sub_adjEigenvalues i
    have hadj : G₁.adjEigenvalues i = (r₁ : ℝ) - G₁.lapEigenvaluesAsc i := by linarith
    rw [hadj, hγ]; field_simp [hx2r]; dsimp only [a]; ring
  have hSubFactor (i : Fin n₁) :
      a - (γ - 1) * (G₁.adjEigenvalues i + (r₁ : ℝ)) ≠ 0 := by
    intro h0; have hq := hfactor i; rw [h0, mul_zero] at hq; exact hSub i hq.symm
  have hUnitS22 : IsUnit S₂₂ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdetS22]
    exact mul_ne_zero (zpow_ne_zero _ ha) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hSubFactor i)
  rw [hS, Matrix.det_fromBlocks_of_isUnit_bottomRight _ _ _ hUnitS22, hdetS22]
  have hprod :
      (x - 2 * (r₁ : ℝ)) ^ n₁ *
          ∏ i : Fin n₁, (a - (γ - 1) * (G₁.adjEigenvalues i + (r₁ : ℝ))) =
        ∏ i : Fin n₁,
          (x ^ 2 - (2 + 2 * (n₂ : ℝ) + 2 * (r₁ : ℝ) + G₁.lapEigenvaluesAsc i) * x +
            2 * (r₁ : ℝ) * (2 + 2 * (n₂ : ℝ) + 2 * (r₁ : ℝ)) +
            (2 * (r₁ : ℝ) + (n₂ : ℝ)) * (G₁.lapEigenvaluesAsc i - 2 * (r₁ : ℝ))) := by
    have hpow : (x - 2 * (r₁ : ℝ)) ^ n₁ = ∏ _i : Fin n₁, (x - 2 * (r₁ : ℝ)) := by simp [n₁]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hfactor i
  calc
    (x - 2 * (r₁ : ℝ)) ^ n₁ *
          (∏ j : Fin (n₂ - 1),
            (x - 2 * (r₁ : ℝ) - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^ n₁) *
          (a ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
            (∏ i : Fin n₁, (a - (γ - 1) * (G₁.adjEigenvalues i + (r₁ : ℝ)))) *
            (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁).det)
        = a ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
            (∏ j : Fin (n₂ - 1),
              (x - 2 * (r₁ : ℝ) - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^ n₁) *
            ((x - 2 * (r₁ : ℝ)) ^ n₁ *
              ∏ i : Fin n₁, (a - (γ - 1) * (G₁.adjEigenvalues i + (r₁ : ℝ)))) *
            (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁).det := by ring
    _ = a ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
          (∏ j : Fin (n₂ - 1),
            (x - 2 * (r₁ : ℝ) - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^ n₁) *
          (∏ i : Fin n₁,
            (x ^ 2 - (2 + 2 * (n₂ : ℝ) + 2 * (r₁ : ℝ) + G₁.lapEigenvaluesAsc i) * x +
              2 * (r₁ : ℝ) * (2 + 2 * (n₂ : ℝ) + 2 * (r₁ : ℝ)) +
              (2 * (r₁ : ℝ) + (n₂ : ℝ)) * (G₁.lapEigenvaluesAsc i - 2 * (r₁ : ℝ)))) *
          (S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁).det := by rw [hprod]

end TheoremTwo

/-! ### 4. Literal-Statement Counterexamples on `K₃` and `K₁` -/

section Counterexamples

private abbrev k3Const (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then a else b

private abbrev k3EdgeConst (a b : ℝ) :
    Matrix (completeGraph (Fin 3)).edgeSet (completeGraph (Fin 3)).edgeSet ℝ :=
  Matrix.of fun e₁ e₂ ↦ if e₁ = e₂ then a else b

private lemma k3_isRegular : (completeGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by
  fin_cases v <;> decide

private lemma k3_card_edgeSet : Fintype.card (completeGraph (Fin 3)).edgeSet = 3 := by
  rw [← Fintype.card_congr (completeGraph (Fin 3)).edgeFinsetEquivEdgeSet, Fintype.card_coe]
  decide

private lemma k3_lapEigenvaluesAsc (i : Fin 3) :
    (completeGraph (Fin 3)).lapEigenvaluesAsc i = if i = 0 then 0 else 3 := by
  fin_cases i
  · exact lapEigenvaluesAsc_top_fin_three_zero
  · exact lapEigenvaluesAsc_top_fin_three_one
  · exact lapEigenvaluesAsc_top_fin_three_two

private lemma k3_adjEigenvalues (i : Fin 3) :
    (completeGraph (Fin 3)).adjEigenvalues i = if i = 0 then 2 else -1 := by
  have hsub := k3_isRegular.lapEigenvaluesAsc_eq_sub_adjEigenvalues i
  have hμ := k3_lapEigenvaluesAsc i
  rw [hμ] at hsub
  fin_cases i <;> simp at hsub ⊢ <;> linarith

private lemma k1_adjEigenvalues_zero :
    (completeGraph (Fin 1)).adjEigenvalues 0 = 0 := by
  have hsum := (completeGraph (Fin 1)).sum_adjEigenvalues_eq_zero
  have huniq : ∀ i : Fin (Fintype.card (Fin 1)), i = 0 := fun i ↦
    Fin.ext (by have := i.isLt; simp at this; omega)
  rwa [Finset.sum_eq_single 0 (fun i _ hi ↦ absurd (huniq i) hi)
    (fun h ↦ absurd (Finset.mem_univ 0) h)] at hsum

private lemma k1_adjMatrix_isUnit (x : ℝ) (hx : x ≠ 0) :
    IsUnit (x • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (completeGraph (Fin 1)).adjMatrix ℝ) := by
  have h0 : (completeGraph (Fin 1)).adjMatrix ℝ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [h0, sub_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa using hx

private lemma k1_lapMatrix_isUnit (x : ℝ) (hx : x ≠ 0) :
    IsUnit (x • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (completeGraph (Fin 1)).lapMatrix ℝ) := by
  have h0 : (completeGraph (Fin 1)).lapMatrix ℝ = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.degree]
  rw [h0, sub_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa using hx

private lemma k1_adjMatrix_coronalAt (x : ℝ) (hx : x ≠ 0) :
    ((completeGraph (Fin 1)).adjMatrix ℝ).coronalAt x = 1 / x := by
  have hreg : (completeGraph (Fin 1)).IsRegularOfDegree 0 := fun v ↦ by fin_cases v; decide
  simpa using hreg.coronalAt_adjMatrix (k1_adjMatrix_isUnit x hx) (by simpa using hx)

private lemma k1_lapMatrix_coronalAt (x : ℝ) (hx : x ≠ 0) :
    ((completeGraph (Fin 1)).lapMatrix ℝ).coronalAt x = 1 / x := by
  simpa using (completeGraph (Fin 1)).coronalAt_lapMatrix (k1_lapMatrix_isUnit x hx) hx

private def k3EdgeEquiv : Fin 3 ≃ (completeGraph (Fin 3)).edgeSet where
  toFun
    | 0 => ⟨s(1, 2), by decide⟩
    | 1 => ⟨s(0, 2), by decide⟩
    | 2 => ⟨s(0, 1), by decide⟩
  invFun e :=
    if (0 : Fin 3) ∉ (e : Sym2 (Fin 3)) then 0
    else if (1 : Fin 3) ∉ (e : Sym2 (Fin 3)) then 1
    else 2
  left_inv j := by fin_cases j <;> decide
  right_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    have hab : a ≠ b := (completeGraph (Fin 3)).ne_of_adj hs
    apply Subtype.ext; dsimp only
    fin_cases a <;> fin_cases b <;> simp_all [Sym2.mem_iff]

private lemma k3_edgeIncSetMatrix_apply_equiv (u j : Fin 3) :
    edgeIncSetMatrix (completeGraph (Fin 3)) ℝ u (k3EdgeEquiv j) =
      (completeGraph (Fin 3)).adjMatrix ℝ u j := by
  have hiff : u ∈ (k3EdgeEquiv j : Sym2 (Fin 3)) ↔ (completeGraph (Fin 3)).Adj u j := by
    fin_cases u <;> fin_cases j <;> decide
  simp [edgeIncSetMatrix_apply, SimpleGraph.adjMatrix_apply, hiff]

private lemma k3_edgeSet_inv_of_const
    (M : Matrix (completeGraph (Fin 3)).edgeSet (completeGraph (Fin 3)).edgeSet ℝ)
    (a b c d : ℝ) (hM : ∀ e₁ e₂, M e₁ e₂ = k3EdgeConst a b e₁ e₂)
    (hdiag : a * c + 2 * (b * d) = 1) (hoff : a * d + b * c + b * d = 0) :
    M⁻¹ = k3EdgeConst c d := by
  have hmul : M * k3EdgeConst c d = 1 := by
    ext e₁ e₂
    obtain ⟨i, rfl⟩ := k3EdgeEquiv.surjective e₁
    obtain ⟨j, rfl⟩ := k3EdgeEquiv.surjective e₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp k3EdgeEquiv]
    simp only [hM, k3EdgeConst, Matrix.of_apply, Matrix.one_apply,
      k3EdgeEquiv.injective.eq_iff, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  exact Matrix.inv_eq_right_inv hmul

private lemma k3_transpose_edgeIncSetMatrix_mul_self (e₁ e₂ : (completeGraph (Fin 3)).edgeSet) :
    ((edgeIncSetMatrix (completeGraph (Fin 3)) ℝ)ᵀ *
        edgeIncSetMatrix (completeGraph (Fin 3)) ℝ) e₁ e₂ =
      if e₁ = e₂ then 2 else 1 := by
  obtain ⟨i, rfl⟩ := k3EdgeEquiv.surjective e₁
  obtain ⟨j, rfl⟩ := k3EdgeEquiv.surjective e₂
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, k3_edgeIncSetMatrix_apply_equiv, Fin.sum_univ_three,
    SimpleGraph.adjMatrix_apply, k3EdgeEquiv.injective.eq_iff]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma k3Const_mul (a₁ b₁ a₂ b₂ : ℝ) :
    k3Const a₁ b₁ * k3Const a₂ b₂ =
      k3Const (a₁ * a₂ + 2 * (b₁ * b₂)) (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) := by
  ext i j
  simp only [k3Const, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma k3Const_sub (a₁ b₁ a₂ b₂ : ℝ) :
    k3Const a₁ b₁ - k3Const a₂ b₂ = k3Const (a₁ - a₂) (b₁ - b₂) := by
  ext i j; by_cases hij : i = j <;> simp [k3Const, hij]

private lemma k3Const_det (a b : ℝ) :
    (k3Const a b).det = (a + 2 * b) * (a - b) ^ 2 := by
  rw [Matrix.det_fin_three]; simp [k3Const]; ring

private lemma k3_R_mul_edgeConst_mul_R_transpose (c d : ℝ) :
    edgeIncSetMatrix (completeGraph (Fin 3)) ℝ * k3EdgeConst c d *
        (edgeIncSetMatrix (completeGraph (Fin 3)) ℝ)ᵀ =
      k3Const (2 * c + 2 * d) (c + 3 * d) := by
  ext u v
  simp only [k3Const, k3EdgeConst, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp k3EdgeEquiv]
  have hinner (x : Fin 3) :
      (∑ j : (completeGraph (Fin 3)).edgeSet,
          edgeIncSetMatrix (completeGraph (Fin 3)) ℝ u j *
            if j = k3EdgeEquiv x then c else d) =
        ∑ y : Fin 3,
          edgeIncSetMatrix (completeGraph (Fin 3)) ℝ u (k3EdgeEquiv y) *
            if k3EdgeEquiv y = k3EdgeEquiv x then c else d :=
    (Equiv.sum_comp k3EdgeEquiv _).symm
  simp_rw [hinner, k3_edgeIncSetMatrix_apply_equiv, k3EdgeEquiv.injective.eq_iff,
    Fin.sum_univ_three, SimpleGraph.adjMatrix_apply]
  fin_cases u <;> fin_cases v <;> simp <;> ring

private lemma k3_adjMatrix_sq_eq :
    (completeGraph (Fin 3)).adjMatrix ℝ ^ 2 = k3Const 2 1 := by
  have hA : (completeGraph (Fin 3)).adjMatrix ℝ = k3Const 0 1 := by
    ext u v; simp [k3Const, SimpleGraph.adjMatrix_apply]
  rw [sq, hA, k3Const_mul]; ext u v; by_cases huv : u = v <;> simp [k3Const, huv]

private lemma k3_lapMatrix_eq :
    (completeGraph (Fin 3)).lapMatrix ℝ = k3Const 2 (-1) := by
  have hd (u : Fin 3) : (completeGraph (Fin 3)).degree u = 2 := k3_isRegular u
  ext u v; by_cases huv : u = v <;> simp [k3Const, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    hd, huv]

/-- **Counterexample to literal Theorem 1 (`main__2_.tex:126-130`)**:
on `G₁ = K₃` (`2`-regular) and `G₂ = K₁` at `x = 2`, all standing and non-pole hypotheses hold,
yet the literal statement (which omits the factor `∏ j, (x - λⱼ(G₂)) ^ n₁ = 2^3 = 8`) fails. -/
theorem literal_thm1_false_completeGraph_three_one :
    let G₁ : SimpleGraph (Fin 3) := completeGraph (Fin 3)
    let G₂ : SimpleGraph (Fin 1) := completeGraph (Fin 1)
    let x : ℝ := 2
    let γ : ℝ := (G₂.adjMatrix ℝ).coronalAt x
    let R : Matrix (Fin 3) G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
    let n₁ : ℕ := Fintype.card (Fin 3)
    let m₁ : ℕ := Fintype.card G₁.edgeSet
    (G₁.IsRegularOfDegree 2 ∧ x + 2 ≠ 0 ∧
      IsUnit (x • (1 : Matrix (Fin 1) (Fin 1) ℝ) - G₂.adjMatrix ℝ) ∧
      (∀ i : Fin n₁, x + 2 - (1 + γ) * (G₁.adjEigenvalues i + (2 : ℝ)) ≠ 0)) ∧
    ((tVertexNbrCorona G₁ G₂).adjMatrix ℝ).charpoly.eval x ≠
      (x + 2) ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
        (∏ i : Fin n₁, (x + 2 - (1 + γ) * (G₁.adjEigenvalues i + (2 : ℝ)))) *
        ((x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G₁.adjMatrix ℝ - γ • (G₁.adjMatrix ℝ ^ 2)) -
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) + γ • G₁.adjMatrix ℝ) * R *
            ((x + 2) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - (1 + γ) • (Rᵀ * R))⁻¹ *
            Rᵀ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) + γ • G₁.adjMatrix ℝ)).det := by
  dsimp only
  set G₁ : SimpleGraph (Fin 3) := completeGraph (Fin 3)
  set G₂ : SimpleGraph (Fin 1) := completeGraph (Fin 1)
  set R : Matrix (Fin 3) G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
  have hx2 : (2 : ℝ) + 2 ≠ 0 := by norm_num
  have hG2 : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - G₂.adjMatrix ℝ) :=
    k1_adjMatrix_isUnit 2 (by norm_num)
  have hγ : (G₂.adjMatrix ℝ).coronalAt 2 = 1 / 2 := k1_adjMatrix_coronalAt 2 (by norm_num)
  have hSub' : ∀ i : Fin 3,
      (2 : ℝ) + 2 - (1 + (G₂.adjMatrix ℝ).coronalAt 2) * (G₁.adjEigenvalues i + (2 : ℝ)) ≠ 0 :=
    fun i ↦ by rw [hγ, k3_adjEigenvalues i]; fin_cases i <;> simp <;> norm_num
  have hSub : ∀ i : Fin (Fintype.card (Fin 3)),
      (2 : ℝ) + 2 - (1 + (G₂.adjMatrix ℝ).coronalAt 2) * (G₁.adjEigenvalues i + (2 : ℝ)) ≠ 0 :=
    hSub'
  refine ⟨⟨k3_isRegular, hx2, hG2, hSub⟩, ?_⟩
  have hrep := charpoly_eval_adjMatrix_tVertexNbrCorona G₁ G₂ k3_isRegular hx2 hG2 hSub
  dsimp only at hrep
  simp only [Nat.cast_ofNat] at hrep
  have hG2prod :
      (∏ j : Fin (Fintype.card (Fin 1)),
        ((2 : ℝ) - G₂.adjEigenvalues j) ^ Fintype.card (Fin 3)) = 8 := by
    change (∏ j : Fin 1, ((2 : ℝ) - G₂.adjEigenvalues j) ^ 3) = 8
    rw [Fin.prod_univ_one]
    have hk1 : G₂.adjEigenvalues (0 : Fin 1) = 0 := k1_adjEigenvalues_zero
    rw [hk1]; norm_num
  have hQinv :
      (((2 : ℝ) + 2) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) -
          (1 + (G₂.adjMatrix ℝ).coronalAt 2) • (Rᵀ * R))⁻¹ = k3EdgeConst (1 / 10) (-3 / 10) := by
    refine k3_edgeSet_inv_of_const _ 1 (-3 / 2) (1 / 10) (-3 / 10) (fun e₁ e₂ ↦ ?_)
      (by norm_num) (by norm_num)
    rw [hγ]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, R, G₁,
      k3_transpose_edgeIncSetMatrix_mul_self, k3EdgeConst, Matrix.of_apply]
    by_cases he : e₁ = e₂ <;> simp [he] <;> norm_num
  have hS11 : (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G₁.adjMatrix ℝ -
      (1 / 2 : ℝ) • (G₁.adjMatrix ℝ ^ 2) = k3Const 1 (-3 / 2) := by
    rw [k3_adjMatrix_sq_eq]; ext u v
    by_cases huv : u = v <;> simp [k3Const, huv, G₁] <;> norm_num
  have hC1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 / 2 : ℝ) • G₁.adjMatrix ℝ =
      k3Const 1 (1 / 2) := by
    ext u v; by_cases huv : u = v <;> simp [k3Const, huv, G₁]
  have hexp :
      ((2 : ℝ) + 2) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card (Fin 3) : ℤ)) = 1 := by
    rw [k3_card_edgeSet, Fintype.card_fin, sub_self, zpow_zero]
  have hprod1 :
      (∏ i : Fin (Fintype.card (Fin 3)),
        ((2 : ℝ) + 2 - (1 + (G₂.adjMatrix ℝ).coronalAt 2) * (G₁.adjEigenvalues i + (2 : ℝ)))) =
        -25 / 2 := by
    change (∏ i : Fin 3,
      ((2 : ℝ) + 2 - (1 + (G₂.adjMatrix ℝ).coronalAt 2) * (G₁.adjEigenvalues i + (2 : ℝ)))) =
      -25 / 2
    rw [Fin.prod_univ_three, hγ]
    have h0 := k3_adjEigenvalues 0; have h1 := k3_adjEigenvalues 1; have h2 := k3_adjEigenvalues 2
    simp only [Fin.isValue] at h0 h1 h2
    rw [h0, h1, h2]; norm_num
  rw [hrep, hG2prod, hexp, one_mul, hprod1, hQinv, hγ, hS11, hC1]
  have hmid :
      k3Const 1 (1 / 2) * R * k3EdgeConst (1 / 10) (-3 / 10) * Rᵀ * k3Const 1 (1 / 2) =
        k3Const 1 (1 / 2) * (R * k3EdgeConst (1 / 10) (-3 / 10) * Rᵀ) * k3Const 1 (1 / 2) := by
    simp only [Matrix.mul_assoc]
  rw [hmid]
  dsimp only [G₁, R]
  rw [k3_R_mul_edgeConst_mul_R_transpose, k3Const_mul, k3Const_mul, k3Const_sub, k3Const_det]
  norm_num

/-- **Counterexample to literal Theorem 2 (`main__2_.tex:202-205`)**:
on `G₁ = K₃` (`2`-regular) and `G₂ = K₁` at `x = 1`, all standing and non-pole hypotheses hold,
yet the literal statement (which prints `Rᵀ + Γ_{L(G₂)}(x - 2r₁) Rᵀ A(G₁)` instead of `-`)
fails. -/
theorem literal_thm2_false_completeGraph_three_one :
    let G₁ : SimpleGraph (Fin 3) := completeGraph (Fin 3)
    let G₂ : SimpleGraph (Fin 1) := completeGraph (Fin 1)
    let x : ℝ := 1
    let n₁ : ℕ := Fintype.card (Fin 3)
    let m₁ : ℕ := Fintype.card G₁.edgeSet
    let n₂ : ℕ := Fintype.card (Fin 1)
    let a : ℝ := x - 2 - 2 * (n₂ : ℝ) - 2 * (2 : ℝ)
    let γ : ℝ := (G₂.lapMatrix ℝ).coronalAt (x - 2 * (2 : ℝ))
    let R : Matrix (Fin 3) G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
    (G₁.IsRegularOfDegree 2 ∧ a ≠ 0 ∧
      IsUnit ((x - 2 * (2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - G₂.lapMatrix ℝ) ∧
      (∀ i : Fin n₁,
        x ^ 2 - (2 + 2 * (n₂ : ℝ) + 2 * (2 : ℝ) + G₁.lapEigenvaluesAsc i) * x +
          2 * (2 : ℝ) * (2 + 2 * (n₂ : ℝ) + 2 * (2 : ℝ)) +
          (2 * (2 : ℝ) + (n₂ : ℝ)) * (G₁.lapEigenvaluesAsc i - 2 * (2 : ℝ)) ≠ 0)) ∧
    ((tVertexNbrCorona G₁ G₂).lapMatrix ℝ).charpoly.eval x ≠
      a ^ ((m₁ : ℤ) - (n₁ : ℤ)) *
        (∏ j : Fin (n₂ - 1),
          (x - 2 * (2 : ℝ) - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^ n₁) *
        (∏ i : Fin n₁,
          (x ^ 2 - (2 + 2 * (n₂ : ℝ) + 2 * (2 : ℝ) + G₁.lapEigenvaluesAsc i) * x +
            2 * (2 : ℝ) * (2 + 2 * (n₂ : ℝ) + 2 * (2 : ℝ)) +
            (2 * (2 : ℝ) + (n₂ : ℝ)) * (G₁.lapEigenvaluesAsc i - 2 * (2 : ℝ)))) *
        (((x - (2 : ℝ) * (1 + (n₂ : ℝ))) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - G₁.lapMatrix ℝ -
            γ • (G₁.adjMatrix ℝ ^ 2)) -
          (R - γ • (G₁.adjMatrix ℝ * R)) *
            (a • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) + (1 - γ) • (Rᵀ * R))⁻¹ *
            (Rᵀ + γ • (Rᵀ * G₁.adjMatrix ℝ))).det := by
  dsimp only
  set G₁ : SimpleGraph (Fin 3) := completeGraph (Fin 3)
  set G₂ : SimpleGraph (Fin 1) := completeGraph (Fin 1)
  set R : Matrix (Fin 3) G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
  have ha : (1 : ℝ) - 2 - 2 * (Fintype.card (Fin 1) : ℝ) - 2 * (2 : ℝ) ≠ 0 := by norm_num
  have hG2 :
      IsUnit (((1 : ℝ) - 2 * (2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - G₂.lapMatrix ℝ) := by
    rw [show (1 : ℝ) - 2 * (2 : ℝ) = -3 by norm_num]
    exact k1_lapMatrix_isUnit (-3) (by norm_num)
  have hSub' : ∀ i : Fin 3,
      (1 : ℝ) ^ 2 - (2 + 2 * (Fintype.card (Fin 1) : ℝ) + 2 * (2 : ℝ) +
          G₁.lapEigenvaluesAsc i) * (1 : ℝ) +
        2 * (2 : ℝ) * (2 + 2 * (Fintype.card (Fin 1) : ℝ) + 2 * (2 : ℝ)) +
        (2 * (2 : ℝ) + (Fintype.card (Fin 1) : ℝ)) *
          (G₁.lapEigenvaluesAsc i - 2 * (2 : ℝ)) ≠ 0 :=
    fun i ↦ by rw [k3_lapEigenvaluesAsc i]; fin_cases i <;> simp <;> norm_num
  have hSub : ∀ i : Fin (Fintype.card (Fin 3)),
      (1 : ℝ) ^ 2 - (2 + 2 * (Fintype.card (Fin 1) : ℝ) + 2 * (2 : ℝ) +
          G₁.lapEigenvaluesAsc i) * (1 : ℝ) +
        2 * (2 : ℝ) * (2 + 2 * (Fintype.card (Fin 1) : ℝ) + 2 * (2 : ℝ)) +
        (2 * (2 : ℝ) + (Fintype.card (Fin 1) : ℝ)) *
          (G₁.lapEigenvaluesAsc i - 2 * (2 : ℝ)) ≠ 0 := hSub'
  refine ⟨⟨k3_isRegular, ha, hG2, hSub⟩, ?_⟩
  have hrep := charpoly_eval_lapMatrix_tVertexNbrCorona G₁ G₂ k3_isRegular ha hG2 hSub
  dsimp only at hrep
  simp only [Nat.cast_ofNat] at hrep
  have hγ : (G₂.lapMatrix ℝ).coronalAt ((1 : ℝ) - 2 * (2 : ℝ)) = -1 / 3 := by
    rw [show (1 : ℝ) - 2 * (2 : ℝ) = -3 by norm_num, k1_lapMatrix_coronalAt (-3) (by norm_num)]
    norm_num
  have hQinv :
      (((1 : ℝ) - 2 - 2 * (Fintype.card (Fin 1) : ℝ) - 2 * (2 : ℝ)) •
            (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) +
          (1 - (G₂.lapMatrix ℝ).coronalAt ((1 : ℝ) - 2 * (2 : ℝ))) • (Rᵀ * R))⁻¹ =
        k3EdgeConst (-27 / 85) (-12 / 85) := by
    refine k3_edgeSet_inv_of_const _ (-13 / 3) (4 / 3) (-27 / 85) (-12 / 85)
      (fun e₁ e₂ ↦ ?_) (by norm_num) (by norm_num)
    rw [hγ, Fintype.card_fin]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, R, G₁,
      k3_transpose_edgeIncSetMatrix_mul_self, k3EdgeConst, Matrix.of_apply]
    by_cases he : e₁ = e₂ <;> simp [he] <;> norm_num
  have hS11 :
      ((1 : ℝ) - (2 : ℝ) * (1 + (Fintype.card (Fin 1) : ℝ))) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) - G₁.lapMatrix ℝ -
        (G₂.lapMatrix ℝ).coronalAt ((1 : ℝ) - 2 * (2 : ℝ)) • (G₁.adjMatrix ℝ ^ 2) =
        k3Const (-13 / 3) (4 / 3) := by
    rw [hγ, k3_lapMatrix_eq, k3_adjMatrix_sq_eq, Fintype.card_fin]
    ext u v; by_cases huv : u = v <;> simp [k3Const, huv] <;> norm_num
  have hL : (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 / 3 : ℝ) • G₁.adjMatrix ℝ =
      k3Const 1 (1 / 3) := by
    ext u v; by_cases huv : u = v <;> simp [k3Const, huv, G₁]
  have hR_neg : (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 3 : ℝ) • G₁.adjMatrix ℝ =
      k3Const 1 (-1 / 3) := by
    ext u v; by_cases huv : u = v <;> simp [k3Const, huv, G₁]; norm_num
  have hfacL : R - (-1 / 3 : ℝ) • (G₁.adjMatrix ℝ * R) = k3Const 1 (1 / 3) * R := by
    rw [← hL, show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, neg_smul, sub_neg_eq_add,
      Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hfacR_minus : Rᵀ - (-1 / 3 : ℝ) • (Rᵀ * G₁.adjMatrix ℝ) = Rᵀ * k3Const 1 (1 / 3) := by
    rw [← hL, show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, neg_smul, sub_neg_eq_add,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have hfacR_plus : Rᵀ + (-1 / 3 : ℝ) • (Rᵀ * G₁.adjMatrix ℝ) = Rᵀ * k3Const 1 (-1 / 3) := by
    rw [← hR_neg, show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, neg_smul, ← sub_eq_add_neg,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hexp :
      ((1 : ℝ) - 2 - 2 * (Fintype.card (Fin 1) : ℝ) - 2 * (2 : ℝ)) ^
          ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card (Fin 3) : ℤ)) = 1 := by
    rw [k3_card_edgeSet]; simp only [Fintype.card_fin, sub_self, zpow_zero]
  have hprodTail :
      (∏ j : Fin (Fintype.card (Fin 1) - 1),
        ((1 : ℝ) - 2 * (2 : ℝ) - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^
          Fintype.card (Fin 3)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by exfalso; have := j.isLt; simp at this
  have hprodK3 :
      (∏ i : Fin (Fintype.card (Fin 3)),
        ((1 : ℝ) ^ 2 - (2 + 2 * (Fintype.card (Fin 1) : ℝ) + 2 * (2 : ℝ) +
            G₁.lapEigenvaluesAsc i) * (1 : ℝ) +
          2 * (2 : ℝ) * (2 + 2 * (Fintype.card (Fin 1) : ℝ) + 2 * (2 : ℝ)) +
          (2 * (2 : ℝ) + (Fintype.card (Fin 1) : ℝ)) *
            (G₁.lapEigenvaluesAsc i - 2 * (2 : ℝ)))) = 1445 := by
    change (∏ i : Fin 3,
      ((1 : ℝ) ^ 2 - (2 + 2 * (Fintype.card (Fin 1) : ℝ) + 2 * (2 : ℝ) +
          G₁.lapEigenvaluesAsc i) * (1 : ℝ) +
        2 * (2 : ℝ) * (2 + 2 * (Fintype.card (Fin 1) : ℝ) + 2 * (2 : ℝ)) +
        (2 * (2 : ℝ) + (Fintype.card (Fin 1) : ℝ)) *
          (G₁.lapEigenvaluesAsc i - 2 * (2 : ℝ)))) = 1445
    rw [Fin.prod_univ_three]
    have h0 := k3_lapEigenvaluesAsc 0
    have h1 := k3_lapEigenvaluesAsc 1
    have h2 := k3_lapEigenvaluesAsc 2
    simp only [Fin.isValue] at h0 h1 h2
    rw [h0, h1, h2, Fintype.card_fin]; norm_num
  rw [hrep, hexp, hprodTail, hprodK3, hQinv, hS11, hγ, hfacL, hfacR_minus, hfacR_plus]
  have hmid1 :
      k3Const 1 (1 / 3) * R * k3EdgeConst (-27 / 85) (-12 / 85) * (Rᵀ * k3Const 1 (1 / 3)) =
        k3Const 1 (1 / 3) * (R * k3EdgeConst (-27 / 85) (-12 / 85) * Rᵀ) * k3Const 1 (1 / 3) := by
    simp only [Matrix.mul_assoc]
  have hmid2 :
      k3Const 1 (1 / 3) * R * k3EdgeConst (-27 / 85) (-12 / 85) * (Rᵀ * k3Const 1 (-1 / 3)) =
        k3Const 1 (1 / 3) * (R * k3EdgeConst (-27 / 85) (-12 / 85) * Rᵀ) *
          k3Const 1 (-1 / 3) := by
    simp only [Matrix.mul_assoc]
  rw [hmid1, hmid2]
  dsimp only [G₁, R]
  rw [k3_R_mul_edgeConst_mul_R_transpose, k3Const_mul, k3Const_mul, k3Const_mul,
    k3Const_sub, k3Const_sub, k3Const_det, k3Const_det]
  norm_num

end Counterexamples

end Papers.arxiv_2509_12342
