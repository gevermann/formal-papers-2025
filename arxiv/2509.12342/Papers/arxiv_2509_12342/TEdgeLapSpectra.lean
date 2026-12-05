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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_12342.TEdgeAdjSpectra

/-!
# Combinatorial Laplacian Spectra of the T-Edge Neighbourhood Corona

Formalization of Section 2.2.2 of `arXiv:2509.12342v1` (Mukherjee, Chakraborty, Das) on the
Laplacian characteristic polynomial, spectrum, and $L$-cospectrality of `tEdgeNbrCorona G₁ G₂`.

## Main declarations

- **Theorem 4 (repaired) & counterexample**: `tEdgeLapQuad`, `tEdgeLapQuad_def`,
  `charpoly_eval_lapMatrix_tEdgeNbrCorona`, `literalThm4Quad`, `literalThm4Quad_def`,
  `literal_thm4_false_completeGraph_three_one`.
- **Corollary 2.4 (repaired) & counterexample**: `tEdgeLapCubic`, `tEdgeLapCubic_def`,
  `eval_tEdgeLapCubic`, `monic_tEdgeLapCubic`, `natDegree_tEdgeLapCubic`,
  `pow_mul_charpoly_lapMatrix_tEdgeNbrCorona_regular`,
  `charpoly_lapMatrix_tEdgeNbrCorona_regular`, `card_roots_tEdgeLapCubic_eq_three`,
  `spectrumMultiset_lap_tEdgeNbrCorona_regular`, `literalCor24Cubic`, `literalCor24Cubic_def`,
  `literal_cor2_4_false_completeGraph_three_one`.
- **Corollary 2.5**: `areLapCospectral_tEdgeNbrCorona`, `areLapCospectral_tEdgeNbrCorona_left`,
  `areLapCospectral_tEdgeNbrCorona_right`, `areLapCospectral_and_not_isRegular_tEdgeNbrCorona`,
  `nonRegular_areLapCospectral_tEdgeNbrCorona_example`.

## Formalization notes (`main__2_.tex`, lines 395–493)

- **Theorem 4 (`\label{t4}`, lines 409–411)**: omits $(x - 2)^{m_1}$ ($\mu_1(G_2) = 0$) and has
  sign/coefficient slips in the quadratic factor (`K₃, K₁` gives `380192 ≠ 0` at `x = 0`).
- **Corollary 2.4 (line 484)**: propagates those slips into the cubic factor and unnecessarily
  assumes `G₂` regular (`K₃, K₁` gives `-3252744 ≠ 0` at `x = 0`). Both sharp repairs are proved.
-/

public section

namespace Papers.arxiv_2509_12342

open Matrix SimpleGraph
open scoped Matrix Polynomial Kronecker Papers.arxiv_2509_12342

/-! ### 1. Theorem 4 (Repaired) and Literal Counterexample -/

section Theorem4

/-- Repaired quadratic factor `tEdgeLapQuad r₁ n₂ γ lam x` appearing in the Laplacian
characteristic polynomial of `tEdgeNbrCorona G₁ G₂` (Theorem 4). -/
def tEdgeLapQuad (r₁ n₂ γ lam x : ℝ) : ℝ :=
  x ^ 2 - (r₁ * (3 + n₂) + 2 + r₁ * γ - (2 - γ) * lam) * x + (1 - γ) * lam ^ 2 -
    (r₁ * (3 + n₂) + 3 - 2 * γ) * lam + r₁ * (r₁ * (2 + n₂) + 2 * n₂ + 3) +
    r₁ * (r₁ + 2) * γ

/-- Definitional expansion of `tEdgeLapQuad`. -/
theorem tEdgeLapQuad_def (r₁ n₂ γ lam x : ℝ) :
    tEdgeLapQuad r₁ n₂ γ lam x =
      x ^ 2 - (r₁ * (3 + n₂) + 2 + r₁ * γ - (2 - γ) * lam) * x + (1 - γ) * lam ^ 2 -
        (r₁ * (3 + n₂) + 3 - 2 * γ) * lam + r₁ * (r₁ * (2 + n₂) + 2 * n₂ + 3) +
        r₁ * (r₁ + 2) * γ := by rfl

private lemma charpoly_eval_lapMatrix_tEdgeNbrCorona_aux {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) {x : ℝ} (hx2r : x - 2 - 2 * (r₁ : ℝ) ≠ 0)
    (hG2 : IsUnit ((x - 2) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ)) :
    ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly.eval x =
      (x - 2 - 2 * (r₁ : ℝ)) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card V₁ : ℤ)) *
        ((x - 2) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ).det ^ Fintype.card G₁.edgeSet *
        ∏ i : Fin (Fintype.card V₁),
          tEdgeLapQuad r₁ (Fintype.card V₂) ((G₂.lapMatrix ℝ).coronalAt (x - 2))
            ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i) x := by
  let _ : DecidableRel G₁.lineGraph.Adj := instDecidableRelLineGraphAdj
  let R : Matrix V₁ G₁.edgeSet ℝ := edgeIncSetMatrix G₁ ℝ
  let n₁ : ℕ := Fintype.card V₁; let m₁ : ℕ := Fintype.card G₁.edgeSet
  let n₂ : ℕ := Fintype.card V₂
  let Q : Matrix V₂ V₂ ℝ := (x - 2) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ
  let γ : ℝ := (G₂.lapMatrix ℝ).coronalAt (x - 2); let c₂ : ℝ := 1 - γ
  let d : ℝ := x - 2 - 2 * (r₁ : ℝ); let c₁ : ℝ := x - (r₁ : ℝ) * (3 + (n₂ : ℝ))
  let M : Matrix (V₁ ⊕ G₁.edgeSet) (V₁ ⊕ G₁.edgeSet) ℝ :=
    Matrix.fromBlocks
      ((x - (r₁ : ℝ) * (1 + (n₂ : ℝ))) • (1 : Matrix V₁ V₁ ℝ) - G₁.lapMatrix ℝ) R Rᵀ
      ((x - 2 * (r₁ : ℝ)) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) + G₁.lineGraph.adjMatrix ℝ)
  let N : Matrix (V₁ ⊕ G₁.edgeSet) (G₁.edgeSet × V₂) ℝ := sumKronOnesRight R 0 V₂
  have hmat :
      x • (1 : Matrix ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂))
          ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) ℝ) - (tEdgeNbrCorona G₁ G₂).lapMatrix ℝ =
        Matrix.fromBlocks M N Nᵀ ((1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) ⊗ₖ Q) := by
    rw [lapMatrix_tEdgeNbrCorona_of_regular G₂ hG₁ ℝ]
    ext ((u | e₁) | ⟨e₁', u₂⟩) ((v | e₂) | ⟨e₂', v₂⟩) <;> try (simp [M, N, R]; done)
    · by_cases huv : u = v <;> simp [M, n₂, huv]; ring
    · by_cases he : e₁ = e₂ <;> simp [M, he]
    · by_cases he : e₁' = e₂' <;> by_cases huv : u₂ = v₂ <;> simp [Q, he, huv]; ring
  have hschur1 :
      (Matrix.fromBlocks M N Nᵀ ((1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) ⊗ₖ Q)).det =
        Q.det ^ m₁ * (M - N * ((1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) ⊗ₖ Q)⁻¹ * Nᵀ).det := by
    rw [Matrix.det_fromBlocks_of_isUnit_bottomRight _ _ _ (Matrix.isUnit_one_kronecker hG2),
      Matrix.det_one_kronecker]
  have hcor :
      N * ((1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) ⊗ₖ Q)⁻¹ * Nᵀ =
        Matrix.fromBlocks (γ • (R * Rᵀ)) (0 : Matrix V₁ G₁.edgeSet ℝ)
          (0 : Matrix G₁.edgeSet V₁ ℝ) (0 : Matrix G₁.edgeSet G₁.edgeSet ℝ) := by
    have hsum : (∑ u : V₂, ∑ v : V₂, Q⁻¹ u v) = γ := by simp [γ, Q, Matrix.coronalAt_def]
    rw [Matrix.inv_one_kronecker Q]
    simpa [N, hsum] using sumKronOnesRight_mul_one_kronecker_mul_transpose R
      (0 : Matrix G₁.edgeSet G₁.edgeSet ℝ) R (0 : Matrix G₁.edgeSet G₁.edgeSet ℝ) Q⁻¹
  let S₁₁ : Matrix V₁ V₁ ℝ := c₁ • (1 : Matrix V₁ V₁ ℝ) + c₂ • (R * Rᵀ)
  have hS :
      M - N * ((1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) ⊗ₖ Q)⁻¹ * Nᵀ =
        Matrix.fromBlocks S₁₁ R Rᵀ (d • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) + Rᵀ * R) := by
    rw [hcor]; ext (u | e₁) (v | e₂) <;> try (simp [M]; done)
    · have hL := congrArg (fun A : Matrix V₁ V₁ ℝ ↦ A u v)
        (edgeIncSetMatrix_mul_transpose_eq_two_mul_sub_lapMatrix hG₁ ℝ)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hL
      simp only [M, S₁₁, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, c₁, c₂]; linarith
    · have he := congrArg (fun A : Matrix G₁.edgeSet G₁.edgeSet ℝ ↦ A e₁ e₂)
        (transpose_edgeIncSetMatrix_mul_self G₁ ℝ)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at he
      simp only [M, Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, sub_zero,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, d]; linarith
  have hS_det :
      (Matrix.fromBlocks S₁₁ R Rᵀ (d • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) + Rᵀ * R)).det =
        d ^ m₁ * (S₁₁ - R * (d⁻¹ • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) *
          (-Rᵀ * S₁₁ + Rᵀ)).det := by
    let E : Matrix (V₁ ⊕ G₁.edgeSet) (V₁ ⊕ G₁.edgeSet) ℝ :=
      Matrix.fromBlocks (1 : Matrix V₁ V₁ ℝ) 0 (-Rᵀ) (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)
    have hES : E * Matrix.fromBlocks S₁₁ R Rᵀ (d • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) +
        Rᵀ * R) = Matrix.fromBlocks S₁₁ R (-Rᵀ * S₁₁ + Rᵀ)
        (d • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul]; congr 1; simp
    have hd_unit : IsUnit (d • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
      exact (pow_ne_zero m₁ hx2r).isUnit
    have hd_inv := Matrix.inv_eq_right_inv (show (d • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) *
        (d⁻¹ • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) = 1 by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hx2r,
        one_smul])
    rw [← one_mul (Matrix.fromBlocks S₁₁ R Rᵀ _).det, ← (by simp [E] : E.det = 1),
      ← Matrix.det_mul, hES, Matrix.det_fromBlocks_of_isUnit_bottomRight _ _ _ hd_unit, hd_inv,
      Matrix.det_smul, Matrix.det_one, mul_one]
  have hschur2_mat :
      S₁₁ - R * (d⁻¹ • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) * (-Rᵀ * S₁₁ + Rᵀ) =
        d⁻¹ • ((d * c₁) • (1 : Matrix V₁ V₁ ℝ) + (d * c₂ - (1 - c₁)) • (R * Rᵀ) +
          c₂ • (R * Rᵀ) ^ 2) := by
    have hmul : R * (d⁻¹ • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)) * (-Rᵀ * S₁₁ + Rᵀ) =
        d⁻¹ • (-(c₁ • (R * Rᵀ) + c₂ • (R * Rᵀ) ^ 2) + R * Rᵀ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_add, Matrix.neg_mul,
        Matrix.mul_neg, ← Matrix.mul_assoc]
      dsimp only [S₁₁]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, ← sq]
    rw [hmul]; conv_lhs => rw [show S₁₁ = d⁻¹ • (d • S₁₁) by
      rw [smul_smul, inv_mul_cancel₀ hx2r, one_smul], ← smul_sub]
    congr 1; ext u v; simp [S₁₁]; ring
  let a : ℝ := d * c₁ + (d * c₂ - (1 - c₁)) * (r₁ : ℝ) + c₂ * (r₁ : ℝ) ^ 2
  let b : ℝ := d * c₂ - (1 - c₁) + c₂ * (2 * (r₁ : ℝ))
  have hquad_mat :
      (d * c₁) • (1 : Matrix V₁ V₁ ℝ) + (d * c₂ - (1 - c₁)) • (R * Rᵀ) + c₂ • (R * Rᵀ) ^ 2 =
        a • (1 : Matrix V₁ V₁ ℝ) + b • G₁.adjMatrix ℝ + c₂ • (G₁.adjMatrix ℝ) ^ 2 := by
    rw [edgeIncSetMatrix_mul_transpose_of_regular hG₁ ℝ, sq, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← sq, smul_pow,
      one_pow]
    ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, a, b]; ring
  have hquad_det :
      (a • (1 : Matrix V₁ V₁ ℝ) + b • G₁.adjMatrix ℝ + c₂ • (G₁.adjMatrix ℝ) ^ 2).det =
        ∏ i : Fin n₁,
          tEdgeLapQuad r₁ (Fintype.card V₂) γ ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i) x := by
    rw [det_quad_poly_adjMatrix G₁ a b c₂]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show G₁.adjEigenvalues i = (r₁ : ℝ) - G₁.lapEigenvaluesAsc i by
      linarith [hG₁.lapEigenvaluesAsc_eq_sub_adjEigenvalues i]]
    dsimp only [a, b, d, c₁, c₂, tEdgeLapQuad]; ring
  rw [eval_charpoly_eq_det_sub, hmat, hschur1, hS, hS_det, hschur2_mat, Matrix.det_smul,
    hquad_mat, hquad_det]
  change Q.det ^ m₁ * (d ^ m₁ * ((d⁻¹) ^ n₁ * _)) = _
  rw [← mul_assoc (d ^ m₁) ((d⁻¹) ^ n₁) _, show d ^ m₁ * (d⁻¹) ^ n₁ = d ^ ((m₁ : ℤ) - (n₁ : ℤ))
    by rw [zpow_sub₀ hx2r, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]]; ring

/-- **Theorem 4 (repaired)**: For an `r₁`-regular graph `G₁` (`|V₁| = n₁`, `|E(G₁)| = m₁`), any
graph `G₂` on a nonempty finite vertex set `V₂` (`|V₂| = n₂`), and any `x : ℝ` with
`x - 2 - 2 * r₁ ≠ 0` and `(x - 2) • 1 - L(G₂)` invertible, the Laplacian characteristic polynomial
evaluation of `tEdgeNbrCorona G₁ G₂` at `x` equals `(x - 2 - 2 r₁)^(m₁ - n₁) * (x - 2)^m₁ *`
`∏_{j=1}^{n₂-1} (x - 2 - μⱼ(G₂))^m₁ * ∏_i tEdgeLapQuad(...)`. -/
theorem charpoly_eval_lapMatrix_tEdgeNbrCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) {x : ℝ} (hx2r : x - 2 - 2 * (r₁ : ℝ) ≠ 0)
    (hG2 : IsUnit ((x - 2) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ)) :
    ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly.eval x =
      (x - 2 - 2 * (r₁ : ℝ)) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card V₁ : ℤ)) *
        (x - 2) ^ Fintype.card G₁.edgeSet *
        (∏ j : Fin (Fintype.card V₂ - 1),
          (x - 2 - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^ Fintype.card G₁.edgeSet) *
        ∏ i : Fin (Fintype.card V₁),
          tEdgeLapQuad r₁ (Fintype.card V₂) ((G₂.lapMatrix ℝ).coronalAt (x - 2))
            ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i) x := by
  rw [charpoly_eval_lapMatrix_tEdgeNbrCorona_aux G₂ hG₁ hx2r hG2,
    G₂.det_sub_lapMatrix_eq_mul_prod_tail (x - 2), mul_pow, Finset.prod_pow]; ring

/-- Literal quadratic factor written in Theorem 4 (`main__2_.tex:410-411`). -/
def literalThm4Quad (r₁ n₂ γ lam x : ℝ) : ℝ :=
  x ^ 2 - (r₁ * (7 + n₂) + 2 - r₁ * γ + (2 - γ) * lam) * x + (1 + γ) * lam ^ 2 +
    r₁ * (3 + n₂) * (2 * r₁ + 2) + 4 * r₁ ^ 2 + 3 * r₁ + r₁ ^ 2 * n₂ +
    (r₁ * (7 + n₂) + 3 - (4 * r₁ + 2) * γ) * lam - r₁ * (r₁ + 2) * γ

/-- Definitional expansion of `literalThm4Quad`. -/
theorem literalThm4Quad_def (r₁ n₂ γ lam x : ℝ) :
    literalThm4Quad r₁ n₂ γ lam x =
      x ^ 2 - (r₁ * (7 + n₂) + 2 - r₁ * γ + (2 - γ) * lam) * x + (1 + γ) * lam ^ 2 +
        r₁ * (3 + n₂) * (2 * r₁ + 2) + 4 * r₁ ^ 2 + 3 * r₁ + r₁ ^ 2 * n₂ +
        (r₁ * (7 + n₂) + 3 - (4 * r₁ + 2) * γ) * lam - r₁ * (r₁ + 2) * γ := by rfl

private lemma card_edgeSet_K3 : Fintype.card (completeGraph (Fin 3)).edgeSet = 3 := by
  rw [← Fintype.card_congr (completeGraph (Fin 3)).edgeFinsetEquivEdgeSet, Fintype.card_coe]
  decide

private lemma charpoly_eval_zero_tEdgeNbrCorona_K3_K1 :
    ((tEdgeNbrCorona (completeGraph (Fin 3)) (completeGraph (Fin 1))).lapMatrix ℝ).charpoly.eval
        0 = 0 := by
  let _ : Nonempty ((Fin 3 ⊕ (completeGraph (Fin 3)).edgeSet) ⊕
      ((completeGraph (Fin 3)).edgeSet × Fin 1)) := ⟨Sum.inl (Sum.inl 0)⟩
  rw [eval_charpoly_eq_det_sub, det_sub_lapMatrix_eq_mul_prod_tail _ 0, zero_mul]

private lemma prod_K3_lam (f : ℝ → ℝ) :
    (∏ i : Fin (Fintype.card (Fin 3)),
        f ((2 : ℝ) - (completeGraph (Fin 3)).lapEigenvaluesAsc i)) = f 2 * f (-1) * f (-1) := by
  rw [← Equiv.prod_comp (finCongr (Fintype.card_fin 3)).symm, Fin.prod_univ_three]
  change f ((2 : ℝ) - (completeGraph (Fin 3)).lapEigenvaluesAsc 0) *
      f ((2 : ℝ) - (completeGraph (Fin 3)).lapEigenvaluesAsc 1) *
      f ((2 : ℝ) - (completeGraph (Fin 3)).lapEigenvaluesAsc 2) = _
  rw [lapEigenvaluesAsc_top_fin_three_zero, lapEigenvaluesAsc_top_fin_three_one,
    lapEigenvaluesAsc_top_fin_three_two]; norm_num

/-- **Counterexample to literal Theorem 4 (`main__2_.tex:409-411`)**: on `G₁ = K₃`
(`r₁ = 2`, `n₁ = m₁ = 3`) and `G₂ = K₁` (`n₂ = 1`) at `x = 0`, the Theorem 4 invertibility
hypotheses hold, the literal formula from `main__2_.tex:409-411` evaluates to `380192 ≠ 0`, and
the actual Laplacian characteristic polynomial evaluates to `0`. -/
theorem literal_thm4_false_completeGraph_three_one :
    let G₁ := completeGraph (Fin 3)
    let G₂ := completeGraph (Fin 1)
    let x : ℝ := 0
    let γ : ℝ := (G₂.lapMatrix ℝ).coronalAt (x - 2)
    let literalRHS : ℝ :=
      (x - 2 - 2 * (2 : ℝ)) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card (Fin 3) : ℤ)) *
        (∏ j : Fin (Fintype.card (Fin 1) - 1),
          (x - 2 - G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) ^ Fintype.card G₁.edgeSet) *
        ∏ i : Fin (Fintype.card (Fin 3)),
          literalThm4Quad 2 (Fintype.card (Fin 1)) γ ((2 : ℝ) - G₁.lapEigenvaluesAsc i) x
    G₁.IsRegularOfDegree 2 ∧
      (x - 2 - 2 * (2 : ℝ) ≠ 0) ∧
      IsUnit ((x - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - G₂.lapMatrix ℝ) ∧
      literalRHS = 380192 ∧
      ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly.eval x = 0 ∧
      literalRHS ≠ ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly.eval x := by
  extract_lets G₁ G₂ x γ literalRHS
  have hK3_reg : G₁.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hK1 : G₂.lapMatrix ℝ = 0 := by
    ext i j; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
    simp [G₂, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  have hU : IsUnit ((x - 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - G₂.lapMatrix ℝ) := by
    rw [hK1, sub_zero, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, pow_one]; exact (by norm_num [x] : x - 2 ≠ 0).isUnit
  have hγ : γ = -1 / 2 := by
    dsimp only [γ, x, G₂]
    rw [(completeGraph (Fin 1)).coronalAt_lapMatrix hU (by norm_num), Fintype.card_fin]; norm_num
  have _ : IsEmpty (Fin (Fintype.card (Fin 1) - 1)) := by simp
  have hexp : (Fintype.card G₁.edgeSet : ℤ) - (Fintype.card (Fin 3) : ℤ) = 0 := by
    dsimp only [G₁]; rw [card_edgeSet_K3, Fintype.card_fin]; norm_num
  have hlit : literalRHS = 380192 := by
    dsimp only [literalRHS, G₁, G₂, x]
    rw [hexp, zpow_zero, Fintype.prod_empty, mul_one, one_mul, hγ,
      prod_K3_lam (fun lam ↦ literalThm4Quad 2 (Fintype.card (Fin 1)) (-1 / 2) lam 0),
      show (Fintype.card (Fin 1) : ℝ) = 1 by simp]
    norm_num [literalThm4Quad_def]
  exact ⟨hK3_reg, by norm_num [x], hU, hlit, charpoly_eval_zero_tEdgeNbrCorona_K3_K1,
    by rw [hlit, charpoly_eval_zero_tEdgeNbrCorona_K3_K1]; norm_num⟩

end Theorem4

/-! ### 2. Corollary 2.4 (Repaired) and Literal Counterexample -/

section Corollary24

/-- Repaired cubic factor appearing in the Laplacian characteristic polynomial and spectrum of
`tEdgeNbrCorona G₁ G₂` when `G₁` is `r₁`-regular (Corollary 2.4). -/
noncomputable def tEdgeLapCubic (r₁ n₂ lam : ℝ) : ℝ[X] :=
  Polynomial.X ^ 3 - Polynomial.C (r₁ * (3 + n₂) + 4 - 2 * lam) * Polynomial.X ^ 2 +
    Polynomial.C (lam ^ 2 - (r₁ * (3 + n₂) + n₂ + 7) * lam +
      2 * r₁ * (3 + n₂) + 4 - r₁ * n₂ + r₁ * (r₁ * (2 + n₂) + 2 * n₂ + 3)) * Polynomial.X +
    Polynomial.C (-(2 + n₂) * lam ^ 2 + (2 * r₁ * (3 + n₂) + 6 + 2 * n₂) * lam -
      2 * r₁ * (r₁ * (2 + n₂) + 2 * n₂ + 3) + r₁ * (r₁ + 2) * n₂)

/-- Definitional expansion of `tEdgeLapCubic`. -/
theorem tEdgeLapCubic_def (r₁ n₂ lam : ℝ) :
    tEdgeLapCubic r₁ n₂ lam =
      Polynomial.X ^ 3 - Polynomial.C (r₁ * (3 + n₂) + 4 - 2 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (lam ^ 2 - (r₁ * (3 + n₂) + n₂ + 7) * lam +
          2 * r₁ * (3 + n₂) + 4 - r₁ * n₂ + r₁ * (r₁ * (2 + n₂) + 2 * n₂ + 3)) * Polynomial.X +
        Polynomial.C (-(2 + n₂) * lam ^ 2 + (2 * r₁ * (3 + n₂) + 6 + 2 * n₂) * lam -
          2 * r₁ * (r₁ * (2 + n₂) + 2 * n₂ + 3) + r₁ * (r₁ + 2) * n₂) := by rfl

/-- Pointwise evaluation of `tEdgeLapCubic r₁ n₂ lam`. -/
@[simp]
theorem eval_tEdgeLapCubic (r₁ n₂ lam x : ℝ) :
    (tEdgeLapCubic r₁ n₂ lam).eval x =
      x ^ 3 - (r₁ * (3 + n₂) + 4 - 2 * lam) * x ^ 2 +
        (lam ^ 2 - (r₁ * (3 + n₂) + n₂ + 7) * lam +
          2 * r₁ * (3 + n₂) + 4 - r₁ * n₂ + r₁ * (r₁ * (2 + n₂) + 2 * n₂ + 3)) * x +
        (-(2 + n₂) * lam ^ 2 + (2 * r₁ * (3 + n₂) + 6 + 2 * n₂) * lam -
          2 * r₁ * (r₁ * (2 + n₂) + 2 * n₂ + 3) + r₁ * (r₁ + 2) * n₂) := by
  simp [tEdgeLapCubic_def]

/-- Every `tEdgeLapCubic` is a monic polynomial. -/
theorem monic_tEdgeLapCubic (r₁ n₂ lam : ℝ) : (tEdgeLapCubic r₁ n₂ lam).Monic := by
  rw [tEdgeLapCubic_def, sub_eq_add_neg, add_assoc, add_assoc]
  exact (Polynomial.monic_X_pow 3).add_of_left (by compute_degree!)

/-- Every `tEdgeLapCubic` has natural degree `3`. -/
@[simp]
theorem natDegree_tEdgeLapCubic (r₁ n₂ lam : ℝ) :
    (tEdgeLapCubic r₁ n₂ lam).natDegree = 3 := by
  rw [tEdgeLapCubic_def, sub_eq_add_neg, add_assoc, add_assoc]; compute_degree!

private lemma mul_sub_two_tEdgeLapQuad_eq_eval_tEdgeLapCubic (r₁ n₂ lam : ℝ) {x : ℝ}
    (hx2 : x - 2 ≠ 0) :
    (x - 2) * tEdgeLapQuad r₁ n₂ (n₂ / (x - 2)) lam x =
      (tEdgeLapCubic r₁ n₂ lam).eval x := by
  rw [tEdgeLapQuad_def, eval_tEdgeLapCubic]; field_simp [hx2]; ring

/-- **Unconditional polynomial identity for Corollary 2.4 (repaired)**: for an `r₁`-regular graph
`G₁` (`|V₁| = n₁`, `|E(G₁)| = m₁`) and any finite graph `G₂` on a nonempty vertex set `V₂`
(`|V₂| = n₂`), without requiring `n₁ ≤ m₁` or regularity of `G₂`,
`(X - 2 - 2 r₁)^n₁ * (X - 2)^n₁ * χ_{L(G₁ ⊟_T G₂)}(X)` equals
`(X - 2 - 2 r₁)^m₁ * (X - 2)^m₁ * ∏_{j=1}^{n₂-1} (X - 2 - μⱼ(G₂))^m₁ * ∏_i tEdgeLapCubic(...)`. -/
theorem pow_mul_charpoly_lapMatrix_tEdgeNbrCorona_regular {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂] {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    (Polynomial.X - Polynomial.C (2 + 2 * (r₁ : ℝ))) ^ Fintype.card V₁ *
        (Polynomial.X - Polynomial.C (2 : ℝ)) ^ Fintype.card V₁ *
        ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 + 2 * (r₁ : ℝ))) ^ Fintype.card G₁.edgeSet *
        (Polynomial.X - Polynomial.C (2 : ℝ)) ^ Fintype.card G₁.edgeSet *
        (∏ j : Fin (Fintype.card V₂ - 1),
          (Polynomial.X - Polynomial.C (2 + G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩)) ^
            Fintype.card G₁.edgeSet) *
        ∏ i : Fin (Fintype.card V₁),
          tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i) := by
  let S : Set ℝ := {2 + 2 * (r₁ : ℝ)} ∪ {2} ∪
    {x : ℝ | ¬ IsUnit ((x - 2) • (1 : Matrix V₂ V₂ ℝ) - G₂.lapMatrix ℝ)}
  have hS : S.Finite := ((Set.finite_singleton _).union (Set.finite_singleton _)).union
    ((Matrix.finite_not_isUnit_charmatrix_eval (G₂.lapMatrix ℝ)).preimage
      (fun _ _ _ _ hab ↦ by linarith))
  refine Polynomial.eq_of_eval_eq_outside_finite hS fun x hx ↦ ?_
  simp only [S, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at hx
  rcases hx with ⟨⟨hx2r', hx2'⟩, hG2⟩
  have hx2r : x - 2 - 2 * (r₁ : ℝ) ≠ 0 := fun h ↦ hx2r' (by linarith)
  have hx2 : x - 2 ≠ 0 := sub_ne_zero.mpr hx2'
  have hthm := charpoly_eval_lapMatrix_tEdgeNbrCorona G₂ hG₁ hx2r hG2
  rw [G₂.coronalAt_lapMatrix hG2 hx2] at hthm
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod]
  rw [hthm]
  have hpow2r : (x - 2 - 2 * (r₁ : ℝ)) ^ Fintype.card G₁.edgeSet =
      (x - 2 - 2 * (r₁ : ℝ)) ^ Fintype.card V₁ *
        (x - 2 - 2 * (r₁ : ℝ)) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card V₁ : ℤ)) := by
    rw [zpow_sub₀ hx2r, zpow_natCast, zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero _ hx2r)]
  have hcub : (∏ i : Fin (Fintype.card V₁),
        (tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i)).eval x) =
      (x - 2) ^ Fintype.card V₁ * ∏ i : Fin (Fintype.card V₁),
        tEdgeLapQuad r₁ (Fintype.card V₂) ((Fintype.card V₂ : ℝ) / (x - 2))
          ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i) x := by
    rw [show (x - 2) ^ Fintype.card V₁ = ∏ _i : Fin (Fintype.card V₁), (x - 2) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (mul_sub_two_tEdgeLapQuad_eq_eval_tEdgeLapCubic r₁
      (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i) hx2).symm
  simp only [sub_add_eq_sub_sub]; rw [hpow2r, hcub]; ring

/-- **Corollary 2.4 (repaired characteristic polynomial)**: for an `r₁`-regular graph `G₁` with
`card V₁ ≤ card G₁.edgeSet` and any graph `G₂` on a nonempty finite vertex set `V₂`,
`χ_{L(G₁ ⊟_T G₂)}(X)` factors as `(X - 2 - 2 r₁)^(m₁ - n₁) * (X - 2)^(m₁ - n₁) *`
`∏_{j=1}^{n₂-1} (X - 2 - μⱼ(G₂))^m₁ * ∏_i tEdgeLapCubic(...)`. -/
theorem charpoly_lapMatrix_tEdgeNbrCorona_regular {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hle : Fintype.card V₁ ≤ Fintype.card G₁.edgeSet) :
    ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 + 2 * (r₁ : ℝ))) ^
          (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (Polynomial.X - Polynomial.C (2 : ℝ)) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (∏ j : Fin (Fintype.card V₂ - 1),
          (Polynomial.X - Polynomial.C (2 + G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩)) ^
            Fintype.card G₁.edgeSet) *
        ∏ i : Fin (Fintype.card V₁),
          tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i) := by
  let p : ℝ[X] := (Polynomial.X - Polynomial.C (2 + 2 * (r₁ : ℝ))) ^ Fintype.card V₁ *
    (Polynomial.X - Polynomial.C (2 : ℝ)) ^ Fintype.card V₁
  have hreg : IsRegular p :=
    (((Polynomial.monic_X_sub_C _).pow _).mul ((Polynomial.monic_X_sub_C _).pow _)).isRegular
  refine hreg.left ?_
  have hpow := pow_mul_charpoly_lapMatrix_tEdgeNbrCorona_regular G₂ hG₁
  have hsplit (a : ℝ[X]) : a ^ Fintype.card G₁.edgeSet =
      a ^ Fintype.card V₁ * a ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hsplit (Polynomial.X - Polynomial.C (2 + 2 * (r₁ : ℝ))),
    hsplit (Polynomial.X - Polynomial.C (2 : ℝ))] at hpow
  change p * ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly = _; rw [hpow]; ring

/-- Every repaired cubic factor `tEdgeLapCubic r₁ n₂ (r₁ - μᵢ(G₁))` splits completely over `ℝ`
(has `3` real roots counting multiplicity), unconditionally for `[Nonempty V₂]`. -/
theorem card_roots_tEdgeLapCubic_eq_three {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {r₁ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (i : Fin (Fintype.card V₁)) :
    (tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i)).roots.card = 3 := by
  classical
  let _ : Fintype G₁.edgeSet := Fintype.ofFinite _
  let p₁ : ℝ[X] := (Polynomial.X - Polynomial.C (2 + 2 * (r₁ : ℝ))) ^ Fintype.card V₁
  let p₂ : ℝ[X] := (Polynomial.X - Polynomial.C (2 : ℝ)) ^ Fintype.card V₁
  let χ : ℝ[X] := ((tEdgeNbrCorona G₁ (⊥ : SimpleGraph V₂)).lapMatrix ℝ).charpoly
  have hp₁ := (Polynomial.monic_X_sub_C (2 + 2 * (r₁ : ℝ))).pow (Fintype.card V₁)
  have hp₂ := (Polynomial.monic_X_sub_C (2 : ℝ)).pow (Fintype.card V₁)
  have hF0 : p₁ * p₂ * χ ≠ 0 := ((hp₁.mul hp₂).mul (Matrix.charpoly_monic _)).ne_zero
  have hdvd :
      tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i) ∣ p₁ * p₂ * χ := by
    rw [show p₁ * p₂ * χ = _ from
      pow_mul_charpoly_lapMatrix_tEdgeNbrCorona_regular (⊥ : SimpleGraph V₂) hG₁]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have hFroots : (p₁ * p₂ * χ).roots.card = (p₁ * p₂ * χ).natDegree := by
    have hp₁₂ : p₁ * p₂ ≠ 0 := (hp₁.mul hp₂).ne_zero
    have hcardχ : χ.roots.card = Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) := by
      simpa [χ, SimpleGraph.lapSpectrumMultiset_def] using
        (tEdgeNbrCorona G₁ (⊥ : SimpleGraph V₂)).card_lapSpectrumMultiset
    rw [Polynomial.roots_mul hF0, Multiset.card_add, Polynomial.roots_mul hp₁₂, Multiset.card_add,
      Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
      Multiset.card_replicate, Multiset.card_replicate, hcardχ,
      Polynomial.natDegree_mul hp₁₂ (Matrix.charpoly_monic _).ne_zero,
      Polynomial.natDegree_mul hp₁.ne_zero hp₂.ne_zero, Matrix.charpoly_natDegree_eq_dim _,
      (Polynomial.monic_X_sub_C _).natDegree_pow, (Polynomial.monic_X_sub_C _).natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, mul_one]
  rw [← natDegree_tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i)]
  exact Polynomial.card_roots_eq_natDegree_of_dvd hF0 hdvd hFroots

/-- **Corollary 2.4 (repaired Laplacian spectrum multiset)**: for an `r₁`-regular graph `G₁` with
`card V₁ ≤ card G₁.edgeSet` and any graph `G₂` on a nonempty finite vertex set `V₂`, the real
Laplacian spectrum multiset `(tEdgeNbrCorona G₁ G₂).lapSpectrumMultiset` is the sum of parts
`(i)`–`(iv)`, and each cubic factor in `(iv)` has `3` real roots counting multiplicity. -/
theorem spectrumMultiset_lap_tEdgeNbrCorona_regular {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Nonempty V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hle : Fintype.card V₁ ≤ Fintype.card G₁.edgeSet) :
    (tEdgeNbrCorona G₁ G₂).lapSpectrumMultiset =
      (∑ j : Fin (Fintype.card V₂ - 1),
          Multiset.replicate (Fintype.card G₁.edgeSet)
            (2 + G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩)) +
        Multiset.replicate (Fintype.card G₁.edgeSet - Fintype.card V₁) (2 + 2 * (r₁ : ℝ)) +
        Multiset.replicate (Fintype.card G₁.edgeSet - Fintype.card V₁) 2 +
        ∑ i : Fin (Fintype.card V₁),
          (tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i)).roots ∧
      ∀ i : Fin (Fintype.card V₁),
        (tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i)).roots.card =
          3 := by
  refine ⟨?_, fun i ↦ card_roots_tEdgeLapCubic_eq_three hG₁ i⟩
  rw [SimpleGraph.lapSpectrumMultiset_def, charpoly_lapMatrix_tEdgeNbrCorona_regular G₂ hG₁ hle]
  have hne (c : ℝ) (k : ℕ) : (Polynomial.X - Polynomial.C c) ^ k ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow _).ne_zero
  have hC : (∏ j : Fin (Fintype.card V₂ - 1),
      (Polynomial.X - Polynomial.C (2 + G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩)) ^
        Fintype.card G₁.edgeSet) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hne _ _
  have hD : (∏ i : Fin (Fintype.card V₁),
      tEdgeLapCubic r₁ (Fintype.card V₂) ((r₁ : ℝ) - G₁.lapEigenvaluesAsc i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (monic_tEdgeLapCubic _ _ _).ne_zero
  have hrC :
      (∏ j : Fin (Fintype.card V₂ - 1),
          (Polynomial.X - Polynomial.C (2 + G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩)) ^
            Fintype.card G₁.edgeSet).roots =
        ∑ j : Fin (Fintype.card V₂ - 1), Multiset.replicate (Fintype.card G₁.edgeSet)
          (2 + G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩) := by
    rw [Polynomial.roots_prod _ _ hC]
    change (∑ j : Fin (Fintype.card V₂ - 1), _) = _
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne _ _) (hne _ _)) hC) hD),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne _ _) (hne _ _)) hC),
    Polynomial.roots_mul (mul_ne_zero (hne _ _) (hne _ _)), hrC, Polynomial.roots_prod _ _ hD,
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  change _ = _; abel

/-- Literal cubic polynomial written in Corollary 2.4 (`main__2_.tex:484`). -/
noncomputable def literalCor24Cubic (r₁ n₂ lam : ℝ) : ℝ[X] :=
  Polynomial.X ^ 3 - Polynomial.C (r₁ * (7 + n₂) + 4 + 2 * lam) * Polynomial.X ^ 2 +
    Polynomial.C (2 * r₁ * (7 + n₂) + 4 + r₁ * n₂ + (7 * r₁ + r₁ * n₂ + 7 + n₂) * lam +
      lam ^ 2 + r₁ * (3 + n₂) * (2 * r₁ + 2) + 4 * r₁ ^ 2 + 3 * r₁ + r₁ ^ 2 * n₂) *
      Polynomial.X -
    Polynomial.C ((2 + n₂) * lam ^ 2 + (2 * r₁ * (7 + n₂) + 6 + 4 * r₁ * n₂ + 2 * n₂) * lam +
      2 * r₁ * (3 + n₂) * (2 * r₁ + 2) + 2 * (4 * r₁ ^ 2 + 3 * r₁ + r₁ ^ 2 * n₂) +
      r₁ * (r₁ + 2) * n₂)

/-- Definitional expansion of `literalCor24Cubic`. -/
theorem literalCor24Cubic_def (r₁ n₂ lam : ℝ) :
    literalCor24Cubic r₁ n₂ lam =
      Polynomial.X ^ 3 - Polynomial.C (r₁ * (7 + n₂) + 4 + 2 * lam) * Polynomial.X ^ 2 +
        Polynomial.C (2 * r₁ * (7 + n₂) + 4 + r₁ * n₂ + (7 * r₁ + r₁ * n₂ + 7 + n₂) * lam +
          lam ^ 2 + r₁ * (3 + n₂) * (2 * r₁ + 2) + 4 * r₁ ^ 2 + 3 * r₁ + r₁ ^ 2 * n₂) *
          Polynomial.X -
        Polynomial.C ((2 + n₂) * lam ^ 2 +
          (2 * r₁ * (7 + n₂) + 6 + 4 * r₁ * n₂ + 2 * n₂) * lam +
          2 * r₁ * (3 + n₂) * (2 * r₁ + 2) + 2 * (4 * r₁ ^ 2 + 3 * r₁ + r₁ ^ 2 * n₂) +
          r₁ * (r₁ + 2) * n₂) := by rfl

/-- **Counterexample to literal Corollary 2.4 (`main__2_.tex:484`)**: on `G₁ = K₃` and
`G₂ = K₁`, the literal cubic product polynomial from `main__2_.tex:479-485` evaluates to
`-3252744 ≠ 0` at `x = 0`, whereas `((tEdgeNbrCorona K₃ K₁).lapMatrix ℝ).charpoly.eval 0 = 0`. -/
theorem literal_cor2_4_false_completeGraph_three_one :
    let G₁ := completeGraph (Fin 3)
    let G₂ := completeGraph (Fin 1)
    let literalPoly : ℝ[X] :=
      (Polynomial.X - Polynomial.C (2 + 2 * (2 : ℝ))) ^
          (Fintype.card G₁.edgeSet - Fintype.card (Fin 3)) *
        (Polynomial.X - Polynomial.C (2 : ℝ)) ^
          (Fintype.card G₁.edgeSet - Fintype.card (Fin 3)) *
        (∏ j : Fin (Fintype.card (Fin 1) - 1),
          (Polynomial.X - Polynomial.C (2 + G₂.lapEigenvaluesAsc ⟨j.1 + 1, by omega⟩)) ^
            Fintype.card G₁.edgeSet) *
        ∏ i : Fin (Fintype.card (Fin 3)),
          literalCor24Cubic 2 (Fintype.card (Fin 1)) ((2 : ℝ) - G₁.lapEigenvaluesAsc i)
    G₁.IsRegularOfDegree 2 ∧ G₂.IsRegularOfDegree 0 ∧
      literalPoly.eval 0 = -3252744 ∧ literalPoly.eval 0 ≠ 0 ∧
      ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly.eval 0 = 0 ∧
      literalPoly ≠ ((tEdgeNbrCorona G₁ G₂).lapMatrix ℝ).charpoly := by
  extract_lets G₁ G₂ literalPoly
  have hK3_reg : G₁.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hK1_reg : G₂.IsRegularOfDegree 0 := fun v ↦ by fin_cases v; decide
  have _ : IsEmpty (Fin (Fintype.card (Fin 1) - 1)) := by simp
  have hexp : Fintype.card G₁.edgeSet - Fintype.card (Fin 3) = 0 := by
    dsimp only [G₁]; rw [card_edgeSet_K3, Fintype.card_fin]
  have hval : literalPoly.eval 0 = -3252744 := by
    dsimp only [literalPoly, G₁, G₂]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_prod]
    rw [hexp, pow_zero, one_mul, Fintype.prod_empty, mul_one,
      prod_K3_lam (fun lam ↦ (literalCor24Cubic 2 (Fintype.card (Fin 1)) lam).eval 0),
      show (Fintype.card (Fin 1) : ℝ) = 1 by simp]
    norm_num [literalCor24Cubic_def]
  refine ⟨hK3_reg, hK1_reg, hval, by rw [hval]; norm_num, charpoly_eval_zero_tEdgeNbrCorona_K3_K1,
    fun heq ↦ ?_⟩
  have heval := congrArg (Polynomial.eval (0 : ℝ)) heq
  rw [hval, charpoly_eval_zero_tEdgeNbrCorona_K3_K1] at heval; norm_num at heval

end Corollary24

/-! ### 3. Corollary 2.5 (Laplacian Cospectrality Preservation) -/

section Corollary25

private lemma card_edgeSet_eq_of_areLapCospectral {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G.AreLapCospectral H) : Fintype.card G.edgeSet = Fintype.card H.edgeSet := by
  rw [← Fintype.card_congr G.edgeFinsetEquivEdgeSet, Fintype.card_coe,
    ← Fintype.card_congr H.edgeFinsetEquivEdgeSet, Fintype.card_coe]
  convert h.card_edgeFinset_eq

/-- **Corollary 2.5(b) (joint $L$-cospectrality preservation)**: if `F₁` (`r₁`-regular) and `F₂`
(`r₂`-regular) are $L$-cospectral graphs and `H₁`, `H₂` are $L$-cospectral graphs, then
`tEdgeNbrCorona F₁ H₁` and `tEdgeNbrCorona F₂ H₂` are $L$-cospectral (without requiring `n₁ ≤ m₁`,
nonemptiness, or regularity of `H₁, H₂`). -/
theorem areLapCospectral_tEdgeNbrCorona {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype W₁] [Fintype W₂] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁]
    [DecidableEq W₂] {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [Fintype F₁.edgeSet] [Fintype F₂.edgeSet]
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {r₁ r₂ : ℕ} (hF₁ : F₁.IsRegularOfDegree r₁) (hF₂ : F₂.IsRegularOfDegree r₂)
    (hF : F₁.AreLapCospectral F₂) (hH : H₁.AreLapCospectral H₂) :
    (tEdgeNbrCorona F₁ H₁).AreLapCospectral (tEdgeNbrCorona F₂ H₂) := by
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · have hV₂ := Fintype.card_eq_zero_iff.mp (hF.card_eq.symm.trans Fintype.card_eq_zero)
    have _ : IsEmpty F₁.edgeSet := ⟨fun ⟨s, _⟩ ↦ s.ind (fun a _ ↦ isEmptyElim a)⟩
    have _ : IsEmpty F₂.edgeSet := ⟨fun ⟨s, _⟩ ↦ s.ind (fun a _ ↦ isEmptyElim a)⟩
    rw [SimpleGraph.areLapCospectral_def, Matrix.charpoly_isEmpty, Matrix.charpoly_isEmpty]
  · have hr : r₁ = r₂ := hF.regDegree_eq hF₁ hF₂
    subst hr
    have hcardV := hF.card_eq; have hcardW := hH.card_eq
    have hcardE := card_edgeSet_eq_of_areLapCospectral hF
    have hspecF := (SimpleGraph.areLapCospectral_iff_lapSpectrumMultiset_eq F₁ F₂).mp hF
    let S : Set ℝ := {2 + 2 * (r₁ : ℝ)} ∪ {2} ∪
      {x : ℝ | ¬ IsUnit ((x - 2) • (1 : Matrix W₁ W₁ ℝ) - H₁.lapMatrix ℝ)} ∪
      {x : ℝ | ¬ IsUnit ((x - 2) • (1 : Matrix W₂ W₂ ℝ) - H₂.lapMatrix ℝ)}
    have hS : S.Finite := (((Set.finite_singleton _).union (Set.finite_singleton _)).union
      ((Matrix.finite_not_isUnit_charmatrix_eval (H₁.lapMatrix ℝ)).preimage
        (fun _ _ _ _ hab ↦ by linarith))).union
      ((Matrix.finite_not_isUnit_charmatrix_eval (H₂.lapMatrix ℝ)).preimage
        (fun _ _ _ _ hab ↦ by linarith))
    rw [areLapCospectral_def]
    refine Polynomial.eq_of_eval_eq_outside_finite hS fun x hx ↦ ?_
    simp only [S, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not] at hx
    rcases hx with ⟨⟨⟨hx2r', hx2'⟩, hU₁⟩, hU₂⟩
    have hx2r : x - 2 - 2 * (r₁ : ℝ) ≠ 0 := fun h ↦ hx2r' (by linarith)
    have hx2 : x - 2 ≠ 0 := sub_ne_zero.mpr hx2'
    have hdet : ((x - 2) • (1 : Matrix W₁ W₁ ℝ) - H₁.lapMatrix ℝ).det =
        ((x - 2) • (1 : Matrix W₂ W₂ ℝ) - H₂.lapMatrix ℝ).det := by
      rw [← eval_charpoly_eq_det_sub, ← eval_charpoly_eq_det_sub,
        (areLapCospectral_def H₁ H₂).mp hH]
    let g : ℝ → ℝ := fun μ ↦
      tEdgeLapQuad r₁ (Fintype.card W₁) ((Fintype.card W₁ : ℝ) / (x - 2)) ((r₁ : ℝ) - μ) x
    have hmap := congrArg (Multiset.prod ∘ Multiset.map g) hspecF
    simp only [Function.comp_apply, F₁.lapSpectrumMultiset_eq_map_lapEigenvaluesAsc,
      F₂.lapSpectrumMultiset_eq_map_lapEigenvaluesAsc, Multiset.map_map] at hmap
    have hprod : (∏ i, g (F₁.lapEigenvaluesAsc i)) = ∏ i, g (F₂.lapEigenvaluesAsc i) := by
      simpa only [Finset.prod_eq_multiset_prod, Function.comp_apply] using hmap
    rw [charpoly_eval_lapMatrix_tEdgeNbrCorona_aux H₁ hF₁ hx2r hU₁,
      charpoly_eval_lapMatrix_tEdgeNbrCorona_aux H₂ hF₂ hx2r hU₂,
      H₁.coronalAt_lapMatrix hU₁ hx2, H₂.coronalAt_lapMatrix hU₂ hx2, hdet]
    dsimp only [g] at hprod; rw [← hcardW, hprod, hcardE]; congr 2; rw [hcardV]

/-- **Corollary 2.5(a) (left $L$-cospectrality preservation)**: if `H₁` and `H₂` are
$L$-cospectral regular graphs and `H` is any finite simple graph, then `tEdgeNbrCorona H₁ H` and
`tEdgeNbrCorona H₂ H` are $L$-cospectral. -/
theorem areLapCospectral_tEdgeNbrCorona_left {V₁ V₂ V : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype V] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V] {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (H : SimpleGraph V) [Fintype H₁.edgeSet] [Fintype H₂.edgeSet]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] [DecidableRel H.Adj] {r₁ r₂ : ℕ}
    (hH₁ : H₁.IsRegularOfDegree r₁) (hH₂ : H₂.IsRegularOfDegree r₂)
    (hcos : H₁.AreLapCospectral H₂) :
    (tEdgeNbrCorona H₁ H).AreLapCospectral (tEdgeNbrCorona H₂ H) :=
  areLapCospectral_tEdgeNbrCorona hH₁ hH₂ hcos (SimpleGraph.AreLapCospectral.refl H)

/-- **Corollary 2.5(a) (right $L$-cospectrality preservation)**: if `H` is an `r`-regular graph
and `H₁`, `H₂` are $L$-cospectral graphs, then `tEdgeNbrCorona H H₁` and `tEdgeNbrCorona H H₂`
are $L$-cospectral. -/
theorem areLapCospectral_tEdgeNbrCorona_right {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁]
    [Fintype V₂] [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂] (H : SimpleGraph V)
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} [Fintype H.edgeSet] [DecidableRel H.Adj]
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {r : ℕ} (hH : H.IsRegularOfDegree r)
    (hcos : H₁.AreLapCospectral H₂) :
    (tEdgeNbrCorona H H₁).AreLapCospectral (tEdgeNbrCorona H H₂) :=
  areLapCospectral_tEdgeNbrCorona hH hH (SimpleGraph.AreLapCospectral.refl H) hcos

/-- **Corollary 2.5 & non-regularity synthesis**: if `F₁` (`r₁`-regular, `1 ≤ r₁`) and `F₂`
(`r₂`-regular) are $L$-cospectral graphs on nonempty vertex sets and `H₁`, `H₂` are $L$-cospectral
graphs on nonempty vertex sets, then `tEdgeNbrCorona F₁ H₁` and `tEdgeNbrCorona F₂ H₂` are
$L$-cospectral and neither is regular of any degree. -/
theorem areLapCospectral_and_not_isRegular_tEdgeNbrCorona {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [Nonempty V₁] [Nonempty W₁]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [Fintype F₁.edgeSet] [Fintype F₂.edgeSet]
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {r₁ r₂ : ℕ}
    (hF₁ : F₁.IsRegularOfDegree r₁) (hF₂ : F₂.IsRegularOfDegree r₂) (hr₁ : 1 ≤ r₁)
    (hF : F₁.AreLapCospectral F₂) (hH : H₁.AreLapCospectral H₂) :
    (tEdgeNbrCorona F₁ H₁).AreLapCospectral (tEdgeNbrCorona F₂ H₂) ∧
      (¬ ∃ r, (tEdgeNbrCorona F₁ H₁).IsRegularOfDegree r) ∧
      (¬ ∃ r, (tEdgeNbrCorona F₂ H₂).IsRegularOfDegree r) := by
  have _ : Nonempty V₂ := Fintype.card_pos_iff.mp (hF.card_eq ▸ Fintype.card_pos)
  have _ : Nonempty W₂ := Fintype.card_pos_iff.mp (hH.card_eq ▸ Fintype.card_pos)
  have hr : r₁ = r₂ := hF.regDegree_eq hF₁ hF₂
  refine ⟨areLapCospectral_tEdgeNbrCorona hF₁ hF₂ hF hH, ?_, ?_⟩
  · rintro ⟨r, hr'⟩
    refine not_isRegular_tEdgeNbrCorona_of_regular H₁ hF₁ hr₁ ⟨r, fun v ↦ ?_⟩
    convert hr' v
  · rintro ⟨r, hr'⟩
    refine not_isRegular_tEdgeNbrCorona_of_regular H₂ hF₂ (hr ▸ hr₁) ⟨r, fun v ↦ ?_⟩
    convert hr' v

/-- Non-degenerate witness instantiating `areLapCospectral_and_not_isRegular_tEdgeNbrCorona` on
`F₁ = C₄`, `F₂ = K_{2,2}`, and `H₁ = H₂ = K₂`. -/
theorem nonRegular_areLapCospectral_tEdgeNbrCorona_example :
    (tEdgeNbrCorona (cycleGraph 4) (completeGraph (Fin 2))).AreLapCospectral
        (tEdgeNbrCorona (completeBipartiteGraph (Fin 2) (Fin 2)) (completeGraph (Fin 2))) ∧
      (¬ ∃ r, (tEdgeNbrCorona (cycleGraph 4) (completeGraph (Fin 2))).IsRegularOfDegree r) ∧
      (¬ ∃ r, (tEdgeNbrCorona (completeBipartiteGraph (Fin 2)
        (Fin 2)) (completeGraph (Fin 2))).IsRegularOfDegree r) := by
  have hC4 : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hK22 : (completeBipartiteGraph (Fin 2) (Fin 2)).IsRegularOfDegree 2 := by
    rintro (v | v) <;> fin_cases v <;> decide
  exact areLapCospectral_and_not_isRegular_tEdgeNbrCorona hC4 hK22 (by omega)
    SimpleGraph.areLapCospectral_cycleGraph_four_completeBipartiteGraph_two_two
    (SimpleGraph.AreLapCospectral.refl (completeGraph (Fin 2)))

end Corollary25

end Papers.arxiv_2509_12342
