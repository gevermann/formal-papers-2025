module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharad Barde, Ganesh Mundhe, Mayur
   Kshirsagar, A. N. Bhavale, "On the Characteristic polynomial of ABS Matrix and ABS-Energy of
   Some Graphs", arXiv:2509.02155 (v1), https://arxiv.org/abs/2509.02155. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02155.Defs
public import Papers.arxiv_2509_02155.MatrixLemmas

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ABS Characteristic Polynomials of Regular Graphs and Derived Graph Constructions

Characteristic polynomial formulas for the atom--bond sum-connectivity ($ABS$) matrix of
`r`-regular finite simple graphs and their subdivision ($S(G)$), semitotal point ($T_1(G)$), and
semitotal line ($T_2(G)$) graphs from Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, and
A. N. Bhavale, *On the Characteristic polynomial of ABS Matrix and ABS-Energy of Some Graphs*
(`arXiv:2509.02155v1`, Section 2).

## Main declarations

- **Regular graphs**: `Papers.arxiv_2509_02155.eval_charpoly_smul_of_ne_zero`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.absCharpoly_of_isRegularOfDegree_le_one`.
- **Subdivision graph $S(G)$**:
  `Papers.arxiv_2509_02155.absMatrix_subdivisionGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.mul_eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_subdivisionGraph_zpow_of_isRegularOfDegree`.
- **Semitotal point graph $T_1(G)$**:
  `Papers.arxiv_2509_02155.absMatrix_semitotalPointGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.mul_eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalPointGraph_zpow_of_isRegularOfDegree`.
- **Semitotal line graph $T_2(G)$**:
  `Papers.arxiv_2509_02155.absMatrix_semitotalLineGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.mul_eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree_le_two`,
  `Papers.arxiv_2509_02155.eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree_two`.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`, Section 2,
L173–305): Theorem 2.3 (`\label{7}`, L173–186), Theorem 2.4 (`\label{8}`, L193–225),
Theorem 2.5 (`\label{9}`, L232–265), and Theorem 2.6 (`\label{10}`, L271–305).

## Formalization Notes

In `arXiv:2509.02155v1`, Section 2, Theorems 2.3 (`\label{7}`, L173–176), 2.4 (`\label{8}`,
L193–197), 2.5 (`\label{9}`, L232–237), and 2.6 (`\label{10}`, L271–276) omit the matrix-dimension
exponent when factoring a scalar multiple out of a determinant ($\det(c M) = c^k \det M$ on a
$k \times k$ matrix):
1. Theorem 2.3 (`\label{7}`, L175, L183–184): prefactor $(\sqrt{r^2 - r} / r)^n$ with $n = |V(G)|$.
2. Theorem 2.4 (`\label{8}`, L195, L221–223): prefactor $(r / (r + 2))^n$ with $n = |V(G)|$.
3. Theorem 2.5 (`\label{9}`, L235, L262–263): prefactor
   $(\sqrt{(2r - 1) / (2r)}\,\mu + r / (r + 1))^n$ with $n = |V(G)|$.
4. Theorem 2.6 (`\label{10}`, L274, L302–303): prefactor
   $(\sqrt{(4r - 2) / (4r)}\,\mu + (3r - 2) / (3r))^m$ with $m = |E(G)|$.

All theorems in this module establish the exact dimension-exponent identities.
-/

public section

open scoped Matrix Polynomial Finset Sym2

namespace Papers.arxiv_2509_02155

open SimpleGraph

/-! ### 1. Scalar Scaling and Regular Graphs -/

section RegularGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Evaluating the characteristic polynomial of a nonzero scalar multiple `c • M` at `μ` factors
out `c ^ Fintype.card V` and scales the evaluation point to `μ / c`. -/
theorem eval_charpoly_smul_of_ne_zero (M : Matrix V V ℝ) {c : ℝ} (hc : c ≠ 0) (μ : ℝ) :
    (c • M).charpoly.eval μ = c ^ Fintype.card V * M.charpoly.eval (μ / c) := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hmat : Matrix.scalar V μ - c • M = c • (Matrix.scalar V (μ / c) - M) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [mul_sub, mul_div_cancel₀ μ hc]
    · simp [huv]
  rw [hmat, Matrix.det_smul]

/-- For an `r`-regular finite simple graph `G` with `2 ≤ r`, the $ABS$ characteristic polynomial
evaluated at `μ` equals $(\sqrt{r^2 - r} / r)^{|V|} \psi(G : \mu / (\sqrt{r^2 - r} / r))$. -/
theorem eval_absCharpoly_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) (μ : ℝ) :
    (absCharpoly G).eval μ =
      (Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ)) ^ Fintype.card V *
        (adjCharpoly G).eval (μ / (Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ))) := by
  have hr_two : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hc_pos : 0 < Real.sqrt ((r : ℝ) ^ 2 - (r : ℝ)) / (r : ℝ) :=
    div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith)
  rw [absCharpoly_def, adjCharpoly_def,
    absMatrix_eq_smul_adjMatrix_of_isRegularOfDegree hreg (by omega)]
  exact eval_charpoly_smul_of_ne_zero (G.adjMatrix ℝ) hc_pos.ne' μ

/-- For an `r`-regular finite simple graph `G` with `r ≤ 1`, every $ABS$ edge weight vanishes,
so `absCharpoly G = X ^ Fintype.card V`. -/
theorem absCharpoly_of_isRegularOfDegree_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : r ≤ 1) :
    absCharpoly G = Polynomial.X ^ Fintype.card V := by
  have hzero : absMatrix G = 0 := by
    ext u v; rw [absMatrix_apply, Matrix.zero_apply]
    split_ifs with huv
    · have hpos : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      have hr1 : r = 1 := by have := hreg u; omega
      rw [hreg u, hreg v, hr1, Nat.cast_one, absWeight_self]; simp
    · rfl
  rw [absCharpoly_def, hzero, Matrix.charpoly_zero]

end RegularGraphs

/-! ### 2. Internal Block-Schur and Handshaking Helpers -/

section InternalHelpers

private lemma two_mul_card_edgeSet_eq_mul_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    2 * Fintype.card G.edgeSet = r * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← G.card_edgeSet] at hsum
  have hconst : ∑ v : V, G.degree v = r * Fintype.card V := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.mul_comm]
  omega

private lemma card_le_card_edgeSet_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    Fintype.card V ≤ Fintype.card G.edgeSet := by
  have := two_mul_card_edgeSet_eq_mul_card hreg
  have := Nat.mul_le_mul_right (Fintype.card V) hr; omega

private lemma card_edgeSet_le_card_of_isRegularOfDegree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : r ≤ 2) :
    Fintype.card G.edgeSet ≤ Fintype.card V := by
  have := two_mul_card_edgeSet_eq_mul_card hreg
  have := Nat.mul_le_mul_right (Fintype.card V) hr; omega

private lemma card_edgeSet_eq_card_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    Fintype.card G.edgeSet = Fintype.card V := by
  have := two_mul_card_edgeSet_eq_mul_card hreg; omega

private lemma edgeIncMatrix_apply_eq_ite_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (e : G.edgeSet) :
    edgeIncMatrix G u e = if u ∈ (e : Sym2 V) then 1 else 0 := by
  rw [edgeIncMatrix_apply]
  simp [show (e : Sym2 V) ∈ G.incidenceSet u ↔ u ∈ (e : Sym2 V) from
    ⟨fun h ↦ h.2, fun h ↦ ⟨e.2, h⟩⟩]

private lemma eq_X_pow_sub_mul_of_mul_X_pow_eq {p q : ℝ[X]} {a b : ℕ} (hle : a ≤ b)
    (h : p * (Polynomial.X : ℝ[X]) ^ a = (Polynomial.X : ℝ[X]) ^ b * q) :
    p = (Polynomial.X : ℝ[X]) ^ (b - a) * q := by
  refine mul_right_cancel₀ (pow_ne_zero a Polynomial.X_ne_zero) ?_
  rw [h, mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]

private lemma eq_mul_zpow_sub_of_pow_mul_eq {x c y μ : ℝ} {a b : ℕ} (hμ : μ ≠ 0)
    (h : μ ^ a * x = c * μ ^ b * y) :
    x = c * μ ^ ((b : ℤ) - (a : ℤ)) * y := by
  have hz : μ ^ a * μ ^ ((b : ℤ) - (a : ℤ)) = μ ^ b := by
    rw [zpow_sub₀ hμ, zpow_natCast, zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero _ hμ)]
  refine mul_left_cancel₀ (pow_ne_zero a hμ) ?_
  rw [h, ← hz]; ring

private noncomputable def blockSchurPolyMatrix {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (a b d : ℝ) : Matrix m m ℝ[X] :=
  (Polynomial.X : ℝ[X]) • Matrix.charmatrix (b • M) -
    ((a ^ 2) • (M + d • (1 : Matrix m m ℝ))).map Polynomial.C

private lemma charpoly_fromBlocks_zero_botRight_mul_X_pow
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m m ℝ) (B : Matrix m n ℝ) (a b d : ℝ)
    (hBB : B * Bᵀ = M + d • (1 : Matrix m m ℝ)) :
    (Matrix.fromBlocks (b • M) (a • B) (a • Bᵀ) (0 : Matrix n n ℝ)).charpoly *
        (Polynomial.X : ℝ[X]) ^ Fintype.card m =
      (Polynomial.X : ℝ[X]) ^ Fintype.card n * (blockSchurPolyMatrix M a b d).det := by
  have hcm : (Matrix.fromBlocks (b • M) (a • B) (a • Bᵀ) (0 : Matrix n n ℝ)).charmatrix =
      Matrix.fromBlocks (b • M).charmatrix ((-a • B).map Polynomial.C)
        ((-a • Bᵀ).map Polynomial.C) ((Polynomial.X : ℝ[X]) • (1 : Matrix n n ℝ[X])) := by
    rw [Matrix.charmatrix_fromBlocks, Matrix.charmatrix_zero]
    congr 1
    · ext i j; simp
    · ext i j; simp
    · ext i j; by_cases hij : i = j <;> simp [hij]
  have hprod : (-a • B) * (-a • Bᵀ) = (a ^ 2) • (M + d • (1 : Matrix m m ℝ)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg, ← sq, hBB]
  change (Matrix.fromBlocks (b • M) (a • B) (a • Bᵀ) (0 : Matrix n n ℝ)).charmatrix.det *
      (Polynomial.X : ℝ[X]) ^ Fintype.card m = _
  rw [hcm, det_fromBlocks_X_botRight, hprod]; rfl

private lemma charpoly_fromBlocks_zero_topLeft_mul_X_pow
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (L : Matrix n n ℝ) (a b d : ℝ)
    (hBB : Bᵀ * B = L + d • (1 : Matrix n n ℝ)) :
    (Matrix.fromBlocks (0 : Matrix m m ℝ) (a • B) (a • Bᵀ) (b • L)).charpoly *
        (Polynomial.X : ℝ[X]) ^ Fintype.card n =
      (Polynomial.X : ℝ[X]) ^ Fintype.card m * (blockSchurPolyMatrix L a b d).det := by
  have hreind : Matrix.reindex (Equiv.sumComm m n) (Equiv.sumComm m n)
      (Matrix.fromBlocks (0 : Matrix m m ℝ) (a • B) (a • Bᵀ) (b • L)) =
      Matrix.fromBlocks (b • L) (a • Bᵀ) (a • (Bᵀ)ᵀ) (0 : Matrix m m ℝ) := by
    ext (i | i) (j | j) <;> rfl
  rw [← Matrix.charpoly_reindex (Equiv.sumComm m n), hreind]
  exact charpoly_fromBlocks_zero_botRight_mul_X_pow L Bᵀ a b d (by simpa using hBB)

private lemma eval_det_blockSchurPolyMatrix {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (a b d μ : ℝ) (hden : b * μ + a ^ 2 ≠ 0) :
    (blockSchurPolyMatrix M a b d).det.eval μ =
      (b * μ + a ^ 2) ^ Fintype.card m *
        M.charpoly.eval ((μ ^ 2 - a ^ 2 * d) / (b * μ + a ^ 2)) := by
  let f : ℝ[X] →+* ℝ := Polynomial.evalRingHom μ
  have hf_det : (blockSchurPolyMatrix M a b d).det.eval μ =
      (f.mapMatrix (blockSchurPolyMatrix M a b d)).det := by
    simpa [f] using f.map_det (blockSchurPolyMatrix M a b d)
  have hmat : f.mapMatrix (blockSchurPolyMatrix M a b d) =
      (b * μ + a ^ 2) • (Matrix.scalar m ((μ ^ 2 - a ^ 2 * d) / (b * μ + a ^ 2)) - M) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      have hsc : Matrix.scalar m ((μ ^ 2 - a ^ 2 * d) / (b * μ + a ^ 2)) u u =
          (μ ^ 2 - a ^ 2 * d) / (b * μ + a ^ 2) := by simp
      simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, blockSchurPolyMatrix,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul,
        Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, hsc]
      rw [(b • M).charmatrix_apply_eq u, Matrix.smul_apply, smul_eq_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [mul_sub (b * μ + a ^ 2), mul_div_cancel₀ _ hden]; ring
    · have hsc : Matrix.scalar m ((μ ^ 2 - a ^ 2 * d) / (b * μ + a ^ 2)) u v = 0 := by simp [huv]
      simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, blockSchurPolyMatrix,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne huv,
        smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, hsc]
      rw [(b • M).charmatrix_apply_ne u v huv, Matrix.smul_apply, smul_eq_mul]
      simp only [Polynomial.eval_neg, Polynomial.eval_C]; ring
  rw [hf_det, hmat, Matrix.det_smul, ← Matrix.eval_charpoly]

end InternalHelpers

/-! ### 3. Subdivision Graph $S(G)$ -/

section SubdivisionGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Block matrix decomposition of the $ABS$ matrix of `G.subdivisionGraph` for an `r`-regular
finite simple graph `G` in terms of the vertex-edge incidence matrix `edgeIncMatrix G`. -/
theorem absMatrix_subdivisionGraph_of_isRegularOfDegree {r : ℕ} (hreg : G.IsRegularOfDegree r)
    [DecidableRel G.subdivisionGraph.Adj] :
    absMatrix G.subdivisionGraph =
      Matrix.fromBlocks 0
        (Real.sqrt ((r : ℝ) / ((r : ℝ) + 2)) • edgeIncMatrix G)
        (Real.sqrt ((r : ℝ) / ((r : ℝ) + 2)) • (edgeIncMatrix G)ᵀ) 0 := by
  have hw : absWeight (r : ℝ) 2 = Real.sqrt ((r : ℝ) / ((r : ℝ) + 2)) := by
    rw [absWeight_def]; congr 1; ring
  ext (u | e₁) (v | e₂)
  · simp [absMatrix_apply]
  · simp only [absMatrix_apply, subdivisionGraph_adj_inl_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, edgeIncMatrix_apply_eq_ite_mem, smul_eq_mul]
    split_ifs with hu
    · rw [degree_subdivisionGraph_inl, degree_subdivisionGraph_inr, hreg u, Nat.cast_ofNat,
        hw, mul_one]
    · simp
  · simp only [absMatrix_apply, subdivisionGraph_adj_inr_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.smul_apply, Matrix.transpose_apply, edgeIncMatrix_apply_eq_ite_mem, smul_eq_mul]
    split_ifs with hv
    · rw [degree_subdivisionGraph_inr, degree_subdivisionGraph_inl, hreg v, Nat.cast_ofNat,
        absWeight_comm, hw, mul_one]
    · simp
  · simp [absMatrix_apply]

private lemma charpoly_subdivisionGraph_mul_X_pow {r : ℕ} (hreg : G.IsRegularOfDegree r)
    [DecidableRel G.subdivisionGraph.Adj] :
    absCharpoly G.subdivisionGraph * (Polynomial.X : ℝ[X]) ^ Fintype.card V =
      (Polynomial.X : ℝ[X]) ^ Fintype.card G.edgeSet *
        (blockSchurPolyMatrix (G.adjMatrix ℝ)
          (Real.sqrt ((r : ℝ) / ((r : ℝ) + 2))) 0 (r : ℝ)).det := by
  rw [absCharpoly_def, absMatrix_subdivisionGraph_of_isRegularOfDegree hreg]
  have h0 : (0 : Matrix V V ℝ) = (0 : ℝ) • G.adjMatrix ℝ := (zero_smul ℝ _).symm
  nth_rw 1 [h0]
  exact charpoly_fromBlocks_zero_botRight_mul_X_pow (G.adjMatrix ℝ) (edgeIncMatrix G) _ 0 (r : ℝ)
    (edgeIncMatrix_mul_transpose_of_isRegularOfDegree G hreg)

private lemma eval_det_blockSchur_subdivisionGraph {r : ℕ} (hr : 1 ≤ r) (μ : ℝ) :
    (blockSchurPolyMatrix (G.adjMatrix ℝ)
        (Real.sqrt ((r : ℝ) / ((r : ℝ) + 2))) 0 (r : ℝ)).det.eval μ =
      ((r : ℝ) / ((r : ℝ) + 2)) ^ Fintype.card V *
        (adjCharpoly G).eval ((μ ^ 2 * ((r : ℝ) + 2) - (r : ℝ) ^ 2) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by linarith
  have hsq : Real.sqrt ((r : ℝ) / ((r : ℝ) + 2)) ^ 2 = (r : ℝ) / ((r : ℝ) + 2) :=
    Real.sq_sqrt (div_nonneg hr_pos.le hr2_pos.le)
  have hden : 0 * μ + Real.sqrt ((r : ℝ) / ((r : ℝ) + 2)) ^ 2 ≠ 0 := by
    rw [zero_mul, zero_add, hsq]; exact (div_pos hr_pos hr2_pos).ne'
  rw [eval_det_blockSchurPolyMatrix (G.adjMatrix ℝ) _ 0 (r : ℝ) μ hden, ← adjCharpoly_def]
  have harg : (μ ^ 2 - Real.sqrt ((r : ℝ) / ((r : ℝ) + 2)) ^ 2 * (r : ℝ)) /
      (0 * μ + Real.sqrt ((r : ℝ) / ((r : ℝ) + 2)) ^ 2) =
      (μ ^ 2 * ((r : ℝ) + 2) - (r : ℝ) ^ 2) / (r : ℝ) := by
    rw [hsq]; field_simp [hr_pos.ne', hr2_pos.ne']; ring
  rw [harg, zero_mul, zero_add, hsq]

/-- Polynomial-cleared relation between `absCharpoly G.subdivisionGraph` and `adjCharpoly G`
for any `r`-regular finite simple graph `G` with `1 ≤ r` and any `μ : ℝ`. -/
theorem mul_eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) [DecidableRel G.subdivisionGraph.Adj] (hr : 1 ≤ r) (μ : ℝ) :
    μ ^ Fintype.card V * (absCharpoly G.subdivisionGraph).eval μ =
      ((r : ℝ) / ((r : ℝ) + 2)) ^ Fintype.card V * μ ^ Fintype.card G.edgeSet *
        (adjCharpoly G).eval ((μ ^ 2 * ((r : ℝ) + 2) - (r : ℝ) ^ 2) / (r : ℝ)) := by
  have heval := congrArg (Polynomial.eval μ) (charpoly_subdivisionGraph_mul_X_pow hreg)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    eval_det_blockSchur_subdivisionGraph (G := G) hr μ] at heval
  linarith

/-- For an `r`-regular finite simple graph `G` with `2 ≤ r` and any `μ : ℝ`, the $ABS$
characteristic polynomial of `G.subdivisionGraph` satisfies
$\phi(S(G) : \mu) = (r / (r + 2))^{|V|} \mu^{|E| - |V|} \psi(G : (\mu^2(r + 2) - r^2) / r)$. -/
theorem eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) [DecidableRel G.subdivisionGraph.Adj] (hr : 2 ≤ r) (μ : ℝ) :
    (absCharpoly G.subdivisionGraph).eval μ =
      ((r : ℝ) / ((r : ℝ) + 2)) ^ Fintype.card V * μ ^ (Fintype.card G.edgeSet - Fintype.card V) *
        (adjCharpoly G).eval ((μ ^ 2 * ((r : ℝ) + 2) - (r : ℝ) ^ 2) / (r : ℝ)) := by
  have hr1 : 1 ≤ r := by omega
  have hpoly := eq_X_pow_sub_mul_of_mul_X_pow_eq
    (card_le_card_edgeSet_of_isRegularOfDegree hreg hr) (charpoly_subdivisionGraph_mul_X_pow hreg)
  have heval := congrArg (Polynomial.eval μ) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    eval_det_blockSchur_subdivisionGraph (G := G) hr1 μ] at heval
  linarith

/-- Integer-exponent (`zpow`) form of the $ABS$ characteristic polynomial of `G.subdivisionGraph`
for any `r`-regular finite simple graph `G` with `1 ≤ r` and any `μ ≠ 0`. -/
theorem eval_absCharpoly_subdivisionGraph_zpow_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) [DecidableRel G.subdivisionGraph.Adj] (hr : 1 ≤ r) {μ : ℝ}
    (hμ : μ ≠ 0) :
    (absCharpoly G.subdivisionGraph).eval μ =
      ((r : ℝ) / ((r : ℝ) + 2)) ^ Fintype.card V *
        μ ^ ((Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ)) *
        (adjCharpoly G).eval ((μ ^ 2 * ((r : ℝ) + 2) - (r : ℝ) ^ 2) / (r : ℝ)) :=
  eq_mul_zpow_sub_of_pow_mul_eq hμ
    (mul_eval_absCharpoly_subdivisionGraph_of_isRegularOfDegree hreg hr μ)

end SubdivisionGraph

/-! ### 4. Semitotal Point Graph $T_1(G)$ -/

section SemitotalPointGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma absWeight_two_mul_self {r : ℕ} (hr : 1 ≤ r) :
    absWeight ((2 * r : ℕ) : ℝ) ((2 * r : ℕ) : ℝ) =
      Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [absWeight_def]; congr 1; push_cast; field_simp [hr0]; ring

private lemma absWeight_two_mul_two {r : ℕ} :
    absWeight ((2 * r : ℕ) : ℝ) 2 = Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) := by
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [absWeight_def]; congr 1; push_cast; field_simp [hr1]; ring

/-- Block matrix decomposition of the $ABS$ matrix of `semitotalPointGraph G` for an `r`-regular
finite simple graph `G` with `1 ≤ r`. -/
theorem absMatrix_semitotalPointGraph_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) :
    absMatrix (semitotalPointGraph G) =
      Matrix.fromBlocks
        (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) • G.adjMatrix ℝ)
        (Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) • edgeIncMatrix G)
        (Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) • (edgeIncMatrix G)ᵀ) 0 := by
  ext (u | e₁) (v | e₂)
  · simp only [absMatrix_apply, semitotalPointGraph_adj_inl_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
    split_ifs with huv
    · rw [degree_semitotalPointGraph_inl, degree_semitotalPointGraph_inl, hreg u, hreg v,
        absWeight_two_mul_self hr, mul_one]
    · simp
  · simp only [absMatrix_apply, semitotalPointGraph_adj_inl_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, edgeIncMatrix_apply_eq_ite_mem, smul_eq_mul]
    split_ifs with hu
    · rw [degree_semitotalPointGraph_inl, degree_semitotalPointGraph_inr, hreg u, Nat.cast_ofNat,
        absWeight_two_mul_two, mul_one]
    · simp
  · simp only [absMatrix_apply, semitotalPointGraph_adj_inr_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.smul_apply, Matrix.transpose_apply, edgeIncMatrix_apply_eq_ite_mem, smul_eq_mul]
    split_ifs with hv
    · rw [degree_semitotalPointGraph_inr, degree_semitotalPointGraph_inl, hreg v, Nat.cast_ofNat,
        absWeight_comm, absWeight_two_mul_two, mul_one]
    · simp
  · simp [absMatrix_apply]

private lemma charpoly_semitotalPointGraph_mul_X_pow {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 1 ≤ r) :
    absCharpoly (semitotalPointGraph G) * (Polynomial.X : ℝ[X]) ^ Fintype.card V =
      (Polynomial.X : ℝ[X]) ^ Fintype.card G.edgeSet *
        (blockSchurPolyMatrix (G.adjMatrix ℝ) (Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)))
          (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ)))) (r : ℝ)).det := by
  rw [absCharpoly_def, absMatrix_semitotalPointGraph_of_isRegularOfDegree hreg hr]
  exact charpoly_fromBlocks_zero_botRight_mul_X_pow (G.adjMatrix ℝ) (edgeIncMatrix G) _ _ (r : ℝ)
    (edgeIncMatrix_mul_transpose_of_isRegularOfDegree G hreg)

private lemma eval_det_blockSchur_semitotalPointGraph {r : ℕ} {μ : ℝ}
    (hden : Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1) ≠ 0) :
    (blockSchurPolyMatrix (G.adjMatrix ℝ) (Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)))
        (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ)))) (r : ℝ)).det.eval μ =
      (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1)) ^
          Fintype.card V *
        (adjCharpoly G).eval ((μ ^ 2 - (r : ℝ) ^ 2 / ((r : ℝ) + 1)) /
          (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1))) := by
  have hsq : Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) ^ 2 = (r : ℝ) / ((r : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  have hden' : Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ +
      Real.sqrt ((r : ℝ) / ((r : ℝ) + 1)) ^ 2 ≠ 0 := by rwa [hsq]
  rw [eval_det_blockSchurPolyMatrix (G.adjMatrix ℝ) _ _ (r : ℝ) μ hden', ← adjCharpoly_def, hsq]
  have hmul : (r : ℝ) / ((r : ℝ) + 1) * (r : ℝ) = (r : ℝ) ^ 2 / ((r : ℝ) + 1) := by ring
  rw [hmul]

/-- Polynomial-cleared relation between `absCharpoly (semitotalPointGraph G)` and `adjCharpoly G`
for an `r`-regular finite simple graph `G` with `1 ≤ r`. -/
theorem mul_eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) (μ : ℝ)
    (hden : Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1) ≠ 0) :
    μ ^ Fintype.card V * (absCharpoly (semitotalPointGraph G)).eval μ =
      (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1)) ^
          Fintype.card V * μ ^ Fintype.card G.edgeSet *
        (adjCharpoly G).eval ((μ ^ 2 - (r : ℝ) ^ 2 / ((r : ℝ) + 1)) /
          (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1))) := by
  have heval := congrArg (Polynomial.eval μ) (charpoly_semitotalPointGraph_mul_X_pow hreg hr)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    eval_det_blockSchur_semitotalPointGraph (G := G) hden] at heval
  linarith

/-- For an `r`-regular finite simple graph `G` with `2 ≤ r` and any `μ : ℝ` at which the linear
prefactor is nonzero, the $ABS$ characteristic polynomial of `semitotalPointGraph G` satisfies
$\phi(T_1(G) : \mu) = (\sqrt{(2r - 1)/(2r)}\,\mu + r/(r + 1))^{|V|} \mu^{|E| - |V|}
\psi(G : (\mu^2 - r^2/(r + 1)) / (\sqrt{(2r - 1)/(2r)}\,\mu + r/(r + 1)))$. -/
theorem eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) (μ : ℝ)
    (hden : Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1) ≠ 0) :
    (absCharpoly (semitotalPointGraph G)).eval μ =
      (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1)) ^
          Fintype.card V * μ ^ (Fintype.card G.edgeSet - Fintype.card V) *
        (adjCharpoly G).eval ((μ ^ 2 - (r : ℝ) ^ 2 / ((r : ℝ) + 1)) /
          (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1))) := by
  have hpoly := eq_X_pow_sub_mul_of_mul_X_pow_eq
    (card_le_card_edgeSet_of_isRegularOfDegree hreg hr)
    (charpoly_semitotalPointGraph_mul_X_pow hreg (by omega))
  have heval := congrArg (Polynomial.eval μ) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    eval_det_blockSchur_semitotalPointGraph (G := G) hden] at heval
  linarith

/-- Integer-exponent (`zpow`) form of the $ABS$ characteristic polynomial of
`semitotalPointGraph G` for any `r`-regular finite simple graph `G` with `1 ≤ r` and `μ ≠ 0`. -/
theorem eval_absCharpoly_semitotalPointGraph_zpow_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) {μ : ℝ} (hμ : μ ≠ 0)
    (hden : Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1) ≠ 0) :
    (absCharpoly (semitotalPointGraph G)).eval μ =
      (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1)) ^
          Fintype.card V * μ ^ ((Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ)) *
        (adjCharpoly G).eval ((μ ^ 2 - (r : ℝ) ^ 2 / ((r : ℝ) + 1)) /
          (Real.sqrt ((2 * (r : ℝ) - 1) / (2 * (r : ℝ))) * μ + (r : ℝ) / ((r : ℝ) + 1))) :=
  eq_mul_zpow_sub_of_pow_mul_eq hμ
    (mul_eval_absCharpoly_semitotalPointGraph_of_isRegularOfDegree hreg hr μ hden)

end SemitotalPointGraph

/-! ### 5. Semitotal Line Graph $T_2(G)$ -/

section SemitotalLineGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma absWeight_mul_two_right {r : ℕ} (hr : 1 ≤ r) :
    absWeight (r : ℝ) ((2 * r : ℕ) : ℝ) = Real.sqrt ((3 * (r : ℝ) - 2) / (3 * (r : ℝ))) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [absWeight_def]; congr 1; push_cast; field_simp [hr0]; ring

private lemma absWeight_two_mul_self_four {r : ℕ} (hr : 1 ≤ r) :
    absWeight ((2 * r : ℕ) : ℝ) ((2 * r : ℕ) : ℝ) =
      Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [absWeight_def]; congr 1; push_cast; field_simp [hr0]; ring

/-- Block matrix decomposition of the $ABS$ matrix of `semitotalLineGraph G` for an `r`-regular
finite simple graph `G` with `1 ≤ r` in terms of `edgeIncMatrix G` and `G.lineGraph.adjMatrix ℝ`. -/
theorem absMatrix_semitotalLineGraph_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj] (hr : 1 ≤ r) :
    absMatrix (semitotalLineGraph G) =
      Matrix.fromBlocks 0
        (Real.sqrt ((3 * (r : ℝ) - 2) / (3 * (r : ℝ))) • edgeIncMatrix G)
        (Real.sqrt ((3 * (r : ℝ) - 2) / (3 * (r : ℝ))) • (edgeIncMatrix G)ᵀ)
        (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) • G.lineGraph.adjMatrix ℝ) := by
  ext (u | e₁) (v | e₂)
  · simp [absMatrix_apply]
  · simp only [absMatrix_apply, semitotalLineGraph_adj_inl_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.smul_apply, edgeIncMatrix_apply_eq_ite_mem, smul_eq_mul]
    split_ifs with hu
    · rw [degree_semitotalLineGraph_inl,
        degree_semitotalLineGraph_inr_of_isRegularOfDegree hreg e₂, hreg u,
        absWeight_mul_two_right hr, mul_one]
    · simp
  · simp only [absMatrix_apply, semitotalLineGraph_adj_inr_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.smul_apply, Matrix.transpose_apply, edgeIncMatrix_apply_eq_ite_mem, smul_eq_mul]
    split_ifs with hv
    · rw [degree_semitotalLineGraph_inr_of_isRegularOfDegree hreg e₁,
        degree_semitotalLineGraph_inl, hreg v, absWeight_comm,
        absWeight_mul_two_right hr, mul_one]
    · simp
  · simp only [absMatrix_apply, semitotalLineGraph_adj_inr_inr, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · simp only [hadj, ↓reduceIte]
      rw [degree_semitotalLineGraph_inr_of_isRegularOfDegree hreg e₁,
        degree_semitotalLineGraph_inr_of_isRegularOfDegree hreg e₂,
        absWeight_two_mul_self_four hr, mul_one]
    · simp [hadj]

private lemma charpoly_semitotalLineGraph_mul_X_pow {r : ℕ} (hreg : G.IsRegularOfDegree r)
    [DecidableRel G.lineGraph.Adj] (hr : 1 ≤ r) :
    absCharpoly (semitotalLineGraph G) * (Polynomial.X : ℝ[X]) ^ Fintype.card G.edgeSet =
      (Polynomial.X : ℝ[X]) ^ Fintype.card V *
        (blockSchurPolyMatrix (G.lineGraph.adjMatrix ℝ)
          (Real.sqrt ((3 * (r : ℝ) - 2) / (3 * (r : ℝ))))
          (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ)))) 2).det := by
  rw [absCharpoly_def, absMatrix_semitotalLineGraph_of_isRegularOfDegree hreg hr]
  have hgram : (edgeIncMatrix G)ᵀ * edgeIncMatrix G =
      G.lineGraph.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) := by
    rw [transpose_mul_edgeIncMatrix G, add_comm]
  exact charpoly_fromBlocks_zero_topLeft_mul_X_pow (edgeIncMatrix G) (G.lineGraph.adjMatrix ℝ)
    _ _ 2 hgram

private lemma eval_det_blockSchur_semitotalLineGraph {r : ℕ} (hr : 1 ≤ r)
    [DecidableRel G.lineGraph.Adj] {μ : ℝ}
    (hden : Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
      (3 * (r : ℝ) - 2) / (3 * (r : ℝ)) ≠ 0) :
    (blockSchurPolyMatrix (G.lineGraph.adjMatrix ℝ)
        (Real.sqrt ((3 * (r : ℝ) - 2) / (3 * (r : ℝ))))
        (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ)))) 2).det.eval μ =
      (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ + (3 * (r : ℝ) - 2) / (3 * (r : ℝ))) ^
          Fintype.card G.edgeSet *
        (adjCharpoly G.lineGraph).eval ((μ ^ 2 - (6 * (r : ℝ) - 4) / (3 * (r : ℝ))) /
          (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
            (3 * (r : ℝ) - 2) / (3 * (r : ℝ)))) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq : Real.sqrt ((3 * (r : ℝ) - 2) / (3 * (r : ℝ))) ^ 2 =
      (3 * (r : ℝ) - 2) / (3 * (r : ℝ)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hden' : Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
      Real.sqrt ((3 * (r : ℝ) - 2) / (3 * (r : ℝ))) ^ 2 ≠ 0 := by rwa [hsq]
  rw [eval_det_blockSchurPolyMatrix (G.lineGraph.adjMatrix ℝ) _ _ 2 μ hden', ← adjCharpoly_def, hsq]
  have hmul : (3 * (r : ℝ) - 2) / (3 * (r : ℝ)) * 2 = (6 * (r : ℝ) - 4) / (3 * (r : ℝ)) := by ring
  rw [hmul]

/-- Polynomial-cleared relation between `absCharpoly (semitotalLineGraph G)` and
`adjCharpoly G.lineGraph` for an `r`-regular finite simple graph `G` with `1 ≤ r`. -/
theorem mul_eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj] (hr : 1 ≤ r) (μ : ℝ)
    (hden : Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
      (3 * (r : ℝ) - 2) / (3 * (r : ℝ)) ≠ 0) :
    μ ^ Fintype.card G.edgeSet * (absCharpoly (semitotalLineGraph G)).eval μ =
      (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ + (3 * (r : ℝ) - 2) / (3 * (r : ℝ))) ^
          Fintype.card G.edgeSet * μ ^ Fintype.card V *
        (adjCharpoly G.lineGraph).eval ((μ ^ 2 - (6 * (r : ℝ) - 4) / (3 * (r : ℝ))) /
          (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
            (3 * (r : ℝ) - 2) / (3 * (r : ℝ)))) := by
  have heval := congrArg (Polynomial.eval μ) (charpoly_semitotalLineGraph_mul_X_pow hreg hr)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    eval_det_blockSchur_semitotalLineGraph (G := G) hr hden] at heval
  linarith

/-- For an `r`-regular finite simple graph `G` with `1 ≤ r` and any `μ ≠ 0` at which the linear
prefactor is nonzero, the $ABS$ characteristic polynomial of `semitotalLineGraph G` satisfies
$\phi(T_2(G) : \mu) = (\sqrt{(4r - 2)/(4r)}\,\mu + (3r - 2)/(3r))^{|E|} \mu^{|V| - |E|}
\psi(L(G) : (\mu^2 - (6r - 4)/(3r)) / (\sqrt{(4r - 2)/(4r)}\,\mu + (3r - 2)/(3r)))$. -/
theorem eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree {r : ℕ}
    (hreg : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj] (hr : 1 ≤ r) {μ : ℝ}
    (hμ : μ ≠ 0)
    (hden : Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
      (3 * (r : ℝ) - 2) / (3 * (r : ℝ)) ≠ 0) :
    (absCharpoly (semitotalLineGraph G)).eval μ =
      (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ + (3 * (r : ℝ) - 2) / (3 * (r : ℝ))) ^
          Fintype.card G.edgeSet * μ ^ ((Fintype.card V : ℤ) - (Fintype.card G.edgeSet : ℤ)) *
        (adjCharpoly G.lineGraph).eval ((μ ^ 2 - (6 * (r : ℝ) - 4) / (3 * (r : ℝ))) /
          (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
            (3 * (r : ℝ) - 2) / (3 * (r : ℝ)))) :=
  eq_mul_zpow_sub_of_pow_mul_eq hμ
    (mul_eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree hreg hr μ hden)

/-- Natural-exponent form of the $ABS$ characteristic polynomial of `semitotalLineGraph G` for an
`r`-regular finite simple graph `G` with `1 ≤ r` and `r ≤ 2` (so `|E(G)| ≤ |V(G)|`), valid for all
`μ : ℝ` (including `μ = 0`) at which the linear prefactor is nonzero. -/
theorem eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree_le_two {r : ℕ}
    (hreg : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj] (hr₁ : 1 ≤ r) (hr₂ : r ≤ 2)
    (μ : ℝ)
    (hden : Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
      (3 * (r : ℝ) - 2) / (3 * (r : ℝ)) ≠ 0) :
    (absCharpoly (semitotalLineGraph G)).eval μ =
      (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ + (3 * (r : ℝ) - 2) / (3 * (r : ℝ))) ^
          Fintype.card G.edgeSet * μ ^ (Fintype.card V - Fintype.card G.edgeSet) *
        (adjCharpoly G.lineGraph).eval ((μ ^ 2 - (6 * (r : ℝ) - 4) / (3 * (r : ℝ))) /
          (Real.sqrt ((4 * (r : ℝ) - 2) / (4 * (r : ℝ))) * μ +
            (3 * (r : ℝ) - 2) / (3 * (r : ℝ)))) := by
  have hpoly := eq_X_pow_sub_mul_of_mul_X_pow_eq
    (card_edgeSet_le_card_of_isRegularOfDegree_le_two hreg hr₂)
    (charpoly_semitotalLineGraph_mul_X_pow hreg hr₁)
  have heval := congrArg (Polynomial.eval μ) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    eval_det_blockSchur_semitotalLineGraph (G := G) hr₁ hden] at heval
  linarith

/-- For a `2`-regular finite simple graph `G` (where `|E(G)| = |V(G)|`) and any `μ : ℝ` (including
`μ = 0`) at which the linear prefactor is nonzero, `μ ^ (|V| - |E|) = 1` cancels unconditionally
in `absCharpoly (semitotalLineGraph G)`. -/
theorem eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree_two
    (hreg : G.IsRegularOfDegree 2) [DecidableRel G.lineGraph.Adj] (μ : ℝ)
    (hden : Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) * μ +
      (3 * (2 : ℝ) - 2) / (3 * (2 : ℝ)) ≠ 0) :
    (absCharpoly (semitotalLineGraph G)).eval μ =
      (Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) * μ + (3 * (2 : ℝ) - 2) / (3 * (2 : ℝ))) ^
          Fintype.card G.edgeSet *
        (adjCharpoly G.lineGraph).eval ((μ ^ 2 - (6 * (2 : ℝ) - 4) / (3 * (2 : ℝ))) /
          (Real.sqrt ((4 * (2 : ℝ) - 2) / (4 * (2 : ℝ))) * μ +
            (3 * (2 : ℝ) - 2) / (3 * (2 : ℝ)))) := by
  have heval := eval_absCharpoly_semitotalLineGraph_of_isRegularOfDegree_le_two hreg
    (by decide) (by decide) μ hden
  have hsub : Fintype.card V - Fintype.card G.edgeSet = 0 := by
    rw [card_edgeSet_eq_card_of_isRegularOfDegree_two hreg, Nat.sub_self]
  rw [hsub, pow_zero, mul_one, Nat.cast_ofNat] at heval
  exact heval

end SemitotalLineGraph

end Papers.arxiv_2509_02155
