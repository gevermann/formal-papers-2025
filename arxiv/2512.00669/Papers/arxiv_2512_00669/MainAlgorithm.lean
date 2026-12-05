module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Drum, James. G. Nagy, Lucas Onisk,
   "Projected iterated Tikhonov regularization in low precision", arXiv:2512.00669,
   https://arxiv.org/abs/2512.00669v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00669.NonstationaryPIT
public import Papers.arxiv_2512_00669.SecantDiscrepancy

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Coupled Nonstationary PIT Algorithm, Discrepancy Breakout, and Kronecker Bridges

Formalization of Algorithm 2 (`\label{alg1}`, Section 4.2), discrepancy-principle breakout and
bounded-iteration stopping, and Section 5.3
Kronecker-structured RRE and orthogonality-sensitivity bridges of C. Drum, J. G. Nagy, and
L. Onisk, *Projected iterated Tikhonov regularization in low precision* (arXiv:2512.00669,
`LowPrecPIT_paper.tex`), over `EuclideanSpace ℝ (Fin m)`,
`EuclideanSpace ℝ (Fin n)`, `EuclideanSpace ℝ (Fin q)`, and `EuclideanSpace ℝ (Fin p)`.

## Main declarations

- **Coupled Algorithm 2**:
  `alg2AlphaSeq`, `alg2ProjIterate`, `alg2Iterate`, `alg2ProjIterate_eq_secantRegIterate`,
  `alg2Iterate_eq_nonstationaryPitIterate`, `alg2ProjIterate_eq_svdFilteredSol_of_isGKBDecomp`,
  `alg2Iterate_eq_sum_V`, `abs_alg2FilterFactor_succ_sub_le_div_sq`,
  `effectiveFilterFactor_alg2`, `abs_effectiveFilterFactor_alg2_sub_fl_le`.
- **Discrepancy breakout, stopping index, and SVD residual limits**:
  `IsAlg2Breakout`, `alg2StopIndex`, `alg2BoundedOutput`, `isAlg2Breakout_unique`,
  `IsGKBDecomp.isAlg2Breakout_iff_full`, `discrepancy_true_residual_le_of_isAlg2Breakout`,
  `alg2BoundedOutput_true_residual_le_of_breakout`, `norm_sub_svdFilteredSolFull_sq`,
  `alg2Discrepancy_sq_eq`, `not_satisfiesDiscrepancy_of_lt_pinv_residual`,
  `exists_stationaryPit_breakout`.
- **Section 5.3 Kronecker-structured RRE and orthogonality sensitivity**:
  `relReconstError_nonstationaryPit_sq`, `relReconstError_alg2_sq`, `relReconstError_alg2_proj_ge`,
  `abs_discrepancy_sub_alg2_le_l2OpNorm`, `defocus_kronecker_sum_residual_eq`,
  `gauss_kronecker_svdFilteredSol_eq_trueMinProb`.
- **Joint non-degenerate intended-domain witnesses**:
  `exists_alg2_isGKBDecomp_breakout_witness`, `exists_alg2_isGKBDecomp_two_step_witness`.

## Source correspondence

- `\label{alg1}`,
  `\label{effectiveFF}` (lines 388–495, 505–545): `alg2AlphaSeq` aligns the Algorithm 2
  parameter index (`alg2AlphaSeq ... 0 = α₁`, `alg2AlphaSeq ... (k + 1) = secantAlphaSeq ... k`,
  giving `alg2AlphaSeq ... 1 = α₁` and `alg2ProjIterate ... k = secantRegIterate ... k`),
  `alg2ProjIterate`, `alg2Iterate`, `alg2ProjIterate_eq_secantRegIterate`,
  `alg2Iterate_eq_nonstationaryPitIterate`, `alg2ProjIterate_eq_svdFilteredSol_of_isGKBDecomp`,
  `alg2Iterate_eq_sum_V`, `abs_alg2FilterFactor_succ_sub_le_div_sq`, `effectiveFilterFactor_alg2`,
  `abs_effectiveFilterFactor_alg2_sub_fl_le`.
- `\label{DP}`, `\label{tab:defocus}` (lines 285–304, 388–410, 695–755):
  `IsAlg2Breakout`, `alg2StopIndex`, `alg2BoundedOutput`, `isAlg2Breakout_unique`,
  `IsGKBDecomp.isAlg2Breakout_iff_full`, `discrepancy_true_residual_le_of_isAlg2Breakout`,
  `alg2BoundedOutput_true_residual_le_of_breakout`, `norm_sub_svdFilteredSolFull_sq`,
  `alg2Discrepancy_sq_eq`, `not_satisfiesDiscrepancy_of_lt_pinv_residual`,
  `exists_stationaryPit_breakout`.
- `\label{sec:experiments}` (lines 603–783): `relReconstError_nonstationaryPit_sq`,
  `relReconstError_alg2_sq`, `relReconstError_alg2_proj_ge`,
  `abs_discrepancy_sub_alg2_le_l2OpNorm`, `defocus_kronecker_sum_residual_eq`,
  `gauss_kronecker_svdFilteredSol_eq_trueMinProb`, `exists_alg2_isGKBDecomp_breakout_witness`,
  `exists_alg2_isGKBDecomp_two_step_witness`.

## Formalization notes

None.
-/

public section

open Filter
open scoped InnerProductSpace Kronecker Matrix Topology ComplexOrder

namespace Papers.arxiv_2512_00669

section Helpers
private lemma toEuclideanLin_mul_apply {l m n : ℕ} (X : Matrix (Fin l) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (X * Y).toEuclideanLin x = X.toEuclideanLin (Y.toEuclideanLin x) :=
  (WithLp.ofLp_injective 2) <| by
    change (X * Y) *ᵥ x.ofLp = X *ᵥ (Y *ᵥ x.ofLp); rw [Matrix.mulVec_mulVec]
private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x :=
  (WithLp.ofLp_injective 2) <| by
    change (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp; rw [Matrix.one_mulVec]
private lemma toEuclideanLin_CompactSVD_col_V {q p r : ℕ}
    {D : Matrix.CompactSVD q p r} {B_p : Matrix (Fin q) (Fin p) ℝ}
    (hD : D.IsCompactSVD B_p) (j : Fin r) :
    B_p.toEuclideanLin (WithLp.toLp 2 (D.V.col j)) = D.s j • WithLp.toLp 2 (D.U.col j) :=
  (WithLp.ofLp_injective 2) (by
    change B_p *ᵥ (fun l ↦ D.V l j) = D.s j • (fun i ↦ D.U i j); exact hD.mulVec_col_V j)
private lemma norm_sq_sum_smul_orthonormalCols {q r : ℕ} {Q : Matrix (Fin q) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (c : Fin r → ℝ) :
    ‖∑ j : Fin r, c j • WithLp.toLp 2 (Q.col j)‖ ^ 2 = ∑ j : Fin r, c j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_toLp_col_eq_ite_of_isOrthonormalCols hQ i i, ite_eq_left rfl, mul_one, ← sq]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_toLp_col_eq_ite_of_isOrthonormalCols hQ i j, ite_eq_right hji.symm, mul_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi
end Helpers

/-! ### 1. Coupled Algorithm 2 -/

section CoupledAlgorithm2

/-- Coupled regularization parameter sequence `α^{(k)}` of Algorithm 2 (`\label{alg1}`, lines
388–410), starting from initial parameter `α₁` (`α₁ = 1` in line 395, written `α^{(0)} = 1` on
line 388) and updating via `secantAlphaSeq B_p b_tilde 0 α₁ η ε`: `0 ↦ α₁` and
`k + 1 ↦ secantAlphaSeq B_p b_tilde 0 α₁ η ε k` (so `1 ↦ α₁`, and line 407 at loop step `k`
produces the next-step parameter `alg2AlphaSeq ... (k + 1)`). -/
noncomputable def alg2AlphaSeq {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) : ℕ → ℝ
  | 0 => α₁
  | k + 1 => secantAlphaSeq B_p b_tilde 0 α₁ η ε k
theorem alg2AlphaSeq_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2AlphaSeq B_p b_tilde α₁ η ε k =
      match k with | 0 => α₁ | j + 1 => secantAlphaSeq B_p b_tilde 0 α₁ η ε j := by
  cases k <;> rfl
@[simp, grind =] theorem alg2AlphaSeq_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) :
    alg2AlphaSeq B_p b_tilde α₁ η ε 0 = α₁ := by rfl
@[simp, grind =] theorem alg2AlphaSeq_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2AlphaSeq B_p b_tilde α₁ η ε (k + 1) = secantAlphaSeq B_p b_tilde 0 α₁ η ε k := by rfl

/-- Initial active parameter `alg2AlphaSeq ... 1 = α₁` matching line 395 (`\alpha^{(1)} = 1`). -/
theorem alg2AlphaSeq_one {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) :
    alg2AlphaSeq B_p b_tilde α₁ η ε 1 = α₁ := by simp

/-- Next-step secant update formula `alg2AlphaSeq ... (k + 2)` matching line 407 of Algorithm 2. -/
theorem alg2AlphaSeq_add_two {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2AlphaSeq B_p b_tilde α₁ η ε (k + 2) =
      secantRatio η ε (secantGamma B_p b_tilde 0 α₁ η ε (k + 1))
        (secantPhi B_p b_tilde 0 α₁ η ε (k + 1)) (alg2AlphaSeq B_p b_tilde α₁ η ε (k + 1)) := by
  rw [alg2AlphaSeq_succ, alg2AlphaSeq_succ, secantAlphaSeq_succ]

/-- Nonnegativity of all Algorithm 2 regularization parameters whenever `0 ≤ α₁`. -/
theorem alg2AlphaSeq_nonneg {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (η ε : ℝ) (k : ℕ) :
    0 ≤ alg2AlphaSeq B_p b_tilde α₁ η ε k := by
  rcases k with _ | k
  · exact hα₁
  · exact secantAlphaSeq_nonneg B_p b_tilde 0 hα₁ η ε k

/-- **Strict positivity of `alg2AlphaSeq` under GKB**: if `IsGKBDecomp A b U_p V_p B_p`,
`B_p 0 ⟨0, hGKB.pos⟩ ≠ 0`, `0 < α₁`, and `secantGamma ... (j + 1) ≠ η * ε` for all `j < k`, then
`0 < alg2AlphaSeq ... j` for every `j ≤ k + 1` and `secantGamma < secantPhi` at step `k + 1`. -/
theorem alg2AlphaSeq_pos_of_isGKBDecomp {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) (hB00 : B_p 0 ⟨0, hGKB.pos⟩ ≠ 0)
    {α₁ η ε : ℝ} (hα₁ : 0 < α₁) (k : ℕ)
    (hγ : ∀ j < k, secantGamma B_p (projectedRhs U_p b) 0 α₁ η ε (j + 1) ≠ η * ε) :
    (∀ j ≤ k + 1, 0 < alg2AlphaSeq B_p (projectedRhs U_p b) α₁ η ε j) ∧
      secantGamma B_p (projectedRhs U_p b) 0 α₁ η ε (k + 1) <
        secantPhi B_p (projectedRhs U_p b) 0 α₁ η ε (k + 1) := by
  obtain ⟨hpos, hlt⟩ := secantAlphaSeq_pos_of_isGKBDecomp hGKB hB00 hα₁ k hγ
  refine ⟨fun j hj ↦ ?_, hlt⟩; rcases j with _ | j
  · exact hα₁
  · exact hpos j (Nat.lt_succ_iff.mp hj)

/-- Projected-space iterate sequence `y^{(k)}` of Algorithm 2, initialized at
`y^{(0)} = 0` and driven by `alg2AlphaSeq B_p b_tilde α₁ η ε`. -/
noncomputable def alg2ProjIterate {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  nonstationaryPitProjIterate B_p b_tilde (alg2AlphaSeq B_p b_tilde α₁ η ε) 0 k
theorem alg2ProjIterate_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2ProjIterate B_p b_tilde α₁ η ε k =
      nonstationaryPitProjIterate B_p b_tilde (alg2AlphaSeq B_p b_tilde α₁ η ε) 0 k := by rfl
@[simp, grind =] theorem alg2ProjIterate_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) : alg2ProjIterate B_p b_tilde α₁ η ε 0 =
      0 := by
  rw [alg2ProjIterate_def, nonstationaryPitProjIterate_zero]
@[simp, grind =] theorem alg2ProjIterate_succ {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2ProjIterate B_p b_tilde α₁ η ε (k + 1) =
      iteratedTikhonovStep B_p b_tilde (alg2AlphaSeq B_p b_tilde α₁ η ε (k + 1))
        (alg2ProjIterate B_p b_tilde α₁ η ε k) := by
  rw [alg2ProjIterate_def, nonstationaryPitProjIterate_succ, alg2ProjIterate_def]

/-- First projected iterate `y^{(1)} = (B_pᵀ B_p + α₁ ^ 2 I)⁻¹ B_pᵀ b_tilde` (lines 383–386). -/
theorem alg2ProjIterate_one {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) :
    alg2ProjIterate B_p b_tilde α₁ η ε 1 =
      (B_p.tikhonovMatrix (α₁ ^ 2)).toEuclideanLin b_tilde := by
  rw [alg2ProjIterate_def, nonstationaryPitProjIterate_one_zero, alg2AlphaSeq_one]

/-- **Exact coupling identity between Algorithm 2 and Algorithm 1**: for every `k : ℕ`,
`alg2ProjIterate B_p b_tilde α₁ η ε k = secantRegIterate B_p b_tilde 0 α₁ η ε k`. -/
theorem alg2ProjIterate_eq_secantRegIterate {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2ProjIterate B_p b_tilde α₁ η ε k = secantRegIterate B_p b_tilde 0 α₁ η ε k := by
  induction k with
  | zero => simp
  | succ k ih => rw [alg2ProjIterate_succ, secantRegIterate_succ, alg2AlphaSeq_succ, ih]

/-- Full-space iterate `x^{(k)} = V_p y^{(k)}` of Algorithm 2 (`\label{alg1}`, line 403). -/
noncomputable def alg2Iterate {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (α₁ η ε : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  V_p.toEuclideanLin (alg2ProjIterate B_p b_tilde α₁ η ε k)
theorem alg2Iterate_def {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2Iterate V_p B_p b_tilde α₁ η ε k =
      V_p.toEuclideanLin (alg2ProjIterate B_p b_tilde α₁ η ε k) := by rfl
@[simp, grind =] theorem alg2Iterate_zero {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) :
    alg2Iterate V_p B_p b_tilde α₁ η ε 0 = 0 := by simp [alg2Iterate_def]

/-- Full-space update step `k + 1` of `alg2Iterate`. -/
theorem alg2Iterate_succ {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2Iterate V_p B_p b_tilde α₁ η ε (k + 1) = alg2Iterate V_p B_p b_tilde α₁ η ε k +
      V_p.toEuclideanLin ((B_p.tikhonovMatrix
        (alg2AlphaSeq B_p b_tilde α₁ η ε (k + 1) ^ 2)).toEuclideanLin
          (b_tilde - B_p.toEuclideanLin (alg2ProjIterate B_p b_tilde α₁ η ε k))) := by
  rw [alg2Iterate_def, alg2Iterate_def, alg2ProjIterate_succ, iteratedTikhonovStep_def, map_add]

/-- Identification of `alg2Iterate` with `nonstationaryPitIterate` from `y₀ = 0`. -/
theorem alg2Iterate_eq_nonstationaryPitIterate {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    alg2Iterate V_p B_p b_tilde α₁ η ε k =
      nonstationaryPitIterate V_p B_p b_tilde (alg2AlphaSeq B_p b_tilde α₁ η ε) 0 k := by
  rw [alg2Iterate_def, alg2ProjIterate_def, nonstationaryPitIterate_def]

/-- **Nonstationary filtered solution of Algorithm 2**: under
`IsGKBDecomp A b U_p V_p B_p` and `D.IsFullSVD B_p`, the `k`-th projected Algorithm 2 iterate
equals `svdFilteredSolFull D (projectedRhs U_p b)` with filter factors driven by `alg2AlphaSeq`. -/
theorem alg2ProjIterate_eq_svdFilteredSol_of_isGKBDecomp {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α₁ η ε : ℝ) (k : ℕ) :
    alg2ProjIterate B_p (projectedRhs U_p b) α₁ η ε k =
      svdFilteredSolFull D (projectedRhs U_p b)
        (fun i ↦ nonstationaryFilterFactor (D.s i)
          (alg2AlphaSeq B_p (projectedRhs U_p b) α₁ η ε) k) :=
  nonstationaryPitProjIterate_eq_svdFilteredSol_of_isGKBDecomp h hD _ k

/-- **Full-space filtered solution**: under
`IsGKBDecomp A b U_p V_p B_p` and `D.IsFullSVD B_p`, `alg2Iterate` expands in the mapped right
singular vectors `V_p * D.toThin.V`. -/
theorem alg2Iterate_eq_sum_V {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α₁ η ε : ℝ) (k : ℕ) :
    alg2Iterate V_p B_p (projectedRhs U_p b) α₁ η ε k =
      ∑ i : Fin (min (p + 1) p),
        (nonstationaryFilterFactor (D.s i) (alg2AlphaSeq B_p (projectedRhs U_p b) α₁ η ε) k *
          (⟪WithLp.toLp 2 (D.toThin.U.col i), projectedRhs U_p b⟫_ℝ / D.s i)) •
          WithLp.toLp 2 ((V_p * D.toThin.V).col i) := by
  rw [alg2Iterate_eq_nonstationaryPitIterate]
  exact nonstationaryPitIterate_eq_sum_V h hD _ k

/-- **Algorithm 2 step-to-step filter increment bound (lines 492–494)**: whenever
`alg2AlphaSeq B_p b_tilde α₁ η ε (k + 1) ≠ 0`, the absolute change in the `σ`-mode filter factor
from step `k` to `k + 1` is at most `σ ^ 2 / alg2AlphaSeq B_p b_tilde α₁ η ε (k + 1) ^ 2`. -/
theorem abs_alg2FilterFactor_succ_sub_le_div_sq {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (σ α₁ η ε : ℝ) (k : ℕ)
    (hα : alg2AlphaSeq B_p b_tilde α₁ η ε (k + 1) ≠ 0) :
    |nonstationaryFilterFactor σ (alg2AlphaSeq B_p b_tilde α₁ η ε) (k + 1) -
        nonstationaryFilterFactor σ (alg2AlphaSeq B_p b_tilde α₁ η ε) k| ≤
      σ ^ 2 / alg2AlphaSeq B_p b_tilde α₁ η ε (k + 1) ^ 2 :=
  abs_nonstationaryFilterFactor_succ_sub_le σ (alg2AlphaSeq B_p b_tilde α₁ η ε) k hα

/-- **Effective filter factor recovery for Algorithm 2 (`\label{effectiveFF}`, Section 5.1)**:
under `IsGKBDecomp A b U_p V_p B_p` and `D.IsFullSVD B_p`, if `⟪u_hat_j, b_tilde⟫_ℝ ≠ 0`, then
`effectiveFilterFactor` evaluated on `alg2ProjIterate` recovers the theoretical filter factor. -/
theorem effectiveFilterFactor_alg2 {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α₁ η ε : ℝ) (k : ℕ) (j : Fin p)
    (hb : ⟪WithLp.toLp 2 (D.U.col j.castSucc), projectedRhs U_p b⟫_ℝ ≠ 0) :
    effectiveFilterFactor (D.U.submatrix id (Fin.castLE (Nat.le_succ p)))
        (fun i ↦ D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm i))
        D.V (projectedRhs U_p b) (alg2ProjIterate B_p (projectedRhs U_p b) α₁ η ε k) j =
      nonstationaryFilterFactor (D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j))
        (alg2AlphaSeq B_p (projectedRhs U_p b) α₁ η ε) k :=
  effectiveFilterFactor_nonstationaryPit h hD (alg2AlphaSeq B_p (projectedRhs U_p b) α₁ η ε) k j hb

/-- **Floating-point rounding bound for Algorithm 2 effective filter factors (`\label{effectiveFF}`,
Table 2 `\label{table_FFs}`)**: bounds `|ψ_j^{(k)} - ωHat|` when `alg2ProjIterate` and
`projectedRhs U_p b` are rounded entrywise with unit roundoff `u_prec`. -/
theorem abs_effectiveFilterFactor_alg2_sub_fl_le {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (h : IsGKBDecomp A b U_p V_p B_p)
    {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p) (α₁ η ε : ℝ) (k : ℕ)
    (b_tilde_hat : EuclideanSpace ℝ (Fin (p + 1))) (y_hat : EuclideanSpace ℝ (Fin p))
    (δ_y η_y : Fin p → ℝ) (δ_b η_b : Fin (p + 1) → ℝ) (qHat ωHat : ℝ)
    {u_prec : ℝ} (hu : 0 ≤ u_prec) (j : Fin p)
    (hy : ∀ i, FloatingPoint.IsFloatRound u_prec
      ((alg2ProjIterate B_p (projectedRhs U_p b) α₁ η ε k).ofLp i) (y_hat.ofLp i))
    (hb_r : ∀ i, FloatingPoint.IsFloatRound u_prec
      ((projectedRhs U_p b).ofLp i) (b_tilde_hat.ofLp i))
    (hδy : ∀ i, |δ_y i| ≤ u_prec) (hηy : ∀ i, |η_y i| ≤ u_prec)
    (hδb : ∀ i, |δ_b i| ≤ u_prec) (hηb : ∀ i, |η_b i| ≤ u_prec)
    (hεb : ((1 + u_prec) ^ (p + 2) - 1) * ‖projectedRhs U_p b‖ <
      |⟪WithLp.toLp 2 (D.U.col j.castSucc), projectedRhs U_p b⟫_ℝ|)
    (hq : FloatingPoint.IsFloatRound u_prec
      (FloatingPoint.flDot (D.V.col j) y_hat.ofLp δ_y η_y /
        FloatingPoint.flDot (D.U.col j.castSucc) b_tilde_hat.ofLp δ_b η_b) qHat)
    (hω : FloatingPoint.IsFloatRound u_prec
      (qHat * D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j)) ωHat) :
    let b_tilde := projectedRhs U_p b
    let y := alg2ProjIterate B_p b_tilde α₁ η ε k
    let σ_j := D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ p)).symm j)
    let u_j := WithLp.toLp 2 (D.U.col j.castSucc)
    let v_j := WithLp.toLp 2 (D.V.col j)
    |nonstationaryFilterFactor σ_j (alg2AlphaSeq B_p b_tilde α₁ η ε) k - ωHat| ≤
      ((((1 + u_prec) ^ (p + 1) - 1) * ‖y‖ * |⟪u_j, b_tilde⟫_ℝ| +
        |⟪v_j, y⟫_ℝ| * (((1 + u_prec) ^ (p + 2) - 1) * ‖b_tilde‖)) /
        (|⟪u_j, b_tilde⟫_ℝ| * (|⟪u_j, b_tilde⟫_ℝ| - ((1 + u_prec) ^ (p + 2) - 1) * ‖b_tilde‖)) +
        ((1 + u_prec) ^ 2 - 1) * ((|⟪v_j, y⟫_ℝ| + ((1 + u_prec) ^ (p + 1) - 1) * ‖y‖) /
          (|⟪u_j, b_tilde⟫_ℝ| - ((1 + u_prec) ^ (p + 2) - 1) * ‖b_tilde‖))) * σ_j :=
  abs_effectiveFilterFactor_nonstationaryPit_sub_fl_le h hD
    (alg2AlphaSeq B_p (projectedRhs U_p b) α₁ η ε) k b_tilde_hat y_hat δ_y η_y δ_b η_b
    qHat ωHat hu j hy hb_r hδy hηy hδb hηb hεb hq hω

end CoupledAlgorithm2

/-! ### 2. Discrepancy Breakout, Bounded Stopping Index, and SVD Residual Analysis -/

section DiscrepancyBreakout

/-- Predicate asserting that `k ≥ 1` is the first positive iteration at which Algorithm 2 satisfies
the discrepancy principle (`\label{alg1}`, lines 399–405; `\label{DP}`). -/
def IsAlg2Breakout {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε k) η ε ∧
    ∀ j, 1 ≤ j → j < k →
      ¬ SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε j) η ε

theorem isAlg2Breakout_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k : ℕ) :
    IsAlg2Breakout B_p b_tilde α₁ η ε k ↔
      1 ≤ k ∧ SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε k) η ε ∧
        ∀ j, 1 ≤ j → j < k →
          ¬ SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε j) η ε := by rfl

/-- Uniqueness of the breakout iteration `k` of Algorithm 2. -/
theorem isAlg2Breakout_unique {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    {b_tilde : EuclideanSpace ℝ (Fin q)} {α₁ η ε : ℝ} {k₁ k₂ : ℕ}
    (h₁ : IsAlg2Breakout B_p b_tilde α₁ η ε k₁) (h₂ : IsAlg2Breakout B_p b_tilde α₁ η ε k₂) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 k₁ h₁.1 hlt)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 k₂ h₂.1 hgt)

/-- Under `IsGKBDecomp A b U_p V_p B_p`, projected breakout `IsAlg2Breakout` is equivalent to first
breakout of the full-space residual `‖b - A x^{(k)}‖ ≤ η * ε`. -/
theorem IsGKBDecomp.isAlg2Breakout_iff_full {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) (α₁ η ε : ℝ) (k : ℕ) :
    IsAlg2Breakout B_p (projectedRhs U_p b) α₁ η ε k ↔
      1 ≤ k ∧ ‖b - A.toEuclideanLin (alg2Iterate V_p B_p (projectedRhs U_p b) α₁ η ε k)‖ ≤ η * ε ∧
        ∀ j, 1 ≤ j → j < k →
          η * ε < ‖b - A.toEuclideanLin (alg2Iterate V_p B_p (projectedRhs U_p b) α₁ η ε j)‖ := by
  rw [isAlg2Breakout_def, hGKB.satisfiesDiscrepancy_iff_full, ← alg2Iterate_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦
    forall_congr' fun _ ↦ ?_
  rw [hGKB.satisfiesDiscrepancy_iff_full, ← alg2Iterate_def, not_le]

/-- **Noise-free residual bound at Algorithm 2 breakout**: if
`‖b - b_true‖ ≤ ε` and `k` is the breakout step, then `‖A x^{(k)} - b_true‖ ≤ (η + 1) * ε`. -/
theorem discrepancy_true_residual_le_of_isAlg2Breakout {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b b_true : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (hGKB : IsGKBDecomp A b U_p V_p B_p)
    {α₁ η ε : ℝ} {k : ℕ} (hnoise : ‖b - b_true‖ ≤ ε)
    (hbreak : IsAlg2Breakout B_p (projectedRhs U_p b) α₁ η ε k) :
    ‖A.toEuclideanLin (alg2Iterate V_p B_p (projectedRhs U_p b) α₁ η ε k) - b_true‖ ≤
      (η + 1) * ε := by
  rw [alg2Iterate_def]
  exact discrepancy_true_residual_le hGKB hnoise hbreak.2.1

/-- Bounded-iteration stopping index of Algorithm 2: returns
the smallest `k ∈ Finset.Icc 1 k_max` satisfying `SatisfiesDiscrepancy`, or `k_max` if no iterate
in `1..k_max` satisfies the discrepancy principle. -/
noncomputable def alg2StopIndex {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k_max : ℕ) : ℕ := by
  classical
  let S := (Finset.Icc 1 k_max).filter fun k ↦
    SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε k) η ε
  exact if hS : S.Nonempty then S.min' hS else k_max
theorem alg2StopIndex_def {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k_max : ℕ) :
    alg2StopIndex B_p b_tilde α₁ η ε k_max = by
      classical
      let S := (Finset.Icc 1 k_max).filter fun k ↦
        SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε k) η ε
      exact if hS : S.Nonempty then S.min' hS else k_max := by rfl

/-- Full-space output `x^{(alg2StopIndex ...)}` of bounded-iteration Algorithm 2. -/
noncomputable def alg2BoundedOutput {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (α₁ η ε : ℝ) (k_max : ℕ) : EuclideanSpace ℝ (Fin n) :=
  alg2Iterate V_p B_p b_tilde α₁ η ε (alg2StopIndex B_p b_tilde α₁ η ε k_max)
theorem alg2BoundedOutput_def {n q p : ℕ} (V_p : Matrix (Fin n) (Fin p) ℝ)
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (α₁ η ε : ℝ) (k_max : ℕ) :
    alg2BoundedOutput V_p B_p b_tilde α₁ η ε k_max =
      alg2Iterate V_p B_p b_tilde α₁ η ε (alg2StopIndex B_p b_tilde α₁ η ε k_max) := by rfl
@[simp, grind =] theorem alg2StopIndex_zero {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) :
    alg2StopIndex B_p b_tilde α₁ η ε 0 = 0 := by classical simp [alg2StopIndex_def]

/-- `alg2StopIndex` never exceeds the maximum budget `k_max`. -/
theorem alg2StopIndex_le {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) (k_max : ℕ) :
    alg2StopIndex B_p b_tilde α₁ η ε k_max ≤ k_max := by
  classical
  rw [alg2StopIndex_def]; dsimp only; split_ifs with hS
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1).2
  · exact le_rfl

/-- Whenever `1 ≤ k_max`, `1 ≤ alg2StopIndex B_p b_tilde α₁ η ε k_max`. -/
theorem one_le_alg2StopIndex {q p : ℕ} (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (α₁ η ε : ℝ) {k_max : ℕ} (hk : 1 ≤ k_max) :
    1 ≤ alg2StopIndex B_p b_tilde α₁ η ε k_max := by
  classical
  rw [alg2StopIndex_def]; dsimp only; split_ifs with hS
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1).1
  · exact hk

/-- If `IsAlg2Breakout B_p b_tilde α₁ η ε k` holds with `k ≤ k_max`, `alg2StopIndex` equals `k`. -/
theorem alg2StopIndex_eq_of_isAlg2Breakout {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    {b_tilde : EuclideanSpace ℝ (Fin q)} {α₁ η ε : ℝ} {k k_max : ℕ}
    (hbreak : IsAlg2Breakout B_p b_tilde α₁ η ε k) (hle : k ≤ k_max) :
    alg2StopIndex B_p b_tilde α₁ η ε k_max = k := by
  classical
  rw [alg2StopIndex_def]; dsimp only
  set S := (Finset.Icc 1 k_max).filter fun j ↦
    SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε j) η ε
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbreak.1, hle⟩, hbreak.2.1⟩
  have hS : S.Nonempty := ⟨k, hk_mem⟩
  rw [dite_eq_left hS]; refine le_antisymm (Finset.min'_le S k hk_mem) ?_
  by_contra hlt; push Not at hlt
  have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  exact hbreak.2.2 (S.min' hS) (Finset.mem_Icc.mp hmin_mem.1).1 hlt hmin_mem.2

/-- Whenever some iterate in `1..k_max` satisfies the discrepancy principle, `alg2StopIndex` is the
unique breakout index `IsAlg2Breakout`. -/
theorem isAlg2Breakout_alg2StopIndex {q p : ℕ} {B_p : Matrix (Fin q) (Fin p) ℝ}
    {b_tilde : EuclideanSpace ℝ (Fin q)} {α₁ η ε : ℝ} {k_max : ℕ}
    (hex : ∃ k ∈ Finset.Icc 1 k_max,
      SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε k) η ε) :
    IsAlg2Breakout B_p b_tilde α₁ η ε (alg2StopIndex B_p b_tilde α₁ η ε k_max) := by
  classical
  rcases hex with ⟨k₀, hk₀_icc, hk₀_dp⟩
  set S := (Finset.Icc 1 k_max).filter fun j ↦
    SatisfiesDiscrepancy B_p b_tilde (alg2ProjIterate B_p b_tilde α₁ η ε j) η ε
  have hS : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀_icc, hk₀_dp⟩⟩
  rw [show alg2StopIndex B_p b_tilde α₁ η ε k_max = S.min' hS by
    rw [alg2StopIndex_def]; exact dite_eq_left hS]
  have hmin := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hmin_icc := Finset.mem_Icc.mp hmin.1
  exact ⟨hmin_icc.1, hmin.2, fun j hj1 hjk hj_dp ↦ not_le_of_gt hjk (Finset.min'_le S j
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjk.le.trans hmin_icc.2⟩, hj_dp⟩))⟩

/-- **Noise-free residual guarantee for `alg2BoundedOutput`**: when `‖b - b_true‖ ≤ ε` and breakout
occurs within `1..k_max`, `‖A (alg2BoundedOutput ...) - b_true‖ ≤ (η + 1) * ε`. -/
theorem alg2BoundedOutput_true_residual_le_of_breakout {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b b_true : EuclideanSpace ℝ (Fin m)}
    {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ} (hGKB : IsGKBDecomp A b U_p V_p B_p)
    {α₁ η ε : ℝ} {k_max : ℕ} (hnoise : ‖b - b_true‖ ≤ ε)
    (hex : ∃ k ∈ Finset.Icc 1 k_max,
      SatisfiesDiscrepancy B_p (projectedRhs U_p b)
        (alg2ProjIterate B_p (projectedRhs U_p b) α₁ η ε k) η ε) :
    ‖A.toEuclideanLin (alg2BoundedOutput V_p B_p (projectedRhs U_p b) α₁ η ε k_max) - b_true‖ ≤
      (η + 1) * ε :=
  discrepancy_true_residual_le_of_isAlg2Breakout hGKB hnoise (isAlg2Breakout_alg2StopIndex hex)

/-- **Exact SVD squared-residual formula**: for any `D.IsFullSVD B_p` with strictly positive
singular values `∀ i, 0 < D.s i`,
`‖b_tilde - B_p (svdFilteredSolFull D b_tilde φ)‖ ^ 2 =
  ‖b_tilde - B_p (B_p.pinv b_tilde)‖ ^ 2 + ∑ i, ((1 - φ i) * ⟪u_i, b_tilde⟫_ℝ) ^ 2`. -/
theorem norm_sub_svdFilteredSolFull_sq {q p : ℕ} {D : Matrix.FullSVD q p}
    {B_p : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD B_p)
    (hs : ∀ i : Fin (min q p), 0 < D.s i) (b_tilde : EuclideanSpace ℝ (Fin q))
    (φ : Fin (min q p) → ℝ) :
    ‖b_tilde - B_p.toEuclideanLin (svdFilteredSolFull D b_tilde φ)‖ ^ 2 =
      ‖b_tilde - B_p.toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde)‖ ^ 2 +
        ∑ i : Fin (min q p), ((1 - φ i) * ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2 := by
  have hDc : D.toThin.IsCompactSVD B_p := hD.toOrderedThinSVD.1
  have hpyth :=
    Matrix.norm_toEuclideanLin_sub_sq_eq_pinv B_p b_tilde (svdFilteredSolFull D b_tilde φ)
  have hpinv_eq : B_p.pinv.toEuclideanLin b_tilde = svdFilteredSolFull D b_tilde (fun _ ↦ 1) := by
    rw [← svdFilteredSolFull_eq_pinv_toEuclideanLin hD b_tilde]
    congr 1; ext i; exact ite_eq_left_iff.mpr fun h ↦ absurd (hs i) h
  have hproj_res : ((1 : Matrix (Fin q) (Fin q) ℝ) - B_p * B_p.pinv).toEuclideanLin b_tilde =
      b_tilde - B_p.toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde) := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  have hBdiff : B_p.toEuclideanLin
        (svdFilteredSolFull D b_tilde φ - B_p.pinv.toEuclideanLin b_tilde) =
      ∑ i : Fin (min q p), ((φ i - 1) * ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) •
        WithLp.toLp 2 (D.toThin.U.col i) := by
    rw [hpinv_eq, svdFilteredSolFull_def, svdFilteredSolFull_def, svdFilteredSol_def,
      svdFilteredSol_def, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, map_smul, toEuclideanLin_CompactSVD_col_V hDc i, smul_smul,
      Matrix.FullSVD.toThin_s]
    congr 1; field_simp [(hs i).ne']
  rw [norm_sub_rev b_tilde, hpyth, hproj_res, hBdiff, norm_sq_sum_smul_orthonormalCols hDc.1,
    add_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact SVD squared-residual expansion for Algorithm 2**: under `IsGKBDecomp A b U_p V_p B_p`
and `D.IsFullSVD B_p`, the squared residual norm at step `k` splits into the minimum least-squares
residual plus the damped singular-mode sum. -/
theorem alg2Discrepancy_sq_eq {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) {D : Matrix.FullSVD (p + 1) p} (hD : D.IsFullSVD B_p)
    (α₁ η ε : ℝ) (k : ℕ) :
    let b_tilde := projectedRhs U_p b
    ‖b_tilde - B_p.toEuclideanLin (alg2ProjIterate B_p b_tilde α₁ η ε k)‖ ^ 2 =
      ‖b_tilde - B_p.toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde)‖ ^ 2 +
        ∑ i : Fin (min (p + 1) p),
          ((1 - nonstationaryFilterFactor (D.s i) (alg2AlphaSeq B_p b_tilde α₁ η ε) k) *
            ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2 := by
  intro b_tilde
  rw [alg2ProjIterate_eq_svdFilteredSol_of_isGKBDecomp hGKB hD α₁ η ε k]
  exact norm_sub_svdFilteredSolFull_sq hD (hGKB.fullSVD_singularValues_pos hD) b_tilde _

/-- **Small-subspace discrepancy obstruction (`\label{tab:defocus}`, `p = 25, 30` at `1%` noise)**:
whenever the minimum projected residual `‖b_tilde - B_p (B_p.pinv b_tilde)‖` exceeds `η * ε`, no
vector `y` can satisfy the discrepancy principle, so Algorithm 2 never breaks out and
`alg2StopIndex B_p b_tilde α₁ η ε k_max = k_max` for every budget `k_max`. -/
theorem not_satisfiesDiscrepancy_of_lt_pinv_residual {q p : ℕ}
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q)) {η ε : ℝ}
    (hlt : η * ε < ‖b_tilde - B_p.toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde)‖) :
    (∀ y : EuclideanSpace ℝ (Fin p), ¬ SatisfiesDiscrepancy B_p b_tilde y η ε) ∧
      ∀ (α₁ : ℝ) (k_max : ℕ), alg2StopIndex B_p b_tilde α₁ η ε k_max = k_max := by
  have hno : ∀ y : EuclideanSpace ℝ (Fin p), ¬ SatisfiesDiscrepancy B_p b_tilde y η ε := by
    intro y hdp; rw [satisfiesDiscrepancy_def] at hdp
    have hls := Matrix.isLeastSquaresSol_pinv B_p b_tilde y
    rw [norm_sub_rev (B_p.toEuclideanLin _), norm_sub_rev (B_p.toEuclideanLin y)] at hls
    exact not_lt_of_ge (hls.trans hdp) hlt
  refine ⟨hno, fun α₁ k_max ↦ ?_⟩
  classical
  rw [alg2StopIndex_def]; dsimp only; split_ifs with hS
  · exfalso; rcases hS with ⟨k, hk⟩; exact hno _ (Finset.mem_filter.mp hk).2
  · rfl

/-- **Stationary PIT discrepancy breakout existence**: when `D.IsFullSVD B_p` has strictly positive
singular values, `α ≠ 0`, and `‖b_tilde - B_p (B_p.pinv b_tilde)‖ < η * ε`, there exists `k ≥ 1` at
which `stationaryPitProjIterate` satisfies the discrepancy principle. -/
theorem exists_stationaryPit_breakout {q p : ℕ} {D : Matrix.FullSVD q p}
    {B_p : Matrix (Fin q) (Fin p) ℝ} (hD : D.IsFullSVD B_p)
    (hs : ∀ i : Fin (min q p), 0 < D.s i) {b_tilde : EuclideanSpace ℝ (Fin q)}
    {α η ε : ℝ} (hα : α ≠ 0)
    (hlt : ‖b_tilde - B_p.toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde)‖ < η * ε) :
    ∃ k ≥ 1, SatisfiesDiscrepancy B_p b_tilde (stationaryPitProjIterate B_p b_tilde α 0 k) η ε := by
  have hηε_pos : 0 < η * ε := lt_of_le_of_lt (norm_nonneg _) hlt
  have hsq_lt : ‖b_tilde - B_p.toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde)‖ ^ 2 <
      (η * ε) ^ 2 := sq_lt_sq₀ (norm_nonneg _) hηε_pos.le |>.mpr hlt
  have hlim_term : ∀ i : Fin (min q p), Tendsto (fun k : ℕ ↦
      ((1 - stationaryFilterFactor (D.s i) α k) *
        ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2) atTop (𝓝 0) := fun i ↦ by
    have hq0 : 0 ≤ α ^ 2 / (D.s i ^ 2 + α ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
    have hq1 : α ^ 2 / (D.s i ^ 2 + α ^ 2) < 1 :=
      (div_lt_one (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hs i)) (sq_nonneg _))).mpr
        (lt_add_of_pos_left _ (sq_pos_of_pos (hs i)))
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have hterm : (fun k : ℕ ↦ ((1 - stationaryFilterFactor (D.s i) α k) *
          ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2) =
        fun k : ℕ ↦ ((α ^ 2 / (D.s i ^ 2 + α ^ 2)) ^ k *
          ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2 := by
      ext k; rw [stationaryFilterFactor_def]; ring
    rw [hterm, show (0 : ℝ) = (0 * ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2 by ring]
    exact (hpow.mul_const _).pow 2
  have hlim_sum : Tendsto (fun k : ℕ ↦ ∑ i : Fin (min q p),
      ((1 - stationaryFilterFactor (D.s i) α k) *
        ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2) atTop (𝓝 0) := by
    classical
    have hfin : ∀ s : Finset (Fin (min q p)), Tendsto (fun k : ℕ ↦ ∑ i ∈ s,
        ((1 - stationaryFilterFactor (D.s i) α k) *
          ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2) atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have hstep : (fun k : ℕ ↦ ∑ i ∈ insert a s, ((1 - stationaryFilterFactor (D.s i) α k) *
              ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2) =
            fun k : ℕ ↦ ((1 - stationaryFilterFactor (D.s a) α k) *
              ⟪WithLp.toLp 2 (D.toThin.U.col a), b_tilde⟫_ℝ) ^ 2 +
              ∑ i ∈ s, ((1 - stationaryFilterFactor (D.s i) α k) *
                ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2 := by
          ext k; rw [Finset.sum_insert has]
        rw [hstep, show (0 : ℝ) = 0 + 0 by ring]; exact (hlim_term a).add ih
    exact hfin Finset.univ
  have hlim_res : Tendsto (fun k : ℕ ↦
      ‖b_tilde - B_p.toEuclideanLin (stationaryPitProjIterate B_p b_tilde α 0 k)‖ ^ 2) atTop
      (𝓝 (‖b_tilde - B_p.toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde)‖ ^ 2 + 0)) := by
    have heq : (fun k : ℕ ↦
        ‖b_tilde - B_p.toEuclideanLin (stationaryPitProjIterate B_p b_tilde α 0 k)‖ ^ 2) =
        fun k : ℕ ↦ ‖b_tilde - B_p.toEuclideanLin (B_p.pinv.toEuclideanLin b_tilde)‖ ^ 2 +
          ∑ i : Fin (min q p), ((1 - stationaryFilterFactor (D.s i) α k) *
            ⟪WithLp.toLp 2 (D.toThin.U.col i), b_tilde⟫_ℝ) ^ 2 := by
      ext k; rw [stationaryPitProjIterate_eq_svdFilteredSol hD hs b_tilde hα k,
        norm_sub_svdFilteredSolFull_sq hD hs b_tilde]
    rw [heq]; exact tendsto_const_nhds.add hlim_sum
  rw [add_zero] at hlim_res
  have hev := eventually_atTop.mp ((tendsto_order.mp hlim_res).2 ((η * ε) ^ 2) hsq_lt)
  rcases hev with ⟨N, hN⟩
  exact ⟨max N 1, le_max_right N 1, (satisfiesDiscrepancy_def _ _ _ _ _).mpr <|
    (sq_le_sq₀ (norm_nonneg _) hηε_pos.le).mp (hN (max N 1) (le_max_left N 1)).le⟩

end DiscrepancyBreakout

/-! ### 3. Section 5.3 Kronecker-Structured PIT, RRE, and Orthogonality Sensitivity -/

section KroneckerAndSensitivityBridges

/-- **Pythagorean RRE decomposition for nonstationary PIT**: under
`V_pᵀ * V_p = 1` and `x_true ≠ 0`, the squared relative reconstructive error of
`nonstationaryPitIterate` splits into the projected-subspace error and the Krylov complement error.
-/
theorem relReconstError_nonstationaryPit_sq {n q p : ℕ} {V_p : Matrix (Fin n) (Fin p) ℝ}
    (B_p : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (α_seq : ℕ → ℝ) (y₀ : EuclideanSpace ℝ (Fin p)) {x_true : EuclideanSpace ℝ (Fin n)}
    (hV : V_pᵀ * V_p = 1) (hx : x_true ≠ 0) (k : ℕ) :
    relReconstError (nonstationaryPitIterate V_p B_p b_tilde α_seq y₀ k) x_true ^ 2 =
      (‖nonstationaryPitProjIterate B_p b_tilde α_seq y₀ k - V_pᵀ.toEuclideanLin x_true‖ ^ 2 +
        ‖x_true - V_p.toEuclideanLin (V_pᵀ.toEuclideanLin x_true)‖ ^ 2) / ‖x_true‖ ^ 2 := by
  rw [nonstationaryPitIterate_def]
  exact relReconstError_sq_proj V_p (nonstationaryPitProjIterate B_p b_tilde α_seq y₀ k)
    x_true hV hx

/-- **Pythagorean RRE decomposition for Algorithm 2**: under `IsGKBDecomp A b U_p V_p B_p` and
`x_true ≠ 0`, `RRE(x^{(k)})^2`
splits into the projected iterate error in `ℝ^p` plus the GKB subspace capture residual. -/
theorem relReconstError_alg2_sq {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) {x_true : EuclideanSpace ℝ (Fin n)} (hx : x_true ≠ 0)
    (α₁ η ε : ℝ) (k : ℕ) :
    relReconstError (alg2Iterate V_p B_p (projectedRhs U_p b) α₁ η ε k) x_true ^ 2 =
      (‖alg2ProjIterate B_p (projectedRhs U_p b) α₁ η ε k - V_pᵀ.toEuclideanLin x_true‖ ^ 2 +
        ‖x_true - V_p.toEuclideanLin (V_pᵀ.toEuclideanLin x_true)‖ ^ 2) / ‖x_true‖ ^ 2 := by
  rw [alg2Iterate_def]
  exact relReconstError_sq_proj V_p (alg2ProjIterate B_p (projectedRhs U_p b) α₁ η ε k) x_true
    hGKB.transpose_V_mul_self hx

/-- **Subspace-capture RRE lower bound for Algorithm 2**: every Algorithm 2
iterate has RRE bounded below by the best relative approximation error of `x_true` in `range(V_p)`.
-/
theorem relReconstError_alg2_proj_ge {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {U_p : Matrix (Fin m) (Fin (p + 1)) ℝ}
    {V_p : Matrix (Fin n) (Fin p) ℝ} {B_p : Matrix (Fin (p + 1)) (Fin p) ℝ}
    (hGKB : IsGKBDecomp A b U_p V_p B_p) {x_true : EuclideanSpace ℝ (Fin n)} (hx : x_true ≠ 0)
    (α₁ η ε : ℝ) (k : ℕ) :
    ‖x_true - V_p.toEuclideanLin (V_pᵀ.toEuclideanLin x_true)‖ / ‖x_true‖ ≤
      relReconstError (alg2Iterate V_p B_p (projectedRhs U_p b) α₁ η ε k) x_true := by
  rw [alg2Iterate_def]
  exact relReconstError_proj_ge V_p (alg2ProjIterate B_p (projectedRhs U_p b) α₁ η ε k) x_true
    hGKB.transpose_V_mul_self hx

open scoped Matrix.Norms.L2Operator in
/-- **Orthogonality-loss discrepancy sensitivity for Algorithm 2 (Section 5.3 *Gauss* Figure 3
`\label{fig:Prblur_reorth}`)**: for approximate low-precision GKB factors `(U_hat, V_hat, B_hat)`
without exact column orthogonality, the gap between the true residual norm of `alg2Iterate` and the
projected discrepancy `‖r_proj‖` monitored by Algorithm 2 is controlled by `‖e_b‖`, `‖e_A‖`, and
`‖U_hatᵀ * U_hat - 1‖ * ‖r_proj‖`. -/
theorem abs_discrepancy_sub_alg2_le_l2OpNorm {m n q p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (U_hat : Matrix (Fin m) (Fin q) ℝ) (V_hat : Matrix (Fin n) (Fin p) ℝ)
    (B_hat : Matrix (Fin q) (Fin p) ℝ) (b_tilde : EuclideanSpace ℝ (Fin q))
    (α₁ η ε : ℝ) (k : ℕ) :
    let y_k := alg2ProjIterate B_hat b_tilde α₁ η ε k
    let r_proj := b_tilde - B_hat.toEuclideanLin y_k
    let e_b := U_hat.toEuclideanLin b_tilde - b
    let e_A := (A * V_hat - U_hat * B_hat).toEuclideanLin y_k
    |‖b - A.toEuclideanLin (alg2Iterate V_hat B_hat b_tilde α₁ η ε k)‖ - ‖r_proj‖| ≤
      ‖e_b‖ + ‖e_A‖ + ‖U_hatᵀ * U_hat - 1‖ * ‖r_proj‖ := by
  rw [alg2Iterate_def]
  exact abs_norm_sub_toEuclideanLin_sub_norm_projected_le_l2OpNorm A b U_hat V_hat B_hat b_tilde _

/-- **Defocus Kronecker-sum residual bridge (`\label{sec:experiments}`, lines 621–626)**: for a
`K`-term Kronecker-sum blurring operator
`A_K = reindex finProdFinEquiv finProdFinEquiv (∑ i, A_r i ⊗ₖ A_c i)` and vectorized 2D image
iterate `alg2Iterate`, the full-space residual `b - A_K x^{(k)}` coincides coordinatewise with the
vectorized 2D matrix sum `B_obs - ∑ i, A_c i * X^{(k)} * (A_r i)ᵀ`. -/
theorem defocus_kronecker_sum_residual_eq {m₁ n₁ m₂ n₂ q p K : ℕ}
    (A_r : Fin K → Matrix (Fin m₁) (Fin n₁) ℝ) (A_c : Fin K → Matrix (Fin m₂) (Fin n₂) ℝ)
    (V_p : Matrix (Fin (n₁ * n₂)) (Fin p) ℝ) (B_p : Matrix (Fin q) (Fin p) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin q)) (B_obs : Matrix (Fin m₂) (Fin m₁) ℝ)
    (α₁ η ε : ℝ) (k : ℕ) :
    let A_K : Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℝ :=
      Matrix.reindex finProdFinEquiv finProdFinEquiv (∑ i : Fin K, A_r i ⊗ₖ A_c i)
    let b : EuclideanSpace ℝ (Fin (m₁ * m₂)) := WithLp.toLp 2 (B_obs.vec ∘ finProdFinEquiv.symm)
    let x_k : EuclideanSpace ℝ (Fin (n₁ * n₂)) := alg2Iterate V_p B_p b_tilde α₁ η ε k
    let X_k : Matrix (Fin n₂) (Fin n₁) ℝ :=
      (Matrix.vecLinearEquiv ℝ (Fin n₂) (Fin n₁)).symm (x_k.ofLp ∘ finProdFinEquiv)
    (b - A_K.toEuclideanLin x_k).ofLp =
      (B_obs - ∑ i : Fin K, A_c i * X_k * (A_r i)ᵀ).vec ∘ finProdFinEquiv.symm := by
  intro A_K b x_k X_k
  have hXvec : X_k.vec = x_k.ofLp ∘ finProdFinEquiv := by
    have h := (Matrix.vecLinearEquiv ℝ (Fin n₂) (Fin n₁)).apply_symm_apply
      (x_k.ofLp ∘ finProdFinEquiv)
    rwa [Matrix.coe_vecLinearEquiv] at h
  have hmul : A_K *ᵥ x_k.ofLp =
      ((∑ i : Fin K, A_r i ⊗ₖ A_c i) *ᵥ X_k.vec) ∘ finProdFinEquiv.symm := by
    rw [hXvec]; ext idx
    simp only [A_K, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun j ↦ by
      rw [finProdFinEquiv.apply_symm_apply]
  change b.ofLp - A_K *ᵥ x_k.ofLp = _
  rw [hmul, sum_kronecker_mulVec_vec]; ext idx; simp [b, Matrix.vec]

/-- **Gauss Kronecker compact-SVD bridge to `\label{trueMinProb}` (`\label{sec:experiments}`,
lines 615–620)**: given compact SVDs `D_r` of `A_r` and `D_c` of `A_c` with positive singular
values, `kroneckerCompactSVD D_r D_c` is a valid compact SVD of
`A = reindex finProdFinEquiv finProdFinEquiv (A_r ⊗ₖ A_c)` whose unit-filtered SVD solution equals
the unique minimal-norm noise-free solution `A.pinv.toEuclideanLin b_true`. -/
theorem gauss_kronecker_svdFilteredSol_eq_trueMinProb {m₁ n₁ r₁ m₂ n₂ r₂ : ℕ}
    {D_r : Matrix.CompactSVD m₁ n₁ r₁} {D_c : Matrix.CompactSVD m₂ n₂ r₂}
    {A_r : Matrix (Fin m₁) (Fin n₁) ℝ} {A_c : Matrix (Fin m₂) (Fin n₂) ℝ}
    (h_r : D_r.IsCompactSVD A_r) (h_c : D_c.IsCompactSVD A_c)
    (hs_r : ∀ i, 0 < D_r.s i) (hs_c : ∀ j, 0 < D_c.s j)
    (b_true : EuclideanSpace ℝ (Fin (m₁ * m₂))) :
    let A := Matrix.reindex finProdFinEquiv finProdFinEquiv (A_r ⊗ₖ A_c)
    let D := kroneckerCompactSVD D_r D_c
    D.IsCompactSVD A ∧
      (∃! x : EuclideanSpace ℝ (Fin (n₁ * n₂)),
        A.IsLeastSquaresSol b_true x ∧
          ∀ y : EuclideanSpace ℝ (Fin (n₁ * n₂)), A.IsLeastSquaresSol b_true y → ‖x‖ ≤ ‖y‖) ∧
      svdFilteredSol D b_true (fun _ ↦ 1) = A.pinv.toEuclideanLin b_true := by
  intro A D
  have hD : D.IsCompactSVD A := isCompactSVD_kroneckerCompactSVD h_r h_c
  exact ⟨hD, existsUnique_trueMinProb_eq_svdFilteredSol hD
    (fun k ↦ by rw [kroneckerCompactSVD_s]; exact mul_pos (hs_r _) (hs_c _)) b_true⟩

end KroneckerAndSensitivityBridges

/-! ### 4. Joint Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- **Joint end-to-end witness for Algorithm 2 (`p = 1`, `2 × 2` non-diagonal rational system)**:
constructs `(A, b, b_true, x_true, U_1, V_1, B_1, D)` with `α₁ = 1`, `η = 3 / 2`, `ε = 3 / 5`
jointly inhabiting `IsGKBDecomp`, `range_V_eq_krylovSubspace`, noise model `‖b - A x_true‖ ≤ ε`,
strict positivity of `alg2AlphaSeq` and `secantGamma < secantPhi` at steps 1–2, exact breakout
`IsAlg2Breakout ... 2` (`alg2StopIndex ... 20 = 2`), noise-free bound `(η + 1) * ε`,
`effectiveFilterFactor_alg2`, and `relReconstError_alg2_sq`. -/
theorem exists_alg2_isGKBDecomp_breakout_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b b_true x_true : EuclideanSpace ℝ (Fin 2))
      (U_1 : Matrix (Fin 2) (Fin 2) ℝ) (V_1 : Matrix (Fin 2) (Fin 1) ℝ)
      (B_1 : Matrix (Fin 2) (Fin 1) ℝ) (D : Matrix.FullSVD 2 1) (α₁ η ε : ℝ),
      A 1 0 ≠ 0 ∧ x_true ≠ 0 ∧ b_true = A.toEuclideanLin x_true ∧ ‖b - b_true‖ ≤ ε ∧
      0 < α₁ ∧ 1 < η ∧ 0 < ε ∧ IsGKBDecomp A b U_1 V_1 B_1 ∧ D.IsFullSVD B_1 ∧
      Submodule.span ℝ (Set.range fun j : Fin 1 ↦ WithLp.toLp 2 (V_1.col j)) =
        Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin b) 1 ∧
      0 < alg2AlphaSeq B_1 (projectedRhs U_1 b) α₁ η ε 1 ∧
      0 < alg2AlphaSeq B_1 (projectedRhs U_1 b) α₁ η ε 2 ∧
      secantGamma B_1 (projectedRhs U_1 b) 0 α₁ η ε 1 <
        secantPhi B_1 (projectedRhs U_1 b) 0 α₁ η ε 1 ∧
      secantGamma B_1 (projectedRhs U_1 b) 0 α₁ η ε 2 <
        secantPhi B_1 (projectedRhs U_1 b) 0 α₁ η ε 2 ∧
      IsAlg2Breakout B_1 (projectedRhs U_1 b) α₁ η ε 2 ∧
      alg2StopIndex B_1 (projectedRhs U_1 b) α₁ η ε 20 = 2 ∧
      ‖A.toEuclideanLin (alg2BoundedOutput V_1 B_1 (projectedRhs U_1 b) α₁ η ε 20) - b_true‖ ≤
        (η + 1) * ε ∧
      effectiveFilterFactor (D.U.submatrix id (Fin.castLE (Nat.le_succ 1)))
          (fun i ↦ D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ 1)).symm i))
          D.V (projectedRhs U_1 b) (alg2ProjIterate B_1 (projectedRhs U_1 b) α₁ η ε 2) 0 =
        nonstationaryFilterFactor (D.s ⟨0, by decide⟩)
          (alg2AlphaSeq B_1 (projectedRhs U_1 b) α₁ η ε) 2 ∧
      relReconstError (alg2Iterate V_1 B_1 (projectedRhs U_1 b) α₁ η ε 2) x_true ^ 2 =
        (‖alg2ProjIterate B_1 (projectedRhs U_1 b) α₁ η ε 2 - V_1ᵀ.toEuclideanLin x_true‖ ^ 2 +
          ‖x_true - V_1.toEuclideanLin (V_1ᵀ.toEuclideanLin x_true)‖ ^ 2) / ‖x_true‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 10, 0], ![4 / 10, 1 / 5]]
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x_true : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, -3]
  let b_true : EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin x_true
  let U_1 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V_1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let B_1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3 / 10], ![4 / 10]]
  let U_D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
  let D : Matrix.FullSVD 2 1 := ⟨U_D, ![1 / 2], 1⟩
  let α₁ : ℝ := 1; let η : ℝ := 3 / 2; let ε : ℝ := 3 / 5
  have hb_ne : b ≠ 0 := fun h0 ↦ by simpa [b] using congrArg (fun v : EuclideanSpace ℝ _ ↦ v 0) h0
  have hx_ne : x_true ≠ 0 := fun h0 ↦ by
    simpa [x_true] using congrArg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp 0) h0
  have hbnorm : ‖b‖ = 1 := by simp [b, PiLp.norm_single]
  have hnoise : ‖b - b_true‖ ≤ ε := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [b, b_true, A, x_true, ε, Matrix.toLpLin_apply]; norm_num
  have hGKB : IsGKBDecomp A b U_1 V_1 B_1 := isGKBDecomp_iff.mpr ⟨by decide, hb_ne, by simp [U_1],
    by ext i j; fin_cases i; fin_cases j; simp [V_1, Matrix.mul_apply],
    by ext i; fin_cases i <;> simp [U_1, b, hbnorm],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij,
    fun j ↦ by fin_cases j; norm_num [B_1],
    by ext i j; fin_cases j; fin_cases i <;>
        simp [A, U_1, V_1, B_1, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases j; fin_cases i <;>
        simp [A, U_1, V_1, B_1, Matrix.mul_apply, Fin.castSucc_zero, id_eq, Matrix.one_apply]⟩
  have hUD_mem : U_D ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hD : D.IsFullSVD B_1 := by
    rw [Matrix.FullSVD.isFullSVD_def]
    refine ⟨hUD_mem, OneMemClass.one_mem _, fun i ↦ by fin_cases i; simp [D],
      fun i j _ ↦ by fin_cases i; fin_cases j; simp [D], ?_⟩
    rw [Matrix.FullSVD.eval_def, show D.V = 1 from rfl, Matrix.transpose_one, Matrix.mul_one]
    ext i j; fin_cases j; fin_cases i <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [B_1, D, U_D]; norm_num
  have hbt : projectedRhs U_1 b = b := by rw [hGKB.projectedRhs_eq_smul_single, hbnorm, one_smul]
  have hBtB_inv : ∀ c : ℝ, 0 < 1 / 4 + c ^ 2 →
      (B_1ᵀ * B_1 + c ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        Matrix.of ![![(1 / 4 + c ^ 2)⁻¹]] := fun c hc ↦ by
    have hmat : B_1ᵀ * B_1 + c ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        Matrix.of ![![1 / 4 + c ^ 2]] := by
      ext i j; fin_cases i; fin_cases j; simp [B_1, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hmat]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one]; exact mul_inv_cancel₀ hc.ne'
  have hB1_apply : ∀ t : ℝ, B_1.toEuclideanLin (WithLp.toLp 2 ![t]) =
      WithLp.toLp 2 ![3 / 10 * t, 4 / 10 * t] := fun t ↦ by
    ext i; fin_cases i <;> · change (B_1 *ᵥ ![t]) _ = _; simp [B_1, Matrix.mulVec, dotProduct]
  have hBtb : B_1ᵀ.toEuclideanLin b = WithLp.toLp 2 ![3 / 10] := by
    ext i; fin_cases i; simp [B_1, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hgam1 : secantGamma B_1 b 0 α₁ η ε 1 = 4 / 5 := by
    have hinv0 : (B_1ᵀ * B_1)⁻¹ = Matrix.of ![![(4 : ℝ)]] := by simpa using hBtB_inv 0 (by norm_num)
    have hstep0 : ((B_1ᵀ * B_1)⁻¹).toEuclideanLin (B_1ᵀ.toEuclideanLin b) =
        WithLp.toLp 2 ![6 / 5] := by
      rw [hBtb, hinv0]; ext i; fin_cases i
      change (Matrix.of ![![(4 : ℝ)]] *ᵥ ![3 / 10]) 0 = 6 / 5
      simp [Matrix.mulVec, dotProduct]; norm_num
    rw [secantGamma_succ, secantUnregIterate_zero, unregProjStep_def, map_zero, sub_zero,
      zero_add, toEuclideanLin_mul_apply, hstep0, hB1_apply]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [b]; norm_num
  have hres1_sq : ‖b - B_1.toEuclideanLin (alg2ProjIterate B_1 b α₁ η ε 1)‖ ^ 2 = 544 / 625 := by
    have hy1 : alg2ProjIterate B_1 b α₁ η ε 1 = WithLp.toLp 2 ![6 / 25] := by
      rw [alg2ProjIterate_one, Matrix.tikhonovMatrix_def,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
        toEuclideanLin_mul_apply, hBtb, show α₁ ^ 2 = (1 : ℝ) ^ 2 from rfl,
        hBtB_inv 1 (by norm_num)]
      ext i; fin_cases i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]; norm_num
    rw [hy1, hB1_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [b]; norm_num
  have hphi1_gt : 23 / 25 < secantPhi B_1 b 0 α₁ η ε 1 := by
    rw [secantPhi_def, ← alg2ProjIterate_eq_secantRegIterate]
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [hres1_sq]; norm_num)
  have hα2_le : alg2AlphaSeq B_1 b α₁ η ε 2 ≤ 5 / 6 := by
    rw [alg2AlphaSeq_succ, secantAlphaSeq_succ, secantAlphaSeq_zero, hgam1]
    have hlt_ge : (4 / 5 : ℝ) < η * ε := by norm_num [η, ε]
    have hlt_gp : (4 / 5 : ℝ) < secantPhi B_1 b 0 α₁ η ε 1 := by linarith
    rw [secantRatio_eq_signed_of_lt hlt_ge hlt_gp, show α₁ = 1 from rfl, mul_one]
    have hden_gt : (3 / 25 : ℝ) < secantPhi B_1 b 0 α₁ η ε 1 - 4 / 5 := by linarith
    calc (η * ε - 4 / 5) / (secantPhi B_1 b 0 α₁ η ε 1 - 4 / 5)
        = (1 / 10 : ℝ) / (secantPhi B_1 b 0 α₁ η ε 1 - 4 / 5) := by
            rw [show η * ε - 4 / 5 = (1 / 10 : ℝ) by norm_num [η, ε]]
      _ ≤ (1 / 10 : ℝ) / (3 / 25 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_gt.le
      _ = 5 / 6 := by norm_num
  have hpsi2 : 1 - nonstationaryFilterFactor (D.s ⟨0, by decide⟩)
      (alg2AlphaSeq B_1 b α₁ η ε) 2 ≤ 10 / 17 := by
    have hsq_le : alg2AlphaSeq B_1 b α₁ η ε 2 ^ 2 ≤ (5 / 6 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (alg2AlphaSeq_nonneg B_1 b zero_le_one η ε 2) hα2_le 2
    have hpsi1 : nonstationaryFilterFactor (1 / 2 : ℝ) (alg2AlphaSeq B_1 b α₁ η ε) 1 = 1 / 5 := by
      rw [nonstationaryFilterFactor_succ, nonstationaryFilterFactor_zero, alg2AlphaSeq_one]
      norm_num [α₁]
    rw [show D.s ⟨0, by decide⟩ = 1 / 2 from rfl, nonstationaryFilterFactor_succ, hpsi1]
    set w := (1 / 2 : ℝ) ^ 2 / ((1 / 2 : ℝ) ^ 2 + alg2AlphaSeq B_1 b α₁ η ε 2 ^ 2)
    have hw_ge : 9 / 34 ≤ w :=
      calc (9 / 34 : ℝ) = (1 / 2 : ℝ) ^ 2 / ((1 / 2 : ℝ) ^ 2 + (5 / 6 : ℝ) ^ 2) := by norm_num
        _ ≤ w := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hres2_sq :
      ‖b - B_1.toEuclideanLin (alg2ProjIterate B_1 b α₁ η ε 2)‖ ^ 2 ≤ 64 / 100 + 4 / 25 := by
    have hpinv_sq : ‖b - B_1.toEuclideanLin (B_1.pinv.toEuclideanLin b)‖ ^ 2 = 64 / 100 := by
      have hgam_eq := hgam1
      rw [secantGamma_def, secantUnregIterate_succ_eq_pinv hGKB.posDef_transpose_B_mul_self.isUnit]
        at hgam_eq
      rw [hgam_eq]; norm_num
    have hub_sq : ⟪WithLp.toLp 2 (D.toThin.U.col ⟨0, by decide⟩), b⟫_ℝ = 3 / 5 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [D, U_D, b, dotProduct]
    have hdisc := alg2Discrepancy_sq_eq hGKB hD α₁ η ε 2; dsimp only at hdisc; rw [hbt] at hdisc
    rw [hdisc, hpinv_sq, Fintype.sum_eq_single ⟨0, by decide⟩
      (fun x hx ↦ absurd (Fin.ext (by have := x.2; omega)) hx), hub_sq]
    have hpsi_nn : 0 ≤ 1 - nonstationaryFilterFactor (D.s ⟨0, by decide⟩)
        (alg2AlphaSeq B_1 b α₁ η ε) 2 := sub_nonneg.mpr (nonstationaryFilterFactor_le_one _ _ _)
    have hsq_term : ((1 - nonstationaryFilterFactor (D.s ⟨0, by decide⟩)
        (alg2AlphaSeq B_1 b α₁ η ε) 2) * (3 / 5)) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hpsi_nn (by norm_num)) (by linarith) 2
    linarith
  have hbreak : IsAlg2Breakout B_1 (projectedRhs U_1 b) α₁ η ε 2 := by
    rw [isAlg2Breakout_def, hbt]; refine ⟨by decide, ?_, fun j hj1 hj2 ↦ ?_⟩
    · exact (satisfiesDiscrepancy_def _ _ _ _ _).mpr <|
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hres2_sq.trans (by norm_num [η, ε]))
    · rw [show j = 1 by omega, satisfiesDiscrepancy_def, not_le]
      exact (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp (by rw [hres1_sq]; norm_num [η, ε])
  have hB00 : B_1 0 ⟨0, hGKB.pos⟩ ≠ 0 := by simp [B_1]
  have hpos_boot := alg2AlphaSeq_pos_of_isGKBDecomp hGKB hB00 (α₁ := α₁) (η := η) (ε := ε)
    one_pos 1 (fun j hj ↦ by rw [show j = 0 by omega, hbt, hgam1]; norm_num [η, ε])
  have hstop : alg2StopIndex B_1 (projectedRhs U_1 b) α₁ η ε 20 = 2 :=
    alg2StopIndex_eq_of_isAlg2Breakout hbreak (by decide)
  have htrue_res :
      ‖A.toEuclideanLin (alg2BoundedOutput V_1 B_1 (projectedRhs U_1 b) α₁ η ε 20) - b_true‖ ≤
        (η + 1) * ε := by
    rw [alg2BoundedOutput_def, hstop]
    exact discrepancy_true_residual_le_of_isAlg2Breakout hGKB hnoise hbreak
  have hub_ne : ⟪WithLp.toLp 2 (D.U.col (0 : Fin 1).castSucc), projectedRhs U_1 b⟫_ℝ ≠ 0 := by
    rw [hbt, EuclideanSpace.inner_eq_star_dotProduct]; simp [D, U_D, b, dotProduct]
  exact ⟨A, b, b_true, x_true, U_1, V_1, B_1, D, α₁, η, ε,
    by simp [A], hx_ne, rfl, hnoise, one_pos, by norm_num [η], by norm_num [ε], hGKB, hD,
    hGKB.range_V_eq_krylovSubspace (fun j ↦ by fin_cases j; simp [B_1]),
    hpos_boot.1 1 (by decide), hpos_boot.1 2 (by decide),
    (alg2AlphaSeq_pos_of_isGKBDecomp hGKB hB00 one_pos 0 (by simp)).2, hpos_boot.2, hbreak,
    hstop, htrue_res, effectiveFilterFactor_alg2 hGKB hD α₁ η ε 2 0 hub_ne,
    relReconstError_alg2_sq hGKB hx_ne α₁ η ε 2⟩

/-- **Joint multi-mode `p = 2` non-identity orthogonal GKB witness (`3 × 2` rational system)**:
constructs a `3 × 3` matrix `A` with non-identity orthogonal `U_2`, non-identity orthonormal `V_2`
(built from rational `3 - 4 - 5` Givens rotations), and `3 × 2` lower bidiagonal `B_2` with nonzero
diagonal and positive subdiagonal entries, jointly inhabiting `IsGKBDecomp`,
`range_V_eq_krylovSubspace`, `0 < alg2AlphaSeq` across two steps, `secantGamma < secantPhi`,
`alg2ProjIterate_eq_svdFilteredSol_of_isGKBDecomp`, and `effectiveFilterFactor_alg2` on every
singular mode with nonzero right-hand side projection. -/
theorem exists_alg2_isGKBDecomp_two_step_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3))
      (U_2 : Matrix (Fin 3) (Fin 3) ℝ) (V_2 : Matrix (Fin 3) (Fin 2) ℝ)
      (B_2 : Matrix (Fin 3) (Fin 2) ℝ) (D : Matrix.FullSVD 3 2) (α₁ η ε : ℝ),
      U_2 ≠ 1 ∧ V_2 1 0 ≠ 0 ∧ 0 < α₁ ∧ 1 < η ∧ 0 < ε ∧
      IsGKBDecomp A b U_2 V_2 B_2 ∧ D.IsFullSVD B_2 ∧
      Submodule.span ℝ (Set.range fun j : Fin 2 ↦ WithLp.toLp 2 (V_2.col j)) =
        Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin (Aᵀ.toEuclideanLin b) 2 ∧
      (∀ j ≤ 2, 0 < alg2AlphaSeq B_2 (projectedRhs U_2 b) α₁ η ε j) ∧
      secantGamma B_2 (projectedRhs U_2 b) 0 α₁ η ε 1 <
        secantPhi B_2 (projectedRhs U_2 b) 0 α₁ η ε 1 ∧
      secantGamma B_2 (projectedRhs U_2 b) 0 α₁ η ε 2 <
        secantPhi B_2 (projectedRhs U_2 b) 0 α₁ η ε 2 ∧
      (∀ k : ℕ, alg2ProjIterate B_2 (projectedRhs U_2 b) α₁ η ε k =
        svdFilteredSolFull D (projectedRhs U_2 b)
          (fun i ↦ nonstationaryFilterFactor (D.s i)
            (alg2AlphaSeq B_2 (projectedRhs U_2 b) α₁ η ε) k)) ∧
      (∀ (k : ℕ) (j : Fin 2),
        ⟪WithLp.toLp 2 (D.U.col j.castSucc), projectedRhs U_2 b⟫_ℝ ≠ 0 →
        effectiveFilterFactor (D.U.submatrix id (Fin.castLE (Nat.le_succ 2)))
            (fun i ↦ D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ 2)).symm i))
            D.V (projectedRhs U_2 b) (alg2ProjIterate B_2 (projectedRhs U_2 b) α₁ η ε k) j =
          nonstationaryFilterFactor (D.s (Fin.cast (Nat.min_eq_right (Nat.le_succ 2)).symm j))
            (alg2AlphaSeq B_2 (projectedRhs U_2 b) α₁ η ε) k) := by
  let U_2 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![3 / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, 1]]
  let V_2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3 / 5, 0], ![4 / 5, 0], ![0, 1]]
  let B_2 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1 / 2, 1 / 3], ![0, 1 / 4]]
  let A : Matrix (Fin 3) (Fin 3) ℝ := U_2 * B_2 * V_2ᵀ
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 4 / 5, 0]
  let D : Matrix.FullSVD 3 2 := Matrix.canonicalFullSVD B_2
  let α₁ : ℝ := 1; let η : ℝ := 2; let ε : ℝ := 1
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    simpa [b] using congrArg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp 0) h0
  have hbnorm : ‖b‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [b]; norm_num
  have hU_gram : U_2ᵀ * U_2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_2, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hV_gram : V_2ᵀ * V_2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [V_2, Matrix.mul_apply, Fin.sum_univ_three]
  have hGKB : IsGKBDecomp A b U_2 V_2 B_2 := by
    rw [isGKBDecomp_iff]
    refine ⟨by decide, hb_ne, hU_gram, hV_gram,
      by ext i; fin_cases i <;> simp [U_2, b, hbnorm],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [B_2],
      fun j ↦ by fin_cases j <;> norm_num [B_2],
      by calc A * V_2 = U_2 * B_2 * (V_2ᵀ * V_2) := by simp only [A, Matrix.mul_assoc]
           _ = U_2 * B_2 := by rw [hV_gram, Matrix.mul_one], ?_⟩
    have hAtU : Aᵀ * U_2 = V_2 * B_2ᵀ := by
      calc Aᵀ * U_2 = V_2 * B_2ᵀ * (U_2ᵀ * U_2) := by
            simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = V_2 * B_2ᵀ := by rw [hU_gram, Matrix.mul_one]
    ext i j; have hij := congrFun (congrFun hAtU i) j.castSucc
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, B_2] using hij
  have hD : D.IsFullSVD B_2 := Matrix.isFullSVD_canonicalFullSVD B_2
  have hB00 : B_2 0 ⟨0, hGKB.pos⟩ ≠ 0 := by simp [B_2]
  have hgam_le1 : ∀ k : ℕ, secantGamma B_2 (projectedRhs U_2 b) 0 α₁ η ε (k + 1) ≤ 1 := fun k ↦ by
    have hle := secantGamma_succ_le hGKB.posDef_transpose_B_mul_self.isUnit
      (projectedRhs U_2 b) 0 α₁ η ε k 0
    simpa [hGKB.projectedRhs_eq_smul_single, hbnorm, PiLp.norm_single] using hle
  have hboot := alg2AlphaSeq_pos_of_isGKBDecomp hGKB hB00 (α₁ := α₁) (η := η) (ε := ε)
    one_pos 1 (fun j _ ↦ by
      have hle := hgam_le1 j; intro heq; linarith [show η * ε = 2 by norm_num [η, ε]])
  exact ⟨A, b, U_2, V_2, B_2, D, α₁, η, ε,
    fun h1 ↦ by simpa [U_2] using congrFun (congrFun h1 0) 1,
    by simp [V_2], one_pos, one_lt_two, one_pos, hGKB, hD,
    hGKB.range_V_eq_krylovSubspace (fun j ↦ by fin_cases j <;> simp [B_2]),
    hboot.1, (alg2AlphaSeq_pos_of_isGKBDecomp hGKB hB00 one_pos 0 (by simp)).2, hboot.2,
    fun k ↦ alg2ProjIterate_eq_svdFilteredSol_of_isGKBDecomp hGKB hD α₁ η ε k,
    fun k j hbj ↦ effectiveFilterFactor_alg2 hGKB hD α₁ η ε k j hbj⟩

end IntendedDomainWitnesses
end Papers.arxiv_2512_00669
