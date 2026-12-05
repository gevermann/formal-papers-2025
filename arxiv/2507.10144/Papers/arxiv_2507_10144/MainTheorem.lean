module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.FundamentalPolyGrowth
public import Papers.arxiv_2507_10144.GaussianMatrixTails
public import Papers.arxiv_2507_10144.BlockKrylov
public import Papers.arxiv_2507_10144.ChainWellPosedness

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Cluster Robustness Structural Bound for Randomized Small-Block Lanczos

Main cluster-robustness structural theorem, cluster polynomial growth factor
(`G_d`), eigenbasis block partition factorization, and Gaussian almost-sure and tail probability
bounds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), from
Sections 3.1–3.2 of Nian Shao, *A structural bound for cluster robustness of randomized
small-block Lanczos* (`arXiv:2507.10144v2`, `arXiv_new.tex:738-884,
902-906`).

## Main declarations

- **Cluster polynomial growth (`G_d`)**: `clusterPolyGrowth`, `clusterPolyGrowth_def`,
  `clusterPolyGrowth_nonneg`, `l2OpNorm_scalarEval_fundamentalPoly_le_clusterPolyGrowth`,
  `clusterPolyGrowth_le_of_finOne`, `clusterPolyGrowth_le_chi_div_relgap`.
- **Eigenbasis block partition & Krylov factorization**: `partitionEquiv`,
  `partitionEquiv_def`, `eigenBasisOfBlockPartition`, `eigenBasisOfBlockPartition_def`,
  `transpose_mul_eigenBasisOfBlockPartition`, `eigenBasisOfBlockPartition_mul_transpose`,
  `blockSlice_eigenBasisOfBlockPartition_head`, `blockSlice_eigenBasisOfBlockPartition_tail`,
  `transpose_mul_blockKrylovMatrix_submatrix`, `transpose_perp_mul_blockKrylovMatrix_submatrix`,
  `range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace`.
- **Main theorem**: `thm_sb_structural_deterministic`, `thm_sb_ae_structural`,
  `thm_sb_tail_bound`.

## Source correspondence

- `arXiv_new.tex`:
  - Section 3.1 (`\label{thm:sb}`, `\eqref{eq:mainsb}`, lines 738–884): `clusterPolyGrowth`,
    `thm_sb_structural_deterministic`, `thm_sb_ae_structural`, `thm_sb_tail_bound`.
  - Section 3.2 (`\eqref{eq:Gd}`, lines 902–906): `clusterPolyGrowth_le_chi_div_relgap`.

## Formalization Notes

- `arXiv_new.tex`, lines 783, 790: the repaired
  `2 / δ` logarithm and `(2√b + √(2 log(2(m-d)/δ)))^4` bound from `GaussianMatrixTails` are used
  in `thm_sb_tail_bound`.
-/

public section

namespace Papers.arxiv_2507_10144

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Cluster Polynomial Growth `G_d` -/
section ClusterPolyGrowth

/-- Cluster polynomial growth factor
`G_d = max_{k < d, μ ∈ [lmin, lmax] \ [lmin_cl, lmax_cl]} ‖\mathrm{fp}[B_k; B_{-k}](μ)‖`
(`0` when `d = 0`). -/
noncomputable def clusterPolyGrowth {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lmin lmax lmin_cl lmax_cl : ℝ) : ℝ :=
  if hd : 1 ≤ d then
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun k : Fin d ↦
      sSup ((fun μ ↦ ‖scalarEval (fundamentalPoly B k) μ‖) ''
        (Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl))
  else 0

/-- Definitional expansion of `clusterPolyGrowth`. -/
theorem clusterPolyGrowth_def {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lmin lmax lmin_cl lmax_cl : ℝ) :
    clusterPolyGrowth B lmin lmax lmin_cl lmax_cl =
      if hd : 1 ≤ d then
        Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun k : Fin d ↦
          sSup ((fun μ ↦ ‖scalarEval (fundamentalPoly B k) μ‖) ''
            (Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl))
      else 0 := by rfl

/-- `clusterPolyGrowth` is always nonnegative. -/
theorem clusterPolyGrowth_nonneg {d b : ℕ} (B : Fin d → Matrix (Fin b) (Fin b) ℝ)
    (lmin lmax lmin_cl lmax_cl : ℝ) :
    0 ≤ clusterPolyGrowth B lmin lmax lmin_cl lmax_cl := by
  by_cases hd : 1 ≤ d
  · rw [clusterPolyGrowth_def, dite_eq_left hd]
    refine le_trans (Real.sSup_nonneg ?_)
      (Finset.le_sup' (f := fun k : Fin d ↦
        sSup ((fun μ ↦ ‖scalarEval (fundamentalPoly B k) μ‖) ''
          (Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl))) (Finset.mem_univ ⟨0, hd⟩))
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _
  · rw [clusterPolyGrowth_def, dite_eq_right hd]

private lemma bddAbove_norm_scalarEval_image_diff {d b : ℕ}
    (B : Fin d → Matrix (Fin b) (Fin b) ℝ) (k : Fin d) (lmin lmax lmin_cl lmax_cl : ℝ) :
    BddAbove ((fun μ ↦ ‖scalarEval (fundamentalPoly B k) μ‖) ''
      (Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl)) :=
  (bddAbove_norm_scalarEval_image (fundamentalPoly B k) lmin lmax).mono
    (Set.image_mono Set.sdiff_subset)

/-- Any exterior spectral point `μ ∈ [lmin, lmax] \ [lmin_cl, lmax_cl]` satisfies
`‖scalarEval (fundamentalPoly B k) μ‖ ≤ clusterPolyGrowth B lmin lmax lmin_cl lmax_cl`. -/
theorem l2OpNorm_scalarEval_fundamentalPoly_le_clusterPolyGrowth {d b : ℕ}
    (B : Fin d → Matrix (Fin b) (Fin b) ℝ) (k : Fin d) {lmin lmax lmin_cl lmax_cl μ : ℝ}
    (hμ : μ ∈ Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl) :
    ‖scalarEval (fundamentalPoly B k) μ‖ ≤ clusterPolyGrowth B lmin lmax lmin_cl lmax_cl := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt k.pos
  rw [clusterPolyGrowth_def, dite_eq_left hd]
  refine le_trans (le_csSup (bddAbove_norm_scalarEval_image_diff B k lmin lmax lmin_cl lmax_cl)
    ⟨μ, hμ, rfl⟩) ?_
  exact Finset.le_sup' (f := fun j : Fin d ↦
    sSup ((fun ν ↦ ‖scalarEval (fundamentalPoly B j) ν‖) ''
      (Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl))) (Finset.mem_univ k)

/-- In the single-step case `d = 1`, `clusterPolyGrowth ≤ 1`. -/
theorem clusterPolyGrowth_le_of_finOne {d b : ℕ} (hd1 : d = 1)
    (B : Fin d → Matrix (Fin b) (Fin b) ℝ) (lmin lmax lmin_cl lmax_cl : ℝ) :
    clusterPolyGrowth B lmin lmax lmin_cl lmax_cl ≤ 1 := by
  subst hd1
  rw [clusterPolyGrowth_def, dite_eq_left (le_refl 1)]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hk : k = 0 := Fin.ext (by omega)
  subst hk
  refine Real.sSup_le (fun _ ⟨μ, _, hμ⟩ ↦ ?_) zero_le_one
  rw [← hμ]
  exact l2OpNorm_scalarEval_fundamentalPoly_finOne B μ

/-- Growth-factor bound in terms of the amplification factors and relative cluster gap (`2 ≤ d`):
`clusterPolyGrowth ≤ ((lmax - lmin) / crossBlockGap lam * chiMono * chiCoef) ^ (d - 1)`. -/
theorem clusterPolyGrowth_le_chi_div_relgap {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    {lmin lmax lmin_cl lmax_cl : ℝ} {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ}
    {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s)
    (hIcc_cl : ∀ i : Fin d, ∀ r : Fin b, lam i r ∈ Set.Icc lmin_cl lmax_cl)
    (hspec_out : lmin ≤ lmin_cl ∧ lmax_cl ≤ lmax)
    (hwp : IsAllCycleChainWellPosed B Ω lam) :
    clusterPolyGrowth B lmin lmax lmin_cl lmax_cl ≤
      ((lmax - lmin) / crossBlockGap lam * chiMono lmin_cl lmax_cl B Ω lam *
        chiCoef B Ω lam) ^ (d - 1) := by
  have hl_cl : lmin_cl ≤ lmax_cl :=
    (hIcc_cl ⟨0, by omega⟩ ⟨0, hb⟩).1.trans (hIcc_cl ⟨0, by omega⟩ ⟨0, hb⟩).2
  have hl_nn : 0 ≤ lmax - lmin := by linarith [hspec_out.1, hspec_out.2]
  have hbase_nn : 0 ≤ (lmax - lmin) / crossBlockGap lam * chiMono lmin_cl lmax_cl B Ω lam *
      chiCoef B Ω lam :=
    mul_nonneg (mul_nonneg (div_nonneg hl_nn (crossBlockGap_nonneg lam))
      (zero_le_one.trans (one_le_chiMono lmin_cl lmax_cl B Ω lam))) (chiCoef_nonneg B Ω lam)
  rw [clusterPolyGrowth_def, dite_eq_left (by omega)]
  refine Finset.sup'_le _ _ fun k _ ↦ Real.sSup_le (fun _ ⟨μ, hμ, hμ_eq⟩ ↦ ?_)
    (pow_nonneg hbase_nn _)
  rw [← hμ_eq]
  have hμ_out : μ < lmin_cl ∨ lmax_cl < μ := by
    by_contra hnot
    push Not at hnot
    exact hμ.2 hnot
  have hk := l2OpNorm_scalarEval_fundamentalPoly_le_of_not_mem_Icc hd hb k hB hlam
    (fun i r ↦ hIcc_cl i r) hwp hμ_out
  have hdist : max (lmax_cl - μ) (μ - lmin_cl) ≤ lmax - lmin :=
    max_le (by linarith [hμ.1.1, hspec_out.2]) (by linarith [hμ.1.2, hspec_out.1])
  have hmax_nn : 0 ≤ max (lmax_cl - μ) (μ - lmin_cl) := by
    rcases hμ_out with h1 | h2
    · exact le_max_of_le_left (by linarith [hl_cl])
    · exact le_max_of_le_right (by linarith [hl_cl])
  refine hk.trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg
    (div_nonneg hmax_nn (crossBlockGap_nonneg lam))
    (zero_le_one.trans (one_le_chiMono lmin_cl lmax_cl B Ω lam)))
    (chiCoef_nonneg B Ω lam)) ?_ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hdist (crossBlockGap_nonneg lam))
    (zero_le_one.trans (one_le_chiMono lmin_cl lmax_cl B Ω lam))) (chiCoef_nonneg B Ω lam)

end ClusterPolyGrowth

/-! ### 2. Eigenbasis Block Partition and Block Krylov Factorization -/
section EigenbasisPartition

/-- Column-partition equivalence `Fin (d * b) ⊕ Fin ((m - d) * b) ≃ Fin n` compatible with
`finProdFinEquiv.trans (finCongr hmb)`. -/
def partitionEquiv {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m) :
    Fin (d * b) ⊕ Fin ((m - d) * b) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by rw [← Nat.add_mul, Nat.add_sub_cancel' hdm, hmb]))

/-- Definitional expansion of `partitionEquiv`. -/
theorem partitionEquiv_def {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m) :
    partitionEquiv hmb hdm =
      finSumFinEquiv.trans (finCongr (by rw [← Nat.add_mul, Nat.add_sub_cancel' hdm, hmb])) := by
  rfl

/-- Orthonormal `n × n` eigenbasis built from `[Q, Q_perp]` by reindexing columns via
`partitionEquiv hmb hdm`. -/
def eigenBasisOfBlockPartition {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    (Q : Matrix (Fin n) (Fin (d * b)) ℝ) (Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.fromCols Q Q_perp).submatrix id (partitionEquiv hmb hdm).symm

/-- Definitional expansion of `eigenBasisOfBlockPartition`. -/
theorem eigenBasisOfBlockPartition_def {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    (Q : Matrix (Fin n) (Fin (d * b)) ℝ) (Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ) :
    eigenBasisOfBlockPartition hmb hdm Q Q_perp =
      (Matrix.fromCols Q Q_perp).submatrix id (partitionEquiv hmb hdm).symm := by rfl

private lemma fromCols_transpose_mul_self_eq_one' {n r s : ℕ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0) :
    (Matrix.fromCols Q Q_perp)ᵀ * Matrix.fromCols Q Q_perp = 1 := by
  have hQpQ : Q_perpᵀ * Q = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQQp
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hQ, hQQp, hQpQ, hQp]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Orthogonality of `U = eigenBasisOfBlockPartition hmb hdm Q Q_perp`: `Uᵀ * U = 1`. -/
theorem transpose_mul_eigenBasisOfBlockPartition {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0) :
    (eigenBasisOfBlockPartition hmb hdm Q Q_perp)ᵀ *
        eigenBasisOfBlockPartition hmb hdm Q Q_perp = 1 := by
  rw [eigenBasisOfBlockPartition_def, Matrix.transpose_submatrix]
  change (Matrix.fromCols Q Q_perp)ᵀ.submatrix (partitionEquiv hmb hdm).symm (Equiv.refl (Fin n)) *
    (Matrix.fromCols Q Q_perp).submatrix (Equiv.refl (Fin n)) (partitionEquiv hmb hdm).symm = 1
  rw [Matrix.submatrix_mul_equiv, fromCols_transpose_mul_self_eq_one' hQ hQp hQQp]
  ext i j
  simp [Matrix.one_apply]

/-- Completeness of `U = eigenBasisOfBlockPartition hmb hdm Q Q_perp`: `U * Uᵀ = 1`. -/
theorem eigenBasisOfBlockPartition_mul_transpose {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0) :
    eigenBasisOfBlockPartition hmb hdm Q Q_perp *
        (eigenBasisOfBlockPartition hmb hdm Q Q_perp)ᵀ = 1 := by
  have hW : Matrix.fromCols Q Q_perp * (Matrix.fromCols Q Q_perp)ᵀ = 1 := by
    rw [Matrix.transpose_fromCols]
    exact (Matrix.fromCols_mul_fromRows_eq_one_comm (partitionEquiv hmb hdm).symm
      Q Q_perp Qᵀ Q_perpᵀ).2 (by
        rw [← Matrix.transpose_fromCols]
        exact fromCols_transpose_mul_self_eq_one' hQ hQp hQQp)
  rw [eigenBasisOfBlockPartition_def, Matrix.transpose_submatrix]
  exact (Matrix.submatrix_mul_equiv (Matrix.fromCols Q Q_perp) (Matrix.fromCols Q Q_perp)ᵀ
    id (partitionEquiv hmb hdm).symm id).trans hW

private lemma blockSlice_eigenBasis_eq_fromCols {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    (Q : Matrix (Fin n) (Fin (d * b)) ℝ) (Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (p : Fin (d * b) ⊕ Fin ((m - d) * b)) (c : Fin b) :
    ((eigenBasisOfBlockPartition hmb hdm Q Q_perp)ᵀ * Ω) (partitionEquiv hmb hdm p) c =
      ((Matrix.fromCols Q Q_perp)ᵀ * Ω) p c := by
  simp [eigenBasisOfBlockPartition_def, Matrix.mul_apply, Matrix.transpose_apply]

/-- On head block indices `i : Fin d`, `blockSlice` of `eigenBasisOfBlockPartition` reads
`Qᵀ * Ω`. -/
theorem blockSlice_eigenBasisOfBlockPartition_head {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    (Q : Matrix (Fin n) (Fin (d * b)) ℝ) (Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (i : Fin d) (r c : Fin b) :
    blockSlice (eigenBasisOfBlockPartition hmb hdm Q Q_perp) hmb Ω (Fin.castLE hdm i) r c =
      (Qᵀ * Ω) (finProdFinEquiv (i, r)) c := by
  have hidx : (finProdFinEquiv.trans (finCongr hmb)) (Fin.castLE hdm i, r) =
      partitionEquiv hmb hdm (Sum.inl (finProdFinEquiv (i, r))) := by
    ext
    simp [partitionEquiv, finProdFinEquiv]
  rw [blockSlice_apply, hidx, blockSlice_eigenBasis_eq_fromCols]
  simp [Matrix.transpose_fromCols, Matrix.fromRows_mul]

/-- On tail block indices `j : Fin (m - d)`, `blockSlice` of `eigenBasisOfBlockPartition` reads
`Q_perpᵀ * Ω`. -/
theorem blockSlice_eigenBasisOfBlockPartition_tail {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    (Q : Matrix (Fin n) (Fin (d * b)) ℝ) (Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (j : Fin (m - d)) (r c : Fin b) :
    blockSlice (eigenBasisOfBlockPartition hmb hdm Q Q_perp) hmb Ω ⟨d + j.1, by omega⟩ r c =
      (Q_perpᵀ * Ω) (finProdFinEquiv (j, r)) c := by
  have hidx : (finProdFinEquiv.trans (finCongr hmb)) (⟨d + j.1, by omega⟩, r) =
      partitionEquiv hmb hdm (Sum.inr (finProdFinEquiv (j, r))) := by
    ext
    simp [partitionEquiv, finProdFinEquiv]
    ring
  rw [blockSlice_apply, hidx, blockSlice_eigenBasis_eq_fromCols]
  simp [Matrix.transpose_fromCols, Matrix.fromRows_mul]

private lemma fromCols_mul_fromRows_eq_one {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0) :
    Matrix.fromCols Q Q_perp * (Matrix.fromCols Q Q_perp)ᵀ = 1 := by
  rw [Matrix.transpose_fromCols]
  exact (Matrix.fromCols_mul_fromRows_eq_one_comm (partitionEquiv hmb hdm).symm
    Q Q_perp Qᵀ Q_perpᵀ).2 (by
      rw [← Matrix.transpose_fromCols]
      exact fromCols_transpose_mul_self_eq_one' hQ hQp hQQp)

private lemma fromBlocks_diag_pow {r s : ℕ} (d₁ : Fin r → ℝ) (d₂ : Fin s → ℝ) (t : ℕ) :
    (Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)) ^ t =
      Matrix.fromBlocks (Matrix.diagonal (fun i ↦ d₁ i ^ t)) 0 0
        (Matrix.diagonal (fun j ↦ d₂ j ^ t)) := by
  induction t with
  | zero =>
    simp only [pow_zero]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal,
      ← pow_succ]

private lemma spectral_pow_eq {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    (lam : Fin d → Fin b → ℝ) (lam_perp : Fin (m - d) → Fin b → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    (t : ℕ) :
    A ^ t = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ (lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ t)
        0 0
        (Matrix.diagonal fun p ↦
          (lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ t) *
      (Matrix.fromCols Q Q_perp)ᵀ := by
  let W := Matrix.fromCols Q Q_perp
  let D₁ := Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  let D₂ := Matrix.diagonal fun p ↦ lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hWtW : Wᵀ * W = 1 := fromCols_transpose_mul_self_eq_one' hQ hQp hQQp
  have hWWt : W * Wᵀ = 1 := fromCols_mul_fromRows_eq_one hmb hdm hQ hQp hQQp
  have hpow : A ^ t = W * (Matrix.fromBlocks D₁ 0 0 D₂) ^ t * Wᵀ := by
    induction t with
    | zero => simpa [W] using hWWt.symm
    | succ t ih =>
      calc A ^ (t + 1)
          = (W * (Matrix.fromBlocks D₁ 0 0 D₂) ^ t * Wᵀ) *
              (W * Matrix.fromBlocks D₁ 0 0 D₂ * Wᵀ) := by
            rw [pow_succ, ih, hA]
        _ = W * (Matrix.fromBlocks D₁ 0 0 D₂) ^ t * (Wᵀ * W) *
              Matrix.fromBlocks D₁ 0 0 D₂ * Wᵀ := by simp only [Matrix.mul_assoc]
        _ = W * ((Matrix.fromBlocks D₁ 0 0 D₂) ^ t * Matrix.fromBlocks D₁ 0 0 D₂) * Wᵀ := by
            rw [hWtW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W * (Matrix.fromBlocks D₁ 0 0 D₂) ^ (t + 1) * Wᵀ := by rw [← pow_succ]
  rw [hpow, fromBlocks_diag_pow]

/-- Exact block factorization `Qᵀ * M = blockDiagProd Ω_head * blockVandermonde B` (up to
`finProdFinEquiv.symm`) for `M = (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm`. -/
theorem transpose_mul_blockKrylovMatrix_submatrix {m b n d : ℕ} (hmb : m * b = n) (hdm : d ≤ m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    (Ω : Matrix (Fin n) (Fin b) ℝ)
    (hΩ_head : ∀ i : Fin d, IsUnit
      (blockSlice (eigenBasisOfBlockPartition hmb hdm Q Q_perp) hmb Ω (Fin.castLE hdm i))) :
    let U := eigenBasisOfBlockPartition hmb hdm Q Q_perp
    let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ :=
      fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm i)
    let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
      fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
    Qᵀ * (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm =
      (blockDiagProd Ω_head * blockVandermonde B).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  let U := eigenBasisOfBlockPartition hmb hdm Q Q_perp
  let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ := fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm i)
  let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
    fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
  have hfac := blockDiagProd_mul_blockVandermondeRect
    (r := d) (d := d) (b := b) (Ω := Ω_head) (Λ := fun i ↦ Matrix.diagonal (lam i))
    (B := B) hΩ_head (fun _ ↦ rfl)
  ext p q
  obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨t, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  have hcol : (Qᵀ * (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm) *ᵥ
      Pi.single (finProdFinEquiv (t, c)) (1 : ℝ) =
      (Qᵀ * (A ^ t.1 * Ω)).col c := by
    ext a
    simp [Matrix.mul_apply, Matrix.mulVec_single, blockKrylovMatrix_apply, Matrix.col_apply]
  have hpow : Qᵀ * (A ^ t.1 * Ω) =
      Matrix.diagonal (fun u ↦
        (lam (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) ^ t.1) * (Qᵀ * Ω) := by
    rw [spectral_pow_eq hmb hdm hQ hQp hQQp lam lam_perp hA t.1]
    have hQW : Qᵀ * Matrix.fromCols Q Q_perp = Matrix.fromCols 1 0 := by
      rw [Matrix.mul_fromCols, hQ, hQQp]
    have hWtΩ : (Matrix.fromCols Q Q_perp)ᵀ * Ω = Matrix.fromRows (Qᵀ * Ω) (Q_perpᵀ * Ω) := by
      rw [Matrix.transpose_fromCols, Matrix.fromRows_mul]
    let D₁ : Matrix (Fin (d * b)) (Fin (d * b)) ℝ :=
      Matrix.diagonal fun p ↦ (lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ t.1
    let D₂ : Matrix (Fin ((m - d) * b)) (Fin ((m - d) * b)) ℝ :=
      Matrix.diagonal fun p ↦
        (lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ t.1
    calc Qᵀ * (Matrix.fromCols Q Q_perp * Matrix.fromBlocks D₁ 0 0 D₂ *
            (Matrix.fromCols Q Q_perp)ᵀ * Ω)
        = (Qᵀ * Matrix.fromCols Q Q_perp) * Matrix.fromBlocks D₁ 0 0 D₂ *
            ((Matrix.fromCols Q Q_perp)ᵀ * Ω) := by simp only [Matrix.mul_assoc]
      _ = D₁ * (Qᵀ * Ω) := by
            rw [hQW, hWtΩ]
            simp only [Matrix.fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.zero_mul, add_zero,
              Matrix.mul_zero, Matrix.fromCols_mul_fromRows]
  have hL : (Qᵀ * (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm)
      (finProdFinEquiv (i, r)) (finProdFinEquiv (t, c)) =
      (lam i r ^ t.1) * (Qᵀ * Ω) (finProdFinEquiv (i, r)) c := by
    have hmul := congrFun hcol (finProdFinEquiv (i, r))
    rw [Matrix.mulVec_single_one] at hmul
    change (Qᵀ * (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm)
        (finProdFinEquiv (i, r)) (finProdFinEquiv (t, c)) =
      (Qᵀ * (A ^ t.1 * Ω)) (finProdFinEquiv (i, r)) c at hmul
    rw [hmul, hpow, Matrix.diagonal_mul, Equiv.symm_apply_apply]
  rw [hL, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    blockVandermonde_def, hfac, Matrix.of_apply, Matrix.diagonal_pow, Matrix.diagonal_mul,
    Pi.pow_apply]
  exact congrArg (lam i r ^ t.1 * ·)
    (blockSlice_eigenBasisOfBlockPartition_head hmb hdm Q Q_perp Ω i r c).symm

/-- Exact block factorization `Q_perpᵀ * M = blockDiagProd Ω_tail * blockVandermondeRect B_perp`
(up to `finProdFinEquiv.symm`) for
`M = (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm`. -/
theorem transpose_perp_mul_blockKrylovMatrix_submatrix {m b n d : ℕ} (hmb : m * b = n)
    (hdm : d ≤ m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    (Ω : Matrix (Fin n) (Fin b) ℝ)
    (hΩ_tail : ∀ j : Fin (m - d),
      IsUnit (blockSlice (eigenBasisOfBlockPartition hmb hdm Q Q_perp) hmb Ω
        ⟨d + j.1, by omega⟩)) :
    let U := eigenBasisOfBlockPartition hmb hdm Q Q_perp
    let Ω_tail : Fin (m - d) → Matrix (Fin b) (Fin b) ℝ :=
      fun j ↦ blockSlice U hmb Ω ⟨d + j.1, by omega⟩
    let B_perp : Fin (m - d) → Matrix (Fin b) (Fin b) ℝ :=
      fun j ↦ (Ω_tail j)⁻¹ * Matrix.diagonal (lam_perp j) * Ω_tail j
    Q_perpᵀ * (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm =
      (blockDiagProd Ω_tail * blockVandermondeRect B_perp).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  let U := eigenBasisOfBlockPartition hmb hdm Q Q_perp
  let Ω_tail : Fin (m - d) → Matrix (Fin b) (Fin b) ℝ :=
    fun j ↦ blockSlice U hmb Ω ⟨d + j.1, by omega⟩
  let B_perp : Fin (m - d) → Matrix (Fin b) (Fin b) ℝ :=
    fun j ↦ (Ω_tail j)⁻¹ * Matrix.diagonal (lam_perp j) * Ω_tail j
  have hfac := blockDiagProd_mul_blockVandermondeRect
    (r := m - d) (d := d) (b := b) (Ω := Ω_tail) (Λ := fun j ↦ Matrix.diagonal (lam_perp j))
    (B := B_perp) hΩ_tail (fun _ ↦ rfl)
  ext p q
  obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨t, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  have hQpQ : Q_perpᵀ * Q = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQQp
  have hcol : (Q_perpᵀ * (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm) *ᵥ
      Pi.single (finProdFinEquiv (t, c)) (1 : ℝ) =
      (Q_perpᵀ * (A ^ t.1 * Ω)).col c := by
    ext a
    simp [Matrix.mul_apply, Matrix.mulVec_single, blockKrylovMatrix_apply, Matrix.col_apply]
  have hpow : Q_perpᵀ * (A ^ t.1 * Ω) =
      Matrix.diagonal (fun u ↦
        (lam_perp (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) ^ t.1) *
        (Q_perpᵀ * Ω) := by
    rw [spectral_pow_eq hmb hdm hQ hQp hQQp lam lam_perp hA t.1]
    have hQpW : Q_perpᵀ * Matrix.fromCols Q Q_perp = Matrix.fromCols 0 1 := by
      rw [Matrix.mul_fromCols, hQpQ, hQp]
    have hWtΩ : (Matrix.fromCols Q Q_perp)ᵀ * Ω = Matrix.fromRows (Qᵀ * Ω) (Q_perpᵀ * Ω) := by
      rw [Matrix.transpose_fromCols, Matrix.fromRows_mul]
    let D₁ : Matrix (Fin (d * b)) (Fin (d * b)) ℝ :=
      Matrix.diagonal fun p ↦ (lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ t.1
    let D₂ : Matrix (Fin ((m - d) * b)) (Fin ((m - d) * b)) ℝ :=
      Matrix.diagonal fun p ↦
        (lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) ^ t.1
    calc Q_perpᵀ * (Matrix.fromCols Q Q_perp * Matrix.fromBlocks D₁ 0 0 D₂ *
            (Matrix.fromCols Q Q_perp)ᵀ * Ω)
        = (Q_perpᵀ * Matrix.fromCols Q Q_perp) * Matrix.fromBlocks D₁ 0 0 D₂ *
            ((Matrix.fromCols Q Q_perp)ᵀ * Ω) := by simp only [Matrix.mul_assoc]
      _ = D₂ * (Q_perpᵀ * Ω) := by
            rw [hQpW, hWtΩ]
            simp only [Matrix.fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, zero_add,
              add_zero, Matrix.mul_zero, Matrix.fromCols_mul_fromRows]
  have hL : (Q_perpᵀ * (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm)
      (finProdFinEquiv (j, r)) (finProdFinEquiv (t, c)) =
      (lam_perp j r ^ t.1) * (Q_perpᵀ * Ω) (finProdFinEquiv (j, r)) c := by
    have hmul := congrFun hcol (finProdFinEquiv (j, r))
    rw [Matrix.mulVec_single_one] at hmul
    change (Q_perpᵀ * (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm)
        (finProdFinEquiv (j, r)) (finProdFinEquiv (t, c)) =
      (Q_perpᵀ * (A ^ t.1 * Ω)) (finProdFinEquiv (j, r)) c at hmul
    rw [hmul, hpow, Matrix.diagonal_mul, Equiv.symm_apply_apply]
  rw [hL, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    hfac, Matrix.of_apply, Matrix.diagonal_pow, Matrix.diagonal_mul, Pi.pow_apply]
  exact congrArg (lam_perp j r ^ t.1 * ·)
    (blockSlice_eigenBasisOfBlockPartition_tail hmb hdm Q Q_perp Ω j r c).symm

/-- Column reindexing of `blockKrylovMatrix A Ω d` preserves its range
`blockKrylovSubspace A Ω d`. -/
theorem range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace {n b d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ) :
    LinearMap.range ((blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm).toEuclideanLin =
      blockKrylovSubspace A Ω d := by
  change LinearMap.range
      ((blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm).toEuclideanLin =
    LinearMap.range (blockKrylovMatrix A Ω d).toEuclideanLin
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 (fun p ↦ x.ofLp (finProdFinEquiv p)), ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    change (blockKrylovMatrix A Ω d *ᵥ (fun p ↦ x.ofLp (finProdFinEquiv p))) i =
      ((blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm *ᵥ x.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun q ↦ by
      rw [Equiv.apply_symm_apply]).symm
  · rintro _ ⟨y, rfl⟩
    refine ⟨WithLp.toLp 2 (fun q ↦ y.ofLp (finProdFinEquiv.symm q)), ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    change ((blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm *ᵥ
        (fun q ↦ y.ofLp (finProdFinEquiv.symm q))) i = (blockKrylovMatrix A Ω d *ᵥ y.ofLp) i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl

end EigenbasisPartition

/-! ### 3. Main Theorem -/
section MainTheoremSB

private lemma l2OpNorm_submatrix_equiv_le' {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    ‖M.submatrix e₁ e₂‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  let U₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₁.symm
  let U₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e₂.symm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x' ↦ ?_
  have hT : (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap)
      (M.submatrix e₁ e₂)) x' =
      U₁ ((((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap) M)
        (U₂.symm x')) := by
    ext i'
    change (M.submatrix e₁ e₂ *ᵥ x'.ofLp) i' = (M *ᵥ (U₂.symm x').ofLp) (e₁ i')
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e₂ _ _ fun j' ↦ by simp [U₂]
  rw [hT, U₁.norm_map]
  exact ((((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap) M).le_opNorm
    (U₂.symm x')).trans_eq (by rw [U₂.symm.norm_map])

private lemma l2OpNorm_submatrix_equiv' {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (M : Matrix m n ℝ) :
    ‖M.submatrix e₁ e₂‖ = ‖M‖ :=
  le_antisymm (l2OpNorm_submatrix_equiv_le' e₁ e₂ M) <| by
    have hback : (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = M := by ext i j; simp
    simpa only [hback] using l2OpNorm_submatrix_equiv_le' e₁.symm e₂.symm (M.submatrix e₁ e₂)

private lemma matrix_mul_inv_rev' {α : Type*} [Fintype α] [DecidableEq α]
    {X Y : Matrix α α ℝ} (hX : IsUnit X) (hY : IsUnit Y) :
    (X * Y)⁻¹ = Y⁻¹ * X⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y,
      Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY), Matrix.one_mul,
      Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det X).mp hX)]

private lemma sup'_filter_head_eq {m d : ℕ} (hd : 1 ≤ d) (hdm : d < m) (f : Fin m → ℝ) :
    (Finset.univ.filter fun i : Fin m ↦ i.1 < d).sup'
        ⟨⟨0, Nat.lt_trans (Nat.pos_of_ne_zero (by omega)) hdm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩ f =
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun i : Fin d ↦ f (Fin.castLE hdm.le i)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · have hid : i.1 < d := (Finset.mem_filter.mp hi).2
    exact Finset.le_sup' (fun j : Fin d ↦ f (Fin.castLE hdm.le j)) (Finset.mem_univ ⟨i.1, hid⟩)
  · exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)

private lemma sup'_filter_tail_eq {m d : ℕ} (hdm : d < m) (f : Fin m → ℝ) :
    (Finset.univ.filter fun j : Fin m ↦ d ≤ j.1).sup'
        ⟨⟨d, hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ f =
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin (m - d) ↦ f ⟨d + j.1, by omega⟩) := by
  refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · have hdj : d ≤ j.1 := (Finset.mem_filter.mp hj).2
    have heq : (⟨d + (j.1 - d), by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel' hdj)
    simpa [heq] using Finset.le_sup' (fun k : Fin (m - d) ↦ f ⟨d + k.1, by omega⟩)
      (Finset.mem_univ ⟨j.1 - d, by omega⟩)
  · exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)

/-- **Deterministic structural cluster-robustness bound** valid uniformly for
all `1 ≤ d < m`: whenever all `m` eigenbasis slices `blockSlice U hmb Ω i` are invertible and
`IsAllCycleChainWellPosed B Ω_head lam` holds,
`tan ∠(\mathrm{range}(Q), \mathcal{K}_d(A, \Omega)) ≤ c_Ω · G_d`. -/
theorem thm_sb_structural_deterministic {m b n d : ℕ} (hmb : m * b = n) (hb : 1 ≤ b)
    (hd : 1 ≤ d) (hdm : d < m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    {lmin lmax lmin_cl lmax_cl : ℝ}
    (hIcc_perp : ∀ (j : Fin (m - d)) (r : Fin b),
      lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl)
    {Ω : Matrix (Fin n) (Fin b) ℝ}
    (hΩ_unit : ∀ i : Fin m,
      IsUnit (blockSlice (eigenBasisOfBlockPartition hmb hdm.le Q Q_perp) hmb Ω i))
    (hwp : let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
      let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i)
      let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
      IsAllCycleChainWellPosed B Ω_head lam) :
    let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
    let B : Fin d → Matrix (Fin b) (Fin b) ℝ := fun i ↦
      (blockSlice U hmb Ω (Fin.castLE hdm.le i))⁻¹ * Matrix.diagonal (lam i) *
        blockSlice U hmb Ω (Fin.castLE hdm.le i)
    Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω d)) ≤
      blockConditionFactor U hmb d Ω * clusterPolyGrowth B lmin lmax lmin_cl lmax_cl := by
  let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
  let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ :=
    fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i)
  let Ω_tail : Fin (m - d) → Matrix (Fin b) (Fin b) ℝ :=
    fun j ↦ blockSlice U hmb Ω ⟨d + j.1, by omega⟩
  let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
    fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
  let B_perp : Fin (m - d) → Matrix (Fin b) (Fin b) ℝ :=
    fun j ↦ (Ω_tail j)⁻¹ * Matrix.diagonal (lam_perp j) * Ω_tail j
  have hΩ_h : ∀ i : Fin d, IsUnit (Ω_head i) := fun i ↦ hΩ_unit (Fin.castLE hdm.le i)
  have hΩ_t : ∀ j : Fin (m - d), IsUnit (Ω_tail j) := fun j ↦ hΩ_unit ⟨d + j.1, by omega⟩
  have hD : IsUnit (blockDiagProd Ω_head) := (isUnit_blockDiagProd_iff Ω_head).mpr hΩ_h
  have hV : IsUnit (blockVandermonde B) :=
    isUnit_blockVandermonde_of_allCycleChainWellPosed (fun _ ↦ rfl) hwp
  let M : Matrix (Fin n) (Fin (d * b)) ℝ :=
    (blockKrylovMatrix A Ω d).submatrix id finProdFinEquiv.symm
  have hQM : Qᵀ * M = (blockDiagProd Ω_head * blockVandermonde B).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm :=
    transpose_mul_blockKrylovMatrix_submatrix hmb hdm.le hQ hQp hQQp hA Ω hΩ_h
  have hQpM : Q_perpᵀ * M = (blockDiagProd Ω_tail * blockVandermondeRect (d := d) B_perp).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm :=
    transpose_perp_mul_blockKrylovMatrix_submatrix hmb hdm.le hQ hQp hQQp hA Ω hΩ_t
  have hQM_unit : IsUnit (Qᵀ * M) := by
    rw [hQM, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hD.mul hV)
  have hrs : d * b + (m - d) * b = n := by rw [← Nat.add_mul, Nat.add_sub_cancel' hdm.le, hmb]
  have htan : Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω d)) = ‖(Q_perpᵀ * M) * (Qᵀ * M)⁻¹‖ := by
    have h0 := (tan_maxPrincipalAngle_range_fromCols_inv hrs Q Q_perp hQ hQp hQQp M hQM_unit).2
    rw [← h0]
    congr 2
    exact (range_blockKrylovMatrix_submatrix_eq_blockKrylovSubspace A Ω).symm
  have hprod_eq : (Q_perpᵀ * M) * (Qᵀ * M)⁻¹ =
      (blockDiagProd Ω_tail * (blockVandermondeRect (d := d) B_perp * (blockVandermonde B)⁻¹) *
        (blockDiagProd Ω_head)⁻¹).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    rw [hQpM, hQM, Matrix.inv_submatrix_equiv, matrix_mul_inv_rev' hD hV,
      Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_assoc]
  have hnorm_tan : Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω d)) ≤
      ‖blockDiagProd Ω_tail‖ * ‖(blockDiagProd Ω_head)⁻¹‖ *
        ‖blockVandermondeRect (d := d) B_perp * (blockVandermonde B)⁻¹‖ := by
    rw [htan, hprod_eq, l2OpNorm_submatrix_equiv']
    calc ‖blockDiagProd Ω_tail *
            (blockVandermondeRect (d := d) B_perp * (blockVandermonde B)⁻¹) *
            (blockDiagProd Ω_head)⁻¹‖
        ≤ ‖blockDiagProd Ω_tail *
            (blockVandermondeRect (d := d) B_perp * (blockVandermonde B)⁻¹)‖ *
            ‖(blockDiagProd Ω_head)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖blockDiagProd Ω_tail‖ *
            ‖blockVandermondeRect (d := d) B_perp * (blockVandermonde B)⁻¹‖) *
            ‖(blockDiagProd Ω_head)⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖blockDiagProd Ω_tail‖ * ‖(blockDiagProd Ω_head)⁻¹‖ *
            ‖blockVandermondeRect (d := d) B_perp * (blockVandermonde B)⁻¹‖ := by ring
  have hmd1 : 1 ≤ m - d := by omega
  let s1 : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i : Fin d ↦ ‖(Ω_head i)⁻¹‖
  let s2 : ℝ := Finset.univ.sup' ⟨⟨0, hmd1⟩, Finset.mem_univ _⟩ fun j : Fin (m - d) ↦ ‖Ω_tail j‖
  let s3 : ℝ := Finset.univ.sup' ⟨⟨0, hmd1⟩, Finset.mem_univ _⟩
    fun j : Fin (m - d) ↦ ‖Ω_tail j‖ * ‖(Ω_tail j)⁻¹‖
  have hDinv_le : ‖(blockDiagProd Ω_head)⁻¹‖ ≤ s1 := by
    rw [inv_blockDiagProd hΩ_h]
    exact l2OpNorm_blockDiagProd_le hd (fun i ↦ (Ω_head i)⁻¹)
  have hDt_le : ‖blockDiagProd Ω_tail‖ ≤ s2 := l2OpNorm_blockDiagProd_le hmd1 Ω_tail
  let G : ℝ := clusterPolyGrowth B lmin lmax lmin_cl lmax_cl
  have hG0 : 0 ≤ G := clusterPolyGrowth_nonneg B lmin lmax lmin_cl lmax_cl
  have hs3_0 : 0 ≤ s3 := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (Finset.le_sup' (fun j : Fin (m - d) ↦ ‖Ω_tail j‖ * ‖(Ω_tail j)⁻¹‖)
      (Finset.mem_univ ⟨0, hmd1⟩))
  let K : ℝ := Real.sqrt b * s3 * Real.sqrt d * G
  have hK0 : 0 ≤ K := by positivity
  have hVan_le :
      ‖blockVandermondeRect (d := d) B_perp * (blockVandermonde B)⁻¹‖ ≤
        Real.sqrt ((m - d : ℕ) : ℝ) * K := by
    refine l2OpNorm_blockVandermondeRect_mul_inv_le_sqrt_mul hmd1 hb hV B_perp hK0 fun Φ j ↦ ?_
    have hstep := norm_leftEval_le_sup' hb Φ (hΩ_t j) (rfl : B_perp j = _)
    have hcond_j : ‖(Ω_tail j)⁻¹‖ * ‖Ω_tail j‖ ≤ s3 := by
      rw [mul_comm]
      exact Finset.le_sup' (fun k : Fin (m - d) ↦ ‖Ω_tail k‖ * ‖(Ω_tail k)⁻¹‖) (Finset.mem_univ j)
    have hsup_r : Finset.univ.sup' ⟨⟨0, hb⟩, Finset.mem_univ _⟩
        (fun r : Fin b ↦ ‖scalarEval Φ (lam_perp j r)‖) ≤
        Real.sqrt d * G * ‖blockStack fun k ↦ leftEval Φ (B k)‖ := by
      refine Finset.sup'_le _ _ fun r _ ↦ ?_
      have hint := thm_interpolation_norm_le hd (fun _ ↦ rfl) hwp Φ (lam_perp j r)
      have hfp : Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
          (fun k : Fin d ↦ ‖scalarEval (fundamentalPoly B k) (lam_perp j r)‖) ≤ G :=
        Finset.sup'_le _ _ fun k _ ↦
          l2OpNorm_scalarEval_fundamentalPoly_le_clusterPolyGrowth B k (hIcc_perp j r)
      calc ‖scalarEval Φ (lam_perp j r)‖
          ≤ Real.sqrt d * ‖blockStack fun k ↦ leftEval Φ (B k)‖ * G := by
            refine hint.trans (mul_le_mul_of_nonneg_left hfp ?_)
            exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        _ = Real.sqrt d * G * ‖blockStack fun k ↦ leftEval Φ (B k)‖ := by ring
    calc ‖leftEval Φ (B_perp j)‖
        ≤ Real.sqrt b * (‖(Ω_tail j)⁻¹‖ * ‖Ω_tail j‖) *
            Finset.univ.sup' ⟨⟨0, hb⟩, Finset.mem_univ _⟩
              (fun r : Fin b ↦ ‖scalarEval Φ (lam_perp j r)‖) := by
          simpa only [mul_assoc] using hstep
      _ ≤ Real.sqrt b * s3 * (Real.sqrt d * G * ‖blockStack fun k ↦ leftEval Φ (B k)‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcond_j (Real.sqrt_nonneg _)) hsup_r
            ((norm_nonneg _).trans (Finset.le_sup' (fun r : Fin b ↦ ‖scalarEval Φ (lam_perp j r)‖)
              (Finset.mem_univ ⟨0, hb⟩))) (by positivity)
      _ = K * ‖blockStack fun k ↦ leftEval Φ (B k)‖ := by dsimp only [K]; ring
  have hs1_0 : 0 ≤ s1 := (norm_nonneg _).trans
    (Finset.le_sup' (fun i : Fin d ↦ ‖(Ω_head i)⁻¹‖) (Finset.mem_univ ⟨0, hd⟩))
  have hs2_0 : 0 ≤ s2 := (norm_nonneg _).trans
    (Finset.le_sup' (fun j : Fin (m - d) ↦ ‖Ω_tail j‖) (Finset.mem_univ ⟨0, hmd1⟩))
  have hsqrt_eq : Real.sqrt ((d : ℝ) * n - b * d ^ 2) =
      Real.sqrt ((m - d : ℕ) : ℝ) * Real.sqrt b * Real.sqrt d := by
    have hdn : (d : ℝ) * n - b * d ^ 2 = ((m - d : ℕ) : ℝ) * b * d := by
      have hn : (n : ℝ) = m * b := by exact_mod_cast hmb.symm
      rw [hn, Nat.cast_sub hdm.le]
      ring
    rw [hdn, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg _)]
  have hc_eq : blockConditionFactor U hmb d Ω =
      Real.sqrt ((m - d : ℕ) : ℝ) * Real.sqrt b * Real.sqrt d * s1 * s2 * s3 := by
    rw [blockConditionFactor_eq_sup' hd hdm U hmb Ω, hsqrt_eq, sup'_filter_head_eq hd hdm,
      sup'_filter_tail_eq hdm, sup'_filter_tail_eq hdm]
  calc Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
          (blockKrylovSubspace A Ω d))
      ≤ ‖blockDiagProd Ω_tail‖ * ‖(blockDiagProd Ω_head)⁻¹‖ *
          ‖blockVandermondeRect B_perp * (blockVandermonde B)⁻¹‖ := hnorm_tan
    _ ≤ s2 * s1 * (Real.sqrt ((m - d : ℕ) : ℝ) * K) := by
        refine mul_le_mul (mul_le_mul hDt_le hDinv_le (norm_nonneg _) hs2_0) hVan_le
          (norm_nonneg _) (mul_nonneg hs2_0 hs1_0)
    _ = blockConditionFactor U hmb d Ω * G := by rw [hc_eq]; dsimp only [K]; ring

private lemma ae_isAllCycleChainWellPosed_head_blockSlice {m b n d : ℕ} (hmb : m * b = n)
    (hdm : d < m) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {lam : Fin d → Fin b → ℝ}
    (hlam_disj : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω ∂(stdGaussianMatrix n b),
      let Ω_head : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i)
      let B : Fin d → Matrix (Fin b) (Fin b) ℝ :=
        fun i ↦ (Ω_head i)⁻¹ * Matrix.diagonal (lam i) * Ω_head i
      IsAllCycleChainWellPosed B Ω_head lam := by
  have hmp_head : MeasurePreserving
      (fun Ω : Matrix (Fin n) (Fin b) ℝ ↦
        fun i : Fin d ↦ blockSlice U hmb Ω (Fin.castLE hdm.le i))
      (stdGaussianMatrix n b) (Measure.pi fun _ : Fin d ↦ stdGaussianMatrix b b) :=
    (TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin m ↦ stdGaussianMatrix b b) (Fin.castLEEmb hdm.le)).comp
      (measurePreserving_blockSlice_stdGaussianMatrix hmb hU)
  exact hmp_head.quasiMeasurePreserving.ae <|
    (ae_isAllCycleChainWellPosed_and_isUnit_blockVandermonde_pi_stdGaussianMatrix hlam_disj).mono
      fun _ h ↦ h.1

/-- **Almost-sure structural bound (`\label{thm:sb}`, Eq. `\eqref{eq:mainsb}`)**: under
`stdGaussianMatrix n b`, `tan ∠(\mathrm{range}(Q), \mathcal{K}_d(A, \Omega)) ≤ c_Ω · G_d`
holds with probability one whenever the cluster block spectra are pairwise disjoint. -/
theorem thm_sb_ae_structural {m b n d : ℕ} (hmb : m * b = n) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hdm : d < m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    {lmin lmax lmin_cl lmax_cl : ℝ}
    (hIcc_perp : ∀ (j : Fin (m - d)) (r : Fin b),
      lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl)
    (hlam_disj : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    ∀ᵐ Ω ∂(stdGaussianMatrix n b),
      let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
      let B : Fin d → Matrix (Fin b) (Fin b) ℝ := fun i ↦
        (blockSlice U hmb Ω (Fin.castLE hdm.le i))⁻¹ * Matrix.diagonal (lam i) *
          blockSlice U hmb Ω (Fin.castLE hdm.le i)
      Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω d)) ≤
        blockConditionFactor U hmb d Ω * clusterPolyGrowth B lmin lmax lmin_cl lmax_cl := by
  let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
  have hU : Uᵀ * U = 1 := transpose_mul_eigenBasisOfBlockPartition hmb hdm.le hQ hQp hQQp
  filter_upwards [ae_isUnit_blockSlice_stdGaussianMatrix hmb hU,
    ae_isAllCycleChainWellPosed_head_blockSlice hmb hdm hU hlam_disj] with Ω hunit hwp
  exact thm_sb_structural_deterministic hmb hb hd hdm hQ hQp hQQp hA hIcc_perp hunit hwp

/-- **Full probabilistic Theorem 3**: combines the almost-sure structural
bound, cluster-interval consistency `lmin_cl ≤ lmax_cl`, the repaired `4 * δ` tail bound on
`c_Ω^2`, and the `≥ 1 - 4 * δ` combined good-event probability bound under `stdGaussianMatrix n b`.
-/
theorem thm_sb_tail_bound {m b n d : ℕ} (hmb : m * b = n) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hdm : d < m)
    {Q : Matrix (Fin n) (Fin (d * b)) ℝ} {Q_perp : Matrix (Fin n) (Fin ((m - d) * b)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {lam : Fin d → Fin b → ℝ} {lam_perp : Fin (m - d) → Fin b → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks
        (Matrix.diagonal fun p ↦ lam (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) 0 0
        (Matrix.diagonal fun p ↦
          lam_perp (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    {lmin lmax lmin_cl lmax_cl : ℝ}
    (hIcc_cl : ∀ (i : Fin d) (r : Fin b), lam i r ∈ Set.Icc lmin_cl lmax_cl)
    (hIcc_perp : ∀ (j : Fin (m - d)) (r : Fin b),
      lam_perp j r ∈ Set.Icc lmin lmax \ Set.Icc lmin_cl lmax_cl)
    (hlam_disj : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s)
    {δ : ℝ} (hδ : 0 < δ) :
    let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
    let B : Matrix (Fin n) (Fin b) ℝ → Fin d → Matrix (Fin b) (Fin b) ℝ := fun Ω i ↦
      (blockSlice U hmb Ω (Fin.castLE hdm.le i))⁻¹ * Matrix.diagonal (lam i) *
        blockSlice U hmb Ω (Fin.castLE hdm.le i)
    let bound : ℝ := ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 *
      (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ))) ^ 4
    lmin_cl ≤ lmax_cl ∧
    (∀ᵐ Ω ∂(stdGaussianMatrix n b),
      Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω d)) ≤
        blockConditionFactor U hmb d Ω * clusterPolyGrowth (B Ω) lmin lmax lmin_cl lmax_cl) ∧
    (stdGaussianMatrix n b).real
      {Ω : Matrix (Fin n) (Fin b) ℝ | bound < blockConditionFactor U hmb d Ω ^ 2} ≤ 4 * δ ∧
    1 - 4 * δ ≤ (stdGaussianMatrix n b).real
      {Ω : Matrix (Fin n) (Fin b) ℝ |
        Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
          (blockKrylovSubspace A Ω d)) ≤
          blockConditionFactor U hmb d Ω * clusterPolyGrowth (B Ω) lmin lmax lmin_cl lmax_cl ∧
        blockConditionFactor U hmb d Ω ^ 2 ≤ bound} := by
  let U := eigenBasisOfBlockPartition hmb hdm.le Q Q_perp
  have hU : Uᵀ * U = 1 := transpose_mul_eigenBasisOfBlockPartition hmb hdm.le hQ hQp hQQp
  have hl_cl : lmin_cl ≤ lmax_cl :=
    (hIcc_cl ⟨0, hd⟩ ⟨0, hb⟩).1.trans (hIcc_cl ⟨0, hd⟩ ⟨0, hb⟩).2
  have hae := thm_sb_ae_structural hmb hb hd hdm hQ hQp hQQp hA hIcc_perp hlam_disj
  have htail := measureReal_blockConditionFactor_sq_gt_le hb hd hdm hmb hU hδ
  refine ⟨hl_cl, hae, htail, ?_⟩
  let B : Matrix (Fin n) (Fin b) ℝ → Fin d → Matrix (Fin b) (Fin b) ℝ := fun Ω i ↦
    (blockSlice U hmb Ω (Fin.castLE hdm.le i))⁻¹ * Matrix.diagonal (lam i) *
      blockSlice U hmb Ω (Fin.castLE hdm.le i)
  let bound : ℝ := ((d : ℝ) * n - b * d ^ 2) ^ 3 / δ ^ 4 *
    (2 * Real.sqrt b + Real.sqrt (2 * Real.log (2 * ((m : ℝ) - d) / δ))) ^ 4
  let Good : Set (Matrix (Fin n) (Fin b) ℝ) :=
    {Ω | Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (blockKrylovSubspace A Ω d)) ≤
        blockConditionFactor U hmb d Ω * clusterPolyGrowth (B Ω) lmin lmax lmin_cl lmax_cl ∧
      blockConditionFactor U hmb d Ω ^ 2 ≤ bound}
  let Bad₁ : Set (Matrix (Fin n) (Fin b) ℝ) :=
    {Ω | ¬ (Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
      (blockKrylovSubspace A Ω d)) ≤
      blockConditionFactor U hmb d Ω * clusterPolyGrowth (B Ω) lmin lmax lmin_cl lmax_cl)}
  let Bad₂ : Set (Matrix (Fin n) (Fin b) ℝ) :=
    {Ω | bound < blockConditionFactor U hmb d Ω ^ 2}
  have hcompl_sub : Goodᶜ ⊆ Bad₁ ∪ Bad₂ := fun Ω hΩ ↦ by
    by_contra hnot
    simp only [Set.mem_union, Bad₁, Bad₂, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hnot
    exact hΩ hnot
  have hBad₁_zero : (stdGaussianMatrix n b).real Bad₁ = 0 := by
    rw [Measure.real, ae_iff.mp hae, ENNReal.toReal_zero]
  have hcompl_le : (stdGaussianMatrix n b).real Goodᶜ ≤ 4 * δ :=
    (measureReal_mono hcompl_sub).trans
      ((measureReal_union_le Bad₁ Bad₂).trans (by linarith))
  have huniv_le : (1 : ℝ) ≤ (stdGaussianMatrix n b).real Good +
      (stdGaussianMatrix n b).real Goodᶜ := by
    have h1 : (stdGaussianMatrix n b).real Set.univ = 1 := by simp [Measure.real]
    rw [← h1, ← Set.union_compl_self Good]
    exact measureReal_union_le Good Goodᶜ
  linarith

end MainTheoremSB

end Papers.arxiv_2507_10144
