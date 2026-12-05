module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10688.AnalyticDecomp
public import Papers.arxiv_2509_10688.SingularAngles

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rank-One SVD Phase Alignment, Remark 3.4 Counterexamples, and Non-Vacuity Witness

This module completes the Section 3 formalization of Xiao Shan Chen and Hongguo Xu
(`arXiv:2509.10688`) under standard Lean axioms:

- **Remark 3.2 (`\label{lem321}`) full rank-one specialization**:
  - `Papers.«arxiv-2509.10688».svd_rank_one_blocks_combined_bound` and
    `Papers.«arxiv-2509.10688».svd_rank_one_blocks_combined_bound_square`: combining constant
    diagonal unitary phase alignment `P` (aligning every `1 × 1` block at `t = 0` to be real
    nonnegative) with both the blockwise and global unitary combined bounds.
- **Remark 3.4 and Theorem 3.2 proof-step counterexamples**:
  - `Papers.«arxiv-2509.10688».remark34_counterexample`: genuine `3 × 2` rectangular block-SVD
    counterexamples for both branches (`rhoBlock S 0 0 / 2` and `sigmaBlockMin S 0 0`) with
    `opNorm ΔB = min (rhoBlock S 0 0 / 2) (sigmaBlockMin S 0 0) = 1 > 0` where
    `rhoHatBlockMin S 0 = 0` (disproving sufficiency of the non-strict `≤` condition in Remark 3.4
    of `arXiv:2509.10688`).
  - `Papers.«arxiv-2509.10688».theorem32_square_gap_eq_counterexample`: genuine `2 × 2` square
    witness satisfying every assumption of Theorem 3.2 where `rhoHatBlockMin S 0 ≠ rhoBlockMin S 0`
    (documenting why the prose claim `\hat{ρ}_{1,min} = ρ_{1,min}` on line 1209 is unnecessary and
    in general false).
- **Intended-domain non-vacuity witness**:
  - `Papers.«arxiv-2509.10688».exists_svd_3x2_block_witness`: explicit non-degenerate `3 × 2`
    rectangular two-block perturbation witness certifying joint satisfiability of all hypotheses of
    the global and local single-block singular-value perturbation theorems.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 3 lines 1028–1084, 1209.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

namespace Papers.arxiv_2509_10688

/-! ### 1. Singular-Value Helpers for `1 × 1` Matrices and Rank-One Specialization -/

private theorem spectrum_real_fin_one_diag (r : ℝ) (x : ℝ) :
    x ∈ spectrum ℝ (Matrix.diagonal fun _ : Fin 1 ↦ (r : ℂ)) ↔ x = r := by
  rw [spectrum.mem_iff]
  have hdiag : algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) x -
      Matrix.diagonal (fun _ : Fin 1 ↦ (r : ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ ((x - r : ℝ) : ℂ)) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one,
      RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_apply, smul_eq_mul]
    simp
  rw [hdiag]
  constructor
  · intro hnot
    by_contra hne
    have hc : ((x : ℂ) - (r : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    refine hnot ⟨⟨Matrix.diagonal (fun _ : Fin 1 ↦ ((x - r : ℝ) : ℂ)),
        Matrix.diagonal (fun _ : Fin 1 ↦ (((x : ℂ) - (r : ℂ)))⁻¹), ?_, ?_⟩, rfl⟩
    · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.diagonal_apply_eq, Complex.ofReal_sub, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ hc
    · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.diagonal_apply_eq, Complex.ofReal_sub, Matrix.one_apply_eq]
      exact inv_mul_cancel₀ hc
  · intro hx ⟨u, hu⟩
    have h0 : Matrix.diagonal (fun _ : Fin 1 ↦ ((x - r : ℝ) : ℂ)) = 0 := by
      ext i j; simp [hx]
    have hu0 : (u : Matrix (Fin 1) (Fin 1) ℂ) = 0 := hu.trans h0
    have h1 := congrFun (congrFun u.mul_inv 0) 0
    simp [hu0] at h1

private theorem singValSet_fin_one (M : Matrix (Fin 1) (Fin 1) ℂ) :
    singValSet M = {‖M 0 0‖} := by
  ext σ
  rw [mem_singValSet_iff_sq_mem_spectrum_real]
  have hgram : Mᴴ * M = Matrix.diagonal (fun _ : Fin 1 ↦ ((‖M 0 0‖ ^ 2 : ℝ) : ℂ)) := by
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, RCLike.star_def, Matrix.diagonal_apply_eq]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hgram, spectrum_real_fin_one_diag, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hσ, hsq⟩
    exact (sq_eq_sq₀ hσ (norm_nonneg _)).mp hsq
  · rintro rfl
    exact ⟨norm_nonneg _, rfl⟩

private theorem sigmaBlockMin_fin_one {k : ℕ}
    (S : ∀ _ : Fin k, ℝ → Matrix (Fin 1) (Fin 1) ℂ) (j : Fin k) (t : ℝ) :
    sigmaBlockMin S j t = ‖S j t 0 0‖ := by
  rw [sigmaBlockMin_def, singValSet_fin_one, csInf_singleton]

private theorem singGap_fin_one (M₁ M₂ : Matrix (Fin 1) (Fin 1) ℂ) :
    singGap M₁ M₂ = |‖M₁ 0 0‖ - ‖M₂ 0 0‖| := by
  rw [singGap_def, singValSet_fin_one, singValSet_fin_one]
  have hset : { d : ℝ | ∃ s₁ ∈ ({‖M₁ 0 0‖} : Set ℝ), ∃ s₂ ∈ ({‖M₂ 0 0‖} : Set ℝ),
      d = |s₁ - s₂| } = {|‖M₁ 0 0‖ - ‖M₂ 0 0‖|} := by
    ext d; simp
  rw [hset, csInf_singleton]

private theorem rhoBlock_fin2_one (S : ∀ _ : Fin 2, ℝ → Matrix (Fin 1) (Fin 1) ℂ) (t : ℝ) :
    rhoBlock S 0 t = |‖S 0 t 0 0‖ - ‖S 1 t 0 0‖| := by
  have hset : { d : ℝ | ∃ i : Fin 2, i ≠ 0 ∧ d = singGap (S 0 t) (S i t) } =
      {singGap (S 0 t) (S 1 t)} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i
      · exact False.elim (hi rfl)
      · rfl
    · rintro rfl; exact ⟨1, one_ne_zero, rfl⟩
  rw [rhoBlock_def, hset, csInf_singleton, singGap_fin_one]

private theorem diag_unitary_entry_norm {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP_unit : P ∈ Matrix.unitaryGroup (Fin N) ℂ) (hP_diag : P.IsDiag) (i : Fin N) :
    ‖P i i‖ = 1 := by
  have hPP : P * Pᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hP_unit
  have hii := congrFun (congrFun hPP i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at hii
  · simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hii
    have hre := congrArg Complex.re hii
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at hre
    nlinarith [norm_nonneg (P i i)]
  · intro b _ hbi
    rw [hP_diag hbi.symm, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- **Remark 3.2 (`\label{lem321}`) rectangular specialization**: for `1 × 1` blocks
(`r = fun _ : Fin n ↦ 1`), there exists a constant diagonal unitary matrix `P` aligning every
`S' j 0 0 0` to be real nonnegative while preserving all singular-value gaps, so both the
blockwise and global unitary combined bounds hold for `(W, fun t ↦ V t * P, S')` and equally
for `(W, V)`. -/
theorem svd_rank_one_blocks_combined_bound {m n : ℕ} (hle : (∑ _ : Fin n, 1) ≤ m)
    {B ΔB : Matrix (Fin m) (Fin (∑ _ : Fin n, 1)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ}
    {S : ∀ _ : Fin n, ℝ → Matrix (Fin 1) (Fin 1) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0)
    (hW_null_gauge :
      ∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    ∃ (P : Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ)
      (S' : ∀ _ : Fin n, ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      P ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ ∧ P.IsDiag ∧
      (∀ j : Fin n, IsEntrywiseAnalytic (S' j)) ∧
      (∀ j : Fin n, (S' j 0 0 0).im = 0 ∧ 0 ≤ (S' j 0 0 0).re) ∧
      (∀ t : ℝ, B + (t : ℂ) • ΔB =
        W t * tallBlockDiagPad hle (fun j ↦ S' j t) * (V t * P)ᴴ) ∧
      (frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
        (∑ j : Fin n, (rhoHatBlockMin S j ^ 2 / 2) *
          frobNorm (tallSlice hle (W 1) j - tallSlice hle (W 0) j) ^ 2) +
        (sigmaGlobalMin S ^ 2 / 2) *
          frobNorm (tallNullSlice hle (W 1) - tallNullSlice hle (W 0)) ^ 2 +
        (∑ j : Fin n, (rhoBlockMin S j ^ 2 / 2) *
          frobNorm (colSlice (V 1 * P) j - colSlice (V 0 * P) j) ^ 2) ≤ frobNorm ΔB ^ 2) ∧
      (frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
        (rhoHatGlobalMin S ^ 2 / 2) * frobNorm (W 1 - W 0) ^ 2 +
        (rhoGlobalMin S ^ 2 / 2) * frobNorm (V 1 * P - V 0 * P) ^ 2 ≤ frobNorm ΔB ^ 2) := by
  obtain ⟨P, S', hP_u, hP_d, hS'_ana, hS'_eq, hS'_nn, hVP_u, hVP_ana, hdecomp', hVP_g⟩ :=
    exists_diag_unitary_phase_align hle hV_ana hS_ana hV_unit hdecomp hV_gauge
  have hnorm_eq : ∀ (j : Fin n) (t : ℝ), ‖S' j t 0 0‖ = ‖S j t 0 0‖ := fun j t ↦ by
    rw [hS'_eq j t, norm_mul, diag_unitary_entry_norm hP_u hP_d, mul_one]
  have hsv_eq : ∀ (j : Fin n) (t : ℝ), singValSet (S' j t) = singValSet (S j t) := fun j t ↦ by
    rw [singValSet_fin_one, singValSet_fin_one, hnorm_eq]
  have hsg_eq : ∀ (i j : Fin n) (t : ℝ), singGap (S' i t) (S' j t) = singGap (S i t) (S j t) :=
    fun i j t ↦ by rw [singGap_fin_one, singGap_fin_one, hnorm_eq i t, hnorm_eq j t]
  have hσ_eq : ∀ (j : Fin n) (t : ℝ), sigmaBlockMin S' j t = sigmaBlockMin S j t := fun j t ↦ by
    rw [sigmaBlockMin_def, sigmaBlockMin_def, hsv_eq]
  have hρ_eq : ∀ (j : Fin n) (t : ℝ), rhoBlock S' j t = rhoBlock S j t := fun j t ↦ by
    simp only [rhoBlock_def, hsg_eq]
  have hρhat_eq : ∀ (j : Fin n) (t : ℝ), rhoHatBlock S' j t = rhoHatBlock S j t := fun j t ↦ by
    rw [rhoHatBlock_def, rhoHatBlock_def, hρ_eq, hσ_eq]
  have hσm_eq : ∀ t : ℝ, sigmaMinAt S' t = sigmaMinAt S t := fun t ↦ by
    simp only [sigmaMinAt_def, hσ_eq]
  have hρm_eq : ∀ j : Fin n, rhoBlockMin S' j = rhoBlockMin S j := fun j ↦ by
    simp only [rhoBlockMin_def, hρ_eq]
  have hρhm_eq : ∀ j : Fin n, rhoHatBlockMin S' j = rhoHatBlockMin S j := fun j ↦ by
    simp only [rhoHatBlockMin_def, hρhat_eq]
  have hρm_fun : rhoBlockMin S' = rhoBlockMin S := funext hρm_eq
  have hρhm_fun : rhoHatBlockMin S' = rhoHatBlockMin S := funext hρhm_eq
  have hσg_eq : sigmaGlobalMin S' = sigmaGlobalMin S := by simp only [sigmaGlobalMin_def, hσm_eq]
  have hρg_eq : rhoGlobalMin S' = rhoGlobalMin S := by
    rw [rhoGlobalMin_def, rhoGlobalMin_def, hρm_fun]
  have hρhg_eq : rhoHatGlobalMin S' = rhoHatGlobalMin S := by
    rw [rhoHatGlobalMin_def, rhoHatGlobalMin_def, hσg_eq, hρhm_fun]
  have hb1 := svd_combined_bound (fun _ ↦ zero_lt_one) hle hW_ana hVP_ana hS'_ana hW_unit
    hVP_u hdecomp' hW_gauge hW_null_gauge hVP_g
  have hb2 := svd_combined_bound_global (fun _ ↦ zero_lt_one) hle hW_ana hVP_ana hS'_ana
    hW_unit hVP_u hdecomp' hW_gauge hW_null_gauge hVP_g
  simp only [hρhm_eq, hσg_eq, hρm_eq, hρhg_eq, hρg_eq] at hb1 hb2
  exact ⟨P, S', hP_u, hP_d, hS'_ana, hS'_nn, hdecomp', hb1, hb2⟩

/-- **Remark 3.2 (`\label{lem321}`) square specialization**: when `∑ _ : Fin n, 1 = m` and
`r = fun _ : Fin n ↦ 1`, phase alignment yields `P` and `S'` satisfying both the blockwise
and global square combined perturbation bounds with identical `rhoBlockMin` and `rhoGlobalMin`. -/
theorem svd_rank_one_blocks_combined_bound_square {m n : ℕ} (hm : (∑ _ : Fin n, 1) = m)
    {B ΔB : Matrix (Fin m) (Fin (∑ _ : Fin n, 1)) ℂ}
    {W : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {V : ℝ → Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ}
    {S : ∀ _ : Fin n, ℝ → Matrix (Fin 1) (Fin 1) ℂ}
    (hW_ana : IsEntrywiseAnalytic W) (hV_ana : IsEntrywiseAnalytic V)
    (hS_ana : ∀ j, IsEntrywiseAnalytic (S j))
    (hW_unit : ∀ t, W t ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV_unit : ∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ)
    (hdecomp : ∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ)
    (hW_gauge :
      ∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0)
    (hV_gauge : ∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) :
    ∃ (P : Matrix (Fin (∑ _ : Fin n, 1)) (Fin (∑ _ : Fin n, 1)) ℂ)
      (S' : ∀ _ : Fin n, ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      P ∈ Matrix.unitaryGroup (Fin (∑ _ : Fin n, 1)) ℂ ∧ P.IsDiag ∧
      (∀ j : Fin n, IsEntrywiseAnalytic (S' j)) ∧
      (∀ j : Fin n, (S' j 0 0 0).im = 0 ∧ 0 ≤ (S' j 0 0 0).re) ∧
      (∀ t : ℝ, B + (t : ℂ) • ΔB =
        W t * tallBlockDiagPad hm.le (fun j ↦ S' j t) * (V t * P)ᴴ) ∧
      (frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
        ∑ j : Fin n, (rhoBlockMin S j ^ 2 / 2) *
          (frobNorm (tallSlice hm.le (W 1) j - tallSlice hm.le (W 0) j) ^ 2 +
            frobNorm (colSlice (V 1 * P) j - colSlice (V 0 * P) j) ^ 2) ≤ frobNorm ΔB ^ 2) ∧
      (frobNorm (singDown (B + ΔB) - singDown B) ^ 2 +
        (rhoGlobalMin S ^ 2 / 2) * (frobNorm (W 1 - W 0) ^ 2 +
          frobNorm (V 1 * P - V 0 * P) ^ 2) ≤ frobNorm ΔB ^ 2) := by
  obtain ⟨P, S', hP_u, hP_d, hS'_ana, hS'_eq, hS'_nn, hVP_u, hVP_ana, hdecomp', hVP_g⟩ :=
    exists_diag_unitary_phase_align hm.le hV_ana hS_ana hV_unit hdecomp hV_gauge
  have hnorm_eq : ∀ (j : Fin n) (t : ℝ), ‖S' j t 0 0‖ = ‖S j t 0 0‖ := fun j t ↦ by
    rw [hS'_eq j t, norm_mul, diag_unitary_entry_norm hP_u hP_d, mul_one]
  have hsg_eq : ∀ (i j : Fin n) (t : ℝ), singGap (S' i t) (S' j t) = singGap (S i t) (S j t) :=
    fun i j t ↦ by rw [singGap_fin_one, singGap_fin_one, hnorm_eq i t, hnorm_eq j t]
  have hρ_eq : ∀ (j : Fin n) (t : ℝ), rhoBlock S' j t = rhoBlock S j t := fun j t ↦ by
    simp only [rhoBlock_def, hsg_eq]
  have hρm_eq : ∀ j : Fin n, rhoBlockMin S' j = rhoBlockMin S j := fun j ↦ by
    simp only [rhoBlockMin_def, hρ_eq]
  have hρm_fun : rhoBlockMin S' = rhoBlockMin S := funext hρm_eq
  have hρg_eq : rhoGlobalMin S' = rhoGlobalMin S := by
    rw [rhoGlobalMin_def, rhoGlobalMin_def, hρm_fun]
  have hb1 := svd_combined_bound_square (fun _ ↦ zero_lt_one) hm hW_ana hVP_ana hS'_ana hW_unit
    hVP_u hdecomp' hW_gauge hVP_g
  have hb2 := svd_combined_bound_global_square (fun _ ↦ zero_lt_one) hm hW_ana hVP_ana hS'_ana
    hW_unit hVP_u hdecomp' hW_gauge hVP_g
  simp only [hρm_eq, hρg_eq] at hb1 hb2
  exact ⟨P, S', hP_u, hP_d, hS'_ana, hS'_nn, hdecomp', hb1, hb2⟩

/-! ### 2. Counterexamples to Remark 3.4 Equality and Square-Case Prose Equality -/

private def diagTall32 (d0 d1 : ℝ) : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a.1 = 0 ∧ b.1 = 0 then (d0 : ℂ) else if a.1 = 1 ∧ b.1 = 1 then (d1 : ℂ) else 0

private theorem blockEquiv_symm_fin2_one (j : Fin 2) :
    ((blockEquiv (fun _ : Fin 2 ↦ 1)).symm ⟨j, 0⟩).1 = j.1 := by
  rw [blockEquiv_symm_apply_val]
  fin_cases j <;> simp [blockOffset_def]

private theorem tallBlockDiagPad_fin2_one {m : ℕ}
    (hle : ∑ j : Fin 2, (fun _ : Fin 2 ↦ 1) j ≤ m)
    (M : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ)
    (a : Fin m) (b : Fin (∑ j : Fin 2, (fun _ : Fin 2 ↦ 1) j)) :
    tallBlockDiagPad hle M a b =
      if a.1 = 0 ∧ b.1 = 0 then M 0 0 0 else if a.1 = 1 ∧ b.1 = 1 then M 1 0 0 else 0 := by
  have hb_sum : (∑ j : Fin 2, (fun _ : Fin 2 ↦ 1) j) = 2 := by decide
  have hb_lt : b.1 < 2 := by have := b.2; omega
  have hcol : ∀ j : Fin 2, colSlice (tallBlockDiagPad hle M) j =
      tallSlice hle (1 : Matrix (Fin m) (Fin m) ℂ) j * M j := fun j ↦ by
    conv_lhs => rw [← Matrix.one_mul (tallBlockDiagPad hle M), colSlice_mul_tallBlockDiagPad]
  have h0 : b = (blockEquiv (fun _ : Fin 2 ↦ 1)).symm ⟨⟨b.1, hb_lt⟩, 0⟩ :=
    Fin.ext (blockEquiv_symm_fin2_one ⟨b.1, hb_lt⟩).symm
  rw [h0]
  change colSlice (tallBlockDiagPad hle M) ⟨b.1, hb_lt⟩ a 0 = _
  rw [hcol, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    tallSlice_apply, blockEquiv_symm_fin2_one, Matrix.one_apply]
  have hb_cases : b.1 = 0 ∨ b.1 = 1 := by omega
  rcases hb_cases with hb0 | hb1
  · have hj0 : (⟨b.1, hb_lt⟩ : Fin 2) = 0 := Fin.ext hb0
    simp only [hb0, Fin.ext_iff]
    split_ifs <;> simp_all
  · have hj1 : (⟨b.1, hb_lt⟩ : Fin 2) = 1 := Fin.ext hb1
    simp only [hb1, Fin.ext_iff]
    split_ifs <;> simp_all

private theorem sum_fin_eq_two {α : Type*} [AddCommMonoid α] {n : ℕ} (e : Fin n ≃ Fin 2)
    (f : Fin n → α) : (∑ x : Fin n, f x) = f (e.symm 0) + f (e.symm 1) := by
  rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_two]

private theorem fin2_equiv_cases {n : ℕ} (e : Fin n ≃ Fin 2) (x : Fin n) :
    x = e.symm 0 ∨ x = e.symm 1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, e x = i := ⟨e x, rfl⟩
  fin_cases i
  · exact Or.inl ((Equiv.eq_symm_apply e).mpr hi)
  · exact Or.inr ((Equiv.eq_symm_apply e).mpr hi)

private theorem opNorm_diagTall32 (d0 d1 : ℝ) :
    opNorm (diagTall32 d0 d1) = max |d0| |d1| := by
  open scoped Matrix.Norms.L2Operator in
  apply le_antisymm
  · rw [opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg d0)) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left (abs_nonneg d0)) (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    have h0sq : ‖(diagTall32 d0 d1 *ᵥ x.ofLp) 0‖ ^ 2 = |d0| ^ 2 * ‖x.ofLp 0‖ ^ 2 := by
      simp [Matrix.mulVec, dotProduct, diagTall32, mul_pow]
    have h1sq : ‖(diagTall32 d0 d1 *ᵥ x.ofLp) 1‖ ^ 2 = |d1| ^ 2 * ‖x.ofLp 1‖ ^ 2 := by
      simp [Matrix.mulVec, dotProduct, diagTall32, mul_pow]
    have h2sq : ‖(diagTall32 d0 d1 *ᵥ x.ofLp) 2‖ ^ 2 = 0 := by
      simp [Matrix.mulVec, dotProduct, diagTall32]
    change ‖(diagTall32 d0 d1 *ᵥ x.ofLp) 0‖ ^ 2 + ‖(diagTall32 d0 d1 *ᵥ x.ofLp) 1‖ ^ 2 +
        ‖(diagTall32 d0 d1 *ᵥ x.ofLp) 2‖ ^ 2 ≤
      max |d0| |d1| ^ 2 * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2)
    rw [h0sq, h1sq, h2sq]
    have h0 : |d0| ^ 2 ≤ max |d0| |d1| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg d0) (le_max_left _ _) 2
    have h1 : |d1| ^ 2 ≤ max |d0| |d1| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg d1) (le_max_right _ _) 2
    nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
  · have hop_eq : opNorm (diagTall32 d0 d1) = ‖diagTall32 d0 d1‖ := rfl
    rw [hop_eq]
    refine max_le ?_ ?_
    · have h0 := Matrix.norm_apply_le_l2_opNorm (diagTall32 d0 d1) 0 0
      simpa [diagTall32] using h0
    · have h1 := Matrix.norm_apply_le_l2_opNorm (diagTall32 d0 d1) 1 1
      simpa [diagTall32] using h1

private theorem remark34_gauge_const {m k : ℕ} {r : Fin k → ℕ} (hle : ∑ j : Fin k, r j ≤ m) :
    (∀ (j : Fin k) (t : ℝ),
      (tallSlice hle (1 : Matrix (Fin m) (Fin m) ℂ) j)ᴴ *
        matrixDeriv (fun _ ↦ tallSlice hle (1 : Matrix (Fin m) (Fin m) ℂ) j) t = 0) ∧
    (∀ t : ℝ, (tallNullSlice hle (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ *
      matrixDeriv (fun _ ↦ tallNullSlice hle (1 : Matrix (Fin m) (Fin m) ℂ)) t = 0) ∧
    (∀ (j : Fin k) (t : ℝ),
      (colSlice (1 : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ) j)ᴴ *
        matrixDeriv (fun _ ↦ colSlice (1 : Matrix (Fin (∑ i, r i)) (Fin (∑ i, r i)) ℂ) j) t = 0) :=
  ⟨fun _ _ ↦ by simp [matrixDeriv_const], fun _ ↦ by simp [matrixDeriv_const],
    fun _ _ ↦ by simp [matrixDeriv_const]⟩

private def diag32Mat (d0 d1 : ℝ) : Matrix (Fin 3) (Fin (∑ _ : Fin 2, 1)) ℂ :=
  (diagTall32 d0 d1).submatrix (Equiv.refl (Fin 3))
    (finCongr (by decide : (∑ _ : Fin 2, 1) = 2))

private def diag32S (b0 b1 d0 d1 : ℝ) : ∀ _ : Fin 2, ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
  fun j t ↦ Matrix.of fun _ _ ↦
    if j = 0 then ((b0 + t * d0 : ℝ) : ℂ) else ((b1 + t * d1 : ℝ) : ℂ)

private lemma remark34_diag32_spec (b0 b1 d0 d1 : ℝ) (hd0 : d0 ≠ 0) :
    let r : Fin 2 → ℕ := fun _ ↦ 1
    let hle : ∑ j : Fin 2, r j ≤ 3 := by decide
    let B := diag32Mat b0 b1
    let ΔB := diag32Mat d0 d1
    let S := diag32S b0 b1 d0 d1
    ΔB ≠ 0 ∧
    (∀ j, IsEntrywiseAnalytic (S j)) ∧
    (∀ t : ℝ, B + (t : ℂ) • ΔB =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) * tallBlockDiagPad hle (fun j ↦ S j t) *
        (1 : Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ)ᴴ) ∧
    opNorm ΔB = max |d0| |d1| ∧
    rhoBlock S 0 0 = |(|b0| - |b1|)| ∧
    sigmaBlockMin S 0 0 = |b0| ∧
    rhoHatBlock S 0 1 = min |(|b0 + d0| - |b1 + d1|)| |b0 + d0| := by
  intro r hle B ΔB S
  let e2 : Fin (∑ j : Fin 2, r j) ≃ Fin 2 := finCongr (by decide : (∑ _ : Fin 2, 1) = 2)
  have hS_ana : ∀ j : Fin 2, IsEntrywiseAnalytic (S j) := fun j ↦ by
    rw [isEntrywiseAnalytic_def]; intro a b t _
    by_cases hj : j = 0
    · simp only [S, diag32S, hj, ↓reduceIte, Matrix.of_apply]
      exact Complex.ofRealCLM.analyticAt _ |>.comp
        (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
    · simp only [S, diag32S, hj, ↓reduceIte, Matrix.of_apply]
      exact Complex.ofRealCLM.analyticAt _ |>.comp
        (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  have hdecomp : ∀ t : ℝ,
      B + (t : ℂ) • ΔB =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) * tallBlockDiagPad hle (fun j ↦ S j t) *
          (1 : Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ)ᴴ := fun t ↦ by
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    ext a b
    rw [tallBlockDiagPad_fin2_one hle (fun j ↦ S j t) a b]
    have hb_cases := fin2_equiv_cases e2 b
    fin_cases a <;> rcases hb_cases with rfl | rfl <;>
      simp [B, ΔB, diag32Mat, diagTall32, e2, S, diag32S]
  have hop : opNorm ΔB = max |d0| |d1| := by
    change opNorm ((diagTall32 d0 d1).submatrix (Equiv.refl (Fin 3)) e2) = max |d0| |d1|
    rw [opNorm_submatrix_equiv, opNorm_diagTall32]
  have hΔB_ne : ΔB ≠ 0 := fun h ↦ hd0 <| by
    have h0 := congrFun (congrFun h 0) (e2.symm 0)
    simpa [ΔB, diag32Mat, diagTall32, e2] using h0
  have hρ0 : rhoBlock S 0 0 = |(|b0| - |b1|)| := by
    rw [rhoBlock_fin2_one]; simp [S, diag32S, Complex.norm_real, Real.norm_eq_abs]
  have hσ0 : sigmaBlockMin S 0 0 = |b0| := by
    rw [sigmaBlockMin_fin_one]; simp [S, diag32S, Complex.norm_real, Real.norm_eq_abs]
  have hρhat1 : rhoHatBlock S 0 1 = min |(|b0 + d0| - |b1 + d1|)| |b0 + d0| := by
    rw [rhoHatBlock_def, rhoBlock_fin2_one, sigmaBlockMin_fin_one]
    simp only [S, diag32S, ↓reduceIte, Fin.reduceEq, Matrix.of_apply, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  exact ⟨hΔB_ne, hS_ana, hdecomp, hop, hρ0, hσ0, hρhat1⟩

/-- **Counterexamples to Remark 3.4 non-strict `≤` sufficiency (both branches)**: genuine `3 × 2`
full-column-rank rectangular pencils satisfying every hypothesis of Theorem 3.1 (`hr`, `hle`,
analyticity, unitarity, horizontal gauges, `ΔB ≠ 0`) with
`opNorm ΔB = min (rhoBlock S 0 0 / 2) (sigmaBlockMin S 0 0) = 1 > 0` and `rhoHatBlockMin S 0 = 0`,
first attaining equality on the gap-collision branch (`B = diag(3, 1; 0)`, `ΔB = diag(-1, 1; 0)`)
and second on the null-singular-value branch (`B = diag(1, 5; 0)`, `ΔB = diag(-1, 0; 0)`). -/
theorem remark34_counterexample :
    let r : Fin 2 → ℕ := fun _ ↦ 1
    (∃ (hle : ∑ j : Fin 2, r j ≤ 3)
       (B ΔB : Matrix (Fin 3) (Fin (∑ j : Fin 2, r j)) ℂ)
       (W : ℝ → Matrix (Fin 3) (Fin 3) ℂ)
       (V : ℝ → Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ)
       (S : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
       (∀ j : Fin 2, 0 < r j) ∧ ΔB ≠ 0 ∧
       IsEntrywiseAnalytic W ∧ IsEntrywiseAnalytic V ∧ (∀ j, IsEntrywiseAnalytic (S j)) ∧
       (∀ t, W t ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
       (∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 2, r j)) ℂ) ∧
       (∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ) ∧
       (∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0) ∧
       (∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0) ∧
       (∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) ∧
       0 < opNorm ΔB ∧ opNorm ΔB = rhoBlock S 0 0 / 2 ∧
       rhoBlock S 0 0 / 2 < sigmaBlockMin S 0 0 ∧ rhoHatBlockMin S 0 = 0) ∧
    (∃ (hle : ∑ j : Fin 2, r j ≤ 3)
       (B ΔB : Matrix (Fin 3) (Fin (∑ j : Fin 2, r j)) ℂ)
       (W : ℝ → Matrix (Fin 3) (Fin 3) ℂ)
       (V : ℝ → Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ)
       (S : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
       (∀ j : Fin 2, 0 < r j) ∧ ΔB ≠ 0 ∧
       IsEntrywiseAnalytic W ∧ IsEntrywiseAnalytic V ∧ (∀ j, IsEntrywiseAnalytic (S j)) ∧
       (∀ t, W t ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
       (∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 2, r j)) ℂ) ∧
       (∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ) ∧
       (∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0) ∧
       (∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0) ∧
       (∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) ∧
       0 < opNorm ΔB ∧ opNorm ΔB = sigmaBlockMin S 0 0 ∧
       sigmaBlockMin S 0 0 < rhoBlock S 0 0 / 2 ∧ rhoHatBlockMin S 0 = 0) := by
  have hle : ∑ j : Fin 2, (fun _ : Fin 2 ↦ 1) j ≤ 3 := by decide
  obtain ⟨hgW, hgWn, hgV⟩ := remark34_gauge_const hle
  refine ⟨?_, ?_⟩
  · obtain ⟨hΔB, hSa, hdec, hop, hρ0, hσ0, hρhat1⟩ :=
      remark34_diag32_spec 3 1 (-1) 1 (by norm_num)
    have hmin0 : rhoHatBlockMin (diag32S 3 1 (-1) 1) 0 = 0 := by
      refine le_antisymm ?_ (rhoHatBlockMin_nonneg _ 0)
      calc rhoHatBlockMin (diag32S 3 1 (-1) 1) 0 ≤ rhoHatBlock (diag32S 3 1 (-1) 1) 0 1 :=
            rhoHatBlockMin_le_rhoHatBlock _ 0 (right_mem_Icc.mpr zero_le_one)
        _ = 0 := by rw [hρhat1]; norm_num
    refine ⟨hle, diag32Mat 3 1, diag32Mat (-1) 1, fun _ ↦ 1, fun _ ↦ 1, diag32S 3 1 (-1) 1,
      fun _ ↦ zero_lt_one, hΔB, isEntrywiseAnalytic_const 1, isEntrywiseAnalytic_const 1, hSa,
      fun _ ↦ (Matrix.unitaryGroup (Fin 3) ℂ).one_mem,
      fun _ ↦ (Matrix.unitaryGroup _ ℂ).one_mem, hdec, hgW, hgWn, hgV, ?_, ?_, ?_, hmin0⟩
    · rw [hop]; norm_num
    · rw [hop, hρ0]; norm_num
    · rw [hρ0, hσ0]; norm_num
  · obtain ⟨hΔB, hSa, hdec, hop, hρ0, hσ0, hρhat1⟩ :=
      remark34_diag32_spec 1 5 (-1) 0 (by norm_num)
    have hmin0 : rhoHatBlockMin (diag32S 1 5 (-1) 0) 0 = 0 := by
      refine le_antisymm ?_ (rhoHatBlockMin_nonneg _ 0)
      calc rhoHatBlockMin (diag32S 1 5 (-1) 0) 0 ≤ rhoHatBlock (diag32S 1 5 (-1) 0) 0 1 :=
            rhoHatBlockMin_le_rhoHatBlock _ 0 (right_mem_Icc.mpr zero_le_one)
        _ = 0 := by rw [hρhat1]; norm_num
    refine ⟨hle, diag32Mat 1 5, diag32Mat (-1) 0, fun _ ↦ 1, fun _ ↦ 1, diag32S 1 5 (-1) 0,
      fun _ ↦ zero_lt_one, hΔB, isEntrywiseAnalytic_const 1, isEntrywiseAnalytic_const 1, hSa,
      fun _ ↦ (Matrix.unitaryGroup (Fin 3) ℂ).one_mem,
      fun _ ↦ (Matrix.unitaryGroup _ ℂ).one_mem, hdec, hgW, hgWn, hgV, ?_, ?_, ?_, hmin0⟩
    · rw [hop]; norm_num
    · rw [hop, hσ0]; norm_num
    · rw [hρ0, hσ0]; norm_num

/-- **Counterexample to the Theorem 3.2 square-case prose assertion** (`\hat{ρ}_{1,min} = ρ_{1,min}`
on line 1209 of `arXiv:2509.10688`): for `B = diag(1, 5)`, `ΔB = diag(1/4, 0)` (`2 × 2` square
with `m = n = 2`, `ΔB ≠ 0`, and
`opNorm ΔB = 1/4 < rhoHatBlockMin S 0 = 1 < rhoBlockMin S 0 = 15/4`),
all hypotheses of Theorem 3.2 and Remark 3.5 hold while `rhoHatBlockMin S 0 ≠ rhoBlockMin S 0`. -/
theorem theorem32_square_gap_eq_counterexample :
    let r : Fin 2 → ℕ := fun _ ↦ 1
    ∃ (hm : ∑ j : Fin 2, r j = 2)
      (B ΔB : Matrix (Fin 2) (Fin (∑ j : Fin 2, r j)) ℂ)
      (W : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (V : ℝ → Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ)
      (S : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      (∀ j : Fin 2, 0 < r j) ∧
      ΔB ≠ 0 ∧
      IsEntrywiseAnalytic W ∧ IsEntrywiseAnalytic V ∧ (∀ j, IsEntrywiseAnalytic (S j)) ∧
      (∀ t, W t ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 2, r j)) ℂ) ∧
      (∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ) ∧
      (∀ j t, (tallSlice hm.le (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hm.le (W s) j) t = 0) ∧
      (∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) ∧
      opNorm ΔB < rhoBlock S 0 0 / 3 ∧
      opNorm ΔB < rhoHatBlockMin S 0 ∧
      rhoHatBlockMin S 0 < rhoBlockMin S 0 ∧
      rhoHatBlockMin S 0 ≠ rhoBlockMin S 0 := by
  intro r
  have hr : ∀ j : Fin 2, 0 < r j := fun _ ↦ zero_lt_one
  have hm : ∑ j : Fin 2, r j = 2 := by decide
  let e2 : Fin (∑ j : Fin 2, r j) ≃ Fin 2 := finCongr hm
  let B : Matrix (Fin 2) (Fin (∑ j : Fin 2, r j)) ℂ :=
    (Matrix.diagonal fun a : Fin 2 ↦ if a = 0 then (1 : ℂ) else 5).submatrix
      (Equiv.refl (Fin 2)) e2
  let ΔB : Matrix (Fin 2) (Fin (∑ j : Fin 2, r j)) ℂ :=
    (Matrix.diagonal fun a : Fin 2 ↦ if a = 0 then ((1 / 4 : ℝ) : ℂ) else 0).submatrix
      (Equiv.refl (Fin 2)) e2
  let W : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let V : ℝ → Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ := fun _ ↦ 1
  let S : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ := fun j t ↦
    Matrix.of fun _ _ ↦ if j = 0 then ((1 + t / 4 : ℝ) : ℂ) else (5 : ℂ)
  have hS_ana : ∀ j : Fin 2, IsEntrywiseAnalytic (S j) := fun j ↦ by
    rw [isEntrywiseAnalytic_def]; intro a b t _
    by_cases hj : j = 0
    · simp only [S, hj, ↓reduceIte, Matrix.of_apply]
      have hc : AnalyticAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) t := analyticAt_const
      have hid : AnalyticAt ℝ (fun x : ℝ ↦ x) t := analyticAt_id
      have hq : AnalyticAt ℝ (fun _ : ℝ ↦ (4 : ℝ)⁻¹) t := analyticAt_const
      have ha : AnalyticAt ℝ (fun x : ℝ ↦ 1 + x / 4) t :=
        (hc.add (hid.mul hq)).congr (Filter.Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])
      exact Complex.ofRealCLM.analyticAt _ |>.comp ha
    · simp only [S, hj, ↓reduceIte, Matrix.of_apply]; exact analyticAt_const
  have hdecomp : ∀ t : ℝ,
      B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hm.le (fun j ↦ S j t) * (V t)ᴴ := fun t ↦ by
    simp only [W, V, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    ext a b
    rw [tallBlockDiagPad_fin2_one hm.le (fun j ↦ S j t) a b]
    have hb_cases := fin2_equiv_cases e2 b
    fin_cases a <;> rcases hb_cases with rfl | rfl <;> simp [B, ΔB, e2, S]
    ring
  have hop : opNorm ΔB = 1 / 4 := by
    open scoped Matrix.Norms.L2Operator in
    have hop_eq : opNorm (Matrix.diagonal fun a : Fin 2 ↦
        if a = 0 then ((1 / 4 : ℝ) : ℂ) else 0) =
        ‖Matrix.diagonal fun a : Fin 2 ↦ if a = 0 then ((1 / 4 : ℝ) : ℂ) else 0‖ := rfl
    change opNorm ((Matrix.diagonal fun a : Fin 2 ↦
      if a = 0 then ((1 / 4 : ℝ) : ℂ) else 0).submatrix (Equiv.refl (Fin 2)) e2) = 1 / 4
    rw [opNorm_submatrix_equiv, hop_eq, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun a ↦ ?_
      fin_cases a <;> simp
    · have h0 := norm_le_pi_norm
        (fun a : Fin 2 ↦ if a = 0 then ((1 / 4 : ℝ) : ℂ) else 0) 0
      simpa [Complex.norm_real, Real.norm_eq_abs] using h0
  have hΔB_ne : ΔB ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) (e2.symm 0)
    simp [ΔB, e2] at h0
  have hρ_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, rhoBlock S 0 t = 4 - t / 4 := fun t ht ↦ by
    rw [rhoBlock_fin2_one]
    simp only [S, ↓reduceIte, Fin.reduceEq, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 + t / 4| = 1 + t / 4 := abs_of_nonneg (by linarith [ht.1])
    have h5 : ‖(5 : ℂ)‖ = 5 := by norm_num
    rw [h1, h5, abs_of_nonpos (by linarith [ht.1, ht.2])]
    ring
  have hρ0 : rhoBlock S 0 0 = 4 := by simpa using hρ_pt 0 (left_mem_Icc.mpr zero_le_one)
  have hρmin : rhoBlockMin S 0 = 15 / 4 := by
    apply le_antisymm
    · have h1 := rhoBlockMin_le_rhoBlock S 0 (right_mem_Icc.mpr zero_le_one)
      rw [hρ_pt 1 (right_mem_Icc.mpr zero_le_one)] at h1; linarith
    · rw [rhoBlockMin_def]
      refine le_csInf ⟨rhoBlock S 0 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [hρ_pt t ht]; linarith [ht.2]
  have hσ_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, sigmaBlockMin S 0 t = 1 + t / 4 := fun t ht ↦ by
    rw [sigmaBlockMin_fin_one]
    simp only [S, ↓reduceIte, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [ht.1])]
  have hρhat_min : rhoHatBlockMin S 0 = 1 := by
    apply le_antisymm
    · calc rhoHatBlockMin S 0 ≤ rhoHatBlock S 0 0 :=
            rhoHatBlockMin_le_rhoHatBlock S 0 (left_mem_Icc.mpr zero_le_one)
        _ ≤ sigmaBlockMin S 0 0 := min_le_right _ _
        _ = 1 := by simpa using hσ_pt 0 (left_mem_Icc.mpr zero_le_one)
    · rw [rhoHatBlockMin_def]
      refine le_csInf ⟨rhoHatBlock S 0 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [rhoHatBlock_def, hρ_pt t ht, hσ_pt t ht]
      exact le_min (by linarith [ht.2]) (by linarith [ht.1])
  obtain ⟨hgW, _, hgV⟩ := remark34_gauge_const hm.le
  refine ⟨hm, B, ΔB, W, V, S, hr, hΔB_ne, isEntrywiseAnalytic_const 1,
    isEntrywiseAnalytic_const 1, hS_ana, fun _ ↦ (Matrix.unitaryGroup (Fin 2) ℂ).one_mem,
    fun _ ↦ (Matrix.unitaryGroup _ ℂ).one_mem, hdecomp, hgW, hgV, ?_, ?_, ?_, ?_⟩
  · rw [hop, hρ0]; norm_num
  · rw [hop, hρhat_min]; norm_num
  · rw [hρhat_min, hρmin]; norm_num
  · rw [hρhat_min, hρmin]; norm_num

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness -/

/-- Non-degenerate `3 × 2` rectangular two-block (`r = ![1, 1]`) perturbation witness
establishing joint satisfiability of all hypotheses of the global (`svd_combined_bound`) and
local single-block (`svd_single_block_combined_bound`, `svd_single_block_sinTheta_bound`,
`svd_single_block_combined_bound_of_lt_min`) perturbation theorems, with nontrivial off-diagonal
and null-space perturbation, rotated left and right singular subspaces
(`tallSlice hle (W 1) 0 ≠ tallSlice hle (W 0) 0` and `colSlice (V 1) 0 ≠ colSlice (V 0) 0`),
and strict gap hierarchy
`0 < opNorm ΔB < min (rhoBlock S 0 0 / 3) (sigmaBlockMin S 0 0 / 2) < rhoHatBlockMin S 0`. -/
theorem exists_svd_3x2_block_witness :
    let r : Fin 2 → ℕ := fun _ ↦ 1
    ∃ (hle : ∑ j : Fin 2, r j ≤ 3)
      (B ΔB : Matrix (Fin 3) (Fin (∑ j : Fin 2, r j)) ℂ)
      (W : ℝ → Matrix (Fin 3) (Fin 3) ℂ)
      (V : ℝ → Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ)
      (S : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      (∀ j : Fin 2, 0 < r j) ∧
      ΔB ≠ 0 ∧
      IsEntrywiseAnalytic W ∧ IsEntrywiseAnalytic V ∧ (∀ j, IsEntrywiseAnalytic (S j)) ∧
      (∀ t, W t ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      (∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 2, r j)) ℂ) ∧
      (∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ) ∧
      (∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0) ∧
      (∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0) ∧
      (∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) ∧
      0 < opNorm ΔB ∧
      opNorm ΔB < min (rhoBlock S 0 0 / 3) (sigmaBlockMin S 0 0 / 2) ∧
      min (rhoBlock S 0 0 / 3) (sigmaBlockMin S 0 0 / 2) < rhoHatBlockMin S 0 ∧
      ΔB * colSlice (V 0) 0 ≠ 0 ∧
      (tallSlice hle (W 0) 0)ᴴ * ΔB ≠ 0 ∧
      tallSlice hle (W 1) 0 ≠ tallSlice hle (W 0) 0 ∧
      colSlice (V 1) 0 ≠ colSlice (V 0) 0 := by
  intro r
  have hr : ∀ j : Fin 2, 0 < r j := fun _ ↦ zero_lt_one
  have hr_sum : (∑ j : Fin 2, r j) = 2 := by decide
  have hle : ∑ j : Fin 2, r j ≤ 3 := by decide
  let e2 : Fin (∑ j : Fin 2, r j) ≃ Fin 2 := finCongr hr_sum
  let B : Matrix (Fin 3) (Fin (∑ j : Fin 2, r j)) ℂ :=
    (diagTall32 20 10).submatrix (Equiv.refl (Fin 3)) e2
  let ΔB : Matrix (Fin 3) (Fin (∑ j : Fin 2, r j)) ℂ := Matrix.of fun a b ↦
    if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 0) then 1 else 0
  have hΔB_ne : ΔB ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 1) (e2.symm 0)
    have hb0 : (e2.symm 0).1 = 0 := rfl
    simp [ΔB, hb0] at h0
  obtain ⟨W₀, V₀, S₀, hW₀_ana, hV₀_ana, hS₀_ana, hW₀_u, hV₀_u, hdecomp₀,
      hgW₀, hgWn₀, hgV₀⟩ := exists_svd_analytic_block_decomp hle B ΔB
  have hsv_B_20_10 : singValSet B = {20, 10} := by
    have hB_pad : B = tallBlockDiagPad hle (s := r) fun j ↦
        Matrix.of fun _ _ ↦ if j = 0 then (20 : ℂ) else (10 : ℂ) := by
      ext a b
      rw [tallBlockDiagPad_fin2_one hle _ a b]
      have hb_cases := fin2_equiv_cases e2 b
      fin_cases a <;> rcases hb_cases with rfl | rfl <;>
        simp [B, diagTall32, e2]
    conv_lhs => rw [hB_pad, singValSet_tallBlockDiagPad]
    ext x; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj⟩; fin_cases j
      · have hs : singValSet (Matrix.of fun (_ _ : Fin (r 0)) ↦ (20 : ℂ)) = {20} := by
          rw [singValSet_fin_one]; norm_num
        have hj' : x ∈ singValSet (Matrix.of fun (_ _ : Fin (r 0)) ↦ (20 : ℂ)) := by
          simpa using hj
        rw [hs, Set.mem_singleton_iff] at hj'; exact Or.inl hj'
      · have hs : singValSet (Matrix.of fun (_ _ : Fin (r 1)) ↦ (10 : ℂ)) = {10} := by
          rw [singValSet_fin_one]; norm_num
        have hj' : x ∈ singValSet (Matrix.of fun (_ _ : Fin (r 1)) ↦ (10 : ℂ)) := by
          simpa using hj
        rw [hs, Set.mem_singleton_iff] at hj'; exact Or.inr hj'
    · rintro (rfl | rfl)
      · refine ⟨0, ?_⟩
        rw [singValSet_fin_one]; norm_num
      · refine ⟨1, ?_⟩
        rw [singValSet_fin_one]; norm_num
  have hsv_S₀ : singValSet B = {‖S₀ 0 0 0 0‖, ‖S₀ 1 0 0 0‖} := by
    have h0 : B = W₀ 0 * tallBlockDiagPad hle (fun j ↦ S₀ j 0) * (V₀ 0)ᴴ := by
      simpa using hdecomp₀ 0
    rw [h0, singValSet_unitary_mul_tallBlockDiagPad_mul_conjTranspose hle (hW₀_u 0) (hV₀_u 0)]
    ext x; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, hj⟩; fin_cases j
      · left
        have hj' : x ∈ singValSet (S₀ 0 0) := by simpa using hj
        rwa [singValSet_fin_one, Set.mem_singleton_iff] at hj'
      · right
        have hj' : x ∈ singValSet (S₀ 1 0) := by simpa using hj
        rwa [singValSet_fin_one, Set.mem_singleton_iff] at hj'
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [singValSet_fin_one]; exact Set.mem_singleton _⟩
      · exact ⟨1, by rw [singValSet_fin_one]; exact Set.mem_singleton _⟩
  have hfrob_B : frobNorm B ^ 2 = 500 := by
    rw [frobNorm_sq_eq_sum_norm_sq, Fin.sum_univ_three]
    simp_rw [sum_fin_eq_two e2]
    have hb0 : (e2.symm 0).1 = 0 := rfl
    have hb1 : (e2.symm 1).1 = 1 := rfl
    simp only [B, Matrix.submatrix_apply, Equiv.refl_apply, Equiv.apply_symm_apply, diagTall32,
      Matrix.of_apply]
    norm_num
  have hfrob_S₀ : ‖S₀ 0 0 0 0‖ ^ 2 + ‖S₀ 1 0 0 0‖ ^ 2 = 500 := by
    have h0 : B = W₀ 0 * tallBlockDiagPad hle (fun j ↦ S₀ j 0) * (V₀ 0)ᴴ := by
      simpa using hdecomp₀ 0
    have hV0s : (V₀ 0)ᴴ ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 2, r j)) ℂ :=
      Unitary.star_mem (hV₀_u 0)
    have hf1 : frobNorm B = frobNorm (tallBlockDiagPad hle (fun j ↦ S₀ j 0)) := by
      rw [h0, frobNorm_mul_mem_unitaryGroup hV0s, frobNorm_mem_unitaryGroup_mul (hW₀_u 0)]
    have hf2 : frobNorm (tallBlockDiagPad hle (fun j ↦ S₀ j 0)) ^ 2 =
        ‖S₀ 0 0 0 0‖ ^ 2 + ‖S₀ 1 0 0 0‖ ^ 2 := by
      rw [frobNorm_sq_eq_sum_norm_sq, Fin.sum_univ_three]
      simp_rw [sum_fin_eq_two e2, tallBlockDiagPad_fin2_one hle]
      have hb0 : (e2.symm 0).1 = 0 := rfl
      have hb1 : (e2.symm 1).1 = 1 := rfl
      simp [hb0, hb1]
    rw [← hf2, ← hf1, hfrob_B]
  have hpair : (‖S₀ 0 0 0 0‖ = 20 ∧ ‖S₀ 1 0 0 0‖ = 10) ∨
      (‖S₀ 0 0 0 0‖ = 10 ∧ ‖S₀ 1 0 0 0‖ = 20) := by
    have hmem0 : ‖S₀ 0 0 0 0‖ ∈ ({20, 10} : Set ℝ) := by
      rw [← hsv_B_20_10, hsv_S₀]; exact Set.mem_insert _ _
    have hmem1 : ‖S₀ 1 0 0 0‖ ∈ ({20, 10} : Set ℝ) := by
      rw [← hsv_B_20_10, hsv_S₀]; simp
    rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
    · exfalso; rw [h0, h1] at hfrob_S₀; norm_num at hfrob_S₀
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exfalso; rw [h0, h1] at hfrob_S₀; norm_num at hfrob_S₀
  have hex_aligned : ∃ (W : ℝ → Matrix (Fin 3) (Fin 3) ℂ)
      (V : ℝ → Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ)
      (S : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ),
      IsEntrywiseAnalytic W ∧ IsEntrywiseAnalytic V ∧ (∀ j, IsEntrywiseAnalytic (S j)) ∧
      (∀ t, W t ∈ Matrix.unitaryGroup (Fin 3) ℂ) ∧
      (∀ t, V t ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 2, r j)) ℂ) ∧
      (∀ t : ℝ, B + (t : ℂ) • ΔB = W t * tallBlockDiagPad hle (fun j ↦ S j t) * (V t)ᴴ) ∧
      (∀ j t, (tallSlice hle (W t) j)ᴴ * matrixDeriv (fun s ↦ tallSlice hle (W s) j) t = 0) ∧
      (∀ t, (tallNullSlice hle (W t))ᴴ * matrixDeriv (fun s ↦ tallNullSlice hle (W s)) t = 0) ∧
      (∀ j t, (colSlice (V t) j)ᴴ * matrixDeriv (fun s ↦ colSlice (V s) j) t = 0) ∧
      ‖S 0 0 0 0‖ = 20 ∧ ‖S 1 0 0 0‖ = 10 := by
    rcases hpair with ⟨h20, h10⟩ | ⟨h10, h20⟩
    · exact ⟨W₀, V₀, S₀, hW₀_ana, hV₀_ana, hS₀_ana, hW₀_u, hV₀_u, hdecomp₀,
        hgW₀, hgWn₀, hgV₀, h20, h10⟩
    · let PW : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b ↦
        if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) then 1 else 0
      let PV : Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ := Matrix.of fun a b ↦
        if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 0) then 1 else 0
      have hPW_u : PW ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
        apply Matrix.mem_unitaryGroup_iff'.mpr
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [PW, Matrix.mul_apply, Fin.sum_univ_three]
      have hPV_u : PV ∈ Matrix.unitaryGroup (Fin (∑ j : Fin 2, r j)) ℂ := by
        apply Matrix.mem_unitaryGroup_iff'.mpr
        ext a b
        have ha_cases := fin2_equiv_cases e2 a
        have hb_cases := fin2_equiv_cases e2 b
        rw [Matrix.mul_apply, sum_fin_eq_two e2]
        have hx0 : (e2.symm 0).1 = 0 := rfl
        have hx1 : (e2.symm 1).1 = 1 := rfl
        rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
          simp [PV, hx0, hx1]
      let W : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun t ↦ W₀ t * PW
      let V : ℝ → Matrix (Fin (∑ j : Fin 2, r j)) (Fin (∑ j : Fin 2, r j)) ℂ := fun t ↦ V₀ t * PV
      let S : ∀ j : Fin 2, ℝ → Matrix (Fin (r j)) (Fin (r j)) ℂ :=
        fun j t ↦ S₀ (Equiv.swap 0 1 j) t
      have hswap0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
      have hswap1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
      have hW_slice : ∀ (s : ℝ) (j : Fin 2),
          tallSlice hle (W s) j = tallSlice hle (W₀ s) (Equiv.swap 0 1 j) := fun s j ↦ by
        ext a c
        have hc0 : c = 0 := Subsingleton.elim c 0
        subst hc0
        have hf0 : Fin.castLE hle ((blockEquiv r).symm ⟨0, 0⟩) = 0 :=
          Fin.ext (blockEquiv_symm_fin2_one 0)
        have hf1 : Fin.castLE hle ((blockEquiv r).symm ⟨1, 0⟩) = 1 :=
          Fin.ext (blockEquiv_symm_fin2_one 1)
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · simp only [W, tallSlice_apply, Matrix.mul_apply, Fin.sum_univ_three, PW]
          rw [hswap0]
          simp [hf0, hf1]
        · simp only [W, tallSlice_apply, Matrix.mul_apply, Fin.sum_univ_three, PW]
          rw [hswap1]
          simp [hf0, hf1]
      have hW_null : ∀ s : ℝ, tallNullSlice hle (W s) = tallNullSlice hle (W₀ s) := fun s ↦ by
        ext a c
        have hc0 : c.1 = 0 := by omega
        have hidx : (⟨(∑ i : Fin 2, r i) + c.1, by omega⟩ : Fin 3) = 2 :=
          Fin.ext (by simp [hr_sum, hc0])
        rw [tallNullSlice_apply, tallNullSlice_apply, hidx]
        simp [W, Matrix.mul_apply, Fin.sum_univ_three, PW]
      have hV_slice : ∀ (s : ℝ) (j : Fin 2),
          colSlice (V s) j = colSlice (V₀ s) (Equiv.swap 0 1 j) := fun s j ↦ by
        ext a c
        have hc0 : c = 0 := Subsingleton.elim c 0
        subst hc0
        have hv0 : (blockEquiv r).symm ⟨0, 0⟩ = e2.symm 0 := Fin.ext (blockEquiv_symm_fin2_one 0)
        have hv1 : (blockEquiv r).symm ⟨1, 0⟩ = e2.symm 1 := Fin.ext (blockEquiv_symm_fin2_one 1)
        have hx0 : (e2.symm 0).1 = 0 := rfl
        have hx1 : (e2.symm 1).1 = 1 := rfl
        rw [colSlice_apply, colSlice_apply]
        dsimp only [V]
        rw [Matrix.mul_apply, sum_fin_eq_two e2]
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · rw [hswap0]; simp [PV, hv0, hv1, hx0, hx1]
        · rw [hswap1]; simp [PV, hv0, hv1, hx0, hx1]
      refine ⟨W, V, S, isEntrywiseAnalytic_mul hW₀_ana (isEntrywiseAnalytic_const PW),
        isEntrywiseAnalytic_mul hV₀_ana (isEntrywiseAnalytic_const PV),
        fun j ↦ hS₀_ana (Equiv.swap 0 1 j),
        fun t ↦ (Matrix.unitaryGroup (Fin 3) ℂ).mul_mem (hW₀_u t) hPW_u,
        fun t ↦ (Matrix.unitaryGroup _ ℂ).mul_mem (hV₀_u t) hPV_u,
        fun t ↦ ?_, fun j t ↦ ?_, fun t ↦ ?_, fun j t ↦ ?_, h20, h10⟩
      · rw [hdecomp₀ t, mul_tallBlockDiagPad_mul_conjTranspose hle (W₀ t) (V₀ t),
          mul_tallBlockDiagPad_mul_conjTranspose hle (W t) (V t)]
        have hsum0 : (∑ j : Fin 2, tallSlice hle (W₀ t) j * S₀ j t * (colSlice (V₀ t) j)ᴴ) =
            tallSlice hle (W₀ t) 0 * S₀ 0 t * (colSlice (V₀ t) 0)ᴴ +
            tallSlice hle (W₀ t) 1 * S₀ 1 t * (colSlice (V₀ t) 1)ᴴ := Fin.sum_univ_two _
        have hsum1 : (∑ j : Fin 2, tallSlice hle (W t) j * S j t * (colSlice (V t) j)ᴴ) =
            tallSlice hle (W t) 0 * S 0 t * (colSlice (V t) 0)ᴴ +
            tallSlice hle (W t) 1 * S 1 t * (colSlice (V t) 1)ᴴ := Fin.sum_univ_two _
        rw [hsum0, hsum1, hW_slice t 0, hW_slice t 1, hV_slice t 0, hV_slice t 1]
        dsimp only [S]
        rw [hswap0, hswap1, add_comm]
      · simp_rw [hW_slice]; exact hgW₀ (Equiv.swap 0 1 j) t
      · simp_rw [hW_null]; exact hgWn₀ t
      · simp_rw [hV_slice]; exact hgV₀ (Equiv.swap 0 1 j) t
  obtain ⟨W, V, S, hW_ana, hV_ana, hS_ana, hW_u, hV_u, hdecomp, hgW, hgWn, hgV,
      hS0_20, hS1_10⟩ := hex_aligned
  have hρ0 : rhoBlock S 0 0 = 10 := by
    rw [rhoBlock_fin2_one, hS0_20, hS1_10]; norm_num
  have hσ0 : sigmaBlockMin S 0 0 = 20 := by rw [sigmaBlockMin_fin_one, hS0_20]
  have hop_pos : 0 < opNorm ΔB := by
    open scoped Matrix.Norms.L2Operator in
    have h1 := Matrix.norm_apply_le_l2_opNorm ΔB 1 (e2.symm 0)
    have hb0 : (e2.symm 0).1 = 0 := rfl
    have hnorm1 : ‖ΔB 1 (e2.symm 0)‖ = 1 := by simp [ΔB, hb0]
    have hop_eq : opNorm ΔB = ‖ΔB‖ := rfl
    rw [hop_eq]; linarith
  have hfrob_ΔB : frobNorm ΔB ^ 2 = 3 := by
    rw [frobNorm_sq_eq_sum_norm_sq, Fin.sum_univ_three]
    simp_rw [sum_fin_eq_two e2]
    have hb0 : (e2.symm 0).1 = 0 := rfl
    have hb1 : (e2.symm 1).1 = 1 := rfl
    simp [ΔB, hb0, hb1]
    norm_num
  have hop_lt2 : opNorm ΔB < 2 := by
    have hsq : opNorm ΔB ^ 2 < 2 ^ 2 := by
      calc opNorm ΔB ^ 2 ≤ frobNorm ΔB ^ 2 :=
            pow_le_pow_left₀ (opNorm_nonneg ΔB) (opNorm_le_frobNorm ΔB) 2
        _ = 3 := hfrob_ΔB
        _ < 2 ^ 2 := by norm_num
    nlinarith [opNorm_nonneg ΔB]
  have hop_lt_min : opNorm ΔB < min (rhoBlock S 0 0 / 3) (sigmaBlockMin S 0 0 / 2) := by
    rw [hρ0, hσ0]; exact lt_min (by linarith) (by linarith)
  have hmin_lt_hat : min (rhoBlock S 0 0 / 3) (sigmaBlockMin S 0 0 / 2) < rhoHatBlockMin S 0 := by
    have hlt := lt_min_iff.mp hop_lt_min
    have hrm : opNorm ΔB < min (rhoBlock S 0 0 / 2) (sigmaBlockMin S 0 0) :=
      lt_min (by linarith) (by linarith)
    have hge := rhoHatBlockMin_ge_min_of_opNorm_lt_min hr hle (fun j ↦ (hS_ana j).continuous)
      hW_u hV_u hdecomp hrm
    rw [hρ0, hσ0] at hge hlt ⊢
    have hlt1 : min ((10 : ℝ) / 3) (20 / 2) < 10 - 2 * opNorm ΔB :=
      (min_le_left _ _).trans_lt (by linarith [hlt.1])
    have hlt2 : min ((10 : ℝ) / 3) (20 / 2) < 20 - opNorm ΔB :=
      (min_le_left _ _).trans_lt (by linarith [hlt.1, opNorm_nonneg ΔB])
    exact (lt_min hlt1 hlt2).trans_le hge
  have hB0 : B = W 0 * tallBlockDiagPad hle (fun j ↦ S j 0) * (V 0)ᴴ := by simpa using hdecomp 0
  have hB1 : B + ΔB = W 1 * tallBlockDiagPad hle (fun j ↦ S j 1) * (V 1)ᴴ := by
    simpa using hdecomp 1
  have hBV0 := mul_colSlice_of_eq_tallBlockDiagPad_svd hle (hV_u 0) hB0 0
  have hBhW0 := conjTranspose_mul_tallSlice_of_eq_tallBlockDiagPad_svd hle (hW_u 0) hB0 0
  have hS_gram0 : (S 0 0)ᴴ * S 0 0 = Matrix.diagonal fun _ : Fin (r 0) ↦ (400 : ℂ) := by
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq, RCLike.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hS0_20]
    norm_num
  have hS_gram0' : S 0 0 * (S 0 0)ᴴ = Matrix.diagonal fun _ : Fin (r 0) ↦ (400 : ℂ) := by
    ext a b; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq, RCLike.star_def]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hS0_20]
    norm_num
  let v₀ := colSlice (V 0) 0
  let w₀ := tallSlice hle (W 0) 0
  have hv₀_eig : (Bᴴ * B) * v₀ = (400 : ℂ) • v₀ := by
    calc (Bᴴ * B) * v₀ = Bᴴ * (B * v₀) := Matrix.mul_assoc _ _ _
      _ = (Bᴴ * w₀) * S 0 0 := by rw [hBV0, ← Matrix.mul_assoc]
      _ = v₀ * ((S 0 0)ᴴ * S 0 0) := by rw [hBhW0, Matrix.mul_assoc]
      _ = (400 : ℂ) • v₀ := by
          ext a c; rw [Subsingleton.elim c 0]; simp [hS_gram0, Matrix.mul_apply, mul_comm]
  have hw₀_eig : (B * Bᴴ) * w₀ = (400 : ℂ) • w₀ := by
    calc (B * Bᴴ) * w₀ = B * (Bᴴ * w₀) := Matrix.mul_assoc _ _ _
      _ = (B * v₀) * (S 0 0)ᴴ := by rw [hBhW0, ← Matrix.mul_assoc]
      _ = w₀ * (S 0 0 * (S 0 0)ᴴ) := by rw [hBV0, Matrix.mul_assoc]
      _ = (400 : ℂ) • w₀ := by
          ext a c; rw [Subsingleton.elim c 0]; simp [hS_gram0', Matrix.mul_apply, mul_comm]
  have hBB_gram : Bᴴ * B = Matrix.diagonal fun b : Fin (∑ j : Fin 2, r j) ↦
      if b.1 = 0 then (400 : ℂ) else 100 := by
    ext a b
    have ha_cases := fin2_equiv_cases e2 a
    have hb_cases := fin2_equiv_cases e2 b
    have hx0 : (e2.symm 0).1 = 0 := rfl
    have hx1 : (e2.symm 1).1 = 1 := rfl
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
      simp only [B, diagTall32, e2, Matrix.submatrix_apply, Equiv.refl_apply,
        Equiv.apply_symm_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply,
        hx0, hx1] <;> norm_num
  have hBB_gram2 : B * Bᴴ = Matrix.diagonal fun a : Fin 3 ↦
      if a.1 = 0 then (400 : ℂ) else if a.1 = 1 then 100 else 0 := by
    ext a b
    rw [Matrix.mul_apply, sum_fin_eq_two e2]
    fin_cases a <;> fin_cases b <;>
      simp [B, diagTall32, e2, Matrix.conjTranspose_apply] <;> norm_num
  have hv₀_1 : v₀ (e2.symm 1) 0 = 0 := by
    have hent := congrFun (congrFun hv₀_eig (e2.symm 1)) 0
    rw [hBB_gram, Matrix.diagonal_mul] at hent
    simp only [Matrix.smul_apply, smul_eq_mul] at hent
    have hb1 : (e2.symm 1).1 = 1 := rfl
    have hif : (if (e2.symm 1).1 = 0 then (400 : ℂ) else 100) = 100 := by simp [hb1]
    rw [hif] at hent
    have h300 : (300 : ℂ) * v₀ (e2.symm 1) 0 = 0 := by linear_combination -hent
    exact (mul_eq_zero.mp h300).resolve_left (by norm_num)
  have hv₀_0 : v₀ (e2.symm 0) 0 ≠ 0 := fun hz ↦ by
    have hnorm := congrFun (congrFun (colSlice_orthonormalCols_of_mem_unitaryGroup (hV_u 0) 0) 0) 0
    rw [Matrix.mul_apply, sum_fin_eq_two e2, Matrix.one_apply_eq] at hnorm
    simp only [Matrix.conjTranspose_apply] at hnorm
    change star (v₀ (e2.symm 0) 0) * v₀ (e2.symm 0) 0 +
      star (v₀ (e2.symm 1) 0) * v₀ (e2.symm 1) 0 = 1 at hnorm
    rw [hz, hv₀_1] at hnorm; norm_num at hnorm
  have hw₀_1 : w₀ 1 0 = 0 := by
    have hent := congrFun (congrFun hw₀_eig 1) 0
    rw [hBB_gram2, Matrix.diagonal_mul] at hent
    simp only [Matrix.smul_apply, smul_eq_mul] at hent
    rw [show (if (1 : Fin 3).1 = 0 then (400 : ℂ) else if (1 : Fin 3).1 = 1 then 100 else 0) =
      100 from by norm_num] at hent
    have h300 : (300 : ℂ) * w₀ 1 0 = 0 := by linear_combination -hent
    exact (mul_eq_zero.mp h300).resolve_left (by norm_num)
  have hw₀_2 : w₀ 2 0 = 0 := by
    have hent := congrFun (congrFun hw₀_eig 2) 0
    rw [hBB_gram2, Matrix.diagonal_mul] at hent
    simp only [Matrix.smul_apply, smul_eq_mul] at hent
    rw [show (if (2 : Fin 3).1 = 0 then (400 : ℂ) else if (2 : Fin 3).1 = 1 then 100 else 0) =
      0 from by norm_num] at hent
    have h400 : (400 : ℂ) * w₀ 2 0 = 0 := by linear_combination -hent
    exact (mul_eq_zero.mp h400).resolve_left (by norm_num)
  have hw₀_0 : w₀ 0 0 ≠ 0 := fun hz ↦ by
    have hnorm := congrFun (congrFun
      (tallSlice_orthonormalCols_of_mem_unitaryGroup hle (hW_u 0) 0) 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three] at hnorm
    change star (w₀ 0 0) * w₀ 0 0 + star (w₀ 1 0) * w₀ 1 0 + star (w₀ 2 0) * w₀ 2 0 = 1 at hnorm
    rw [hz, hw₀_1, hw₀_2] at hnorm; norm_num at hnorm
  have hΔBV0_ne : ΔB * v₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrFun h 1) 0
    rw [Matrix.mul_apply, Matrix.zero_apply, sum_fin_eq_two e2] at h1
    have hb0 : (e2.symm 0).1 = 0 := rfl
    have hb1 : (e2.symm 1).1 = 1 := rfl
    have h10 : ΔB 1 (e2.symm 0) = 1 := by simp [ΔB, hb0]
    have h11 : ΔB 1 (e2.symm 1) = 0 := by simp [ΔB, hb1]
    rw [h10, h11, hv₀_1, mul_zero, add_zero, one_mul] at h1
    exact hv₀_0 h1
  have hwΔB_ne : w₀ᴴ * ΔB ≠ 0 := fun h ↦ by
    have h1 := congrFun (congrFun h 0) (e2.symm 1)
    rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three] at h1
    change star (w₀ 0 0) * ΔB 0 (e2.symm 1) + star (w₀ 1 0) * ΔB 1 (e2.symm 1) +
      star (w₀ 2 0) * ΔB 2 (e2.symm 1) = 0 at h1
    have hb1 : (e2.symm 1).1 = 1 := rfl
    have h01 : ΔB 0 (e2.symm 1) = 1 := by simp [ΔB, hb1]
    rw [h01, hw₀_1, hw₀_2] at h1
    simp only [star_zero, zero_mul, add_zero, mul_one] at h1
    exact hw₀_0 (star_eq_zero.mp h1)
  have hB1_gram10 : (((B + ΔB)ᴴ * (B + ΔB)) (e2.symm 1) (e2.symm 0)) = 30 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hb0 : (e2.symm 0).1 = 0 := rfl
    have hb1 : (e2.symm 1).1 = 1 := rfl
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, B, ΔB, diagTall32,
      Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_apply, Equiv.apply_symm_apply, hb0, hb1]
    norm_num
  have hB1_gram2_10 : (((B + ΔB) * (B + ΔB)ᴴ) 1 0) = 30 := by
    rw [Matrix.mul_apply, sum_fin_eq_two e2]
    have hb0 : (e2.symm 0).1 = 0 := rfl
    have hb1 : (e2.symm 1).1 = 1 := rfl
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, B, ΔB, diagTall32,
      Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_apply, Equiv.apply_symm_apply, hb0, hb1]
    norm_num
  have hV1_ne : colSlice (V 1) 0 ≠ colSlice (V 0) 0 := by
    intro heq
    have hBV1 := mul_colSlice_of_eq_tallBlockDiagPad_svd hle (hV_u 1) hB1 0
    have hBhW1 := conjTranspose_mul_tallSlice_of_eq_tallBlockDiagPad_svd hle (hW_u 1) hB1 0
    have heig1 : ((B + ΔB)ᴴ * (B + ΔB)) * v₀ = v₀ * ((S 0 1)ᴴ * S 0 1) := by
      calc ((B + ΔB)ᴴ * (B + ΔB)) * v₀
          = (B + ΔB)ᴴ * ((B + ΔB) * colSlice (V 1) 0) := by rw [heq, Matrix.mul_assoc]
        _ = ((B + ΔB)ᴴ * tallSlice hle (W 1) 0) * S 0 1 := by rw [hBV1, ← Matrix.mul_assoc]
        _ = colSlice (V 1) 0 * ((S 0 1)ᴴ * S 0 1) := by rw [hBhW1, Matrix.mul_assoc]
        _ = v₀ * ((S 0 1)ᴴ * S 0 1) := by rw [heq]
    have hlhs : (((B + ΔB)ᴴ * (B + ΔB)) * v₀) (e2.symm 1) 0 =
        30 * v₀ (e2.symm 0) 0 +
          ((B + ΔB)ᴴ * (B + ΔB)) (e2.symm 1) (e2.symm 1) * v₀ (e2.symm 1) 0 := by
      rw [Matrix.mul_apply, sum_fin_eq_two e2, hB1_gram10]
    have hrhs : (v₀ * ((S 0 1)ᴴ * S 0 1)) (e2.symm 1) 0 =
        v₀ (e2.symm 1) 0 * ((S 0 1)ᴴ * S 0 1) 0 0 := by
      rw [Matrix.mul_apply, Finset.univ_unique (α := Fin (r 0)), Fin.default_eq_zero,
        Finset.sum_singleton]
    have hent := hlhs.symm.trans ((congrFun (congrFun heig1 (e2.symm 1)) 0).trans hrhs)
    rw [hv₀_1, mul_zero, zero_mul, add_zero] at hent
    exact hv₀_0 ((mul_eq_zero.mp hent).resolve_left (by norm_num))
  have hW1_ne : tallSlice hle (W 1) 0 ≠ tallSlice hle (W 0) 0 := by
    intro heq
    have hBV1 := mul_colSlice_of_eq_tallBlockDiagPad_svd hle (hV_u 1) hB1 0
    have hBhW1 := conjTranspose_mul_tallSlice_of_eq_tallBlockDiagPad_svd hle (hW_u 1) hB1 0
    have heig1 : ((B + ΔB) * (B + ΔB)ᴴ) * w₀ = w₀ * (S 0 1 * (S 0 1)ᴴ) := by
      calc ((B + ΔB) * (B + ΔB)ᴴ) * w₀
          = (B + ΔB) * ((B + ΔB)ᴴ * tallSlice hle (W 1) 0) := by rw [heq, Matrix.mul_assoc]
        _ = ((B + ΔB) * colSlice (V 1) 0) * (S 0 1)ᴴ := by rw [hBhW1, ← Matrix.mul_assoc]
        _ = tallSlice hle (W 1) 0 * (S 0 1 * (S 0 1)ᴴ) := by rw [hBV1, Matrix.mul_assoc]
        _ = w₀ * (S 0 1 * (S 0 1)ᴴ) := by rw [heq]
    have hlhs : (((B + ΔB) * (B + ΔB)ᴴ) * w₀) 1 0 =
        30 * w₀ 0 0 + ((B + ΔB) * (B + ΔB)ᴴ) 1 1 * w₀ 1 0 +
          ((B + ΔB) * (B + ΔB)ᴴ) 1 2 * w₀ 2 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, hB1_gram2_10]
    have hrhs : (w₀ * (S 0 1 * (S 0 1)ᴴ)) 1 0 = w₀ 1 0 * (S 0 1 * (S 0 1)ᴴ) 0 0 := by
      rw [Matrix.mul_apply, Finset.univ_unique (α := Fin (r 0)), Fin.default_eq_zero,
        Finset.sum_singleton]
    have hent := hlhs.symm.trans ((congrFun (congrFun heig1 1) 0).trans hrhs)
    rw [hw₀_1, hw₀_2, mul_zero, mul_zero, zero_mul, add_zero, add_zero] at hent
    exact hw₀_0 ((mul_eq_zero.mp hent).resolve_left (by norm_num))
  exact ⟨hle, B, ΔB, W, V, S, hr, hΔB_ne, hW_ana, hV_ana, hS_ana, hW_u, hV_u, hdecomp,
    hgW, hgWn, hgV, hop_pos, hop_lt_min, hmin_lt_hat, hΔBV0_ne, hwΔB_ne, hW1_ne, hV1_ne⟩

end Papers.arxiv_2509_10688
end
