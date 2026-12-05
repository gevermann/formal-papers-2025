module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John M. Mango and Ronald Katende, "Preserving Extreme Singular Values with One Oblivious Sketch",
arXiv:2511.12802 (v1), https://arxiv.org/abs/2511.12802v1, arXiv math.NA (2025). Original paper
copyright (c) 2025 John M. Mango, Ronald Katende, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.LSQR
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.LogIterationBound
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Balancing
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.CountSketchOSE
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE

import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConditionBound
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Implications for Krylov Solvers and Counterexamples (Corollary 1)

This module formalizes Section 2.1, Corollary 1 of John M. Mango and
Ronald Katende, *Preserving Extreme Singular Values with One Oblivious Sketch*
(`arXiv:2511.12802v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with compiling counterexamples for the two discrepancies in its printed statement and the
repaired formulation:

1. **Counterexamples for the printed Corollary 1**:
   - `Papers.arxiv_2511_12802.cor1_sketched_matrix_not_posDef`: even when
     `A : Matrix (Fin 2) (Fin 2) ℝ` is symmetric positive definite (`A = 1`) and `S` is an exact
     isometry (`Sᵀ * S = 1`), the sketched matrix `S * A` need not be symmetric or positive
     definite (`¬ (S * A).IsHermitian`), so Conjugate Gradients applies to the normal-equations
     system `(S * A)ᵀ (S * A) x = (S * A)ᵀ (S b)` while LSQR applies directly to `S * A`.
   - `Papers.arxiv_2511_12802.cor1_cg_zero_steps_fails`: for every `C > 0`, the printed
     iteration bound `k ≤ C * log (1 / ε_tol)` (omitting `+ 1` / ceiling) forces `k = 0` when
     `ε_tol = exp (-1 / (2 * C)) ∈ (0, 1)`, at which `‖b - A x₀‖₂ = ‖b‖₂ > ε_tol * ‖b‖₂`.
2. **Repaired Corollary 1**:
   - `Papers.arxiv_2511_12802.cor1_krylov_balanced_conditioning` and its square SPD specialization
     `Papers.arxiv_2511_12802.cor1_krylov_spd_balanced_conditioning`: prove
     `(S * A).rankCondNumber = 1 ≤ (1 + ε) ^ 2 * κ₀ ^ 2`, and when `A` has full column rank
     `r = n` (`1 ≤ n`), show that `M := (S * A)ᵀ * (S * A) = g̃ ^ 2 • 1` is positive definite with
     `M.l2CondNumber = 1` and that both normal-equations CG and LSQR solve the sketched system
     exactly in `k = 1 ≤ 1 + C * log (1 / ε_tol)` step for all `b`, `x₀`, `C ≥ 0`, and
     `ε_tol ∈ (0, 1)`.
   - `Papers.arxiv_2511_12802.cor1_krylov_balanced_gaussian` and
     `Papers.arxiv_2511_12802.cor1_krylov_balanced_countSketch`: instantiate balanced Krylov
     conditioning unconditionally with `Matrix.scaledGaussianMatrixMeasure s m` and
     `Matrix.countSketchMatrixMeasure s m hs_pos`.
   - `Papers.arxiv_2511_12802.cor1_krylov_chebyshev_rate`,
     `Papers.arxiv_2511_12802.cor1_lsqr_chebyshev_rate`, and
     `Papers.arxiv_2511_12802.cor1_krylov_chebyshev_iters`: establish Chebyshev contraction rates
     and explicit `1 + C₁ + C₂ * log (1 / ε_tol)` logarithmic iteration complexity bounds
     controlled solely by `(1 + ε) ^ 2 * κ₀ ^ 2` for CG (energy and residual norms) and LSQR
     (range norm), plus the concrete `Fin 3 × Fin 2` witness
     `Papers.arxiv_2511_12802.cor1_krylov_witness_fin_three_two`.

## Main declarations

- `Papers.arxiv_2511_12802.cor1_sketched_matrix_not_posDef`
- `Papers.arxiv_2511_12802.cor1_cg_zero_steps_fails`
- `Papers.arxiv_2511_12802.cor1_krylov_balanced_conditioning`
- `Papers.arxiv_2511_12802.cor1_krylov_spd_balanced_conditioning`
- `Papers.arxiv_2511_12802.cor1_krylov_balanced_gaussian`
- `Papers.arxiv_2511_12802.cor1_krylov_balanced_countSketch`
- `Papers.arxiv_2511_12802.cor1_krylov_chebyshev_rate`
- `Papers.arxiv_2511_12802.cor1_lsqr_chebyshev_rate`
- `Papers.arxiv_2511_12802.cor1_krylov_chebyshev_iters`
- `Papers.arxiv_2511_12802.cor1_krylov_witness_fin_three_two`

## Source correspondence

- `preprint.tex` (`arXiv:2511.12802v1`), Section 2.1:
  - Corollary 1 (`\label{cor:krylov}`, lines 340–365):
    `Papers.arxiv_2511_12802.cor1_krylov_balanced_conditioning`,
    `Papers.arxiv_2511_12802.cor1_krylov_spd_balanced_conditioning`,
    `Papers.arxiv_2511_12802.cor1_krylov_balanced_gaussian`,
    `Papers.arxiv_2511_12802.cor1_krylov_balanced_countSketch`,
    `Papers.arxiv_2511_12802.cor1_krylov_chebyshev_rate`,
    `Papers.arxiv_2511_12802.cor1_lsqr_chebyshev_rate`,
    `Papers.arxiv_2511_12802.cor1_krylov_chebyshev_iters`.

## Formalization Notes

In `preprint.tex` (`arXiv:2511.12802v1`, Section 2.1, lines 340–365), Corollary 1 cites
`\ref{thm:balancing}` (intended to be
Theorem 1), states that Conjugate Gradients is applied
directly to `S * A` when `A` is square positive definite, prints `κ(S * A) ≤ (1 + ε) ^ 2 * κ₀ ^ 2`,
and writes `k ≤ C * log (1 / ε_tol)` without a `+ 1` / ceiling term. As demonstrated by
`Papers.arxiv_2511_12802.cor1_sketched_matrix_not_posDef` and
`Papers.arxiv_2511_12802.cor1_cg_zero_steps_fails`, `S * A` need not be symmetric or positive
definite (so CG applies to the normal equations `(S * A)ᵀ (S * A) x = (S * A)ᵀ (S b)` while LSQR
applies directly to `S * A`), an additive `+ 1` term is required for small `C * log (1 / ε_tol)`,
and Theorem 1 enforces the sharper identity `(S * A).rankCondNumber = 1`. See
`Papers/arxiv_2511_12802/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2511_12802

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

section CorollaryOneCounterexamples

/-- Counterexample showing that even when `A : Matrix (Fin 2) (Fin 2) ℝ` is symmetric positive
definite (`A = 1`) and `S` is an exact orthogonal isometry (`Sᵀ * S = 1`), `S * A` need not be
symmetric or positive definite. -/
theorem cor1_sketched_matrix_not_posDef :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosDef ∧ Sᵀ * S = 1 ∧ ¬ (S * A).IsHermitian ∧ ¬ (S * A).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  have hA : A.PosDef := Matrix.PosDef.one
  have hS : Sᵀ * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hnotH : ¬ (S * A).IsHermitian := by
    intro h
    have h01 := congr_fun (congr_fun h.eq 0) 1
    simp [A, S] at h01
    norm_num at h01
  exact ⟨A, S, hA, hS, hnotH, fun hpd ↦ hnotH hpd.isHermitian⟩

/-- Counterexample showing that for any `C > 0`, the unshifted bound `k ≤ C * log (1 / ε_tol)`
forces `k = 0` when `ε_tol = exp (-1 / (2 * C)) ∈ (0, 1)`, at which the `0`-th CG iterate has not
reduced the initial residual norm below `ε_tol * ‖b‖₂`. -/
theorem cor1_cg_zero_steps_fails (C : ℝ) (hC : 0 < C) :
    ∃ (ε_tol : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      0 < ε_tol ∧ ε_tol < 1 ∧ A.PosDef ∧ b ≠ 0 ∧
      ∀ k : ℕ, (k : ℝ) ≤ C * Real.log (1 / ε_tol) →
        k = 0 ∧ ε_tol * ‖b - A.toEuclideanLin 0‖ < ‖b - A.toEuclideanLin (A.cgIterate b 0 k)‖ := by
  let ε_tol : ℝ := Real.exp (-1 / (2 * C))
  have hneg : -1 / (2 * C) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hε0 : 0 < ε_tol := Real.exp_pos _
  have hε1 : ε_tol < 1 := Real.exp_lt_one_iff.mpr hneg
  have hlog : C * Real.log (1 / ε_tol) = 1 / 2 := by
    rw [one_div, Real.log_inv, Real.log_exp]
    field_simp [hC.ne']
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hA : A.PosDef := Matrix.PosDef.one
  have hb_norm : ‖b‖ = 1 := by simp [b]
  have hb_ne : b ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hb_norm
    norm_num at hb_norm
  refine ⟨ε_tol, A, b, hε0, hε1, hA, hb_ne, fun k hk ↦ ?_⟩
  rw [hlog] at hk
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
    linarith
  subst hk0
  refine ⟨rfl, ?_⟩
  simp only [cgIterate_zero, map_zero, sub_zero, hb_norm, mul_one]
  exact hε1

end CorollaryOneCounterexamples

section RepairedCorollaryOne

private lemma one_step_cg_lsqr_of_gram_eq_smul_one {s n : ℕ} (hn : 1 ≤ n)
    (L : Matrix (Fin s) (Fin n) ℝ) {g : ℝ} (hg : 0 < g)
    (hM_eq : Lᵀ * L = (g ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let M := Lᵀ * L
    M.PosDef ∧ M.l2CondNumber = 1 ∧
      (∀ (rhs x₀ : EuclideanSpace ℝ (Fin n)),
        M.cgIterate rhs x₀ 1 = M⁻¹.toEuclideanLin rhs) ∧
      (∀ (y : EuclideanSpace ℝ (Fin s)) (x₀ : EuclideanSpace ℝ (Fin n)),
        L.lsqrIterate y x₀ 1 = L.pinv.toEuclideanLin y ∧
          L.IsLeastSquaresSol y (L.lsqrIterate y x₀ 1)) := by
  intro M
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hM_posDef : M.PosDef := by
    rw [show M = (g ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) from hM_eq]
    exact Matrix.PosDef.one.smul (sq_pos_of_pos hg)
  have hM_cond : M.l2CondNumber = 1 := by
    have hL : Lᴴ * L = ((g ^ 2 : ℝ) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hM_eq
    have hcond := l2CondNumber_conjTranspose_mul_self_eq_one_of_eq_smul_one (sq_pos_of_pos hg) hL
    simpa only [conjTranspose_eq_transpose_of_trivial] using hcond
  have hcg_one : ∀ (rhs x₀ : EuclideanSpace ℝ (Fin n)),
      M.cgIterate rhs x₀ 1 = M⁻¹.toEuclideanLin rhs := by
    intro rhs x₀
    have heig : ∀ i : Fin n, IsHermitian.eigenvalues hM_posDef.isHermitian i ∈
        Set.Icc (g ^ 2) (g ^ 2) := fun i ↦ by
      have hMv : ∀ v : EuclideanSpace ℝ (Fin n), M.toEuclideanLin v = (g ^ 2) • v := fun v ↦ by
        rw [show M = g ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) from hM_eq, map_smul]
        simp [toEuclideanLin, toLpLin_one]
      have hx_eig : M.toEuclideanLin (hM_posDef.isHermitian.eigenvectorBasis i) =
          (hM_posDef.isHermitian.eigenvalues i) •
            (hM_posDef.isHermitian.eigenvectorBasis i) := by
        apply WithLp.ofLp_injective 2
        simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul] using
          hM_posDef.isHermitian.mulVec_eigenvectorBasis i
      have hne : hM_posDef.isHermitian.eigenvectorBasis i ≠ 0 := by
        intro h0
        have hn1 := hM_posDef.isHermitian.eigenvectorBasis.norm_eq_one i
        rw [h0, norm_zero] at hn1
        norm_num at hn1
      have heig_val : hM_posDef.isHermitian.eigenvalues i = g ^ 2 :=
        smul_left_injective ℝ hne (hx_eig.symm.trans (hMv _))
      rw [heig_val]
      exact ⟨le_rfl, le_rfl⟩
    have hcg := energyNorm_cgIterate_sub_le_chebyshev hM_posDef (sq_pos_of_pos hg) le_rfl heig
      rhs x₀ 1
    simp only [div_self (sq_pos_of_pos hg).ne', Real.sqrt_one, sub_self, zero_div, pow_one,
      mul_zero, zero_mul] at hcg
    exact sub_eq_zero.mp ((energyNorm_eq_zero_iff hM_posDef).mp
      (le_antisymm hcg (M.energyNorm_nonneg _)))
  have hlsqr_one : ∀ (y : EuclideanSpace ℝ (Fin s)) (x₀ : EuclideanSpace ℝ (Fin n)),
      L.lsqrIterate y x₀ 1 = L.pinv.toEuclideanLin y ∧
        L.IsLeastSquaresSol y (L.lsqrIterate y x₀ 1) := by
    intro y x₀
    have hG : (Lᴴ * L).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hM_posDef
    have hpinv : L.pinv.toEuclideanLin y = ((Lᴴ * L)⁻¹ * Lᴴ).toEuclideanLin y :=
      (isLeastSquaresSol_iff_eq_inv_conjTranspose_mul_self hG).mp (isLeastSquaresSol_pinv L y)
    have h1 : L.lsqrIterate y x₀ 1 = L.pinv.toEuclideanLin y := by
      rw [lsqrIterate_def]
      simp only [conjTranspose_eq_transpose_of_trivial] at hpinv ⊢
      rw [hcg_one (Lᵀ.toEuclideanLin y) x₀, hpinv]
      dsimp only [M]
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    exact ⟨h1, h1.symm ▸ isLeastSquaresSol_pinv L y⟩
  exact ⟨hM_posDef, hM_cond, hcg_one, hlsqr_one⟩

private lemma normalEq_balanced_eq_smul_one {s m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = n)
    {Φ : Matrix (Fin s) (Fin m) ℝ} {ε : ℝ}
    (hΦ : Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε) :
    let B := Φ * A
    let S := B.balancingMatrix * Φ
    ∃ g : ℝ, 0 < g ∧
      (S * A)ᵀ * (S * A) = (g ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      ((S * A)ᵀ * (S * A)).PosDef ∧
      ((S * A)ᵀ * (S * A)).l2CondNumber = 1 := by
  intro B S
  have hBr : B.rank = n := hΦ.rank_mul_eq.trans hAr
  have hB_le : B.rank ≤ min s n :=
    le_min (by simpa using B.rank_le_card_height) (by simpa using B.rank_le_card_width)
  let D_B_raw := (canonicalThinSVD B).prefixCols hB_le
  have hDB_raw_pair := (isOrderedThinSVD_canonicalThinSVD B).isCompactSVD_prefixCols_rank hB_le
  let D_B : CompactSVD s n n := D_B_raw.castRank hBr
  have hDB : D_B.IsCompactSVD B := hDB_raw_pair.1.castRank hBr
  have hDB_pos : ∀ i : Fin n, 0 < D_B.s i := fun i ↦
    hDB_raw_pair.2 (Fin.cast hBr.symm i)
  have hW_eq : B.balancingMatrix = D_B.balancingLeftMatrix := by
    rw [balancingMatrix_def B hB_le]
    exact (CompactSVD.balancingLeftMatrix_castRank hBr D_B_raw).symm
  have hSA_eq : S * A = D_B.balancingLeftMatrix * B := by
    simp only [S, B, hW_eq, Matrix.mul_assoc]
  have hbal_eq : S * A = D_B.U * Matrix.diagonal (fun _ : Fin n ↦ geomMean D_B.s) * D_B.Vᵀ := by
    rw [hSA_eq]
    exact hDB.balancingLeftMatrix_mul_eq hDB_pos
  have hg_pos : 0 < geomMean D_B.s := geomMean_pos hDB_pos
  have hUU : D_B.Uᵀ * D_B.U = 1 := isOrthonormalCols_iff.mp hDB.1
  have hVV : D_B.Vᵀ * D_B.V = 1 := isOrthonormalCols_iff.mp hDB.2.1
  have hVVt : D_B.V * D_B.Vᵀ = 1 := by
    have hinv : D_B.V⁻¹ = D_B.Vᵀ := Matrix.inv_eq_left_inv hVV
    have hdet2 : D_B.Vᵀ.det * D_B.V.det = 1 := by
      rw [← Matrix.det_mul, hVV, Matrix.det_one]
    have hdet1 : D_B.V.det * D_B.Vᵀ.det = 1 := by
      rw [mul_comm, hdet2]
    have hdet : IsUnit D_B.V.det := ⟨⟨D_B.V.det, D_B.Vᵀ.det, hdet1, hdet2⟩, rfl⟩
    rw [← hinv]
    exact Matrix.mul_nonsing_inv D_B.V hdet
  have hdiag : Matrix.diagonal (fun _ : Fin n ↦ geomMean D_B.s) =
      geomMean D_B.s • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hSA_smul : S * A = geomMean D_B.s • (D_B.U * D_B.Vᵀ) := by
    rw [hbal_eq, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hM_eq : (S * A)ᵀ * (S * A) =
      (geomMean D_B.s ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hSA_smul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    congr 1
    calc (D_B.V * D_B.Uᵀ) * (D_B.U * D_B.Vᵀ)
        = D_B.V * ((D_B.Uᵀ * D_B.U) * D_B.Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.one_mul, hVVt]
  obtain ⟨hM_posDef, hM_cond, _, _⟩ :=
    one_step_cg_lsqr_of_gram_eq_smul_one hn (S * A) hg_pos hM_eq
  exact ⟨geomMean D_B.s, hg_pos, hM_eq, hM_posDef, hM_cond⟩

private lemma rank_eq_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A.rank = n := by
  have hinj : Function.Injective A.toEuclideanLin := fun x y hxy ↦ by
    apply WithLp.ofLp_injective 2
    exact hA.mulVec_injective (congrArg (WithLp.ofLp (p := 2)) hxy)
  rw [A.rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_of_inj hinj,
    finrank_euclideanSpace_fin]

private lemma norm_toEuclideanLin_sq_bounds_of_posDef {n : ℕ} [Nonempty (Fin n)]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin v‖ ^ 2 ≤ hM.isHermitian.maxEigenvalue * M.energyNorm v ^ 2 ∧
      hM.isHermitian.minEigenvalue * M.energyNorm v ^ 2 ≤ ‖M.toEuclideanLin v‖ ^ 2 := by
  have hdet : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp hM.isUnit
  have hMinvM : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
    apply WithLp.ofLp_injective 2
    change M⁻¹ *ᵥ (M *ᵥ v.ofLp) = v.ofLp
    rw [mulVec_mulVec, nonsing_inv_mul M hdet, one_mulVec]
  have hre_inner : RCLike.re ⟪M.toEuclideanLin v, M⁻¹.toEuclideanLin (M.toEuclideanLin v)⟫_ℝ =
      M.energyNorm v ^ 2 := by
    rw [hMinvM, real_inner_comm]
    have hnn : 0 ≤ RCLike.re ⟪v, M.toEuclideanLin v⟫_ℝ :=
      (mul_nonneg hM.minEigenvalue_pos.le (sq_nonneg ‖v‖)).trans
        (hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner v)
    rw [M.energyNorm_def, Real.sq_sqrt hnn]
  obtain ⟨hlo, hhi⟩ := hM.inv_quadratic_bounds (M.toEuclideanLin v)
  rw [hre_inner] at hlo hhi
  rw [hM.posSemidef.l2_opNorm_eq_maxEigenvalue] at hlo
  have hmin_pos : 0 < hM.isHermitian.minEigenvalue := hM.minEigenvalue_pos
  have hmax_pos : 0 < hM.isHermitian.maxEigenvalue :=
    hmin_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hlo hmax_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hmax_pos.ne', one_mul] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hhi hmin_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hmin_pos.ne', one_mul] at hmul

/-- **Balanced Sketch Conditioning and Exact 1-Step Normal-Equations CG and LSQR**: for `1 ≤ r`,
`A.rank = r`, `A.rankCondNumber ≤ κ₀` (`1 ≤ κ₀`), and any `(r, ε, δ)`-oblivious subspace embedding
`μ`, with `μ`-probability at least `1 - δ` over `Φ`, the balanced sketch
`S := (Φ * A).balancingMatrix * Φ` satisfies `(S * A).rankCondNumber = 1` (hence
`≤ (1 + ε) ^ 2 * κ₀ ^ 2`). Furthermore, when `A` has full column rank `r = n`, the normal-equations
matrix `M := (S * A)ᵀ * (S * A)` is positive definite with `M.l2CondNumber = 1`, and both
normal-equations Conjugate Gradients and LSQR solve the sketched least-squares problem exactly in
`k = 1 ≤ 1 + C * log (1 / ε_tol)` step for every `b`, `x₀`, `C ≥ 0`, and `ε_tol ∈ (0, 1)`. -/
theorem cor1_krylov_balanced_conditioning {s m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {ε δ : ℝ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) :
    1 - δ ≤ μ.real {Φ : Matrix (Fin s) (Fin m) ℝ |
      let B := Φ * A
      let S := B.balancingMatrix * Φ
      (S * A).rank = r ∧
        (S * A).rankCondNumber = 1 ∧
        (S * A).rankCondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2 ∧
        (r = n →
          let M := (S * A)ᵀ * (S * A)
          M.PosDef ∧ M.l2CondNumber = 1 ∧
            ∀ (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
              (C ε_tol : ℝ), 0 ≤ C → 0 < ε_tol → ε_tol < 1 →
              1 ≤ 1 + C * Real.log (1 / ε_tol) ∧
                M.cgIterate ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) x₀ 1 =
                  M⁻¹.toEuclideanLin ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) ∧
                (S * A).lsqrIterate (S.toEuclideanLin b) x₀ 1 =
                  (S * A).pinv.toEuclideanLin (S.toEuclideanLin b) ∧
                (S * A).IsLeastSquaresSol (S.toEuclideanLin b)
                  ((S * A).lsqrIterate (S.toEuclideanLin b) x₀ 1))} := by
  have := hμ.isProbabilityMeasure
  have hrankW : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = r := by
    rw [← A.rank_eq_finrank_range_toEuclideanLin, hAr]
  refine (hμ.prob_subspace_ge hrankW).trans (measureReal_mono fun Φ hΦ ↦ ?_)
  have hbal := hΦ.balancing_spectral_and_perturbation hr hAr hκ₀ hcond
  have h1_le : (1 : ℝ) ≤ (1 + ε) ^ 2 * κ₀ ^ 2 := by
    have h1e : 1 ≤ 1 + ε := by linarith [hΦ.nonneg]
    have h1e_sq : 1 ≤ (1 + ε) ^ 2 := by nlinarith
    have hκ_sq : 1 ≤ κ₀ ^ 2 := by nlinarith
    nlinarith
  refine ⟨hbal.1, hbal.2.1, hbal.2.1.symm ▸ h1_le, ?_⟩
  rintro rfl
  obtain ⟨g, hg_pos, hM_eq, -, -⟩ := normalEq_balanced_eq_smul_one hr hAr hΦ
  obtain ⟨hM_posDef, hM_cond, hcg_one, hlsqr_one⟩ :=
    one_step_cg_lsqr_of_gram_eq_smul_one hr _ hg_pos hM_eq
  refine ⟨hM_posDef, hM_cond, fun b x₀ C ε_tol hC hε0 hε1 ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (1 / ε_tol) :=
    Real.log_nonneg ((one_le_div hε0).mpr hε1.le)
  refine ⟨by linarith [mul_nonneg hC hlog_nn],
    hcg_one _ x₀, (hlsqr_one _ x₀).1, (hlsqr_one _ x₀).2⟩

/-- **Square SPD Specialization of Balanced Krylov Conditioning**: when
`A : Matrix (Fin n) (Fin n) ℝ` (`1 ≤ n`) is symmetric positive definite (`A.PosDef`) with
`A.l2CondNumber ≤ κ₀` (`1 ≤ κ₀`), `A.rank = n` holds automatically and with `μ`-probability at least
`1 - δ`, the balanced sketch `S := (Φ * A).balancingMatrix * Φ` achieves
`(S * A).rankCondNumber = 1 ≤ (1 + ε) ^ 2 * κ₀ ^ 2`, normal-equations `M.PosDef` and
`M.l2CondNumber = 1`, and exact 1-step convergence for both normal-equations Conjugate Gradients and
LSQR. -/
theorem cor1_krylov_spd_balanced_conditioning {s n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.l2CondNumber ≤ κ₀) {ε δ : ℝ} {μ : Measure (Matrix (Fin s) (Fin n) ℝ)}
    (hμ : IsObliviousSubspaceEmbedding μ n ε δ) :
    1 - δ ≤ μ.real {Φ : Matrix (Fin s) (Fin n) ℝ |
      let B := Φ * A
      let S := B.balancingMatrix * Φ
      let M := (S * A)ᵀ * (S * A)
      (S * A).rank = n ∧
        (S * A).rankCondNumber = 1 ∧
        (S * A).rankCondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2 ∧
        M.PosDef ∧ M.l2CondNumber = 1 ∧
          ∀ (b x₀ : EuclideanSpace ℝ (Fin n)) (C ε_tol : ℝ),
            0 ≤ C → 0 < ε_tol → ε_tol < 1 →
            1 ≤ 1 + C * Real.log (1 / ε_tol) ∧
              M.cgIterate ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) x₀ 1 =
                M⁻¹.toEuclideanLin ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) ∧
              (S * A).lsqrIterate (S.toEuclideanLin b) x₀ 1 =
                (S * A).pinv.toEuclideanLin (S.toEuclideanLin b) ∧
              (S * A).IsLeastSquaresSol (S.toEuclideanLin b)
                ((S * A).lsqrIterate (S.toEuclideanLin b) x₀ 1)} := by
  have := hμ.isProbabilityMeasure
  have hAr : A.rank = n := rank_eq_of_posDef hA
  have hcond' : A.rankCondNumber ≤ κ₀ :=
    (rankCondNumber_eq_l2CondNumber_of_isUnit hA.isUnit).trans_le hcond
  refine (cor1_krylov_balanced_conditioning hn hAr hκ₀ hcond' hμ).trans
    (measureReal_mono fun Φ hΦ ↦ ?_)
  rcases hΦ with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4 rfl⟩

/-- **Gaussian Instantiation of Balanced Krylov Conditioning**: unconditional version using
`Matrix.scaledGaussianMatrixMeasure s m` for `s ≥ 96 * ε⁻¹ ^ 2 * r * log (r / δ)`,
`0 < ε < 1 / 4`, `0 < δ < 1 / 10`. -/
theorem cor1_krylov_balanced_gaussian {s m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hs : 96 * ε⁻¹ ^ 2 * (r : ℝ) * Real.log ((r : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ ≤ (scaledGaussianMatrixMeasure s m).real {Φ : Matrix (Fin s) (Fin m) ℝ |
      let B := Φ * A
      let S := B.balancingMatrix * Φ
      (S * A).rank = r ∧
        (S * A).rankCondNumber = 1 ∧
        (S * A).rankCondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2 ∧
        (r = n →
          let M := (S * A)ᵀ * (S * A)
          M.PosDef ∧ M.l2CondNumber = 1 ∧
            ∀ (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
              (C ε_tol : ℝ), 0 ≤ C → 0 < ε_tol → ε_tol < 1 →
              1 ≤ 1 + C * Real.log (1 / ε_tol) ∧
                M.cgIterate ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) x₀ 1 =
                  M⁻¹.toEuclideanLin ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) ∧
                (S * A).lsqrIterate (S.toEuclideanLin b) x₀ 1 =
                  (S * A).pinv.toEuclideanLin (S.toEuclideanLin b) ∧
                (S * A).IsLeastSquaresSol (S.toEuclideanLin b)
                  ((S * A).lsqrIterate (S.toEuclideanLin b) x₀ 1))} :=
  cor1_krylov_balanced_conditioning hr hAr hκ₀ hcond
    (isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure hr hε0
      (hε1.trans (by norm_num)) hδ0 hδ1 hs)

/-- **CountSketch Instantiation of Balanced Krylov Conditioning**: unconditional 1-sparse
CountSketch version using `Matrix.countSketchMatrixMeasure s m hs_pos` for
`s ≥ 2 * r ^ 2 / (ε ^ 2 * δ)`, `0 < ε < 1 / 4`, `0 < δ < 1 / 10`. -/
theorem cor1_krylov_balanced_countSketch {s m n r : ℕ} (hs_pos : 0 < s) (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hs : 2 * (r : ℝ) ^ 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (countSketchMatrixMeasure s m hs_pos).real {Φ : Matrix (Fin s) (Fin m) ℝ |
      let B := Φ * A
      let S := B.balancingMatrix * Φ
      (S * A).rank = r ∧
        (S * A).rankCondNumber = 1 ∧
        (S * A).rankCondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2 ∧
        (r = n →
          let M := (S * A)ᵀ * (S * A)
          M.PosDef ∧ M.l2CondNumber = 1 ∧
            ∀ (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
              (C ε_tol : ℝ), 0 ≤ C → 0 < ε_tol → ε_tol < 1 →
              1 ≤ 1 + C * Real.log (1 / ε_tol) ∧
                M.cgIterate ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) x₀ 1 =
                  M⁻¹.toEuclideanLin ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) ∧
                (S * A).lsqrIterate (S.toEuclideanLin b) x₀ 1 =
                  (S * A).pinv.toEuclideanLin (S.toEuclideanLin b) ∧
                (S * A).IsLeastSquaresSol (S.toEuclideanLin b)
                  ((S * A).lsqrIterate (S.toEuclideanLin b) x₀ 1))} :=
  cor1_krylov_balanced_conditioning hr hAr hκ₀ hcond
    (PaperLib.Matrix.isObliviousSubspaceEmbedding_countSketchMatrixMeasure hs_pos hε0
      (hε1.trans (by norm_num)) hδ0 (hδ1.le.trans (by norm_num)) hs)

/-- **Chebyshev CG Contraction Rate Controlled by `(1 + ε) ^ 2 * κ₀ ^ 2`**: for any positive
definite matrix `M` with `M.l2CondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2` (`0 ≤ ε`, `1 ≤ κ₀`), the `k`-th
Conjugate Gradient iterate contracts in `M`-energy norm at a rate depending solely on `ε` and `κ₀`.
-/
theorem cor1_krylov_chebyshev_rate {n : ℕ} [Nonempty (Fin n)] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {ε κ₀ : ℝ} (hε : 0 ≤ ε) (hκ₀ : 1 ≤ κ₀)
    (hcond : M.l2CondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let κ := (1 + ε) ^ 2 * κ₀ ^ 2
    M.energyNorm (M.cgIterate b x₀ k - M⁻¹.toEuclideanLin b) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k *
        M.energyNorm (x₀ - M⁻¹.toEuclideanLin b) := by
  intro κ
  have h1e : 1 ≤ 1 + ε := by linarith
  have h1e_sq : 1 ≤ (1 + ε) ^ 2 := by nlinarith
  have hκ_sq : 1 ≤ κ₀ ^ 2 := by nlinarith
  have hκ_ge : 1 ≤ κ := by nlinarith
  have hs_ge : 1 ≤ Real.sqrt κ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hκ_ge
  have hratio_le :
      (Real.sqrt M.l2CondNumber - 1) / (Real.sqrt M.l2CondNumber + 1) ≤
        (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by
    have hsqrt_le : Real.sqrt M.l2CondNumber ≤ Real.sqrt κ := Real.sqrt_le_sqrt hcond
    have hs1 : 0 < Real.sqrt M.l2CondNumber + 1 := by positivity
    have hs2 : 0 < Real.sqrt κ + 1 := by linarith
    rw [div_le_div_iff₀ hs1 hs2]
    nlinarith
  have hratio_nn : 0 ≤ (Real.sqrt M.l2CondNumber - 1) / (Real.sqrt M.l2CondNumber + 1) := by
    have h1_le_sqrt : 1 ≤ Real.sqrt M.l2CondNumber := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hM.one_le_l2CondNumber
    exact div_nonneg (sub_nonneg.mpr h1_le_sqrt) (by positivity)
  have hpow := pow_le_pow_left₀ hratio_nn hratio_le k
  exact (energyNorm_cgIterate_sub_le_l2CondNumber hM b x₀ k).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two)
      (M.energyNorm_nonneg _))

/-- **Chebyshev LSQR Contraction Rate Controlled by `(1 + ε) ^ 2 * κ₀ ^ 2`**: for any
full-column-rank matrix `A` (`(Aᵀ * A).PosDef`) with `(Aᵀ * A).l2CondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2`
(`0 ≤ ε`, `1 ≤ κ₀`), the `k`-th LSQR iterate contracts in normal-range norm `‖A (x_k - x_⋆)‖` at a
rate depending solely on `ε` and `κ₀`. -/
theorem cor1_lsqr_chebyshev_rate {m n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : (Aᵀ * A).PosDef) {ε κ₀ : ℝ} (hε : 0 ≤ ε) (hκ₀ : 1 ≤ κ₀)
    (hcond : (Aᵀ * A).l2CondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2)
    (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let κ := (1 + ε) ^ 2 * κ₀ ^ 2
    ‖A.toEuclideanLin (A.lsqrIterate b x₀ k - A.pinv.toEuclideanLin b)‖ ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k *
        ‖A.toEuclideanLin (x₀ - A.pinv.toEuclideanLin b)‖ := by
  intro κ
  have h1e : 1 ≤ 1 + ε := by linarith
  have h1e_sq : 1 ≤ (1 + ε) ^ 2 := by nlinarith
  have hκ_sq : 1 ≤ κ₀ ^ 2 := by nlinarith
  have hκ_ge : 1 ≤ κ := by nlinarith
  have hA' : (Aᴴ * A).PosDef := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA
  have hcond' : (Aᴴ * A).l2CondNumber ≤ κ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hcond
  have h1_le_G : 1 ≤ (Aᴴ * A).l2CondNumber := hA'.one_le_l2CondNumber
  have hs_ge : 1 ≤ Real.sqrt κ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hκ_ge
  have hratio_le :
      (Real.sqrt (Aᴴ * A).l2CondNumber - 1) / (Real.sqrt (Aᴴ * A).l2CondNumber + 1) ≤
        (Real.sqrt κ - 1) / (Real.sqrt κ + 1) := by
    have hsqrt_le : Real.sqrt (Aᴴ * A).l2CondNumber ≤ Real.sqrt κ := Real.sqrt_le_sqrt hcond'
    have hs1 : 0 < Real.sqrt (Aᴴ * A).l2CondNumber + 1 := by positivity
    have hs2 : 0 < Real.sqrt κ + 1 := by linarith
    rw [div_le_div_iff₀ hs1 hs2]
    nlinarith
  have hratio_nn :
      0 ≤ (Real.sqrt (Aᴴ * A).l2CondNumber - 1) / (Real.sqrt (Aᴴ * A).l2CondNumber + 1) := by
    have h1_le_sqrt : 1 ≤ Real.sqrt (Aᴴ * A).l2CondNumber := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1_le_G
    exact div_nonneg (sub_nonneg.mpr h1_le_sqrt) (by positivity)
  have hpow := pow_le_pow_left₀ hratio_nn hratio_le k
  exact (norm_toEuclideanLin_lsqrIterate_sub_le_l2CondNumber hA' b x₀ k).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) (norm_nonneg _))

/-- **Logarithmic Krylov Iteration Complexity Controlled by `(1 + ε) ^ 2 * κ₀ ^ 2`**: given `0 ≤ ε`
and `1 ≤ κ₀`, there exist constants `C₁, C₂ ≥ 0` depending solely on `ε` and `κ₀` (independent of
dimension or actual condition number) such that for every target tolerance `ε_tol ∈ (0, 1)`, at most
`1 + C₁ + C₂ * log (1 / ε_tol)` iterations suffice for:
1. Conjugate Gradients on any SPD `M` with `M.l2CondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2` to achieve both
   `M`-energy relative error `≤ ε_tol` and Euclidean residual contraction
   `‖b - M x_k‖ ≤ ε_tol * ‖b - M x₀‖`; and
2. LSQR on any full-column-rank `A` (`(Aᵀ * A).PosDef`) with
   `(Aᵀ * A).l2CondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2` to achieve range-norm contraction
   `‖A (x_k - x_⋆)‖ ≤ ε_tol * ‖A (x₀ - x_⋆)‖`. -/
theorem cor1_krylov_chebyshev_iters {ε κ₀ : ℝ} (hε : 0 ≤ ε) (hκ₀ : 1 ≤ κ₀) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ {n : ℕ} [Nonempty (Fin n)] {M : Matrix (Fin n) (Fin n) ℝ},
        M.PosDef → M.l2CondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2 →
        ∀ (b x₀ : EuclideanSpace ℝ (Fin n)) {ε_tol : ℝ},
          0 < ε_tol → ε_tol < 1 →
          ∃ k : ℕ, (k : ℝ) ≤ 1 + C₁ + C₂ * Real.log (1 / ε_tol) ∧
            M.energyNorm (M.cgIterate b x₀ k - M⁻¹.toEuclideanLin b) ≤
              ε_tol * M.energyNorm (x₀ - M⁻¹.toEuclideanLin b) ∧
            ‖b - M.toEuclideanLin (M.cgIterate b x₀ k)‖ ≤
              ε_tol * ‖b - M.toEuclideanLin x₀‖) ∧
      (∀ {m n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin m) (Fin n) ℝ},
        (Aᵀ * A).PosDef → (Aᵀ * A).l2CondNumber ≤ (1 + ε) ^ 2 * κ₀ ^ 2 →
        ∀ (b : EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n)) {ε_tol : ℝ},
          0 < ε_tol → ε_tol < 1 →
          ∃ k : ℕ, (k : ℝ) ≤ 1 + C₁ + C₂ * Real.log (1 / ε_tol) ∧
            ‖A.toEuclideanLin (A.lsqrIterate b x₀ k - A.pinv.toEuclideanLin b)‖ ≤
              ε_tol * ‖A.toEuclideanLin (x₀ - A.pinv.toEuclideanLin b)‖) := by
  set κ : ℝ := (1 + ε) ^ 2 * κ₀ ^ 2
  have h1e : 1 ≤ 1 + ε := by linarith
  have h1e_sq : 1 ≤ (1 + ε) ^ 2 := by nlinarith
  have hκ_sq : 1 ≤ κ₀ ^ 2 := by nlinarith
  have hκ_ge : 1 ≤ κ := by nlinarith
  set s : ℝ := Real.sqrt κ
  have hs_ge : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hκ_ge
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge
  have hs_sq : s ^ 2 = κ := Real.sq_sqrt (zero_le_one.trans hκ_ge)
  set C₁ : ℝ := (s / 2) * Real.log (2 * s)
  set C₂ : ℝ := s / 2
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg (div_nonneg hs_pos.le zero_le_two) (Real.log_nonneg (by linarith))
  have hC₂_nn : 0 ≤ C₂ := div_nonneg hs_pos.le zero_le_two
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, ?_, ?_⟩
  · intro n _ M hM hcond b x₀ ε_tol hε0 hε1
    have hlog_pos : 0 < Real.log (2 * s / ε_tol) :=
      Real.log_pos ((one_lt_div hε0).mpr (by linarith))
    set T : ℝ := (s / 2) * Real.log (2 * s / ε_tol)
    have hT_nn : 0 ≤ T := mul_nonneg (div_nonneg hs_pos.le zero_le_two) hlog_pos.le
    have hT_eq : T = C₁ + C₂ * Real.log (1 / ε_tol) := by
      have hlog_mul : Real.log (2 * s / ε_tol) = Real.log (2 * s) + Real.log (1 / ε_tol) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        ring
      simp only [T, C₁, C₂, hlog_mul]
      ring
    set k : ℕ := Nat.ceil T
    have hk_le : (k : ℝ) ≤ 1 + C₁ + C₂ * Real.log (1 / ε_tol) := by
      linarith [Nat.ceil_lt_add_one hT_nn, hT_eq]
    have hk_ge : T ≤ (k : ℝ) := Nat.le_ceil T
    have hlog_le : Real.log (2 * s / ε_tol) ≤ (2 * (k : ℝ)) / s := by
      have hmul := mul_le_mul_of_nonneg_left hk_ge (div_nonneg zero_le_two hs_pos.le)
      refine le_trans ?_ hmul |>.trans_eq (by ring)
      dsimp only [T]
      exact le_of_eq (by field_simp [hs_pos.ne'])
    have hexp_arg : -(2 * (k : ℝ)) / s ≤ Real.log (ε_tol / (2 * s)) := by
      have hneg_log : -Real.log (2 * s / ε_tol) = Real.log (ε_tol / (2 * s)) := by
        rw [← Real.log_inv, inv_div]
      linarith [show -(2 * (k : ℝ)) / s = -((2 * (k : ℝ)) / s) by ring]
    have hexp_le : Real.exp (-(2 * (k : ℝ)) / s) ≤ ε_tol / (2 * s) :=
      (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (by positivity))
    have hrate_s : 2 * ((s - 1) / (s + 1)) ^ k ≤ ε_tol / s := by
      calc 2 * ((s - 1) / (s + 1)) ^ k
          ≤ 2 * Real.exp (-(2 * (k : ℝ)) / s) :=
            mul_le_mul_of_nonneg_left (Real.sub_one_div_add_one_pow_le_exp hs_ge k) zero_le_two
        _ ≤ 2 * (ε_tol / (2 * s)) := mul_le_mul_of_nonneg_left hexp_le zero_le_two
        _ = ε_tol / s := by field_simp [hs_pos.ne']
    have hrate_eps : 2 * ((s - 1) / (s + 1)) ^ k ≤ ε_tol :=
      hrate_s.trans (div_le_self hε0.le hs_ge)
    set x_star : EuclideanSpace ℝ (Fin n) := M⁻¹.toEuclideanLin b
    set e_k : EuclideanSpace ℝ (Fin n) := M.cgIterate b x₀ k - x_star
    set e_0 : EuclideanSpace ℝ (Fin n) := x₀ - x_star
    have hek_s : M.energyNorm e_k ≤ (ε_tol / s) * M.energyNorm e_0 :=
      (PaperLib.Matrix.cgIterate_energyNorm_rel_error_le_of_cond_le hM hcond b x₀ k).trans
        (mul_le_mul_of_nonneg_right hrate_s (M.energyNorm_nonneg _))
    have hek_eps : M.energyNorm e_k ≤ ε_tol * M.energyNorm e_0 :=
      (PaperLib.Matrix.cgIterate_energyNorm_rel_error_le_of_cond_le hM hcond b x₀ k).trans
        (mul_le_mul_of_nonneg_right hrate_eps (M.energyNorm_nonneg _))
    have hdet : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp hM.isUnit
    have hMx : M.toEuclideanLin x_star = b := by
      apply WithLp.ofLp_injective 2
      change M *ᵥ (M⁻¹ *ᵥ b.ofLp) = b.ofLp
      rw [mulVec_mulVec, mul_nonsing_inv M hdet, one_mulVec]
    have hres_k : ‖b - M.toEuclideanLin (M.cgIterate b x₀ k)‖ = ‖M.toEuclideanLin e_k‖ := by
      calc ‖b - M.toEuclideanLin (M.cgIterate b x₀ k)‖
          = ‖M.toEuclideanLin x_star - M.toEuclideanLin (M.cgIterate b x₀ k)‖ := by rw [hMx]
        _ = ‖M.toEuclideanLin (x_star - M.cgIterate b x₀ k)‖ := by rw [← map_sub]
        _ = ‖M.toEuclideanLin (-e_k)‖ := by simp only [e_k, neg_sub]
        _ = ‖M.toEuclideanLin e_k‖ := by rw [map_neg, norm_neg]
    have hres_0 : ‖b - M.toEuclideanLin x₀‖ = ‖M.toEuclideanLin e_0‖ := by
      rw [← hMx, ← map_sub, show x_star - x₀ = -e_0 by simp [e_0], map_neg, norm_neg]
    obtain ⟨hupper_k, _⟩ := norm_toEuclideanLin_sq_bounds_of_posDef hM e_k
    obtain ⟨_, hlower_0⟩ := norm_toEuclideanLin_sq_bounds_of_posDef hM e_0
    have hek_sq : M.energyNorm e_k ^ 2 ≤ (ε_tol ^ 2 / κ) * M.energyNorm e_0 ^ 2 := by
      have hsq := pow_le_pow_left₀ (M.energyNorm_nonneg e_k) hek_s 2
      rw [mul_pow, div_pow, hs_sq] at hsq
      exact hsq
    have hmin_pos : 0 < hM.isHermitian.minEigenvalue := hM.minEigenvalue_pos
    have hmax_div_le : hM.isHermitian.maxEigenvalue / κ ≤ hM.isHermitian.minEigenvalue := by
      have hcond_eq : hM.isHermitian.maxEigenvalue / hM.isHermitian.minEigenvalue ≤ κ := by
        rwa [← hM.l2CondNumber_eq_div_eigenvalues]
      have hmul := mul_le_mul_of_nonneg_right hcond_eq hmin_pos.le
      rw [div_mul_cancel₀ _ hmin_pos.ne'] at hmul
      exact (div_le_iff₀ (zero_lt_one.trans_le hκ_ge)).mpr (by rwa [mul_comm])
    have hres_sq : ‖M.toEuclideanLin e_k‖ ^ 2 ≤ (ε_tol * ‖M.toEuclideanLin e_0‖) ^ 2 := by
      calc ‖M.toEuclideanLin e_k‖ ^ 2
          ≤ hM.isHermitian.maxEigenvalue * M.energyNorm e_k ^ 2 := hupper_k
        _ ≤ hM.isHermitian.maxEigenvalue * ((ε_tol ^ 2 / κ) * M.energyNorm e_0 ^ 2) :=
            mul_le_mul_of_nonneg_left hek_sq
              (hmin_pos.le.trans hM.isHermitian.minEigenvalue_le_maxEigenvalue)
        _ = ε_tol ^ 2 * ((hM.isHermitian.maxEigenvalue / κ) * M.energyNorm e_0 ^ 2) := by ring
        _ ≤ ε_tol ^ 2 * (hM.isHermitian.minEigenvalue * M.energyNorm e_0 ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hmax_div_le (sq_nonneg _)) (sq_nonneg _)
        _ ≤ ε_tol ^ 2 * ‖M.toEuclideanLin e_0‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hlower_0 (sq_nonneg _)
        _ = (ε_tol * ‖M.toEuclideanLin e_0‖) ^ 2 := by ring
    have hres_le : ‖M.toEuclideanLin e_k‖ ≤ ε_tol * ‖M.toEuclideanLin e_0‖ :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε0.le (norm_nonneg _))).mp hres_sq
    rw [← hres_k, ← hres_0] at hres_le
    exact ⟨k, hk_le, hek_eps, hres_le⟩
  · intro m n _ A hA hcond b x₀ ε_tol hε0 hε1
    have hA' : (Aᴴ * A).PosDef := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA
    have hcond' : (Aᴴ * A).l2CondNumber ≤ κ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hcond
    obtain ⟨k, hk_le, hnorm_le⟩ :=
      PaperLib.Matrix.lsqrIterate_norm_le_of_log_add_one hA' hcond' b x₀ hε0 hε1
    have hlog_le : Real.log (2 / ε_tol) ≤ Real.log (2 * s / ε_tol) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hε0.le)
    have hT_eq : (s / 2) * Real.log (2 * s / ε_tol) = C₁ + C₂ * Real.log (1 / ε_tol) := by
      have hlog_mul : Real.log (2 * s / ε_tol) = Real.log (2 * s) + Real.log (1 / ε_tol) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        ring
      simp only [C₁, C₂, hlog_mul]
      ring
    have hmul : (s / 2) * Real.log (2 / ε_tol) ≤ (s / 2) * Real.log (2 * s / ε_tol) :=
      mul_le_mul_of_nonneg_left hlog_le (div_nonneg hs_pos.le zero_le_two)
    have hk_bound : (k : ℝ) ≤ 1 + C₁ + C₂ * Real.log (1 / ε_tol) := by
      calc (k : ℝ)
          ≤ 1 + (s / 2) * Real.log (2 / ε_tol) := hk_le
        _ ≤ 1 + (s / 2) * Real.log (2 * s / ε_tol) := add_le_add le_rfl hmul
        _ = 1 + C₁ + C₂ * Real.log (1 / ε_tol) := by rw [hT_eq]; ring
    exact ⟨k, hk_bound, hnorm_le⟩

/-- Concrete `Fin 3 × Fin 2` witness for balanced normal-equations Krylov conditioning: the
balanced sketch gives `(S * A).rankCondNumber = 1`, `M = (S * A)ᵀ * (S * A) = 3 • 1` (`PosDef`,
`l2CondNumber = 1`), exact 1-step CG and LSQR solutions of `M x = (S * A)ᵀ (S b)`, and an
explicit instantiation of `cor1_krylov_chebyshev_iters`. -/
theorem cor1_krylov_witness_fin_three_two :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (Φ : Matrix (Fin 2) (Fin 3) ℝ),
      A.rank = 2 ∧
      A.rankCondNumber = 3 ∧
      let S := (Φ * A).balancingMatrix * Φ
      (S * A).rankCondNumber = 1 ∧
      ((S * A)ᵀ * (S * A)).PosDef ∧
      ((S * A)ᵀ * (S * A)).l2CondNumber = 1 ∧
      (∀ (b : EuclideanSpace ℝ (Fin 3)),
        ((S * A)ᵀ * (S * A)).cgIterate ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) 0 1 =
          ((S * A)ᵀ * (S * A))⁻¹.toEuclideanLin
            ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) ∧
        (S * A).lsqrIterate (S.toEuclideanLin b) 0 1 =
          (S * A).pinv.toEuclideanLin (S.toEuclideanLin b) ∧
        (S * A).IsLeastSquaresSol (S.toEuclideanLin b)
          ((S * A).lsqrIterate (S.toEuclideanLin b) 0 1)) ∧
      (∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        ∀ (b : EuclideanSpace ℝ (Fin 3)),
          ∃ k : ℕ, (k : ℝ) ≤ 1 + C₁ + C₂ * Real.log (1 / (1 / 4 : ℝ)) ∧
            ((S * A)ᵀ * (S * A)).energyNorm
              (((S * A)ᵀ * (S * A)).cgIterate
                ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) 0 k -
                ((S * A)ᵀ * (S * A))⁻¹.toEuclideanLin
                  ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b))) ≤
              (1 / 4 : ℝ) * ((S * A)ᵀ * (S * A)).energyNorm
                (0 - ((S * A)ᵀ * (S * A))⁻¹.toEuclideanLin
                  ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b))) ∧
            ‖(S * A).toEuclideanLin
              ((S * A).lsqrIterate (S.toEuclideanLin b) 0 k -
                (S * A).pinv.toEuclideanLin (S.toEuclideanLin b))‖ ≤
              (1 / 4 : ℝ) * ‖(S * A).toEuclideanLin
                (0 - (S * A).pinv.toEuclideanLin (S.toEuclideanLin b))‖) := by
  obtain ⟨A, Φ, hAr, hAcond, hΦ, -, hScond⟩ :=
    exists_balancing_spectral_and_perturbation_fin_three_two
  obtain ⟨g, hg_pos, hM_eq, -, -⟩ := normalEq_balanced_eq_smul_one (by omega) hAr hΦ
  obtain ⟨hM_posDef, hM_cond, hcg_one, hlsqr_one⟩ :=
    one_step_cg_lsqr_of_gram_eq_smul_one (by omega) _ hg_pos hM_eq
  obtain ⟨C₁, C₂, hC₁, hC₂, _, _⟩ :=
    cor1_krylov_chebyshev_iters (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 : ℝ) ≤ 3)
  let S := (Φ * A).balancingMatrix * Φ
  let M := (S * A)ᵀ * (S * A)
  refine ⟨A, Φ, hAr, hAcond, hScond, hM_posDef, hM_cond,
    fun b ↦ ⟨hcg_one _ 0, (hlsqr_one _ 0).1, (hlsqr_one _ 0).2⟩,
    ⟨C₁, C₂, hC₁, hC₂, fun b ↦ ?_⟩⟩
  have hlog_nn : 0 ≤ Real.log (1 / (1 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
  have h1_le : ((1 : ℕ) : ℝ) ≤ 1 + C₁ + C₂ * Real.log (1 / (1 / 4 : ℝ)) := by
    norm_num
    linarith [mul_nonneg hC₂ hlog_nn]
  refine ⟨1, h1_le, ?_, ?_⟩
  · rw [hcg_one ((S * A)ᵀ.toEuclideanLin (S.toEuclideanLin b)) 0, sub_self, energyNorm_zero_right]
    exact mul_nonneg (by norm_num) (M.energyNorm_nonneg _)
  · rw [(hlsqr_one (S.toEuclideanLin b) 0).1, sub_self, map_zero, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)

end RepairedCorollaryOne

end Papers.arxiv_2511_12802
