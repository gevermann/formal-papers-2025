module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Aritra Mitra, Lintao Ye,
   Vijay Gupta, "Power-Constrained Policy Gradient Methods for LQR", arXiv:2507.15806,
   https://arxiv.org/abs/2507.15806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_15806.LQRSublevel

import Mathlib.Analysis.Matrix.Order

/-!
# LQR Local Smoothness, Polyak–Łojasiewicz Domination, Benchmark, and Counterexamples

This module completes the sublevel landscape regularity theory of the infinite-horizon
discrete-time LQR objective by proving local $(L, D)$-gradient Lipschitz smoothness and the
Polyak–Łojasiewicz gradient-domination inequality over $\mathcal{K}(\bar{J})$, together with a
controllable two-state benchmark witness and two-dimensional counterexamples documenting two minor
typographical discrepancies in `arXiv:2507.15806v1`, proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2507_15806.norm_lqrGrad_sub_le_lqrSmoothConst`: local $(L, D)$-gradient Lipschitz
  smoothness over $\mathcal{K}(\bar{J})$.
- `Papers.arxiv_2507_15806.lqrPLConst_mul_sub_le_norm_lqrGrad_sq`: Polyak–Łojasiewicz
  gradient-domination inequality over $\mathcal{K}(\bar{J})$.
- `Papers.arxiv_2507_15806.lqrCost_landscape_properties`: combined sublevel contraction, policy
  norm, gradient norm, local smoothness, and Polyak–Łojasiewicz regularity theorem.
- `Papers.arxiv_2507_15806.exists_isLQRParamBound_fin_two`: concrete controllable two-dimensional
  benchmark instance with strictly positive suboptimality gap.
- `Papers.arxiv_2507_15806.counterexample_stationaryCov_transpose_fin_two`,
  `Papers.arxiv_2507_15806.counterexample_norm_pow_closedLoop_fin_two`: concrete two-dimensional
  controllable counterexamples to the printed stationary covariance transpose order and norm-power
  contraction formula (see `README.md` Formalization Notes).

## Source correspondence

- `arXiv:2507.15806v1`, Section IV, Lemma 1(c)–(d):
  `norm_lqrGrad_sub_le_lqrSmoothConst`, `lqrPLConst_mul_sub_le_norm_lqrGrad_sq`,
  `lqrCost_landscape_properties`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_15806

/-! ### Local gradient smoothness and Polyak–Łojasiewicz domination -/

section SublevelRegularity

variable {n m : ℕ}

private lemma posSemidef_of_isSymm_of_quad_nonneg {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsSymm) (h : ∀ x : Fin k → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma quad_nonneg_of_posSemidef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (x : Fin k → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma posSemidef_mul_transpose_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {S : Matrix (Fin l) (Fin l) ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  simpa using posSemidef_transpose_mul_mul Mᵀ hS

private lemma trace_mul_transpose_self_eq_norm_sq {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) :
    (M * Mᵀ).trace = ‖M‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, trace_transpose_mul_self_eq_norm_sq]

private lemma norm_lqrStateCov_sub_le {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K K' : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar)
    (hdist : ‖K' - K‖ ≤ lqrSmoothRadius β₀ σ_w ψ J_bar) :
    ‖lqrStateCov A B Sigma_w K' - lqrStateCov A B Sigma_w K‖ ≤
      28 * (J_bar / β₀) * ψ * lqrZeta β₀ σ_w J_bar ^ 2 * ‖K' - K‖ := by
  by_cases hΔ0 : K' = K
  · simp [hΔ0]
  have hK'_stab : (closedLoopMatrix A B K').IsSchurStable :=
    isSchurStable_of_norm_sub_le_lqrSmoothRadius hP hK hdist
  let Δ := K' - K
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hΔ0)
  let ζ := lqrZeta β₀ σ_w J_bar
  have hζ2 : 2 ≤ ζ := two_le_lqrZeta_of_nonempty hn hP
  have hζ_pos : 0 < ζ := by linarith only [hζ2]
  have hζ2_sub : 0 < ζ ^ 2 - 1 := by nlinarith only [hζ2]
  obtain ⟨_, _, _, hPK_hi, hSK_psd, _, hSK_tr, hSK_hi⟩ := sublevel_core_bounds hP hK
  have hstein_M' := perturbed_stein_PK_lower hn hP hK hdist
  rcases hP with ⟨_, hβ₀, _, _, hσ, hψ, _, hR_symm, hR_lo, _, _, hQ_lo, _, hSw_symm, hSw_lo,
    hB_le, _⟩
  have hψ_pos : 0 < ψ := by linarith only [hψ]
  have hSw_psd := posSemidef_of_sub_smul_one_posSemidef hSw_symm (sq_pos_of_pos hσ) hSw_lo
  have hR_psd := posSemidef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  let M := closedLoopMatrix A B K
  let M' := closedLoopMatrix A B K'
  let PK := lqrPolicyCostMatrix A B Q R K
  let SK := lqrStateCov A B Sigma_w K
  let SK' := lqrStateCov A B Sigma_w K'
  have hSK_symm : SK.IsSymm := hSK_psd.isHermitian.isSymm
  have hSK'_psd : SK'.PosSemidef := hK'_stab.transpose.posSemidef_steinSeries hSw_psd
  open scoped MatrixOrder in
  obtain ⟨U, hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hSK_psd.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hU
  change SK = Uᵀ * U at hU
  let X₁ := M * Uᵀ
  let X₂ := (B * Δ) * Uᵀ
  have hX1X1 : X₁ * X₁ᵀ = M * SK * Mᵀ := by
    dsimp [X₁]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Uᵀ) U (Mᵀ), ← hU, Matrix.mul_assoc]
  have hX2X2 : X₂ * X₂ᵀ = (B * Δ) * SK * (B * Δ)ᵀ := by
    dsimp [X₂]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Uᵀ) U ((B * Δ)ᵀ), ← hU]
    simp only [Matrix.mul_assoc]
  have hX2X1 : X₂ * X₁ᵀ = (B * Δ) * SK * Mᵀ := by
    dsimp [X₁, X₂]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Uᵀ) U (Mᵀ), ← hU]
    simp only [Matrix.mul_assoc]
  have hX1X2 : X₁ * X₂ᵀ = M * SK * (B * Δ)ᵀ := by
    dsimp [X₁, X₂]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Uᵀ) U ((B * Δ)ᵀ), ← hU, Matrix.mul_assoc]
  let HSig := (B * Δ) * SK * Mᵀ + M * SK * (B * Δ)ᵀ + (B * Δ) * SK * (B * Δ)ᵀ
  have hstein_SK : Matrix.steinLinearMap M'ᵀ (SK' - SK) = HSig := by
    have h1 := hK'_stab.transpose.steinLinearMap_steinSeries Sigma_w
    have h2 := hK.1.transpose.steinLinearMap_steinSeries Sigma_w
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at h1 h2 ⊢
    have hEq : SK' - M' * SK' * M'ᵀ = SK - M * SK * Mᵀ := h1.trans h2.symm
    have hM' : M' = M + B * Δ := by
      dsimp [M', M, Δ]
      rw [closedLoopMatrix_def, closedLoopMatrix_def]
      have hK' : K' = K + (K' - K) := (add_sub_cancel K K').symm
      nth_rw 1 [hK']; rw [Matrix.mul_add, add_assoc]
    calc (SK' - SK) - M' * (SK' - SK) * M'ᵀ
        = (SK' - M' * SK' * M'ᵀ) - (SK - M * SK * Mᵀ) +
            (M' * SK * M'ᵀ - M * SK * Mᵀ) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = HSig := by
          rw [hEq, sub_self, zero_add, hM']
          dsimp [HSig]
          simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
  let α : ℝ := Real.sqrt (ζ ^ 2 - 1) / (ζ * ψ * ‖Δ‖)
  have hα_pos : 0 < α :=
    div_pos (Real.sqrt_pos.mpr hζ2_sub) (mul_pos (mul_pos hζ_pos hψ_pos) hΔ_pos)
  let Hplus := (1 / α) • (X₁ * X₁ᵀ) + (α + 1) • (X₂ * X₂ᵀ)
  have hHplus_psd : Hplus.PosSemidef := by
    have h1 : (X₁ * X₁ᵀ).PosSemidef := by
      simpa using posSemidef_mul_transpose_mul X₁ Matrix.PosSemidef.one
    have h2 : (X₂ * X₂ᵀ).PosSemidef := by
      simpa using posSemidef_mul_transpose_mul X₂ Matrix.PosSemidef.one
    exact (h1.smul (by positivity)).add (h2.smul (by positivity))
  have hH_hi : (Hplus - HSig).PosSemidef := by
    let Z := Real.sqrt (1 / α) • X₁ - Real.sqrt α • X₂
    have hZ : (Z * Zᵀ).PosSemidef := by
      simpa using posSemidef_mul_transpose_mul Z Matrix.PosSemidef.one
    have hid : Hplus - HSig = Z * Zᵀ := by
      dsimp [Hplus, HSig, Z]
      rw [← hX2X1, ← hX1X2, ← hX2X2]
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      have hsq1 : Real.sqrt (1 / α) • (Real.sqrt (1 / α) • (X₁ * X₁ᵀ)) =
          (1 / α) • (X₁ * X₁ᵀ) := by rw [smul_smul, Real.mul_self_sqrt (by positivity)]
      have hsq2 : Real.sqrt α • (Real.sqrt α • (X₂ * X₂ᵀ)) = α • (X₂ * X₂ᵀ) := by
        rw [smul_smul, Real.mul_self_sqrt hα_pos.le]
      have hprod : Real.sqrt (1 / α) • (Real.sqrt α • (X₂ * X₁ᵀ)) = X₂ * X₁ᵀ := by
        rw [smul_smul, ← Real.sqrt_mul (by positivity), one_div_mul_cancel hα_pos.ne',
          Real.sqrt_one, one_smul]
      have hprod' : Real.sqrt α • (Real.sqrt (1 / α) • (X₁ * X₂ᵀ)) = X₁ * X₂ᵀ := by
        rw [smul_smul, ← Real.sqrt_mul hα_pos.le, mul_one_div_cancel hα_pos.ne',
          Real.sqrt_one, one_smul]
      rw [hsq1, hsq2, hprod, hprod', add_smul, one_smul]; abel
    rwa [hid]
  have hH_lo : (Hplus + HSig).PosSemidef := by
    let Z := Real.sqrt (1 / α) • X₁ + Real.sqrt α • X₂
    have hZ : (Z * Zᵀ).PosSemidef := by
      simpa using posSemidef_mul_transpose_mul Z Matrix.PosSemidef.one
    have h2X : ((2 : ℝ) • (X₂ * X₂ᵀ)).PosSemidef := by
      have h : (X₂ * X₂ᵀ).PosSemidef := by
        simpa using posSemidef_mul_transpose_mul X₂ Matrix.PosSemidef.one
      exact h.smul (by norm_num)
    have hid : Hplus + HSig = Z * Zᵀ + (2 : ℝ) • (X₂ * X₂ᵀ) := by
      dsimp [Hplus, HSig, Z]
      rw [← hX2X1, ← hX1X2, ← hX2X2]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_add]
      have hsq1 : Real.sqrt (1 / α) • (Real.sqrt (1 / α) • (X₁ * X₁ᵀ)) =
          (1 / α) • (X₁ * X₁ᵀ) := by rw [smul_smul, Real.mul_self_sqrt (by positivity)]
      have hsq2 : Real.sqrt α • (Real.sqrt α • (X₂ * X₂ᵀ)) = α • (X₂ * X₂ᵀ) := by
        rw [smul_smul, Real.mul_self_sqrt hα_pos.le]
      have hprod : Real.sqrt (1 / α) • (Real.sqrt α • (X₂ * X₁ᵀ)) = X₂ * X₁ᵀ := by
        rw [smul_smul, ← Real.sqrt_mul (by positivity), one_div_mul_cancel hα_pos.ne',
          Real.sqrt_one, one_smul]
      have hprod' : Real.sqrt α • (Real.sqrt (1 / α) • (X₁ * X₂ᵀ)) = X₁ * X₂ᵀ := by
        rw [smul_smul, ← Real.sqrt_mul hα_pos.le, mul_one_div_cancel hα_pos.ne',
          Real.sqrt_one, one_smul]
      rw [hsq1, hsq2, hprod, hprod', add_smul, one_smul, two_smul]; abel
    rw [hid]; exact hZ.add h2X
  let Yplus := Matrix.steinSeries M'ᵀ Hplus
  have hY_psd : Yplus.PosSemidef := hK'_stab.transpose.posSemidef_steinSeries hHplus_psd
  have hY_sub : (Yplus - (SK' - SK)).PosSemidef := by
    have hlin : Matrix.steinLinearMap M'ᵀ (Yplus - (SK' - SK)) = Hplus - HSig := by
      rw [map_sub, hK'_stab.transpose.steinLinearMap_steinSeries Hplus, hstein_SK]
    have hs := hK'_stab.transpose.posSemidef_steinSeries hH_hi
    rwa [← hK'_stab.transpose.eq_steinSeries_of_steinLinearMap_eq hlin] at hs
  have hY_add : (Yplus + (SK' - SK)).PosSemidef := by
    have hlin : Matrix.steinLinearMap M'ᵀ (Yplus + (SK' - SK)) = Hplus + HSig := by
      rw [map_add, hK'_stab.transpose.steinLinearMap_steinSeries Hplus, hstein_SK]
    have hs := hK'_stab.transpose.posSemidef_steinSeries hH_lo
    rwa [← hK'_stab.transpose.eq_steinSeries_of_steinLinearMap_eq hlin] at hs
  have hdSK_symm : (SK' - SK).IsSymm := hSK'_psd.isHermitian.isSymm.sub hSK_symm
  have hnorm_Y : ‖SK' - SK‖ ≤ Yplus.trace :=
    frobenius_norm_le_trace_of_abs_loewner hdSK_symm hY_psd hY_sub hY_add
  have hY_tr1 : ((1 / 14 : ℝ) * β₀) * Yplus.trace ≤ (PK * Hplus).trace := by
    have hle := trace_mul_mono_left hstein_M' hY_psd
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at hle
    have htr_adj : (Matrix.steinLinearMap M' PK * Yplus).trace = (PK * Hplus).trace := by
      have hY_st : Hplus = Yplus - M' * Yplus * M'ᵀ := by
        have h := hK'_stab.transpose.steinLinearMap_steinSeries Hplus
        rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at h
        exact h.symm
      rw [hY_st, Matrix.steinLinearMap_apply, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub]
      congr 1
      rw [Matrix.mul_assoc (M'ᵀ * PK) M' Yplus, Matrix.mul_assoc (M'ᵀ) PK (M' * Yplus),
        Matrix.trace_mul_comm (M'ᵀ), ← Matrix.mul_assoc PK (M' * Yplus) (M'ᵀ),
        ← Matrix.mul_assoc]
    rwa [htr_adj] at hle
  have htr_X1 : (PK * (X₁ * X₁ᵀ)).trace ≤ (ζ ^ 2 - 1) * J_bar := by
    rw [hX1X1]
    have hcyc : (PK * (M * SK * Mᵀ)).trace = ((Mᵀ * PK * M) * SK).trace := by
      calc (PK * (M * SK * Mᵀ)).trace
          = ((PK * (M * SK)) * Mᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Mᵀ * (PK * (M * SK))).trace := Matrix.trace_mul_comm _ (Mᵀ)
        _ = ((Mᵀ * PK * M) * SK).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    have hMPM_hi : ((β₀ * (ζ ^ 2 - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        Mᵀ * PK * M).PosSemidef := by
      have hlyap := lqrPolicyCostMatrix_eq_add_transpose_mul Q R hK.1
      have heq : (β₀ * (ζ ^ 2 - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) - Mᵀ * PK * M =
          ((β₀ * ζ ^ 2) • 1 - PK) + (Q - β₀ • 1) + Kᵀ * R * K := by
        have hPK_eq : PK = Q + Kᵀ * R * K + Mᵀ * PK * M := hlyap
        nth_rw 2 [hPK_eq]
        rw [mul_sub, mul_one, sub_smul]; abel
      rw [heq]
      exact (hPK_hi.add hQ_lo).add (posSemidef_transpose_mul_mul K hR_psd)
    have hle := trace_mul_mono_left hMPM_hi hSK_psd
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at hle
    have hSK_b : (β₀ * (ζ ^ 2 - 1)) * SK.trace ≤ (ζ ^ 2 - 1) * J_bar := by
      have : 0 ≤ ζ ^ 2 - 1 := hζ2_sub.le
      calc (β₀ * (ζ ^ 2 - 1)) * SK.trace
          ≤ (β₀ * (ζ ^ 2 - 1)) * (J_bar / β₀) :=
            mul_le_mul_of_nonneg_left hSK_tr (by positivity)
        _ = (ζ ^ 2 - 1) * J_bar := by field_simp [hβ₀.ne']
    exact hle.trans hSK_b
  have htr_X2 : (PK * (X₂ * X₂ᵀ)).trace ≤ ζ ^ 2 * ψ ^ 2 * ‖Δ‖ ^ 2 * J_bar := by
    rw [hX2X2]
    have hX2_psd : ((B * Δ) * SK * (B * Δ)ᵀ).PosSemidef :=
      posSemidef_mul_transpose_mul (B * Δ) hSK_psd
    have hle1 := trace_mul_mono_left hPK_hi hX2_psd
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at hle1
    have hcyc : ((B * Δ) * SK * (B * Δ)ᵀ).trace = (((B * Δ)ᵀ * (B * Δ)) * SK).trace := by
      rw [Matrix.trace_mul_comm ((B * Δ) * SK)]
      simp only [Matrix.mul_assoc]
    have hBD_psd : ((B * Δ)ᵀ * (B * Δ)).PosSemidef := by
      simpa using posSemidef_transpose_mul_mul (B * Δ) Matrix.PosSemidef.one
    have hle2 := trace_mul_mono_right hBD_psd hSK_hi
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      trace_transpose_mul_self_eq_norm_sq] at hle2
    have hBD_sq : ‖B * Δ‖ ^ 2 ≤ ψ ^ 2 * ‖Δ‖ ^ 2 := by
      have h1 := (Matrix.frobenius_norm_mul B Δ).trans
        (mul_le_mul_of_nonneg_right hB_le (norm_nonneg Δ))
      calc ‖B * Δ‖ ^ 2 ≤ (ψ * ‖Δ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ψ ^ 2 * ‖Δ‖ ^ 2 := mul_pow _ _ 2
    calc (PK * ((B * Δ) * SK * (B * Δ)ᵀ)).trace
        ≤ (β₀ * ζ ^ 2) * ((B * Δ) * SK * (B * Δ)ᵀ).trace := hle1
      _ = (β₀ * ζ ^ 2) * (((B * Δ)ᵀ * (B * Δ)) * SK).trace := by rw [hcyc]
      _ ≤ (β₀ * ζ ^ 2) * ((J_bar / β₀) * ‖B * Δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ ≤ (β₀ * ζ ^ 2) * ((J_bar / β₀) * (ψ ^ 2 * ‖Δ‖ ^ 2)) := by gcongr
      _ = ζ ^ 2 * ψ ^ 2 * ‖Δ‖ ^ 2 * J_bar := by field_simp [hβ₀.ne']
  have hPH_le : (PK * Hplus).trace ≤ 2 * J_bar * ψ * ζ ^ 2 * ‖Δ‖ := by
    dsimp [Hplus]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have h1 : (1 / α) * (PK * (X₁ * X₁ᵀ)).trace + (α + 1) * (PK * (X₂ * X₂ᵀ)).trace ≤
        (1 / α) * ((ζ ^ 2 - 1) * J_bar) + (α + 1) * (ζ ^ 2 * ψ ^ 2 * ‖Δ‖ ^ 2 * J_bar) :=
      add_le_add (mul_le_mul_of_nonneg_left htr_X1 (by positivity))
        (mul_le_mul_of_nonneg_left htr_X2 (by positivity))
    have hz1_pos : 0 < Real.sqrt (ζ ^ 2 - 1) := Real.sqrt_pos.mpr hζ2_sub
    have hmul_z1 : Real.sqrt (ζ ^ 2 - 1) * Real.sqrt (ζ ^ 2 - 1) = ζ ^ 2 - 1 :=
      Real.mul_self_sqrt hζ2_sub.le
    have hα_simp : (1 / α) * ((ζ ^ 2 - 1) * J_bar) +
          (α + 1) * (ζ ^ 2 * ψ ^ 2 * ‖Δ‖ ^ 2 * J_bar) =
        J_bar * ψ * ‖Δ‖ * (2 * ζ * Real.sqrt (ζ ^ 2 - 1) + ζ ^ 2 * ψ * ‖Δ‖) := by
      have h1α : 1 / α = ζ * ψ * ‖Δ‖ / Real.sqrt (ζ ^ 2 - 1) := by
        dsimp [α]; rw [one_div_div]
      have hα_val : α = Real.sqrt (ζ ^ 2 - 1) / (ζ * ψ * ‖Δ‖) := rfl
      rw [h1α, hα_val]
      have h1_term : (ζ * ψ * ‖Δ‖ / Real.sqrt (ζ ^ 2 - 1)) * ((ζ ^ 2 - 1) * J_bar) =
          J_bar * ψ * ‖Δ‖ * (ζ * Real.sqrt (ζ ^ 2 - 1)) := by
        nth_rw 2 [← hmul_z1]; field_simp [hz1_pos.ne']
      have h2_term : (Real.sqrt (ζ ^ 2 - 1) / (ζ * ψ * ‖Δ‖) + 1) *
            (ζ ^ 2 * ψ ^ 2 * ‖Δ‖ ^ 2 * J_bar) =
          J_bar * ψ * ‖Δ‖ * (ζ * Real.sqrt (ζ ^ 2 - 1) + ζ ^ 2 * ψ * ‖Δ‖) := by
        field_simp [hζ_pos.ne', hψ_pos.ne', hΔ_pos.ne']
      rw [h1_term, h2_term]; ring
    have hpD : ζ ^ 2 * ψ * ‖Δ‖ ≤ 1 / ζ := by
      have hd1 : ψ * ‖Δ‖ ≤ 1 / ζ ^ 3 := by
        calc ψ * ‖Δ‖ ≤ ψ * (1 / (ψ * ζ ^ 3)) := mul_le_mul_of_nonneg_left hdist hψ_pos.le
          _ = 1 / ζ ^ 3 := by field_simp [hζ_pos.ne', hψ_pos.ne']
      calc ζ ^ 2 * ψ * ‖Δ‖ = ζ ^ 2 * (ψ * ‖Δ‖) := by ring
        _ ≤ ζ ^ 2 * (1 / ζ ^ 3) := mul_le_mul_of_nonneg_left hd1 (sq_nonneg _)
        _ = 1 / ζ := by field_simp [hζ_pos.ne']
    have hz_bound : 2 * ζ * Real.sqrt (ζ ^ 2 - 1) + 1 / ζ ≤ 2 * ζ ^ 2 := by
      have hpos : 0 ≤ 2 * ζ ^ 2 - 1 / ζ := by
        have hinv : 1 / ζ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hζ2
        nlinarith only [hζ2, hinv]
      have hsq : (2 * ζ * Real.sqrt (ζ ^ 2 - 1)) ^ 2 ≤ (2 * ζ ^ 2 - 1 / ζ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hζ2_sub.le]
        have hdiff : (2 * ζ ^ 2 - 1 / ζ) ^ 2 - (2 * ζ) ^ 2 * (ζ ^ 2 - 1) =
            4 * (ζ - 1) * ζ + 1 / ζ ^ 2 := by field_simp [hζ_pos.ne']; ring
        have hnn_rhs : 0 ≤ 4 * (ζ - 1) * ζ + 1 / ζ ^ 2 := by
          have : 0 ≤ ζ - 1 := by linarith only [hζ2]
          positivity
        linarith only [hdiff, hnn_rhs]
      have hle_rt := le_of_sq_le_sq hsq hpos
      linarith only [hle_rt]
    calc (1 / α) * (PK * (X₁ * X₁ᵀ)).trace + (α + 1) * (PK * (X₂ * X₂ᵀ)).trace
        ≤ J_bar * ψ * ‖Δ‖ * (2 * ζ * Real.sqrt (ζ ^ 2 - 1) + ζ ^ 2 * ψ * ‖Δ‖) :=
          h1.trans_eq hα_simp
      _ ≤ J_bar * ψ * ‖Δ‖ * (2 * ζ * Real.sqrt (ζ ^ 2 - 1) + 1 / ζ) := by gcongr
      _ ≤ J_bar * ψ * ‖Δ‖ * (2 * ζ ^ 2) := by gcongr
      _ = 2 * J_bar * ψ * ζ ^ 2 * ‖Δ‖ := by ring
  have hY_tr : Yplus.trace ≤ 28 * (J_bar / β₀) * ψ * ζ ^ 2 * ‖Δ‖ := by
    have hcomb := hY_tr1.trans hPH_le
    have hdiv : Yplus.trace ≤ (2 * J_bar * ψ * ζ ^ 2 * ‖Δ‖) / ((1 / 14 : ℝ) * β₀) :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hcomb)
    refine hdiv.trans_eq ?_
    field_simp [hβ₀.ne']; ring
  exact hnorm_Y.trans hY_tr

private lemma poly_112_le {ζ : ℝ} (hζ2 : 2 ≤ ζ) :
    28 * (15 * ζ ^ 2 + 15 + 28 * ζ ^ 5) + 56 * ζ ^ 4 ≤ 112 * ζ ^ 8 := by
  let u : ℝ := ζ - 2
  have hu_nn : 0 ≤ u := sub_nonneg.mpr hζ2
  have hid : 112 * ζ ^ 8 - (28 * (15 * ζ ^ 2 + 15 + 28 * ζ ^ 5) + 56 * ζ ^ 4) =
      588 + 48496 * u + 136220 * u ^ 2 + 168896 * u ^ 3 + 117544 * u ^ 4 +
        49392 * u ^ 5 + 12544 * u ^ 6 + 1792 * u ^ 7 + 112 * u ^ 8 := by
    dsimp [u]; ring
  have hrhs_nn : 0 ≤ 588 + 48496 * u + 136220 * u ^ 2 + 168896 * u ^ 3 + 117544 * u ^ 4 +
      49392 * u ^ 5 + 12544 * u ^ 6 + 1792 * u ^ 7 + 112 * u ^ 8 := by positivity
  linarith only [hid, hrhs_nn]

private lemma lqrNaturalGrad_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) :
    let ζ := lqrZeta β₀ σ_w J_bar
    let PK := lqrPolicyCostMatrix A B Q R K
    let HK := Matrix.lqrControlHessian B R PK
    let EK := lqrNaturalGrad A B Q R K
    ((ψ ^ 2 * (ζ ^ 2 + 1)) • (1 : Matrix (Fin m) (Fin m) ℝ) - HK).PosSemidef ∧
      (∀ u : Fin m → ℝ, ‖WithLp.toLp 2 (HK *ᵥ u)‖ ≤ ψ ^ 2 * (ζ ^ 2 + 1) * ‖WithLp.toLp 2 u‖) ∧
      (∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (EK *ᵥ v)‖ ≤ (ψ * ζ ^ 2) * ‖WithLp.toLp 2 v‖) := by
  intro ζ PK HK EK
  have hζ2 : 2 ≤ ζ := two_le_lqrZeta_of_nonempty hn hP
  have hζ2_sub : 0 < ζ ^ 2 - 1 := by nlinarith only [hζ2]
  obtain ⟨hPK_psd, _, _, hPK_hi, _, _, _, _⟩ := sublevel_core_bounds hP hK
  have hP_copy := hP
  rcases hP with ⟨_, hβ₀, hβ01, hβ1_1, _, hψ, _, hR_symm, hR_lo, hR_hi, _, _, _, _, _, hB_le, _⟩
  have hβ₀_le_1 : β₀ ≤ 1 := hβ01.trans hβ1_1
  have hR_psd := posSemidef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  let s_op : ℝ := ψ ^ 2 * (ζ ^ 2 + 1)
  have hs_op_pos : 0 < s_op := by dsimp [s_op]; positivity
  have hHK_symm : HK.IsSymm := hR_symm.add (isSymm_transpose_mul_mul B hPK_psd.isHermitian.isSymm)
  have hHK_hi : (s_op • (1 : Matrix (Fin m) (Fin m) ℝ) - HK).PosSemidef := by
    refine smul_one_sub_posSemidef_of_quad_le hHK_symm fun u ↦ ?_
    dsimp [HK]; rw [Matrix.lqrControlHessian_def, Matrix.add_mulVec, dotProduct_add]
    have hRu : u ⬝ᵥ (R *ᵥ u) ≤ ψ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
      have h1 := quad_le_of_smul_one_sub_posSemidef hR_hi u
      have h1_psi : (1 : ℝ) ≤ ψ ^ 2 := by nlinarith only [hψ]
      nlinarith only [h1, hβ1_1, h1_psi, sq_nonneg ‖WithLp.toLp 2 u‖]
    have hBPB : u ⬝ᵥ ((Bᵀ * PK * B) *ᵥ u) ≤ ψ ^ 2 * ζ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [dotProduct_transpose_mul_mul_mulVec]
      have hp := quad_le_of_smul_one_sub_posSemidef hPK_hi (B *ᵥ u)
      have hBu : ‖WithLp.toLp 2 (B *ᵥ u)‖ ^ 2 ≤ (ψ * ‖WithLp.toLp 2 u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_mulVec_le_frobenius B u).trans
          (mul_le_mul_of_nonneg_right hB_le (norm_nonneg _))) 2
      calc (B *ᵥ u) ⬝ᵥ (PK *ᵥ (B *ᵥ u))
          ≤ (β₀ * ζ ^ 2) * (ψ * ‖WithLp.toLp 2 u‖) ^ 2 :=
            hp.trans (mul_le_mul_of_nonneg_left hBu (by positivity))
        _ ≤ (1 * ζ ^ 2) * (ψ * ‖WithLp.toLp 2 u‖) ^ 2 := by gcongr
        _ = ψ ^ 2 * ζ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by ring
    dsimp [s_op]; linarith only [hRu, hBPB]
  have hHK_psd : HK.PosSemidef := hR_psd.add (posSemidef_transpose_mul_mul B hPK_psd)
  have hHK_op : ∀ u : Fin m → ℝ, ‖WithLp.toLp 2 (HK *ᵥ u)‖ ≤ s_op * ‖WithLp.toLp 2 u‖ :=
    norm_mulVec_le_of_smul_one_sub_posSemidef hHK_psd hs_op_pos.le hHK_hi
  have hEK_op : ∀ v : Fin n → ℝ,
      ‖WithLp.toLp 2 (EK *ᵥ v)‖ ≤ (ψ * ζ ^ 2) * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    have hloew := lqrNaturalGrad_loewner_bound hP_copy hK hs_op_pos hHK_hi
    have hq1 := quad_nonneg_of_posSemidef hloew v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq] at hq1
    have hq2 := quad_le_of_smul_one_sub_posSemidef hPK_hi v
    have hq_EK : v ⬝ᵥ ((EKᵀ * EK) *ᵥ v) = ‖WithLp.toLp 2 (EK *ᵥ v)‖ ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_self_eq_norm_sq]
    rw [hq_EK] at hq1
    have hdiv : (1 / s_op) * ‖WithLp.toLp 2 (EK *ᵥ v)‖ ^ 2 ≤
        β₀ * (ζ ^ 2 - 1) * ‖WithLp.toLp 2 v‖ ^ 2 := by linarith only [hq1, hq2]
    rw [one_div_mul_eq_div] at hdiv
    have hmul := (div_le_iff₀ hs_op_pos).mp hdiv
    have h2 : ‖WithLp.toLp 2 (EK *ᵥ v)‖ ^ 2 ≤ (ψ * ζ ^ 2 * ‖WithLp.toLp 2 v‖) ^ 2 := by
      calc ‖WithLp.toLp 2 (EK *ᵥ v)‖ ^ 2
          ≤ β₀ * (ζ ^ 2 - 1) * ‖WithLp.toLp 2 v‖ ^ 2 * s_op := hmul
        _ ≤ 1 * (ζ ^ 2 - 1) * ‖WithLp.toLp 2 v‖ ^ 2 * s_op := by
            have hnn : 0 ≤ (ζ ^ 2 - 1) * ‖WithLp.toLp 2 v‖ ^ 2 * s_op := by
              have : 0 ≤ ζ ^ 2 - 1 := hζ2_sub.le
              positivity
            nlinarith only [hβ₀_le_1, hnn]
        _ = ψ ^ 2 * (ζ ^ 4 - 1) * ‖WithLp.toLp 2 v‖ ^ 2 := by dsimp [s_op]; ring
        _ ≤ (ψ * ζ ^ 2 * ‖WithLp.toLp 2 v‖) ^ 2 := by
            have hnn : 0 ≤ ψ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by positivity
            nlinarith only [hnn]
    exact le_of_sq_le_sq h2 (by positivity)
  exact ⟨hHK_hi, hHK_op, hEK_op⟩

private lemma norm_lqrNaturalGrad_sub_le {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K K' : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar)
    (hdist : ‖K' - K‖ ≤ lqrSmoothRadius β₀ σ_w ψ J_bar) :
    let ζ := lqrZeta β₀ σ_w J_bar
    ‖lqrNaturalGrad A B Q R K' - lqrNaturalGrad A B Q R K‖ ≤
      ψ ^ 2 * (15 * ζ ^ 2 + 15 + 28 * ζ ^ 5) * ‖K' - K‖ := by
  intro ζ
  by_cases hΔ0 : K' = K
  · simp [hΔ0]
  have hK'_stab : (closedLoopMatrix A B K').IsSchurStable :=
    isSchurStable_of_norm_sub_le_lqrSmoothRadius hP hK hdist
  let Δ := K' - K
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hΔ0)
  have hζ2 : 2 ≤ ζ := two_le_lqrZeta_of_nonempty hn hP
  have hζ_pos : 0 < ζ := by linarith only [hζ2]
  have hζ2_sub : 0 < ζ ^ 2 - 1 := by nlinarith only [hζ2]
  obtain ⟨hPK_psd, hPK_lo, _, hPK_hi, _, _, _, _⟩ := sublevel_core_bounds hP hK
  obtain ⟨hHK_hi, hHK_op, hEK_op⟩ := lqrNaturalGrad_mulVec_le hn hP hK
  have hstein_M' := perturbed_stein_PK_lower hn hP hK hdist
  rcases hP with ⟨_, hβ₀, _, _, _, hψ, _, hR_symm, hR_lo, _, hQ_symm, hQ_lo, _, _, _, hB_le, _⟩
  have hψ_pos : 0 < ψ := by linarith only [hψ]
  have hPK_symm : (lqrPolicyCostMatrix A B Q R K).IsSymm := hPK_psd.isHermitian.isSymm
  have hR_psd := posSemidef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  let M := closedLoopMatrix A B K
  let M' := closedLoopMatrix A B K'
  let PK := lqrPolicyCostMatrix A B Q R K
  let PK' := lqrPolicyCostMatrix A B Q R K'
  let EK := lqrNaturalGrad A B Q R K
  let EK' := lqrNaturalGrad A B Q R K'
  let HK := Matrix.lqrControlHessian B R PK
  let s_op : ℝ := ψ ^ 2 * (ζ ^ 2 + 1)
  have hs_op_pos : 0 < s_op := by dsimp [s_op]; positivity
  have hHK_symm : HK.IsSymm := hR_symm.add (isSymm_transpose_mul_mul B hPK_symm)
  have hHK_psd : HK.PosSemidef := hR_psd.add (posSemidef_transpose_mul_mul B hPK_psd)
  have hM'_op : ∀ x : Fin n → ℝ, ‖WithLp.toLp 2 (M' *ᵥ x)‖ ≤ ζ * ‖WithLp.toLp 2 x‖ := fun x ↦ by
    have hMx : ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ Real.sqrt (ζ ^ 2 - 1) * ‖WithLp.toLp 2 x‖ := by
      have hlyap := lqrPolicyCostMatrix_eq_add_transpose_mul Q R hK.1
      have hx_eq : x ⬝ᵥ (PK *ᵥ x) =
          x ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) + (M *ᵥ x) ⬝ᵥ (PK *ᵥ (M *ᵥ x)) := by
        have h1 : PK *ᵥ x = ((Q + Kᵀ * R * K) + Mᵀ * PK * M) *ᵥ x := by
          change lqrPolicyCostMatrix A B Q R K *ᵥ x = _; nth_rw 1 [hlyap]
        rw [h1, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
        congr 1; exact dotProduct_transpose_mul_mul_mulVec M PK x
      have hQx := quad_ge_of_sub_smul_one_posSemidef hQ_lo x
      have hPKx := quad_le_of_smul_one_sub_posSemidef hPK_hi x
      have hKRK := quad_nonneg_of_posSemidef (posSemidef_transpose_mul_mul K hR_psd) x
      have hlo := quad_ge_of_sub_smul_one_posSemidef hPK_lo (M *ᵥ x)
      have hsq : ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 ≤
          (Real.sqrt (ζ ^ 2 - 1) * ‖WithLp.toLp 2 x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hζ2_sub.le]
        exact le_of_mul_le_mul_left (by linarith only [hx_eq, hQx, hPKx, hKRK, hlo]) hβ₀
      exact le_of_sq_le_sq hsq (by positivity)
    have hBDx : ‖WithLp.toLp 2 ((B * Δ) *ᵥ x)‖ ≤ (1 / ζ ^ 3) * ‖WithLp.toLp 2 x‖ := by
      have hBD_F : ‖B * Δ‖ ≤ 1 / ζ ^ 3 := by
        calc ‖B * Δ‖ ≤ ‖B‖ * ‖Δ‖ := Matrix.frobenius_norm_mul B Δ
          _ ≤ ψ * (1 / (ψ * ζ ^ 3)) := mul_le_mul hB_le hdist (norm_nonneg _) (by positivity)
          _ = 1 / ζ ^ 3 := by field_simp [hζ_pos.ne', hψ_pos.ne']
      exact (norm_mulVec_le_frobenius (B * Δ) x).trans
        (mul_le_mul_of_nonneg_right hBD_F (norm_nonneg _))
    have hM'x : WithLp.toLp 2 (M' *ᵥ x) =
        WithLp.toLp 2 (M *ᵥ x) + WithLp.toLp 2 ((B * Δ) *ᵥ x) := by
      ext i; dsimp [M', M, Δ]
      rw [closedLoopMatrix_def, closedLoopMatrix_def]
      have hK' : K' = K + (K' - K) := (add_sub_cancel K K').symm
      nth_rw 1 [hK']
      rw [Matrix.mul_add, ← add_assoc, Matrix.add_mulVec, Pi.add_apply]
    have hsum_zeta : Real.sqrt (ζ ^ 2 - 1) + 1 / ζ ^ 3 ≤ ζ := by
      have hpos : 0 ≤ ζ - 1 / ζ ^ 3 := by
        have h3 : (8 : ℝ) ≤ ζ ^ 3 := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ ζ ^ 3 := pow_le_pow_left₀ (by norm_num) hζ2 3
        have hinv : 1 / ζ ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h3
        linarith only [hζ2, hinv]
      have hsq : Real.sqrt (ζ ^ 2 - 1) ^ 2 ≤ (ζ - 1 / ζ ^ 3) ^ 2 := by
        rw [Real.sq_sqrt hζ2_sub.le]
        have h2z : 2 / ζ ^ 2 ≤ 1 := by
          rw [div_le_iff₀ (sq_pos_of_pos hζ_pos)]; nlinarith only [hζ2]
        have h6 : 0 ≤ 1 / ζ ^ 6 := by positivity
        have hexp : (ζ - 1 / ζ ^ 3) ^ 2 = ζ ^ 2 - 2 / ζ ^ 2 + 1 / ζ ^ 6 := by
          field_simp [hζ_pos.ne']; ring
        linarith only [h2z, h6, hexp]
      linarith only [le_of_sq_le_sq hsq hpos]
    calc ‖WithLp.toLp 2 (M' *ᵥ x)‖
        ≤ ‖WithLp.toLp 2 (M *ᵥ x)‖ + ‖WithLp.toLp 2 ((B * Δ) *ᵥ x)‖ := by
          rw [hM'x]; exact norm_add_le _ _
      _ ≤ (Real.sqrt (ζ ^ 2 - 1) + 1 / ζ ^ 3) * ‖WithLp.toLp 2 x‖ := by linarith only [hMx, hBDx]
      _ ≤ ζ * ‖WithLp.toLp 2 x‖ := mul_le_mul_of_nonneg_right hsum_zeta (norm_nonneg _)
  have hM'T_op : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 (M'ᵀ *ᵥ v)‖ ≤ ζ * ‖WithLp.toLp 2 v‖ := fun v ↦ by
    let x := M'ᵀ *ᵥ v
    by_cases hx : WithLp.toLp 2 x = 0
    · rw [hx, norm_zero]; positivity
    · have hx_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr hx
      have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ ζ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 v‖ := by
        have hid : ‖WithLp.toLp 2 x‖ ^ 2 = ⟪WithLp.toLp 2 (M' *ᵥ x), WithLp.toLp 2 v⟫_ℝ := by
          rw [← dotProduct_self_eq_norm_sq x, ← dotProduct_eq_inner_toLp]
          change x ⬝ᵥ (M'ᵀ *ᵥ v) = (M' *ᵥ x) ⬝ᵥ v
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [hid]
        calc ⟪WithLp.toLp 2 (M' *ᵥ x), WithLp.toLp 2 v⟫_ℝ
            ≤ ‖WithLp.toLp 2 (M' *ᵥ x)‖ * ‖WithLp.toLp 2 v‖ := real_inner_le_norm _ _
          _ ≤ (ζ * ‖WithLp.toLp 2 x‖) * ‖WithLp.toLp 2 v‖ :=
              mul_le_mul_of_nonneg_right (hM'_op x) (norm_nonneg _)
          _ = ζ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 v‖ := by ring
      nlinarith only [hx_pos, hsq]
  let hp : ℝ := (2 * ψ * ζ ^ 2 + ψ * (ζ ^ 2 + 1) / ζ ^ 3) * ‖Δ‖
  have hhp_pos : 0 < hp := by dsimp [hp]; positivity
  let HP := Δᵀ * EK + EKᵀ * Δ + Δᵀ * HK * Δ
  have hHP_symm : HP.IsSymm := by
    dsimp [HP]
    refine Matrix.IsSymm.add ?_ (isSymm_transpose_mul_mul Δ hHK_symm)
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]
  have hHP_quad : ∀ x : Fin n → ℝ, |x ⬝ᵥ (HP *ᵥ x)| ≤ hp * ‖WithLp.toLp 2 x‖ ^ 2 := fun x ↦ by
    have hexp : x ⬝ᵥ (HP *ᵥ x) = 2 * ((Δ *ᵥ x) ⬝ᵥ (EK *ᵥ x)) +
        (Δ *ᵥ x) ⬝ᵥ (HK *ᵥ (Δ *ᵥ x)) := by
      dsimp [HP]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x (Δᵀ), Matrix.vecMul_transpose,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x (EKᵀ), Matrix.vecMul_transpose,
        dotProduct_comm (EK *ᵥ x) (Δ *ᵥ x), dotProduct_transpose_mul_mul_mulVec]
      ring
    have hDx : ‖WithLp.toLp 2 (Δ *ᵥ x)‖ ≤ ‖Δ‖ * ‖WithLp.toLp 2 x‖ := norm_mulVec_le_frobenius Δ x
    have h1 : |(Δ *ᵥ x) ⬝ᵥ (EK *ᵥ x)| ≤ (ψ * ζ ^ 2 * ‖Δ‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [dotProduct_eq_inner_toLp]
      calc |⟪WithLp.toLp 2 (Δ *ᵥ x), WithLp.toLp 2 (EK *ᵥ x)⟫_ℝ|
          ≤ ‖WithLp.toLp 2 (Δ *ᵥ x)‖ * ‖WithLp.toLp 2 (EK *ᵥ x)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖Δ‖ * ‖WithLp.toLp 2 x‖) * ((ψ * ζ ^ 2) * ‖WithLp.toLp 2 x‖) :=
            mul_le_mul hDx (hEK_op x) (norm_nonneg _) (by positivity)
        _ = (ψ * ζ ^ 2 * ‖Δ‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by ring
    have h2_nn : 0 ≤ (Δ *ᵥ x) ⬝ᵥ (HK *ᵥ (Δ *ᵥ x)) := quad_nonneg_of_posSemidef hHK_psd _
    have h2 : (Δ *ᵥ x) ⬝ᵥ (HK *ᵥ (Δ *ᵥ x)) ≤
        (ψ * (ζ ^ 2 + 1) / ζ ^ 3 * ‖Δ‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by
      have hq := quad_le_of_smul_one_sub_posSemidef hHK_hi (Δ *ᵥ x)
      have hDx2 : ‖WithLp.toLp 2 (Δ *ᵥ x)‖ ^ 2 ≤ (‖Δ‖ * ‖WithLp.toLp 2 x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hDx 2
      calc (Δ *ᵥ x) ⬝ᵥ (HK *ᵥ (Δ *ᵥ x))
          ≤ s_op * (‖Δ‖ * ‖WithLp.toLp 2 x‖) ^ 2 :=
            hq.trans (mul_le_mul_of_nonneg_left hDx2 hs_op_pos.le)
        _ = (s_op * ‖Δ‖) * (‖Δ‖ * ‖WithLp.toLp 2 x‖ ^ 2) := by ring
        _ ≤ (s_op * (1 / (ψ * ζ ^ 3))) * (‖Δ‖ * ‖WithLp.toLp 2 x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hs_op_pos.le)
              (by positivity)
        _ = (ψ * (ζ ^ 2 + 1) / ζ ^ 3 * ‖Δ‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by
            dsimp [s_op]; field_simp [hζ_pos.ne', hψ_pos.ne']
    rw [hexp]
    calc |2 * ((Δ *ᵥ x) ⬝ᵥ (EK *ᵥ x)) + (Δ *ᵥ x) ⬝ᵥ (HK *ᵥ (Δ *ᵥ x))|
        ≤ 2 * |(Δ *ᵥ x) ⬝ᵥ (EK *ᵥ x)| + |(Δ *ᵥ x) ⬝ᵥ (HK *ᵥ (Δ *ᵥ x))| := by
          simpa [abs_mul] using abs_add_le (2 * ((Δ *ᵥ x) ⬝ᵥ (EK *ᵥ x))) _
      _ ≤ 2 * ((ψ * ζ ^ 2 * ‖Δ‖) * ‖WithLp.toLp 2 x‖ ^ 2) +
            (ψ * (ζ ^ 2 + 1) / ζ ^ 3 * ‖Δ‖) * ‖WithLp.toLp 2 x‖ ^ 2 := by
          rw [abs_of_nonneg h2_nn]; linarith only [h1, h2]
      _ = hp * ‖WithLp.toLp 2 x‖ ^ 2 := by dsimp [hp]; ring
  let cPK : ℝ := 14 * ζ ^ 2 * hp
  have hcPK_pos : 0 < cPK := by dsimp [cPK]; positivity
  have hdPK_symm : (PK' - PK).IsSymm :=
    (hK'_stab.isSymm_steinSeries (hQ_symm.add (isSymm_transpose_mul_mul K' hR_symm))).sub hPK_symm
  have hlo_HP : ((14 * hp / β₀) • Matrix.steinLinearMap M' PK - hp • 1).PosSemidef := by
    have hs := hstein_M'.smul (by positivity : 0 ≤ 14 * hp / β₀)
    have hsmul_eq : (14 * hp / β₀) • (Matrix.steinLinearMap M' PK - ((1 / 14 : ℝ) * β₀) • 1) =
        (14 * hp / β₀) • Matrix.steinLinearMap M' PK - hp • 1 := by
      rw [smul_sub, smul_smul]; congr 2; field_simp [hβ₀.ne']
    rwa [hsmul_eq] at hs
  have hdPK_hi : ((14 * hp / β₀) • PK - (PK' - PK)).PosSemidef := by
    have hst_eq := steinLinearMap_lqrPolicyCostMatrix_sub hQ_symm hR_symm hK.1 hK'_stab
    have h1 : (Matrix.steinLinearMap M' ((14 * hp / β₀) • PK - (PK' - PK))).PosSemidef := by
      rw [map_sub, map_smul, hst_eq]
      have hhi1 : (hp • (1 : Matrix (Fin n) (Fin n) ℝ) - HP).PosSemidef :=
        smul_one_sub_posSemidef_of_quad_le hHP_symm fun x ↦ (le_abs_self _).trans (hHP_quad x)
      have hsum := hlo_HP.add hhi1
      have heq_id : (14 * hp / β₀) • Matrix.steinLinearMap M' PK - hp • 1 + (hp • 1 - HP) =
          (14 * hp / β₀) • Matrix.steinLinearMap M' PK -
            (Δᵀ * EK + EKᵀ * Δ + Δᵀ * HK * Δ) := by
        dsimp [HP]; abel
      exact heq_id ▸ hsum
    have h2 := hK'_stab.posSemidef_steinSeries h1
    have hid_st : (14 * hp / β₀) • PK - (PK' - PK) =
        Matrix.steinSeries M' (Matrix.steinLinearMap M' ((14 * hp / β₀) • PK - (PK' - PK))) :=
      hK'_stab.eq_steinSeries_of_steinLinearMap_eq rfl
    rwa [← hid_st] at h2
  have hdPK_lo : ((14 * hp / β₀) • PK + (PK' - PK)).PosSemidef := by
    have hst_eq := steinLinearMap_lqrPolicyCostMatrix_sub hQ_symm hR_symm hK.1 hK'_stab
    have h1 : (Matrix.steinLinearMap M' ((14 * hp / β₀) • PK + (PK' - PK))).PosSemidef := by
      rw [map_add, map_smul, hst_eq]
      have hlo2 : (hp • (1 : Matrix (Fin n) (Fin n) ℝ) + HP).PosSemidef := by
        refine posSemidef_of_isSymm_of_quad_nonneg ((Matrix.isSymm_one.smul hp).add hHP_symm)
          fun x ↦ ?_
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
        linarith only [neg_abs_le (x ⬝ᵥ (HP *ᵥ x)), hHP_quad x]
      have hsum := hlo_HP.add hlo2
      have heq_id : (14 * hp / β₀) • Matrix.steinLinearMap M' PK - hp • 1 + (hp • 1 + HP) =
          (14 * hp / β₀) • Matrix.steinLinearMap M' PK +
            (Δᵀ * EK + EKᵀ * Δ + Δᵀ * HK * Δ) := by
        dsimp [HP]; abel
      exact heq_id ▸ hsum
    have h2 := hK'_stab.posSemidef_steinSeries h1
    have hid_st : (14 * hp / β₀) • PK + (PK' - PK) =
        Matrix.steinSeries M' (Matrix.steinLinearMap M' ((14 * hp / β₀) • PK + (PK' - PK))) :=
      hK'_stab.eq_steinSeries_of_steinLinearMap_eq rfl
    rwa [← hid_st] at h2
  have hPK_c : (cPK • (1 : Matrix (Fin n) (Fin n) ℝ) - (14 * hp / β₀) • PK).PosSemidef := by
    have hs := hPK_hi.smul (by positivity : 0 ≤ 14 * hp / β₀)
    have heq : (14 * hp / β₀) • ((β₀ * ζ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - PK) =
        cPK • 1 - (14 * hp / β₀) • PK := by
      rw [smul_sub, smul_smul]; congr 2; dsimp [cPK]; field_simp [hβ₀.ne']
    rwa [heq] at hs
  have hdPK_op : ∀ v : Fin n → ℝ, ‖WithLp.toLp 2 ((PK' - PK) *ᵥ v)‖ ≤ cPK * ‖WithLp.toLp 2 v‖ :=
    norm_mulVec_le_of_abs_smul_one_posSemidef hcPK_pos.le
      (by convert hPK_c.add hdPK_hi using 1; abel)
      (by convert hPK_c.add hdPK_lo using 1; abel)
  have hdEK_eq : EK' - EK = HK * Δ + (Bᵀ * (PK' - PK)) * M' := by
    dsimp [EK', EK, PK', PK, M', M, HK, Δ]
    rw [lqrNaturalGrad_def, lqrNaturalGrad_def, Matrix.lqrControlHessian_def,
      closedLoopMatrix_def, closedLoopMatrix_def]
    have hK' : K' = K + (K' - K) := (add_sub_cancel K K').symm
    nth_rw 1 [hK']; nth_rw 2 [hK']; nth_rw 3 [hK']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel_nf
  rw [hdEK_eq]
  have h1 : ‖HK * Δ‖ ≤ s_op * ‖Δ‖ :=
    frobenius_norm_mul_left_le_of_opNorm HK Δ hs_op_pos.le hHK_op
  have h2 : ‖(Bᵀ * (PK' - PK)) * M'‖ ≤ ψ * cPK * ζ := by
    calc ‖(Bᵀ * (PK' - PK)) * M'‖
        ≤ ζ * ‖Bᵀ * (PK' - PK)‖ :=
          frobenius_norm_mul_right_le_of_opNorm _ M' hζ_pos.le hM'T_op
      _ ≤ ζ * (cPK * ‖Bᵀ‖) := by
          gcongr
          exact frobenius_norm_mul_right_le_of_opNorm (Bᵀ) (PK' - PK) hcPK_pos.le fun v ↦ by
            rw [hdPK_symm.eq]; exact hdPK_op v
      _ = ζ * (cPK * ‖B‖) := by rw [Matrix.frobenius_norm_transpose]
      _ ≤ ζ * (cPK * ψ) := by gcongr
      _ = ψ * cPK * ζ := by ring
  calc ‖HK * Δ + (Bᵀ * (PK' - PK)) * M'‖
      ≤ ‖HK * Δ‖ + ‖(Bᵀ * (PK' - PK)) * M'‖ := norm_add_le _ _
    _ ≤ s_op * ‖Δ‖ + ψ * cPK * ζ := add_le_add h1 h2
    _ = ψ ^ 2 * (15 * ζ ^ 2 + 15 + 28 * ζ ^ 5) * ‖Δ‖ := by
        dsimp [s_op, cPK, hp]; field_simp [hζ_pos.ne']; ring

/-- **Local $(L, D)$-gradient Lipschitz smoothness over sublevel sets**: for every policy
$K \in \mathcal{K}(\bar{J})$ and every $K' \in \mathbb{R}^{m \times n}$ satisfying
$\|K' - K\|_F \le D$, $\|\nabla J(K') - \nabla J(K)\|_F \le L \|K' - K\|_F$. -/
theorem norm_lqrGrad_sub_le_lqrSmoothConst {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K K' : Matrix (Fin m) (Fin n) ℝ}
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar)
    (hdist : ‖K' - K‖ ≤ lqrSmoothRadius β₀ σ_w ψ J_bar) :
    ‖lqrGrad A B Q R Sigma_w K' - lqrGrad A B Q R Sigma_w K‖ ≤
      lqrSmoothConst n β₀ σ_w ψ J_bar * ‖K' - K‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : K' = K := Matrix.ext fun _ j ↦ Fin.elim0 j
    rw [hsub, sub_self, sub_self, norm_zero, mul_zero]
  · have hK'_stab : (closedLoopMatrix A B K').IsSchurStable :=
      isSchurStable_of_norm_sub_le_lqrSmoothRadius hP hK hdist
    let Δ := K' - K
    let ζ := lqrZeta β₀ σ_w J_bar
    have hζ2 : 2 ≤ ζ := two_le_lqrZeta_of_nonempty hn hP
    have hζ_pos : 0 < ζ := by linarith only [hζ2]
    obtain ⟨_, _, hEK_op⟩ := lqrNaturalGrad_mulVec_le hn hP hK
    have hdEK_norm := norm_lqrNaturalGrad_sub_le hn hP hK hdist
    have hdSK_norm := norm_lqrStateCov_sub_le hn hP hK hdist
    have hstein_M' := perturbed_stein_PK_lower hn hP hK hdist
    rcases hP with ⟨_, hβ₀, _, _, hσ, hψ, hJ, _, _, _, _, _, _, hSw_symm, hSw_lo, _, _⟩
    have hSw_psd := posSemidef_of_sub_smul_one_posSemidef hSw_symm (sq_pos_of_pos hσ) hSw_lo
    let M' := closedLoopMatrix A B K'
    let PK := lqrPolicyCostMatrix A B Q R K
    let SK := lqrStateCov A B Sigma_w K
    let SK' := lqrStateCov A B Sigma_w K'
    let EK := lqrNaturalGrad A B Q R K
    let EK' := lqrNaturalGrad A B Q R K'
    have hSK'_psd : SK'.PosSemidef := hK'_stab.transpose.posSemidef_steinSeries hSw_psd
    have hSK'_tr : SK'.trace ≤ 14 * J_bar / β₀ := by
      have h1 := trace_mul_mono_left hstein_M' hSK'_psd
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at h1
      have htr_id : (Matrix.steinLinearMap M' PK * SK').trace = lqrCost A B Q R Sigma_w K := by
        have hSw_eq : Sigma_w = SK' - M' * SK' * M'ᵀ := by
          have h := hK'_stab.transpose.steinLinearMap_steinSeries Sigma_w
          rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at h
          exact h.symm
        rw [lqrCost_eq_trace_lqrPolicyCostMatrix Q R Sigma_w hK.1, hSw_eq,
          Matrix.steinLinearMap_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
          Matrix.trace_sub]
        congr 1
        rw [Matrix.mul_assoc (M'ᵀ * PK) M' SK', Matrix.mul_assoc (M'ᵀ) PK (M' * SK'),
          Matrix.trace_mul_comm (M'ᵀ), ← Matrix.mul_assoc PK (M' * SK') (M'ᵀ), ← Matrix.mul_assoc]
      rw [htr_id] at h1
      have h2 := h1.trans hK.2
      rw [le_div_iff₀ hβ₀]; linarith only [h2]
    have hSK'_hi : ((14 * J_bar / β₀) • (1 : Matrix (Fin n) (Fin n) ℝ) - SK').PosSemidef := by
      have heq : (14 * J_bar / β₀) • (1 : Matrix (Fin n) (Fin n) ℝ) - SK' =
          (14 * J_bar / β₀ - SK'.trace) • 1 + (SK'.trace • 1 - SK') := by rw [sub_smul]; abel
      rw [heq]
      exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hSK'_tr)).add
        (posSemidef_trace_smul_one_sub hSK'_psd)
    have hSK'_op : ∀ v : Fin n → ℝ,
        ‖WithLp.toLp 2 (SK' *ᵥ v)‖ ≤ (14 * J_bar / β₀) * ‖WithLp.toLp 2 v‖ :=
      norm_mulVec_le_of_smul_one_sub_posSemidef hSK'_psd (by positivity) hSK'_hi
    have hgrad_decomp : lqrGrad A B Q R Sigma_w K' - lqrGrad A B Q R Sigma_w K =
        (2 : ℝ) • ((EK' - EK) * SK' + EK * (SK' - SK)) := by
      dsimp [EK', EK, SK', SK]
      rw [lqrGrad_def, lqrGrad_def, ← smul_sub]
      congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hterm1 : ‖(EK' - EK) * SK'‖ ≤ (14 * J_bar / β₀) * ‖EK' - EK‖ :=
      frobenius_norm_mul_right_le_of_opNorm (EK' - EK) SK' (by positivity) fun v ↦ by
        rw [hSK'_psd.isHermitian.isSymm.eq]; exact hSK'_op v
    have hterm2 : ‖EK * (SK' - SK)‖ ≤ (ψ * ζ ^ 2) * ‖SK' - SK‖ :=
      frobenius_norm_mul_left_le_of_opNorm EK (SK' - SK) (by positivity) hEK_op
    have hn_sqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt hn1
    calc ‖lqrGrad A B Q R Sigma_w K' - lqrGrad A B Q R Sigma_w K‖
        = 2 * ‖(EK' - EK) * SK' + EK * (SK' - SK)‖ := by
          rw [hgrad_decomp, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (‖(EK' - EK) * SK'‖ + ‖EK * (SK' - SK)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 2 * ((14 * J_bar / β₀) * ‖EK' - EK‖ + (ψ * ζ ^ 2) * ‖SK' - SK‖) := by gcongr
      _ ≤ 2 * ((14 * J_bar / β₀) * (ψ ^ 2 * (15 * ζ ^ 2 + 15 + 28 * ζ ^ 5) * ‖Δ‖) +
            (ψ * ζ ^ 2) * (28 * (J_bar / β₀) * ψ * ζ ^ 2 * ‖Δ‖)) := by gcongr
      _ = (28 * (15 * ζ ^ 2 + 15 + 28 * ζ ^ 5) + 56 * ζ ^ 4) *
            (J_bar * ψ ^ 2 / β₀ * ‖Δ‖) := by field_simp [hβ₀.ne']; ring
      _ ≤ (112 * ζ ^ 8) * (J_bar * ψ ^ 2 / β₀ * ‖Δ‖) :=
          mul_le_mul_of_nonneg_right (poly_112_le hζ2) (by positivity)
      _ = 1 * (112 * J_bar * ψ ^ 2 * ζ ^ 8 / β₀ * ‖Δ‖) := by ring
      _ ≤ Real.sqrt (n : ℝ) * (112 * J_bar * ψ ^ 2 * ζ ^ 8 / β₀ * ‖Δ‖) :=
          mul_le_mul_of_nonneg_right hn_sqrt (by positivity)
      _ = lqrSmoothConst n β₀ σ_w ψ J_bar * ‖K' - K‖ := by
          dsimp [ζ, Δ]; rw [lqrSmoothConst_def]; ring

/-- **Polyak–Łojasiewicz gradient-domination inequality over sublevel sets**: for every policy
$K \in \mathcal{K}(\bar{J})$, $2 \mu (J(K) - J^\star) \le \|\nabla J(K)\|_F^2$. -/
theorem lqrPLConst_mul_sub_le_norm_lqrGrad_sq {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar)
    (hK : K ∈ lqrSublevelSet A B Q R Sigma_w J_bar) :
    2 * lqrPLConst β₀ σ_w J_bar *
        (lqrCost A B Q R Sigma_w K - lqrOptValue A B Q R Sigma_w) ≤
      ‖lqrGrad A B Q R Sigma_w K‖ ^ 2 := by
  obtain ⟨hPK_psd, _, _, _, hSK_psd, hSK_lo, _, _⟩ := sublevel_core_bounds hP hK
  rcases hP with ⟨hctrl, hβ₀, _, _, hσ, _, hJ, hR_symm, hR_lo, _, hQ_symm, hQ_lo, _, hSw_symm,
    hSw_lo, _, _⟩
  have hQ_pd := posDef_of_sub_smul_one_posSemidef hQ_symm hβ₀ hQ_lo
  have hR_pd := posDef_of_sub_smul_one_posSemidef hR_symm hβ₀ hR_lo
  have hSw_pd := posDef_of_sub_smul_one_posSemidef hSw_symm (sq_pos_of_pos hσ) hSw_lo
  let Kstar := lqrOptPolicy A B Q R
  have hKstar_stab : (closedLoopMatrix A B Kstar).IsSchurStable :=
    isSchurStable_closedLoopMatrix_lqrOptPolicy hctrl hQ_pd hR_pd
  let SKstar := lqrStateCov A B Sigma_w Kstar
  have hSKstar_psd : SKstar.PosSemidef :=
    hKstar_stab.transpose.posSemidef_steinSeries hSw_pd.posSemidef
  have hSKstar_symm : SKstar.IsSymm := hSKstar_psd.isHermitian.isSymm
  let PK := lqrPolicyCostMatrix A B Q R K
  let EK := lqrNaturalGrad A B Q R K
  let SK := lqrStateCov A B Sigma_w K
  let HK := Matrix.lqrControlHessian B R PK
  have hHK_pd : HK.PosDef := Matrix.posDef_lqrControlHessian B hR_pd hPK_psd
  have hHK_symm : HK.IsSymm := hHK_pd.isHermitian.isSymm
  have hHK_unit : IsUnit HK.det :=
    (Matrix.isUnit_iff_isUnit_det HK).mp (Matrix.isUnit_lqrControlHessian B hR_pd hPK_psd)
  let Δ := Kstar - K
  let Y := HK⁻¹ * EK
  have hHK_Y : HK * Y = EK := by
    dsimp [Y]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv HK hHK_unit, Matrix.one_mul]
  have hHK_inv_symm : (HK⁻¹).IsSymm := hHK_symm.inv
  have hsq_psd : ((Δ + Y)ᵀ * HK * (Δ + Y)).PosSemidef :=
    posSemidef_transpose_mul_mul (Δ + Y) hHK_pd.posSemidef
  have hsq_exp : (Δ + Y)ᵀ * HK * (Δ + Y) =
      Δᵀ * HK * Δ + Δᵀ * EK + EKᵀ * Δ + EKᵀ * HK⁻¹ * EK := by
    have hYT_HK : Yᵀ * HK = EKᵀ := by
      dsimp [Y]; rw [Matrix.transpose_mul, hHK_inv_symm.eq, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul HK hHK_unit, Matrix.mul_one]
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    rw [Matrix.mul_assoc (Δᵀ) HK Y, hHK_Y, hYT_HK]
    dsimp [Y]
    simp only [Matrix.mul_assoc]
    abel
  have hdiff := lqrCost_sub_lqrCost hQ_symm hR_symm hSw_symm hK.1 hKstar_stab
  dsimp only at hdiff
  have htr_nonneg : 0 ≤ (SKstar * ((Δ + Y)ᵀ * HK * (Δ + Y))).trace :=
    trace_mul_nonneg_of_posSemidef hSKstar_psd hsq_psd
  have htr_split : (SKstar * ((Δ + Y)ᵀ * HK * (Δ + Y))).trace =
      (lqrCost A B Q R Sigma_w Kstar - lqrCost A B Q R Sigma_w K) +
        (SKstar * (EKᵀ * HK⁻¹ * EK)).trace := by
    rw [hsq_exp, hdiff]
    simp only [SKstar, Δ, EK, PK, HK, Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc]
    have htr_eq : (SKstar * (EKᵀ * (Kstar - K))).trace =
        (SKstar * ((Kstar - K)ᵀ * EK)).trace := by
      have h1 := Matrix.trace_transpose (SKstar * (EKᵀ * (Kstar - K)))
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hSKstar_symm.eq] at h1
      rw [← h1, Matrix.trace_mul_comm ((Kstar - K)ᵀ * EK)]
    linarith
  have hgap_le1 : lqrCost A B Q R Sigma_w K - lqrOptValue A B Q R Sigma_w ≤
      (SKstar * (EKᵀ * HK⁻¹ * EK)).trace := by
    rw [lqrOptValue_def]; linarith
  have hHK_lo : (HK - β₀ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
    have heq : HK - β₀ • 1 = (R - β₀ • 1) + Bᵀ * PK * B := by
      dsimp [HK]; rw [Matrix.lqrControlHessian_def]; abel
    rw [heq]; exact hR_lo.add (posSemidef_transpose_mul_mul B hPK_psd)
  have hHK_inv_hi : ((1 / β₀) • (1 : Matrix (Fin m) (Fin m) ℝ) - HK⁻¹).PosSemidef := by
    refine smul_one_sub_posSemidef_of_quad_le hHK_inv_symm fun u ↦ ?_
    let w := HK⁻¹ *ᵥ u
    have hu_eq : HK *ᵥ w = u := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv HK hHK_unit, Matrix.one_mulVec]
    have hquad_u : u ⬝ᵥ (HK⁻¹ *ᵥ u) = w ⬝ᵥ (HK *ᵥ w) := by
      calc u ⬝ᵥ (HK⁻¹ *ᵥ u) = (HK *ᵥ w) ⬝ᵥ w := by rw [hu_eq]
        _ = w ⬝ᵥ (HK *ᵥ w) := dotProduct_comm _ _
    rw [hquad_u, ← hu_eq]
    have hw_lo : β₀ * ‖WithLp.toLp 2 w‖ ^ 2 ≤ w ⬝ᵥ (HK *ᵥ w) :=
      quad_ge_of_sub_smul_one_posSemidef hHK_lo w
    have hw_nn : 0 ≤ w ⬝ᵥ (HK *ᵥ w) := quad_nonneg_of_posSemidef hHK_pd.posSemidef w
    have hcs : (w ⬝ᵥ (HK *ᵥ w)) ^ 2 ≤
        ‖WithLp.toLp 2 w‖ ^ 2 * ‖WithLp.toLp 2 (HK *ᵥ w)‖ ^ 2 := by
      rw [dotProduct_eq_inner_toLp, ← mul_pow]
      have hin := abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 (HK *ᵥ w))
      have h0 : 0 ≤ ⟪WithLp.toLp 2 w, WithLp.toLp 2 (HK *ᵥ w)⟫_ℝ := by
        simpa [← dotProduct_eq_inner_toLp] using hw_nn
      rw [abs_of_nonneg h0] at hin
      exact pow_le_pow_left₀ h0 hin 2
    by_cases hw0 : w ⬝ᵥ (HK *ᵥ w) = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < w ⬝ᵥ (HK *ᵥ w) := lt_of_le_of_ne hw_nn (Ne.symm hw0)
      have h1 : β₀ * (w ⬝ᵥ (HK *ᵥ w)) ^ 2 ≤
          (w ⬝ᵥ (HK *ᵥ w)) * ‖WithLp.toLp 2 (HK *ᵥ w)‖ ^ 2 := by
        calc β₀ * (w ⬝ᵥ (HK *ᵥ w)) ^ 2
            ≤ β₀ * (‖WithLp.toLp 2 w‖ ^ 2 * ‖WithLp.toLp 2 (HK *ᵥ w)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs hβ₀.le
          _ = (β₀ * ‖WithLp.toLp 2 w‖ ^ 2) * ‖WithLp.toLp 2 (HK *ᵥ w)‖ ^ 2 := by ring
          _ ≤ (w ⬝ᵥ (HK *ᵥ w)) * ‖WithLp.toLp 2 (HK *ᵥ w)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hw_lo (sq_nonneg _)
      have h2 : β₀ * (w ⬝ᵥ (HK *ᵥ w)) ≤ ‖WithLp.toLp 2 (HK *ᵥ w)‖ ^ 2 := by nlinarith
      rw [one_div_mul_eq_div, le_div_iff₀ hβ₀, mul_comm]
      exact h2
  have hSKstar_tr : SKstar.trace ≤ J_bar / β₀ := by
    have hQK_lo : ((Q + Kstarᵀ * R * Kstar) - β₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      have heq : (Q + Kstarᵀ * R * Kstar) - β₀ • 1 = (Q - β₀ • 1) + Kstarᵀ * R * Kstar := by abel
      rw [heq]; exact hQ_lo.add (posSemidef_transpose_mul_mul Kstar hR_pd.posSemidef)
    have hle := trace_mul_mono_left hQK_lo hSKstar_psd
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at hle
    have hJstar_le_JK : lqrCost A B Q R Sigma_w Kstar ≤ J_bar :=
      (lqrOptValue_le_lqrCost hctrl hQ_pd hR_pd hSw_pd.posSemidef hK.1).trans hK.2
    rw [le_div_iff₀ hβ₀, mul_comm]
    exact hle.trans hJstar_le_JK
  have hgap_le2 : lqrCost A B Q R Sigma_w K - lqrOptValue A B Q R Sigma_w ≤
      (J_bar / β₀ ^ 2) * ‖EK‖ ^ 2 := by
    have hE_hi : ((1 / β₀) • (EKᵀ * EK) - EKᵀ * HK⁻¹ * EK).PosSemidef := by
      have heq : (1 / β₀) • (EKᵀ * EK) - EKᵀ * HK⁻¹ * EK =
          EKᵀ * ((1 / β₀) • 1 - HK⁻¹) * EK := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [heq]; exact posSemidef_transpose_mul_mul EK hHK_inv_hi
    have hle1 := trace_mul_mono_right hSKstar_psd hE_hi
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hle1
    have hSKstar_hi : ((J_bar / β₀) • (1 : Matrix (Fin n) (Fin n) ℝ) - SKstar).PosSemidef := by
      have heq : (J_bar / β₀) • (1 : Matrix (Fin n) (Fin n) ℝ) - SKstar =
          (J_bar / β₀ - SKstar.trace) • 1 + (SKstar.trace • 1 - SKstar) := by
        rw [sub_smul]; abel
      rw [heq]
      exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hSKstar_tr)).add
        (posSemidef_trace_smul_one_sub hSKstar_psd)
    have hEE_psd : (EKᵀ * EK).PosSemidef := by
      simpa using posSemidef_transpose_mul_mul EK Matrix.PosSemidef.one
    have hle2 := trace_mul_mono_left hSKstar_hi hEE_psd
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      trace_transpose_mul_self_eq_norm_sq] at hle2
    calc lqrCost A B Q R Sigma_w K - lqrOptValue A B Q R Sigma_w
        ≤ (SKstar * (EKᵀ * HK⁻¹ * EK)).trace := hgap_le1
      _ ≤ (1 / β₀) * (SKstar * (EKᵀ * EK)).trace := hle1
      _ ≤ (1 / β₀) * ((J_bar / β₀) * ‖EK‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = (J_bar / β₀ ^ 2) * ‖EK‖ ^ 2 := by field_simp [hβ₀.ne']
  have hSK2_lo : (SK * SK - (σ_w ^ 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have hSK_symm : SK.IsSymm := hSK_psd.isHermitian.isSymm
    let D₀ := SK - (σ_w ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hD₀_symm : D₀.IsSymm := hSK_symm.sub (Matrix.isSymm_one.smul _)
    have hD₀_sq : (D₀ᵀ * D₀).PosSemidef := by
      simpa using posSemidef_transpose_mul_mul D₀ Matrix.PosSemidef.one
    have hid : SK * SK - (σ_w ^ 4) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        D₀ᵀ * D₀ + (2 * σ_w ^ 2) • D₀ := by
      rw [hD₀_symm.eq]
      dsimp [D₀]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
      ext i j; simp; ring
    rw [hid]
    exact hD₀_sq.add (hSK_lo.smul (by positivity))
  have hgrad_low : 4 * σ_w ^ 4 * ‖EK‖ ^ 2 ≤ ‖lqrGrad A B Q R Sigma_w K‖ ^ 2 := by
    have hSK_symm : SK.IsSymm := hSK_psd.isHermitian.isSymm
    rw [lqrGrad_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_pow, ← trace_mul_transpose_self_eq_norm_sq (EK * SK), Matrix.transpose_mul, hSK_symm.eq]
    have htr_assoc : (EK * SK * (SK * EKᵀ)).trace =
        (EK * (SK * SK) * EKᵀ).trace := by simp only [Matrix.mul_assoc]
    rw [htr_assoc]
    have hE_lo : (EK * (SK * SK) * EKᵀ - (σ_w ^ 4) • (EK * EKᵀ)).PosSemidef := by
      have heq : EK * (SK * SK) * EKᵀ - (σ_w ^ 4) • (EK * EKᵀ) =
          EK * (SK * SK - (σ_w ^ 4) • 1) * EKᵀ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [heq]; exact posSemidef_mul_transpose_mul EK hSK2_lo
    have htr0 := hE_lo.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      trace_mul_transpose_self_eq_norm_sq] at htr0
    linarith
  have hmu_eq : 2 * lqrPLConst β₀ σ_w J_bar = 4 * β₀ ^ 2 * σ_w ^ 4 / J_bar := by
    rw [lqrPLConst_def]
    have hz4 : lqrZeta β₀ σ_w J_bar ^ 4 = (J_bar / (β₀ * σ_w ^ 2)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, lqrZeta_sq_eq hβ₀ hσ hJ]
    rw [hz4]; field_simp [hβ₀.ne', hσ.ne', hJ.ne']; ring
  rw [hmu_eq]
  calc (4 * β₀ ^ 2 * σ_w ^ 4 / J_bar) *
          (lqrCost A B Q R Sigma_w K - lqrOptValue A B Q R Sigma_w)
      ≤ (4 * β₀ ^ 2 * σ_w ^ 4 / J_bar) * ((J_bar / β₀ ^ 2) * ‖EK‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgap_le2 (by positivity)
    _ = 4 * σ_w ^ 4 * ‖EK‖ ^ 2 := by field_simp [hβ₀.ne', hJ.ne']
    _ ≤ ‖lqrGrad A B Q R Sigma_w K‖ ^ 2 := hgrad_low

/-- **Combined LQR sublevel landscape regularity theorem**: packages closed-loop exponential
contraction, policy norm boundedness, policy gradient boundedness, local $(L, D)$-smoothness
(with Schur stability preserved across the $D$-ball), and Polyak–Łojasiewicz gradient domination
over `lqrSublevelSet A B Q R Sigma_w J_bar`. -/
theorem lqrCost_landscape_properties {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Sigma_w : Matrix (Fin n) (Fin n) ℝ}
    {β₀ β₁ σ_w ψ J_bar : ℝ} (hn : 0 < n)
    (hP : IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar) :
    1 ≤ lqrZeta β₀ σ_w J_bar ∧
      (∀ K ∈ lqrSublevelSet A B Q R Sigma_w J_bar,
        (∀ k : ℕ, ‖closedLoopMatrix A B K ^ k‖ ≤
          lqrZeta β₀ σ_w J_bar * (1 - lqrXi β₀ σ_w J_bar) ^ k) ∧
        ‖K‖ ≤ lqrZeta β₀ σ_w J_bar ∧
        ‖lqrGrad A B Q R Sigma_w K‖ ≤ lqrGradBound β₀ σ_w ψ J_bar ∧
        (∀ K' : Matrix (Fin m) (Fin n) ℝ,
          ‖K' - K‖ ≤ lqrSmoothRadius β₀ σ_w ψ J_bar →
          (closedLoopMatrix A B K').IsSchurStable ∧
            ‖lqrGrad A B Q R Sigma_w K' - lqrGrad A B Q R Sigma_w K‖ ≤
              lqrSmoothConst n β₀ σ_w ψ J_bar * ‖K' - K‖) ∧
        2 * lqrPLConst β₀ σ_w J_bar *
            (lqrCost A B Q R Sigma_w K - lqrOptValue A B Q R Sigma_w) ≤
          ‖lqrGrad A B Q R Sigma_w K‖ ^ 2) := by
  refine ⟨by linarith [two_le_lqrZeta_of_nonempty hn hP], fun K hK ↦
    ⟨norm_closedLoopMatrix_pow_le hn hP hK,
      norm_policy_le_lqrZeta hP hK,
      norm_lqrGrad_le_lqrGradBound hP hK,
      fun K' hdist ↦ ⟨isSchurStable_of_norm_sub_le_lqrSmoothRadius hP hK hdist,
        norm_lqrGrad_sub_le_lqrSmoothConst hP hK hdist⟩,
      lqrPLConst_mul_sub_le_norm_lqrGrad_sq hP hK⟩⟩

end SublevelRegularity

/-! ### Section 4: Concrete controllable `Fin 2` benchmark and source discrepancy counterexamples -/

section BenchmarkAndErrata

private lemma isControllable_of_one {A : Matrix (Fin 2) (Fin 2) ℝ} :
    Matrix.IsControllable A (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  simpa using hx 0

private lemma isSchurStable_shift_fin_two {c : ℝ} :
    (!![(0 : ℝ), c; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable := by
  refine IsNilpotent.isSchurStable ⟨2, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma frobenius_norm_one_fin_two :
    ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 := by
  have hsq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [← trace_transpose_mul_self_eq_norm_sq]
    simp [Matrix.trace_one]; norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

/-- **Joint non-vacuity witness on a controllable two-state system**: there exist concrete
two-dimensional controllable LQR data `(A, B, Q, R, Sigma_w)` and positive parameters
`(β₀, β₁, σ_w, ψ, J_bar)` satisfying `IsLQRParamBound` together with a non-optimal stabilizing
policy `K₀ ∈ lqrSublevelSet` with strictly positive suboptimality gap. -/
theorem exists_isLQRParamBound_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (Q R Sigma_w : Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ σ_w ψ J_bar : ℝ)
      (K₀ : Matrix (Fin 2) (Fin 2) ℝ),
      IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar ∧
        K₀ ∈ lqrSublevelSet A B Q R Sigma_w J_bar ∧
        lqrOptValue A B Q R Sigma_w < lqrCost A B Q R Sigma_w K₀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let Sigma_w : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hctrl : Matrix.IsControllable A B := isControllable_of_one
  have h0_stab : (closedLoopMatrix A B 0).IsSchurStable := by
    have hcl : closedLoopMatrix A B 0 = 0 := by rw [closedLoopMatrix_def]; simp [A, B]
    rw [hcl]; exact Matrix.isSchurStable_zero
  have hSK0 : lqrStateCov A B Sigma_w 0 = 1 := by
    refine (eq_lqrStateCov_of_eq_add_mul_transpose h0_stab ?_).symm
    rw [closedLoopMatrix_def]; simp [A, B, Sigma_w]
  have hJ0 : lqrCost A B Q R Sigma_w 0 = 1 := by
    rw [lqrCost_def, hSK0]; simp [Q, R, Matrix.trace_one]
  have hQ_pd : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR_pd : R.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hopt_le1 : lqrOptValue A B Q R Sigma_w ≤ 1 :=
    (lqrOptValue_le_lqrCost hctrl hQ_pd hR_pd Matrix.PosSemidef.one h0_stab).trans_eq hJ0
  have hcl_K0 : closedLoopMatrix A B K₀ = (1 / 2 : ℝ) • 1 := by
    rw [closedLoopMatrix_def]; simp [A, B, K₀]
  have hK0_stab : (closedLoopMatrix A B K₀).IsSchurStable := by
    rw [hcl_K0]; exact Matrix.isSchurStable_smul_one (by norm_num)
  have hSK_K0 : lqrStateCov A B Sigma_w K₀ = (4 / 3 : ℝ) • 1 := by
    refine (eq_lqrStateCov_of_eq_add_mul_transpose hK0_stab ?_).symm
    rw [hcl_K0]; ext i j; simp [Sigma_w, Matrix.one_apply]; split_ifs <;> norm_num
  have hJK0 : lqrCost A B Q R Sigma_w K₀ = 5 / 3 := by
    rw [lqrCost_def, hSK_K0]
    have hQR : (Q + K₀ᵀ * R * K₀) * ((4 / 3 : ℝ) • 1) = (5 / 6 : ℝ) • 1 := by
      ext i j; simp [Q, R, K₀, Matrix.one_apply]; split_ifs <;> norm_num
    rw [hQR, Matrix.trace_smul, Matrix.trace_one]; norm_num
  refine ⟨A, B, Q, R, Sigma_w, 1 / 2, 1 / 2, 1, 2, 8, K₀, ?_, ⟨hK0_stab, by linarith⟩, by linarith⟩
  have hzero_psd : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.zero
  refine ⟨hctrl, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    Matrix.isSymm_one.smul _, by simpa [R] using hzero_psd, by simpa [R] using hzero_psd,
    Matrix.isSymm_one.smul _, by simpa [Q] using hzero_psd, by simpa [Q] using hzero_psd,
    Matrix.isSymm_one, by simpa [Sigma_w] using hzero_psd, frobenius_norm_one_fin_two, by linarith⟩

/-- **Counterexample to the transposed covariance typo**: on a genuine controllable two-state
system satisfying all standing positive-definiteness assumptions (`Q ≻ 0`, `R ≻ 0`, `Sigma_w ≻ 0`)
and a Schur-stable gain `K`, the true stationary state covariance `Σ_K = lqrStateCov A B Sigma_w K`
does not satisfy the transposed equation `Σ = Σ_w + (A + B K)ᵀ Σ (A + B K)`, and replacing
`Σ_K` by `Matrix.steinSeries (closedLoopMatrix A B K) Sigma_w` strictly changes the LQR trace
objective. -/
theorem counterexample_stationaryCov_transpose_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (Q Sigma_w : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ),
      Matrix.IsControllable A B ∧ Q.PosDef ∧ R.PosDef ∧ Sigma_w.PosDef ∧
        (closedLoopMatrix A B K).IsSchurStable ∧
        lqrStateCov A B Sigma_w K ≠
          Sigma_w + (closedLoopMatrix A B K)ᵀ * lqrStateCov A B Sigma_w K *
            closedLoopMatrix A B K ∧
        ((Q + Kᵀ * R * K) * Matrix.steinSeries (closedLoopMatrix A B K) Sigma_w).trace ≠
          lqrCost A B Q R Sigma_w K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Sigma_w : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 1) (Fin 2) ℝ := 0
  have hcl : closedLoopMatrix A B K = A := by rw [closedLoopMatrix_def]; simp [K]
  have hstab : (closedLoopMatrix A B K).IsSchurStable := by
    rw [hcl]; exact isSchurStable_shift_fin_two
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congr_fun (hx 0) 0
    have h1 := congr_fun (hx 1) 0
    simp only [pow_zero, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    have hx1 : x 1 = 0 := by simpa using h0
    have hx0 : x 0 = 0 := by simpa [hx1] using h1
    ext i; fin_cases i <;> assumption
  have hQ_pd : Q.PosDef := by
    have hsym : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    have hlo : (Q - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
      refine posSemidef_of_isSymm_of_quad_nonneg (hsym.sub (Matrix.isSymm_one.smul _)) fun x ↦ ?_
      have hquad : x ⬝ᵥ (Q - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x = x 0 ^ 2 := by
        simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hquad]; exact sq_nonneg (x 0)
    exact posDef_of_sub_smul_one_posSemidef hsym zero_lt_one hlo
  have hSK : lqrStateCov A B Sigma_w K = !![2, 0; 0, 1] := by
    refine (eq_lqrStateCov_of_eq_add_mul_transpose hstab ?_).symm
    rw [hcl]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, Sigma_w]; norm_num
  have hSalt : Matrix.steinSeries (closedLoopMatrix A B K) Sigma_w = !![1, 0; 0, 2] := by
    refine (hstab.eq_steinSeries_of_steinLinearMap_eq ?_).symm
    rw [hcl, Matrix.steinLinearMap_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Sigma_w, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨A, B, Q, Sigma_w, R, K, hctrl, hQ_pd, Matrix.PosDef.one, Matrix.PosDef.one, hstab,
    ?_, ?_⟩
  · rw [hSK, hcl]
    intro hbad
    have h00 := congr_fun (congr_fun hbad 0) 0
    simp [A, Sigma_w, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · rw [lqrCost_def, hSK, hSalt]
    intro hbad
    simp [Q, K, Matrix.trace, Fin.sum_univ_two] at hbad
    norm_num at hbad

/-- **Counterexample to the norm-power contraction formula**: there exist two-dimensional
controllable LQR data `(A, B, Q, R, Sigma_w)`, parameters `(β₀, β₁, σ_w, ψ, J_bar)` satisfying
`IsLQRParamBound`, a policy `K ∈ lqrSublevelSet`, and a step `k : ℕ` such that both
`‖closedLoopMatrix A B K‖ ^ k` (Frobenius norm power) and `‖closedLoopMatrix A B K *ᵥ v‖_2 ^ k`
strictly exceed `lqrZeta β₀ σ_w J_bar * (1 - lqrXi β₀ σ_w J_bar) ^ k` for a unit vector `v`. -/
theorem counterexample_norm_pow_closedLoop_fin_two :
    ∃ (A B Q R Sigma_w : Matrix (Fin 2) (Fin 2) ℝ) (β₀ β₁ σ_w ψ J_bar : ℝ)
      (K : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) (v : Fin 2 → ℝ),
      IsLQRParamBound A B Q R Sigma_w β₀ β₁ σ_w ψ J_bar ∧
        K ∈ lqrSublevelSet A B Q R Sigma_w J_bar ∧
        ‖WithLp.toLp 2 v‖ = 1 ∧
        lqrZeta β₀ σ_w J_bar * (1 - lqrXi β₀ σ_w J_bar) ^ k <
          ‖WithLp.toLp 2 (closedLoopMatrix A B K *ᵥ v)‖ ^ k ∧
        lqrZeta β₀ σ_w J_bar * (1 - lqrXi β₀ σ_w J_bar) ^ k <
          ‖closedLoopMatrix A B K‖ ^ k := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let Sigma_w : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := 0
  let v : Fin 2 → ℝ := ![0, 1]
  have hctrl : Matrix.IsControllable A B := isControllable_of_one
  have hnegA_stab : (closedLoopMatrix A B (-A)).IsSchurStable := by
    have hcl : closedLoopMatrix A B (-A) = 0 := by rw [closedLoopMatrix_def]; simp [B]
    rw [hcl]; exact Matrix.isSchurStable_zero
  have hSK_negA : lqrStateCov A B Sigma_w (-A) = 1 := by
    refine (eq_lqrStateCov_of_eq_add_mul_transpose hnegA_stab ?_).symm
    rw [closedLoopMatrix_def]; simp [B, Sigma_w]
  have hJ_negA : lqrCost A B Q R Sigma_w (-A) = 3 := by
    rw [lqrCost_def, hSK_negA, Matrix.mul_one]
    simp [Q, R, A, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
  have hopt_le : lqrOptValue A B Q R Sigma_w ≤ 16 / 4 := by
    calc lqrOptValue A B Q R Sigma_w
        ≤ lqrCost A B Q R Sigma_w (-A) :=
          lqrOptValue_le_lqrCost hctrl (Matrix.PosDef.one.smul (by norm_num))
            (Matrix.PosDef.one.smul (by norm_num)) Matrix.PosSemidef.one hnegA_stab
      _ = 3 := hJ_negA
      _ ≤ 16 / 4 := by norm_num
  have hcl : closedLoopMatrix A B K = A := by rw [closedLoopMatrix_def]; simp [K]
  have hstab : (closedLoopMatrix A B K).IsSchurStable := by
    rw [hcl]; exact isSchurStable_shift_fin_two
  have hSK : lqrStateCov A B Sigma_w K = !![5, 0; 0, 1] := by
    refine (eq_lqrStateCov_of_eq_add_mul_transpose hstab ?_).symm
    rw [hcl]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, Sigma_w]; norm_num
  have hJK : lqrCost A B Q R Sigma_w K = 3 := by
    rw [lqrCost_def, hSK]
    simp [Q, K, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hv_unit : ‖WithLp.toLp 2 v‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]; simp [v, Fin.sum_univ_two]
  have hv_norm : ‖WithLp.toLp 2 (closedLoopMatrix A B K *ᵥ v)‖ = 2 := by
    rw [PiLp.norm_eq_of_L2, closedLoopMatrix_def]
    simp [A, B, K, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hF_norm : ‖closedLoopMatrix A B K‖ = 2 := by
    have hsq : ‖closedLoopMatrix A B K‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [← trace_transpose_mul_self_eq_norm_sq]
      simp [closedLoopMatrix_def, A, B, K, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
      norm_num
    have hle_two : ‖closedLoopMatrix A B K‖ ≤ 2 := le_of_sq_le_sq hsq.le (by norm_num)
    have htwo_le : 2 ≤ ‖closedLoopMatrix A B K‖ := by
      have h1 := norm_mulVec_le_frobenius (closedLoopMatrix A B K) v
      rwa [hv_norm, hv_unit, mul_one] at h1
    exact le_antisymm hle_two htwo_le
  have hζ_lt : lqrZeta (1 / 2) 1 16 * (1 - lqrXi (1 / 2) 1 16) ^ 3 < (2 : ℝ) ^ 3 := by
    have hζ_lt6 : lqrZeta (1 / 2) 1 16 < 6 := by
      rw [lqrZeta_def]
      have h32 : (16 : ℝ) / ((1 / 2) * 1 ^ 2) = 32 := by norm_num
      rw [h32]
      have hsq : Real.sqrt 32 ^ 2 < (6 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 32]
    have hxi_bounds : 0 < 1 - lqrXi (1 / 2) 1 16 ∧ 1 - lqrXi (1 / 2) 1 16 < 1 := by
      rw [lqrXi_def, lqrZeta_sq_eq (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hpow_lt : (1 - lqrXi (1 / 2) 1 16) ^ 3 ≤ 1 :=
      pow_le_one₀ hxi_bounds.1.le hxi_bounds.2.le
    calc lqrZeta (1 / 2) 1 16 * (1 - lqrXi (1 / 2) 1 16) ^ 3
        ≤ lqrZeta (1 / 2) 1 16 * 1 :=
          mul_le_mul_of_nonneg_left hpow_lt (by rw [lqrZeta_def]; positivity)
      _ < 6 := by linarith
      _ < (2 : ℝ) ^ 3 := by norm_num
  have hzero_psd : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.zero
  refine ⟨A, B, Q, R, Sigma_w, 1 / 2, 1 / 2, 1, 2, 16, K, 3, v, ?_, ⟨hstab, by rw [hJK]; norm_num⟩,
    hv_unit, ?_, ?_⟩
  · exact ⟨hctrl, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
      Matrix.isSymm_one.smul _, by simpa [R] using hzero_psd, by simpa [R] using hzero_psd,
      Matrix.isSymm_one.smul _, by simpa [Q] using hzero_psd, by simpa [Q] using hzero_psd,
      Matrix.isSymm_one, by simpa [Sigma_w] using hzero_psd, frobenius_norm_one_fin_two, hopt_le⟩
  · rwa [hv_norm]
  · rwa [hF_norm]

end BenchmarkAndErrata

end Papers.arxiv_2507_15806
