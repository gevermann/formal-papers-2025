module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.SignAlignedTransfer
public import Papers.arxiv_2508_02412.ThirdMomentSliceLinearization
public import Papers.arxiv_2508_02412.TobiAffineEquivariance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Asymptotic Normality of the Third-Order Blind Identification (TOBI) Estimator

This module formalizes the standardized linearization and
multivariate asymptotic normality of Section 5 of Una Radojičić,
Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using skewness*,
`arXiv:2508.02412v1`:

1. `tobi_std_linearization`: $O_P(n^{-1/2})$ rate, full
   standardized first-order expansion, and orthogonal-complement CLT linearization of the
   hemisphere-aligned sample TOBI estimator $\hat{\boldsymbol{\theta}}_{\mathrm{L}}$ under the
   standardized mixture.
2. `limiting_tobiEstimator`: multivariate asymptotic normality of
   $\hat{\boldsymbol{\theta}}_{\mathrm{L}} / \|\hat{\boldsymbol{\theta}}_{\mathrm{L}}\|$ with
   limiting covariance $C_0(\beta,\tau)(\tau/\|\boldsymbol{\theta}\|^2)
   \mathbf{Q}_{\boldsymbol{\theta}}\boldsymbol{\Sigma}^{-1}\mathbf{Q}_{\boldsymbol{\theta}}$.

## Source correspondence

Formalizes Section 5 (`\label{theo:limiting_2}`, `main.tex` lines 369–381) and Appendix A
(`\label{lem:tobi_linearization}`, `main.tex` lines 1575–1654) of
`main.tex` (`arXiv:2508.02412v1`).

## Formalization Notes

See `TobiSampleRegularity` and `README.md#formalization-notes` (Erratum #2: almost-sure
affine equivariance in `\label{lem:tobi_ae}` requires $n \ge p + 2$ when $p \ge 2$, which holds
eventually as $n \to \infty$ in `\label{theo:limiting_2}`).
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Rank-One TOBI Expansion Under Standardized Mixtures -/

section TobiStdLinearization

private lemma toEuclideanLin_ofLp_tb {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma inner_eq_dotProduct_tb {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_tb {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← inner_eq_dotProduct_tb, real_inner_self_eq_norm_sq]

private lemma sum_sq_thirdMomentSliceMatrix_std_eq {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    let T₀ := thirdMomentSliceMatrix
      (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
    let β := mixtureBeta α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (Real.sqrt (1 + β * τ))⁻¹
    let u := ‖m‖⁻¹ • m
    ∑ k : Fin p, (T₀ k) ^ 2 =
      (β ^ 2 * mixtureGamma α₁ α₂ ^ 2 * Δ ^ 6 * τ ^ 3) • Matrix.vecMulVec u.ofLp u.ofLp := by
  dsimp only
  set T₀ := thirdMomentSliceMatrix
    (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  have hβ : 0 ≤ β := mul_nonneg hα₁ hα₂
  have h1βτ : 0 < 1 + β * τ := by positivity
  have hΔ_rpow : Δ = (1 + β * τ) ^ (-(1 : ℝ) / 2) := by
    dsimp only [Δ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1βτ.le]; congr 1; ring
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hm_sq : ∑ k : Fin p, m.ofLp k ^ 2 = τ := by
    dsimp only [τ]; rw [← dotProduct_ofLp_self_tb, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ sq (m.ofLp k)
  have hm_dot : m.ofLp ⬝ᵥ m.ofLp = τ := dotProduct_ofLp_self_tb m
  have hT₀ (k : Fin p) :
      T₀ k = (β * γ * Δ ^ 3 * m.ofLp k) • Matrix.vecMulVec m.ofLp m.ofLp := by
    dsimp only [T₀, β, γ, Δ, τ]
    rw [thirdMomentSliceMatrix_whitened_eq hα₁ hα₂ hsum m k, ← hΔ_rpow]
  ext i j
  simp only [Matrix.sum_apply, sq, Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hterm (k : Fin p) : (T₀ k * T₀ k) i j =
      (β ^ 2 * γ ^ 2 * Δ ^ 6 * τ * (m.ofLp i * m.ofLp j)) * m.ofLp k ^ 2 := by
    rw [hT₀ k, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
      smul_smul, smul_smul, hm_dot, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hm_sq]
  have htau : τ * (‖m‖⁻¹ * ‖m‖⁻¹) = 1 := by
    dsimp only [τ]; field_simp [hm_norm]
  calc (β ^ 2 * γ ^ 2 * Δ ^ 6 * τ * (m.ofLp i * m.ofLp j)) * τ
      = (β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 2 * (τ * (‖m‖⁻¹ * ‖m‖⁻¹))) *
          (m.ofLp i * m.ofLp j) := by rw [htau]; ring
    _ = _ := by ring

private lemma orthComplProjMatrix_toEuclideanLin_T₀ {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p))
    (k : Fin p) (v : EuclideanSpace ℝ (Fin p)) :
    (orthComplProjMatrix m).toEuclideanLin
      ((thirdMomentSliceMatrix
        (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)) k).toEuclideanLin
          v) = 0 := by
  rw [thirdMomentSliceMatrix_whitened_eq hα₁ hα₂ hsum m k]
  have hmul : ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ *
        ((1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 3 * m k) •
      Matrix.vecMulVec m.ofLp m.ofLp).toEuclideanLin v =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ *
        ((1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 3 * m k *
        (m.ofLp ⬝ᵥ v.ofLp)) • m := by
    ext i
    simp only [toEuclideanLin_ofLp_tb, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]
    ring
  rw [hmul, map_smul, toEuclideanLin_orthComplProjMatrix_self, smul_zero]

private lemma T₀_toEuclideanLin_unit {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) (k : Fin p) :
    (thirdMomentSliceMatrix
      (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)) k).toEuclideanLin
        (‖m‖⁻¹ • m) =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ *
        ((Real.sqrt (1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2))⁻¹) ^ 3 * ‖m‖ * m.ofLp k) • m := by
  set β := mixtureBeta α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  have h1βτ : 0 < 1 + β * τ := by
    have : 0 ≤ β := mul_nonneg hα₁ hα₂
    positivity
  have hΔ_rpow : Δ = (1 + β * τ) ^ (-(1 : ℝ) / 2) := by
    dsimp only [Δ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1βτ.le]; congr 1; ring
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hdot : m.ofLp ⬝ᵥ (‖m‖⁻¹ • m).ofLp = ‖m‖ := by
    rw [WithLp.ofLp_smul, dotProduct_smul, dotProduct_ofLp_self_tb, smul_eq_mul, sq, ← mul_assoc,
      inv_mul_cancel₀ hm_norm, one_mul]
  have hΔ_rpow' : (1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2) ^ (-(1 : ℝ) / 2) = Δ := hΔ_rpow.symm
  rw [thirdMomentSliceMatrix_whitened_eq hα₁ hα₂ hsum m k]
  ext i
  simp only [toEuclideanLin_ofLp_tb, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot,
    PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul, hΔ_rpow']
  dsimp only [β, Δ, τ]; ring

private lemma sampleTobiMatrix_std_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let T₀ := thirdMomentSliceMatrix
      (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
    let β := mixtureBeta α₁ α₂
    let Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
    let u := ‖m‖⁻¹ • m
    let ψ := β ^ 2 * mixtureGamma α₁ α₂ ^ 2 * Δ ^ 6 * (‖m‖ ^ 2) ^ 3
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    let T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (zFin n ω))
    let H_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ sampleTobiMatrix (whitenSample (zFin n ω))
    IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n • (H_hat n ω - ψ • Matrix.vecMulVec u.ofLp u.ofLp)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (H_hat n ω - ψ • Matrix.vecMulVec u.ofLp u.ofLp) -
          ∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
            T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))) := by
  dsimp only
  set T₀ := thirdMomentSliceMatrix
    (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
  set β := mixtureBeta α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  set u := ‖m‖⁻¹ • m
  set ψ := β ^ 2 * mixtureGamma α₁ α₂ ^ 2 * Δ ^ 6 * τ ^ 3
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (zFin n ω))
  set H_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleTobiMatrix (whitenSample (zFin n ω))
  have hsum_sq : ∑ k : Fin p, (T₀ k) ^ 2 = ψ • Matrix.vecMulVec u.ofLp u.ofLp :=
    sum_sq_thirdMomentSliceMatrix_std_eq hα₁ hα₂ hsum hm
  have hquad_k (k : Fin p) : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • ((T_hat n ω k) ^ 2 - (T₀ k) ^ 2) -
        ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
          T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))) := by
    have hTk := std_sampleThirdMomentSlice_isBigOInProb hα₁ hα₂ hsum m hz k
    have hprod : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (Real.sqrt n • (T_hat n ω k - T₀ k)) * (T_hat n ω k - T₀ k)) :=
      ((isBigOInProb_norm_iff.mpr hTk.1).mul_isLittleOInProb
        (isLittleOInProb_norm_iff.mpr hTk.2)).of_norm_le zero_le_one
          (Eventually.of_forall fun n ω ↦ by
            rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            exact Matrix.frobenius_norm_mul _ _)
    refine hprod.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  have hlin : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (H_hat n ω - ψ • Matrix.vecMulVec u.ofLp u.ofLp) -
        ∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
          T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))) := by
    refine (isLittleOInProb_sum hquad_k).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only [H_hat]
    rw [sampleTobiMatrix_eq_sum_sq, ← hsum_sq, ← Finset.sum_sub_distrib, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
  have hsum_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      ∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
        T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))) := by
    refine isBigOInProb_sum fun k ↦ ?_
    have hTk := (std_sampleThirdMomentSlice_isBigOInProb hα₁ hα₂ hsum m hz k).1
    exact (isBigOInProb_matrix_mul hTk (IsBigOInProb.const (T₀ k))).add
      (isBigOInProb_matrix_mul (IsBigOInProb.const (T₀ k)) hTk)
  have hbigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (H_hat n ω - ψ • Matrix.vecMulVec u.ofLp u.ofLp)) :=
    ((IsBigOInProb.of_isLittleOInProb hlin).add hsum_O).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  exact ⟨hbigO, hlin⟩

private lemma rawSecondMomentMatrix_toEuclideanLin_tb {p n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin p)) (m : EuclideanSpace ℝ (Fin p)) :
    (rawSecondMomentMatrix z).toEuclideanLin m =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i).ofLp) • z i := by
  ext r
  simp only [toEuclideanLin_ofLp_tb, Matrix.mulVec, dotProduct, rawSecondMomentMatrix_apply,
    PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma isLittleOInProb_norm_le_toEuclideanLin {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin q)} (hf : IsLittleOInProb P f) :
    IsLittleOInProb P (fun n ω ↦ M.toEuclideanLin (f n ω)) :=
  hf.of_norm_le (norm_nonneg M) (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)

private lemma leadingEigenvector_linearization_frob {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)]
    {ψ : ℝ} (hψ : 0 < ψ) {h : EuclideanSpace ℝ (Fin p)} (hh : ‖h‖ = 1)
    {H : (n : ℕ) → Ω n → Matrix (Fin p) (Fin p) ℝ}
    (hH_symm : ∀ n ω, (H n ω).IsSymm)
    (hH : IsBigOInProb P (fun n ω ↦ Real.sqrt n • (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp)))
    {u : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)}
    (hu : ∀ n ω, IsLeadingUnitEigenvector (H n ω) (u n ω)) :
    IsLittleOInProb P (fun n ω ↦
      Real.sqrt n • (hemisphereSign h (u n ω) • u n ω - h) -
        ψ⁻¹ • Matrix.toEuclideanLin ((1 : Matrix (Fin p) (Fin p) ℝ) -
          Matrix.vecMulVec h.ofLp h.ofLp)
          (Matrix.toEuclideanLin
            (Real.sqrt n • (H n ω - ψ • Matrix.vecMulVec h.ofLp h.ofLp)) h)) := by
  refine leadingEigenvector_linearization hψ hh hH_symm ?_ hu
  rw [isBigOInProb_def]
  intro η hη
  obtain ⟨K, hK, hev⟩ := (isBigOInProb_def P _).mp hH η hη
  refine ⟨K, hK, hev.mono fun n hn ↦ (measureReal_mono ?_ (measure_ne_top (P n) _)).trans_lt hn⟩
  intro ω (hω : K < _)
  refine hω.trans_le ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  exact norm_toEuclideanLin_le _ v

/-- **Standardized $O_P(n^{-1/2})$ rate and full/orthogonal linearizations of sample TOBI
(`\label{lem:tobi_linearization}`, `main.tex` lines 1577–1583)**:
for standardized observations $\mathbf{z}_i \sim \alpha_1\mathcal{N}_p(-\alpha_2\mathbf{m},
\mathbf{I}_p) + \alpha_2\mathcal{N}_p(\alpha_1\mathbf{m}, \mathbf{I}_p)$ and
$s_z \in \{-1, 1\}$ hemisphere-aligned with $\mathbf{u} = \mathbf{m}/\|\mathbf{m}\|$,
1. $\sqrt{n}(s_z \hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{z}_i) -
   \{\tau(1 + \beta\tau)\}^{-1/2}\mathbf{m}) = O_P(1)$;
2. $\sqrt{n}(s_z \hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{z}_i) -
   \{\tau(1 + \beta\tau)\}^{-1/2}\mathbf{m})$ admits the full first-order expansion of
   `\label{lem:tobi_linearization}`;
3. projecting onto $\mathrm{im}(\mathbf{Q}_{\mathbf{m}})$ yields the centered polynomial
   average $\Delta \bar{G}_0(\mathbf{z}) + o_P(1)$. -/
theorem tobi_std_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (Real.sqrt (1 + β * τ))⁻¹
    let H := Δ / ‖m‖
    let Q := orthComplProjMatrix m
    let P_m := lineProjMatrix m
    let zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
    let u := ‖m‖⁻¹ • m
    let s_z : ℕ → Ω → ℝ := fun n ω ↦
      hemisphereSign u (measurableLeadingEigenvector (sampleTobiMatrix (whitenSample (zFin n ω))))
    let G_T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
      (-(β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹ - Δ * ⟪u, y⟫ +
          (β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹ * ⟪u, y⟫ ^ 2) •
        Q.toEuclideanLin y
    IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n • (s_z n ω • tobiSampleEstimator (zFin n ω) - H • m)) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (s_z n ω • tobiSampleEstimator (zFin n ω) - H • m) -
          (-(Δ / ‖m‖) • (Q + (1 / 2 * Δ ^ 2) • P_m).toEuclideanLin
              (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
                (1 + β * τ) • m)) -
            (β * γ * τ * Δ ^ 3 * ‖m‖)⁻¹ •
              Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) +
            (β * γ * τ ^ 2 * Δ * ‖m‖)⁻¹ • Q.toEuclideanLin
              (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
                (β * γ * τ ^ 2) • m)))) ∧
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Q.toEuclideanLin
            (Real.sqrt n • (s_z n ω • tobiSampleEstimator (zFin n ω) - H • m)) -
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, G_T (z i.1 ω))) := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  set H := Δ / ‖m‖
  set Q := orthComplProjMatrix m
  set P_m := lineProjMatrix m
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set C₂ := popCovMatrix μ_z
  set A₀ := posDefInvSqrt C₂
  set T₀ := thirdMomentSliceMatrix (whitenMeasure μ_z)
  set zFin : (n : ℕ) → Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun _ ω i ↦ z i.1 ω
  set u := ‖m‖⁻¹ • m
  set ψ := β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3
  set u_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ measurableLeadingEigenvector (sampleTobiMatrix (whitenSample (zFin n ω)))
  set s_z : ℕ → Ω → ℝ := fun n ω ↦ hemisphereSign u (u_hat n ω)
  set A_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ posDefInvSqrt (sampleCovMatrix (zFin n ω))
  set T_hat : ℕ → Ω → Fin p → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleThirdMomentSliceMatrix (whitenSample (zFin n ω))
  set H_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ sampleTobiMatrix (whitenSample (zFin n ω))
  have hβ : 0 < β := mixtureBeta_pos hα₂ hα
  have hγ : 0 < γ := mixtureGamma_pos hα
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have h1βτ : 0 < 1 + β * τ := by positivity
  have hΔ : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr h1βτ)
  have hψ : 0 < ψ := by positivity
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)), inv_mul_cancel₀ hm_norm]
  have hp_pos : 0 < p := by
    by_contra! hp0; have : p = 0 := Nat.le_zero.mp hp0; subst this; exact hm (Subsingleton.elim _ _)
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hC₂_eq : C₂ = (1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp :=
    cov_x hα₁ hα₂.le hsum m Matrix.PosSemidef.one
  have hQ_u : (1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec u.ofLp u.ofLp = Q := by
    have hl : lineProjMatrix u = lineProjMatrix m := by
      rw [lineProjMatrix_of_norm_eq_one hu, lineProjMatrix_def]
      ext i j
      simp only [u, PiLp.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.smul_apply]
      field_simp [hm_norm]
    rw [← lineProjMatrix_of_norm_eq_one hu, hl, ← orthComplProjMatrix_def]
  have hA₀m : A₀.toEuclideanLin m = Δ • m := by
    ext i; dsimp only [A₀]; rw [toEuclideanLin_ofLp_tb, hC₂_eq]
    simpa [Δ, τ] using congrFun (posDefInvSqrt_mulVec_self m hβ.le) i
  have hA₀u : A₀.toEuclideanLin u = H • m := by
    dsimp only [u, H]; rw [map_smul, hA₀m, smul_smul]; congr 1; ring
  have hA₀Q : A₀ * Q = Q := by
    dsimp only [A₀, Q]; rw [hC₂_eq]; exact posDefInvSqrt_mul_orthComplProjMatrix_eq m hβ.le
  have hA₀Q_lin (v : EuclideanSpace ℝ (Fin p)) :
      A₀.toEuclideanLin (Q.toEuclideanLin v) = Q.toEuclideanLin v := by
    rw [← toEuclideanLin_mul_apply, hA₀Q]
  have hH_mat := sampleTobiMatrix_std_linearization hα₁ hα₂.le hsum hm hz
  dsimp only at hH_mat
  have heig_lin := leadingEigenvector_linearization_frob hψ hu
    (fun n ω ↦ isSymm_sampleTobiMatrix _)
    hH_mat.1 (fun n ω ↦ isLeadingUnitEigenvector_measurableLeadingEigenvector _)
  dsimp only at heig_lin
  rw [hQ_u] at heig_lin
  have hu_bigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (s_z n ω • u_hat n ω - u)) := by
    have hRHS_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        ψ⁻¹ • Q.toEuclideanLin
          ((Real.sqrt n • (H_hat n ω - ψ • Matrix.vecMulVec u.ofLp u.ofLp)).toEuclideanLin
            u)) :=
      ((isBigOInProb_toEuclideanLin u hH_mat.1).of_norm_le (norm_nonneg Q)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).const_smul ψ⁻¹
    exact ((IsBigOInProb.of_isLittleOInProb heig_lin).add hRHS_O).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  -- Replace `H_hat` linearization with `T_hat` slice linearization
  have h_eig_slice : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (s_z n ω • u_hat n ω - u) -
        (ψ⁻¹ * (β * γ * Δ ^ 3 * ‖m‖)) • ∑ k : Fin p, m.ofLp k • Q.toEuclideanLin
          ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m)) := by
    have h1 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        ψ⁻¹ • Q.toEuclideanLin ((Real.sqrt n • (H_hat n ω - ψ • Matrix.vecMulVec u.ofLp u.ofLp) -
          ∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
            T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))).toEuclideanLin u)) :=
      (isLittleOInProb_norm_le_toEuclideanLin Q
        (isLittleOInProb_toEuclideanLin u hH_mat.2)).const_smul ψ⁻¹
    refine (heig_lin.add h1).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    have hsum_id :
        ψ⁻¹ • Q.toEuclideanLin ((∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
          T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))).toEuclideanLin u) =
        (ψ⁻¹ * (β * γ * Δ ^ 3 * ‖m‖)) • ∑ k : Fin p, m.ofLp k • Q.toEuclideanLin
          ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m) := by
      have hlin_sum (k : Fin p) :
          Q.toEuclideanLin (((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
            T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k))).toEuclideanLin u) =
          (β * γ * Δ ^ 3 * ‖m‖ * m.ofLp k) • Q.toEuclideanLin
            ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin m) := by
        have hadd :
            ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
              T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k))).toEuclideanLin u =
            (Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin ((T₀ k).toEuclideanLin u) +
              (T₀ k).toEuclideanLin ((Real.sqrt n • (T_hat n ω k - T₀ k)).toEuclideanLin u) := by
          ext i
          simp only [PiLp.add_apply, toEuclideanLin_ofLp_tb, Matrix.add_mulVec,
            Matrix.mulVec_mulVec, Pi.add_apply]
        rw [hadd, map_add, orthComplProjMatrix_toEuclideanLin_T₀ hα₁ hα₂.le hsum m k, add_zero,
          T₀_toEuclideanLin_unit hα₁ hα₂.le hsum hm k, map_smul, map_smul]
      have hmat_sum : (∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
            T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))).toEuclideanLin u =
          ∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
            T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k))).toEuclideanLin u := by
        ext i
        simp only [toEuclideanLin_ofLp_tb, Matrix.sum_mulVec, WithLp.ofLp_sum, Finset.sum_apply]
      rw [hmat_sum, map_sum, Finset.sum_congr rfl fun k _ ↦ hlin_sum k, Finset.smul_sum,
        Finset.smul_sum]
      simp_rw [smul_smul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring
    have hsub_lin :
        Q.toEuclideanLin ((Real.sqrt n • (H_hat n ω - ψ • Matrix.vecMulVec u.ofLp u.ofLp) -
          ∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
            T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))).toEuclideanLin u) =
        Q.toEuclideanLin
            ((Real.sqrt n • (H_hat n ω - ψ • Matrix.vecMulVec u.ofLp u.ofLp)).toEuclideanLin u) -
          Q.toEuclideanLin ((∑ k : Fin p, ((Real.sqrt n • (T_hat n ω k - T₀ k)) * T₀ k +
            T₀ k * (Real.sqrt n • (T_hat n ω k - T₀ k)))).toEuclideanLin u) := by
      rw [← map_sub]; congr 1; ext i
      simp only [PiLp.sub_apply, toEuclideanLin_ofLp_tb, Matrix.sub_mulVec, Pi.sub_apply]
    rw [hsub_lin, smul_sub ψ⁻¹, hsum_id]
    dsimp only [H_hat, s_z, u_hat, zFin]; abel
  -- Plug in `std_sampleThirdMomentSlice_weighted_orth_linearization`
  have hu_orth :=
    (std_sampleThirdMomentSlice_weighted_orth_linearization hα₁ hα₂.le hsum m hz).const_smul
      (ψ⁻¹ * (β * γ * Δ ^ 3 * ‖m‖))
  dsimp only at hu_orth
  have hc1 : (ψ⁻¹ * (β * γ * Δ ^ 3 * ‖m‖)) * (β * γ * Δ ^ 2 * τ ^ 2) = (Δ * ‖m‖)⁻¹ := by
    dsimp only [ψ, τ]; field_simp [hβ.ne', hγ.ne', hΔ.ne', hm_norm]
  have hc2 : (ψ⁻¹ * (β * γ * Δ ^ 3 * ‖m‖)) * τ = (β * γ * τ * Δ ^ 3 * ‖m‖)⁻¹ := by
    dsimp only [ψ, τ]; field_simp [hβ.ne', hγ.ne', hΔ.ne', hm_norm]
  have hc3 : (ψ⁻¹ * (β * γ * Δ ^ 3 * ‖m‖)) * Δ ^ 2 = (β * γ * τ ^ 2 * Δ * ‖m‖)⁻¹ := by
    dsimp only [ψ, τ]; field_simp [hβ.ne', hγ.ne', hΔ.ne', hm_norm]
  have hu_lin : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (s_z n ω • u_hat n ω - u) -
        ((Δ * ‖m‖)⁻¹ • Q.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) -
          (β * γ * τ * Δ ^ 3 * ‖m‖)⁻¹ • Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (β * γ * τ ^ 2 * Δ * ‖m‖)⁻¹ • Q.toEuclideanLin
            (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
              (β * γ * τ ^ 2) • m)))) := by
    refine (h_eig_slice.add hu_orth).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only [β, γ, Δ, τ, Q, A_hat, A₀, C₂, μ_z, T_hat, T₀, zFin] at hc1 hc2 hc3 ⊢
    simp only [smul_add, smul_sub, smul_smul, hc1, hc2, hc3]
    abel
  -- Expand `s_z • tobiSampleEstimator - H • m`
  have hA_lin := posDefInvSqrt_std_linearization hα₁ hα₂.le hsum m hz
  have hA_o := posDefInvSqrt_std_sub_isLittleOInProb hα₁ hα₂.le hsum m hz
  dsimp only at hA_lin hA_o
  have herr_prod_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • (s_z n ω • u_hat n ω - u))) :=
    ((isLittleOInProb_norm_iff.mpr hA_o).mul_of_isBigOInProb
      (isBigOInProb_norm_iff.mpr hu_bigO)).of_norm_le zero_le_one
        (Eventually.of_forall fun _ _ ↦ by
          rw [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact norm_toEuclideanLin_le _ _)
  have hu_A₀ : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      A₀.toEuclideanLin (Real.sqrt n • (s_z n ω • u_hat n ω - u)) -
        ((Δ * ‖m‖)⁻¹ • Q.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m) -
          (β * γ * τ * Δ ^ 3 * ‖m‖)⁻¹ • Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (β * γ * τ ^ 2 * Δ * ‖m‖)⁻¹ • Q.toEuclideanLin
            (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
              (β * γ * τ ^ 2) • m)))) := by
    refine (isLittleOInProb_norm_le_toEuclideanLin A₀ hu_lin).congr_eventually
      (Eventually.of_forall fun n ω ↦ ?_)
    simp only [map_sub, map_add, map_smul, hA₀Q_lin]
  have hsyl_lin : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin u +
          (Δ * ‖m‖)⁻¹ • Q.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m)) -
        (-(Δ / ‖m‖) • (Q + (1 / 2 * Δ ^ 2) • P_m).toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
            (1 + β * τ) • m)))) := by
    let M₁ : Matrix (Fin p) (Fin p) ℝ :=
      ‖m‖⁻¹ • ((1 : Matrix (Fin p) (Fin p) ℝ) + Δ⁻¹ • Q)
    have h_diff_mat : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        M₁.toEuclideanLin ((Real.sqrt n • (A_hat n ω - A₀) - sylvesterLinA A₀ Δ
          (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin m)) :=
      isLittleOInProb_norm_le_toEuclideanLin M₁ (isLittleOInProb_toEuclideanLin m hA_lin.1)
    refine h_diff_mat.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    have hM₁_ap (v : EuclideanSpace ℝ (Fin p)) :
        M₁.toEuclideanLin v = ‖m‖⁻¹ • v + (Δ * ‖m‖)⁻¹ • Q.toEuclideanLin v := by
      ext i
      simp only [M₁, toEuclideanLin_ofLp_tb, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have h_u_m : (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin u =
        ‖m‖⁻¹ • (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m := by
      dsimp only [u]; rw [map_smul]
    have h_sub_v :
        (Real.sqrt n • (A_hat n ω - A₀) - sylvesterLinA A₀ Δ
          (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin m =
        (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin m -
          (sylvesterLinA A₀ Δ
            (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin m := by
      ext i; simp only [PiLp.sub_apply, toEuclideanLin_ofLp_tb, Matrix.sub_mulVec, Pi.sub_apply]
    have hcombo : M₁.toEuclideanLin ((sylvesterLinA A₀ Δ
        (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin m) =
        -(Δ / ‖m‖) • (Q + (1 / 2 * Δ ^ 2) • P_m).toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
            (1 + β * τ) • m)) := by
      have hsyl := sylvesterLinA_tobi_combo_eq m hβ.le
        (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))
      dsimp only at hsyl
      have hM₁_v : M₁.toEuclideanLin ((sylvesterLinA A₀ Δ
          (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂))).toEuclideanLin m) =
          WithLp.toLp 2 (‖m‖⁻¹ • (((1 : Matrix (Fin p) (Fin p) ℝ) + Δ⁻¹ • Q) *ᵥ
            (sylvesterLinA A₀ Δ
              (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp))) := by
        ext i
        simp only [M₁, toEuclideanLin_ofLp_tb, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      have hC₂_m : C₂.toEuclideanLin m = (1 + β * τ) • m := by
        ext i; rw [toEuclideanLin_ofLp_tb, hC₂_eq, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_ofLp_self_tb]
        simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]; ring
      have hYm : (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m =
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
            (1 + β * τ) • m) := by
        have h1 : (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m =
            Real.sqrt n •
              ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m - C₂.toEuclideanLin m) := by
          ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, toEuclideanLin_ofLp_tb,
            Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        change (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m = _
        rw [h1, rawSecondMomentMatrix_toEuclideanLin_tb, hC₂_m]
      rw [← hC₂_eq] at hsyl
      rw [hM₁_v]
      change WithLp.toLp 2 (‖m‖⁻¹ • (((1 : Matrix (Fin p) (Fin p) ℝ) + Δ⁻¹ • Q) *ᵥ
        (sylvesterLinA A₀ Δ
          (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp))) = _
      rw [hsyl]
      ext i
      rw [← hYm]
      simp only [toEuclideanLin_ofLp_tb, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
      change ‖m‖⁻¹ * (-Δ * ((Q + (1 / 2 * Δ ^ 2) • P_m) *ᵥ
        ((Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)) *ᵥ m.ofLp)) i) = _
      ring
    rw [h_sub_v, map_sub, hM₁_ap, ← h_u_m, hcombo]
  have hfull_lin : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (s_z n ω • tobiSampleEstimator (zFin n ω) - H • m) -
        (-(Δ / ‖m‖) • (Q + (1 / 2 * Δ ^ 2) • P_m).toEuclideanLin
            (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
              (1 + β * τ) • m)) -
          (β * γ * τ * Δ ^ 3 * ‖m‖)⁻¹ • Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) +
          (β * γ * τ ^ 2 * Δ * ‖m‖)⁻¹ • Q.toEuclideanLin
            (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
              (β * γ * τ ^ 2) • m)))) := by
    refine ((herr_prod_o.add hu_A₀).add hsyl_lin).congr_eventually
      (Eventually.of_forall fun n ω ↦ ?_)
    have hsplit : Real.sqrt n • (s_z n ω • tobiSampleEstimator (zFin n ω) - H • m) =
        (A_hat n ω - A₀).toEuclideanLin (Real.sqrt n • (s_z n ω • u_hat n ω - u)) +
          A₀.toEuclideanLin (Real.sqrt n • (s_z n ω • u_hat n ω - u)) +
          (Real.sqrt n • (A_hat n ω - A₀)).toEuclideanLin u := by
      have htobi : tobiSampleEstimator (zFin n ω) = (A_hat n ω).toEuclideanLin (u_hat n ω) :=
        tobiSampleEstimator_def (zFin n ω)
      rw [htobi, ← hA₀u]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toEuclideanLin_ofLp_tb,
        WithLp.ofLp_smul, WithLp.ofLp_sub, Matrix.smul_mulVec, Matrix.sub_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    rw [hsplit]
    abel
  -- Bound the RHS terms to get part 1 (`IsBigOInProb`)
  have hRHS_bigO : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      -(Δ / ‖m‖) • (Q + (1 / 2 * Δ ^ 2) • P_m).toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
            (1 + β * τ) • m)) -
        (β * γ * τ * Δ ^ 3 * ‖m‖)⁻¹ • Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω)) +
        (β * γ * τ ^ 2 * Δ * ‖m‖)⁻¹ • Q.toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
            (β * γ * τ ^ 2) • m))) := by
    have hraw := std_rawSecondMomentMatrix_orders hα₁ hα₂.le hsum m hz
    have hzbar := std_sampleMeanVec_orders hα₁ hα₂.le hsum m hz
    dsimp only at hraw hzbar
    have ht1_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        -(Δ / ‖m‖) • (Q + (1 / 2 * Δ ^ 2) • P_m).toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
            (1 + β * τ) • m))) := by
      have hv_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
            (1 + β * τ) • m)) := by
        refine (isBigOInProb_toEuclideanLin m hraw.1).congr_ae_eventually
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_)
        have hC₂_m : C₂.toEuclideanLin m = (1 + β * τ) • m := by
          ext i; rw [toEuclideanLin_ofLp_tb, hC₂_eq, Matrix.add_mulVec, Matrix.one_mulVec,
            Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_ofLp_self_tb]
          simp only [PiLp.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul]
          ring
        have h1 : (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m =
            Real.sqrt n •
              ((rawSecondMomentMatrix (zFin n ω)).toEuclideanLin m - C₂.toEuclideanLin m) := by
          ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, toEuclideanLin_ofLp_tb,
            Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        change (Real.sqrt n • (rawSecondMomentMatrix (zFin n ω) - C₂)).toEuclideanLin m = _
        rw [h1, rawSecondMomentMatrix_toEuclideanLin_tb, hC₂_m]
      exact (hv_O.of_norm_le (norm_nonneg _)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).const_smul _
    have ht2_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (β * γ * τ * Δ ^ 3 * ‖m‖)⁻¹ • Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω))) :=
      (hzbar.1.of_norm_le (norm_nonneg Q)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).const_smul _
    have ht3_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (β * γ * τ ^ 2 * Δ * ‖m‖)⁻¹ • Q.toEuclideanLin
          (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
            (β * γ * τ ^ 2) • m))) := by
      let f₃ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
        fun x ↦ (m.ofLp ⬝ᵥ x.ofLp) ^ 2 • x
      have hf₃_meas : Measurable f₃ := by
        have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪m, x⟫ ^ 2 • x) :=
          ((continuous_const.inner (𝕜 := ℝ) continuous_id).pow 2).smul continuous_id
        have heq : f₃ = fun x ↦ ⟪m, x⟫ ^ 2 • x := by
          ext x i; simp [f₃, inner_eq_dotProduct_tb]
        exact heq ▸ h1.measurable
      have hf₃_bd : ∀ x, ‖f₃ x‖ ≤ (‖m‖ ^ 2 + 1) * (1 + ‖x‖) ^ 3 := fun x ↦ by
        have hcs : |m.ofLp ⬝ᵥ x.ofLp| ≤ ‖m‖ * ‖x‖ := by
          rw [← inner_eq_dotProduct_tb]; exact abs_real_inner_le_norm m x
        rw [norm_smul, Real.norm_eq_abs, abs_pow]
        have hsq : |m.ofLp ⬝ᵥ x.ofLp| ^ 2 ≤ (‖m‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
        nlinarith [norm_nonneg x, sq_nonneg ‖x‖, sq_nonneg ‖m‖]
      have hf₃_O := iid_mixture_sample_avg_isBigOInProb hα₁ hα₂.le hsum m hz f₃ hf₃_meas hf₃_bd
      have hint := integral_dotProduct_sq_smul_std hα₁ hα₂.le hsum m
      dsimp only [f₃] at hf₃_O ⊢
      rw [hint] at hf₃_O
      exact (hf₃_O.of_norm_le (norm_nonneg Q)
        (Eventually.of_forall fun _ _ ↦ norm_toEuclideanLin_le _ _)).const_smul _
    exact (ht1_O.sub ht2_O).add ht3_O
  have hbigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (s_z n ω • tobiSampleEstimator (zFin n ω) - H • m)) :=
    ((IsBigOInProb.of_isLittleOInProb hfull_lin).add hRHS_bigO).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  -- Project onto Q for part 3
  have hQ_lin : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Q.toEuclideanLin (Real.sqrt n • (s_z n ω • tobiSampleEstimator (zFin n ω) - H • m)) -
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (-(β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹ - Δ * ⟪u, z i.1 ω⟫ +
            (β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹ * ⟪u, z i.1 ω⟫ ^ 2) •
          Q.toEuclideanLin (z i.1 ω))) := by
    refine (isLittleOInProb_norm_le_toEuclideanLin Q hfull_lin).congr_eventually
      ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
    have hQQ : Q * Q = Q := orthComplProjMatrix_mul_self m
    have hQP : Q * P_m = 0 := orthComplProjMatrix_mul_lineProjMatrix m
    have hQ_QP (v : EuclideanSpace ℝ (Fin p)) :
        Q.toEuclideanLin ((Q + (1 / 2 * Δ ^ 2) • P_m).toEuclideanLin v) = Q.toEuclideanLin v := by
      rw [← toEuclideanLin_mul_apply, Matrix.mul_add, Matrix.mul_smul, hQQ, hQP, smul_zero,
        add_zero]
    have hQQ_lin (v : EuclideanSpace ℝ (Fin p)) :
        Q.toEuclideanLin (Q.toEuclideanLin v) = Q.toEuclideanLin v := by
      rw [← toEuclideanLin_mul_apply, hQQ]
    have hQm : Q.toEuclideanLin m = 0 := toEuclideanLin_orthComplProjMatrix_self m
    have hmz (i : Fin n) : m.ofLp ⬝ᵥ (z i.1 ω).ofLp = ‖m‖ * ⟪u, z i.1 ω⟫ := by
      dsimp only [u]; rw [inner_smul_left, starRingEnd_apply, star_trivial, ← mul_assoc,
        mul_inv_cancel₀ hm_norm, one_mul, inner_eq_dotProduct_tb]
    have hτ32 : τ * ‖m‖ = τ ^ ((3 : ℝ) / 2) := by
      have h1 : ‖m‖ = τ ^ ((1 : ℝ) / 2) := by
        dsimp only [τ]; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg m)]
      rw [h1]; nth_rw 1 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ]; congr 1; norm_num
    have h_t1 : Q.toEuclideanLin (-(Δ / ‖m‖) • (Q + (1 / 2 * Δ ^ 2) • P_m).toEuclideanLin
        (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) • z i.1 ω -
          (1 + β * τ) • m))) =
        Real.sqrt n • ((n : ℝ)⁻¹ •
          ∑ i : Fin n, (-Δ * ⟪u, z i.1 ω⟫) • Q.toEuclideanLin (z i.1 ω)) := by
      rw [map_smul, hQ_QP, map_smul, map_sub, map_smul, map_smul, hQm, smul_zero, sub_zero,
        map_sum, smul_comm (-(Δ / ‖m‖)) (Real.sqrt n), smul_comm (-(Δ / ‖m‖)) (n : ℝ)⁻¹]
      congr 2; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hmz i, smul_smul]; congr 1
      field_simp [hm_norm]
    have h_t2 : Q.toEuclideanLin ((β * γ * τ * Δ ^ 3 * ‖m‖)⁻¹ •
        Q.toEuclideanLin (Real.sqrt n • sampleMeanVec (zFin n ω))) =
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹) • Q.toEuclideanLin (z i.1 ω)) := by
      rw [map_smul, hQQ_lin, sampleMeanVec_def, map_smul, map_smul, map_sum,
        smul_comm _ (Real.sqrt n), smul_comm _ (n : ℝ)⁻¹]
      congr 2; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [zFin]; congr 1; congr 1; rw [← hτ32]; ring
    have h_t3 : Q.toEuclideanLin ((β * γ * τ ^ 2 * Δ * ‖m‖)⁻¹ • Q.toEuclideanLin
        (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, (m.ofLp ⬝ᵥ (z i.1 ω).ofLp) ^ 2 • z i.1 ω -
          (β * γ * τ ^ 2) • m))) =
        Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          ((β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹ * ⟪u, z i.1 ω⟫ ^ 2) • Q.toEuclideanLin (z i.1 ω)) := by
      rw [map_smul, hQQ_lin, map_smul, map_sub, map_smul, map_smul, hQm, smul_zero, sub_zero,
        map_sum, smul_comm _ (Real.sqrt n), smul_comm _ (n : ℝ)⁻¹]
      congr 2; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hmz i, mul_pow, show ‖m‖ ^ 2 = τ from rfl, smul_smul]
      congr 1; rw [← hτ32]; field_simp [hβ.ne', hγ.ne', hΔ.ne', hτ.ne', hm_norm]
    rw [map_sub, map_add, map_sub, h_t1, h_t2, h_t3, ← smul_sub, ← smul_add, ← smul_sub,
      ← smul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, ← add_smul]; congr 1; ring
  exact ⟨hbigO, hfull_lin, hQ_lin⟩

end TobiStdLinearization

/-! ### 2. Main Theorem: Limiting Distribution of Sample TOBI -/

section MainTheorem

/-- **Limiting distribution of the sample TOBI estimator (`\label{theo:limiting_2}`, `main.tex`
lines 369–381)**: for an i.i.d. sample $\mathbf{X}_i \sim \alpha_1 \mathcal{N}_p(\boldsymbol{\mu}_1,
\boldsymbol{\Sigma}) + \alpha_2 \mathcal{N}_p(\boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ with
$0 < \alpha_2 < \alpha_1$, $\alpha_1 + \alpha_2 = 1$, $\boldsymbol{\mu}_1 \ne \boldsymbol{\mu}_2$,
and $\boldsymbol{\Sigma} > \mathbf{0}$, the hemisphere-aligned normalized sample TOBI estimator
satisfies
$$\sqrt{n}\left(
  \hat{s}_n \frac{\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{X}_i)}
    {\|\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{X}_i)\|} -
  \frac{\boldsymbol{\theta}}{\|\boldsymbol{\theta}\|}\right)
\rightsquigarrow \mathcal{N}_p\!\left(\mathbf{0},\, C_0 \frac{\tau}{\|\boldsymbol{\theta}\|^2}
  \mathbf{Q}_{\boldsymbol{\theta}} \boldsymbol{\Sigma}^{-1}
  \mathbf{Q}_{\boldsymbol{\theta}}\right),$$
where $C_0 = (1 + \beta\tau)\frac{\beta\tau^2 + 6\beta\tau + 2}{\beta^2(1 - 4\beta)\tau^3}$
is `limitingConstC0 β τ` (`\eqref{eq:c0}`). -/
theorem limiting_tobiEstimator {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    let h := μ₂ - μ₁
    let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau h S
    let θ := discriminantDir h S
    let C := limitingConstC0 β τ
    let θ_X : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
      fun n ω ↦ tobiSampleEstimator (fun i : Fin n ↦ X i.1 ω)
    let s_X : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪θ_X n ω, ‖θ‖⁻¹ • θ⟫ then 1 else -1
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n • (s_X n ω • (‖θ_X n ω‖⁻¹ • θ_X n ω) - ‖θ‖⁻¹ • θ))
      atTop id (fun _ : ℕ ↦ P)
      (multivariateGaussian 0
        ((C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  set h := μ₂ - μ₁
  set m := (posDefInvSqrt S).toEuclideanLin h
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := mahalanobisTau h S
  set Δ := (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹
  set H := Δ / ‖m‖
  set θ := discriminantDir h S
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hm : m ≠ 0 := by
    intro h0
    have hmul : posDefInvSqrt S *ᵥ h.ofLp = 0 := congrArg WithLp.ofLp h0
    have hcov : h.ofLp = 0 := by
      calc h.ofLp = (covSqrt S * posDefInvSqrt S) *ᵥ h.ofLp := by
            rw [hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
        _ = covSqrt S *ᵥ (posDefInvSqrt S *ᵥ h.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact hh (WithLp.ofLp_injective 2 hcov)
  have hm_sq : ‖m‖ ^ 2 = τ := by
    dsimp only [τ]
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hS.isSymm_posDefInvSqrt.eq,
      ← toEuclideanLin_mul_apply, hS.posDefInvSqrt_mul_self,
      mahalanobisTau_eq_inner_discriminantDir, discriminantDir_def]
  have hτ_pos : 0 < τ := mahalanobisTau_pos hh hS
  have hβ_nn : 0 ≤ β := mul_nonneg hα₁ hα₂.le
  have hΔ_pos : 0 < Δ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hm_norm : ‖m‖ ≠ 0 := hm_pos.ne'
  have hH_pos : 0 < H := div_pos hΔ_pos hm_pos
  obtain ⟨hz, hX_eq⟩ := hX.whiten hsum hS
  have hcov_0 := tobi_jade_orthCompl_cov_eq hα₂ hα hsum hm
  have hlin_T := tobi_std_linearization hα₂ hα hsum hm hz
  dsimp only at hcov_0 hlin_T
  set μ_z : Measure (EuclideanSpace ℝ (Fin p)) :=
    gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  let a₀ : ℝ := -(β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹
  let a₁ : ℝ := -Δ
  let a₂ : ℝ := (β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹
  let G_T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    (a₀ + a₁ * ⟪‖m‖⁻¹ • m, y⟫ + a₂ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
        (0 : ℝ) * ‖(orthComplProjMatrix m).toEuclideanLin y‖ ^ 2) •
      (orthComplProjMatrix m).toEuclideanLin y
  let G₀ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    (-(β * γ * Δ ^ 4 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ - ⟪‖m‖⁻¹ • m, y⟫ +
        (β * γ * Δ ^ 2 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2) •
      (orthComplProjMatrix m).toEuclideanLin y
  have hG_smul (y : EuclideanSpace ℝ (Fin p)) : G_T y = Δ • G₀ y := by
    dsimp only [G_T, G₀, a₀, a₁, a₂]
    rw [smul_smul]; congr 1
    have hpow_sq : (‖m‖ ^ 2) ^ ((3 : ℝ) / 2) = τ ^ ((3 : ℝ) / 2) := by rw [hm_sq]
    have h4 : Δ * (β * γ * Δ ^ 4 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ =
        (β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [hpow_sq]
      have hfac : β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2) =
          (β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2)) * Δ := by ring
      rw [hfac, mul_inv, ← mul_assoc, mul_comm Δ, mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', mul_one]
    have h2 : Δ * (β * γ * Δ ^ 2 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ =
        (β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [hpow_sq]
      have hfac : β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2) =
          (β * γ * Δ * τ ^ ((3 : ℝ) / 2)) * Δ := by ring
      rw [hfac, mul_inv, ← mul_assoc, mul_comm Δ, mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', mul_one]
    calc -(β * γ * Δ ^ 3 * τ ^ ((3 : ℝ) / 2))⁻¹ + -Δ * ⟪‖m‖⁻¹ • m, y⟫ +
            (β * γ * Δ * τ ^ ((3 : ℝ) / 2))⁻¹ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
            (0 : ℝ) * ‖(orthComplProjMatrix m).toEuclideanLin y‖ ^ 2
        = -(Δ * (β * γ * Δ ^ 4 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹) - Δ * ⟪‖m‖⁻¹ • m, y⟫ +
            (Δ * (β * γ * Δ ^ 2 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹) * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 := by
          rw [h4, h2]; ring
      _ = Δ * (-(β * γ * Δ ^ 4 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ - ⟪‖m‖⁻¹ • m, y⟫ +
            (β * γ * Δ ^ 2 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2) := by
          ring
  have hcov : ∫ y, G_T y ∂μ_z = 0 ∧
      TauCeti.covMatrix (μ_z.map G_T) = (Δ ^ 2 * limitingConstC0 β τ) • orthComplProjMatrix m := by
    have hG_fun : G_T = fun y ↦ Δ • G₀ y := funext hG_smul
    refine ⟨by rw [hG_fun, integral_smul, show ∫ y, G₀ y ∂μ_z = 0 from hcov_0.1, smul_zero], ?_⟩
    have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂.le hsum (-α₂ • m) (α₁ • m) 1
    obtain ⟨_, hGT_mem⟩ := integrable_orthComplProj_poly_gaussianLocationMixture
      hα₁ hα₂.le m a₀ a₁ a₂ 0
    have hG₀_eq : G₀ = fun y ↦
        (-(β * γ * Δ ^ 4 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ + (-1 : ℝ) * ⟪‖m‖⁻¹ • m, y⟫ +
          (β * γ * Δ ^ 2 * (‖m‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
          (0 : ℝ) * ‖(orthComplProjMatrix m).toEuclideanLin y‖ ^ 2) •
        (orthComplProjMatrix m).toEuclideanLin y := by
      ext y i; simp only [G₀, PiLp.smul_apply, smul_eq_mul]; ring
    have hG₀_mem : MemLp G₀ 2 μ_z := by
      rw [hG₀_eq]
      exact (integrable_orthComplProj_poly_gaussianLocationMixture hα₁ hα₂.le m _ (-1) _ 0).2
    ext r s
    rw [ProbabilityTheory.covMatrix_map_apply hGT_mem r s]
    have hG_entry (q : Fin p) : (fun y : EuclideanSpace ℝ (Fin p) ↦ (G_T y).ofLp q) =
        fun y ↦ (G₀ y).ofLp q * Δ := by
      ext y; rw [hG_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hG_entry r, hG_entry s, ProbabilityTheory.covariance_mul_const_left,
      ProbabilityTheory.covariance_mul_const_right,
      ← ProbabilityTheory.covMatrix_map_apply hG₀_mem r s,
      show TauCeti.covMatrix (μ_z.map G₀) = limitingConstC0 β (‖m‖ ^ 2) • orthComplProjMatrix m from
        hcov_0.2]
    simp only [Matrix.smul_apply, smul_eq_mul, hm_sq]; ring
  have hlin_proj : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      (orthComplProjMatrix m).toEuclideanLin (Real.sqrt n •
        (hemisphereSign (‖m‖⁻¹ • m) (measurableLeadingEigenvector (sampleTobiMatrix (whitenSample
            (fun i : Fin n ↦ (posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂)))))) •
          tobiSampleEstimator (fun i : Fin n ↦ (posDefInvSqrt S).toEuclideanLin
            (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))) - H • m)) -
      Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        G_T ((posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))))) := by
    refine hlin_T.2.2.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    dsimp only [G_T, a₀, a₁, a₂, Δ, β, γ]
    rw [hm_sq, zero_mul, add_zero]
    ring
  obtain ⟨_, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
  let θ_X_raw : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ tobiSampleEstimator (fun i : Fin n ↦ X i.1 ω)
  have hθ_X_aemeas (n : ℕ) : AEMeasurable (θ_X_raw n) P :=
    measurable_tobiSampleEstimator.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hX_law i.1).aemeasurable)
  let θ_X : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ↦ (hθ_X_aemeas n).mk (θ_X_raw n)
  have hmeas_n (n : ℕ) : Measurable (θ_X n) := (hθ_X_aemeas n).measurable_mk
  have hp_pos : 0 < p := by
    by_contra! hp0; have : p = 0 := Nat.le_zero.mp hp0; subst this; exact hμ (Subsingleton.elim _ _)
  have hAE_as : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      θ_X n ω = s • (posDefInvSqrt S).toEuclideanLin (tobiSampleEstimator
        (fun i : Fin n ↦ (posDefInvSqrt S).toEuclideanLin
          (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂)))) := by
    refine (eventually_ge_atTop (p + 2)).mono fun n hn ↦ ?_
    have hdim : p = 0 ∨ (p = 1 ∧ 2 ≤ n) ∨ (2 ≤ p ∧ p + 2 ≤ n) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp_pos) with rfl | hp2
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · exact Or.inr (Or.inr ⟨hp2, hn⟩)
    let zFn : Ω → Fin n → EuclideanSpace ℝ (Fin p) := fun ω i ↦
      (posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))
    have hae_z := tobiSampleEstimator_affineEquivariant_ae hα₁ hα₂.le hsum
      (-α₂ • m) (α₁ • m) Matrix.PosDef.one hdim hz (A := covSqrt S)
      hS.posDef_covSqrt.isUnit (α₁ • μ₁ + α₂ • μ₂)
    filter_upwards [(hθ_X_aemeas n).ae_eq_mk, hae_z] with ω hω_mk ⟨s, hs, hae⟩
    have hs' : s = 1 ∨ s = -1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using hs
    have hX_fn : (fun i : Fin n ↦ X i.1 ω) = fun i ↦
        (covSqrt S)ᵀ.toEuclideanLin (zFn ω i) + (α₁ • μ₁ + α₂ • μ₂) := by
      funext i; rw [(isSymm_covSqrt S).eq]; exact hX_eq i.1 ω
    have hS_inv : (covSqrt S)⁻¹ = posDefInvSqrt S := by rw [posDefInvSqrt_def]
    refine ⟨s, hs', ?_⟩
    change (hθ_X_aemeas n).mk (θ_X_raw n) ω = _
    rw [← hω_mk]
    dsimp only [θ_X_raw]
    rw [hX_fn, hae, hS_inv]
  let s_z : ℕ → Ω → ℝ := fun n ω ↦
    hemisphereSign (‖m‖⁻¹ • m) (measurableLeadingEigenvector (sampleTobiMatrix (whitenSample
      (fun i : Fin n ↦ (posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))))))
  have htr := signAligned_orthCompl_clt_transfer hα₁ hα₂.le hsum hμ hS hX hmeas_n
    (s_z := s_z) (fun n ω ↦ hemisphereSign_eq_one_or_neg_one _ _) hAE_as hH_pos
    (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (c := 0) (V_C := Δ ^ 2 * limitingConstC0 β τ)
    hlin_T.1 hcov hlin_proj
  have hC_eq : (Δ ^ 2 * limitingConstC0 β τ) / (H ^ 2 * τ) = limitingConstC0 β τ := by
    dsimp only [H]; rw [← hm_sq]; field_simp [hΔ_pos.ne', hm_norm]
  dsimp only at htr ⊢
  rw [hC_eq] at htr
  have hs_meas : Measurable (fun v : EuclideanSpace ℝ (Fin p) ↦
      if 0 ≤ ⟪v, ‖θ‖⁻¹ • θ⟫ then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_le measurable_const
      (continuous_id.inner continuous_const).measurable) measurable_const measurable_const
  have hfin_aemeas (n : ℕ) : AEMeasurable (fun ω ↦ Real.sqrt n •
      ((if 0 ≤ ⟪θ_X_raw n ω, ‖θ‖⁻¹ • θ⟫ then (1 : ℝ) else -1) •
        (‖θ_X_raw n ω‖⁻¹ • θ_X_raw n ω) - ‖θ‖⁻¹ • θ)) P :=
    (((hs_meas.comp_aemeasurable (hθ_X_aemeas n)).smul
      ((continuous_norm.measurable.comp_aemeasurable (hθ_X_aemeas n)).inv.smul
        (hθ_X_aemeas n))).sub aemeasurable_const).const_smul (Real.sqrt n)
  have hfin_diff : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n •
          ((if 0 ≤ ⟪θ_X_raw n ω, ‖θ‖⁻¹ • θ⟫ then (1 : ℝ) else -1) •
            (‖θ_X_raw n ω‖⁻¹ • θ_X_raw n ω) - ‖θ‖⁻¹ • θ) -
        Real.sqrt n •
          ((if 0 ≤ ⟪θ_X n ω, ‖θ‖⁻¹ • θ⟫ then (1 : ℝ) else -1) •
            (‖θ_X n ω‖⁻¹ • θ_X n ω) - ‖θ‖⁻¹ • θ)) := by
    refine IsLittleOInProb.of_tendsto_ae (fun n ↦ (hfin_aemeas n).sub ?_) ?_
    · exact ((((hs_meas.comp (hmeas_n n)).smul
        ((continuous_norm.measurable.comp (hmeas_n n)).inv.smul (hmeas_n n))).sub
          measurable_const).const_smul (Real.sqrt n)).aemeasurable
    · have h_all : ∀ᵐ ω ∂P, ∀ n, θ_X_raw n ω = θ_X n ω :=
        ae_all_iff.mpr fun n ↦ (hθ_X_aemeas n).ae_eq_mk
      filter_upwards [h_all] with ω hω
      have h_eq : (fun n : ℕ ↦
          Real.sqrt n •
              ((if 0 ≤ ⟪θ_X_raw n ω, ‖θ‖⁻¹ • θ⟫ then (1 : ℝ) else -1) •
                (‖θ_X_raw n ω‖⁻¹ • θ_X_raw n ω) - ‖θ‖⁻¹ • θ) -
            Real.sqrt n •
              ((if 0 ≤ ⟪θ_X n ω, ‖θ‖⁻¹ • θ⟫ then (1 : ℝ) else -1) •
                (‖θ_X n ω‖⁻¹ • θ_X n ω) - ‖θ‖⁻¹ • θ)) = fun _ ↦ 0 := by
        funext n; rw [hω n, sub_self]
      rw [h_eq]; exact tendsto_const_nhds
  exact TendstoInDistribution.of_isLittleOInProb_sub htr hfin_aemeas hfin_diff

end MainTheorem

end Papers.arxiv_2508_02412
