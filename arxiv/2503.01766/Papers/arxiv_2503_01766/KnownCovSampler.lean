module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanism
public import PaperLib.InformationTheory.DifferentialPrivacy.TruncatedLaplace
public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs
public import Papers.arxiv_2503_01766.GaussianStability
public import Papers.arxiv_2503_01766.LinearAlgebra
public import Papers.arxiv_2503_01766.PTRMechanism
public import Papers.arxiv_2503_01766.PrivacyCovBase
public import Papers.arxiv_2503_01766.StableMeanAndSensitivity
public import Papers.arxiv_2503_01766.UtilityAnalysis
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Known-Covariance Gaussian Sampler Specialization (Remark 4.24)

This module formalizes Remark 4.24 of *Optimal Differentially Private
Sampling of Unbounded Gaussians* (`arXiv:2503.01766v1`) under standard Lean axioms. When the
covariance matrix $\Sigma \succ 0$ is known (for instance $\Sigma = I_d$), `StableCov` is omitted,
`StableMean` receives $\Sigma$ directly, and the post-PTR step releases
$\mathcal{N}(\widehat{\mu}, (1 - 1/n_1)\Sigma)$, achieving optimal sample complexity
$n = \mathcal{O}\!\left(\frac{\log(1/\delta)}{\varepsilon}\sqrt{d +
\log\frac{\log(1/\delta)}{\alpha \varepsilon}}\right)$.

## Main declarations

- `Papers.arxiv_2503_01766.knownCovSamplerGivenRef`,
  `Papers.arxiv_2503_01766.knownCovSampler`.
- `Papers.arxiv_2503_01766.C₁_knownCov`, `Papers.arxiv_2503_01766.C₁_knownCov_def`,
  `Papers.arxiv_2503_01766.knownCovSampler_priv_guarantee`,
  `Papers.arxiv_2503_01766.knownCovSampler_uti_guarantee`.
- `Papers.arxiv_2503_01766.C_lam_known`, `Papers.arxiv_2503_01766.knownCovLam0`,
  `Papers.arxiv_2503_01766.knownCovN1`, `Papers.arxiv_2503_01766.knownCovM`,
  `Papers.arxiv_2503_01766.C_knownCov_sample`,
  `Papers.arxiv_2503_01766.known_cov_main_thm`,
  `Papers.arxiv_2503_01766.known_cov_identity_main_thm`.

## Source correspondence

- `sampling_algo.tex`: Remark 4.24 (`\label{rem:known_cov}`,
  lines 1054–1060).

## Formalization Notes

- Like the main sampler, `knownCovSampler` uses the repaired sensitivity-2 PTR threshold
  $k = \mathrm{ptrDiscretizationK}(\varepsilon, \delta) =
  \lceil 12 \log(6/\delta)/\varepsilon \rceil + 4$ (see `PTRMechanism.lean`).
-/

public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_01766

/-! ### 1. Known-Covariance Sampler Definition -/

section KnownCovDefs

/-- Known-covariance variant of Algorithm 2 conditioned on a reference set $R \subseteq [n_1]$:
runs `StableMean` with the known covariance matrix $\Sigma$, tests $\mathrm{Score}_2$ via
$\mathcal{M}_{\mathrm{PTR}}^{(\varepsilon/3, \delta/6)}$ ($\Delta = 2$), and on `Pass` outputs a
draw from $\mathcal{N}(\widehat{\mu}, (1 - 1/n_1)\Sigma)$. -/
@[expose] def knownCovSamplerGivenRef {n₁ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (lam0 : ℝ) (k : ℕ) (ε δ : ℝ) (R : Finset (Fin n₁)) :
    (Fin n₁ → EuclideanSpace ℝ (Fin d)) → Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  composeWithHalting
    (fun X ↦
      let (_, score₂) := stableMean X S_cov lam0 k R
      bhsPTRGate 2 (ε / 3) (δ / 6) (score₂ : ℝ))
    (fun X _ ↦
      let (v, _) := stableMean X S_cov lam0 k R
      multivariateGaussian (weightedMean v X) ((1 - 1 / (n₁ : ℝ)) • S_cov))

/-- Unfolding identity for `knownCovSamplerGivenRef`. -/
theorem knownCovSamplerGivenRef_def {n₁ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (lam0 : ℝ) (k : ℕ) (ε δ : ℝ) (R : Finset (Fin n₁))
    (X : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    knownCovSamplerGivenRef S_cov lam0 k ε δ R X =
      composeWithHalting
        (fun X' ↦
          let (_, score₂) := stableMean X' S_cov lam0 k R
          bhsPTRGate 2 (ε / 3) (δ / 6) (score₂ : ℝ))
        (fun X' _ ↦
          let (v, _) := stableMean X' S_cov lam0 k R
          multivariateGaussian (weightedMean v X') ((1 - 1 / (n₁ : ℝ)) • S_cov)) X := rfl

/-- **Known-Covariance Gaussian Sampler** (Remark 4.24): samples
$R \sim \mathcal{U}(\{R' \subseteq [n_1] : |R'| = \min(M, n_1)\})$ and executes
`knownCovSamplerGivenRef`. -/
@[expose] def knownCovSampler {n₁ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (lam0 : ℝ) (k M : ℕ) (ε δ : ℝ)
    (X : Fin n₁ → EuclideanSpace ℝ (Fin d)) : Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  (uniformRefSetMeasure n₁ M).bind fun R ↦
    knownCovSamplerGivenRef S_cov lam0 k ε δ R X

/-- Unfolding identity for `knownCovSampler`. -/
theorem knownCovSampler_def {n₁ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (lam0 : ℝ) (k M : ℕ) (ε δ : ℝ) (X : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    knownCovSampler S_cov lam0 k M ε δ X =
      (uniformRefSetMeasure n₁ M).bind fun R ↦
        knownCovSamplerGivenRef S_cov lam0 k ε δ R X := rfl

end KnownCovDefs

/-! ### 2. Multivariate Gaussian Mechanism Indistinguishability and Privacy -/

section KnownCovPrivacy

/-- Householder orthogonal matrix mapping the first standard basis vector $e_0$ to any unit
vector $u \in \mathbb{R}^d$ ($d \ge 1$). -/
private lemma exists_orthogonal_e0_eq {d : ℕ} (hd0 : 0 < d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      Q.1.toEuclideanLin (WithLp.toLp 2 (Pi.single ⟨0, hd0⟩ (1 : ℝ))) = u := by
  let f₀ : Fin d → ℝ := Pi.single ⟨0, hd0⟩ 1
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 f₀
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ i : Fin d, (f₀ i) ^ 2 = 1
      rw [Finset.sum_eq_single ⟨0, hd0⟩]
      · simp [f₀]
      · intro b _ hb; simp [f₀, Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg e₀]
  by_cases hue : u = e₀
  · refine ⟨1, ?_⟩
    subst hue
    change ((1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin) e₀ = e₀
    ext i; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ e₀.ofLp) i = e₀.ofLp i; rw [one_mulVec]
  · let w : EuclideanSpace ℝ (Fin d) := u - e₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hue
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let c : ℝ := 2 / ‖w‖ ^ 2
    let V : Matrix (Fin d) (Fin d) ℝ := vecOuter w w
    let Hmat : Matrix (Fin d) (Fin d) ℝ := 1 - c • V
    have hVV : V * V = (‖w‖ ^ 2) • V := by
      ext i j
      simp only [V, Matrix.mul_apply, Matrix.smul_apply, vecOuter_apply, smul_eq_mul]
      rw [EuclideanSpace.real_norm_sq_eq w, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hHt : Hmatᵀ = Hmat := by
      ext i j
      by_cases hij : i = j <;> simp [Hmat, V, vecOuter_apply, hij, eq_comm, mul_comm]
    have hHH : Hmat * Hmat = 1 := by
      calc (1 - c • V) * (1 - c • V)
        _ = 1 - (2 * c) • V + (c ^ 2) • (V * V) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        _ = 1 - (2 * c) • V + (c ^ 2 * ‖w‖ ^ 2) • V := by rw [hVV, smul_smul]
        _ = 1 := by
          have hc2 : c ^ 2 * ‖w‖ ^ 2 = 2 * c := by dsimp [c]; field_simp [hw_sq_pos.ne']
          rw [hc2, sub_add_cancel]
    let Q : Matrix.orthogonalGroup (Fin d) ℝ := ⟨Hmat, ⟨by rw [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hHt, hHH], by rw [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hHt, hHH]⟩⟩
    have hV_lin : ∀ x : EuclideanSpace ℝ (Fin d), V.toEuclideanLin x = ⟪w, x⟫ • w := fun x ↦ by
      ext i
      rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (V *ᵥ x.ofLp) i = (x.ofLp ⬝ᵥ w.ofLp) * w.ofLp i
      simp only [V, mulVec, dotProduct, vecOuter_apply]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hwe₀ : ⟪w, e₀⟫ = -(‖w‖ ^ 2 / 2) := by
      have hnsq : ‖w‖ ^ 2 = 2 - 2 * ⟪u, e₀⟫ := by
        have h := norm_sub_sq_real u e₀
        rw [hu, he₀_norm] at h; dsimp [w]; linarith
      have hin : ⟪w, e₀⟫ = ⟪u, e₀⟫ - 1 := by
        dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      linarith
    refine ⟨Q, ?_⟩
    change (1 - c • V).toEuclideanLin e₀ = u
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hV_lin, smul_smul, hwe₀]
    have h1e : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin e₀ = e₀ := by
      ext i; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ e₀.ofLp) i = e₀.ofLp i; rw [one_mulVec]
    have hcw : c * -(‖w‖ ^ 2 / 2) = -1 := by dsimp [c]; field_simp [hw_sq_pos.ne']
    rw [h1e, hcw, neg_one_smul, sub_neg_eq_add]; dsimp [w]; abel

private lemma isApproxIndistinguishable_multivariateGaussian_of_mahalanobis_le {d : ℕ}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosDef)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} {σ Δ ε δ κ : ℝ}
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hdist : mahalanobisNormSq S_cov (μ₂ - μ₁) ≤ Δ ^ 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hκ : 0 < κ)
    (hκ2 : 2 * Real.log (1.25 / δ) ≤ κ ^ 2) (hbound : κ * Δ / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian μ₁ (σ ^ 2 • S_cov))
      (multivariateGaussian μ₂ (σ ^ 2 • S_cov)) := by
  by_cases hμ : μ₁ = μ₂
  · subst hμ
    exact isApproxIndistinguishable_refl _ hε0.le hδ0.le
  have hd0 : 0 < d := by
    by_contra hd; have hd' : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd'; exact hμ (Subsingleton.elim μ₁ μ₂)
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  set y : EuclideanSpace ℝ (Fin (d' + 1)) := S_cov.posDefInvSqrt.toEuclideanLin (μ₂ - μ₁)
  have hy_norm : ‖y‖ ≤ Δ := by
    have hsq : ‖y‖ ^ 2 ≤ Δ ^ 2 := by
      simpa only [y, mahalanobisNormSq_def] using hdist
    exact le_of_pow_le_pow_left₀ two_ne_zero hΔ.le hsq
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hmul := congrArg S_cov.covSqrt.toEuclideanLin hy0
    rw [map_zero] at hmul
    have hcov_id : S_cov.covSqrt.toEuclideanLin (S_cov.posDefInvSqrt.toEuclideanLin (μ₂ - μ₁)) =
        μ₂ - μ₁ := by
      ext i
      change (S_cov.covSqrt *ᵥ (S_cov.posDefInvSqrt *ᵥ (μ₂ - μ₁).ofLp)) i = (μ₂ - μ₁).ofLp i
      rw [mulVec_mulVec, hS.covSqrt_mul_posDefInvSqrt, one_mulVec]
    rw [hcov_id, sub_eq_zero] at hmul
    exact hμ hmul.symm
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  set u : EuclideanSpace ℝ (Fin (d' + 1)) := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  obtain ⟨Q, hQ⟩ := exists_orthogonal_e0_eq hd0 hu_norm
  set e₀ : EuclideanSpace ℝ (Fin (d' + 1)) := WithLp.toLp 2 (Pi.single (0 : Fin (d' + 1)) 1)
  have hscalar : IsApproxIndistinguishable ε δ (gaussianReal 0 1)
      (gaussianReal (σ⁻¹ * ‖y‖) 1) := by
    have h1 := isApproxIndistinguishable_gaussianReal (μ₁ := 0) (μ₂ := σ⁻¹ * ‖y‖) (Δ := Δ / σ)
      (ε := ε) (δ := δ) (κ := κ) (σ := 1)
      (by
        rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le) hy_pos.le),
          inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hy_norm hσ.le)
      (div_pos hΔ hσ) hε0 hε1 hδ0 hκ hκ2
      (by
        rw [div_le_one hε0, mul_div_assoc', div_le_iff₀ hσ]
        exact ((div_le_iff₀ hε0).mp hbound).trans_eq (mul_comm σ ε))
    change IsApproxIndistinguishable ε δ (gaussianReal 0 ((1 : ℝ≥0) ^ 2))
      (gaussianReal (σ⁻¹ * ‖y‖) ((1 : ℝ≥0) ^ 2)) at h1
    rwa [one_pow] at h1
  let Q_rest : Measure (Fin d' → ℝ) := Measure.pi fun _ : Fin d' ↦ gaussianReal 0 1
  have _ : IsProbabilityMeasure Q_rest := inferInstance
  have hprod_dp := IsApproxIndistinguishable.prod_left (ν := Q_rest) hscalar
  let e_pi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) 0
  have hpi_eq : ∀ m₀ : ℝ,
      ((gaussianReal m₀ 1).prod Q_rest).map
        (⇑(MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)) ∘ e_pi.symm) =
        multivariateGaussian (m₀ • e₀) (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) :=
      fun m₀ ↦ by
    let μ_c : Fin (d' + 1) → Measure ℝ := fun i ↦ gaussianReal (if i = 0 then m₀ else 0) 1
    have hmp := (measurePreserving_piFinSuccAbove μ_c 0).symm
    have hprod_eq : ((gaussianReal m₀ 1).prod Q_rest) =
        (μ_c 0).prod (Measure.pi fun j : Fin d' ↦ μ_c ((0 : Fin (d' + 1)).succAbove j)) := by
      simp [μ_c, Q_rest]
    rw [← Measure.map_map (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)).measurable
        e_pi.symm.measurable, hprod_eq, hmp.map_eq, multivariateGaussian_one_eq_map_pi]
    congr 1; refine congrArg Measure.pi (funext fun i ↦ ?_)
    by_cases hi : i = 0 <;> simp [μ_c, e₀, hi]
  have hunit_dp : IsApproxIndistinguishable ε δ
      (multivariateGaussian 0 (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ))
      (multivariateGaussian ((σ⁻¹ * ‖y‖) • e₀)
        (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) := by
    have hm := hprod_dp.map
      ((MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)).measurable.comp e_pi.symm.measurable)
    rw [hpi_eq 0, zero_smul] at hm
    rwa [hpi_eq (σ⁻¹ * ‖y‖)] at hm
  let L : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ := σ • (S_cov.covSqrt * Q.1)
  have hcov_L : L * (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) * Lᵀ = σ ^ 2 • S_cov := by
    have hQQ : Q.1 * Q.1ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Q.2.2
    calc L * 1 * Lᵀ
      _ = (σ • (S_cov.covSqrt * Q.1)) * (σ • (S_cov.covSqrt * Q.1))ᵀ := by
        dsimp [L]; rw [Matrix.mul_one]
      _ = (σ • (S_cov.covSqrt * Q.1)) * (σ • (Q.1ᵀ * S_cov.covSqrtᵀ)) := by
        rw [Matrix.transpose_smul, Matrix.transpose_mul]
      _ = (σ * σ) • (S_cov.covSqrt * (Q.1 * Q.1ᵀ) * S_cov.covSqrt) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, (isSymm_covSqrt S_cov).eq]
        simp only [Matrix.mul_assoc]
      _ = σ ^ 2 • S_cov := by
        rw [hQQ, Matrix.mul_one, hS.posSemidef.covSqrt_mul_self, sq]
  have hmap1 : (multivariateGaussian 0 (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)).map
      (fun x ↦ L.toEuclideanLin x + μ₁) = multivariateGaussian μ₁ (σ ^ 2 • S_cov) := by
    rw [map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L μ₁, map_zero, zero_add, hcov_L]
  have hmean2 : L.toEuclideanLin ((σ⁻¹ * ‖y‖) • e₀) + μ₁ = μ₂ := by
    have hL_apply : ∀ v,
        L.toEuclideanLin v = σ • S_cov.covSqrt.toEuclideanLin (Q.1.toEuclideanLin v) :=
      fun v ↦ by
        ext i; change ((σ • (S_cov.covSqrt * Q.1)) *ᵥ v.ofLp) i =
          (σ • (S_cov.covSqrt *ᵥ (Q.1 *ᵥ v.ofLp))) i
        rw [smul_mulVec, mulVec_mulVec]
    have hQe₀ : Q.1.toEuclideanLin e₀ = u := hQ
    rw [hL_apply, map_smul, hQe₀, smul_smul,
      show σ⁻¹ * ‖y‖ * ‖y‖⁻¹ = σ⁻¹ by field_simp [hy_pos.ne']]
    have hsc : σ • S_cov.covSqrt.toEuclideanLin (σ⁻¹ • y) = S_cov.covSqrt.toEuclideanLin y := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    rw [hsc]
    have hcov_id : S_cov.covSqrt.toEuclideanLin y = μ₂ - μ₁ := by
      ext i
      change (S_cov.covSqrt *ᵥ (S_cov.posDefInvSqrt *ᵥ (μ₂ - μ₁).ofLp)) i = (μ₂ - μ₁).ofLp i
      rw [mulVec_mulVec, hS.covSqrt_mul_posDefInvSqrt, one_mulVec]
    rw [hcov_id, sub_add_cancel]
  have hmap2 : (multivariateGaussian ((σ⁻¹ * ‖y‖) • e₀)
      (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)).map (fun x ↦ L.toEuclideanLin x + μ₁) =
      multivariateGaussian μ₂ (σ ^ 2 • S_cov) := by
    rw [map_affine_multivariateGaussian _ Matrix.PosSemidef.one L μ₁, hmean2, hcov_L]
  have hΦ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) ↦ L.toEuclideanLin x + μ₁) :=
    (LinearMap.toContinuousLinearMap L.toEuclideanLin).continuous.measurable.add measurable_const
  exact hmap1 ▸ hmap2 ▸ hunit_dp.map hΦ_meas

/-- Explicit sample-complexity constant $C_{1,\mathrm{known}} = 8000$ for the known-covariance
sampler `knownCovSampler`. -/
@[expose] def C₁_knownCov : ℝ := 8000

/-- Unfolding identity for `C₁_knownCov`. -/
theorem C₁_knownCov_def : C₁_knownCov = 8000 := rfl

private lemma C₁_knownCov_pos : 0 < C₁_knownCov := by rw [C₁_knownCov_def]; norm_num

private lemma one_le_C₁_knownCov : 1 ≤ C₁_knownCov := by rw [C₁_knownCov_def]; norm_num

private lemma ptrDiscretizationK_bounds_kc {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    1 ≤ ptrDiscretizationK ε δ ∧
      (ptrDiscretizationK ε δ : ℝ) ≤ 27 * (Real.log (1 / δ) / ε) := by
  refine ⟨by rw [ptrDiscretizationK_def]; omega, ?_⟩
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  have he1 : 2.71 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h6_exp2 : (6 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith [he1]
  have hlog6 : Real.log 6 ≤ 2 :=
    (Real.log_lt_log (by norm_num) h6_exp2).le.trans_eq (Real.log_exp 2)
  have hlog6δ : Real.log (6 / δ) ≤ 2 * Real.log (1 / δ) := by
    rw [show 6 / δ = 6 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]; linarith
  have hlog6_nn : 0 ≤ Real.log (6 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hceil : (Nat.ceil (12 * Real.log (6 / δ) / ε) : ℝ) < 12 * Real.log (6 / δ) / ε + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hlog6_nn) hε0.le)
  have hk_eq : (ptrDiscretizationK ε δ : ℝ) =
      (Nat.ceil (12 * Real.log (6 / δ) / ε) : ℝ) + 4 := by
    rw [ptrDiscretizationK_def]; push_cast; rfl
  have hdiv_le : 12 * Real.log (6 / δ) / ε ≤ 24 * (Real.log (1 / δ) / ε) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hε0.le
  have hT2 : 2 ≤ Real.log (1 / δ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
  linarith

private lemma knownCov_kappa_delta_le_sigma {n₁ : ℕ} {ε δ lam0 : ℝ}
    (hn₁_pos : 0 < n₁) (hε0 : 0 < ε) (hlog2 : 2 ≤ Real.log (1 / δ))
    (he1 : Real.exp 1 ≤ 3) (hlam1 : 1 ≤ lam0) (h1n₁_half : 1 / 2 ≤ 1 - 1 / (n₁ : ℝ))
    (hn₁ : C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ)) :
    let Δ := 9 * Real.exp 1 * Real.sqrt lam0 / (n₁ : ℝ)
    let σ := Real.sqrt (1 - 1 / (n₁ : ℝ))
    let κ := Real.sqrt (4 * Real.log (1 / δ))
    κ * Δ / (2 * ε / 3) ≤ σ := by
  intro Δ σ κ
  have hσ_ge : 1 / 2 ≤ σ := by
    dsimp [σ]; rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsqrt_log : Real.sqrt (Real.log (1 / δ)) ≤ Real.log (1 / δ) := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith only [hlog2]⟩
  have hκ_ub : κ ≤ 2 * Real.log (1 / δ) := by
    dsimp [κ]
    rw [show 4 * Real.log (1 / δ) = 2 ^ 2 * Real.log (1 / δ) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    linarith only [hsqrt_log]
  have hn₁_rpos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
  have hsqrt_lam_nn : 0 ≤ Real.sqrt lam0 := Real.sqrt_nonneg lam0
  have hΔ_pos : 0 < Δ := by
    have : 0 < Real.sqrt lam0 := Real.sqrt_pos.mpr (by linarith)
    dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 27 * Real.sqrt lam0 / (n₁ : ℝ) := by
    dsimp [Δ]; refine div_le_div_of_nonneg_right ?_ hn₁_rpos.le
    have h9 : 9 * Real.exp 1 ≤ 27 := by linarith only [he1]
    exact mul_le_mul_of_nonneg_right h9 hsqrt_lam_nn
  have hκΔ : κ * Δ ≤ (2 * Real.log (1 / δ)) * (27 * Real.sqrt lam0 / (n₁ : ℝ)) :=
    mul_le_mul hκ_ub hΔ_le hΔ_pos.le (by linarith only [hlog2])
  have h1 : (2 * Real.log (1 / δ)) * (27 * Real.sqrt lam0 / (n₁ : ℝ)) / (2 * ε / 3) =
      81 * (Real.sqrt lam0 * Real.log (1 / δ) / ε) / (n₁ : ℝ) := by
    field_simp [hε0.ne', hn₁_rpos.ne']; ring
  have h2 : 81 * (Real.sqrt lam0 * Real.log (1 / δ) / ε) / (n₁ : ℝ) ≤ 81 / 8000 := by
    rw [C₁_knownCov_def] at hn₁
    rw [div_le_iff₀ hn₁_rpos]
    linarith only [hn₁]
  have h3 : (81 : ℝ) / 8000 ≤ σ := by linarith only [hσ_ge]
  exact (div_le_div_of_nonneg_right hκΔ (by positivity)).trans (h1 ▸ (h2.trans h3))

private lemma knownCovSamplerGivenRef_priv {n₁ d k : ℕ} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    (hS : S_cov.PosDef) {ε δ lam0 : ℝ} {R : Finset (Fin n₁)}
    (hR_gt : 6 * k < R.card) (hk1 : 1 ≤ k) (hk_le_ptr : ptrDiscretizationK ε δ ≤ k)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam1 : 1 ≤ lam0) (he1 : Real.exp 1 ≤ 3) (hlog2 : 2 ≤ Real.log (1 / δ))
    (hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ)) (hn₁_pos : 0 < n₁)
    (h1n₁_half : 1 / 2 ≤ 1 - 1 / (n₁ : ℝ))
    (hn₁ : C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ)) :
    IsDifferentiallyPrivate
      (knownCovSamplerGivenRef (n₁ := n₁) (d := d) S_cov lam0 k ε δ R) ε δ := by
  let M₁ : (Fin n₁ → EuclideanSpace ℝ (Fin d)) → Measure (Option Unit) := fun X ↦
    bhsPTRGate 2 (ε / 3) (δ / 6) ((stableMean X S_cov lam0 k R).2 : ℝ)
  let M₂ : (Fin n₁ → EuclideanSpace ℝ (Fin d)) → Unit → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun X _ ↦ multivariateGaussian (weightedMean (stableMean X S_cov lam0 k R).1 X)
      ((1 - 1 / (n₁ : ℝ)) • S_cov)
  have hM₁_prob : ∀ X, IsProbabilityMeasure (M₁ X) :=
    fun _ ↦ isProbabilityMeasure_bhsPTRGate _ _ _ _
  have hM₂_prob : ∀ X u, IsProbabilityMeasure (M₂ X u) := fun _ _ ↦ inferInstance
  let Ψ : (Fin n₁ → EuclideanSpace ℝ (Fin d)) → Prop := fun X ↦
    (stableMean X S_cov lam0 k R).2 < k
  have hΨ : ∀ X, ¬ Ψ X → M₁ X ({none}ᶜ : Set (Option Unit)) = 0 := fun X hnot ↦ by
    have hk_le' : (ptrDiscretizationK ε δ : ℝ) ≤ ((stableMean X S_cov lam0 k R).2 : ℝ) :=
      Nat.cast_le.mpr (hk_le_ptr.trans (not_lt.mp hnot))
    have hcompl_m : MeasurableSet ({none}ᶜ : Set (Option Unit)) := by
      change MeasurableSet (Option.some ⁻¹' ({none}ᶜ : Set (Option Unit)))
      exact MeasurableSet.of_discrete
    dsimp [M₁]
    rw [bhsPTRGate_eq_dirac_none_of_ge_ptrDiscretizationK hε0 hε1 hδ0 hδε hk_le',
      Measure.dirac_apply' _ hcompl_m]
    simp
  have hM₁ : IsDifferentiallyPrivate M₁ (ε / 3) (δ / 6) :=
    isDifferentiallyPrivate_bhsPTRGate two_pos (by positivity) (by positivity)
      fun X X' hAdj ↦ (stableMeanScore_sensitivity_of_eq_cov hAdj S_cov (by linarith) R).2.2
  have hM₂ : ∀ u : Unit, IsDPWorkedUnderCondition (fun X ↦ M₂ X u) Ψ (2 * ε / 3) (2 * δ / 3) :=
      fun _ ↦ by
    rw [isDPWorkedUnderCondition_def]
    intro X X' hAdj hΨX hΨX'
    let n₂_aux : ℕ := Nat.ceil (16 * Real.exp 2 * lam0 * (k : ℝ)) + 1
    have hn₂_aux : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (n₂_aux : ℝ) := by
      have : 16 * Real.exp 2 * lam0 * (k : ℝ) ≤ (Nat.ceil (16 * Real.exp 2 * lam0 * (k : ℝ)) : ℝ) :=
        Nat.le_ceil _
      dsimp [n₂_aux]; push_cast; linarith
    have hn₂_rpos : (0 : ℝ) < (n₂_aux : ℝ) := by positivity
    let γ : ℝ := 8 * Real.exp 2 * lam0 / (n₂_aux : ℝ)
    have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
    have hγ_half : γ ≤ 1 / 2 := by
      dsimp [γ]; rw [div_le_iff₀ hn₂_rpos]
      have hk1r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      nlinarith [Real.exp_pos 2]
    have h1γ_pos : 0 < 1 - γ := by linarith
    have hloew1 : loewnerLE ((1 - γ) • S_cov) S_cov := by
      rw [loewnerLE_def, show S_cov - (1 - γ) • S_cov = γ • S_cov by rw [sub_smul, one_smul]; abel]
      exact hS.posSemidef.smul hγ_nn
    have hloew2 : loewnerLE S_cov ((1 - γ)⁻¹ • S_cov) := by
      rw [loewnerLE_def, show (1 - γ)⁻¹ • S_cov - S_cov = ((1 - γ)⁻¹ - 1) • S_cov by
        rw [sub_smul, one_smul]]
      exact hS.posSemidef.smul (sub_nonneg.mpr ((one_le_inv₀ h1γ_pos).mpr (by linarith)))
    have hstab := stable_mean hk1 hlam1 hR_gt hAdj hS hS hn₁_ptr hn₂_aux hloew1 hloew2 hΨX hΨX'
    dsimp only at hstab
    set μ_hat := weightedMean (stableMean X S_cov lam0 k R).1 X
    set μ_hat' := weightedMean (stableMean X' S_cov lam0 k R).1 X'
    have hdiff_symm : mahalanobisNormSq S_cov (μ_hat' - μ_hat) =
        mahalanobisNormSq S_cov (μ_hat - μ_hat') := by
      rw [mahalanobisNormSq_def, mahalanobisNormSq_def, ← neg_sub μ_hat μ_hat', map_neg, norm_neg]
    let Δ : ℝ := 9 * Real.exp 1 * Real.sqrt lam0 / (n₁ : ℝ)
    have hΔ_pos : 0 < Δ := by
      have : 0 < Real.sqrt lam0 := Real.sqrt_pos.mpr (by linarith)
      have : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
      dsimp [Δ]; positivity
    have hdist : mahalanobisNormSq S_cov (μ_hat' - μ_hat) ≤ Δ ^ 2 := by
      rw [hdiff_symm]
      refine hstab.trans ?_
      have h12γ : 1 + 2 * γ ≤ 2 := by linarith
      have hnum : (1 + 2 * γ) * 38 * Real.exp 2 * lam0 ≤ 81 * Real.exp 2 * lam0 := by
        have : 0 ≤ Real.exp 2 * lam0 := by positivity
        nlinarith
      have hΔ_sq : Δ ^ 2 = 81 * Real.exp 2 * lam0 / (n₁ : ℝ) ^ 2 := by
        dsimp [Δ]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
          show Real.exp 1 ^ 2 = Real.exp 2 by rw [sq, ← Real.exp_add]; norm_num]
        norm_num
      rw [hΔ_sq]
      exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    let σ : ℝ := Real.sqrt (1 - 1 / (n₁ : ℝ))
    have hσ_ge : 1 / 2 ≤ σ := by
      dsimp [σ]; rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hσ_pos : 0 < σ := by linarith
    let κ : ℝ := Real.sqrt (4 * Real.log (1 / δ))
    have hκ_pos : 0 < κ := by dsimp [κ]; positivity
    have hκ2 : 2 * Real.log (1.25 / (2 * δ / 3)) ≤ κ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hle : 1.25 / (2 * δ / 3) ≤ 2 / δ := by
        rw [div_le_div_iff₀ (by positivity) hδ0]; linarith
      have hlog_le := (Real.log_le_log (by positivity) hle).trans
        (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).2.1
      linarith
    have hbound : κ * Δ / (2 * ε / 3) ≤ σ :=
      knownCov_kappa_delta_le_sigma hn₁_pos hε0 hlog2 he1 hlam1 h1n₁_half hn₁
    have hdp_g := isApproxIndistinguishable_multivariateGaussian_of_mahalanobis_le
      hS hσ_pos hΔ_pos hdist (by positivity : 0 < 2 * ε / 3) (by linarith : 2 * ε / 3 ≤ 1)
      (by positivity : 0 < 2 * δ / 3) hκ_pos hκ2 hbound
    have hσ_sq : σ ^ 2 = 1 - 1 / (n₁ : ℝ) := Real.sq_sqrt (by linarith)
    simpa only [M₂, μ_hat, μ_hat', hσ_sq] using hdp_g
  have hcomp := @composition_halting_add _ _ _ _ _ n₁
    M₁ hM₁_prob M₂ hM₂_prob
    (fun X _ _ ↦ by
      change Measurable (fun _ : Unit ↦ M₂ X () _)
      exact measurable_const)
    Ψ hΨ (ε / 3) (δ / 6) (2 * ε / 3) (2 * δ / 3)
    (by positivity) (by positivity) (by positivity) (by positivity) hM₁ hM₂
  have hdp := hcomp.mono (by linarith : ε / 3 + 2 * ε / 3 ≤ ε) (by linarith : δ / 6 + 2 * δ / 3 ≤ δ)
  have hfun_eq : composeWithHalting M₁ M₂ =
      knownCovSamplerGivenRef (n₁ := n₁) (d := d) S_cov lam0 k ε δ R := by
    ext X S; rfl
  exact hfun_eq ▸ hdp

/-- **Privacy of the Known-Covariance Sampler (Remark 4.24)**: for $\Sigma \succ 0$,
$\varepsilon \in (0, 1]$, $\delta \in (0, \varepsilon / 10]$, $\lambda_0 \ge d$, and
$n_1 \ge C_{1,\mathrm{known}} \frac{\sqrt{\lambda_0} \log(1/\delta)}{\varepsilon}$,
`knownCovSampler S_cov lam0 k M ε δ` with $k = \mathrm{ptrDiscretizationK}(\varepsilon, \delta)$
and $M = \mathrm{refSetSizeM}(n_1, k, \delta)$ is $(\varepsilon, \delta)$-DP. -/
theorem knownCovSampler_priv_guarantee {n₁ d : ℕ} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    (hS : S_cov.PosDef) {ε δ lam0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10)
    (hlam0 : (d : ℝ) ≤ lam0)
    (hn₁ : C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ)) :
    let k := ptrDiscretizationK ε δ
    let M := refSetSizeM n₁ k δ
    IsDifferentiallyPrivate (knownCovSampler (n₁ := n₁) (d := d) S_cov lam0 k M ε δ) ε δ := by
  intro k M
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [isDifferentiallyPrivate_iff]
    intro X X' _
    have _ : ∀ R : Finset (Fin n₁), IsProbabilityMeasure
        (knownCovSamplerGivenRef (n₁ := n₁) (d := 0) S_cov lam0 k ε δ R X) := fun R ↦ by
      let M₁ : (Fin n₁ → EuclideanSpace ℝ (Fin 0)) → Measure (Option Unit) := fun X' ↦
        bhsPTRGate 2 (ε / 3) (δ / 6) ((stableMean X' S_cov lam0 k R).2 : ℝ)
      let M₂ : (Fin n₁ → EuclideanSpace ℝ (Fin 0)) → Unit →
          Measure (EuclideanSpace ℝ (Fin 0)) := fun X' _ ↦
        multivariateGaussian (weightedMean (stableMean X' S_cov lam0 k R).1 X')
          ((1 - 1 / (n₁ : ℝ)) • S_cov)
      have hM₂_prob : ∀ X' u, IsProbabilityMeasure (M₂ X' u) := fun _ _ ↦ inferInstance
      have hfun : composeWithHalting M₁ M₂ =
          knownCovSamplerGivenRef (n₁ := n₁) (d := 0) S_cov lam0 k ε δ R := by
        ext X' S; rfl
      rw [← hfun]
      exact @isProbabilityMeasure_composeWithHalting _ _ _ _ _ n₁
        M₁ (fun _ ↦ isProbabilityMeasure_bhsPTRGate _ _ _ _) M₂ hM₂_prob
        (fun X' _ _ ↦ by
          change Measurable (fun _ : Unit ↦ M₂ X' () _)
          exact measurable_const) X
    have _ : IsProbabilityMeasure (knownCovSampler S_cov lam0 k M ε δ X) := ⟨by
      have := isProbabilityMeasure_uniformRefSetMeasure n₁ M
      rw [knownCovSampler_def, Measure.bind_apply MeasurableSet.univ
        (measurable_of_countable _).aemeasurable]
      simp⟩
    rw [Subsingleton.elim X' X]
    exact isApproxIndistinguishable_refl _ hε0.le hδ0.le
  have hlam1 : 1 ≤ lam0 := (le_trans (by exact_mod_cast hd0 : (1 : ℝ) ≤ (d : ℝ)) hlam0)
  have hsqrt1 : 1 ≤ Real.sqrt lam0 := Real.one_le_sqrt.mpr hlam1
  obtain ⟨hk1, hk_le⟩ := ptrDiscretizationK_bounds_kc hε0 hε1 hδ0 hδε
  have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hexp2_le9 : Real.exp 2 ≤ 9 := by
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [sq, ← Real.exp_add]; norm_num]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 2).trans (by norm_num)
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  have hn₁_ptr : 32 * Real.exp 2 * (k : ℝ) ≤ (n₁ : ℝ) := by
    calc 32 * Real.exp 2 * (k : ℝ)
      _ ≤ 32 * 9 * (27 * (Real.log (1 / δ) / ε)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp2_le9 (by norm_num)) hk_le
          (Nat.cast_nonneg k) (by positivity)
      _ = 7776 * (1 * Real.log (1 / δ) / ε) := by ring
      _ ≤ C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) := by
        rw [C₁_knownCov_def]
        exact mul_le_mul (by norm_num)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt1 (by linarith)) hε0.le)
          (by positivity) (by norm_num)
      _ ≤ (n₁ : ℝ) := hn₁
  have hn₁_2 : 2 ≤ n₁ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num); linarith
    have h96 : (96 : ℝ) ≤ 32 * Real.exp 2 * (k : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (n₁ : ℝ))
  have hn₁_pos : 0 < n₁ := by omega
  have h1n₁_half : 1 / 2 ≤ 1 - 1 / (n₁ : ℝ) := by
    have h2n₁ : (2 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_le.mpr hn₁_2
    have : 1 / (n₁ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2n₁
    linarith
  have hM_gt : 6 * k < M := by
    have h16 : 1 < 16 * (n₁ : ℝ) / δ := by
      rw [lt_div_iff₀ hδ0]
      have h1n : (1 : ℝ) ≤ (n₁ : ℝ) := Nat.one_le_cast.mpr hn₁_pos
      linarith
    have hceil_pos : 0 < Nat.ceil (18 * Real.log (16 * (n₁ : ℝ) / δ)) :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos h16))
    dsimp [M]; rw [refSetSizeM_def]; omega
  let S_ref := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
  have hS_ne : S_ref.Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]; exact min_le_right M n₁
  have hS_pos : (0 : ℝ) < (S_ref.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hgiven_dp : ∀ R ∈ S_ref,
      IsDifferentiallyPrivate (knownCovSamplerGivenRef S_cov lam0 k ε δ R) ε δ := fun R hR ↦ by
    rw [Finset.mem_powersetCard] at hR
    have hR_gt : 6 * k < R.card := by
      have h6_n₁ : 6 * k < n₁ := by
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        have hexp2_ge3 : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num); linarith
        have : (6 : ℝ) * (k : ℝ) < 32 * Real.exp 2 * (k : ℝ) := by nlinarith
        exact_mod_cast this.trans_le hn₁_ptr
      omega
    exact knownCovSamplerGivenRef_priv hS hR_gt hk1 le_rfl hε0 hε1 hδ0 hδε hlam1 he1 hlog2
      hn₁_ptr hn₁_pos h1n₁_half hn₁
  have hgiven_prob : ∀ (R : Finset (Fin n₁)) (X : Fin n₁ → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure
        (knownCovSamplerGivenRef (n₁ := n₁) (d := d) S_cov lam0 k ε δ R X) := by
    intro R X
    let M₁ : (Fin n₁ → EuclideanSpace ℝ (Fin d)) → Measure (Option Unit) := fun X' ↦
      bhsPTRGate 2 (ε / 3) (δ / 6) ((stableMean X' S_cov lam0 k R).2 : ℝ)
    let M₂ : (Fin n₁ → EuclideanSpace ℝ (Fin d)) → Unit → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun X' _ ↦ multivariateGaussian (weightedMean (stableMean X' S_cov lam0 k R).1 X')
        ((1 - 1 / (n₁ : ℝ)) • S_cov)
    have hM₂_prob : ∀ X' u, IsProbabilityMeasure (M₂ X' u) := fun _ _ ↦ inferInstance
    have hfun : composeWithHalting M₁ M₂ =
        knownCovSamplerGivenRef (n₁ := n₁) (d := d) S_cov lam0 k ε δ R := by
      ext X' S; rfl
    rw [← hfun]
    exact @isProbabilityMeasure_composeWithHalting _ _ _ _ _ n₁
      M₁ (fun _ ↦ isProbabilityMeasure_bhsPTRGate _ _ _ _) M₂ hM₂_prob
      (fun X' _ _ ↦ by
        change Measurable (fun _ : Unit ↦ M₂ X' () _)
        exact measurable_const) X
  have _ : ∀ X : Fin n₁ → EuclideanSpace ℝ (Fin d),
      IsProbabilityMeasure (knownCovSampler S_cov lam0 k M ε δ X) := fun X ↦ ⟨by
    have := isProbabilityMeasure_uniformRefSetMeasure n₁ M
    rw [knownCovSampler_def, Measure.bind_apply MeasurableSet.univ
      (measurable_of_countable _).aemeasurable]
    have h1 : ∀ R : Finset (Fin n₁), knownCovSamplerGivenRef S_cov lam0 k ε δ R X Set.univ = 1 :=
      fun R ↦ (hgiven_prob R X).measure_univ
    simp [h1]⟩
  have hreal_bind : ∀ (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
      (E : Set (Option (EuclideanSpace ℝ (Fin d)))), MeasurableSet E →
      (knownCovSampler S_cov lam0 k M ε δ X).real E =
        (S_ref.card : ℝ)⁻¹ * ∑ R ∈ S_ref, (knownCovSamplerGivenRef S_cov lam0 k ε δ R X).real E :=
      fun X E hE ↦ by
    have hK_top : ∀ R ∈ S_ref, knownCovSamplerGivenRef S_cov lam0 k ε δ R X E ≠ ⊤ :=
      fun R _ ↦ measure_ne_top _ _
    have hS_ne_top : (S_ref.card : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne')
    have hbind : (knownCovSampler S_cov lam0 k M ε δ X) E =
        (S_ref.card : ℝ≥0∞)⁻¹ * ∑ R ∈ S_ref, knownCovSamplerGivenRef S_cov lam0 k ε δ R X E := by
      rw [knownCovSampler_def, Measure.bind_apply hE (measurable_of_countable _).aemeasurable,
        uniformRefSetMeasure_def, lintegral_smul_measure, lintegral_finsetSum_measure]
      simp [smul_eq_mul, S_ref]
    rw [Measure.real_def, hbind, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum hK_top]; rfl
  rw [isDifferentiallyPrivate_iff_forall_adjacent_event]
  intro X X' hAdj E hE
  rw [hreal_bind X E hE, hreal_bind X' E hE]
  have hsum : ∑ R ∈ S_ref, (knownCovSamplerGivenRef S_cov lam0 k ε δ R X).real E ≤
      ∑ R ∈ S_ref, (Real.exp ε * (knownCovSamplerGivenRef S_cov lam0 k ε δ R X').real E + δ) :=
    Finset.sum_le_sum fun R hR ↦
      (isDifferentiallyPrivate_iff_forall_adjacent_event
        (knownCovSamplerGivenRef (n₁ := n₁) (d := d) S_cov lam0 k ε δ R) ε δ).mp
        (hgiven_dp R hR) X X' hAdj E hE
  have hrhs : (S_ref.card : ℝ)⁻¹ * ∑ R ∈ S_ref,
      (Real.exp ε * (knownCovSamplerGivenRef S_cov lam0 k ε δ R X').real E + δ) =
      Real.exp ε * ((S_ref.card : ℝ)⁻¹ * ∑ R ∈ S_ref,
        (knownCovSamplerGivenRef S_cov lam0 k ε δ R X').real E) + δ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_add,
      ← mul_assoc (S_ref.card : ℝ)⁻¹, mul_comm (S_ref.card : ℝ)⁻¹ (Real.exp ε), mul_assoc,
      inv_mul_cancel_left₀ hS_pos.ne']
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hS_pos.le)).trans_eq hrhs

end KnownCovPrivacy

/-! ### 3. Utility and Main Sample Complexity for Known Covariance (Remark 4.24) -/

section KnownCovUtilityAndMain

private lemma measurable_option_unit_kc {β : Type*} [MeasurableSpace β] (f : Option Unit → β) :
    Measurable f := fun S _ ↦ by
  change MeasurableSet (Option.some ⁻¹' (f ⁻¹' S)); exact MeasurableSet.of_discrete

private lemma measurable_option_some_kc {α : Type*} [MeasurableSpace α] :
    Measurable (@Option.some α) := fun _ h ↦ h

private lemma measurable_empiricalMean_fin {n₁ d : ℕ} :
    Measurable (empiricalMean : (Fin n₁ → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) := by
  rw [show (empiricalMean : (Fin n₁ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
      fun X ↦ (n₁ : ℝ)⁻¹ • ∑ i : Fin n₁, X i from funext fun _ ↦ rfl]
  fun_prop

private lemma knownCovSamplerGivenRef_apply {n₁ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (lam0 : ℝ) (k : ℕ) (ε δ : ℝ) (R : Finset (Fin n₁))
    (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    {S : Set (Option (EuclideanSpace ℝ (Fin d)))} (hS_meas : MeasurableSet S) :
    knownCovSamplerGivenRef S_cov lam0 k ε δ R X S =
      ENNReal.ofReal (ptrPassProb 2 (ε / 3) (δ / 6) ((stableMean X S_cov lam0 k R).2 : ℝ)) *
          multivariateGaussian (weightedMean (stableMean X S_cov lam0 k R).1 X)
            ((1 - 1 / (n₁ : ℝ)) • S_cov) (Option.some ⁻¹' S) +
        ENNReal.ofReal (1 - ptrPassProb 2 (ε / 3) (δ / 6)
            ((stableMean X S_cov lam0 k R).2 : ℝ)) *
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) none := by
  rw [knownCovSamplerGivenRef_def, composeWithHalting_apply (M₂ := fun X' _ ↦
      let (v, _) := stableMean X' S_cov lam0 k R
      multivariateGaussian (weightedMean v X') ((1 - 1 / (n₁ : ℝ)) • S_cov))
      (fun _ _ _ ↦ by change Measurable (fun _ : Unit ↦ _); exact measurable_const) X hS_meas]
  rcases hmean : stableMean X S_cov lam0 k R with ⟨v, s₂⟩
  dsimp only
  rw [bhsPTRGate_def, lintegral_map (measurable_option_unit_kc _)
    (measurable_of_countable _), bhsPTR_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _),
    lintegral_dirac' _ (measurable_of_countable _)]
  simp [smul_eq_mul]

private lemma measurable_knownCovSamplerGivenRef {n₁ d : ℕ}
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (ε δ : ℝ) (R : Finset (Fin n₁)) :
    Measurable (knownCovSamplerGivenRef S_cov lam0 k ε δ R) := by
  have hsub : ∀ ℓ : ℕ, Measurable fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
      stableMeanSubset X S_cov lam0 k R ℓ := fun ℓ ↦ by
    classical
    refine measurable_to_countable' fun T ↦ ?_
    have hpre : (fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
          stableMeanSubset X S_cov lam0 k R ℓ) ⁻¹' {T} =
        (⋂ i ∈ T, {X | R.card - ℓ ≤
          (mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i).card}) ∩
        (⋂ i ∈ Tᶜ, {X | (mahalanobisRefNeighbors X S_cov
          (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i).card < R.card - ℓ}) := by
      ext X; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_compl, Set.mem_ofPred_eq]
      constructor
      · intro hT; subst hT
        exact ⟨fun i hi ↦ (mem_largestCore _ _ _ _ _ _).mp hi,
          fun i hi ↦ not_le.mp ((mem_largestCore _ _ _ _ _ _).not.mp hi)⟩
      · rintro ⟨h1, h2⟩; ext i
        rw [stableMeanSubset_def, mem_largestCore]
        exact ⟨fun hi ↦ by_contra fun hiT ↦ absurd hi (not_le.mpr (h2 i hiT)), h1 i⟩
    have hm_nb : ∀ i : Fin n₁, Measurable fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
        (mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i).card :=
      fun i ↦ by
        refine (measurable_of_countable fun S : Finset (Fin n₁) ↦ S.card).comp ?_
        refine measurable_to_countable' fun Q ↦ ?_
        have hQ : (fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
              mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i) ⁻¹' {Q} =
            if Q ⊆ R then
              (⋂ j ∈ Q, {X | mahalanobisNormSq S_cov (X i - X j) ≤
                Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0}) ∩
              (⋂ j ∈ R \ Q, {X | Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0 <
                mahalanobisNormSq S_cov (X i - X j)}) else ∅ := by
          ext X; by_cases hQR : Q ⊆ R
          · simp only [hQR, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
              Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_sdiff]
            refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun j ⟨hjR, hjQ⟩ ↦ ?_⟩,
              fun ⟨h1, h2⟩ ↦ Finset.ext fun j ↦ ?_⟩
            · rw [← h, mem_mahalanobisRefNeighbors] at hj; exact hj.2
            · by_contra hle; push Not at hle
              exact hjQ (h ▸ (mem_mahalanobisRefNeighbors _ _ _ _ _ _).mpr ⟨hjR, hle⟩)
            · rw [mem_mahalanobisRefNeighbors]
              exact ⟨fun ⟨hjR, hjle⟩ ↦ by_contra fun hjQ ↦
                  absurd hjle (not_le.mpr (h2 j ⟨hjR, hjQ⟩)),
                fun hjQ ↦ ⟨hQR hjQ, h1 j hjQ⟩⟩
          · simp only [hQR, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false]
            intro h
            have : mahalanobisRefNeighbors X S_cov (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i ⊆ R :=
              fun j hj ↦ ((mem_mahalanobisRefNeighbors _ _ _ _ _ _).mp hj).1
            exact hQR (h ▸ this)
        rw [hQ]; split_ifs
        · exact (MeasurableSet.biInter Q.countable_toSet fun j _ ↦
            measurableSet_le (by simp only [mahalanobisNormSq_def]; fun_prop)
              measurable_const).inter
            (MeasurableSet.biInter (R \ Q).countable_toSet fun j _ ↦
              measurableSet_lt measurable_const (by simp only [mahalanobisNormSq_def]; fun_prop))
        · exact MeasurableSet.empty
    rw [hpre]
    exact (MeasurableSet.biInter T.countable_toSet fun i _ ↦
        hm_nb i measurableSet_Ici).inter
      (MeasurableSet.biInter Tᶜ.countable_toSet fun i _ ↦
        hm_nb i measurableSet_Iio)
  have hs : Measurable fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
      (stableMean X S_cov lam0 k R).2 := by
    let F : (Fin (k + 1) → Finset (Fin n₁)) → ℕ := fun f ↦ min k
      ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        fun ℓ ↦ if h : ℓ < k + 1 then n₁ - (f ⟨ℓ, h⟩).card + ℓ else 0)
    rw [show (fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦ (stableMean X S_cov lam0 k R).2) =
        F ∘ fun X (ℓ : Fin (k + 1)) ↦ stableMeanSubset X S_cov lam0 k R ℓ.1 by
      ext X; dsimp only [F, Function.comp_apply]
      change stableMeanScore X S_cov lam0 k R = _; rw [stableMeanScore_def]
      congr 1; exact Finset.inf'_congr Finset.nonempty_range_add_one rfl fun ℓ hℓ ↦ by
        rw [Finset.mem_range] at hℓ; simp [hℓ]]
    exact (measurable_of_countable F).comp (Measurable.of_eval fun ℓ ↦ hsub ℓ.1)
  have hμ : Measurable fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
      weightedMean (stableMean X S_cov lam0 k R).1 X := by
    have hcnt : ∀ i : Fin n₁, Measurable fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
        stableMeanCount X S_cov lam0 k R i := fun i ↦ Finset.measurable_sum _ fun ℓ _ ↦
      (measurable_of_countable fun S : Finset (Fin n₁) ↦ if i ∈ S then 1 else 0).comp (hsub ℓ)
    have hZ := Finset.measurable_sum Finset.univ fun i _ ↦ hcnt i
    refine Finset.measurable_sum _ fun i _ ↦ (Measurable.ite (hZ (measurableSet_singleton 0))
      measurable_const (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hcnt i)).div
        ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hZ))).smul (measurable_pi_apply i)
  refine Measure.measurable_of_measurable_coe _ fun S hS_meas ↦ ?_
  have hS' : MeasurableSet (Option.some ⁻¹' S) := hS_meas
  have hp := (measurable_of_countable fun m : ℕ ↦ ptrPassProb 2 (ε / 3) (δ / 6) (m : ℝ)).comp hs
  have hmg : Measurable fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
      multivariateGaussian (weightedMean (stableMean X S_cov lam0 k R).1 X)
        ((1 - 1 / (n₁ : ℝ)) • S_cov) (Option.some ⁻¹' S) :=
    (Measure.measurable_coe hS').comp
      ((measurable_multivariateGaussian (ι := Fin d)).comp (hμ.prodMk measurable_const))
  rw [funext fun X ↦ knownCovSamplerGivenRef_apply S_cov lam0 k ε δ R X hS_meas]
  exact ((ENNReal.measurable_ofReal.comp hp).mul hmg).add
    ((ENNReal.measurable_ofReal.comp (measurable_const.sub hp)).mul measurable_const)

private lemma measurable_knownCovSampler {n₁ d : ℕ}
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k M : ℕ) (ε δ : ℝ) :
    Measurable (knownCovSampler (n₁ := n₁) (d := d) S_cov lam0 k M ε δ) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS_meas ↦ ?_
  rw [show (fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦
        knownCovSampler S_cov lam0 k M ε δ X S) =
      let U := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
      fun X ↦ (U.card : ℝ≥0∞)⁻¹ *
        ∑ R ∈ U, knownCovSamplerGivenRef S_cov lam0 k ε δ R X S by
    ext X
    rw [knownCovSampler_def, Measure.bind_apply hS_meas (measurable_of_countable _).aemeasurable,
      uniformRefSetMeasure_def, lintegral_smul_measure, lintegral_finsetSum_measure]
    simp [smul_eq_mul]]
  exact measurable_const.mul (Finset.measurable_sum _ fun R _ ↦
    (Measure.measurable_coe hS_meas).comp (measurable_knownCovSamplerGivenRef S_cov lam0 k ε δ R))

private def idealKnownCovRelease {n₁ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n₁ → EuclideanSpace ℝ (Fin d)) : Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  (multivariateGaussian (empiricalMean X) ((1 - 1 / (n₁ : ℝ)) • S_cov)).map Option.some

private lemma measurable_idealKnownCovRelease {n₁ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (idealKnownCovRelease (n₁ := n₁) (d := d) S_cov) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS_meas ↦ ?_
  have hS' : MeasurableSet (Option.some ⁻¹' S) := hS_meas
  rw [show (fun X : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦ idealKnownCovRelease S_cov X S) =
      fun X ↦ multivariateGaussian (empiricalMean X) ((1 - 1 / (n₁ : ℝ)) • S_cov)
        (Option.some ⁻¹' S) from funext fun X ↦
    Measure.map_apply measurable_option_some_kc hS_meas]
  exact (Measure.measurable_coe hS').comp
    ((measurable_multivariateGaussian (ι := Fin d)).comp
      (measurable_empiricalMean_fin.prodMk measurable_const))

private lemma knownCovSampler_eq_ideal_of_E1 {n₁ d k M : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 ε δ : ℝ}
    {X : Fin n₁ → EuclideanSpace ℝ (Fin d)} (hk : 0 < k) (hn₁ : 0 < n₁) (hlam0 : 0 ≤ lam0)
    (hE1 : utilityEventE1 (n₁ := n₁) (n₂ := 0) μ S_cov lam0 X) :
    knownCovSampler S_cov lam0 k M ε δ X = idealKnownCovRelease S_cov X := by
  have hpair : ∀ i j : Fin n₁, mahalanobisNormSq S_cov (X i - X j) ≤ lam0 := fun i j ↦ by
    have htri : ‖S_cov.posDefInvSqrt.toEuclideanLin (X i - X j)‖ ≤ 2 * Real.sqrt (lam0 / 4) := by
      rw [show X i - X j = (X i - μ) - (X j - μ) by abel, map_sub]
      have hi : mahalanobisNormSq S_cov (X i - μ) ≤ lam0 / 4 := hE1 i
      have hj : mahalanobisNormSq S_cov (X j - μ) ≤ lam0 / 4 := hE1 j
      rw [mahalanobisNormSq_def] at hi hj
      exact (norm_sub_le _ _).trans (by
        linarith [(Real.le_sqrt (norm_nonneg _) (by linarith)).mpr hi,
          (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr hj])
    rw [mahalanobisNormSq_def]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring)
  have hgiven : ∀ R : Finset (Fin n₁),
      knownCovSamplerGivenRef S_cov lam0 k ε δ R X = idealKnownCovRelease S_cov X := fun R ↦ by
    have hsub_univ : ∀ ℓ : ℕ, stableMeanSubset X S_cov lam0 k R ℓ = Finset.univ := fun ℓ ↦ by
      ext i; simp only [stableMeanSubset_def, mem_largestCore, Finset.mem_univ, iff_true]
      have hnbr : mahalanobisRefNeighbors X S_cov
          (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i = R := by
        ext j; simp only [mem_mahalanobisRefNeighbors, and_iff_left_iff_imp]; intro _
        have hexp : 1 ≤ Real.exp ((ℓ : ℝ) / (k : ℝ)) := Real.one_le_exp (by positivity)
        exact (hpair i j).trans (by nlinarith)
      rw [hnbr]; exact Nat.sub_le R.card ℓ
    have hcnt : ∀ i : Fin n₁, stableMeanCount X S_cov lam0 k R i = k := fun i ↦ by
      rw [stableMeanCount_def]; simp only [hsub_univ, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]; omega
    have hZ : stableMeanNormConst X S_cov lam0 k R = n₁ * k := by
      rw [stableMeanNormConst_def]; simp [hcnt]
    have hv : ∀ i : Fin n₁, (stableMean X S_cov lam0 k R).1 i = (n₁ : ℝ)⁻¹ := fun i ↦ by
      have hnk_ne : n₁ * k ≠ 0 := Nat.mul_ne_zero hn₁.ne' hk.ne'
      change stableMeanWeight X S_cov lam0 k R i = (n₁ : ℝ)⁻¹
      simp only [stableMeanWeight_def, hcnt i, hZ, hnk_ne, ↓reduceIte, Nat.cast_mul]
      rw [mul_comm (n₁ : ℝ) (k : ℝ), div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr hk.ne'),
        one_div]
    have hmean_eq : weightedMean (stableMean X S_cov lam0 k R).1 X = empiricalMean X := by
      rw [weightedMean_def, empiricalMean_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
    have hscore_eq : (stableMean X S_cov lam0 k R).2 = 0 := by
      change stableMeanScore X S_cov lam0 k R = 0
      rw [stableMeanScore_def]
      exact Nat.eq_zero_of_le_zero ((min_le_right k _).trans
        ((Finset.inf'_le (f := fun ℓ ↦ n₁ - (stableMeanSubset X S_cov lam0 k R ℓ).card + ℓ)
          (Finset.mem_range.mpr (Nat.zero_lt_succ k))).trans_eq (by simp [hsub_univ 0])))
    have hp0 : ptrPassProb 2 (ε / 3) (δ / 6) 0 = 1 := by
      rw [ptrPassProb_def]; split_ifs <;> simp_all
    ext S hS_meas
    rw [knownCovSamplerGivenRef_apply S_cov lam0 k ε δ R X hS_meas, hscore_eq, Nat.cast_zero, hp0,
      sub_self, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul, zero_mul, add_zero, hmean_eq,
      idealKnownCovRelease, Measure.map_apply measurable_option_some_kc hS_meas]
  have _ : IsProbabilityMeasure (uniformRefSetMeasure n₁ M) :=
    isProbabilityMeasure_uniformRefSetMeasure n₁ M
  rw [knownCovSampler_def]; simp_rw [hgiven]; ext S hS_meas
  rw [Measure.bind_apply hS_meas measurable_const.aemeasurable, lintegral_const, measure_univ,
    mul_one]

private lemma bind_gaussianDatasetMeasure_idealKnownCovRelease {n₁ d : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    (hn₁ : 0 < n₁) (hS : S_cov.PosSemidef) :
    (gaussianDatasetMeasure n₁ d μ S_cov).bind (idealKnownCovRelease S_cov) =
      (multivariateGaussian μ S_cov).map Option.some := by
  let P_X := gaussianDatasetMeasure n₁ d μ S_cov
  have _ : IsProbabilityMeasure P_X := by
    dsimp [P_X]; rw [gaussianDatasetMeasure_def]; infer_instance
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have h1n₁ : 0 ≤ 1 - 1 / (n₁ : ℝ) := by
    rw [sub_nonneg, div_le_one hn₁_pos]; exact Nat.one_le_cast.mpr hn₁
  let S₀ : Matrix (Fin d) (Fin d) ℝ := (1 - 1 / (n₁ : ℝ)) • S_cov
  have hS₀ : S₀.PosSemidef := hS.smul h1n₁
  let P_z := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S₀
  have _ : IsProbabilityMeasure P_z := inferInstance
  let P := P_X.prod P_z
  let Q₁ := P_X.map (empiricalMean : (Fin n₁ → EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d))
  have hQ₁ : Q₁ = multivariateGaussian μ ((n₁ : ℝ)⁻¹ • S_cov) := by
    have hcomb := iIndepFun.hasLaw_sum_smul_multivariateGaussian
      (iIndepFun_pi (μ := fun _ : Fin n₁ ↦ multivariateGaussian μ S_cov) fun _ ↦ aemeasurable_id)
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩)
      (fun _ ↦ hS) (fun _ ↦ (n₁ : ℝ)⁻¹)
    dsimp only [id_eq] at hcomb
    have hmean : ∑ _ : Fin n₁, (n₁ : ℝ)⁻¹ • μ = μ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_inv_cancel₀ hn₁_pos.ne', one_smul]
    have hcov : ∑ _ : Fin n₁, ((n₁ : ℝ)⁻¹) ^ 2 • S_cov = (n₁ : ℝ)⁻¹ • S_cov := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, sq, ← mul_assoc, mul_inv_cancel₀ hn₁_pos.ne', one_mul]
    rw [hmean, hcov] at hcomb
    have hemp_eq : (fun ω : Fin n₁ → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin n₁, (n₁ : ℝ)⁻¹ • ω i) =
        empiricalMean := by
      ext X a; simp [empiricalMean_def, Finset.smul_sum]
    simpa only [Q₁, P_X, gaussianDatasetMeasure_def, hemp_eq] using hcomb.map_eq
  let Φ : (Fin n₁ → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) := fun p ↦ empiricalMean p.1 + p.2
  have hΦ_meas : Measurable Φ :=
    (measurable_empiricalMean_fin.comp measurable_fst).add measurable_snd
  let ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ q.1 + q.2
  have hψ_meas : Measurable ψ := measurable_fst.add measurable_snd
  have hmap_Φ : P.map Φ = multivariateGaussian μ S_cov := by
    have h1 : P.map Φ = (Q₁.prod P_z).map ψ := by
      have hpm := Measure.map_prod_map P_X P_z measurable_empiricalMean_fin measurable_id
      rw [Measure.map_id] at hpm
      change P.map (ψ ∘ Prod.map empiricalMean id) = _
      rw [← Measure.map_map hψ_meas (measurable_empiricalMean_fin.prodMap measurable_id), ← hpm]
    rw [h1, hQ₁]
    apply Measure.ext_of_charFun; ext t
    rw [charFun_apply, integral_map hψ_meas.aemeasurable (by fun_prop)]
    have hpt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        Complex.exp (↑⟪ψ q, t⟫ * Complex.I) =
          Complex.exp (↑⟪q.1, t⟫ * Complex.I) * Complex.exp (↑⟪q.2, t⟫ * Complex.I) := fun q ↦ by
      dsimp [ψ]; rw [← Complex.exp_add, inner_add_left, Complex.ofReal_add, add_mul]
    simp_rw [hpt]
    rw [integral_prod_mul
      (f := fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (↑⟪x, t⟫ * Complex.I))
      (g := fun y : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (↑⟪y, t⟫ * Complex.I))]
    change charFun (multivariateGaussian μ ((n₁ : ℝ)⁻¹ • S_cov)) t * charFun P_z t = _
    rw [charFun_multivariateGaussian (hS.smul (inv_nonneg.mpr hn₁_pos.le)),
      charFun_multivariateGaussian hS₀, ← Complex.exp_add, charFun_multivariateGaussian hS]
    congr 1
    have hcov_add : (n₁ : ℝ)⁻¹ • S_cov + S₀ = S_cov := by
      dsimp [S₀]; rw [← add_smul, show (n₁ : ℝ)⁻¹ + (1 - 1 / (n₁ : ℝ)) = 1 by ring, one_smul]
    have hdot_add : t.ofLp ⬝ᵥ ((n₁ : ℝ)⁻¹ • S_cov) *ᵥ t.ofLp + t.ofLp ⬝ᵥ S₀ *ᵥ t.ofLp =
        t.ofLp ⬝ᵥ S_cov *ᵥ t.ofLp := by
      rw [← dotProduct_add, ← Matrix.add_mulVec, hcov_add]
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [← hdot_add]
    push_cast
    ring
  ext S hS_meas
  have hS' : MeasurableSet (Option.some ⁻¹' S) := hS_meas
  rw [Measure.bind_apply hS_meas (measurable_idealKnownCovRelease S_cov).aemeasurable,
    Measure.map_apply measurable_option_some_kc hS_meas, ← hmap_Φ,
    Measure.map_apply hΦ_meas hS', Measure.prod_apply (hΦ_meas hS')]
  refine lintegral_congr fun X ↦ ?_
  have haff : P_z.map (fun z ↦ empiricalMean X + z) =
      multivariateGaussian (empiricalMean X) S₀ := by
    simpa only [one_smul, smul_zero, add_zero, one_pow] using
      map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) hS₀ (empiricalMean X) 1
  have hslice_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ empiricalMean X + z) :=
    measurable_const.add measurable_id
  rw [idealKnownCovRelease, Measure.map_apply measurable_option_some_kc hS_meas, ← haff,
    Measure.map_apply hslice_meas hS']
  rfl

/-- **Utility guarantee for the known-covariance sampler (Remark 4.24)**: for an i.i.d. Gaussian
dataset $X \sim \mathcal{N}(\mu, \Sigma)^{\otimes n_1}$ with $\Sigma \succ 0$, $n_1 \ge 1$,
$k \ge 1$, and $\lambda_0 \ge 4 d + 8 \sqrt{d \log(3 n_1 / \alpha)} + 8 \log(3 n_1 / \alpha)$,
`knownCovSampler S_cov lam0 k M ε δ` is within TV distance $\alpha$ of
$\mathcal{N}(\mu, \Sigma)$. -/
theorem knownCovSampler_uti_guarantee {n₁ d k M : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 ε δ α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hn₁ : 0 < n₁) (hk : 0 < k) (hS : S_cov.PosDef)
    (hlam0 : 4 * (d : ℝ) +
        8 * Real.sqrt ((d : ℝ) * Real.log (3 * (n₁ : ℝ) / α)) +
        8 * Real.log (3 * (n₁ : ℝ) / α) ≤ lam0) :
    dTV ((gaussianDatasetMeasure n₁ d μ S_cov).bind
          (knownCovSampler S_cov lam0 k M ε δ))
        ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  have _ : IsProbabilityMeasure (gaussianDatasetMeasure n₁ d μ S_cov) := by
    rw [gaussianDatasetMeasure_def]; infer_instance
  have hn_pos : 0 < n₁ + 2 * 0 := by omega
  have hlam0_nn : 0 ≤ lam0 := by
    have h3n : 1 ≤ 3 * (n₁ : ℝ) / α := by
      rw [one_le_div hα0]; have : (1 : ℝ) ≤ (n₁ : ℝ) := Nat.one_le_cast.mpr hn₁; linarith
    have := Real.log_nonneg h3n
    have := Real.sqrt_nonneg ((d : ℝ) * Real.log (3 * (n₁ : ℝ) / α))
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have h1n₁ : 0 ≤ 1 - 1 / (n₁ : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hn₁)]; exact Nat.one_le_cast.mpr hn₁
  have _ : ∀ X, IsProbabilityMeasure (knownCovSampler S_cov lam0 k M ε δ X) := fun X ↦ by
    have _ : ∀ R : Finset (Fin n₁),
        IsProbabilityMeasure (knownCovSamplerGivenRef S_cov lam0 k ε δ R X) := fun R ↦ by
      let M₁ : (Fin n₁ → EuclideanSpace ℝ (Fin d)) → Measure (Option Unit) := fun X' ↦
        bhsPTRGate 2 (ε / 3) (δ / 6) ((stableMean X' S_cov lam0 k R).2 : ℝ)
      let M₂ : (Fin n₁ → EuclideanSpace ℝ (Fin d)) → Unit → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun X' _ ↦ multivariateGaussian (weightedMean (stableMean X' S_cov lam0 k R).1 X')
          ((1 - 1 / (n₁ : ℝ)) • S_cov)
      have hM₂_prob : ∀ X' u, IsProbabilityMeasure (M₂ X' u) := fun _ _ ↦ inferInstance
      have hfun : composeWithHalting M₁ M₂ = knownCovSamplerGivenRef S_cov lam0 k ε δ R := by
        ext X' S; rfl
      rw [← hfun]
      exact @isProbabilityMeasure_composeWithHalting _ _ _ _ _ n₁
        M₁ (fun _ ↦ isProbabilityMeasure_bhsPTRGate _ _ _ _) M₂ hM₂_prob
        (fun X' _ _ ↦ by
          change Measurable (fun _ : Unit ↦ M₂ X' () _)
          exact measurable_const) X
    have _ := isProbabilityMeasure_uniformRefSetMeasure n₁ M
    refine ⟨?_⟩
    rw [knownCovSampler_def,
      Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
    simp
  have _ : ∀ X : Fin n₁ → EuclideanSpace ℝ (Fin d),
      IsProbabilityMeasure (idealKnownCovRelease (n₁ := n₁) (d := d) S_cov X) := fun X ↦
    (Measure.isProbabilityMeasure_map_iff measurable_option_some_kc.aemeasurable).mpr
      inferInstance
  rw [← bind_gaussianDatasetMeasure_idealKnownCovRelease hn₁ hS.posSemidef]
  have hK1 := measurable_knownCovSampler (n₁ := n₁) (d := d) S_cov lam0 k M ε δ
  have hK2 := measurable_idealKnownCovRelease (n₁ := n₁) (d := d) S_cov
  set P := gaussianDatasetMeasure n₁ d μ S_cov
  set E₁ : Set (Fin n₁ → EuclideanSpace ℝ (Fin d)) :=
    {X | utilityEventE1 (n₁ := n₁) (n₂ := 0) μ S_cov lam0 X}
  have hE₁_meas : MeasurableSet E₁ := by
    rw [show E₁ = ⋂ i : Fin n₁,
        {X | mahalanobisNormSq S_cov (meanSlice (n₁ := n₁) (m := 0) X i - μ) ≤ lam0 / 4} by
      ext X; simp [E₁, utilityEventE1_def]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (by simp only [mahalanobisNormSq_def, meanSlice_apply]; fun_prop) measurable_const
  have hdtv : dTV (P.bind (knownCovSampler S_cov lam0 k M ε δ))
      (P.bind (idealKnownCovRelease S_cov)) ≤ P.real E₁ᶜ := by
    have _ : IsProbabilityMeasure (P.bind (knownCovSampler S_cov lam0 k M ε δ)) :=
      ⟨by rw [Measure.bind_apply MeasurableSet.univ hK1.aemeasurable]; simp⟩
    have _ : IsProbabilityMeasure (P.bind (idealKnownCovRelease S_cov)) :=
      ⟨by rw [Measure.bind_apply MeasurableSet.univ hK2.aemeasurable]; simp⟩
    rw [dTV_le_iff measureReal_nonneg]; intro S hS_m
    have hle_enn : (P.bind (knownCovSampler S_cov lam0 k M ε δ)) S ≤
        (P.bind (idealKnownCovRelease S_cov)) S + P E₁ᶜ := by
      rw [Measure.bind_apply hS_m hK1.aemeasurable, Measure.bind_apply hS_m hK2.aemeasurable]
      have hpt : ∀ X, knownCovSampler S_cov lam0 k M ε δ X S ≤
          idealKnownCovRelease S_cov X S + E₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) X := fun X ↦ by
        by_cases hx : X ∈ E₁
        · rw [knownCovSampler_eq_ideal_of_E1 hk hn₁ hlam0_nn hx]; exact le_self_add
        · have hxc : X ∈ E₁ᶜ := hx; rw [Set.indicator_of_mem hxc]
          exact (prob_le_one (μ := knownCovSampler S_cov lam0 k M ε δ X)).trans le_add_self
      calc ∫⁻ X, knownCovSampler S_cov lam0 k M ε δ X S ∂P
        _ ≤ ∫⁻ X, (idealKnownCovRelease S_cov X S +
            E₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) X) ∂P := lintegral_mono hpt
        _ = ∫⁻ X, idealKnownCovRelease S_cov X S ∂P +
            ∫⁻ X, E₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) X ∂P :=
          lintegral_add_right _ (measurable_const.indicator hE₁_meas.compl)
        _ = _ := by rw [lintegral_indicator_const hE₁_meas.compl, one_mul]
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle_enn
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htoReal
    simp only [Measure.real_def] at htoReal ⊢; linarith
  have hprob := prob_utilityEventE1_ge (n₁ := n₁) (n₂ := 0) (μ := μ) hα0 hα1 hS hn_pos
    (by simpa using hlam0)
  have hcompl_le : P.real E₁ᶜ ≤ α := by
    rw [measureReal_compl hE₁_meas, probReal_univ]
    have : 1 - α / 3 ≤ P.real E₁ := hprob
    linarith
  exact hdtv.trans hcompl_le

/-- Explicit absolute threshold multiplier $C_{\lambda,\mathrm{known}} = 625$ for $\lambda_0$
in the known-covariance main theorem (`known_cov_main_thm`). -/
@[expose] def C_lam_known : ℝ := 625

/-- Unfolding identity for `C_lam_known`. -/
theorem C_lam_known_def : C_lam_known = 625 := rfl

/-- Strict positivity of `C_lam_known`. -/
theorem C_lam_known_pos : 0 < C_lam_known := by rw [C_lam_known_def]; norm_num

/-- Outlier threshold $\lambda_0^{\mathrm{known}}(d, \alpha, \varepsilon, \delta) =
C_{\lambda,\mathrm{known}} \left(d + \log\frac{\log(1/\delta)}{\alpha \varepsilon}\right)$
used in Remark 4.24 (`known_cov_main_thm`). -/
@[expose] def knownCovLam0 (d : ℕ) (α ε δ : ℝ) : ℝ :=
  C_lam_known * ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))

/-- Unfolding identity for `knownCovLam0`. -/
theorem knownCovLam0_def (d : ℕ) (α ε δ : ℝ) :
    knownCovLam0 d α ε δ =
      C_lam_known * ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε))) := rfl

/-- Sample count $n_1^{\mathrm{known}} =
\lceil C_{1,\mathrm{known}} \sqrt{\lambda_0^{\mathrm{known}}}
\log(1/\delta) / \varepsilon \rceil$ in Remark 4.24 (`known_cov_main_thm`). -/
@[expose] def knownCovN1 (d : ℕ) (α ε δ : ℝ) : ℕ :=
  Nat.ceil (C₁_knownCov * (Real.sqrt (knownCovLam0 d α ε δ) * Real.log (1 / δ) / ε))

/-- Unfolding identity for `knownCovN1`. -/
theorem knownCovN1_def (d : ℕ) (α ε δ : ℝ) :
    knownCovN1 d α ε δ =
      Nat.ceil (C₁_knownCov * (Real.sqrt (knownCovLam0 d α ε δ) * Real.log (1 / δ) / ε)) := rfl

/-- Reference-set cardinality $M^{\mathrm{known}} = \mathrm{refSetSizeM}(n_1^{\mathrm{known}},
k, \delta)$ in Remark 4.24 (`known_cov_main_thm`). -/
@[expose] def knownCovM (d : ℕ) (α ε δ : ℝ) : ℕ :=
  refSetSizeM (knownCovN1 d α ε δ) (ptrDiscretizationK ε δ) δ

/-- Unfolding identity for `knownCovM`. -/
theorem knownCovM_def (d : ℕ) (α ε δ : ℝ) :
    knownCovM d α ε δ = refSetSizeM (knownCovN1 d α ε δ) (ptrDiscretizationK ε δ) δ := rfl

/-- Explicit universal sample-complexity constant
$C_{\mathrm{known}} = 2 C_{1,\mathrm{known}} \sqrt{C_{\lambda,\mathrm{known}}} = 400000$ in
Remark 4.24 (`known_cov_main_thm`). -/
@[expose] def C_knownCov_sample : ℝ := 2 * C₁_knownCov * Real.sqrt C_lam_known

/-- Unfolding identity for `C_knownCov_sample`. -/
theorem C_knownCov_sample_def :
    C_knownCov_sample = 2 * C₁_knownCov * Real.sqrt C_lam_known := rfl

/-- Strict positivity of `C_knownCov_sample`. -/
theorem C_knownCov_sample_pos : 0 < C_knownCov_sample := by
  rw [C_knownCov_sample_def]; exact mul_pos (mul_pos two_pos C₁_knownCov_pos)
    (Real.sqrt_pos.mpr C_lam_known_pos)

private lemma knownCov_params_bounds {α ε δ : ℝ} {d : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    let lam0 := knownCovLam0 d α ε δ
    let n₁ := knownCovN1 d α ε δ
    let k := ptrDiscretizationK ε δ
    0 < n₁ ∧ 0 < k ∧ (d : ℝ) ≤ lam0 ∧
      C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ) ∧
      4 * (d : ℝ) +
          8 * Real.sqrt ((d : ℝ) * Real.log (3 * (n₁ : ℝ) / α)) +
          8 * Real.log (3 * (n₁ : ℝ) / α) ≤ lam0 ∧
      (n₁ : ℝ) ≤
        C_knownCov_sample * ((Real.log (1 / δ) / ε) *
          Real.sqrt ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) := by
  intro lam0 n₁ k
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  set T : ℝ := Real.log (1 / δ) / ε
  have hT2 : 2 ≤ T := (le_div_iff₀ hε0).mpr (by nlinarith)
  have hT_α : 2 ≤ T / α := (le_div_iff₀ hα0).mpr (by nlinarith)
  have hlog_Tα_gt : 2 / 3 ≤ Real.log (T / α) := by
    have h1 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log zero_lt_two hT_α)
  set B : ℝ := (d : ℝ) + Real.log (T / α)
  have hB_eq : B = (d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)) := by
    dsimp [B, T]; rw [div_div, mul_comm ε α]
  have hB_lb : 2 / 3 ≤ B := by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
  have hd_B : (d : ℝ) ≤ B := by linarith
  have hlam0_eq : lam0 = C_lam_known * B := by dsimp [lam0]; rw [knownCovLam0_def, ← hB_eq]
  have hlam0_ge : 400 ≤ lam0 := by rw [hlam0_eq, C_lam_known_def]; linarith
  have hlam1 : 1 ≤ lam0 := by linarith
  have hd_lam : (d : ℝ) ≤ lam0 := by rw [hlam0_eq, C_lam_known_def]; linarith
  have hn₁_priv : C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) ≤ (n₁ : ℝ) := by
    dsimp [n₁]; rw [knownCovN1_def]; exact Nat.le_ceil _
  have hsqrt_lam0 : Real.sqrt lam0 = Real.sqrt C_lam_known * Real.sqrt B := by
    rw [hlam0_eq, Real.sqrt_mul C_lam_known_pos.le]
  have hn₁_ge1 : 1 ≤ C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) := by
    have hsqrt1 : 1 ≤ Real.sqrt lam0 := Real.one_le_sqrt.mpr hlam1
    rw [mul_div_assoc]; change 1 ≤ C₁_knownCov * (Real.sqrt lam0 * T)
    have : 1 ≤ Real.sqrt lam0 * T := by nlinarith
    nlinarith [one_le_C₁_knownCov]
  have hn₁_pos : 0 < n₁ := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (hn₁_ge1.trans hn₁_priv))
  have hk_pos : 0 < k := by dsimp [k]; rw [ptrDiscretizationK_def]; omega
  have hn₁_ub : (n₁ : ℝ) ≤ C_knownCov_sample * (T * Real.sqrt B) := by
    have hc : (n₁ : ℝ) < C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) + 1 := by
      dsimp [n₁]; rw [knownCovN1_def]; exact Nat.ceil_lt_add_one (by linarith)
    have heq : C₁_knownCov * (Real.sqrt lam0 * Real.log (1 / δ) / ε) =
        C₁_knownCov * Real.sqrt C_lam_known * (T * Real.sqrt B) := by
      rw [hsqrt_lam0]; dsimp [T]; ring
    rw [C_knownCov_sample_def]; linarith
  have hlam_uti : 4 * (d : ℝ) +
      8 * Real.sqrt ((d : ℝ) * Real.log (3 * (n₁ : ℝ) / α)) +
      8 * Real.log (3 * (n₁ : ℝ) / α) ≤ lam0 := by
    have hsqrtB_le : Real.sqrt B ≤ 2 * B := by
      have hsq_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
      nlinarith [sq_nonneg (Real.sqrt B - 1), Real.sq_sqrt (by linarith : 0 ≤ B)]
    have hC_eq : C_knownCov_sample = 400000 := by
      rw [C_knownCov_sample_def, C₁_knownCov_def, C_lam_known_def]
      rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have h6C_ub : 6 * C_knownCov_sample = 2400000 := by rw [hC_eq]; norm_num
    have hpow2 : (2400000 : ℝ) < (2 : ℝ) ^ 22 := by norm_num
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    have hexp22 : (2 : ℝ) ^ 22 < Real.exp 22 := by
      rw [show (22 : ℝ) = (22 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ h2_lt_e zero_le_two (by norm_num)
    have hlog_6C : Real.log (6 * C_knownCov_sample) ≤ 22 :=
      (Real.log_lt_log (by linarith [C_knownCov_sample_pos])
        ((h6C_ub ▸ hpow2).trans hexp22)).le.trans_eq (Real.log_exp 22)
    have h3n_le : 3 * (n₁ : ℝ) / α ≤ (6 * C_knownCov_sample) * B * (T / α) := by
      rw [div_le_iff₀ hα0]
      have hstep : 3 * (n₁ : ℝ) ≤ (3 * C_knownCov_sample) * (T * Real.sqrt B) := by linarith
      have hmul : (3 * C_knownCov_sample) * (T * Real.sqrt B) ≤
          (3 * C_knownCov_sample) * (T * (2 * B)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrtB_le (by linarith)) (by positivity)
      have heq : (6 * C_knownCov_sample) * B * (T / α) * α =
          (3 * C_knownCov_sample) * (T * (2 * B)) := by
        field_simp [hα0.ne']; ring
      linarith
    have hn₁_ge1r : (1 : ℝ) ≤ (n₁ : ℝ) := Nat.one_le_cast.mpr hn₁_pos
    set L : ℝ := Real.log (3 * (n₁ : ℝ) / α)
    have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hα0).mpr (by linarith))
    have hlogB : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hL_le : L ≤ 35 * B := by
      calc L
        _ ≤ Real.log ((6 * C_knownCov_sample) * B * (T / α)) :=
          Real.log_le_log (by positivity) h3n_le
        _ = Real.log (6 * C_knownCov_sample * B) + Real.log (T / α) := by
          rw [Real.log_mul (mul_pos (by linarith [C_knownCov_sample_pos]) (by linarith)).ne'
            (by positivity)]
        _ = Real.log (6 * C_knownCov_sample) + Real.log B + Real.log (T / α) := by
          rw [Real.log_mul (by linarith [C_knownCov_sample_pos]) (by linarith)]
        _ ≤ 22 + B + (B - (d : ℝ)) := by dsimp [B]; linarith
        _ ≤ 35 * B := by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
    have hamgm : 2 * Real.sqrt ((d : ℝ) * L) ≤ (d : ℝ) + L := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      rw [Real.sqrt_mul hd_nn]
      have h1 : 0 ≤ (Real.sqrt (d : ℝ) - Real.sqrt L) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_nn
      have h3 : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_nn
      nlinarith only [h1, h2, h3]
    rw [hlam0_eq, C_lam_known_def]
    linarith only [hd_B, hL_le, hamgm]
  exact ⟨hn₁_pos, hk_pos, hd_lam, hn₁_priv, hlam_uti,
    by simpa [B, T, div_div, mul_comm ε α] using hn₁_ub⟩

/-- **Known-Covariance Main Sample-Complexity Theorem (Remark 4.24)**:
for any $\Sigma \succ 0$ known in advance and any $\alpha \in (0, 1]$, $\varepsilon \in (0, 1]$,
$\delta \in (0, \varepsilon / 10]$, and dimension $d \in \mathbb{N}$, `knownCovSampler` uses
$n_1 \le C_{\mathrm{known}} \frac{\log(1/\delta)}{\varepsilon} \sqrt{d +
\log\frac{\log(1/\delta)}{\alpha \varepsilon}}$ samples, is $(\varepsilon, \delta)$-DP, and
achieves TV distance at most $\alpha$ to $\mathcal{N}(\mu, \Sigma)$ for every $\mu$. -/
theorem known_cov_main_thm {d : ℕ} {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosDef)
    {α ε δ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    let lam0 := knownCovLam0 d α ε δ
    let n₁ := knownCovN1 d α ε δ
    let k := ptrDiscretizationK ε δ
    let M := knownCovM d α ε δ
    0 < n₁ ∧
      (n₁ : ℝ) ≤
        C_knownCov_sample * ((Real.log (1 / δ) / ε) *
          Real.sqrt ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) ∧
      IsDifferentiallyPrivate (knownCovSampler (n₁ := n₁) (d := d) S_cov lam0 k M ε δ) ε δ ∧
      ∀ (μ : EuclideanSpace ℝ (Fin d)),
        dTV ((gaussianDatasetMeasure n₁ d μ S_cov).bind
              (knownCovSampler (n₁ := n₁) (d := d) S_cov lam0 k M ε δ))
            ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  intro lam0 n₁ k M
  obtain ⟨hn₁_pos, hk_pos, hd_lam, hn₁_priv, hlam_uti, hn₁_ub⟩ :=
    knownCov_params_bounds hα0 hα1 hε0 hε1 hδ0 hδε
  refine ⟨hn₁_pos, hn₁_ub, ?_, ?_⟩
  · simpa only [k, M, knownCovM_def] using
      knownCovSampler_priv_guarantee hS hε0 hε1 hδ0 hδε hd_lam hn₁_priv
  · intro μ
    exact knownCovSampler_uti_guarantee hα0 hα1 hn₁_pos hk_pos hS hlam_uti

/-- **Standard-Covariance ($\Sigma = I_d$) Specialization of Remark 4.24**: when $\Sigma = I_d$,
`knownCovSampler (1 : Matrix (Fin d) (Fin d) ℝ)`
satisfies $(\varepsilon, \delta)$-DP and TV accuracy $\alpha$ using
$O\!\left(\frac{\log(1/\delta)}{\varepsilon} \sqrt{d +
\log\frac{\log(1/\delta)}{\alpha \varepsilon}}\right)$ samples. -/
theorem known_cov_identity_main_thm {d : ℕ} {α ε δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    let lam0 := knownCovLam0 d α ε δ
    let n₁ := knownCovN1 d α ε δ
    let k := ptrDiscretizationK ε δ
    let M := knownCovM d α ε δ
    0 < n₁ ∧
      (n₁ : ℝ) ≤
        C_knownCov_sample * ((Real.log (1 / δ) / ε) *
          Real.sqrt ((d : ℝ) + Real.log (Real.log (1 / δ) / (α * ε)))) ∧
      IsDifferentiallyPrivate
        (knownCovSampler (n₁ := n₁) (d := d) (1 : Matrix (Fin d) (Fin d) ℝ) lam0 k M ε δ)
        ε δ ∧
      ∀ (μ : EuclideanSpace ℝ (Fin d)),
        dTV ((gaussianDatasetMeasure n₁ d μ (1 : Matrix (Fin d) (Fin d) ℝ)).bind
              (knownCovSampler (n₁ := n₁) (d := d) (1 : Matrix (Fin d) (Fin d) ℝ)
                lam0 k M ε δ))
            ((multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)).map Option.some) ≤ α :=
  known_cov_main_thm Matrix.PosDef.one hα0 hα1 hε0 hε1 hδ0 hδε

end KnownCovUtilityAndMain
end Papers.arxiv_2503_01766
end
