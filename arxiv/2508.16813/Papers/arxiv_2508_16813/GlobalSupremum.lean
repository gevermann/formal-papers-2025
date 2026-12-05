module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingrong Huang, Stephen Lester, Igor
   Wigman, Nadav Yesha, "On the supremum of random cusp forms", arXiv:2508.16813v1,
   https://arxiv.org/abs/2508.16813v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16813.BergmanCusp
public import Papers.arxiv_2508_16813.LpConcentration
public import Papers.arxiv_2508_16813.Perturbation
public import Papers.arxiv_2508_16813.Errata

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Global Supremum Bounds, Gaussian–Spherical Coupling, and Optimality for Random Cusp Forms

Unconditional global $L^p$ asymptotics (`exactGammaFactor` and `sourceGammaFactor`),
Gaussian–spherical law coupling, global expected supremum lower and upper bounds, exponential
concentration around the median, upper-tail probability decay, Sarnak's global optimality lower
bound, and elliptic-point vanishing at $i$ for random level-one weight-$k$ cusp forms.

## Main declarations

* `Papers.arxiv_2508_16813.covarDiag_le_mul_sqrt`,
  `Papers.arxiv_2508_16813.lpNormOn_sqrt_covarDiag_fd_le`,
  `Papers.arxiv_2508_16813.thm_expectation_lpNorm_global`,
  `Papers.arxiv_2508_16813.thm_expectation_lpNorm_global_sourceGamma`,
  `Papers.arxiv_2508_16813.thm_global_sup_concentration`: global covariance bounds, expected
  $L^p$ asymptotics, and global supremum concentration around the median.
* `Papers.arxiv_2508_16813.map_gaussianNormalizedCuspForm_eq`,
  `Papers.arxiv_2508_16813.map_gaussianNormalizedCuspForm_eval_eq`,
  `Papers.arxiv_2508_16813.thm_global_sup_expectation_lower`: Gaussian–spherical law coupling and
  global expected supremum lower bound.
* `Papers.arxiv_2508_16813.norm_normalizedRandomCuspForm_le_exp_of_im_ge`,
  `Papers.arxiv_2508_16813.expectation_lpNormOn_fd_le`,
  `Papers.arxiv_2508_16813.thm_global_sup_expectation_upper`,
  `Papers.arxiv_2508_16813.thm_sup_bnd_glob`,
  `Papers.arxiv_2508_16813.cor_exp_decay_prob_glob`: high-cusp decay, global expected supremum
  upper bound, combined global supremum theorem, and upper-tail decay corollary.
* `Papers.arxiv_2508_16813.exists_cuspForm_supNormOn_univ_ge`,
  `Papers.arxiv_2508_16813.modularForm_apply_I_eq_zero_of_mod_four`,
  `Papers.arxiv_2508_16813.cuspForm_apply_I_eq_zero_of_mod_four`,
  `Papers.arxiv_2508_16813.covarKernel_I_eq_zero_of_mod_four`,
  `Papers.arxiv_2508_16813.not_prop_nearthecusp_iii_high_without_threshold`: Sarnak's global
  optimality bound, elliptic-point vanishing at $i$, and threshold witness at $k = 26$.

## Source correspondence

Formalizes `\label{thm:sup bnd glob}`, `\label{eq:G_{k}=zeta gk}`,
`\label{thm:expectationlpnorm}` (ii), Sarnak's
global optimality bound, and elliptic-point vanishing at $i$ from
`random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`).

## Formalization Notes

At $k = 26$, $z = i \in \mathcal{D}$, every cusp form vanishes (`26 % 4 = 2`) while $z$ satisfies
the window and $n = 2$ harmonic inequalities of `\label{prop:nearthecusp}` (iii), confirming the
necessity of the large-weight threshold `k₀ ≤ k` in `prop_nearthecusp_iii_high`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_16813

open Complex Filter MeasureTheory Metric Module ProbabilityTheory Set
open UpperHalfPlane hiding I
open TauCeti.Probability
open scoped ComplexConjugate ENNReal MatrixGroups ModularForm Real Topology

/-! ### 1. Unconditional Global $L^p$ Asymptotics and Supremum Concentration -/

section GlobalLpAndConcentration

/-- Global uniform upper bound $r_{k,\mathrm{diag}}(z) \ll \sqrt{k}$ across all even weights
$k \ge 12$ ($k \ne 14$), Petersson-orthonormal bases $B$, and $z \in \mathbb{H}$. -/
theorem covarDiag_le_mul_sqrt :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ z : ℍ, covarDiag k B z ≤ C * Real.sqrt k := by
  obtain ⟨C₀, _, hberg⟩ := normBergmanKernel_diag_le_mul_sqrt
  refine ⟨2 * C₀, by positivity, fun {k} hk hk12 hk14 {B} hB z ↦ ?_⟩
  have hk4 : 4 ≤ k := by omega
  have hN_pos : 0 < (dimCuspForm k : ℝ) :=
    Nat.cast_pos.mpr ((dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩)
  have hrat_le : ((k : ℝ) - 1) / (8 * Real.pi * (dimCuspForm k : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul (by linarith [Real.pi_gt_three] : (24 : ℝ) ≤ 8 * Real.pi)
      (div_26_le_dimCuspForm hk hk12 hk14) (by positivity) (by positivity)]
  rw [covarDiag_eq_normBergmanKernel hk4 hB z]
  simpa only [mul_assoc] using mul_le_mul hrat_le (hberg hk4 z)
    (PaperLib.CuspForm.normBergmanKernel_diag_nonneg hk4 z) zero_le_two

/-- Global $L^p$ upper bound $\|\sqrt{r_{k,\mathrm{diag}}}\|_{p,\mathcal{D}} \ll
k^{1/4 - 1/(2p)}$ for $p \ge 2$ on `ModularGroup.fd`. -/
theorem lpNormOn_sqrt_covarDiag_fd_le :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      lpNormOn p ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) ≤
        C * (k : ℝ) ^ (1 / 4 - 1 / (2 * p)) := by
  obtain ⟨C₁, hC₁_pos, hcov⟩ := covarDiag_le_mul_sqrt
  let C₀ : ℝ := max (Real.sqrt C₁) 1
  refine ⟨C₀, by positivity, fun {k} hk hk12 hk14 {B} hB {p} hp ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hl2 := (lpAsymp_unrepaired_gamma_ne_at_two hk hk12 hk14 hB).2.1
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [hl2, show (1 : ℝ) / 4 - 1 / (2 * 2) = 0 by norm_num, Real.rpow_zero, mul_one]
    exact le_max_right _ _
  · have hp0 : 0 < p := by linarith
    set M : ℝ := C₀ * (k : ℝ) ^ (1 / 4 : ℝ)
    have hpt_sqrt (z : ℍ) : Real.sqrt (covarDiag k B z) ≤ M := by
      have h2 : Real.sqrt (C₁ * Real.sqrt k) = Real.sqrt C₁ * (k : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_mul hC₁_pos.le, Real.sqrt_eq_rpow (Real.sqrt k), Real.sqrt_eq_rpow (k : ℝ),
          ← Real.rpow_mul hk_pos.le]; norm_num
      exact ((Real.sqrt_le_sqrt (hcov hk hk12 hk14 hB z)).trans_eq h2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_pos.le _))
    have hcongr (q : ℝ) : (∫ z in ModularGroup.fd,
        ‖(Real.sqrt (covarDiag k B z) : ℂ)‖ ^ q ∂(volume : Measure ℍ)) =
        ∫ z in ModularGroup.fd, Real.sqrt (covarDiag k B z) ^ q ∂(volume : Measure ℍ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
    have hint_2 : ∫ z in ModularGroup.fd,
        Real.sqrt (covarDiag k B z) ^ (2 : ℝ) ∂(volume : Measure ℍ) = 1 := by
      rw [lpNormOn_def, hcongr 2] at hl2
      have hnn := setIntegral_nonneg_of_ae_restrict (μ := (volume : Measure ℍ))
        (s := ModularGroup.fd)
        (Filter.Eventually.of_forall fun z ↦
          Real.rpow_nonneg (Real.sqrt_nonneg (covarDiag k B z)) 2)
      have hsq := congrArg (fun x : ℝ ↦ x ^ (2 : ℝ)) hl2
      rwa [← Real.rpow_mul hnn, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
        Real.one_rpow] at hsq
    have hpt_p (z : ℍ) : Real.sqrt (covarDiag k B z) ^ p ≤
        M ^ (p - 2) * Real.sqrt (covarDiag k B z) ^ (2 : ℝ) := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (covarDiag k B z)) with h0 | hs_pos
      · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow two_ne_zero, mul_zero]
      · conv_lhs => rw [show p = (p - 2) + 2 by ring, Real.rpow_add hs_pos]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs_pos.le (hpt_sqrt z) (by linarith))
          (Real.rpow_nonneg hs_pos.le _)
    have hint_p_le : ∫ z in ModularGroup.fd,
        ‖(Real.sqrt (covarDiag k B z) : ℂ)‖ ^ p ∂(volume : Measure ℍ) ≤ M ^ (p - 2) := by
      rw [hcongr p, ← mul_one (M ^ (p - 2)), ← hint_2, ← integral_const_mul]
      exact setIntegral_mono_on
        (integrableOn_sqrt_covarDiag_rpow_of_subset_fd k B hp0.le Subset.rfl)
        ((integrableOn_sqrt_covarDiag_rpow_of_subset_fd k B zero_le_two Subset.rfl).const_mul _)
        ModularGroup.isClosed_fd.measurableSet fun z _ ↦ hpt_p z
    have hnn_p := setIntegral_nonneg_of_ae_restrict (μ := (volume : Measure ℍ))
      (s := ModularGroup.fd)
      (Filter.Eventually.of_forall fun z ↦
        Real.rpow_nonneg (norm_nonneg (Real.sqrt (covarDiag k B z) : ℂ)) p)
    have hrpow := Real.rpow_le_rpow hnn_p hint_p_le (one_div_nonneg.mpr hp0.le)
    rw [← lpNormOn_def, ← Real.rpow_mul (by positivity : 0 ≤ M),
      show (p - 2) * (1 / p) = 1 - 2 / p by field_simp [hp0.ne']] at hrpow
    refine hrpow.trans ?_
    have hC₀_ge1 : (1 : ℝ) ≤ C₀ := le_max_right _ _
    have hC₀_pow : C₀ ^ (1 - 2 / p) ≤ C₀ :=
      (Real.rpow_le_rpow_of_exponent_le hC₀_ge1
        (sub_le_self (1 : ℝ) (div_nonneg zero_le_two hp0.le))).trans_eq (Real.rpow_one C₀)
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le,
      show (1 / 4 : ℝ) * (1 - 2 / p) = 1 / 4 - 1 / (2 * p) by ring]
    exact mul_le_mul_of_nonneg_right hC₀_pow (Real.rpow_nonneg hk_pos.le _)

/-- Unconditional global expected $L^p$ norm asymptotic on `ModularGroup.fd` with the exact
complex-sphere moment factor `exactGammaFactor`. -/
theorem thm_expectation_lpNorm_global :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      |(∫ u, lpNormOn p ModularGroup.fd (normalizedRandomCuspForm k B u)
            ∂sphereProb (dimCuspForm k)) -
          lpNormOn p ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
            exactGammaFactor (dimCuspForm k) p| ≤
        C * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * Real.sqrt p := by
  obtain ⟨C_S, hC_S, hSteiner⟩ := supNormOn_fd_normalizedCuspForm_le_mul_rpow
  obtain ⟨C, hC_pos, hglob⟩ := thm_expectation_lpNorm_global_of_sup_bound hC_S
  refine ⟨C, hC_pos, fun {k} hk hk12 hk14 {B} hB {p} hp ↦ ?_⟩
  rw [exactGammaFactor_apply, ← mul_assoc]
  exact hglob hk hk12 hk14 (hSteiner (by omega)) hB hp

/-- Unconditional global expected $L^p$ norm asymptotic on `ModularGroup.fd` with the half-integer
Gamma factor `sourceGammaFactor`. -/
theorem thm_expectation_lpNorm_global_sourceGamma :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      |(∫ u, lpNormOn p ModularGroup.fd (normalizedRandomCuspForm k B u)
            ∂sphereProb (dimCuspForm k)) -
          lpNormOn p ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
            sourceGammaFactor (dimCuspForm k) p| ≤
        C * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * Real.sqrt p := by
  obtain ⟨C₁, hC₁_pos, hexact⟩ := thm_expectation_lpNorm_global
  obtain ⟨C₂, hC₂_pos, hcov⟩ := lpNormOn_sqrt_covarDiag_fd_le
  refine ⟨C₁ + 18 * C₂, by positivity, fun {k} hk hk12 hk14 {B} hB {p} hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  set E : ℝ := ∫ u, lpNormOn p ModularGroup.fd (normalizedRandomCuspForm k B u)
    ∂sphereProb (dimCuspForm k)
  set L : ℝ := lpNormOn p ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ))
  have htri : |E - L * sourceGammaFactor (dimCuspForm k) p| ≤
      |E - L * exactGammaFactor (dimCuspForm k) p| +
        L * |sourceGammaFactor (dimCuspForm k) p - exactGammaFactor (dimCuspForm k) p| := by
    rw [show E - L * sourceGammaFactor (dimCuspForm k) p =
        (E - L * exactGammaFactor (dimCuspForm k) p) -
          L * (sourceGammaFactor (dimCuspForm k) p - exactGammaFactor (dimCuspForm k) p) by ring]
    exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg (lpNormOn_nonneg _ _ _)])
  have hexp_le : -1 / 4 - 1 / (2 * p) ≤ 1 / 4 - 3 / (2 * p) := by
    linarith [(one_div_le_one_div hp0 zero_lt_two).mpr hp,
      show (1 / 4 - 3 / (2 * p)) - (-1 / 4 - 1 / (2 * p)) = 1 / 2 - 1 / p by ring]
  have hk_pow : (k : ℝ) ^ (1 / 4 - 1 / (2 * p)) / Real.sqrt k ≤
      (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hk_pos,
      show 1 / 4 - 1 / (2 * p) - 1 / 2 = -1 / 4 - 1 / (2 * p) by ring]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hexp_le
  have hsqrt_p : 1 ≤ Real.sqrt p := by rw [Real.le_sqrt zero_le_one hp0.le]; linarith
  have hprod : L * |sourceGammaFactor (dimCuspForm k) p - exactGammaFactor (dimCuspForm k) p| ≤
      18 * C₂ * ((k : ℝ) ^ (1 / 4 - 1 / (2 * p)) / Real.sqrt k) :=
    (mul_le_mul (hcov hk hk12 hk14 hB hp)
      (abs_sourceGammaFactor_sub_exactGammaFactor_dimCuspForm_le hk hk12 hk14 hp)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hrem : 18 * C₂ * ((k : ℝ) ^ (1 / 4 - 1 / (2 * p)) / Real.sqrt k) ≤
      18 * C₂ * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * Real.sqrt p := by
    calc 18 * C₂ * ((k : ℝ) ^ (1 / 4 - 1 / (2 * p)) / Real.sqrt k)
        ≤ 18 * C₂ * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hk_pow (by positivity)
      _ ≤ 18 * C₂ * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * Real.sqrt p :=
          mul_le_mul_of_nonneg_left hsqrt_p (by positivity)
  linarith [htri, hexact hk hk12 hk14 hB hp, hprod, hrem]

/-- Unconditional global supremum median–mean gap and sub-Gaussian tail concentration on
`ModularGroup.fd`. -/
theorem thm_global_sup_concentration :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {μ_g : ℝ},
        IsMedian (sphereProb (dimCuspForm k))
          (fun u ↦ supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)) μ_g →
      |μ_g - ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k)| ≤ C * (k : ℝ) ^ (1 / 4 : ℝ) ∧
        ∀ {r : ℝ}, 0 < r →
          (sphereProb (dimCuspForm k)).real
              {u | r < |supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u) - μ_g|} ≤
            2 * Real.exp (-c * r ^ 2 / (k : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C_S, hC_S, hSteiner⟩ := supNormOn_fd_normalizedCuspForm_le_mul_rpow
  obtain ⟨C, c, hC_pos, hc_pos, hconc⟩ := thm_global_sup_concentration_of_sup_bound hC_S
  refine ⟨C, c, hC_pos, hc_pos, fun {k} hk hk12 hk14 {B} hB {μ_g} hm ↦ ?_⟩
  obtain ⟨hgap, htail⟩ := hconc hk hk12 hk14 (hSteiner (by omega)) hB hm
  exact ⟨by rwa [abs_sub_comm], fun {r} hr ↦ by rw [← Real.sqrt_eq_rpow]; exact htail hr⟩

end GlobalLpAndConcentration

/-! ### 2. Gaussian–Spherical Law Coupling and Global Expected Supremum Lower Bound -/

section GaussianCouplingAndLowerBound

private lemma integrable_sphereProb_of_continuous {N : ℕ} (hN : 1 ≤ N)
    {g : SphereSample N → ℝ} (hg : Continuous g) : Integrable g (sphereProb N) := by
  have : IsProbabilityMeasure (sphereProb N) := isProbabilityMeasure_sphereProb hN
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_supNormOn_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (D' : Set ℍ) :
    (∫ u, supNormOn D' (normalizedRandomCuspForm k B₁ u) ∂sphereProb (dimCuspForm k)) =
      ∫ u, supNormOn D' (normalizedRandomCuspForm k B₂ u) ∂sphereProb (dimCuspForm k) := by
  have hm (B) := integral_map (μ := sphereProb (dimCuspForm k))
    (measurable_supNormOn_normalizedRandomCuspForm k B D').aemeasurable
    continuous_id.aestronglyMeasurable
  exact (hm B₁).symm.trans ((congrArg (fun ν ↦ ∫ x, x ∂ν)
    (supNormOn_law_indep_of_ONB hB₁ hB₂ D')).trans (hm B₂))

/-- Exact equality in law on `ℍ → ℂ` expressing `gaussianNormalizedCuspForm k B` as the product of
an independent radial factor `zetaNorm` and `normalizedRandomCuspForm k B`. -/
theorem map_gaussianNormalizedCuspForm_eq {k : ℕ} (hN : 1 ≤ dimCuspForm k)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    (gaussianMeasure (dimCuspForm k)).map (gaussianNormalizedCuspForm k B) =
      ((sphereProb (dimCuspForm k)).prod
        ((gaussianMeasure (dimCuspForm k)).map (zetaNorm (dimCuspForm k)))).map
        (fun p z ↦ (p.2 : ℂ) * normalizedRandomCuspForm k B p.1 z) := by
  let N := dimCuspForm k
  let E := EuclideanSpace ℝ (Fin N ⊕ Fin N)
  let e : SphereSample N := ⟨EuclideanSpace.single (Sum.inl ⟨0, hN⟩) 1, by simp⟩
  have : Nontrivial E := ⟨⟨e.1, 0, fun h ↦ by
    simpa [e] using congrArg (fun x : E ↦ x (Sum.inl ⟨0, hN⟩)) h⟩⟩
  let scale : ℝ → ℝ := (· / Real.sqrt (2 * (N : ℝ)))
  have hscale : Measurable scale := measurable_id.div_const _
  let Φ₀ : E → SphereSample N × ℝ := fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)
  have hΦ₀ : Measurable Φ₀ := (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
  let Φ : E → SphereSample N × ℝ := Prod.map id scale ∘ Φ₀
  let Ψ : SphereSample N × ℝ → (ℍ → ℂ) := fun p z ↦ (p.2 : ℂ) * normalizedRandomCuspForm k B p.1 z
  have hΨ : Measurable Ψ := Measurable.of_eval fun z ↦
    ((Complex.continuous_ofReal.comp continuous_snd).mul
      ((continuous_normalizedRandomCuspForm_fst k B z).comp continuous_fst)).measurable
  have hcomp : gaussianNormalizedCuspForm k B = Ψ ∘ Φ := by
    ext x z; dsimp only [Function.comp_apply, Ψ, Φ, Φ₀, Prod.map_apply, id_eq, scale]
    set u : SphereSample N := TauCeti.sphereDirection e x
    have hx : x = ‖x‖ • (u : E) := (TauCeti.norm_smul_sphereDirection (e := e) x).symm
    have hcoord (i : Fin N ⊕ Fin N) : x i = ‖x‖ * (u : E) i := by
      conv_lhs => rw [hx]; rw [PiLp.smul_apply, smul_eq_mul]
    rw [gaussianNormalizedCuspForm_apply, normalizedRandomCuspForm_apply]
    have hsum : (∑ j, ((x (Sum.inl j) : ℂ) + Complex.I * (x (Sum.inr j) : ℂ)) *
          normalizedCuspForm k (B j) z) =
        (‖x‖ : ℂ) * ∑ j, ProbabilityTheory.complexSphereSample u j *
          normalizedCuspForm k (B j) z := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoord (Sum.inl j), hcoord (Sum.inr j), ProbabilityTheory.complexSphereSample_apply]
      push_cast; ring
    rw [hsum, ← mul_assoc]; congr 1; push_cast; ring
  have hzeta_eq : zetaNorm N = scale ∘ (norm : E → ℝ) := by ext x; simp [zetaNorm_def, scale]
  have : IsProbabilityMeasure (chiMeasure (Module.finrank ℝ E) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
  have : IsProbabilityMeasure (sphereProb N) := isProbabilityMeasure_sphereProb hN
  rw [hcomp, ← Measure.map_map hΨ ((measurable_id.prodMap hscale).comp hΦ₀),
    ← Measure.map_map (measurable_id.prodMap hscale) hΦ₀,
    TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e,
    ← Measure.map_prod_map _ _ measurable_id hscale, Measure.map_id,
    ← TauCeti.Probability.stdGaussian_map_norm E, Measure.map_map hscale measurable_norm,
    ← hzeta_eq]

/-- Single-point equality in law between `gaussianNormalizedCuspForm k B · z` and the independent
product `(zetaNorm N) * (normalizedRandomCuspForm k B · z)`. -/
theorem map_gaussianNormalizedCuspForm_eval_eq {k : ℕ} (hN : 1 ≤ dimCuspForm k)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    (gaussianMeasure (dimCuspForm k)).map (fun x ↦ gaussianNormalizedCuspForm k B x z) =
      ((sphereProb (dimCuspForm k)).prod
        ((gaussianMeasure (dimCuspForm k)).map (zetaNorm (dimCuspForm k)))).map
        (fun p ↦ (p.2 : ℂ) * normalizedRandomCuspForm k B p.1 z) := by
  have heval : Measurable (fun f : ℍ → ℂ ↦ f z) := measurable_pi_apply z
  have hg : Measurable (gaussianNormalizedCuspForm k B) := Measurable.of_eval fun w ↦ by
    simp_rw [gaussianNormalizedCuspForm_apply]
    exact (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ (Sum.inl j))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 _ (Sum.inr j))))).mul continuous_const)).measurable
  have hΨ : Measurable (fun p : SphereSample (dimCuspForm k) × ℝ ↦
      fun w : ℍ ↦ (p.2 : ℂ) * normalizedRandomCuspForm k B p.1 w) :=
    Measurable.of_eval fun w ↦ ((Complex.continuous_ofReal.comp continuous_snd).mul
      ((continuous_normalizedRandomCuspForm_fst k B w).comp continuous_fst)).measurable
  have h1 := congrArg (Measure.map (fun f : ℍ → ℂ ↦ f z)) (map_gaussianNormalizedCuspForm_eq hN B)
  rwa [Measure.map_map heval hg, Measure.map_map heval hΨ] at h1

/-- Global expected supremum lower bound $\mathbb{E}[\mathcal{M}_k^g] \gg k^{1/4}$ across all even
weights $k \ge 12$ ($k \ne 14$) and Petersson-orthonormal bases $B$. -/
theorem thm_global_sup_expectation_lower :
    ∃ c₀ > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      c₀ * (k : ℝ) ^ (1 / 4 : ℝ) ≤
        ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k) := by
  obtain ⟨k₀, hk₀_12, c_var, hc_var_pos, hex_zk⟩ := exists_fd_covarKernel_ge_mul_sqrt
  let c_hi : ℝ := (Real.sqrt Real.pi / 2) * Real.sqrt c_var
  have hhi : ∀ {k : ℕ}, Even k → k₀ ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      c_hi * (k : ℝ) ^ (1 / 4 : ℝ) ≤
        ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k) := fun {k} hk hk_ge hk14 {B} hB ↦ by
    have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk₀_12.trans hk_ge, hk14⟩
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨z_k, hzk_fd, hzk_var⟩ := hex_zk hk hk_ge hk14 hB
    have hsqrt_var : Real.sqrt c_var * (k : ℝ) ^ (1 / 4 : ℝ) ≤
        Real.sqrt (covarKernel k B z_k z_k).re := by
      have h1 : Real.sqrt c_var * (k : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (c_var * Real.sqrt k) := by
        rw [Real.sqrt_mul hc_var_pos.le, Real.sqrt_eq_rpow (Real.sqrt k),
          Real.sqrt_eq_rpow (k : ℝ), ← Real.rpow_mul hk_pos.le]; norm_num
      exact h1.trans_le (Real.sqrt_le_sqrt hzk_var)
    have hpt_le := integral_mono
      (integrable_sphereProb_of_continuous hN
        (continuous_normalizedRandomCuspForm_fst k B z_k).norm)
      (integrable_sphereProb_of_continuous hN
        (continuous_supNormOn_normalizedRandomCuspForm k B ModularGroup.fd))
      fun u ↦ by
        rw [normalizedRandomCuspForm_def]; exact norm_normalizedCuspForm_le_supNormOn hzk_fd
    exact (show c_hi * (k : ℝ) ^ (1 / 4 : ℝ) =
        (Real.sqrt Real.pi / 2) * (Real.sqrt c_var * (k : ℝ) ^ (1 / 4 : ℝ)) by
          dsimp only [c_hi]; ring).trans_le
      ((mul_le_mul_of_nonneg_left hsqrt_var (by positivity)).trans
        ((sqrt_pi_div_two_mul_sqrt_covarKernel_le_integral_norm k B z_k).trans hpt_le))
  let S : Finset ℕ := (Finset.Icc 12 k₀).filter fun k ↦ Even k ∧ k ≠ 14
  have hS : S.Nonempty := ⟨12, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk₀_12⟩, ⟨6, rfl⟩, by omega⟩⟩
  let ratio (k : ℕ) : ℝ :=
    (∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k (peterssonBasis k) u)
      ∂sphereProb (dimCuspForm k)) / (k : ℝ) ^ (1 / 4 : ℝ)
  have hratio_pos : ∀ k ∈ S, 0 < ratio k := fun k hkS ↦ by
    obtain ⟨⟨hk12, _⟩, hk_ev, hk14⟩ := by
      simpa only [S, Finset.mem_filter, Finset.mem_Icc] using hkS
    have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk_ev).mpr ⟨hk12, hk14⟩
    have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_lower_bound_supNormOn_sphere (isCompact_fdTrunc 2)
      (volume_fdTrunc_pos le_rfl) hk_ev hk12 hk14 (peterssonBasis_isPeterssonONB k)
    have hint_ge : m ≤ ∫ u, supNormOn ModularGroup.fd
        (normalizedRandomCuspForm k (peterssonBasis k) u) ∂sphereProb (dimCuspForm k) := by
      rw [show m = ∫ _, m ∂sphereProb (dimCuspForm k) by
        rw [integral_const, probReal_univ, one_smul]]
      exact integral_mono (integrable_const m)
        (integrable_sphereProb_of_continuous hN
          (continuous_supNormOn_normalizedRandomCuspForm k (peterssonBasis k) ModularGroup.fd))
        fun u ↦ (hm_le u).trans (supNormOn_mono_normalizedCuspForm _ (fdTrunc_subset_fd 2))
    exact div_pos (hm_pos.trans_le hint_ge) (Real.rpow_pos_of_pos hk_pos _)
  refine ⟨min c_hi (S.inf' hS ratio),
    lt_min (by positivity) ((Finset.lt_inf'_iff hS).mpr hratio_pos),
    fun {k} hk hk12 hk14 {B} hB ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rcases le_or_gt k₀ k with hk_ge | hk_lt
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hk_pos.le _)).trans
      (hhi hk hk_ge hk14 hB)
  · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk12, hk_lt.le⟩, hk, hk14⟩
    rw [← integral_supNormOn_indep_of_ONB (peterssonBasis_isPeterssonONB k) hB ModularGroup.fd]
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (Finset.inf'_le ratio hkS))
      (Real.rpow_nonneg hk_pos.le _)).trans_eq
      (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk_pos _).ne')

end GaussianCouplingAndLowerBound

/-! ### 3. High-Cusp Decay, Global Upper Bound, Principal Theorem, and Tail Corollary -/

section GlobalUpperBoundAndMainTheorem

/-- Pointwise exponential decay $|h_k(z)| \ll e^{-k/75}$ on `SphereSample (dimCuspForm k)` for
$z \in \mathcal{D}$ with $\mathrm{Im}\, z \ge k$. -/
theorem norm_normalizedRandomCuspForm_le_exp_of_im_ge :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ (u : SphereSample (dimCuspForm k)) {z : ℍ}, z ∈ ModularGroup.fd → (k : ℝ) ≤ z.im →
      ‖normalizedRandomCuspForm k B u z‖ ≤ C * Real.exp (-(k : ℝ) / 75) := by
  obtain ⟨C₂, hC₂_pos, hcusp⟩ := prop_nearthecusp_ii
  refine ⟨Real.sqrt (232 * C₂), by positivity, fun {k} hk hk12 hk14 {B} hB u {z} hz hy_ge ↦ ?_⟩
  have hN_pos : (0 : ℝ) < dimCuspForm k :=
    Nat.cast_pos.mpr ((dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hcs1 : ‖normalizedRandomCuspForm k B u z‖ ≤
      ∑ j, ‖ProbabilityTheory.complexSphereSample u j‖ * ‖normalizedCuspForm k (B j) z‖ := by
    rw [normalizedRandomCuspForm_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _)
  have hcs2 : ‖normalizedRandomCuspForm k B u z‖ ^ 2 ≤
      (dimCuspForm k : ℝ) * (covarKernel k B z z).re := by
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hcs1 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ ‖ProbabilityTheory.complexSphereSample u j‖)
        (fun j ↦ ‖normalizedCuspForm k (B j) z‖))
    rw [ProbabilityTheory.sum_norm_sq_complexSphereSample u, one_mul] at hsq
    exact hsq.trans_eq
      (by rw [covarKernel_diag_re, ← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul])
  have hy_div := (div_le_self hk_pos.le (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)).trans
    hy_ge
  have hk_exp : (k : ℝ) / 12 ≤ 232 * Real.exp ((k : ℝ) / 2775) := by
    have h1 : (k : ℝ) / 2775 ≤ Real.exp ((k : ℝ) / 2775) := by
      linarith [Real.add_one_le_exp ((k : ℝ) / 2775)]
    exact (show (k : ℝ) / 12 = (2775 / 12 : ℝ) * ((k : ℝ) / 2775) by ring).trans_le
      ((mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (by norm_num)))
  have hsq_bd : ‖normalizedRandomCuspForm k B u z‖ ^ 2 ≤
      (Real.sqrt (232 * C₂) * Real.exp (-(k : ℝ) / 75)) ^ 2 := by
    calc ‖normalizedRandomCuspForm k B u z‖ ^ 2
        ≤ ((k : ℝ) / 12) * (C₂ * Real.exp (-(k : ℝ) / 37)) :=
          hcs2.trans (mul_le_mul (dimCuspForm_le_div_twelve hk)
            (hcusp hk hk12 hk14 hB hz hy_div).2 (covarKernel_diag_re_nonneg k B z) (by positivity))
      _ ≤ (232 * Real.exp ((k : ℝ) / 2775)) * (C₂ * Real.exp (-(k : ℝ) / 37)) :=
          mul_le_mul_of_nonneg_right hk_exp (by positivity)
      _ = (Real.sqrt (232 * C₂) * Real.exp (-(k : ℝ) / 75)) ^ 2 := by
          rw [mul_mul_mul_comm, ← Real.exp_add, mul_pow, Real.sq_sqrt (by positivity),
            ← Real.exp_nat_mul]; congr 2; ring
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq_bd)

/-- Expected global $L^p$ norm upper bound $\mathbb{E}[\|h_k\|_{p,\mathcal{D}}] \ll
k^{1/4} \sqrt{p}$ uniformly for $p \ge 2$. -/
theorem expectation_lpNormOn_fd_le :
    ∃ C > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      ∫ u, lpNormOn p ModularGroup.fd (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k) ≤
        C * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p := by
  obtain ⟨C₁, hC₁_pos, hlp⟩ := thm_expectation_lpNorm_global
  obtain ⟨C₂, hC₂_pos, hcov⟩ := lpNormOn_sqrt_covarDiag_fd_le
  refine ⟨3 * C₂ + C₁, by positivity, fun {k} hk hk12 hk14 {B} hB {p} hp ↦ ?_⟩
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hcov_le := (hcov hk hk12 hk14 hB hp).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk1 (sub_le_self _ (by positivity))) hC₂_pos.le)
  have hmain : lpNormOn p ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
        exactGammaFactor (dimCuspForm k) p ≤ 3 * C₂ * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p :=
    (mul_le_mul hcov_le (exactGammaFactor_le_three_mul_sqrt hN hp)
      (exactGammaFactor_pos hN (by linarith)).le (by positivity)).trans_eq (by ring)
  have herr : C₁ * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * Real.sqrt p ≤
      C₁ * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hk1 (sub_le_self _ (by positivity))) hC₁_pos.le)
      (Real.sqrt_nonneg _)
  linarith [(abs_le.mp (hlp hk hk12 hk14 hB hp)).2]

/-- Global expected supremum upper bound $\mathbb{E}[\mathcal{M}_k^g] \ll k^{1/4} \sqrt{\log k}$
across all even weights $k \ge 12$ ($k \ne 14$) and Petersson-orthonormal bases $B$. -/
theorem thm_global_sup_expectation_upper :
    ∃ c₁ > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k) ≤
        c₁ * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log k) := by
  obtain ⟨C_cusp, hC_cusp, hcusp⟩ := norm_normalizedRandomCuspForm_le_exp_of_im_ge
  obtain ⟨C_pert, hC_pert, hpert⟩ := expectation_supNormOn_fdTrunc_le
  obtain ⟨C_lp, hC_lp, hlp⟩ := expectation_lpNormOn_fd_le
  refine ⟨16 * Real.exp (11 / 2) * C_lp + C_pert + C_cusp, by positivity,
    fun {k} hk hk12 hk14 {B} hB ↦ ?_⟩
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
  have hk12_r : (12 : ℝ) ≤ k := by exact_mod_cast hk12
  have hk_pos : (0 : ℝ) < k := by linarith
  set p : ℝ := Real.log k
  have hlog_ge2 : 2 ≤ p := by
    have hexp2 : Real.exp 2 ≤ (k : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hexp2)
  have hlog_pos : 0 < p := by linarith
  set r : ℝ := (k : ℝ) ^ (-(7 / 4 : ℝ))
  have hr_le : r ≤ 1 / 10 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : -(7 / 4 : ℝ) ≤ -1)).trans
      ((Real.rpow_neg_one (k : ℝ)).trans_le ((inv_anti₀ (by norm_num) hk12_r).trans (by norm_num)))
  have hsplit_pt (u : SphereSample (dimCuspForm k)) :
      supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u) ≤
        supNormOn (fdTrunc k) (normalizedRandomCuspForm k B u) +
          C_cusp * Real.exp (-(k : ℝ) / 75) := by
    rw [normalizedRandomCuspForm_def]
    refine supNormOn_normalizedCuspForm_le (add_nonneg (supNormOn_nonneg _ _) (by positivity))
      fun z hz ↦ ?_
    rcases le_or_gt z.im (k : ℝ) with hz_lo | hz_hi
    · exact (norm_normalizedCuspForm_le_supNormOn (D' := fdTrunc k) ⟨hz, hz_lo⟩).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [← normalizedRandomCuspForm_def]
      exact (hcusp hk hk12 hk14 hB u hz hz_hi.le).trans
        (le_add_of_nonneg_left (supNormOn_nonneg _ _))
  have hint_tr := integrable_sphereProb_of_continuous hN
    (continuous_supNormOn_normalizedRandomCuspForm k B (fdTrunc k))
  have hsplit_int : ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
        ∂sphereProb (dimCuspForm k) ≤
      (∫ u, supNormOn (fdTrunc k) (normalizedRandomCuspForm k B u)
        ∂sphereProb (dimCuspForm k)) + C_cusp * Real.exp (-(k : ℝ) / 75) := by
    refine (integral_mono (integrable_sphereProb_of_continuous hN
      (continuous_supNormOn_normalizedRandomCuspForm k B ModularGroup.fd))
      (hint_tr.add (integrable_const _)) hsplit_pt).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hint_tr (integrable_const _), integral_const, probReal_univ, one_smul]
  have hlp_mono : ∫ u, lpNormOn p (fdTrunc k) (normalizedRandomCuspForm k B u)
        ∂sphereProb (dimCuspForm k) ≤
      ∫ u, lpNormOn p ModularGroup.fd (normalizedRandomCuspForm k B u)
        ∂sphereProb (dimCuspForm k) := by
    refine integral_mono
      (integrable_sphereProb_of_continuous hN
        (continuous_lpNormOn_normalizedRandomCuspForm k B hlog_pos (volume_fdTrunc_lt_top k)))
      (integrable_sphereProb_of_continuous hN
        (continuous_lpNormOn_normalizedRandomCuspForm k B hlog_pos ModularGroup.volume_fd_lt_top))
      fun u ↦ ?_
    obtain ⟨B_u, _, hB_u⟩ := exists_bound_normalizedRandomCuspForm k B
    have hint_fd : IntegrableOn (fun z ↦ ‖normalizedRandomCuspForm k B u z‖ ^ p) ModularGroup.fd
        (volume : Measure ℍ) :=
      IntegrableOn.of_bound ModularGroup.volume_fd_lt_top
        (((continuous_normalizedRandomCuspForm_snd k B u).norm).rpow_const
          fun _ ↦ Or.inr hlog_pos.le).aestronglyMeasurable
        (B_u ^ p) (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hB_u u z) hlog_pos.le)
    rw [lpNormOn_def, lpNormOn_def]
    exact Real.rpow_le_rpow
      (setIntegral_nonneg_of_ae_restrict
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      (setIntegral_mono_set hint_fd
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall (fdTrunc_subset_fd k)))
      (one_div_nonneg.mpr hlog_pos.le)
  have hpref : (16 * (k : ℝ) ^ 2 / r ^ 2) ^ (1 / p) ≤ 16 * Real.exp (11 / 2) := by
    have hdiv : 16 * (k : ℝ) ^ 2 / r ^ 2 = 16 * (k : ℝ) ^ (11 / 2 : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((k : ℝ) ^ (-(7 / 4 : ℝ))) 2, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (k : ℝ) 2, mul_div_assoc, ← Real.rpow_sub hk_pos]; congr 2; norm_num
    have h16 : (16 : ℝ) ^ (1 / p) ≤ 16 := by
      have hp1 : 1 / p ≤ 1 := (div_le_one hlog_pos).mpr (by linarith [hlog_ge2])
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hp1
    have hk_exp : ((k : ℝ) ^ (11 / 2 : ℝ)) ^ (1 / p) = Real.exp (11 / 2) := by
      rw [← Real.rpow_mul hk_pos.le, Real.rpow_def_of_pos hk_pos]
      congr 1; change Real.log k * (11 / 2 * (1 / Real.log k)) = 11 / 2
      have hne : Real.log (k : ℝ) ≠ 0 := hlog_pos.ne'; field_simp [hne]
    rw [hdiv, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hk_pos.le _), hk_exp]
    exact mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
  have hpert_k := hpert hk hk12 hk14 hB (by linarith : (2 : ℝ) ≤ k)
    (by linarith [hlog_ge2] : 1 ≤ p) (Real.rpow_pos_of_pos hk_pos _) hr_le
  rw [show C_pert * (k : ℝ) ^ (7 / 4 : ℝ) * r = C_pert by
    dsimp only [r]; rw [mul_assoc, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]]
    at hpert_k
  have htr_le : ∫ u, supNormOn (fdTrunc k) (normalizedRandomCuspForm k B u)
        ∂sphereProb (dimCuspForm k) ≤
      16 * Real.exp (11 / 2) * (C_lp * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p) + C_pert :=
    hpert_k.trans (add_le_add (mul_le_mul hpref
      (hlp_mono.trans (hlp hk hk12 hk14 hB hlog_ge2))
      (integral_nonneg fun _ ↦ lpNormOn_nonneg _ _ _) (by positivity)) le_rfl)
  have h1_le : 1 ≤ (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p := by
    have hp_ge : 1 ≤ Real.sqrt p := by rw [Real.le_sqrt zero_le_one hlog_pos.le]; linarith
    simpa using mul_le_mul (Real.one_le_rpow (by linarith) (by positivity)) hp_ge zero_le_one
      (by positivity)
  have hexp_le1 : Real.exp (-(k : ℝ) / 75) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htail_le : C_pert + C_cusp * Real.exp (-(k : ℝ) / 75) ≤
      (C_pert + C_cusp) * ((k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p) := by
    calc C_pert + C_cusp * Real.exp (-(k : ℝ) / 75)
        ≤ (C_pert + C_cusp) * 1 := by linarith [mul_le_mul_of_nonneg_left hexp_le1 hC_cusp.le]
      _ ≤ (C_pert + C_cusp) * ((k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
  calc ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
        ∂sphereProb (dimCuspForm k)
      ≤ 16 * Real.exp (11 / 2) * (C_lp * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p) +
          (C_pert + C_cusp * Real.exp (-(k : ℝ) / 75)) := by linarith [hsplit_int, htr_le]
    _ ≤ 16 * Real.exp (11 / 2) * (C_lp * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p) +
          (C_pert + C_cusp) * ((k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt p) :=
        add_le_add le_rfl htail_le
    _ = (16 * Real.exp (11 / 2) * C_lp + C_pert + C_cusp) * (k : ℝ) ^ (1 / 4 : ℝ) *
          Real.sqrt (Real.log k) := by dsimp only [p]; ring

/-- Principal global supremum bounds and concentration around the median: expected global supremum
bounds $k^{1/4} \ll \mathbb{E}[\mathcal{M}_k^g] \ll k^{1/4} \sqrt{\log k}$, $O(k^{1/4})$
median–mean proximity, and sub-Gaussian tail concentration $\le 2 \exp(-c r^2 / k^{1/2})$. -/
theorem thm_sup_bnd_glob :
    ∃ c₀ c₁ C c : ℝ, 0 < c₀ ∧ c₀ < c₁ ∧ 0 < C ∧ 0 < c ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
        (c₀ * (k : ℝ) ^ (1 / 4 : ℝ) ≤
            ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
              ∂sphereProb (dimCuspForm k) ∧
          ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
              ∂sphereProb (dimCuspForm k) ≤
            c₁ * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log k)) ∧
        ∀ {μ_g : ℝ},
          IsMedian (sphereProb (dimCuspForm k))
            (fun u ↦ supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)) μ_g →
          |μ_g - ∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
              ∂sphereProb (dimCuspForm k)| ≤ C * (k : ℝ) ^ (1 / 4 : ℝ) ∧
            ∀ {r : ℝ}, 0 < r →
              (sphereProb (dimCuspForm k)).real
                  {u | r < |supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u) - μ_g|} ≤
                2 * Real.exp (-c * r ^ 2 / (k : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, hlo⟩ := thm_global_sup_expectation_lower
  obtain ⟨c₁_raw, _, hhi⟩ := thm_global_sup_expectation_upper
  obtain ⟨C, c, hC_pos, hc_pos, hconc⟩ := thm_global_sup_concentration
  refine ⟨c₀, max c₁_raw (c₀ + 1), C, c, hc₀_pos,
    lt_of_lt_of_le (by linarith) (le_max_right _ _), hC_pos, hc_pos,
    fun {k} hk hk12 hk14 {B} hB ↦ ⟨⟨hlo hk hk12 hk14 hB, ?_⟩, fun hm ↦ hconc hk hk12 hk14 hB hm⟩⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  exact (hhi hk hk12 hk14 hB).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_pos.le _))
    (Real.sqrt_nonneg _))

/-- Exponential upper-tail probability decay for the global supremum:
$\mathbb{P}(\mathcal{M}_k^g > c_1 k^{1/4} \sqrt{\log k} + r) \le 2 \exp(-c r^2 / k^{1/2})$ for all
$r > 0$. -/
theorem cor_exp_decay_prob_glob :
    ∃ c₁ c : ℝ, 0 < c₁ ∧ 0 < c ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {r : ℝ}, 0 < r →
        (sphereProb (dimCuspForm k)).real
            {u | c₁ * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log k) + r <
              supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)} ≤
          2 * Real.exp (-c * r ^ 2 / (k : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨c₀_thm, c₁_thm, C, c, hc₀_pos, hc₁_lt, hC_pos, hc_pos, hmain⟩ := thm_sup_bnd_glob
  have hc₁_pos : 0 < c₁_thm := hc₀_pos.trans hc₁_lt
  refine ⟨c₁_thm + C, c, by positivity, hc_pos, fun {k} hk hk12 hk14 {B} hB {r} hr ↦ ?_⟩
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
  have hk12_r : (12 : ℝ) ≤ k := by exact_mod_cast hk12
  have hk_pos : (0 : ℝ) < k := by linarith
  obtain ⟨μ_g, hm⟩ := exists_isMedian (sphereProb (dimCuspForm k))
    (measurable_supNormOn_normalizedRandomCuspForm k B ModularGroup.fd)
  obtain ⟨⟨_, hhi⟩, hconc⟩ := hmain hk hk12 hk14 hB
  obtain ⟨hgap, htail⟩ := hconc hm
  have hlog1 : 1 ≤ Real.log k := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))
  have hsqrt_log : 1 ≤ Real.sqrt (Real.log k) := by
    rwa [Real.le_sqrt zero_le_one (by linarith), one_pow]
  have hμ_le : μ_g ≤ (c₁_thm + C) * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log k) := by
    linarith [(abs_le.mp hgap).2, mul_le_mul_of_nonneg_left hsqrt_log
      (by positivity : 0 ≤ C * (k : ℝ) ^ (1 / 4 : ℝ))]
  refine (measureReal_mono
    (s₁ := {u | (c₁_thm + C) * (k : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (Real.log k) + r <
      supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)})
    (s₂ := {u | r < |supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u) - μ_g|})
    fun u hu ↦ ?_).trans (htail hr)
  simp only [Set.mem_ofPred_eq] at hu ⊢
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end GlobalUpperBoundAndMainTheorem

/-! ### 4. Sarnak's Global Optimality Bound and Elliptic-Point Vanishing -/

section OptimalityAndEllipticVanishing

private theorem peterssonInnerFd_sum_right' {k : ℤ} {ι : Type*} (s : Finset ι)
    (f : CuspForm 𝒮ℒ k) (g : ι → CuspForm 𝒮ℒ k) :
    CuspForm.peterssonInnerFd f (∑ i ∈ s, g i) = ∑ i ∈ s, CuspForm.peterssonInnerFd f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CuspForm.peterssonInnerFd_add_right, ih]

/-- Sarnak's global optimality lower bound: there exists an absolute constant $c > 0$ such that for
every even weight $k \ge 12$ ($k \ne 14$), there exists a nonzero cusp form $f \in S_k$ satisfying
$\sup_{z \in \mathbb{H}} y^{k/2} |f(z)| \ge c k^{3/4} \|f\|_2$. -/
theorem exists_cuspForm_supNormOn_univ_ge :
    ∃ c > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∃ f : CuspForm 𝒮ℒ (k : ℤ), f ≠ 0 ∧
        c * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f ≤
          supNormOn Set.univ (normalizedCuspForm k f) := by
  obtain ⟨k₀, hk₀_12, c₁, hc₁_pos, hex_zk⟩ := exists_fd_covarKernel_ge_mul_sqrt
  let c_hi : ℝ := Real.sqrt (c₁ / 26)
  have hhi : ∀ {k : ℕ}, Even k → 12 ≤ k → k₀ ≤ k → k ≠ 14 →
      ∃ f : CuspForm 𝒮ℒ (k : ℤ), f ≠ 0 ∧
        c_hi * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f ≤
          supNormOn Set.univ (normalizedCuspForm k f) := fun {k} hk hk12 hk_ge hk14 ↦ by
    have hB := peterssonBasis_isPeterssonONB k
    have hN_pos : (0 : ℝ) < dimCuspForm k :=
      Nat.cast_pos.mpr ((dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    obtain ⟨z_k, _, hzk_var⟩ := hex_zk hk hk_ge hk14 hB
    set S_val : ℝ := ∑ j, ‖normalizedCuspForm k (peterssonBasis k j) z_k‖ ^ 2
    have hS_ge : (c₁ / 26) * (k : ℝ) ^ (3 / 2 : ℝ) ≤ S_val := by
      have hS_eq : S_val = (dimCuspForm k : ℝ) *
          (covarKernel k (peterssonBasis k) z_k z_k).re := by
        rw [covarKernel_diag_re, ← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul]
      rw [hS_eq, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow, show (c₁ / 26) * ((k : ℝ) * Real.sqrt k) =
          ((k : ℝ) / 26) * (c₁ * Real.sqrt k) by ring]
      exact mul_le_mul (div_26_le_dimCuspForm hk hk12 hk14) hzk_var (by positivity) hN_pos.le
    have hS_pos : 0 < S_val := lt_of_lt_of_le (by positivity) hS_ge
    let f : CuspForm 𝒮ℒ (k : ℤ) :=
      ∑ j, star (normalizedCuspForm k (peterssonBasis k j) z_k) • peterssonBasis k j
    have hp_norm : peterssonNorm f = Real.sqrt S_val := by
      rw [peterssonNorm_def, hB.peterssonNormSq_eq_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoeff : CuspForm.peterssonInnerFd (peterssonBasis k i) f =
          star (normalizedCuspForm k (peterssonBasis k i) z_k) := by
        dsimp only [f]; rw [peterssonInnerFd_sum_right']
        simp [CuspForm.peterssonInnerFd_smul_right, hB i]
      rw [hcoeff, norm_star]
    have hf_ne : f ≠ 0 := fun h0 ↦
      (Real.sqrt_pos.mpr hS_pos).ne' (by simpa [h0] using hp_norm.symm)
    have hfz : normalizedCuspForm k f z_k = (S_val : ℂ) := by
      dsimp only [f, S_val]; rw [normalizedCuspForm_sum]; push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [normalizedCuspForm_smul, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnorm_fz : ‖normalizedCuspForm k f z_k‖ = Real.sqrt S_val * peterssonNorm f := by
      rw [hfz, Complex.norm_real, Real.norm_of_nonneg hS_pos.le, hp_norm,
        Real.mul_self_sqrt hS_pos.le]
    have hsqrt_S : c_hi * (k : ℝ) ^ (3 / 4 : ℝ) ≤ Real.sqrt S_val := by
      have h1 : c_hi * (k : ℝ) ^ (3 / 4 : ℝ) =
          Real.sqrt ((c₁ / 26) * (k : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((k : ℝ) ^ (3 / 2 : ℝ)),
          ← Real.rpow_mul hk_pos.le]; congr 2; norm_num
      exact h1.trans_le (Real.sqrt_le_sqrt hS_ge)
    exact ⟨f, hf_ne, (mul_le_mul_of_nonneg_right hsqrt_S (peterssonNorm_nonneg f)).trans
      (hnorm_fz.symm.trans_le (norm_normalizedCuspForm_le_supNormOn (Set.mem_univ z_k)))⟩
  let S : Finset ℕ := (Finset.Icc 12 k₀).filter fun k ↦ Even k ∧ k ≠ 14
  have hS_att : S.attach.Nonempty := ⟨⟨12, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk₀_12⟩, ⟨6, rfl⟩, by omega⟩⟩, Finset.mem_attach _ _⟩
  have hN_att (x : {k // k ∈ S}) : 1 ≤ dimCuspForm x.1 :=
    (dimCuspForm_pos_iff (Finset.mem_filter.mp x.2).2.1).mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp x.2).1).1, (Finset.mem_filter.mp x.2).2.2⟩
  let f_att (x : {k // k ∈ S}) : CuspForm 𝒮ℒ (x.1 : ℤ) := peterssonBasis x.1 ⟨0, hN_att x⟩
  have hf_att_spec (x : {k // k ∈ S}) : peterssonNorm (f_att x) = 1 ∧ f_att x ≠ 0 := by
    have hnorm : peterssonNorm (f_att x) = 1 := by
      rw [peterssonNorm_def, (peterssonBasis_isPeterssonONB x.1).peterssonNormSq_eq_sum]
      have h1 (i : Fin (dimCuspForm x.1)) :
          ‖CuspForm.peterssonInnerFd (peterssonBasis x.1 i) (f_att x)‖ ^ 2 =
            if i = ⟨0, hN_att x⟩ then 1 else 0 := by
        rw [peterssonBasis_isPeterssonONB x.1 i ⟨0, hN_att x⟩]; split_ifs <;> simp
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Real.sqrt_one]
    exact ⟨hnorm, fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using hnorm.symm)⟩
  let ratio (x : {k // k ∈ S}) : ℝ :=
    supNormOn Set.univ (normalizedCuspForm x.1 (f_att x)) / (x.1 : ℝ) ^ (3 / 4 : ℝ)
  have hratio_pos (x : {k // k ∈ S}) : 0 < ratio x := by
    have hk12 : 12 ≤ x.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp x.2).1).1
    have hk_pos : (0 : ℝ) < x.1 := by exact_mod_cast (by omega : 0 < x.1)
    exact div_pos ((supNormOn_pos_of_ne_zero (isCompact_fdTrunc 2) (volume_fdTrunc_pos le_rfl)
      (hf_att_spec x).2).trans_le (supNormOn_mono_normalizedCuspForm _ (Set.subset_univ _)))
      (Real.rpow_pos_of_pos hk_pos _)
  refine ⟨min c_hi (S.attach.inf' hS_att ratio),
    lt_min (by positivity) ((Finset.lt_inf'_iff hS_att).mpr fun x _ ↦ hratio_pos x),
    fun {k} hk hk12 hk14 ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rcases le_or_gt k₀ k with hk_ge | hk_lt
  · obtain ⟨f, hf_ne, hf_bd⟩ := hhi hk hk12 hk_ge hk14
    exact ⟨f, hf_ne, (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hk_pos.le _))
      (peterssonNorm_nonneg f)).trans hf_bd⟩
  · let x : {m // m ∈ S} := ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk12, hk_lt.le⟩, hk, hk14⟩⟩
    refine ⟨f_att x, (hf_att_spec x).2, ?_⟩
    rw [(hf_att_spec x).1, mul_one]
    exact (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (Finset.inf'_le ratio (Finset.mem_attach _ x)))
      (Real.rpow_nonneg hk_pos.le _)).trans_eq
      (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk_pos _).ne')

private lemma slashInvariantForm_apply_I_eq_zero_of_mod_four {F : Type*} [FunLike F ℍ ℂ]
    {k : ℕ} [SlashInvariantFormClass F 𝒮ℒ (k : ℤ)] (hk : k % 4 = 2) (f : F) :
    f UpperHalfPlane.I = 0 := by
  have hslash : (⇑f ∣[(k : ℤ)] ModularGroup.S) UpperHalfPlane.I = f UpperHalfPlane.I :=
    congrFun (SlashInvariantFormClass.slash_action_eq f _ ⟨ModularGroup.S, rfl⟩) UpperHalfPlane.I
  rw [ModularForm.slash_action_eq'_iff,
    show ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I from
      ModularGroup.stabilizer_I.mpr (by simp),
    show ((ModularGroup.S 1 0 : ℂ) * (UpperHalfPlane.I : ℂ) + (ModularGroup.S 1 1 : ℂ)) =
      Complex.I by simp [ModularGroup.S, UpperHalfPlane.coe_I],
    show Complex.I ^ (k : ℤ) = -1 by
      rw [zpow_natCast, show k = 4 * (k / 4) + 2 by omega, pow_add, pow_mul, Complex.I_pow_four,
        one_pow, one_mul, Complex.I_sq],
    neg_one_mul] at hslash
  have h2 : (2 : ℂ) * f UpperHalfPlane.I = 0 := by linear_combination hslash
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Every level-one modular form of weight $k \equiv 2 \pmod 4$ vanishes at the elliptic point
$i \in \mathbb{H}$. -/
theorem modularForm_apply_I_eq_zero_of_mod_four {k : ℕ} (hk : k % 4 = 2)
    (f : ModularForm 𝒮ℒ (k : ℤ)) : f UpperHalfPlane.I = 0 :=
  slashInvariantForm_apply_I_eq_zero_of_mod_four hk f

/-- Every level-one cusp form of weight $k \equiv 2 \pmod 4$ vanishes at $i \in \mathbb{H}$. -/
theorem cuspForm_apply_I_eq_zero_of_mod_four {k : ℕ} (hk : k % 4 = 2)
    (f : CuspForm 𝒮ℒ (k : ℤ)) : f UpperHalfPlane.I = 0 :=
  slashInvariantForm_apply_I_eq_zero_of_mod_four hk f

/-- Diagonal covariance vanishing $r_k(i, i) = 0$ at $i \in \mathbb{H}$ whenever
$k \equiv 2 \pmod 4$. -/
theorem covarKernel_I_eq_zero_of_mod_four {k : ℕ} (hk : k % 4 = 2)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    covarKernel k B UpperHalfPlane.I UpperHalfPlane.I = 0 := by
  have hsum : ∑ j, ‖normalizedCuspForm k (B j) UpperHalfPlane.I‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [normalizedCuspForm_apply, cuspForm_apply_I_eq_zero_of_mod_four hk (B j), mul_zero,
        norm_zero, zero_pow two_ne_zero]
  rw [covarKernel_diag_eq, hsum, mul_zero, Complex.ofReal_zero]

/-- Witness at $k = 26$, $z = i \in \mathcal{D}$ (`dimCuspForm 26 = 1`, $n = 2$) demonstrating that
the high-cusp variance lower bound `prop_nearthecusp_iii_high` cannot hold uniformly down to
$k = 12$ without an asymptotic large-weight threshold $k_0 \le k$. -/
theorem not_prop_nearthecusp_iii_high_without_threshold :
    ¬ ∃ c > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {z : ℍ}, z ∈ ModularGroup.fd →
        Real.sqrt k / (12 * Real.pi) < z.im → z.im < (k : ℝ) / (2 * Real.pi) →
        (∃ n : ℕ, |((k : ℝ) - 1) / (4 * Real.pi * z.im) - (n : ℝ)| ≤
          Real.sqrt ((k : ℝ) - 1) / (12 * Real.pi * z.im)) →
        c * (z.im / Real.sqrt k) ≤ (covarKernel k B z z).re := by
  rintro ⟨c, hc_pos, hbad⟩
  have hI_fd : UpperHalfPlane.I ∈ ModularGroup.fd := by
    simp [ModularGroup.fd, UpperHalfPlane.coe_I, UpperHalfPlane.I_re]
  have hlo : Real.sqrt (26 : ℕ) / (12 * Real.pi) < UpperHalfPlane.I.im := by
    push_cast; rw [UpperHalfPlane.I_im, div_lt_one (by positivity)]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (26 : ℝ) < 6 ^ 2), Real.pi_gt_three]
  have hhi : UpperHalfPlane.I.im < ((26 : ℕ) : ℝ) / (2 * Real.pi) := by
    push_cast; rw [UpperHalfPlane.I_im, one_lt_div (by positivity)]; linarith [Real.pi_lt_four]
  have hharm : ∃ n : ℕ, |(((26 : ℕ) : ℝ) - 1) / (4 * Real.pi * UpperHalfPlane.I.im) - (n : ℝ)| ≤
      Real.sqrt (((26 : ℕ) : ℝ) - 1) / (12 * Real.pi * UpperHalfPlane.I.im) := by
    refine ⟨2, ?_⟩
    rw [UpperHalfPlane.I_im, mul_one, mul_one, show ((26 : ℕ) : ℝ) - 1 = 25 by norm_num,
      show Real.sqrt 25 = 5 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Nat.cast_ofNat, div_sub' (by positivity : (4 * Real.pi) ≠ 0), abs_div,
      abs_of_pos (by positivity : 0 < 4 * Real.pi),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have habs : |25 - 4 * Real.pi * 2| ≤ 5 / 3 :=
      abs_le.mpr ⟨by linarith [Real.pi_lt_d2], by linarith [Real.pi_gt_three]⟩
    nlinarith [Real.pi_gt_three]
  have hle := hbad (⟨13, rfl⟩ : Even 26) (by norm_num) (by norm_num)
    (peterssonBasis_isPeterssonONB 26) hI_fd hlo hhi hharm
  rw [covarKernel_I_eq_zero_of_mod_four (by norm_num : 26 % 4 = 2), Complex.zero_re,
    UpperHalfPlane.I_im] at hle
  linarith [show 0 < c * (1 / Real.sqrt (26 : ℕ)) by positivity]

end OptimalityAndEllipticVanishing

end Papers.arxiv_2508_16813
