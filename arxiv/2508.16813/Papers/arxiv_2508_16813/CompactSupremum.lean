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

public import Papers.arxiv_2508_16813.BergmanBulk
public import Papers.arxiv_2508_16813.BergmanCusp
public import Papers.arxiv_2508_16813.Errata
public import Papers.arxiv_2508_16813.LpConcentration
public import Papers.arxiv_2508_16813.Perturbation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Expected Supremum Asymptotics and Exponential Concentration on Compact Subdomains

Expected supremum growth $\asymp \sqrt{\log k}$, median-to-mean proximity, sub-Gaussian
concentration, and deterministic compact optimality for random level-one weight-$k$ cusp forms on
compact subsets $\mathcal{K} \subseteq \mathcal{D}$:
1. Compact covariance $L^p$ boundedness and `sourceGammaFactor` $L^p$ expectation asymptotic.
2. Expected $L^p$ norm $O_{\mathcal{K}}(\sqrt{p})$ upper bound and $\mathbb{E}[\mathcal{M}_k] \le
   c_1 \sqrt{\log k}$.
3. Bulk variance excision, $\mathbb{E}[\|h_k\|_{\eta \log k,\mathcal{K}}] \gg_{\mathcal{K}}
   \sqrt{\log k}$, and $\mathbb{E}[\mathcal{M}_k] \ge c_0 \sqrt{\log k}$.
4. Principal compact supremum theorem and two-sided sub-Gaussian tail-decay corollary.
5. Sarnak's deterministic $\gg_{\mathcal{K}} \sqrt{k} \|f\|_2$ compact optimality bound.

## Main declarations

* `Papers.arxiv_2508_16813.covarDiag_le_on_fdTrunc`,
  `Papers.arxiv_2508_16813.lpNormOn_sqrt_covarDiag_compact_le`,
  `Papers.arxiv_2508_16813.thm_expectation_lpNorm_compact_sourceGamma`
* `Papers.arxiv_2508_16813.expectation_lpNormOn_compact_le_mul_sqrt`,
  `Papers.arxiv_2508_16813.expectation_lpNormOn_fdTrunc_le_mul_sqrt`,
  `Papers.arxiv_2508_16813.thm_compact_sup_expectation_upper`
* `Papers.arxiv_2508_16813.exists_eta_expectation_lpNormOn_compact_ge`,
  `Papers.arxiv_2508_16813.thm_compact_sup_expectation_lower`
* `Papers.arxiv_2508_16813.thm_mean_mag_exp_conc`,
  `Papers.arxiv_2508_16813.cor_exp_decay_prob`,
  `Papers.arxiv_2508_16813.exists_cuspForm_supNormOn_compact_ge`

## Source correspondence

Formalizes `\label{thm:mean mag exp conc}`, Sarnak's
compact optimality bound (Section 2.1), `\label{thm:expectationlpnorm}` (i), and
`\label{eq:expLpbd}`
from `random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`).

## Formalization Notes

None (uses the $O(1 / \sqrt{k})$ equivalence between `sourceGammaFactor` and `exactGammaFactor`
proved in `Papers.arxiv_2508_16813.Errata`).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_16813

open Complex MeasureTheory Metric ProbabilityTheory Real Set
open UpperHalfPlane hiding I
open scoped ComplexConjugate MatrixGroups ModularForm Topology

/-! ### 1. Compact Covariance $L^p$ Boundedness and Source-Gamma $L^p$ Asymptotic -/

section CompactCovarLp

private lemma two_lt_log_of_twelve_le {k : ℕ} (hk12 : 12 ≤ k) : 2 < Real.log (k : ℝ) := by
  have hk_r : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  have hexp2 : Real.exp 2 < 12 := by
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) (hexp2.trans_le hk_r))

private lemma integrable_supNormOn_sphere (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (D' : Set ℍ) :
    Integrable (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B u))
      (sphereProb (dimCuspForm k)) :=
  (continuous_supNormOn_normalizedRandomCuspForm k B D').integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma exists_pos_min_of_admissible {k₀ : ℕ} {c_hi : ℝ} (hc_hi : 0 < c_hi)
    {q : ℕ → ℝ} (hq : ∀ {k : ℕ}, Even k → 12 ≤ k → k < k₀ → k ≠ 14 → 0 < q k) :
    ∃ c > 0, c ≤ c_hi ∧ ∀ {k : ℕ}, Even k → 12 ≤ k → k < k₀ → k ≠ 14 → c ≤ q k := by
  classical
  let S : Finset ℕ := (Finset.Ico 12 k₀).filter fun k ↦ Even k ∧ k ≠ 14
  have hqS : ∀ k ∈ S, 0 < q k := fun k hkS ↦ by
    obtain ⟨hk_Ico, hk_e, hk14⟩ := Finset.mem_filter.mp hkS
    exact hq hk_e (Finset.mem_Ico.mp hk_Ico).1 (Finset.mem_Ico.mp hk_Ico).2 hk14
  by_cases hS : S.Nonempty
  · refine ⟨min c_hi (S.inf' hS q), lt_min hc_hi ((Finset.lt_inf'_iff hS).mpr hqS),
      min_le_left _ _, fun hk hk12 hk_lt hk14 ↦ (min_le_right _ _).trans
        (Finset.inf'_le q (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk12, hk_lt⟩, hk, hk14⟩))⟩
  · refine ⟨c_hi, hc_hi, le_rfl, fun hk hk12 hk_lt hk14 ↦ False.elim (hS ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hk12, hk_lt⟩, hk, hk14⟩⟩)⟩

private lemma lpNormOn_le_max_vol_mul_of_norm_le {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) {h : ℍ → ℂ} {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hint : IntegrableOn (fun z ↦ ‖h z‖ ^ p) K (volume : Measure ℍ))
    (hpt : ∀ z ∈ K, ‖h z‖ ≤ M) :
    lpNormOn p K h ≤ max 1 ((volume : Measure ℍ).real K) * M := by
  have hp0 : 0 < p := by linarith
  have hvol_lt : (volume : Measure ℍ) K < ⊤ :=
    lt_of_le_of_lt (measure_mono hK_fd) ModularGroup.volume_fd_lt_top
  let V : ℝ := max 1 ((volume : Measure ℍ).real K)
  have hV1 : 1 ≤ V := le_max_left _ _
  have hint_le : ∫ z in K, ‖h z‖ ^ p ∂(volume : Measure ℍ) ≤ V * M ^ p :=
    (setIntegral_mono_on hint (integrableOn_const hvol_lt.ne) hK.measurableSet
      fun z hz ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt z hz) hp0.le).trans
      ((setIntegral_const _).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)))
  have hrpow := Real.rpow_le_rpow (setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    hint_le (one_div_nonneg.mpr hp0.le)
  have hVp : V ^ (1 / p) ≤ V := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hV1 ((div_le_one hp0).mpr hp)
  rw [lpNormOn_def]; refine hrpow.trans ?_
  rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hM,
    mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact mul_le_mul_of_nonneg_right hVp hM

/-- Uniform pointwise upper bound for `covarDiag k B z` on `fdTrunc Y` (`Y ≥ 2`) across all even
weights `k ≥ 12` (`k ≠ 14`) and Petersson-orthonormal bases `B`. -/
theorem covarDiag_le_on_fdTrunc {Y : ℝ} (hY : 2 ≤ Y) :
    ∃ C_Y > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ z ∈ fdTrunc Y, covarDiag k B z ≤ C_Y := by
  obtain ⟨C, hC_pos, hprop⟩ := prop_nearthecusp_i (A := 1) le_rfl
  refine ⟨C * (1 + Y / 2), by positivity, fun {k} hk hk12 hk14 {B} hB z hz ↦ ?_⟩
  obtain ⟨hz_fd, hz_im⟩ := (mem_fdTrunc_iff Y z).mp hz
  obtain ⟨-, hnear, hfar⟩ := hprop hk hk12 hk14 hB hz_fd
  rw [covarDiag_apply]
  have hk_r : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  by_cases hn : ∃ n : ℤ, |(n : ℝ) - ((k : ℝ) - 1) / (4 * Real.pi * z.im)| ≤
      Real.sqrt k * Real.log k / z.im
  · have hdiv : z.im / Real.sqrt k ≤ Y / 2 :=
      (div_le_div_of_nonneg_right hz_im (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by linarith) zero_lt_two (Real.le_sqrt_of_sq_le (by linarith)))
    exact (hnear hn).trans (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)
  · push Not at hn
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith : (1 : ℝ) ≤ k) (by norm_num : (-1 : ℝ) ≤ 0)
    exact (hfar hn).trans (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)

/-- Uniform $L^p$ upper bound for `z ↦ (Real.sqrt (covarDiag k B z) : ℂ)` on any compact subset
`K ⊆ ModularGroup.fd` across all even `k ≥ 12` (`k ≠ 14`), Petersson-orthonormal bases `B`, and
exponents `p ≥ 1`. -/
theorem lpNormOn_sqrt_covarDiag_compact_le {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) :
    ∃ B_K > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 1 ≤ p →
      lpNormOn p K (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) ≤ B_K := by
  obtain ⟨Y, hY2, hKY⟩ := subset_fdTrunc_of_isCompact hK hK_fd
  obtain ⟨C_Y, hCY_pos, hbd⟩ := covarDiag_le_on_fdTrunc hY2
  have hV_pos : 0 < max 1 ((volume : Measure ℍ).real K) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 ((volume : Measure ℍ).real K) * Real.sqrt C_Y, by positivity,
    fun {k} hk hk12 hk14 {B} hB {p} hp ↦ ?_⟩
  have hnorm_eq : ∀ z : ℍ, ‖(Real.sqrt (covarDiag k B z) : ℂ)‖ = Real.sqrt (covarDiag k B z) :=
    fun z ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine lpNormOn_le_max_vol_mul_of_norm_le hK hK_fd hp (Real.sqrt_nonneg _) ?_ fun z hz ↦ ?_
  · exact (integrableOn_sqrt_covarDiag_rpow_of_subset_fd k B (by linarith) hK_fd).congr_fun
      (fun z _ ↦ by rw [hnorm_eq z]) hK.measurableSet
  · rw [hnorm_eq z]; exact Real.sqrt_le_sqrt (hbd hk hk12 hk14 hB z (hKY hz))

/-- Expected $L^p$ norm asymptotic on compact subdomains `K ⊆ ModularGroup.fd` expressed directly in
terms of the half-integer ratio `sourceGammaFactor (dimCuspForm k) p` for all `p ≥ 2`. -/
theorem thm_expectation_lpNorm_compact_sourceGamma {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) :
    ∃ C_K > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      |(∫ u, lpNormOn p K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)) -
          lpNormOn p K (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
            sourceGammaFactor (dimCuspForm k) p| ≤
        C_K * Real.sqrt p / (k : ℝ) ^ (1 / p) := by
  obtain ⟨C₁, hC₁_pos, hthm⟩ := thm_expectation_lpNorm_compact hK hK_fd
  obtain ⟨B_K, hBK_pos, hBK⟩ := lpNormOn_sqrt_covarDiag_compact_le hK hK_fd
  refine ⟨C₁ + 18 * B_K, by positivity, fun {k} hk hk12 hk14 {B} hB {p} hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hk_r : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hmain := hthm hk hk12 hk14 hB hp
  rw [mul_assoc, ← exactGammaFactor_apply] at hmain
  set E := ∫ u, lpNormOn p K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)
  set L := lpNormOn p K (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ))
  have hk_pow_le : (k : ℝ) ^ (1 / p) ≤ Real.sqrt k := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le zero_lt_two hp)
  have hsp1 : 1 ≤ Real.sqrt p := by rw [Real.le_sqrt zero_le_one hp0.le]; linarith
  have hshift : |L * exactGammaFactor (dimCuspForm k) p -
      L * sourceGammaFactor (dimCuspForm k) p| ≤ 18 * B_K * Real.sqrt p / (k : ℝ) ^ (1 / p) := by
    calc |L * exactGammaFactor (dimCuspForm k) p - L * sourceGammaFactor (dimCuspForm k) p|
        = L * |sourceGammaFactor (dimCuspForm k) p - exactGammaFactor (dimCuspForm k) p| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (lpNormOn_nonneg _ _ _), abs_sub_comm]
      _ ≤ 18 * B_K / Real.sqrt k :=
          (mul_le_mul (hBK hk hk12 hk14 hB (by linarith))
            (abs_sourceGammaFactor_sub_exactGammaFactor_dimCuspForm_le hk hk12 hk14 hp)
            (abs_nonneg _) hBK_pos.le).trans_eq (by ring)
      _ ≤ 18 * B_K * Real.sqrt p / (k : ℝ) ^ (1 / p) :=
          (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hk_pos _)
            hk_pow_le).trans (div_le_div_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) hsp1) (by positivity))
  calc |E - L * sourceGammaFactor (dimCuspForm k) p|
      = |(E - L * exactGammaFactor (dimCuspForm k) p) + (L * exactGammaFactor (dimCuspForm k) p -
          L * sourceGammaFactor (dimCuspForm k) p)| := by ring_nf
    _ ≤ (C₁ + 18 * B_K) * Real.sqrt p / (k : ℝ) ^ (1 / p) :=
        ((abs_add_le _ _).trans (add_le_add hmain hshift)).trans_eq (by ring)

end CompactCovarLp

/-! ### 2. Expected $L^p$ Norm Upper Bound and Compact Supremum Upper Bound -/

section CompactUpperBound

/-- Uniform $O_K(\sqrt{p})$ upper bound for the expected $L^p$ norm of a normalized random cusp form
on any compact subset `K ⊆ ModularGroup.fd` across all `p ≥ 2`. -/
theorem expectation_lpNormOn_compact_le_mul_sqrt {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) :
    ∃ C_K > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      ∫ u, lpNormOn p K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k) ≤
        C_K * Real.sqrt p := by
  obtain ⟨C₁, hC₁_pos, hthm⟩ := thm_expectation_lpNorm_compact hK hK_fd
  obtain ⟨B_K, hBK_pos, hBK⟩ := lpNormOn_sqrt_covarDiag_compact_le hK hK_fd
  refine ⟨3 * B_K + C₁, by positivity, fun {k} hk hk12 hk14 {B} hB {p} hp ↦ ?_⟩
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have hp0 : 0 < p := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hmain := (abs_le.mp (hthm hk hk12 hk14 hB hp)).2
  rw [mul_assoc, ← exactGammaFactor_apply] at hmain
  have hprod : lpNormOn p K (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
      exactGammaFactor (dimCuspForm k) p ≤ 3 * B_K * Real.sqrt p :=
    (mul_le_mul (hBK hk hk12 hk14 hB (by linarith)) (exactGammaFactor_le_three_mul_sqrt hN hp)
      (exactGammaFactor_pos hN hp0).le hBK_pos.le).trans_eq (by ring)
  have herr : C₁ * Real.sqrt p / (k : ℝ) ^ (1 / p) ≤ C₁ * Real.sqrt p :=
    div_le_self (by positivity) (Real.one_le_rpow hk1 (by positivity))
  linarith

/-- Uniform $O_Y(\sqrt{p})$ upper bound for the expected $L^p$ norm of a normalized random cusp form
on the truncated fundamental domain `fdTrunc Y` across all `p ≥ 2`. -/
theorem expectation_lpNormOn_fdTrunc_le_mul_sqrt (Y : ℝ) :
    ∃ C_Y > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      ∫ u, lpNormOn p (fdTrunc Y) (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k) ≤ C_Y * Real.sqrt p :=
  expectation_lpNormOn_compact_le_mul_sqrt (isCompact_fdTrunc Y) (fdTrunc_subset_fd Y)

/-- Expected supremum upper bound on compact subsets `K ⊆ ModularGroup.fd`: there exists `c₁ > 0`
depending only on `K` such that $\mathbb{E}[\sup_{z \in K} |h_k(z)|] \le c_1 \sqrt{\log k}$ for all
even `k ≥ 12` (`k ≠ 14`) and Petersson-orthonormal bases `B`. -/
theorem thm_compact_sup_expectation_upper {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) :
    ∃ c₁ > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∫ u, supNormOn K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k) ≤
        c₁ * Real.sqrt (Real.log k) := by
  obtain ⟨Y, hY2, hKY⟩ := subset_fdTrunc_of_isCompact hK hK_fd
  obtain ⟨C_pert, hC_pert, hpert⟩ := expectation_supNormOn_fdTrunc_le
  obtain ⟨C_lp, hC_lp, hlp⟩ := expectation_lpNormOn_fdTrunc_le_mul_sqrt Y
  refine ⟨16 * Y ^ 2 * Real.exp (7 / 2) * C_lp + C_pert, by positivity,
    fun {k} hk hk12 hk14 {B} hB ↦ ?_⟩
  have hk_r : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set p : ℝ := Real.log k; set r : ℝ := (k : ℝ) ^ (-(7 / 4 : ℝ))
  have hp2 : 2 ≤ p := (two_lt_log_of_twelve_le hk12).le
  have hp_pos : 0 < p := by linarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hk_pos _
  have hr_le : r ≤ 1 / 10 := by
    have hk74 : (10 : ℝ) ≤ (k : ℝ) ^ (7 / 4 : ℝ) :=
      (by linarith : (10 : ℝ) ≤ k).trans ((Real.rpow_one (k : ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
    dsimp only [r]; rw [Real.rpow_neg hk_pos.le, one_div]; exact inv_anti₀ (by norm_num) hk74
  have hmono := integral_mono (integrable_supNormOn_sphere k B K)
    (integrable_supNormOn_sphere k B (fdTrunc Y)) fun u ↦ by
      rw [normalizedRandomCuspForm_def]
      exact supNormOn_mono_normalizedCuspForm (randomCuspForm k B u) hKY
  have hfac : (16 * Y ^ 2 / r ^ 2) ^ (1 / p) ≤ 16 * Y ^ 2 * Real.exp (7 / 2) := by
    have hr_sq : (16 * Y ^ 2) / r ^ 2 = (16 * Y ^ 2) * (k : ℝ) ^ (7 / 2 : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((k : ℝ) ^ (-(7 / 4 : ℝ))) 2, ← Real.rpow_mul hk_pos.le,
        show -(7 / 4 : ℝ) * (2 : ℕ) = -(7 / 2 : ℝ) by push_cast; ring,
        Real.rpow_neg hk_pos.le, div_inv_eq_mul]
    have hY_pow : (16 * Y ^ 2) ^ (1 / p) ≤ 16 * Y ^ 2 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by nlinarith : (1 : ℝ) ≤ 16 * Y ^ 2) ((div_le_one hp_pos).mpr (by linarith : 1 ≤ p))
    have hlog_ne : Real.log (k : ℝ) ≠ 0 := hp_pos.ne'
    have hk_pow : ((k : ℝ) ^ (7 / 2 : ℝ)) ^ (1 / p) = Real.exp (7 / 2) := by
      rw [← Real.rpow_mul hk_pos.le, Real.rpow_def_of_pos hk_pos]
      congr 1; dsimp only [p]; field_simp [hlog_ne]
    rw [hr_sq, Real.mul_rpow (by positivity) (by positivity), hk_pow]
    exact mul_le_mul_of_nonneg_right hY_pow (Real.exp_pos _).le
  have herr_eq : C_pert * (k : ℝ) ^ (7 / 4 : ℝ) * r = C_pert := by
    dsimp only [r]; rw [mul_assoc, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hsp1 : 1 ≤ Real.sqrt p := by rw [Real.le_sqrt zero_le_one hp_pos.le]; linarith
  calc ∫ u, supNormOn K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)
      ≤ (16 * Y ^ 2 / r ^ 2) ^ (1 / p) *
          (∫ u, lpNormOn p (fdTrunc Y) (normalizedRandomCuspForm k B u)
            ∂sphereProb (dimCuspForm k)) + C_pert * (k : ℝ) ^ (7 / 4 : ℝ) * r :=
        hmono.trans (hpert hk hk12 hk14 hB hY2 (by linarith) hr_pos hr_le)
    _ ≤ (16 * Y ^ 2 * Real.exp (7 / 2)) * (C_lp * Real.sqrt p) + C_pert * Real.sqrt p := by
        rw [herr_eq]
        exact add_le_add (mul_le_mul hfac (hlp hk hk12 hk14 hB hp2)
          (integral_nonneg fun _ ↦ lpNormOn_nonneg _ _ _) (by positivity))
          (le_mul_of_one_le_right hC_pert.le hsp1)
    _ = (16 * Y ^ 2 * Real.exp (7 / 2) * C_lp + C_pert) * Real.sqrt (Real.log k) := by ring

end CompactUpperBound

/-! ### 3. Expected $L^p$ Norm Lower Bound and Compact Supremum Lower Bound -/

section CompactLowerBound

private lemma integral_supNormOn_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (D' : Set ℍ) :
    ∫ u, supNormOn D' (normalizedRandomCuspForm k B₁ u) ∂sphereProb (dimCuspForm k) =
      ∫ u, supNormOn D' (normalizedRandomCuspForm k B₂ u) ∂sphereProb (dimCuspForm k) := by
  have hmap := supNormOn_law_indep_of_ONB hB₁ hB₂ D'
  have h1 : ∫ x, x ∂((sphereProb (dimCuspForm k)).map
      (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B₁ u))) =
      ∫ u, supNormOn D' (normalizedRandomCuspForm k B₁ u) ∂sphereProb (dimCuspForm k) :=
    integral_map (measurable_supNormOn_normalizedRandomCuspForm k B₁ D').aemeasurable
      aestronglyMeasurable_id
  have h2 : ∫ x, x ∂((sphereProb (dimCuspForm k)).map
      (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B₂ u))) =
      ∫ u, supNormOn D' (normalizedRandomCuspForm k B₂ u) ∂sphereProb (dimCuspForm k) :=
    integral_map (measurable_supNormOn_normalizedRandomCuspForm k B₂ D').aemeasurable
      aestronglyMeasurable_id
  rw [← h1, hmap, h2]

private lemma exists_weight_bulk_sum_ge {δ Y : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hY : 2 ≤ Y) :
    ∃ k₁ ≥ 12, ∀ {k : ℕ}, Even k → k₁ ≤ k →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ z ∈ bulkDomain δ, z.im ≤ Y →
        (1 / 32 : ℝ) * (k : ℝ) ≤ ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 := by
  obtain ⟨c_b, hc_b, C_b, hC_b, hsum⟩ := prop_bulk_variance_sum
  let α : ℝ := min (c_b * δ ^ 2) (1 / (17 * Y ^ 2))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  let k₁ : ℕ := max 12 (⌈64 * C_b * (1 + Y) / α⌉₊ + 1)
  refine ⟨k₁, le_max_left _ _, fun {k} hk hk_ge {B} hB z hz hzY ↦ ?_⟩
  have hk_r : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left 12 _).trans hk_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ceil : (⌈64 * C_b * (1 + Y) / α⌉₊ : ℝ) < (k : ℝ) := by
    exact_mod_cast (show ⌈64 * C_b * (1 + Y) / α⌉₊ < k by
      have := le_max_right 12 (⌈64 * C_b * (1 + Y) / α⌉₊ + 1); omega)
  have hαk_gt : 64 * C_b * (1 + Y) < α * (k : ℝ) := by
    linarith [(div_lt_iff₀ hα_pos).mp ((Nat.le_ceil _).trans_lt hk_ceil)]
  have hexp_α : Real.exp (-α * (k : ℝ)) ≤ 1 / (α * (k : ℝ)) := by
    rw [show -α * (k : ℝ) = -(α * (k : ℝ)) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (α * (k : ℝ))])
  have he1 : Real.exp (-c_b * δ ^ 2 * (k : ℝ)) ≤ Real.exp (-α * (k : ℝ)) :=
    Real.exp_le_exp.mpr (by have := min_le_left (c_b * δ ^ 2) (1 / (17 * Y ^ 2)); nlinarith)
  have he2 : Real.exp (-(k : ℝ) / (17 * z.im ^ 2)) ≤ Real.exp (-α * (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hz_sq : z.im ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ z.im_pos.le hzY 2
    have hdiv : (k : ℝ) / (17 * Y ^ 2) ≤ (k : ℝ) / (17 * z.im ^ 2) :=
      div_le_div_of_nonneg_left hk_pos.le (by positivity [z.im_pos]) (by linarith)
    have hα_r : α ≤ 1 / (17 * Y ^ 2) := min_le_right _ _
    have hα_le : α * (k : ℝ) ≤ (k : ℝ) / (17 * Y ^ 2) := by
      linarith [mul_le_mul_of_nonneg_right hα_r hk_pos.le,
        show (1 / (17 * Y ^ 2)) * (k : ℝ) = (k : ℝ) / (17 * Y ^ 2) by ring]
    rw [neg_div]; linarith
  have herr : C_b * ((k : ℝ) * Real.exp (-c_b * δ ^ 2 * (k : ℝ)) +
      z.im * (k : ℝ) * Real.exp (-(k : ℝ) / (17 * z.im ^ 2))) ≤ (1 / 64 : ℝ) * (k : ℝ) := by
    calc C_b * ((k : ℝ) * Real.exp (-c_b * δ ^ 2 * (k : ℝ)) +
          z.im * (k : ℝ) * Real.exp (-(k : ℝ) / (17 * z.im ^ 2)))
        ≤ C_b * ((k : ℝ) * Real.exp (-α * (k : ℝ)) +
            Y * (k : ℝ) * Real.exp (-α * (k : ℝ))) := by gcongr
      _ = C_b * (1 + Y) * (k : ℝ) * Real.exp (-α * (k : ℝ)) := by ring
      _ ≤ C_b * (1 + Y) / α :=
          (mul_le_mul_of_nonneg_left hexp_α (by positivity)).trans_eq
            (by field_simp [hk_pos.ne', hα_pos.ne'])
      _ ≤ (1 / 64 : ℝ) * (k : ℝ) := by rw [div_le_iff₀ hα_pos]; linarith
  have hmain : (3 / 64 : ℝ) * (k : ℝ) ≤ ((k : ℝ) - 1) / (4 * Real.pi) :=
    (by ring : (3 / 64 : ℝ) * (k : ℝ) = ((3 / 4 : ℝ) * (k : ℝ)) / 16).trans_le
      ((div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans
        (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [Real.pi_lt_four])))
  have hk4 : 4 ≤ k := by have := le_max_left 12 (⌈64 * C_b * (1 + Y) / α⌉₊ + 1); omega
  linarith [(abs_le.mp (hsum hk hk4 hB hδ0 hδ1 z hz)).1]

private lemma lpNormOn_le_max_vol_mul_supNormOn {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 1 ≤ p) :
    lpNormOn p K (normalizedCuspForm k f) ≤
      max 1 ((volume : Measure ℍ).real K) * supNormOn K (normalizedCuspForm k f) := by
  have hp0 : 0 < p := by linarith
  have hvol_lt : (volume : Measure ℍ) K < ⊤ :=
    lt_of_le_of_lt (measure_mono hK_fd) ModularGroup.volume_fd_lt_top
  obtain ⟨B_f, _, hBf⟩ := exists_bound_normalizedCuspForm k f
  refine lpNormOn_le_max_vol_mul_of_norm_le hK hK_fd hp (supNormOn_nonneg K _)
    (IntegrableOn.of_bound hvol_lt
      (((continuous_normalizedCuspForm k f).norm).rpow_const
        fun _ ↦ Or.inr hp0.le).aestronglyMeasurable
      (B_f ^ p) (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hBf z) hp0.le))
    fun _ hz ↦ norm_normalizedCuspForm_le_supNormOn hz

/-- Expected $L^p$ norm lower bound at $p = \eta \log k$ on compact subsets `K ⊆ ModularGroup.fd`
of positive hyperbolic area: for sufficiently small fixed $\eta > 0$ and large even weights $k$,
$\mathbb{E}[\|h_k\|_{\eta \log k, K}] \ge c \sqrt{\log k}$. -/
theorem exists_eta_expectation_lpNormOn_compact_ge {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) (hvol : 0 < (volume : Measure ℍ) K) :
    ∃ η > 0, ∃ k₀ ≥ 12, ∃ c > 0, ∀ {k : ℕ}, Even k → k₀ ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
        2 ≤ η * Real.log k ∧
        c * Real.sqrt (Real.log k) ≤
          ∫ u, lpNormOn (η * Real.log k) K (normalizedRandomCuspForm k B u)
            ∂sphereProb (dimCuspForm k) := by
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hvol_K'⟩ := exists_pos_volume_inter_bulkDomain hK_fd hvol
  obtain ⟨Y, hY2, hKY⟩ := subset_fdTrunc_of_isCompact hK hK_fd
  obtain ⟨k₁, hk₁_12, hbulk⟩ := exists_weight_bulk_sum_ge hδ0 hδ1 hY2
  obtain ⟨c_γ, hc_γ, hγ_lo⟩ := mul_sqrt_le_exactGammaFactor
  obtain ⟨C_lp, hC_lp, hthm_lp⟩ := thm_expectation_lpNorm_compact hK hK_fd
  set K' : Set ℍ := K ∩ bulkDomain δ
  have hK'_meas : MeasurableSet K' := hK.measurableSet.inter (measurableSet_bulkDomain δ)
  have hK'_lt_top : (volume : Measure ℍ) K' < ⊤ :=
    lt_of_le_of_lt (measure_mono (inter_subset_left.trans hK_fd)) ModularGroup.volume_fd_lt_top
  set v₀ : ℝ := (volume : Measure ℍ).real K'
  have hv₀_pos : 0 < v₀ := by
    dsimp only [v₀]; rw [Measure.real_def]; exact ENNReal.toReal_pos hvol_K'.ne' hK'_lt_top.ne
  let η : ℝ := min (1 / 13) (c_γ / (8 * C_lp))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  let p₀ : ℝ := max 2 (|Real.log v₀| / Real.log 2 + 1)
  let k₀ : ℕ := max k₁ ⌈Real.exp (p₀ / η)⌉₊
  refine ⟨η, hη_pos, k₀, hk₁_12.trans (le_max_left _ _), (c_γ / 8) * Real.sqrt η, by positivity,
    fun {k} hk hk_ge hk14 {B} hB ↦ ?_⟩
  have hk₁_le : k₁ ≤ k := (le_max_left k₁ _).trans hk_ge
  have hk12 : 12 ≤ k := hk₁_12.trans hk₁_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  set p : ℝ := η * Real.log k
  have hp₀_le : p₀ ≤ p := by
    have hexp_le : Real.exp (p₀ / η) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right k₁ _).trans hk_ge)
    have hlog_le := (Real.log_exp (p₀ / η)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp_le)
    rwa [div_le_iff₀ hη_pos, mul_comm] at hlog_le
  have hp2 : 2 ≤ p := (le_max_left 2 _).trans hp₀_le
  have hp_pos : 0 < p := by linarith
  have hp_le_2N : p ≤ 2 * (dimCuspForm k : ℝ) := by
    have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    calc p ≤ (1 / 13) * Real.log k := mul_le_mul_of_nonneg_right (min_le_left _ _)
          (zero_le_two.trans (two_lt_log_of_twelve_le hk12).le)
      _ ≤ 2 * ((k : ℝ) / 26) :=
          (mul_le_mul_of_nonneg_left hlog_le_k (by norm_num)).trans_eq (by ring)
      _ ≤ 2 * (dimCuspForm k : ℝ) :=
          mul_le_mul_of_nonneg_left (div_26_le_dimCuspForm hk hk12 hk14) zero_le_two
  have hcov_ge : ∀ z ∈ K', (1 / 2 : ℝ) ≤ Real.sqrt (covarDiag k B z) := fun z hz ↦ by
    have hsum_z := hbulk hk hk₁_le hB z hz.2 ((mem_fdTrunc_iff Y z).mp (hKY hz.1)).2
    have hinv : 12 / (k : ℝ) ≤ 1 / (dimCuspForm k : ℝ) := by
      rw [div_le_div_iff₀ hk_pos (Nat.cast_pos.mpr hN)]; linarith [dimCuspForm_le_div_twelve hk]
    refine Real.le_sqrt_of_sq_le ?_; rw [covarDiag_eq_sum]
    exact (by norm_num : ((1 / 2 : ℝ) ^ 2) ≤ 3 / 8).trans
      ((by field_simp [hk_pos.ne']; ring :
          (3 / 8 : ℝ) = (12 / (k : ℝ)) * ((1 / 32 : ℝ) * (k : ℝ))).trans_le
        (mul_le_mul hinv hsum_z (by positivity) (by positivity)))
  have hlp_cov_ge : (1 / 4 : ℝ) ≤ lpNormOn p K (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) := by
    have hnorm_eq : ∀ z : ℍ, ‖(Real.sqrt (covarDiag k B z) : ℂ)‖ ^ p =
        Real.sqrt (covarDiag k B z) ^ p := fun z ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hint_K := (integrableOn_sqrt_covarDiag_rpow_of_subset_fd k B hp_pos.le hK_fd).congr_fun
      (fun z _ ↦ (hnorm_eq z).symm) hK.measurableSet
    have hint_lo : v₀ * (1 / 2 : ℝ) ^ p ≤
        ∫ z in K, ‖(Real.sqrt (covarDiag k B z) : ℂ)‖ ^ p ∂(volume : Measure ℍ) :=
      (setIntegral_const ((1 / 2 : ℝ) ^ p)).symm.trans_le
        ((setIntegral_mono_on (integrableOn_const hK'_lt_top.ne)
            (hint_K.mono_set inter_subset_left) hK'_meas fun z hz ↦ by
              rw [hnorm_eq z]; exact Real.rpow_le_rpow (by norm_num) (hcov_ge z hz) hp_pos.le).trans
          (setIntegral_mono_set hint_K
            (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Filter.Eventually.of_forall inter_subset_left)))
    have hrpow := Real.rpow_le_rpow (by positivity) hint_lo (one_div_nonneg.mpr hp_pos.le)
    rw [Real.mul_rpow hv₀_pos.le (by positivity), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, ← lpNormOn_def] at hrpow
    have hneg_log : -Real.log 2 ≤ Real.log v₀ * (1 / p) := by
      have hp_abs : |Real.log v₀| / Real.log 2 ≤ p := by
        linarith [le_max_right 2 (|Real.log v₀| / Real.log 2 + 1)]
      rw [mul_one_div, le_div_iff₀ hp_pos]
      linarith [(div_le_iff₀ (Real.log_pos one_lt_two)).mp hp_abs, neg_le_abs (Real.log v₀)]
    have hv₀_p : (1 / 2 : ℝ) ≤ v₀ ^ (1 / p) :=
      (by rw [Real.exp_neg, Real.exp_log zero_lt_two]; norm_num :
          (1 / 2 : ℝ) = Real.exp (-Real.log 2)).trans_le
        ((Real.exp_le_exp.mpr hneg_log).trans_eq (Real.rpow_def_of_pos hv₀_pos (1 / p)).symm)
    linarith [mul_le_mul_of_nonneg_right hv₀_p (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have herr_le : C_lp * Real.sqrt p / (k : ℝ) ^ (1 / p) ≤ (c_γ / 8) * Real.sqrt p := by
    have hlog_ne : Real.log (k : ℝ) ≠ 0 := (zero_lt_two.trans (two_lt_log_of_twelve_le hk12)).ne'
    have hk_pow : (k : ℝ) ^ (1 / p) = Real.exp (1 / η) := by
      rw [Real.rpow_def_of_pos hk_pos]; congr 1; dsimp only [p]; field_simp [hη_pos.ne', hlog_ne]
    have hinv : 8 * C_lp / c_γ ≤ 1 / η := by
      rw [div_le_div_iff₀ hc_γ hη_pos]
      linarith [(le_div_iff₀ (by positivity : 0 < 8 * C_lp)).mp
        (min_le_right (1 / 13) (c_γ / (8 * C_lp)))]
    have hexp_ge : 8 * C_lp / c_γ ≤ Real.exp (1 / η) :=
      hinv.trans (by linarith [Real.add_one_le_exp (1 / η)])
    have hdiv : C_lp / Real.exp (1 / η) ≤ c_γ / 8 := by
      rw [div_le_iff₀ (Real.exp_pos _)]; linarith [(div_le_iff₀ hc_γ).mp hexp_ge]
    rw [hk_pow, show C_lp * Real.sqrt p / Real.exp (1 / η) =
        (C_lp / Real.exp (1 / η)) * Real.sqrt p by ring]
    exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
  have hmain_lo := (abs_le.mp (hthm_lp hk hk12 hk14 hB hp2)).1
  rw [mul_assoc, ← exactGammaFactor_apply] at hmain_lo
  have hprod_ge : (c_γ / 4) * Real.sqrt p ≤
      lpNormOn p K (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
        exactGammaFactor (dimCuspForm k) p :=
    (by ring : (c_γ / 4) * Real.sqrt p = (1 / 4) * (c_γ * Real.sqrt p)).trans_le
      (mul_le_mul hlp_cov_ge (hγ_lo hN hp2 hp_le_2N) (by positivity) (lpNormOn_nonneg _ _ _))
  have hsp_eq : (c_γ / 8) * Real.sqrt η * Real.sqrt (Real.log k) = (c_γ / 8) * Real.sqrt p := by
    dsimp only [p]; rw [Real.sqrt_mul hη_pos.le, mul_assoc]
  exact ⟨hp2, by linarith⟩

/-- Expected supremum lower bound on compact subsets `K ⊆ ModularGroup.fd` of positive hyperbolic
area: there exists `c₀ > 0` depending only on `K` such that
$c_0 \sqrt{\log k} \le \mathbb{E}[\sup_{z \in K} |h_k(z)|]$ for all even `k ≥ 12` (`k ≠ 14`) and
all Petersson-orthonormal bases `B`. -/
theorem thm_compact_sup_expectation_lower {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) (hvol : 0 < (volume : Measure ℍ) K) :
    ∃ c₀ > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      c₀ * Real.sqrt (Real.log k) ≤
        ∫ u, supNormOn K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k) := by
  obtain ⟨η, hη_pos, k₀, hk₀_12, c_lp, hc_lp, hlp_ge⟩ :=
    exists_eta_expectation_lpNormOn_compact_ge hK hK_fd hvol
  have hvol_lt : (volume : Measure ℍ) K < ⊤ :=
    lt_of_le_of_lt (measure_mono hK_fd) ModularGroup.volume_fd_lt_top
  let M_vol : ℝ := max 1 ((volume : Measure ℍ).real K)
  have hM_pos : 0 < M_vol := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let q : ℕ → ℝ := fun k ↦
    (∫ u, supNormOn K (normalizedRandomCuspForm k (peterssonBasis k) u)
      ∂sphereProb (dimCuspForm k)) / Real.sqrt (Real.log k)
  obtain ⟨c₀, hc₀_pos, hc₀_hi, hc₀_lo⟩ := exists_pos_min_of_admissible (k₀ := k₀)
    (div_pos hc_lp hM_pos) (q := q) fun {k} hk_even hk12 _ hk14 ↦ by
      have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) :=
        isProbabilityMeasure_sphereProb ((dimCuspForm_pos_iff hk_even).mpr ⟨hk12, hk14⟩)
      obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_lower_bound_supNormOn_sphere hK hvol hk_even hk12
        hk14 (peterssonBasis_isPeterssonONB k)
      have hge := integral_mono (integrable_const m)
        (integrable_supNormOn_sphere k (peterssonBasis k) K) hm_le
      rw [integral_const, probReal_univ, one_smul] at hge
      exact div_pos (hm_pos.trans_le hge)
        (Real.sqrt_pos.mpr (zero_lt_two.trans (two_lt_log_of_twelve_le hk12)))
  refine ⟨c₀, hc₀_pos, fun {k} hk hk12 hk14 {B} hB ↦ ?_⟩
  have hlog_pos : 0 < Real.sqrt (Real.log k) :=
    Real.sqrt_pos.mpr (zero_lt_two.trans (two_lt_log_of_twelve_le hk12))
  rcases le_or_gt k₀ k with hk_hi | hk_lo
  · obtain ⟨hp2, hlp_lo⟩ := hlp_ge hk hk_hi hk14 hB
    have hint_lp : Integrable
        (fun u ↦ lpNormOn (η * Real.log k) K (normalizedRandomCuspForm k B u))
        (sphereProb (dimCuspForm k)) :=
      (continuous_lpNormOn_normalizedRandomCuspForm k B (by linarith : 0 < η * Real.log k)
        hvol_lt).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcmp := (integral_mono hint_lp ((integrable_supNormOn_sphere k B K).const_mul M_vol)
      fun u ↦ by
        rw [normalizedRandomCuspForm_def]
        exact lpNormOn_le_max_vol_mul_supNormOn hK hK_fd _ (by linarith)).trans_eq
      (integral_const_mul _ _)
    have hasymp : (c_lp / M_vol) * Real.sqrt (Real.log k) ≤
        ∫ u, supNormOn K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]; linarith [hlp_lo.trans hcmp]
    exact (mul_le_mul_of_nonneg_right hc₀_hi hlog_pos.le).trans hasymp
  · rw [integral_supNormOn_indep_of_ONB hB (peterssonBasis_isPeterssonONB k) K]
    exact (mul_le_mul_of_nonneg_right (hc₀_lo hk hk12 hk_lo hk14) hlog_pos.le).trans_eq
      (div_mul_cancel₀ _ hlog_pos.ne')

end CompactLowerBound

/-! ### 4. Principal Compact Results: Expectation, Median, and Exponential Concentration -/

section PrincipalCompactResults

private lemma sphereProb_supNormOn_lt_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (D' : Set ℍ) (t : ℝ) :
    (sphereProb (dimCuspForm k)).real
        {u | supNormOn D' (normalizedRandomCuspForm k B₁ u) < t} =
      (sphereProb (dimCuspForm k)).real
        {u | supNormOn D' (normalizedRandomCuspForm k B₂ u) < t} := by
  have hmap := congrArg (fun μ : Measure ℝ ↦ (μ (Set.Iio t)).toReal)
    (supNormOn_law_indep_of_ONB hB₁ hB₂ D')
  rwa [Measure.map_apply (measurable_supNormOn_normalizedRandomCuspForm k B₁ D') measurableSet_Iio,
    Measure.map_apply (measurable_supNormOn_normalizedRandomCuspForm k B₂ D') measurableSet_Iio]
    at hmap

/-- Principal compact supremum theorem: for any compact `K ⊆ ModularGroup.fd` of positive
hyperbolic area, there exist constants `0 < c₀ < c₁`, `C_K > 0`, and `c > 0` depending only on `K`
such that for all even `k ≥ 12` (`k ≠ 14`), Petersson-orthonormal bases `B`, and medians `μ_k` of
`supNormOn K (normalizedRandomCuspForm k B ·)`:
1. $c_0 \sqrt{\log k} \le \mathbb{E}[\mathcal{M}_k] \le c_1 \sqrt{\log k}$,
2. $|\mu_k - \mathbb{E}[\mathcal{M}_k]| \le C_K$, and
3. $\mathbb{P}(|\mathcal{M}_k - \mu_k| > r) \le 2 e^{-c r^2}$ for all $r > 0$. -/
theorem thm_mean_mag_exp_conc {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) (hvol : 0 < (volume : Measure ℍ) K) :
    ∃ c₀ c₁ C_K c : ℝ, 0 < c₀ ∧ c₀ < c₁ ∧ 0 < C_K ∧ 0 < c ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
        (c₀ * Real.sqrt (Real.log k) ≤
            ∫ u, supNormOn K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k) ∧
          ∫ u, supNormOn K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k) ≤
            c₁ * Real.sqrt (Real.log k)) ∧
        ∀ {μ_k : ℝ},
          IsMedian (sphereProb (dimCuspForm k))
            (fun u ↦ supNormOn K (normalizedRandomCuspForm k B u)) μ_k →
          |μ_k - ∫ u, supNormOn K (normalizedRandomCuspForm k B u)
              ∂sphereProb (dimCuspForm k)| ≤ C_K ∧
            ∀ {r : ℝ}, 0 < r →
              (sphereProb (dimCuspForm k)).real
                  {u | r < |supNormOn K (normalizedRandomCuspForm k B u) - μ_k|} ≤
                2 * Real.exp (-c * r ^ 2) := by
  obtain ⟨c₀, hc₀_pos, hlo⟩ := thm_compact_sup_expectation_lower hK hK_fd hvol
  obtain ⟨c₁_raw, _, hhi⟩ := thm_compact_sup_expectation_upper hK hK_fd
  obtain ⟨C_K, c, hCK_pos, hc_pos, hconc⟩ := thm_compact_sup_concentration hK hK_fd
  refine ⟨c₀, max c₁_raw (c₀ + 1), C_K, c, hc₀_pos,
    lt_of_lt_of_le (by linarith) (le_max_right _ _), hCK_pos, hc_pos,
    fun {k} hk hk12 hk14 {B} hB ↦ ⟨⟨hlo hk hk12 hk14 hB, (hhi hk hk12 hk14 hB).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩, fun {μ_k} hm ↦ ?_⟩⟩
  obtain ⟨hgap, htail⟩ := hconc hk hk12 hk14 hB hm
  rw [abs_sub_comm] at hgap; exact ⟨hgap, htail⟩

/-- Two-sided sub-Gaussian tail decay of the compact supremum around multiples of $\sqrt{\log k}$:
for any compact `K ⊆ ModularGroup.fd` of positive hyperbolic area, there exist `0 < c₀ < c₁` and
`c > 0` depending only on `K` such that for all even `k ≥ 12` (`k ≠ 14`), Petersson-orthonormal
bases `B`, and `r > 0`, both $\mathbb{P}(\mathcal{M}_k > c_1 \sqrt{\log k} + r)$ and
$\mathbb{P}(\mathcal{M}_k < c_0 \sqrt{\log k} - r)$ are bounded by $2 e^{-c r^2}$. -/
theorem cor_exp_decay_prob {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) (hvol : 0 < (volume : Measure ℍ) K) :
    ∃ c₀ c₁ c : ℝ, 0 < c₀ ∧ c₀ < c₁ ∧ 0 < c ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {r : ℝ}, 0 < r →
        (sphereProb (dimCuspForm k)).real
            {u | c₁ * Real.sqrt (Real.log k) + r <
              supNormOn K (normalizedRandomCuspForm k B u)} ≤
          2 * Real.exp (-c * r ^ 2) ∧
        (sphereProb (dimCuspForm k)).real
            {u | supNormOn K (normalizedRandomCuspForm k B u) <
              c₀ * Real.sqrt (Real.log k) - r} ≤
          2 * Real.exp (-c * r ^ 2) := by
  obtain ⟨c₀_thm, c₁_thm, C_K, c, hc₀_pos, hc₀₁, hCK_pos, hc_pos, hmain⟩ :=
    thm_mean_mag_exp_conc hK hK_fd hvol
  let k₀ : ℕ := max 12 ⌈Real.exp ((2 * C_K / c₀_thm) ^ 2)⌉₊
  let infSphere : ℕ → ℝ := fun k ↦
    sInf (Set.range fun u : SphereSample (dimCuspForm k) ↦
      supNormOn K (normalizedRandomCuspForm k (peterssonBasis k) u))
  have hinf_pos : ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      0 < infSphere k ∧ ∀ u, infSphere k ≤
        supNormOn K (normalizedRandomCuspForm k (peterssonBasis k) u) := fun {k} hk hk12 hk14 ↦ by
    have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
    have : Nonempty (SphereSample (dimCuspForm k)) :=
      ⟨⟨EuclideanSpace.single (Sum.inl ⟨0, hN⟩) 1, by simp⟩⟩
    obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_lower_bound_supNormOn_sphere hK hvol hk hk12 hk14
      (peterssonBasis_isPeterssonONB k)
    refine ⟨hm_pos.trans_le (le_csInf (Set.range_nonempty _) ?_), fun u ↦
      csInf_le ⟨0, ?_⟩ ⟨u, rfl⟩⟩
    · rintro _ ⟨u, rfl⟩; exact hm_le u
    · rintro _ ⟨v, rfl⟩; exact supNormOn_nonneg _ _
  obtain ⟨c₀, hc₀, hc₀_hi, hc₀_lo⟩ := exists_pos_min_of_admissible (k₀ := k₀)
    (by positivity : 0 < c₀_thm / 2) (q := fun k ↦ infSphere k / Real.sqrt (Real.log k))
    fun {k} hk_e hk12 _ hk14 ↦ div_pos (hinf_pos hk_e hk12 hk14).1
      (Real.sqrt_pos.mpr (zero_lt_two.trans (two_lt_log_of_twelve_le hk12)))
  have hlog12_pos : 0 < Real.sqrt (Real.log (12 : ℝ)) :=
    Real.sqrt_pos.mpr (zero_lt_two.trans (two_lt_log_of_twelve_le (le_rfl : 12 ≤ 12)))
  let c₁ : ℝ := max (c₁_thm + C_K / Real.sqrt (Real.log (12 : ℝ))) (c₀ + 1)
  refine ⟨c₀, c₁, c, hc₀, lt_of_lt_of_le (by linarith) (le_max_right _ _), hc_pos,
    fun {k} hk hk12 hk14 {B} hB {r} hr ↦ ?_⟩
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) :=
    isProbabilityMeasure_sphereProb ((dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩)
  obtain ⟨μ_k, hμ_k⟩ := exists_isMedian (sphereProb (dimCuspForm k))
    (measurable_supNormOn_normalizedRandomCuspForm k B K)
  obtain ⟨⟨hE_lo, hE_hi⟩, hmed⟩ := hmain hk hk12 hk14 hB
  obtain ⟨hgap, htail⟩ := hmed hμ_k
  have hk_r : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
  have hlog_mono : Real.sqrt (Real.log (12 : ℝ)) ≤ Real.sqrt (Real.log k) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) hk_r)
  have hlog_pos : 0 < Real.sqrt (Real.log k) := lt_of_lt_of_le hlog12_pos hlog_mono
  refine ⟨?_, ?_⟩
  · have hCK_le : C_K ≤ (C_K / Real.sqrt (Real.log (12 : ℝ))) * Real.sqrt (Real.log k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog12_pos]
      exact mul_le_mul_of_nonneg_left hlog_mono hCK_pos.le
    have hμ_hi : μ_k ≤ c₁ * Real.sqrt (Real.log k) :=
      (by linarith [(abs_le.mp hgap).2, hE_hi, hCK_le] :
          μ_k ≤ (c₁_thm + C_K / Real.sqrt (Real.log (12 : ℝ))) * Real.sqrt (Real.log k)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le)
    refine (measureReal_mono fun u hu ↦ ?_).trans (htail hr)
    have hu' := Set.mem_ofPred_eq.mp hu
    exact Set.mem_ofPred_eq.mpr
      ((by linarith : r < supNormOn K (normalizedRandomCuspForm k B u) - μ_k).trans_le
        (le_abs_self _))
  · rcases le_or_gt k₀ k with hk_hi | hk_lo
    · have hexp_le : Real.exp ((2 * C_K / c₀_thm) ^ 2) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 12 _).trans hk_hi)
      have hsq_le := (Real.log_exp ((2 * C_K / c₀_thm) ^ 2)).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) hexp_le)
      have hCK_le : C_K ≤ (c₀_thm / 2) * Real.sqrt (Real.log k) := by
        linarith [(div_le_iff₀ hc₀_pos).mp (Real.le_sqrt_of_sq_le hsq_le)]
      have hμ_lo : c₀ * Real.sqrt (Real.log k) ≤ μ_k :=
        (mul_le_mul_of_nonneg_right hc₀_hi hlog_pos.le).trans
          (by linarith [(abs_le.mp hgap).1, hE_lo, hCK_le])
      refine (measureReal_mono fun u hu ↦ ?_).trans (htail hr)
      have hu' := Set.mem_ofPred_eq.mp hu
      exact Set.mem_ofPred_eq.mpr
        ((by linarith : r < μ_k - supNormOn K (normalizedRandomCuspForm k B u)).trans_le
          (by rw [abs_sub_comm]; exact le_abs_self _))
    · have hbound : c₀ * Real.sqrt (Real.log k) ≤ infSphere k :=
        (mul_le_mul_of_nonneg_right (hc₀_lo hk hk12 hk_lo hk14) hlog_pos.le).trans_eq
          (div_mul_cancel₀ _ hlog_pos.ne')
      have hempty : {u | supNormOn K (normalizedRandomCuspForm k (peterssonBasis k) u) <
          c₀ * Real.sqrt (Real.log k) - r} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        linarith [(hinf_pos hk hk12 hk14).2 u]
      rw [sphereProb_supNormOn_lt_indep_of_ONB hB (peterssonBasis_isPeterssonONB k) K _,
        hempty, measureReal_empty]
      positivity

end PrincipalCompactResults

/-! ### 5. Sarnak's Compact Optimality Bound -/

section SarnakCompactOptimality

private lemma peterssonInnerFd_sum_smul {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    (c : Fin (dimCuspForm k) → ℂ) (i : Fin (dimCuspForm k)) :
    CuspForm.peterssonInnerFd (B i) (∑ j, c j • B j) = c i := by
  have hsum : ∀ s : Finset (Fin (dimCuspForm k)),
      CuspForm.peterssonInnerFd (B i) (∑ j ∈ s, c j • B j) =
        ∑ j ∈ s, c j * CuspForm.peterssonInnerFd (B i) (B j) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, CuspForm.peterssonInnerFd_add_right,
        CuspForm.peterssonInnerFd_smul_right, ih]
  rw [hsum]; simp [hB i]

/-- Deterministic compact optimality bound: for any compact subset `K ⊆ ModularGroup.fd` of
positive hyperbolic area, there exists `c_K > 0` depending only on `K` such that for every even
weight `k ≥ 12` (`k ≠ 14`), some nonzero cusp form `f` satisfies
$c_K \sqrt{k} \|f\|_2 \le \sup_{z \in K} y^{k/2} |f(z)|$. -/
theorem exists_cuspForm_supNormOn_compact_ge {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) (hvol : 0 < (volume : Measure ℍ) K) :
    ∃ c_K > 0, ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∃ f : CuspForm 𝒮ℒ (k : ℤ), f ≠ 0 ∧
        c_K * Real.sqrt k * peterssonNorm f ≤ supNormOn K (normalizedCuspForm k f) := by
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hvol_K'⟩ := exists_pos_volume_inter_bulkDomain hK_fd hvol
  obtain ⟨Y, hY2, hKY⟩ := subset_fdTrunc_of_isCompact hK hK_fd
  obtain ⟨k₁, hk₁_12, hbulk⟩ := exists_weight_bulk_sum_ge hδ0 hδ1 hY2
  obtain ⟨z₀, hz₀_K, hz₀_bulk⟩ := nonempty_of_measure_ne_zero hvol_K'.ne'
  have hz₀_Y : z₀.im ≤ Y := ((mem_fdTrunc_iff Y z₀).mp (hKY hz₀_K)).2
  let r_fn : ℕ → ℝ := fun k ↦
    if hN : 1 ≤ dimCuspForm k then
      supNormOn K (normalizedCuspForm k (peterssonBasis k ⟨0, hN⟩)) / Real.sqrt k
    else 1
  obtain ⟨c_K, hc_K, hc_hi, hc_lo⟩ := exists_pos_min_of_admissible (k₀ := k₁)
    (by norm_num : (0 : ℝ) < 1 / 6) (q := r_fn) fun {k} hk_even hk12 _ hk14 ↦ by
      have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk_even).mpr ⟨hk12, hk14⟩
      have hf_ne : peterssonBasis k ⟨0, hN⟩ ≠ 0 := fun h0 ↦ by
        have h1 := peterssonBasis_isPeterssonONB k ⟨0, hN⟩ ⟨0, hN⟩; simp [h0] at h1
      dsimp only [r_fn]; simp only [hN, ↓reduceDIte]
      exact div_pos (supNormOn_pos_of_ne_zero hK hvol hf_ne)
        (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k)))
  refine ⟨c_K, hc_K, fun {k} hk hk12 hk14 ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  rcases le_or_gt k₁ k with hk_hi | hk_lo
  · let B₀ := peterssonBasis k
    have hB₀ : IsPeterssonONB B₀ := peterssonBasis_isPeterssonONB k
    let c : Fin (dimCuspForm k) → ℂ := fun j ↦ star (normalizedCuspForm k (B₀ j) z₀)
    let f : CuspForm 𝒮ℒ (k : ℤ) := ∑ j, c j • B₀ j
    set W : ℝ := ∑ j, ‖normalizedCuspForm k (B₀ j) z₀‖ ^ 2
    have hW_lo : (1 / 32 : ℝ) * (k : ℝ) ≤ W := hbulk hk hk_hi hB₀ z₀ hz₀_bulk hz₀_Y
    have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_lo
    have hnorm : peterssonNorm f = Real.sqrt W := by
      rw [peterssonNorm_def, hB₀.peterssonNormSq_eq_sum f]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [peterssonInnerFd_sum_smul hB₀ c i, norm_star]
    have hf_ne : f ≠ 0 := fun hf0 ↦ by
      rw [hf0, peterssonNorm_zero] at hnorm; linarith [Real.sqrt_pos.mpr hW_pos]
    have heval : normalizedCuspForm k f z₀ = (W : ℂ) := by
      dsimp only [f, W]; rw [normalizedCuspForm_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [normalizedCuspForm_smul]; dsimp only [c]
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hnorm_ge : (1 / 6 : ℝ) * Real.sqrt k ≤ peterssonNorm f := by
      rw [hnorm]; refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, Real.sq_sqrt hk_pos.le]; linarith
    refine ⟨f, hf_ne, ?_⟩
    calc c_K * Real.sqrt k * peterssonNorm f
        ≤ peterssonNorm f * peterssonNorm f :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hc_hi hsk_pos.le).trans hnorm_ge)
            (peterssonNorm_nonneg f)
      _ = ‖normalizedCuspForm k f z₀‖ := by
          rw [hnorm, Real.mul_self_sqrt hW_pos.le, heval, Complex.norm_real,
            Real.norm_of_nonneg hW_pos.le]
      _ ≤ supNormOn K (normalizedCuspForm k f) := norm_normalizedCuspForm_le_supNormOn hz₀_K
  · have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
    let f₀ : CuspForm 𝒮ℒ (k : ℤ) := peterssonBasis k ⟨0, hN⟩
    have hnorm_f₀ : peterssonNorm f₀ = 1 := by
      rw [peterssonNorm_def, peterssonNormSq_def]
      have h1 := peterssonBasis_isPeterssonONB k ⟨0, hN⟩ ⟨0, hN⟩
      simp only [↓reduceIte] at h1; rw [h1, Complex.one_re, Real.sqrt_one]
    have hf₀_ne : f₀ ≠ 0 := fun hf0 ↦ by
      rw [hf0, peterssonNorm_zero] at hnorm_f₀; norm_num at hnorm_f₀
    have hr_eq : r_fn k = supNormOn K (normalizedCuspForm k f₀) / Real.sqrt k := by
      dsimp only [r_fn, f₀]; simp only [hN, ↓reduceDIte]
    refine ⟨f₀, hf₀_ne, ?_⟩
    rw [hnorm_f₀, mul_one]
    exact (mul_le_mul_of_nonneg_right (hc_lo hk hk12 hk_lo hk14) hsk_pos.le).trans_eq
      (by rw [hr_eq, div_mul_cancel₀ _ hsk_pos.ne'])

end SarnakCompactOptimality

end Papers.arxiv_2508_16813
