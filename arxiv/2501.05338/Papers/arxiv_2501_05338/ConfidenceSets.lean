module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Kaplan, Wei Zhao, "Comparing
   latent inequality with ordinal data", arXiv:2501.05338 (v1),
   https://arxiv.org/abs/2501.05338, DOI: https://doi.org/10.1093/ectj/utac030. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2501_05338.Identification

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Cdf
import PaperLib.Statistics.Nonparametric.EmpiricalCdf

/-!
# Inner Confidence Sets and Asymptotic Normality of Empirical Ordinal CDFs

This module formalizes the inner confidence set constructions and deterministic coverage-inclusion
theorems of Section 3, together with Proposition 3.1 (multivariate central limit theorem and
covariance estimator consistency for i.i.d. ordinal samples) from Kaplan and Zhao (2023),
*Comparing latent inequality with ordinal data*
(`arXiv:2501.05338v1`, *The Econometrics Journal* 26, 189–214).

## Main declarations

- `Papers.arxiv_2501_05338.stdNormalCdf` and
  `Papers.arxiv_2501_05338.stdNormalQuantile`: standard normal cumulative distribution function
  $\Phi$ and quantile function $z_p$, with strict monotonicity, continuity, exact inversion,
  and reflection symmetry $z_{1 - p} = -z_p$.
- `Papers.arxiv_2501_05338.innerCSBetween`,
  `Papers.arxiv_2501_05338.innerCSBetween_subset`, and
  `Papers.arxiv_2501_05338.innerCSBetween_latent_quantile_gt`: Method 3.1, proving that
  simultaneous coverage of $\hat{C}^U_{X(j)}$ and $\hat{C}^L_{Y(j)}$ implies
  $\hat{\mathcal{T}}_X \subseteq \mathcal{T}_X$.
- `Papers.arxiv_2501_05338.innerCSWithinFixed` and
  `Papers.arxiv_2501_05338.innerCSWithinFixed_subset`: Method 3.2, proving that simultaneous
  coverage of the four endpoint limits at $(j, k)$ implies
  $\hat{\mathcal{T}}_{Xj} \times \hat{\mathcal{T}}_{Yk} \subseteq
  \mathcal{T}_{Xj} \times \mathcal{T}_{Yk}$.
- `Papers.arxiv_2501_05338.withinTargetAllSet`,
  `Papers.arxiv_2501_05338.innerCSWithinAll`,
  `Papers.arxiv_2501_05338.withinTargetAllSet_eq_singleCrossing_prod`, and
  `Papers.arxiv_2501_05338.innerCSWithinAll_subset`: Method 3.3, proving two-sided simultaneous
  coverage implies $\hat{\mathcal{T}} \subseteq \mathcal{T}$.
- `Papers.arxiv_2501_05338.ordinalCovMatrix`,
  `Papers.arxiv_2501_05338.empiricalOrdinalCdf`,
  `Papers.arxiv_2501_05338.empiricalOrdinalCov`,
  `Papers.arxiv_2501_05338.empiricalOrdinalCdf_tendstoInDistribution`, and
  `Papers.arxiv_2501_05338.empiricalOrdinalCov_tendstoInMeasure`: Proposition 3.1, proving
  multivariate asymptotic normality of the empirical ordinal CDF vector and consistency in
  probability of the plug-in covariance matrix under i.i.d. sampling.

## Source correspondence

From `Kaplan_Zhao_2023_ordinal_AM_arXiv.tex` (`arXiv:2501.05338v1`):

- Section 3.1 (two-category special case): `innerCSBetween_eq_special_of_J_eq_two`.
- Section 3.2, Method 3.1: `innerCSBetween`, `innerCSBetween_subset`,
  `innerCSBetween_latent_quantile_gt`.
- Section 3.2, Proposition 3.1: `ordinalCovMatrix`,
  `empiricalOrdinalCdf_tendstoInDistribution`, `empiricalOrdinalCov_tendstoInMeasure`.
- Section 3.3, Method 3.2: `innerCSWithinFixed`, `innerCSWithinFixed_subset`,
  `innerCSWithinFixed_latent_iqr_lt`.
- Section 3.4, Method 3.3: `withinTargetAllSet`, `innerCSWithinAll`,
  `withinTargetAllSet_eq_singleCrossing_prod`, `innerCSWithinAll_subset`,
  `innerCSWithinAll_latent_iqr_lt`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Matrix WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_05338

/-! ### Standard Normal CDF $\Phi$ and Quantile Function $z_p$ -/

section StandardNormal

/-- The standard normal cumulative distribution function $\Phi(x) = \mathbb{P}(Z \le x)$ for
$Z \sim \mathrm{N}(0, 1)$. -/
def stdNormalCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Unfolding identity for `stdNormalCdf`. -/
lemma stdNormalCdf_def (x : ℝ) : stdNormalCdf x = cdf (gaussianReal 0 1) x :=
  rfl

/-- The standard normal quantile function $z_p = \Phi^{-1}(p)$. -/
def stdNormalQuantile (p : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile p

/-- Unfolding identity for `stdNormalQuantile`. -/
lemma stdNormalQuantile_def (p : ℝ) : stdNormalQuantile p = (gaussianReal 0 1).quantile p :=
  rfl

/-- `stdNormalCdf` is continuous on $\mathbb{R}$ because $\mathrm{N}(0, 1)$ is atomless. -/
theorem stdNormalCdf_continuous : Continuous stdNormalCdf := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)

/-- `stdNormalCdf` is strictly increasing on $\mathbb{R}$ because the standard normal density is
everywhere strictly positive. -/
theorem stdNormalCdf_strictMono : StrictMono stdNormalCdf := by
  intro a b hab
  have hsub : stdNormalCdf b - stdNormalCdf a =
      ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x := by
    rw [stdNormalCdf_def, stdNormalCdf_def,
      ← (gaussianReal 0 1).measureReal_Ioc_eq_cdf_sub hab.le, Measure.real,
      gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc a b),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  have hpos : 0 < ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x)
      (integrable_gaussianPDFReal 0 1).integrableOn]
    have hsupp : Function.support (gaussianPDFReal 0 1) ∩ Set.Ioc a b = Set.Ioc a b := by
      ext x
      simp [(gaussianPDFReal_pos 0 1 x one_ne_zero).ne']
    rw [hsupp, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  linarith

/-- For every $p \in (0, 1)$, $\Phi(z_p) = p$. -/
@[simp]
theorem stdNormalCdf_stdNormalQuantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalCdf (stdNormalQuantile p) = p := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hp0 hp1

/-- For every $x \in \mathbb{R}$, $z_{\Phi(x)} = x$. -/
@[simp]
theorem stdNormalQuantile_stdNormalCdf (x : ℝ) :
    stdNormalQuantile (stdNormalCdf x) = x := by
  have h0 : 0 < stdNormalCdf x :=
    (cdf_nonneg _ (x - 1)).trans_lt (stdNormalCdf_strictMono (by linarith))
  have h1 : stdNormalCdf x < 1 :=
    (stdNormalCdf_strictMono (by linarith : x < x + 1)).trans_le (cdf_le_one _ (x + 1))
  exact stdNormalCdf_strictMono.injective (stdNormalCdf_stdNormalQuantile h0 h1)

/-- Reflection symmetry of the standard normal CDF: $\Phi(-x) = 1 - \Phi(x)$. -/
theorem stdNormalCdf_neg (x : ℝ) : stdNormalCdf (-x) = 1 - stdNormalCdf x := by
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hmap : (gaussianReal 0 1).map (fun t : ℝ ↦ -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg : stdNormalCdf (-x) = (gaussianReal 0 1).real (Set.Ici x) := by
    rw [stdNormalCdf_def, cdf_eq_real, ← hmap,
      map_measureReal_apply measurable_neg measurableSet_Iic]
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic (-x) = Set.Ici x := by
      ext t
      rw [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff]
    rw [hpre, hmap]
  have hcompl : (gaussianReal 0 1).real (Set.Ioi x) = 1 - (gaussianReal 0 1).real (Set.Iic x) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [hneg, ← measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton x)), hcompl,
    stdNormalCdf_def, cdf_eq_real]

/-- Reflection symmetry of standard normal quantiles: $z_{1 - p} = -z_p$ for $p \in (0, 1)$. -/
theorem stdNormalQuantile_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalQuantile (1 - p) = -stdNormalQuantile p := by
  apply stdNormalCdf_strictMono.injective
  rw [stdNormalCdf_stdNormalQuantile (sub_pos.mpr hp1) (sub_lt_self 1 hp0),
    stdNormalCdf_neg, stdNormalCdf_stdNormalQuantile hp0 hp1]

/-- For $p \in (0, 1)$, $\Phi(x) \le p \iff x \le z_p$. -/
theorem stdNormalCdf_le_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    stdNormalCdf x ≤ p ↔ x ≤ stdNormalQuantile p := by
  rw [← stdNormalCdf_stdNormalQuantile hp0 hp1, stdNormalCdf_strictMono.le_iff_le]
  simp [stdNormalCdf_stdNormalQuantile hp0 hp1]

/-- For $p \in (0, 1)$, $p \le \Phi(x) \iff z_p \le x$. -/
theorem le_stdNormalCdf_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    p ≤ stdNormalCdf x ↔ stdNormalQuantile p ≤ x := by
  rw [← stdNormalCdf_stdNormalQuantile hp0 hp1, stdNormalCdf_strictMono.le_iff_le]
  simp [stdNormalCdf_stdNormalQuantile hp0 hp1]

end StandardNormal

/-! ### Finite-Sample Inner Confidence Sets (Methods 3.1, 3.2, and 3.3) -/

section InnerConfidenceSets

/-- Category-$j$ interval $(\hat{C}^U_{X(j)}, \hat{C}^L_{Y(j)}]$ of Method 3.1
(`\label{eqn:CS-general}`, `\label{meth:CS-between}`), which is automatically empty when
$\hat{C}^U_{X(j)} \ge \hat{C}^L_{Y(j)}$. -/
def innerCSBetweenCell (cUXj cLYj : ℝ) : Set ℝ :=
  Set.Ioc cUXj cLYj

/-- Inner confidence set $\hat{\mathcal{T}}_X = \bigcup_{j=1}^{J-1}
(\hat{C}^U_{X(j)}, \hat{C}^L_{Y(j)}]$ of Method 3.1 (`\label{eqn:CS-general}`,
`\label{meth:CS-between}`). -/
def innerCSBetween (J : ℕ) (cUX cLY : ℕ → ℝ) : Set ℝ :=
  ⋃ j ∈ Finset.Icc 1 (J - 1), innerCSBetweenCell (cUX j) (cLY j)

/-- Special case $J = 2$ (`\label{eqn:CS-special}`): $\hat{\mathcal{T}}_X =
(\hat{C}^U_{X(1)}, \hat{C}^L_{Y(1)}]$. -/
theorem innerCSBetween_eq_special_of_J_eq_two (cUX cLY : ℕ → ℝ) :
    innerCSBetween 2 cUX cLY = Set.Ioc (cUX 1) (cLY 1) := by
  simp [innerCSBetween, innerCSBetweenCell]

/-- **Deterministic inclusion lemma for Method 3.1 (`\label{eqn:TX-imply-general}`)**: if
$\hat{C}^U_{X(j)} \ge F_X(j)$ and $\hat{C}^L_{Y(j)} \le F_Y(j)$ for all $j = 1, \dots, J - 1$,
then $\hat{\mathcal{T}}_X \subseteq \mathcal{T}_X$. -/
theorem innerCSBetween_subset (M : OrdinalThresholdModel) {cUX cLY : ℕ → ℝ}
    (hUX : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.ordinalCdfX j ≤ cUX j)
    (hLY : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → cLY j ≤ M.ordinalCdfY j) :
    innerCSBetween M.J cUX cLY ⊆ betweenTargetSetX M := by
  intro τ hτ
  simp only [innerCSBetween, innerCSBetweenCell, Set.mem_iUnion, Finset.mem_Icc] at hτ
  rcases hτ with ⟨j, ⟨hj1, hj2⟩, hτj⟩
  simp only [betweenTargetSetX_def, betweenTargetCell_def, Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨j, ⟨hj1, hj2⟩,
    (hUX j hj1 hj2).trans_lt hτj.1, hτj.2.trans (hLY j hj1 hj2)⟩

/-- Combined identification and confidence-set validity for between-group inequality: under
Assumption 2.1, Assumption 2.3 ($\Delta_{\gamma, j} \le 0$), and simultaneous coverage of
$\hat{C}^U_{X(j)}$ and $\hat{C}^L_{Y(j)}$, every $\tau \in \hat{\mathcal{T}}_X$ with $\tau < 1$
satisfies $Q_Y^*(\tau) < Q_X^*(\tau)$. -/
theorem innerCSBetween_latent_quantile_gt (M : OrdinalThresholdModel)
    (hnonpos : IsNonposThresholdShift M) {cUX cLY : ℕ → ℝ}
    (hUX : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.ordinalCdfX j ≤ cUX j)
    (hLY : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → cLY j ≤ M.ordinalCdfY j)
    {τ : ℝ} (hτ : τ ∈ innerCSBetween M.J cUX cLY) (hτ_lt : τ < 1) :
    M.latentQuantileY τ < M.latentQuantileX τ :=
  between_group_quantile_gt_of_lt_one M hnonpos (innerCSBetween_subset M hUX hLY hτ) hτ_lt

/-- Inner confidence set $\hat{\mathcal{T}}_{Xj} \times \hat{\mathcal{T}}_{Yk} =
(\hat{C}^U_{X(j)}, \hat{C}^L_{Y(j)}] \times (\hat{C}^U_{Y(k)}, \hat{C}^L_{X(k)}]$ for a fixed
category pair $j < k$ in Method 3.2 (`\label{meth:CS-within-fixed}`). -/
def innerCSWithinFixed (cUXj cLYj cUYk cLXk : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioc cUXj cLYj ×ˢ Set.Ioc cUYk cLXk

/-- **Deterministic inclusion lemma for Method 3.2**: joint coverage of the four endpoint limits
$\hat{C}^U_{X(j)} \ge F_X(j)$, $\hat{C}^L_{Y(j)} \le F_Y(j)$, $\hat{C}^U_{Y(k)} \ge F_Y(k)$,
and $\hat{C}^L_{X(k)} \le F_X(k)$ implies
$\hat{\mathcal{T}}_{Xj} \times \hat{\mathcal{T}}_{Yk} \subseteq
(F_X(j), F_Y(j)] \times (F_Y(k), F_X(k)]$. -/
theorem innerCSWithinFixed_subset (M : OrdinalThresholdModel) (j k : ℕ)
    {cUXj cLYj cUYk cLXk : ℝ}
    (hUXj : M.ordinalCdfX j ≤ cUXj) (hLYj : cLYj ≤ M.ordinalCdfY j)
    (hUYk : M.ordinalCdfY k ≤ cUYk) (hLXk : cLXk ≤ M.ordinalCdfX k) :
    innerCSWithinFixed cUXj cLYj cUYk cLXk ⊆
      Set.Ioc (M.ordinalCdfX j) (M.ordinalCdfY j) ×ˢ
        Set.Ioc (M.ordinalCdfY k) (M.ordinalCdfX k) := by
  rintro ⟨τ₁, τ₂⟩ ⟨h₁, h₂⟩
  exact ⟨⟨hUXj.trans_lt h₁.1, h₁.2.trans hLYj⟩, ⟨hUYk.trans_lt h₂.1, h₂.2.trans hLXk⟩⟩

/-- Combined identification and confidence-set validity for Method 3.2: under Assumptions 2.1 and
2.2 and joint coverage of the four endpoint limits at $j < k$, every
$(\tau_1, \tau_2) \in \hat{\mathcal{T}}_{Xj} \times \hat{\mathcal{T}}_{Yk}$ with $\tau_2 < 1$
satisfies $Q_X^*(\tau_2) - Q_X^*(\tau_1) < Q_Y^*(\tau_2) - Q_Y^*(\tau_1)$. -/
theorem innerCSWithinFixed_latent_iqr_lt (M : OrdinalThresholdModel)
    (hshift : IsConstantThresholdShift M) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k)
    (hk2 : k ≤ M.J - 1) {cUXj cLYj cUYk cLXk : ℝ}
    (hUXj : M.ordinalCdfX j ≤ cUXj) (hLYj : cLYj ≤ M.ordinalCdfY j)
    (hUYk : M.ordinalCdfY k ≤ cUYk) (hLXk : cLXk ≤ M.ordinalCdfX k)
    {τ₁ τ₂ : ℝ} (hτ : (τ₁, τ₂) ∈ innerCSWithinFixed cUXj cLYj cUYk cLXk) (hτ₂_lt : τ₂ < 1) :
    M.latentQuantileX τ₂ - M.latentQuantileX τ₁ < M.latentQuantileY τ₂ - M.latentQuantileY τ₁ := by
  have hmem := innerCSWithinFixed_subset M j k hUXj hLYj hUYk hLXk hτ
  exact within_group_iqr_lt_of_lt_one M hshift hj1 hjk hk2 hmem.1 hmem.2 hτ₂_lt

/-- Population target set $\mathcal{T} = \{(\tau_1, \tau_2) : \exists 1 \le j < k \le J - 1,\;
\tau_1 \in (F_X(j), F_Y(j)] \wedge \tau_2 \in (F_Y(k), F_X(k)]\}$ of Section 3.4
(`\label{eqn:CS-within-all-obj}`). -/
def withinTargetAllSet (M : OrdinalThresholdModel) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ j k : ℕ, 1 ≤ j ∧ j < k ∧ k ≤ M.J - 1 ∧
    p.1 ∈ Set.Ioc (M.ordinalCdfX j) (M.ordinalCdfY j) ∧
    p.2 ∈ Set.Ioc (M.ordinalCdfY k) (M.ordinalCdfX k)}

/-- Under a single crossing at category $m$, $\mathcal{T}$ coincides with the Cartesian product
$\mathcal{T}_1 \times \mathcal{T}_2$ of Corollary 2.1 (Section 3.4, p. 201). -/
theorem withinTargetAllSet_eq_singleCrossing_prod (M : OrdinalThresholdModel) {m : ℕ}
    (hsc : IsOrdinalSingleCrossing M m) :
    withinTargetAllSet M = singleCrossingLowSet M m ×ˢ singleCrossingHighSet M m := by
  rcases hsc with ⟨hm1, hm2, hlo, hhi⟩
  ext ⟨τ₁, τ₂⟩
  simp only [withinTargetAllSet, singleCrossingLowSet_def, singleCrossingHighSet_def,
    Set.mem_ofPred_eq, Set.mem_prod, Set.mem_iUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨j, k, hj1, hjk, hk2, hτ₁, hτ₂⟩
    have hjm : j ≤ m := by
      by_contra hgt
      push Not at hgt
      have hyx := hhi j hgt (by omega)
      linarith [hτ₁.1, hτ₁.2]
    have hmk : m + 1 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hxy := hlo k (by omega) (by omega)
      linarith [hτ₂.1, hτ₂.2]
    exact ⟨⟨j, ⟨hj1, hjm⟩, hτ₁⟩, ⟨k, ⟨hmk, hk2⟩, hτ₂⟩⟩
  · rintro ⟨⟨j, ⟨hj1, hjm⟩, hτ₁⟩, ⟨k, ⟨hmk, hk2⟩, hτ₂⟩⟩
    exact ⟨j, k, hj1, by omega, hk2, hτ₁, hτ₂⟩

/-- Two-sided inner confidence set $\hat{\mathcal{T}} = \{(\tau_1, \tau_2) :
\exists 1 \le j < k \le J - 1,\; \tau_1 \in (\hat{C}^U_{X(j)}, \hat{C}^L_{Y(j)}] \wedge
\tau_2 \in (\hat{C}^U_{Y(k)}, \hat{C}^L_{X(k)}]\}$ of Method 3.3 (`\label{meth:CS-within-all}`).
-/
def innerCSWithinAll (J : ℕ) (cLX cUX cLY cUY : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ j k : ℕ, 1 ≤ j ∧ j < k ∧ k ≤ J - 1 ∧
    p.1 ∈ Set.Ioc (cUX j) (cLY j) ∧ p.2 ∈ Set.Ioc (cUY k) (cLX k)}

/-- **Deterministic inclusion lemma for Method 3.3**: two-sided simultaneous coverage
$\hat{C}^L_{X(j)} \le F_X(j) \le \hat{C}^U_{X(j)}$ and
$\hat{C}^L_{Y(j)} \le F_Y(j) \le \hat{C}^U_{Y(j)}$ for all $j = 1, \dots, J - 1$ implies
$\hat{\mathcal{T}} \subseteq \mathcal{T}$. -/
theorem innerCSWithinAll_subset (M : OrdinalThresholdModel) {cLX cUX cLY cUY : ℕ → ℝ}
    (hLX : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → cLX j ≤ M.ordinalCdfX j)
    (hUX : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.ordinalCdfX j ≤ cUX j)
    (hLY : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → cLY j ≤ M.ordinalCdfY j)
    (hUY : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.ordinalCdfY j ≤ cUY j) :
    innerCSWithinAll M.J cLX cUX cLY cUY ⊆ withinTargetAllSet M := by
  rintro ⟨τ₁, τ₂⟩ ⟨j, k, hj1, hjk, hk2, h₁, h₂⟩
  exact ⟨j, k, hj1, hjk, hk2,
    ⟨(hUX j hj1 (by omega)).trans_lt h₁.1, h₁.2.trans (hLY j hj1 (by omega))⟩,
    ⟨(hUY k (by omega) hk2).trans_lt h₂.1, h₂.2.trans (hLX k (by omega) hk2)⟩⟩

/-- Combined identification and confidence-set validity for Method 3.3: under Assumptions 2.1 and
2.2 and two-sided simultaneous coverage, every $(\tau_1, \tau_2) \in \hat{\mathcal{T}}$ with
$\tau_2 < 1$ satisfies $Q_X^*(\tau_2) - Q_X^*(\tau_1) < Q_Y^*(\tau_2) - Q_Y^*(\tau_1)$. -/
theorem innerCSWithinAll_latent_iqr_lt (M : OrdinalThresholdModel)
    (hshift : IsConstantThresholdShift M) {cLX cUX cLY cUY : ℕ → ℝ}
    (hLX : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → cLX j ≤ M.ordinalCdfX j)
    (hUX : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.ordinalCdfX j ≤ cUX j)
    (hLY : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → cLY j ≤ M.ordinalCdfY j)
    (hUY : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.ordinalCdfY j ≤ cUY j)
    {τ₁ τ₂ : ℝ} (hτ : (τ₁, τ₂) ∈ innerCSWithinAll M.J cLX cUX cLY cUY) (hτ₂_lt : τ₂ < 1) :
    M.latentQuantileX τ₂ - M.latentQuantileX τ₁ < M.latentQuantileY τ₂ - M.latentQuantileY τ₁ := by
  rcases innerCSWithinAll_subset M hLX hUX hLY hUY hτ with ⟨j, k, hj1, hjk, hk2, h₁, h₂⟩
  exact within_group_iqr_lt_of_lt_one M hshift hj1 hjk hk2 h₁ h₂ hτ₂_lt

end InnerConfidenceSets

/-! ### Proposition 3.1: Multivariate CLT and Covariance Consistency for I.I.D. Ordinal Samples -/

section Proposition31

/-- Asymptotic covariance matrix $\mathbf{\Sigma} \in \mathbb{R}^{(J-1) \times (J-1)}$ of
Proposition 3.1: for $a, b \in \mathrm{Fin}(J - 1)$ representing
categories $j = a + 1$ and $k = b + 1$,
$\Sigma_{ab} = F(\min(a, b) + 1) \bigl(1 - F(\max(a, b) + 1)\bigr)$. -/
def ordinalCovMatrix (d : ℕ) (F : ℕ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ F (min a.1 b.1 + 1) * (1 - F (max a.1 b.1 + 1))

/-- Entrywise unfolding identity for `ordinalCovMatrix`. -/
@[simp, grind =]
lemma ordinalCovMatrix_apply (d : ℕ) (F : ℕ → ℝ) (a b : Fin d) :
    ordinalCovMatrix d F a b = F (min a.1 b.1 + 1) * (1 - F (max a.1 b.1 + 1)) :=
  rfl

/-- `ordinalCovMatrix d F` is symmetric. -/
theorem ordinalCovMatrix_isSymm (d : ℕ) (F : ℕ → ℝ) :
    (ordinalCovMatrix d F).IsSymm := by
  ext a b
  simp [ordinalCovMatrix, min_comm, max_comm]

/-- Indicator variable $\mathbf{1}_{X \le j} \in \{0, 1\}$ for an ordinal observation
$X : \mathbb{N}$. -/
def ordinalInd (j : ℕ) (x : ℕ) : ℝ :=
  if x ≤ j then 1 else 0

lemma measurable_ordinalInd (j : ℕ) : Measurable (ordinalInd j) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma ordinalInd_nonneg (j x : ℕ) : 0 ≤ ordinalInd j x := by
  unfold ordinalInd
  split_ifs <;> norm_num

lemma ordinalInd_le_one (j x : ℕ) : ordinalInd j x ≤ 1 := by
  unfold ordinalInd
  split_ifs <;> norm_num

/-- Expectation of $\mathbf{1}_{X \le j}$ equals $F(j) = P\{X \le j\}$. -/
theorem integral_ordinalInd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X) (j : ℕ) :
    ∫ ω, ordinalInd j (X ω) ∂P = P.real {ω | X ω ≤ j} := by
  have heq : (fun ω ↦ ordinalInd j (X ω)) = {ω | X ω ≤ j}.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h : X ω ≤ j <;> simp [ordinalInd, h]
  have hm : MeasurableSet {ω | X ω ≤ j} := hX measurableSet_Iic
  rw [heq, integral_indicator_one hm]

/-- Product expectation $\mathbb{E}[\mathbf{1}_{X \le j} \mathbf{1}_{X \le k}] =
F(\min(j, k))$. -/
theorem integral_ordinalInd_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X) (j k : ℕ) :
    ∫ ω, ordinalInd j (X ω) * ordinalInd k (X ω) ∂P = P.real {ω | X ω ≤ min j k} := by
  have heq : (fun ω ↦ ordinalInd j (X ω) * ordinalInd k (X ω)) =
      {ω | X ω ≤ min j k}.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hj : X ω ≤ j <;> by_cases hk : X ω ≤ k <;> simp [ordinalInd, hj, hk, le_min_iff]
  have hm : MeasurableSet {ω | X ω ≤ min j k} := hX measurableSet_Iic
  rw [heq, integral_indicator_one hm]

/-- Covariance of $\mathbf{1}_{X \le j}$ and $\mathbf{1}_{X \le k}$ equals
$F(\min(j, k)) (1 - F(\max(j, k)))$, matching Proposition 3.1. -/
theorem covariance_ordinalInd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) (j k : ℕ) :
    cov[fun ω ↦ ordinalInd j (X ω), fun ω ↦ ordinalInd k (X ω); P] =
      P.real {ω | X ω ≤ min j k} * (1 - P.real {ω | X ω ≤ max j k}) := by
  have hj_mem : MemLp (fun ω ↦ ordinalInd j (X ω)) 2 P :=
    MemLp.of_bound ((measurable_ordinalInd j).comp hX).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        change |ordinalInd j (X ω)| ≤ 1
        rw [abs_of_nonneg (ordinalInd_nonneg j _)]
        exact ordinalInd_le_one j _)
  have hk_mem : MemLp (fun ω ↦ ordinalInd k (X ω)) 2 P :=
    MemLp.of_bound ((measurable_ordinalInd k).comp hX).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        change |ordinalInd k (X ω)| ≤ 1
        rw [abs_of_nonneg (ordinalInd_nonneg k _)]
        exact ordinalInd_le_one k _)
  rw [covariance_eq_sub hj_mem hk_mem, Pi.mul_def, integral_ordinalInd_mul hX j k,
    integral_ordinalInd hX j, integral_ordinalInd hX k]
  rcases le_total j k with hjk | hkj
  · rw [min_eq_left hjk, max_eq_right hjk]
    ring
  · rw [min_eq_right hkj, max_eq_left hkj]
    ring

/-- The ordinal CDF covariance matrix $\mathbf{\Sigma}$ of Proposition 3.1 is positive
semidefinite whenever $F$ is realized by an ordinal random variable $X$. -/
theorem ordinalCovMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (d : ℕ) {X : Ω → ℕ} (hX : Measurable X) :
    (ordinalCovMatrix d (fun j ↦ P.real {ω | X ω ≤ j})).PosSemidef := by
  let F : ℕ → ℝ := fun j ↦ P.real {ω | X ω ≤ j}
  let Z : Ω → Fin d → ℝ := fun ω a ↦ ordinalInd (a.1 + 1) (X ω) - F (a.1 + 1)
  have hZ_prod_int : ∀ a b : Fin d, Integrable (fun ω ↦ Z ω a * Z ω b) P := fun a b ↦ by
    refine Integrable.of_bound
      ((((measurable_ordinalInd _).comp hX).sub measurable_const).mul
        (((measurable_ordinalInd _).comp hX).sub measurable_const)).aestronglyMeasurable 4
      (ae_of_all _ fun ω ↦ ?_)
    have ha : |Z ω a| ≤ 2 := by
      have h1 : 0 ≤ ordinalInd (a.1 + 1) (X ω) := ordinalInd_nonneg _ _
      have h2 : ordinalInd (a.1 + 1) (X ω) ≤ 1 := ordinalInd_le_one _ _
      have h3 : 0 ≤ F (a.1 + 1) := measureReal_nonneg
      have h4 : F (a.1 + 1) ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hb : |Z ω b| ≤ 2 := by
      have h1 : 0 ≤ ordinalInd (b.1 + 1) (X ω) := ordinalInd_nonneg _ _
      have h2 : ordinalInd (b.1 + 1) (X ω) ≤ 1 := ordinalInd_le_one _ _
      have h3 : 0 ≤ F (b.1 + 1) := measureReal_nonneg
      have h4 : F (b.1 + 1) ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (Z ω a), abs_nonneg (Z ω b)]
  refine ⟨ordinalCovMatrix_isSymm d F, fun t ↦ ?_⟩
  have hcov : ∀ a b : Fin d, ordinalCovMatrix d F a b = ∫ ω, Z ω a * Z ω b ∂P := by
    intro a b
    have hmin : min a.1 b.1 + 1 = min (a.1 + 1) (b.1 + 1) := by omega
    have hmax : max a.1 b.1 + 1 = max (a.1 + 1) (b.1 + 1) := by omega
    dsimp only [ordinalCovMatrix, Matrix.of_apply]
    rw [hmin, hmax, ← covariance_ordinalInd hX (a.1 + 1) (b.1 + 1)]
    have hZa_mem : MemLp (fun ω ↦ ordinalInd (a.1 + 1) (X ω)) 2 P :=
      MemLp.of_bound ((measurable_ordinalInd _).comp hX).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          change |ordinalInd (a.1 + 1) (X ω)| ≤ 1
          rw [abs_of_nonneg (ordinalInd_nonneg _ _)]
          exact ordinalInd_le_one _ _)
    have hZb_mem : MemLp (fun ω ↦ ordinalInd (b.1 + 1) (X ω)) 2 P :=
      MemLp.of_bound ((measurable_ordinalInd _).comp hX).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          change |ordinalInd (b.1 + 1) (X ω)| ≤ 1
          rw [abs_of_nonneg (ordinalInd_nonneg _ _)]
          exact ordinalInd_le_one _ _)
    rw [covariance_eq_sub hZa_mem hZb_mem, Pi.mul_def,
      integral_ordinalInd hX (a.1 + 1), integral_ordinalInd hX (b.1 + 1)]
    have ha_int : Integrable (fun ω ↦ ordinalInd (a.1 + 1) (X ω)) P :=
      hZa_mem.integrable one_le_two
    have hb_int : Integrable (fun ω ↦ ordinalInd (b.1 + 1) (X ω)) P :=
      hZb_mem.integrable one_le_two
    have hab_int : Integrable (fun ω ↦ ordinalInd (a.1 + 1) (X ω) *
        ordinalInd (b.1 + 1) (X ω)) P :=
      (hZa_mem.mul hZb_mem).integrable le_rfl
    have hexp : (fun ω ↦ Z ω a * Z ω b) = fun ω ↦
        (ordinalInd (a.1 + 1) (X ω) * ordinalInd (b.1 + 1) (X ω) -
          ordinalInd (a.1 + 1) (X ω) * F (b.1 + 1)) -
        (F (a.1 + 1) * ordinalInd (b.1 + 1) (X ω) - F (a.1 + 1) * F (b.1 + 1)) := by
      ext ω
      dsimp only [Z]
      ring
    have hsub1 : Integrable (fun ω ↦ ordinalInd (a.1 + 1) (X ω) * ordinalInd (b.1 + 1) (X ω) -
        ordinalInd (a.1 + 1) (X ω) * F (b.1 + 1)) P := hab_int.sub (ha_int.mul_const _)
    have hsub2 : Integrable (fun ω ↦ F (a.1 + 1) * ordinalInd (b.1 + 1) (X ω) -
        F (a.1 + 1) * F (b.1 + 1)) P := (hb_int.const_mul _).sub (integrable_const _)
    rw [hexp, integral_sub hsub1 hsub2,
      integral_sub hab_int (ha_int.mul_const _),
      integral_sub (hb_int.const_mul _) (integrable_const _),
      integral_mul_const, integral_const_mul, integral_const, probReal_univ,
      integral_ordinalInd hX (a.1 + 1), integral_ordinalInd hX (b.1 + 1)]
    dsimp only [F]
    ring
  have hquad : (t.sum fun i xi ↦ t.sum fun j xj ↦
      star xi * ordinalCovMatrix d (fun j ↦ P.real {ω | X ω ≤ j}) i j * xj) =
      ∫ ω, (∑ a : Fin d, t a * Z ω a) ^ 2 ∂P := by
    have hfin : (t.sum fun i xi ↦ t.sum fun j xj ↦
        star xi * ordinalCovMatrix d (fun j ↦ P.real {ω | X ω ≤ j}) i j * xj) =
        ∑ a : Fin d, ∑ b : Fin d, t a * (t b * ∫ ω, Z ω a * Z ω b ∂P) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change t a * ordinalCovMatrix d F a b * t b = t a * (t b * ∫ ω, Z ω a * Z ω b ∂P)
      rw [hcov a b]
      ring
    rw [hfin]
    have hsum_sq : ∀ ω : Ω, (∑ a : Fin d, t a * Z ω a) ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, t a * (t b * (Z ω a * Z ω b)) := by
      intro ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hsum_sq]
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        ((hZ_prod_int a b).const_mul (t b)).const_mul (t a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦
      ((hZ_prod_int a b).const_mul (t b)).const_mul (t a)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
  rw [hquad]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Empirical ordinal CDF $\hat{F}_n(j) = n^{-1} \sum_{i = 0}^{n - 1} \mathbf{1}_{X_i \le j}$
of Assumption 3.2 (`\label{a:normality}`). -/
def empiricalOrdinalCdf {Ω : Type*} (X : ℕ → Ω → ℕ) (n j : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ordinalInd j (X i ω)

/-- Unfolding identity for `empiricalOrdinalCdf`. -/
@[simp, grind =]
lemma empiricalOrdinalCdf_def {Ω : Type*} (X : ℕ → Ω → ℕ) (n j : ℕ) (ω : Ω) :
    empiricalOrdinalCdf X n j ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ordinalInd j (X i ω) :=
  rfl

/-- Plug-in empirical covariance estimator
$\hat{\Sigma}_{n, ab} = \hat{F}_n(\min(a, b) + 1) \bigl(1 - \hat{F}_n(\max(a, b) + 1)\bigr)$
of Proposition 3.1. -/
def empiricalOrdinalCov {Ω : Type*} (X : ℕ → Ω → ℕ) (d n : ℕ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  ordinalCovMatrix d (fun j ↦ empiricalOrdinalCdf X n j ω)

/-- Unfolding identity for `empiricalOrdinalCov`. -/
@[simp, grind =]
lemma empiricalOrdinalCov_def {Ω : Type*} (X : ℕ → Ω → ℕ) (d n : ℕ) (ω : Ω) :
    empiricalOrdinalCov X d n ω = ordinalCovMatrix d (fun j ↦ empiricalOrdinalCdf X n j ω) :=
  rfl

/-- Centered empirical ordinal CDF vector
$\sqrt{n}(\hat{F}_n(1) - F(1), \dots, \hat{F}_n(d) - F(d))'$ in
`EuclideanSpace ℝ (Fin d)` of Assumption 3.2 (`\label{a:normality}`). -/
def scaledEmpiricalOrdinalDiff {Ω : Type*} (X : ℕ → Ω → ℕ) (F : ℕ → ℝ) (d n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  toLp 2 fun a : Fin d ↦ Real.sqrt n * (empiricalOrdinalCdf X n (a.1 + 1) ω - F (a.1 + 1))

/-- **Proposition 3.1 (covariance consistency)**: for i.i.d. ordinal
observations $(X_i)_{i \ge 0}$ with common ordinal CDF $F(j) = P\{X_0 \le j\}$, the plug-in
covariance estimator $\hat{\Sigma}_{n, ab}$ converges in probability to $\Sigma_{ab}$ as
$n \to \infty$ for every entry $(a, b)$. -/
theorem empiricalOrdinalCov_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (d : ℕ) {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (a b : Fin d) :
    TendstoInMeasure P (fun n ω ↦ empiricalOrdinalCov X d n ω a b) atTop
      (fun _ ↦ ordinalCovMatrix d (fun j ↦ P.real {ω | X 0 ω ≤ j}) a b) := by
  let F : ℕ → ℝ := fun j ↦ P.real {ω | X 0 ω ≤ j}
  have hF_ae : ∀ j : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalOrdinalCdf X n j ω) atTop (𝓝 (F j)) := by
    intro j
    have hint : Integrable (fun ω ↦ ordinalInd j (X 0 ω)) P :=
      Integrable.of_bound ((measurable_ordinalInd j).comp (hX 0)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          change |ordinalInd j (X 0 ω)| ≤ 1
          rw [abs_of_nonneg (ordinalInd_nonneg j _)]
          exact ordinalInd_le_one j _)
    have hsl := strong_law_ae_real (fun i ω ↦ ordinalInd j (X i ω)) hint
      (fun i k hik ↦ (hindep.indepFun hik).comp (measurable_ordinalInd j) (measurable_ordinalInd j))
      (fun i ↦ (hident i).comp (measurable_ordinalInd j))
    filter_upwards [hsl] with ω hω
    rw [integral_ordinalInd (hX 0) j] at hω
    simpa [empiricalOrdinalCdf, div_eq_inv_mul] using hω
  have hmeas_cov : ∀ n, AEStronglyMeasurable (fun ω ↦ empiricalOrdinalCov X d n ω a b) P := by
    intro n
    dsimp only [empiricalOrdinalCov, ordinalCovMatrix, Matrix.of_apply, empiricalOrdinalCdf]
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_ordinalInd _).comp (hX i))
    · exact measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_ordinalInd _).comp (hX i)))
  have hae_cov : ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalOrdinalCov X d n ω a b) atTop
      (𝓝 (ordinalCovMatrix d F a b)) := by
    filter_upwards [hF_ae (min a.1 b.1 + 1), hF_ae (max a.1 b.1 + 1)] with ω hmin hmax
    dsimp only [empiricalOrdinalCov, ordinalCovMatrix, Matrix.of_apply]
    exact hmin.mul (tendsto_const_nhds.sub hmax)
  exact tendstoInMeasure_of_tendsto_ae hmeas_cov hae_cov

/-- **Proposition 3.1 (multivariate CLT)**: for i.i.d. ordinal
observations $(X_i)_{i \ge 0}$ with common ordinal CDF $F(j) = P\{X_0 \le j\}$, the centered
scaled empirical CDF vector $\sqrt{n}(\hat{F}_n(1) - F(1), \dots, \hat{F}_n(d) - F(d))'$
converges in distribution to $\mathrm{N}(\mathbf{0}, \mathbf{\Sigma})$ as $n \to \infty$, proved
unconditionally from Mathlib's univariate CLT via the Cramér–Wold theorem. -/
theorem empiricalOrdinalCdf_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (d : ℕ) {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun n ω ↦ scaledEmpiricalOrdinalDiff X (fun j ↦ P.real {ω' | X 0 ω' ≤ j}) d n ω)
      atTop (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (fun _ ↦ P)
      (multivariateGaussian 0 (ordinalCovMatrix d (fun j ↦ P.real {ω' | X 0 ω' ≤ j}))) := by
  let F : ℕ → ℝ := fun j ↦ P.real {ω' | X 0 ω' ≤ j}
  let SigmaX := ordinalCovMatrix d F
  have hSigma : SigmaX.PosSemidef := ordinalCovMatrix_posSemidef d (hX 0)
  have hmeas_scaled : ∀ n, Measurable (scaledEmpiricalOrdinalDiff X F d n) := by
    intro n
    refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun a ↦ ?_)
    exact measurable_const.mul
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_ordinalInd _).comp (hX i))).sub measurable_const)
  refine (tendstoInDistribution_iff_tendstoInDistribution_inner
    aemeasurable_id (fun n ↦ (hmeas_scaled n).aemeasurable)).mpr fun t ↦ ?_
  let u : ℕ → ℝ := fun x ↦ ∑ a : Fin d, t a * (ordinalInd (a.1 + 1) x - F (a.1 + 1))
  have hu_meas : Measurable u :=
    Finset.measurable_sum _ fun a _ ↦
      measurable_const.mul ((measurable_ordinalInd _).sub measurable_const)
  let U : ℕ → Ω → ℝ := fun n ω ↦ u (X n ω)
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦ hu_meas.comp (hX n)
  have ha0_int : ∀ a : Fin d, Integrable (fun ω ↦ ordinalInd (a.1 + 1) (X 0 ω)) P := fun a ↦
    Integrable.of_bound ((measurable_ordinalInd _).comp (hX 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        change |ordinalInd (a.1 + 1) (X 0 ω)| ≤ 1
        rw [abs_of_nonneg (ordinalInd_nonneg _ _)]
        exact ordinalInd_le_one _ _)
  have hterm_int : ∀ a : Fin d,
      Integrable (fun ω ↦ t a * (ordinalInd (a.1 + 1) (X 0 ω) - F (a.1 + 1))) P := fun a ↦
    ((ha0_int a).sub (integrable_const _)).const_mul (t a)
  have hU_int : Integrable (U 0) P :=
    integrable_finsetSum Finset.univ fun a _ ↦ hterm_int a
  have hU_mean : ∫ ω, U 0 ω ∂P = 0 := by
    dsimp only [U, u]
    rw [integral_finsetSum Finset.univ fun a _ ↦ hterm_int a]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_const_mul, integral_sub (ha0_int a) (integrable_const _),
      integral_ordinalInd (hX 0) (a.1 + 1), integral_const, probReal_univ]
    dsimp only [F]
    ring
  have hU_memLp : MemLp (U 0) 2 P :=
    MemLp.of_bound (hU_meas 0).aestronglyMeasurable (∑ a : Fin d, |t a| * 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc
          |∑ a : Fin d, t a * (ordinalInd (a.1 + 1) (X 0 ω) - F (a.1 + 1))|
            ≤ ∑ a : Fin d, |t a * (ordinalInd (a.1 + 1) (X 0 ω) - F (a.1 + 1))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin d, |t a| * 2 := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 : 0 ≤ ordinalInd (a.1 + 1) (X 0 ω) := ordinalInd_nonneg _ _
              have h2 : ordinalInd (a.1 + 1) (X 0 ω) ≤ 1 := ordinalInd_le_one _ _
              have h3 : 0 ≤ F (a.1 + 1) := measureReal_nonneg
              have h4 : F (a.1 + 1) ≤ 1 := measureReal_le_one
              exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hU_var : Var[U 0; P] = t ⬝ᵥ SigmaX *ᵥ t := by
    rw [variance_of_integral_eq_zero (hU_meas 0).aemeasurable hU_mean]
    let Z : Ω → Fin d → ℝ := fun ω a ↦ ordinalInd (a.1 + 1) (X 0 ω) - F (a.1 + 1)
    have hZ_prod_int : ∀ a b : Fin d, Integrable (fun ω ↦ Z ω a * Z ω b) P := fun a b ↦ by
      refine Integrable.of_bound
        ((((measurable_ordinalInd _).comp (hX 0)).sub measurable_const).mul
          (((measurable_ordinalInd _).comp (hX 0)).sub measurable_const)).aestronglyMeasurable 4
        (ae_of_all _ fun ω ↦ ?_)
      have ha : |Z ω a| ≤ 2 := by
        have h1 : 0 ≤ ordinalInd (a.1 + 1) (X 0 ω) := ordinalInd_nonneg _ _
        have h2 : ordinalInd (a.1 + 1) (X 0 ω) ≤ 1 := ordinalInd_le_one _ _
        have h3 : 0 ≤ F (a.1 + 1) := measureReal_nonneg
        have h4 : F (a.1 + 1) ≤ 1 := measureReal_le_one
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hb : |Z ω b| ≤ 2 := by
        have h1 : 0 ≤ ordinalInd (b.1 + 1) (X 0 ω) := ordinalInd_nonneg _ _
        have h2 : ordinalInd (b.1 + 1) (X 0 ω) ≤ 1 := ordinalInd_le_one _ _
        have h3 : 0 ≤ F (b.1 + 1) := measureReal_nonneg
        have h4 : F (b.1 + 1) ≤ 1 := measureReal_le_one
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (Z ω a), abs_nonneg (Z ω b)]
    have hcov : ∀ a b : Fin d, SigmaX a b = ∫ ω, Z ω a * Z ω b ∂P := by
      intro a b
      have hmin : min a.1 b.1 + 1 = min (a.1 + 1) (b.1 + 1) := by omega
      have hmax : max a.1 b.1 + 1 = max (a.1 + 1) (b.1 + 1) := by omega
      dsimp only [SigmaX, ordinalCovMatrix, Matrix.of_apply]
      rw [hmin, hmax, ← covariance_ordinalInd (hX 0) (a.1 + 1) (b.1 + 1)]
      have hZa_mem : MemLp (fun ω ↦ ordinalInd (a.1 + 1) (X 0 ω)) 2 P :=
        MemLp.of_bound ((measurable_ordinalInd _).comp (hX 0)).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            change |ordinalInd (a.1 + 1) (X 0 ω)| ≤ 1
            rw [abs_of_nonneg (ordinalInd_nonneg _ _)]
            exact ordinalInd_le_one _ _)
      have hZb_mem : MemLp (fun ω ↦ ordinalInd (b.1 + 1) (X 0 ω)) 2 P :=
        MemLp.of_bound ((measurable_ordinalInd _).comp (hX 0)).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            change |ordinalInd (b.1 + 1) (X 0 ω)| ≤ 1
            rw [abs_of_nonneg (ordinalInd_nonneg _ _)]
            exact ordinalInd_le_one _ _)
      rw [covariance_eq_sub hZa_mem hZb_mem, Pi.mul_def,
        integral_ordinalInd (hX 0) (a.1 + 1), integral_ordinalInd (hX 0) (b.1 + 1)]
      have ha_int : Integrable (fun ω ↦ ordinalInd (a.1 + 1) (X 0 ω)) P :=
        hZa_mem.integrable one_le_two
      have hb_int : Integrable (fun ω ↦ ordinalInd (b.1 + 1) (X 0 ω)) P :=
        hZb_mem.integrable one_le_two
      have hab_int : Integrable (fun ω ↦ ordinalInd (a.1 + 1) (X 0 ω) *
          ordinalInd (b.1 + 1) (X 0 ω)) P :=
        (hZa_mem.mul hZb_mem).integrable le_rfl
      have hexp : (fun ω ↦ Z ω a * Z ω b) = fun ω ↦
          (ordinalInd (a.1 + 1) (X 0 ω) * ordinalInd (b.1 + 1) (X 0 ω) -
            ordinalInd (a.1 + 1) (X 0 ω) * F (b.1 + 1)) -
          (F (a.1 + 1) * ordinalInd (b.1 + 1) (X 0 ω) - F (a.1 + 1) * F (b.1 + 1)) := by
        ext ω
        dsimp only [Z]
        ring
      have hsub1 : Integrable (fun ω ↦ ordinalInd (a.1 + 1) (X 0 ω) *
          ordinalInd (b.1 + 1) (X 0 ω) - ordinalInd (a.1 + 1) (X 0 ω) * F (b.1 + 1)) P :=
        hab_int.sub (ha_int.mul_const _)
      have hsub2 : Integrable (fun ω ↦ F (a.1 + 1) * ordinalInd (b.1 + 1) (X 0 ω) -
          F (a.1 + 1) * F (b.1 + 1)) P :=
        (hb_int.const_mul _).sub (integrable_const _)
      rw [hexp, integral_sub hsub1 hsub2,
        integral_sub hab_int (ha_int.mul_const _),
        integral_sub (hb_int.const_mul _) (integrable_const _),
        integral_mul_const, integral_const_mul, integral_const, probReal_univ,
        integral_ordinalInd (hX 0) (a.1 + 1), integral_ordinalInd (hX 0) (b.1 + 1)]
      dsimp only [F]
      ring
    have hsum_sq : ∀ ω : Ω, U 0 ω ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, t a * (t b * (Z ω a * Z ω b)) := by
      intro ω
      dsimp only [U, u, Z]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hsum_sq, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦
        ((hZ_prod_int a b).const_mul (t b)).const_mul (t a)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦
      ((hZ_prod_int a b).const_mul (t b)).const_mul (t a)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, hcov a b]
    ring
  have hproj_eq : ∀ (n : ℕ) (ω : Ω),
      ⟪scaledEmpiricalOrdinalDiff X F d n ω, t⟫ =
        (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, U i ω := by
    intro n ω
    by_cases hn : n = 0
    · subst hn
      simp [scaledEmpiricalOrdinalDiff, PiLp.inner_apply]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcancel : ∀ a : Fin d, (n : ℝ)⁻¹ * ((n : ℝ) * F (a.1 + 1)) = F (a.1 + 1) :=
        fun a ↦ inv_mul_cancel_left₀ hn_pos.ne' _
      have hsqrt_id : ∀ a : Fin d,
          Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ordinalInd (a.1 + 1) (X i ω)) =
            (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ordinalInd (a.1 + 1) (X i ω) := by
        intro a
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc
          Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ordinalInd (a.1 + 1) (X i ω))
            = (Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹) *
                ∑ i ∈ Finset.range n, ordinalInd (a.1 + 1) (X i ω) := by rw [hsq]; ring
          _ = (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, ordinalInd (a.1 + 1) (X i ω) := by
              congr 1
              field_simp
      dsimp only [U, u, scaledEmpiricalOrdinalDiff, empiricalOrdinalCdf]
      simp only [PiLp.inner_apply]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [← mul_assoc, mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp_rw [mul_assoc]
      rw [RCLike.inner_apply, conj_trivial, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      rw [← hsq]
      field_simp
      rw [Real.sqrt_sq (Real.sqrt_nonneg _), ← Finset.mul_sum]
      ring
  have hlim_law : HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, t⟫)
      (gaussianReal 0 Var[U 0; P].toNNReal) (multivariateGaussian 0 SigmaX) := by
    have heval : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, t⟫) =
        ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t) := by
      ext x
      simp [real_inner_comm]
    rw [heval]
    have hg := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 SigmaX)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t)
    have hmean0 :
        (multivariateGaussian 0 SigmaX)[InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t] =
          0 := by
      rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    have hvar0 :
        Var[InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t;
            multivariateGaussian 0 SigmaX] =
          t ⬝ᵥ SigmaX *ᵥ t := by
      rw [← covariance_self (by fun_prop)]
      have hdual :
          ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) t) =
            fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪t, x⟫ := by
        ext x
        rfl
      rw [hdual, ← covarianceBilin_apply_eq_cov, covarianceBilin_multivariateGaussian hSigma]
      exact IsGaussian.memLp_two_id
    rw [hmean0, hvar0] at hg
    rw [hU_var]
    exact ⟨by fun_prop, hg⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    hlim_law hU_memLp (hindep.comp (fun _ ↦ u) (fun _ ↦ hu_meas))
    (fun i ↦ (hident i).comp hu_meas)
  refine hclt.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only
  rw [hproj_eq n ω, hU_mean]
  ring

end Proposition31

end Papers.arxiv_2501_05338
