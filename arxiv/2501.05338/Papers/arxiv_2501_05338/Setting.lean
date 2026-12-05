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

public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile

import TauCeti.Probability.StochasticOrder

/-!
# Ordinal Threshold Model and Quantile Inversion Preliminaries

This module formalizes the ordered-choice threshold framework of Section 2.1 of Kaplan and Zhao
(2023), *Comparing latent inequality with ordinal data* (`arXiv:2501.05338v1`,
*The Econometrics Journal* 26, 189–214), together with sharp generalized-inverse bounds and
monotone equivariance properties for `MeasureTheory.Measure.quantile`.

## Main declarations

- `Papers.arxiv_2501_05338.OrdinalThresholdModel`: ordered-choice threshold model linking
  observable ordinal variables $X, Y \in \{1, \dots, J\}$ to latent real laws $\mu_X^*, \mu_Y^*$
  via thresholds $\gamma_1 < \dots < \gamma_{J-1}$ and $\gamma_j + \Delta_{\gamma, j}$.
- `Papers.arxiv_2501_05338.IsConstantThresholdShift`: constant threshold-shift assumption
  $\Delta_{\gamma, j} = \Delta_\gamma$ for all $j = 1, \dots, J - 1$.
- `Papers.arxiv_2501_05338.IsNonposThresholdShift`: weakly lower threshold assumption
  $\Delta_{\gamma, j} \le 0$ for all $j = 1, \dots, J - 1$.
- `Papers.arxiv_2501_05338.ordinalOfLatent`: explicit indicator-sum construction
  $X = \sum_{j=1}^J j \mathbf{1}_{\gamma_{j-1} < X^* \le \gamma_j}$ realizing the ordinal CDF
  $F_X(j) = F_X^*(\gamma_j)$.
- `Papers.arxiv_2501_05338.quantile_le_of_le_cdf` and
  `Papers.arxiv_2501_05338.lt_quantile_of_cdf_lt`: sharp Galois-type bounds for
  `MeasureTheory.Measure.quantile` at levels $\tau \in (0, 1]$.
- `Papers.arxiv_2501_05338.quantile_map_of_strictMono`: equivariance of `Measure.quantile`
  under strictly increasing continuous bijections of $\mathbb{R}$.

## Source correspondence

From `Kaplan_Zhao_2023_ordinal_AM_arXiv.tex` (`arXiv:2501.05338v1`):

- Section 1 (p. 190) & Section 2.3 (p. 195): `quantile_map_of_strictMono`.
- Section 2.1, Assumption 2.1 & Figure 1: `OrdinalThresholdModel`, `ordinalOfLatent`,
  `measureReal_ordinalOfLatent_le`.
- Section 2.1, Assumption 2.2: `IsConstantThresholdShift`.
- Section 2.1, Assumption 2.3: `IsNonposThresholdShift`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2501_05338

/-! ### Sharp Quantile Inversion and Equivariance -/

section QuantileHelpers

/-- For any measure $\mu$ on $\mathbb{R}$, level $\tau > 0$, and point $x \in \mathbb{R}$,
$\tau \le F_\mu(x)$ implies $Q_\mu(\tau) \le x$. Unlike `Measure.quantile_le_iff`, this holds
at the upper endpoint $\tau = 1$ as well as for $\tau \in (0, 1)$. -/
theorem quantile_le_of_le_cdf {μ : Measure ℝ} {τ x : ℝ} (hτ : 0 < τ) (hx : τ ≤ cdf μ x) :
    μ.quantile τ ≤ x := by
  rw [μ.quantile_def]
  exact csInf_le (μ.bddBelow_setOf_le_cdf hτ) hx

/-- For any measure $\mu$ on $\mathbb{R}$, level $\tau > 0$ such that $\{z \mid \tau \le F_\mu(z)\}$
is nonempty (in particular, for every $\tau \in (0, 1)$), $F_\mu(y) < \tau$ implies
$y < Q_\mu(\tau)$. -/
theorem lt_quantile_of_cdf_lt {μ : Measure ℝ} {τ y : ℝ}
    (hne : {z : ℝ | τ ≤ cdf μ z}.Nonempty) (hy : cdf μ y < τ) :
    y < μ.quantile τ := by
  rw [μ.quantile_def]
  have hev : ∀ᶠ u in 𝓝[>] y, cdf μ u < τ :=
    (((cdf μ).right_continuous y).mono Ioi_subset_Ici_self).eventually (eventually_lt_nhds hy)
  obtain ⟨u, hu_gt, hu_lt⟩ := (eventually_nhdsWithin_iff.mp hev).exists_gt
  have hle : u ≤ sInf {z : ℝ | τ ≤ cdf μ z} := by
    refine le_csInf hne fun z hz ↦ ?_
    by_contra hzu
    have hlt : z < u := not_le.mp hzu
    exact ((hu_lt hu_gt).trans_le hz).not_ge ((monotone_cdf μ) hlt.le)
  exact hu_gt.trans_le hle

/-- Specialization of `lt_quantile_of_cdf_lt` to interior levels $\tau < 1$, where nonemptiness of
the upper level set $\{z \mid \tau \le F_\mu(z)\}$ holds automatically. -/
theorem lt_quantile_of_cdf_lt_of_lt_one {μ : Measure ℝ} {τ y : ℝ} (hτ1 : τ < 1)
    (hy : cdf μ y < τ) : y < μ.quantile τ :=
  lt_quantile_of_cdf_lt (μ.nonempty_setOf_le_cdf hτ1) hy

/-- Quantile equivariance under a strictly increasing continuous bijection $u : \mathbb{R} \simeq_t
\mathbb{R}$ (or strictly increasing bijection $u : \mathbb{R} \to \mathbb{R}$): for every
probability measure $\mu$ on $\mathbb{R}$ and every $\tau \in (0, 1)$,
$Q_{u_* \mu}(\tau) = u(Q_\mu(\tau))$. -/
theorem quantile_map_of_strictMono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ → ℝ} (hu_mono : StrictMono u) (hu_surj : Function.Surjective u)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (μ.map u).quantile τ = u (μ.quantile τ) := by
  have hmeas : Measurable u := hu_mono.monotone.measurable
  have hcdf : ∀ x : ℝ, cdf (μ.map u) (u x) = cdf μ x := by
    intro x
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic]
    congr 1
    ext z
    simp [hu_mono.le_iff_le]
  apply le_antisymm
  · rw [(μ.map u).quantile_le_iff hτ0 hτ1, hcdf]
    exact μ.le_cdf_quantile hτ1
  · by_contra hlt
    push Not at hlt
    obtain ⟨y, hy⟩ := hu_surj ((μ.map u).quantile τ)
    have hyx : y < μ.quantile τ := hu_mono.lt_iff_lt.mp (hy ▸ hlt)
    have h1 : τ ≤ cdf (μ.map u) (u y) := by
      rw [hy]
      exact (μ.map u).le_cdf_quantile hτ1
    rw [hcdf] at h1
    exact ((μ.lt_quantile_iff hτ0 hτ1).mp hyx).not_ge h1

end QuantileHelpers

/-! ### Ordered-Choice Threshold Model (Assumption 2.1, Assumption 2.2, Assumption 2.3) -/

/-- The ordered-choice threshold model of Assumption 2.1 (`\label{a:ordinal}`).

Two observable ordinal random variables $X$ and $Y$ taking values in $\{1, \dots, J\}$ ($J \ge 2$)
are generated from latent real probability laws $\mu_X^*$ and $\mu_Y^*$ via strictly increasing
thresholds $\gamma_1 < \dots < \gamma_{J-1}$ for $X$ and $\gamma_1 + \Delta_{\gamma, 1} < \dots <
\gamma_{J-1} + \Delta_{\gamma, J-1}$ for $Y$, so that the ordinal CDFs satisfy
$F_X(j) = F_X^*(\gamma_j)$ and $F_Y(j) = F_Y^*(\gamma_j + \Delta_{\gamma, j})$ for every
interior category $j \in \{1, \dots, J - 1\}$ (with $F_X(0) = F_Y(0) = 0$ and
$F_X(J) = F_Y(J) = 1$). -/
structure OrdinalThresholdModel where
  /-- Number of ordinal categories $J \ge 2$. -/
  J : ℕ
  /-- At least two ordinal categories exist so that at least one interior threshold exists. -/
  two_le_J : 2 ≤ J
  /-- Latent probability distribution of $X^*$. -/
  latentLawX : Measure ℝ
  /-- Latent probability distribution of $Y^*$. -/
  latentLawY : Measure ℝ
  /-- `latentLawX` is a probability measure. -/
  isProbabilityMeasure_latentLawX : IsProbabilityMeasure latentLawX := by infer_instance
  /-- `latentLawY` is a probability measure. -/
  isProbabilityMeasure_latentLawY : IsProbabilityMeasure latentLawY := by infer_instance
  /-- Thresholds $\gamma_1 < \dots < \gamma_{J-1}$ for $X$ (indexed by $j \in \{1, \dots, J-1\}$;
  values outside $\{1, \dots, J-1\}$ are unused). -/
  gamma : ℕ → ℝ
  /-- Threshold differences $\Delta_{\gamma, j}$ so that $Y$'s $j$-th threshold is
  $\gamma_j + \Delta_{\gamma, j}$. -/
  deltaGamma : ℕ → ℝ
  /-- Strict monotonicity of $X$'s interior thresholds $\gamma_1 < \dots < \gamma_{J-1}$. -/
  strictMono_gamma : ∀ ⦃j k : ℕ⦄, 1 ≤ j → j < k → k ≤ J - 1 → gamma j < gamma k
  /-- Strict monotonicity of $Y$'s interior thresholds
  $\gamma_1 + \Delta_{\gamma, 1} < \dots < \gamma_{J-1} + \Delta_{\gamma, J-1}$. -/
  strictMono_gammaY : ∀ ⦃j k : ℕ⦄, 1 ≤ j → j < k → k ≤ J - 1 →
    gamma j + deltaGamma j < gamma k + deltaGamma k

attribute [instance] OrdinalThresholdModel.isProbabilityMeasure_latentLawX
  OrdinalThresholdModel.isProbabilityMeasure_latentLawY

namespace OrdinalThresholdModel

/-- The $j$-th threshold for $Y$, namely $\gamma_j + \Delta_{\gamma, j}$. -/
def gammaY (M : OrdinalThresholdModel) (j : ℕ) : ℝ :=
  M.gamma j + M.deltaGamma j

/-- Unfolding identity for `OrdinalThresholdModel.gammaY`. -/
lemma gammaY_def (M : OrdinalThresholdModel) (j : ℕ) :
    M.gammaY j = M.gamma j + M.deltaGamma j :=
  rfl

/-- The latent CDF $F_X^*(x)$ of $X^*$. -/
def latentCdfX (M : OrdinalThresholdModel) (x : ℝ) : ℝ :=
  cdf M.latentLawX x

/-- The latent CDF $F_Y^*(x)$ of $Y^*$. -/
def latentCdfY (M : OrdinalThresholdModel) (x : ℝ) : ℝ :=
  cdf M.latentLawY x

/-- The latent quantile function $Q_X^*(\tau)$ of $X^*$. -/
def latentQuantileX (M : OrdinalThresholdModel) (τ : ℝ) : ℝ :=
  M.latentLawX.quantile τ

/-- The latent quantile function $Q_Y^*(\tau)$ of $Y^*$. -/
def latentQuantileY (M : OrdinalThresholdModel) (τ : ℝ) : ℝ :=
  M.latentLawY.quantile τ

/-- The ordinal CDF $F_X(j)$ of $X$ at category $j \in \{0, 1, \dots, J\}$, equal to $0$ at
$j = 0$, $F_X^*(\gamma_j)$ for $1 \le j \le J - 1$, and $1$ for $j \ge J$. -/
def ordinalCdfX (M : OrdinalThresholdModel) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ M.J - 1 then M.latentCdfX (M.gamma j) else 1

/-- The ordinal CDF $F_Y(j)$ of $Y$ at category $j \in \{0, 1, \dots, J\}$, equal to $0$ at
$j = 0$, $F_Y^*(\gamma_j + \Delta_{\gamma, j})$ for $1 \le j \le J - 1$, and $1$ for $j \ge J$. -/
def ordinalCdfY (M : OrdinalThresholdModel) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ M.J - 1 then M.latentCdfY (M.gammaY j) else 1

@[simp]
lemma ordinalCdfX_zero (M : OrdinalThresholdModel) : M.ordinalCdfX 0 = 0 := by
  simp [ordinalCdfX]

@[simp]
lemma ordinalCdfY_zero (M : OrdinalThresholdModel) : M.ordinalCdfY 0 = 0 := by
  simp [ordinalCdfY]

lemma ordinalCdfX_of_mem (M : OrdinalThresholdModel) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ M.J - 1) :
    M.ordinalCdfX j = cdf M.latentLawX (M.gamma j) := by
  have hj0 : j ≠ 0 := by omega
  simp [ordinalCdfX, hj0, hj2, latentCdfX]

lemma ordinalCdfY_of_mem (M : OrdinalThresholdModel) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ M.J - 1) :
    M.ordinalCdfY j = cdf M.latentLawY (M.gamma j + M.deltaGamma j) := by
  have hj0 : j ≠ 0 := by omega
  simp [ordinalCdfY, hj0, hj2, latentCdfY, gammaY]

lemma ordinalCdfX_of_ge_J (M : OrdinalThresholdModel) {j : ℕ} (hj : M.J ≤ j) :
    M.ordinalCdfX j = 1 := by
  have h2 := M.two_le_J
  have hj0 : j ≠ 0 := by omega
  have hnot : ¬ j ≤ M.J - 1 := by omega
  simp [ordinalCdfX, hj0, hnot]

lemma ordinalCdfY_of_ge_J (M : OrdinalThresholdModel) {j : ℕ} (hj : M.J ≤ j) :
    M.ordinalCdfY j = 1 := by
  have h2 := M.two_le_J
  have hj0 : j ≠ 0 := by omega
  have hnot : ¬ j ≤ M.J - 1 := by omega
  simp [ordinalCdfY, hj0, hnot]

lemma ordinalCdfX_nonneg (M : OrdinalThresholdModel) (j : ℕ) : 0 ≤ M.ordinalCdfX j := by
  unfold ordinalCdfX latentCdfX
  split_ifs
  · exact le_rfl
  · exact cdf_nonneg _ _
  · exact zero_le_one

lemma ordinalCdfX_le_one (M : OrdinalThresholdModel) (j : ℕ) : M.ordinalCdfX j ≤ 1 := by
  unfold ordinalCdfX latentCdfX
  split_ifs
  · exact zero_le_one
  · exact cdf_le_one _ _
  · exact le_rfl

lemma ordinalCdfY_nonneg (M : OrdinalThresholdModel) (j : ℕ) : 0 ≤ M.ordinalCdfY j := by
  unfold ordinalCdfY latentCdfY
  split_ifs
  · exact le_rfl
  · exact cdf_nonneg _ _
  · exact zero_le_one

lemma ordinalCdfY_le_one (M : OrdinalThresholdModel) (j : ℕ) : M.ordinalCdfY j ≤ 1 := by
  unfold ordinalCdfY latentCdfY
  split_ifs
  · exact zero_le_one
  · exact cdf_le_one _ _
  · exact le_rfl

lemma monotone_ordinalCdfX (M : OrdinalThresholdModel) : Monotone M.ordinalCdfX := by
  have h2 := M.two_le_J
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [ordinalCdfX_zero]
    exact M.ordinalCdfX_nonneg b
  · have hb0 : b ≠ 0 := by omega
    by_cases hb : b ≤ M.J - 1
    · have ha : a ≤ M.J - 1 := hab.trans hb
      rw [M.ordinalCdfX_of_mem (by omega) ha, M.ordinalCdfX_of_mem (by omega) hb]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact monotone_cdf M.latentLawX (M.strictMono_gamma (by omega) hlt hb).le
    · rw [M.ordinalCdfX_of_ge_J (j := b) (by omega)]
      exact M.ordinalCdfX_le_one a

lemma monotone_ordinalCdfY (M : OrdinalThresholdModel) : Monotone M.ordinalCdfY := by
  have h2 := M.two_le_J
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [ordinalCdfY_zero]
    exact M.ordinalCdfY_nonneg b
  · have hb0 : b ≠ 0 := by omega
    by_cases hb : b ≤ M.J - 1
    · have ha : a ≤ M.J - 1 := hab.trans hb
      rw [M.ordinalCdfY_of_mem (by omega) ha, M.ordinalCdfY_of_mem (by omega) hb]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact monotone_cdf M.latentLawY (M.strictMono_gammaY (by omega) hlt hb).le
    · rw [M.ordinalCdfY_of_ge_J (j := b) (by omega)]
      exact M.ordinalCdfY_le_one a

end OrdinalThresholdModel

/-! ### Explicit Discretization Formula of Assumption 2.1 -/

/-- Explicit category assignment $X = \sum_{j=1}^J j \mathbf{1}_{\gamma_{j-1} < X^* \le \gamma_j}$
from a latent real value $x^*$ given thresholds $\gamma_1 < \dots < \gamma_{J-1}$ (with boundary
conventions $\gamma_0 = -\infty$ and $\gamma_J = +\infty$). -/
def ordinalOfLatent (J : ℕ) (gamma : ℕ → ℝ) (x : ℝ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 J,
    if (j = 1 ∨ gamma (j - 1) < x) ∧ (j = J ∨ x ≤ gamma j) then j else 0

/-- For $2 \le J$ and strictly increasing thresholds $\gamma_1 < \dots < \gamma_{J-1}$, the
indicator sum `ordinalOfLatent J gamma x` lies in $\{1, \dots, J\}$ and satisfies
`ordinalOfLatent J gamma x ≤ k ↔ x ≤ gamma k` for every $k \in \{1, \dots, J - 1\}$. -/
theorem ordinalOfLatent_le_iff {J : ℕ} (hJ : 2 ≤ J) {gamma : ℕ → ℝ}
    (hmono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a < b → b ≤ J - 1 → gamma a < gamma b)
    (x : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ J - 1) :
    ordinalOfLatent J gamma x ≤ k ↔ x ≤ gamma k := by
  have hmono_le : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a ≤ b → b ≤ J - 1 → gamma a ≤ gamma b := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hmono ha hlt hb).le
  have hval : ∀ m ∈ Finset.Icc 1 J,
      (m = 1 ∨ gamma (m - 1) < x) ∧ (m = J ∨ x ≤ gamma m) →
      ordinalOfLatent J gamma x = m := by
    intro m hm hcond
    rw [ordinalOfLatent, Finset.sum_eq_single m]
    · simp [hcond]
    · intro j hj hjm
      simp only [Finset.mem_Icc] at hm hj
      suffices ¬((j = 1 ∨ gamma (j - 1) < x) ∧ (j = J ∨ x ≤ gamma j)) by simp [this]
      rintro ⟨hj_lo, hj_hi⟩
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · have hxm : gamma (m - 1) < x := by
          rcases hcond.1 with rfl | hx
          · omega
          · exact hx
        have hxj : x ≤ gamma j := by
          rcases hj_hi with rfl | hx
          · omega
          · exact hx
        have hgm : gamma j ≤ gamma (m - 1) := hmono_le hj.1 (by omega) (by omega)
        linarith
      · have hxm : x ≤ gamma m := by
          rcases hcond.2 with rfl | hx
          · omega
          · exact hx
        have hxj : gamma (j - 1) < x := by
          rcases hj_lo with rfl | hx
          · omega
          · exact hx
        have hgm : gamma m ≤ gamma (j - 1) := hmono_le hm.1 (by omega) (by omega)
        linarith
    · intro hm_not
      exfalso
      exact hm_not hm
  by_cases hex : ∃ m ∈ Finset.Icc 1 J,
      (m = 1 ∨ gamma (m - 1) < x) ∧ (m = J ∨ x ≤ gamma m)
  · obtain ⟨m, hm, hcond⟩ := hex
    rw [hval m hm hcond]
    simp only [Finset.mem_Icc] at hm
    constructor
    · intro hmk
      rcases hcond.2 with rfl | hxm
      · omega
      · exact hxm.trans (hmono_le hm.1 hmk hk2)
    · intro hxk
      by_contra hmk
      have hxm : gamma (m - 1) < x := by
        rcases hcond.1 with rfl | hx
        · omega
        · exact hx
      have hgk : gamma k ≤ gamma (m - 1) := hmono_le hk1 (by omega) (by omega)
      linarith
  · push Not at hex
    exfalso
    by_cases h1 : x ≤ gamma 1
    · have h := hex 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Or.inl rfl)
      linarith
    · push Not at h1
      have hset : (Finset.filter (fun m ↦ ¬ x ≤ gamma m) (Finset.Icc 1 (J - 1))).Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, not_le.mpr h1⟩⟩
      set m₀ := (Finset.filter (fun m ↦ ¬ x ≤ gamma m) (Finset.Icc 1 (J - 1))).max' hset
      have hm₀_mem := Finset.mem_filter.mp (Finset.max'_mem _ hset)
      have hm₀_Icc := Finset.mem_Icc.mp hm₀_mem.1
      have hm₀_lt : gamma m₀ < x := not_le.mp hm₀_mem.2
      by_cases hm₀_top : m₀ = J - 1
      · have hJ_sub : (m₀ + 1) - 1 = m₀ := by omega
        have h := hex (m₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Or.inr (by rwa [hJ_sub]))
        omega
      · have hnext_not : ¬ ¬ x ≤ gamma (m₀ + 1) := by
          intro hnot
          have hle_max : m₀ + 1 ≤ m₀ := Finset.le_max' _ (m₀ + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩)
          omega
        push Not at hnext_not
        have hsub : (m₀ + 1) - 1 = m₀ := by omega
        have h := hex (m₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Or.inr (by rwa [hsub]))
        linarith

/-- The cumulative distribution function of the discretized variable `ordinalOfLatent J gamma X*`
at every interior category $k \in \{1, \dots, J - 1\}$ equals $F_X^*(\gamma_k)$, matching
Assumption 2.1 (`\label{a:ordinal}`). -/
theorem measureReal_ordinalOfLatent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Xstar : Ω → ℝ} (hX : Measurable Xstar)
    {J : ℕ} (hJ : 2 ≤ J) {gamma : ℕ → ℝ}
    (hmono : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a < b → b ≤ J - 1 → gamma a < gamma b)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ J - 1) :
    P.real {ω | ordinalOfLatent J gamma (Xstar ω) ≤ k} =
      cdf (P.map Xstar) (gamma k) := by
  have hset : {ω | ordinalOfLatent J gamma (Xstar ω) ≤ k} = Xstar ⁻¹' Iic (gamma k) := by
    ext ω
    simp [ordinalOfLatent_le_iff hJ hmono (Xstar ω) hk1 hk2]
  rw [hset, ← map_measureReal_apply hX measurableSet_Iic, cdf_eq_real]

/-! ### Threshold Shift Assumptions (Assumption 2.2 and Assumption 2.3) -/

/-- Assumption 2.2 (`\label{a:thresh-shift}`): the thresholds for $X$ and $Y$ differ by a common
constant $\Delta_{\gamma, j} = \Delta_\gamma$ for all $j = 1, \dots, J - 1$. -/
def IsConstantThresholdShift (M : OrdinalThresholdModel) : Prop :=
  ∃ delta : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.deltaGamma j = delta

/-- Unfolding characterization of `IsConstantThresholdShift`. -/
@[simp, grind =]
lemma isConstantThresholdShift_iff (M : OrdinalThresholdModel) :
    IsConstantThresholdShift M ↔
      ∃ delta : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.deltaGamma j = delta :=
  Iff.rfl

/-- Assumption 2.3 (`\label{a:thresh-le0}`): each threshold for $Y$ is no greater than the
corresponding threshold for $X$, i.e., $\Delta_{\gamma, j} \le 0$ for all $j = 1, \dots, J - 1$. -/
def IsNonposThresholdShift (M : OrdinalThresholdModel) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.deltaGamma j ≤ 0

/-- Unfolding characterization of `IsNonposThresholdShift`. -/
@[simp, grind =]
lemma isNonposThresholdShift_iff (M : OrdinalThresholdModel) :
    IsNonposThresholdShift M ↔ ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.deltaGamma j ≤ 0 :=
  Iff.rfl

/-- Homogeneous reporting ($\Delta_{\gamma, j} = 0$ for all $j$) implies both Assumption 2.2
and Assumption 2.3. -/
theorem isConstantThresholdShift_and_isNonpos_of_zero_shift (M : OrdinalThresholdModel)
    (hzero : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → M.deltaGamma j = 0) :
    IsConstantThresholdShift M ∧ IsNonposThresholdShift M :=
  ⟨⟨0, hzero⟩, fun j hj1 hj2 ↦ (hzero j hj1 hj2).le⟩

end Papers.arxiv_2501_05338
