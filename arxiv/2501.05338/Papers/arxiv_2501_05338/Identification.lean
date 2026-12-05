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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2501_05338.Setting

/-!
# Identification of Within-Group and Between-Group Latent Inequality

This module formalizes the nonparametric identification theorems of Section 2.2, Section 2.3,
and the empirical-illustration instantiations of Section 4 in Kaplan and Zhao (2023),
*Comparing latent inequality with ordinal data* (`arXiv:2501.05338v1`,
*The Econometrics Journal* 26, 189–214).

## Main declarations

- `Papers.arxiv_2501_05338.within_group_iqr_lt` &
  `Papers.arxiv_2501_05338.within_group_iqr_gt`: Theorem 2.1, proving
  that a crossing $F_X(j) < F_Y(j)$ and $F_Y(k) < F_X(k)$ at categories $j < k$ under a constant
  threshold shift implies $Q_X^*(\tau_2) - Q_X^*(\tau_1) < \gamma_k - \gamma_j < Q_Y^*(\tau_2) -
  Q_Y^*(\tau_1)$ for all $\tau_1 \in (F_X(j), F_Y(j)]$ and $\tau_2 \in (F_Y(k), F_X(k)] \cap
  (0, 1)$ (and symmetrically when $F_Y(j) < F_X(j)$ and $F_X(k) < F_Y(k)$).
- `Papers.arxiv_2501_05338.IsOrdinalSingleCrossing`,
  `Papers.arxiv_2501_05338.singleCrossingLowSet`,
  `Papers.arxiv_2501_05338.singleCrossingHighSet`, and
  `Papers.arxiv_2501_05338.within_group_single_crossing`: Corollary 2.1,
  extending Theorem 2.1 to the union of interquantile intervals across a single crossing at $m$.
- `Papers.arxiv_2501_05338.IsMedianPreservingSpread` and
  `Papers.arxiv_2501_05338.medianPreservingSpread_singleCrossing_iqr`: connection to the
  Allison–Foster (2004) median-preserving spread.
- `Papers.arxiv_2501_05338.betweenTargetCell`, `Papers.arxiv_2501_05338.betweenTargetSetX`,
  `Papers.arxiv_2501_05338.betweenTargetSetY`,
  `Papers.arxiv_2501_05338.between_group_quantile_gt`, and
  `Papers.arxiv_2501_05338.between_group_quantile_lt`: Theorem 2.2,
  showing $Q_X^*(\tau) > Q_Y^*(\tau)$ for all $\tau \in \mathcal{T}_X \cap (0, 1)$ whenever
  $\Delta_{\gamma, j} \le 0$ for all $j$.
- `Papers.arxiv_2501_05338.quantile_utility_preference_iff`: $\tau$-quantile utility
  maximization invariance under strictly increasing continuous transformations.

## Source correspondence

From `Kaplan_Zhao_2023_ordinal_AM_arXiv.tex` (`arXiv:2501.05338v1`):

- Section 2.2, Theorem 2.1 & Figure 2: `within_group_iqr_lt`, `within_group_iqr_gt`.
- Section 2.2, Corollary 2.1: `IsOrdinalSingleCrossing`, `singleCrossingLowSet`,
  `singleCrossingHighSet`, `within_group_single_crossing`.
- Section 2.2 (p. 194): `IsMedianPreservingSpread`, `medianPreservingSpread_singleCrossing_iqr`.
- Section 2.3, Theorem 2.2: `betweenTargetCell`, `betweenTargetSetX`, `betweenTargetSetY`,
  `between_group_quantile_gt`, `between_group_quantile_lt`, `quantile_utility_preference_iff`.
- Section 4, Table 1: non-vacuity and empirical-pattern instantiations
  `nhis_generalHealth_2006_2008_singleCrossing` and `nhis_generalHealth_education_between`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2501_05338

/-! ### Within-Group Inequality Identification (Theorem 2.1 and Corollary 2.1) -/

section WithinGroup

/-- **Theorem 2.1 (`\label{res:within}`, first direction)**: Under Assumption 2.1 (`M`) and
Assumption 2.2 (`IsConstantThresholdShift M`), if there exist categories $1 \le j < k \le J - 1$
with $F_X(j) < F_Y(j)$ and $F_Y(k) < F_X(k)$, then for every $\tau_1 \in (F_X(j), F_Y(j)]$ and
every $\tau_2 \in (F_Y(k), F_X(k)]$ with $\tau_2 < 1$ (or $\{z \mid \tau_2 \le F_Y^*(z)\}$
nonempty),
$$Q_X^*(\tau_2) - Q_X^*(\tau_1) < \gamma_k - \gamma_j < Q_Y^*(\tau_2) - Q_Y^*(\tau_1),$$
and in particular $Q_X^*(\tau_2) - Q_X^*(\tau_1) < Q_Y^*(\tau_2) - Q_Y^*(\tau_1)$. -/
theorem within_group_iqr_lt (M : OrdinalThresholdModel) (hshift : IsConstantThresholdShift M)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (hk2 : k ≤ M.J - 1)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Set.Ioc (M.ordinalCdfX j) (M.ordinalCdfY j))
    (hτ₂ : τ₂ ∈ Set.Ioc (M.ordinalCdfY k) (M.ordinalCdfX k))
    (hneY : {z : ℝ | τ₂ ≤ cdf M.latentLawY z}.Nonempty) :
    M.latentQuantileX τ₂ - M.latentQuantileX τ₁ < M.gamma k - M.gamma j ∧
      M.gamma k - M.gamma j < M.latentQuantileY τ₂ - M.latentQuantileY τ₁ := by
  obtain ⟨delta, hdelta⟩ := hshift
  have hj2 : j ≤ M.J - 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have hτ₁_pos : 0 < τ₁ := (M.ordinalCdfX_nonneg j).trans_lt hτ₁.1
  have hτ₂_pos : 0 < τ₂ := (M.ordinalCdfY_nonneg k).trans_lt hτ₂.1
  have hτ₁_lt_one : τ₁ < 1 := by
    calc
      τ₁ ≤ M.ordinalCdfY j := hτ₁.2
      _ ≤ M.ordinalCdfY k := M.monotone_ordinalCdfY hjk.le
      _ < τ₂ := hτ₂.1
      _ ≤ M.ordinalCdfX k := hτ₂.2
      _ ≤ 1 := M.ordinalCdfX_le_one k
  -- Bounds for Y* quantiles using the shifted thresholds γ_j + Δ_γ and γ_k + Δ_γ
  have hQY₁ : M.latentQuantileY τ₁ ≤ M.gamma j + delta := by
    refine quantile_le_of_le_cdf hτ₁_pos ?_
    have hFYj := M.ordinalCdfY_of_mem hj1 hj2
    rw [hdelta j hj1 hj2] at hFYj
    exact hFYj ▸ hτ₁.2
  have hQY₂ : M.gamma k + delta < M.latentQuantileY τ₂ := by
    refine lt_quantile_of_cdf_lt hneY ?_
    have hFYk := M.ordinalCdfY_of_mem hk1 hk2
    rw [hdelta k hk1 hk2] at hFYk
    exact hFYk ▸ hτ₂.1
  -- Bounds for X* quantiles using the thresholds γ_j and γ_k
  have hQX₁ : M.gamma j < M.latentQuantileX τ₁ := by
    refine lt_quantile_of_cdf_lt_of_lt_one hτ₁_lt_one ?_
    exact M.ordinalCdfX_of_mem hj1 hj2 ▸ hτ₁.1
  have hQX₂ : M.latentQuantileX τ₂ ≤ M.gamma k := by
    refine quantile_le_of_le_cdf hτ₂_pos ?_
    exact M.ordinalCdfX_of_mem hk1 hk2 ▸ hτ₂.2
  exact ⟨by linarith, by linarith⟩

/-- Interior-level corollary of `within_group_iqr_lt` for $\tau_2 < 1$, where nonemptiness of
$\{z \mid \tau_2 \le F_Y^*(z)\}$ holds automatically. -/
theorem within_group_iqr_lt_of_lt_one (M : OrdinalThresholdModel)
    (hshift : IsConstantThresholdShift M)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (hk2 : k ≤ M.J - 1)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Set.Ioc (M.ordinalCdfX j) (M.ordinalCdfY j))
    (hτ₂ : τ₂ ∈ Set.Ioc (M.ordinalCdfY k) (M.ordinalCdfX k)) (hτ₂_lt : τ₂ < 1) :
    M.latentQuantileX τ₂ - M.latentQuantileX τ₁ < M.latentQuantileY τ₂ - M.latentQuantileY τ₁ := by
  have h := within_group_iqr_lt M hshift hj1 hjk hk2 hτ₁ hτ₂
    (M.latentLawY.nonempty_setOf_le_cdf hτ₂_lt)
  exact h.1.trans h.2

/-- **Theorem 2.1 (`\label{res:within}`, symmetric direction)**: Under Assumption 2.1 (`M`) and
Assumption 2.2 (`IsConstantThresholdShift M`), if $F_Y(j) < F_X(j)$ and $F_X(k) < F_Y(k)$ for
categories $1 \le j < k \le J - 1$, then for every $\tau_1 \in (F_Y(j), F_X(j)]$ and
$\tau_2 \in (F_X(k), F_Y(k)]$ with $\{z \mid \tau_2 \le F_X^*(z)\}$ nonempty,
$$Q_Y^*(\tau_2) - Q_Y^*(\tau_1) < \gamma_k - \gamma_j < Q_X^*(\tau_2) - Q_X^*(\tau_1).$$ -/
theorem within_group_iqr_gt (M : OrdinalThresholdModel) (hshift : IsConstantThresholdShift M)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) (hk2 : k ≤ M.J - 1)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Set.Ioc (M.ordinalCdfY j) (M.ordinalCdfX j))
    (hτ₂ : τ₂ ∈ Set.Ioc (M.ordinalCdfX k) (M.ordinalCdfY k))
    (hneX : {z : ℝ | τ₂ ≤ cdf M.latentLawX z}.Nonempty) :
    M.latentQuantileY τ₂ - M.latentQuantileY τ₁ < M.gamma k - M.gamma j ∧
      M.gamma k - M.gamma j < M.latentQuantileX τ₂ - M.latentQuantileX τ₁ := by
  obtain ⟨delta, hdelta⟩ := hshift
  have hj2 : j ≤ M.J - 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have hτ₁_pos : 0 < τ₁ := (M.ordinalCdfY_nonneg j).trans_lt hτ₁.1
  have hτ₂_pos : 0 < τ₂ := (M.ordinalCdfX_nonneg k).trans_lt hτ₂.1
  have hτ₁_lt_one : τ₁ < 1 := by
    calc
      τ₁ ≤ M.ordinalCdfX j := hτ₁.2
      _ ≤ M.ordinalCdfX k := M.monotone_ordinalCdfX hjk.le
      _ < τ₂ := hτ₂.1
      _ ≤ M.ordinalCdfY k := hτ₂.2
      _ ≤ 1 := M.ordinalCdfY_le_one k
  have hQX₁ : M.latentQuantileX τ₁ ≤ M.gamma j :=
    quantile_le_of_le_cdf hτ₁_pos (M.ordinalCdfX_of_mem hj1 hj2 ▸ hτ₁.2)
  have hQX₂ : M.gamma k < M.latentQuantileX τ₂ :=
    lt_quantile_of_cdf_lt hneX (M.ordinalCdfX_of_mem hk1 hk2 ▸ hτ₂.1)
  have hQY₁ : M.gamma j + delta < M.latentQuantileY τ₁ := by
    refine lt_quantile_of_cdf_lt_of_lt_one hτ₁_lt_one ?_
    have hFYj := M.ordinalCdfY_of_mem hj1 hj2
    rw [hdelta j hj1 hj2] at hFYj
    exact hFYj ▸ hτ₁.1
  have hQY₂ : M.latentQuantileY τ₂ ≤ M.gamma k + delta := by
    refine quantile_le_of_le_cdf hτ₂_pos ?_
    have hFYk := M.ordinalCdfY_of_mem hk1 hk2
    rw [hdelta k hk1 hk2] at hFYk
    exact hFYk ▸ hτ₂.2
  exact ⟨by linarith, by linarith⟩

/-- Single crossing of the ordinal CDFs at category $m \in \{1, \dots, J - 1\}$: $F_X(j) < F_Y(j)$
for all $1 \le j \le m$ and $F_X(j) > F_Y(j)$ for all $m < j \le J - 1$. -/
def IsOrdinalSingleCrossing (M : OrdinalThresholdModel) (m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ M.J - 1 ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ m → M.ordinalCdfX j < M.ordinalCdfY j) ∧
    (∀ j : ℕ, m < j → j ≤ M.J - 1 → M.ordinalCdfY j < M.ordinalCdfX j)

/-- Unfolding characterization of `IsOrdinalSingleCrossing`. -/
@[simp, grind =]
lemma isOrdinalSingleCrossing_iff (M : OrdinalThresholdModel) (m : ℕ) :
    IsOrdinalSingleCrossing M m ↔
      1 ≤ m ∧ m ≤ M.J - 1 ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ m → M.ordinalCdfX j < M.ordinalCdfY j) ∧
        (∀ j : ℕ, m < j → j ≤ M.J - 1 → M.ordinalCdfY j < M.ordinalCdfX j) :=
  Iff.rfl

/-- Lower quantile target union $\mathcal{T}_1 = \bigcup_{j=1}^m (F_X(j), F_Y(j)]$ of
Corollary 2.1 (`\label{res:within-SC}`). -/
def singleCrossingLowSet (M : OrdinalThresholdModel) (m : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.Icc 1 m, Set.Ioc (M.ordinalCdfX j) (M.ordinalCdfY j)

/-- Unfolding identity for `singleCrossingLowSet`. -/
@[simp, grind =]
lemma singleCrossingLowSet_def (M : OrdinalThresholdModel) (m : ℕ) :
    singleCrossingLowSet M m =
      ⋃ j ∈ Finset.Icc 1 m, Set.Ioc (M.ordinalCdfX j) (M.ordinalCdfY j) :=
  rfl

/-- Upper quantile target union $\mathcal{T}_2 = \bigcup_{j=m+1}^{J-1} (F_Y(j), F_X(j)]$ of
Corollary 2.1 (`\label{res:within-SC}`). -/
def singleCrossingHighSet (M : OrdinalThresholdModel) (m : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.Icc (m + 1) (M.J - 1), Set.Ioc (M.ordinalCdfY j) (M.ordinalCdfX j)

/-- Unfolding identity for `singleCrossingHighSet`. -/
@[simp, grind =]
lemma singleCrossingHighSet_def (M : OrdinalThresholdModel) (m : ℕ) :
    singleCrossingHighSet M m =
      ⋃ j ∈ Finset.Icc (m + 1) (M.J - 1), Set.Ioc (M.ordinalCdfY j) (M.ordinalCdfX j) :=
  rfl

/-- Under a single crossing at $m$ with $m < J - 1$, both target sets $\mathcal{T}_1$ and
$\mathcal{T}_2$ of Corollary 2.1 are nonempty. -/
theorem singleCrossingLowSet_nonempty_and_highSet_nonempty (M : OrdinalThresholdModel) {m : ℕ}
    (hsc : IsOrdinalSingleCrossing M m) (hm_lt : m < M.J - 1) :
    (singleCrossingLowSet M m).Nonempty ∧ (singleCrossingHighSet M m).Nonempty := by
  rcases hsc with ⟨hm1, _, hlo, hhi⟩
  refine ⟨⟨M.ordinalCdfY 1, ?_⟩, ⟨M.ordinalCdfX (m + 1), ?_⟩⟩
  · simp only [singleCrossingLowSet, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨1, ⟨le_rfl, hm1⟩, Set.right_mem_Ioc.mpr (hlo 1 le_rfl hm1)⟩
  · simp only [singleCrossingHighSet, Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨m + 1, ⟨le_rfl, by omega⟩,
      Set.right_mem_Ioc.mpr (hhi (m + 1) (by omega) (by omega))⟩

/-- **Corollary 2.1 (`\label{res:within-SC}`)**: Under Assumption 2.1 (`M`), Assumption 2.2
(`IsConstantThresholdShift M`), and a single crossing of the ordinal CDFs at category $m$, every
$\tau_1 \in \mathcal{T}_1$ and $\tau_2 \in \mathcal{T}_2$ (with $\{z \mid \tau_2 \le F_Y^*(z)\}$
nonempty, e.g. $\tau_2 < 1$) satisfy
$$Q_X^*(\tau_2) - Q_X^*(\tau_1) < Q_Y^*(\tau_2) - Q_Y^*(\tau_1).$$ -/
theorem within_group_single_crossing (M : OrdinalThresholdModel)
    (hshift : IsConstantThresholdShift M) {m : ℕ} (hsc : IsOrdinalSingleCrossing M m)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ singleCrossingLowSet M m)
    (hτ₂ : τ₂ ∈ singleCrossingHighSet M m)
    (hneY : {z : ℝ | τ₂ ≤ cdf M.latentLawY z}.Nonempty) :
    M.latentQuantileX τ₂ - M.latentQuantileX τ₁ < M.latentQuantileY τ₂ - M.latentQuantileY τ₁ := by
  have hsc_bounds : 1 ≤ m ∧ m ≤ M.J - 1 := ⟨hsc.1, hsc.2.1⟩
  simp only [singleCrossingLowSet, singleCrossingHighSet, Set.mem_iUnion, Finset.mem_Icc] at hτ₁ hτ₂
  rcases hτ₁ with ⟨j, ⟨hj1, hjm⟩, hτ₁j⟩
  rcases hτ₂ with ⟨k, ⟨hmk, hk2⟩, hτ₂k⟩
  have h := within_group_iqr_lt M hshift hj1 (by omega : j < k) (hk2.trans (by omega))
    hτ₁j hτ₂k hneY
  exact h.1.trans h.2

/-- Strict Allison–Foster (2004) ordinal median-preserving spread: $X$ and $Y$ share a median
category $m$ ($F_X(m) < 1/2 \le F_X(m + 1)$ and $F_Y(m) < 1/2 \le F_Y(m + 1)$) while $Y$ moves
probability mass strictly outward from $m$ ($F_X(j) < F_Y(j)$ for $1 \le j \le m$ and
$F_Y(j) < F_X(j)$ for $m < j \le J - 1$). -/
def IsMedianPreservingSpread (M : OrdinalThresholdModel) (m : ℕ) : Prop :=
  1 ≤ m ∧ m + 1 ≤ M.J - 1 ∧
    M.ordinalCdfX m < 1 / 2 ∧ 1 / 2 ≤ M.ordinalCdfX (m + 1) ∧
    M.ordinalCdfY m < 1 / 2 ∧ 1 / 2 ≤ M.ordinalCdfY (m + 1) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ m → M.ordinalCdfX j < M.ordinalCdfY j) ∧
    (∀ j : ℕ, m < j → j ≤ M.J - 1 → M.ordinalCdfY j < M.ordinalCdfX j)

/-- Any strict ordinal median-preserving spread induces a single crossing at $m$ and hence implies
strictly larger latent interquantile ranges for $Y^*$ across $\mathcal{T}_1 \times \mathcal{T}_2$
(Section 2.2, p. 194). -/
theorem medianPreservingSpread_singleCrossing_iqr (M : OrdinalThresholdModel)
    (hshift : IsConstantThresholdShift M) {m : ℕ} (hmps : IsMedianPreservingSpread M m)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ singleCrossingLowSet M m)
    (hτ₂ : τ₂ ∈ singleCrossingHighSet M m)
    (hneY : {z : ℝ | τ₂ ≤ cdf M.latentLawY z}.Nonempty) :
    M.latentQuantileX τ₂ - M.latentQuantileX τ₁ < M.latentQuantileY τ₂ - M.latentQuantileY τ₁ := by
  rcases hmps with ⟨hm1, hm2, _, _, _, _, hlo, hhi⟩
  exact within_group_single_crossing M hshift ⟨hm1, by omega, hlo, hhi⟩ hτ₁ hτ₂ hneY

end WithinGroup

/-! ### Between-Group Inequality Identification (Theorem 2.2) -/

section BetweenGroup

/-- Category-$j$ quantile interval $\mathcal{T}_{Xj} = (F_X(j), F_Y(j)]$ of Theorem 2.2
(`\label{res:between}`). Note that `Set.Ioc a b` is automatically empty when $F_Y(j) \le F_X(j)$.
-/
def betweenTargetCell (M : OrdinalThresholdModel) (j : ℕ) : Set ℝ :=
  Set.Ioc (M.ordinalCdfX j) (M.ordinalCdfY j)

/-- Unfolding identity for `betweenTargetCell`. -/
@[simp, grind =]
lemma betweenTargetCell_def (M : OrdinalThresholdModel) (j : ℕ) :
    betweenTargetCell M j = Set.Ioc (M.ordinalCdfX j) (M.ordinalCdfY j) :=
  rfl

/-- Target quantile set $\mathcal{T}_X = \bigcup_{j=1}^{J-1} \mathcal{T}_{Xj}$ of Theorem 2.2
(`\label{res:between}`). -/
def betweenTargetSetX (M : OrdinalThresholdModel) : Set ℝ :=
  ⋃ j ∈ Finset.Icc 1 (M.J - 1), betweenTargetCell M j

/-- Unfolding identity for `betweenTargetSetX`. -/
@[simp, grind =]
lemma betweenTargetSetX_def (M : OrdinalThresholdModel) :
    betweenTargetSetX M = ⋃ j ∈ Finset.Icc 1 (M.J - 1), betweenTargetCell M j :=
  rfl

/-- Symmetric target quantile set $\mathcal{T}_Y = \bigcup_{j=1}^{J-1} (F_Y(j), F_X(j)]$ of
Theorem 2.2 (`\label{res:between}`). -/
def betweenTargetSetY (M : OrdinalThresholdModel) : Set ℝ :=
  ⋃ j ∈ Finset.Icc 1 (M.J - 1), Set.Ioc (M.ordinalCdfY j) (M.ordinalCdfX j)

/-- Unfolding identity for `betweenTargetSetY`. -/
@[simp, grind =]
lemma betweenTargetSetY_def (M : OrdinalThresholdModel) :
    betweenTargetSetY M =
      ⋃ j ∈ Finset.Icc 1 (M.J - 1), Set.Ioc (M.ordinalCdfY j) (M.ordinalCdfX j) :=
  rfl

/-- **Theorem 2.2 (`\label{res:between}`, main statement)**: Under Assumption 2.1 (`M`) and
Assumption 2.3 (`IsNonposThresholdShift M`, i.e. $\Delta_{\gamma, j} \le 0$ for all
$j = 1, \dots, J - 1$), every $\tau \in \mathcal{T}_X$ with $\{z \mid \tau \le F_X^*(z)\}$
nonempty (in particular, every $\tau \in \mathcal{T}_X \cap (0, 1)$) satisfies
$$Q_Y^*(\tau) < Q_X^*(\tau).$$ -/
theorem between_group_quantile_gt (M : OrdinalThresholdModel)
    (hnonpos : IsNonposThresholdShift M) {τ : ℝ} (hτ : τ ∈ betweenTargetSetX M)
    (hneX : {z : ℝ | τ ≤ cdf M.latentLawX z}.Nonempty) :
    M.latentQuantileY τ < M.latentQuantileX τ := by
  simp only [betweenTargetSetX, betweenTargetCell, Set.mem_iUnion, Finset.mem_Icc] at hτ
  rcases hτ with ⟨j, ⟨hj1, hj2⟩, hτj⟩
  have hτ_pos : 0 < τ := (M.ordinalCdfX_nonneg j).trans_lt hτj.1
  have hle_FY : τ ≤ cdf M.latentLawY (M.gamma j) := by
    calc
      τ ≤ M.ordinalCdfY j := hτj.2
      _ = cdf M.latentLawY (M.gamma j + M.deltaGamma j) := M.ordinalCdfY_of_mem hj1 hj2
      _ ≤ cdf M.latentLawY (M.gamma j) :=
        monotone_cdf M.latentLawY (by linarith [hnonpos j hj1 hj2])
  have hQY : M.latentQuantileY τ ≤ M.gamma j := quantile_le_of_le_cdf hτ_pos hle_FY
  have hQX : M.gamma j < M.latentQuantileX τ :=
    lt_quantile_of_cdf_lt hneX (M.ordinalCdfX_of_mem hj1 hj2 ▸ hτj.1)
  exact hQY.trans_lt hQX

/-- Interior-level corollary of `between_group_quantile_gt` for $\tau < 1$. -/
theorem between_group_quantile_gt_of_lt_one (M : OrdinalThresholdModel)
    (hnonpos : IsNonposThresholdShift M) {τ : ℝ} (hτ : τ ∈ betweenTargetSetX M)
    (hτ_lt : τ < 1) :
    M.latentQuantileY τ < M.latentQuantileX τ :=
  between_group_quantile_gt M hnonpos hτ (M.latentLawX.nonempty_setOf_le_cdf hτ_lt)

/-- **Theorem 2.2 (`\label{res:between}`, symmetric statement)**: When $\Delta_{\gamma, j} \ge 0$
for all $j = 1, \dots, J - 1$, every $\tau \in \mathcal{T}_Y$ with $\{z \mid \tau \le F_Y^*(z)\}$
nonempty satisfies $Q_X^*(\tau) < Q_Y^*(\tau)$. -/
theorem between_group_quantile_lt (M : OrdinalThresholdModel)
    (hnonneg : ∀ j : ℕ, 1 ≤ j → j ≤ M.J - 1 → 0 ≤ M.deltaGamma j)
    {τ : ℝ} (hτ : τ ∈ betweenTargetSetY M)
    (hneY : {z : ℝ | τ ≤ cdf M.latentLawY z}.Nonempty) :
    M.latentQuantileX τ < M.latentQuantileY τ := by
  simp only [betweenTargetSetY, Set.mem_iUnion, Finset.mem_Icc] at hτ
  rcases hτ with ⟨j, ⟨hj1, hj2⟩, hτj⟩
  have hτ_pos : 0 < τ := (M.ordinalCdfY_nonneg j).trans_lt hτj.1
  have hle_FX : τ ≤ cdf M.latentLawX (M.gamma j + M.deltaGamma j) := by
    calc
      τ ≤ M.ordinalCdfX j := hτj.2
      _ = cdf M.latentLawX (M.gamma j) := M.ordinalCdfX_of_mem hj1 hj2
      _ ≤ cdf M.latentLawX (M.gamma j + M.deltaGamma j) :=
        monotone_cdf M.latentLawX (by linarith [hnonneg j hj1 hj2])
  have hQX : M.latentQuantileX τ ≤ M.gamma j + M.deltaGamma j :=
    quantile_le_of_le_cdf hτ_pos hle_FX
  have hQY : M.gamma j + M.deltaGamma j < M.latentQuantileY τ :=
    lt_quantile_of_cdf_lt hneY (M.ordinalCdfY_of_mem hj1 hj2 ▸ hτj.1)
  exact hQX.trans_lt hQY

/-- **$\tau$-quantile utility maximization equivalence (Section 2.3, p. 195)**: for any strictly
increasing surjective utility function $u : \mathbb{R} \to \mathbb{R}$ and any $\tau \in (0, 1)$,
a $\tau$-quantile utility maximizer strictly prefers $u(X^*)$ over $u(Y^*)$ if and only if
$Q_X^*(\tau) > Q_Y^*(\tau)$. -/
theorem quantile_utility_preference_iff (M : OrdinalThresholdModel)
    {u : ℝ → ℝ} (hu_mono : StrictMono u) (hu_surj : Function.Surjective u)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (M.latentLawY.map u).quantile τ < (M.latentLawX.map u).quantile τ ↔
      M.latentQuantileY τ < M.latentQuantileX τ := by
  rw [quantile_map_of_strictMono M.latentLawY hu_mono hu_surj hτ0 hτ1,
    quantile_map_of_strictMono M.latentLawX hu_mono hu_surj hτ0 hτ1,
    hu_mono.lt_iff_lt]
  rfl

end BetweenGroup

/-! ### Non-Vacuity Witnesses and Section 4 Empirical Pattern Instantiations -/

section Examples

/-- Non-degenerate continuous Gaussian witness for `OrdinalThresholdModel` with $J = 5$
categories, shifted thresholds $\Delta_{\gamma, j} = -1/2 < 0$, $X^* \sim \mathrm{N}(1, 1)$, and
$Y^* \sim \mathrm{N}(0, 1)$, satisfying both `IsConstantThresholdShift` and
`IsNonposThresholdShift`. -/
def gaussianOrdinalModel : OrdinalThresholdModel where
  J := 5
  two_le_J := by omega
  latentLawX := gaussianReal 1 1
  latentLawY := gaussianReal 0 1
  gamma j := (j : ℝ) - 2
  deltaGamma _ := -1 / 2
  strictMono_gamma {j k} _ hjk _ := by
    have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    linarith
  strictMono_gammaY {j k} _ hjk _ := by
    have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    linarith

lemma gaussianOrdinalModel_isConstantShift :
    IsConstantThresholdShift gaussianOrdinalModel :=
  ⟨-1 / 2, fun _ _ _ ↦ rfl⟩

lemma gaussianOrdinalModel_isNonposShift :
    IsNonposThresholdShift gaussianOrdinalModel := by
  intro _ _ _
  dsimp [gaussianOrdinalModel]
  norm_num

/-- Concrete discrete spread witness for `OrdinalThresholdModel` with $J = 3$, thresholds
$\gamma_1 = 0 < \gamma_2 = 1$, zero threshold shift $\Delta_{\gamma, j} = 0$,
$X^* = \delta_1$, and $Y^* = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$. -/
def discreteSpreadOrdinalModel : OrdinalThresholdModel where
  J := 3
  two_le_J := by omega
  latentLawX := Measure.dirac 1
  latentLawY :=
    ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 2
  isProbabilityMeasure_latentLawX := inferInstance
  isProbabilityMeasure_latentLawY := ⟨by
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h1, ENNReal.ofReal_one]⟩
  gamma j := (j : ℝ) - 1
  deltaGamma _ := 0
  strictMono_gamma {j k} _ hjk _ := by
    have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    linarith
  strictMono_gammaY {j k} _ hjk _ := by
    have hlt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
    linarith

lemma discreteSpreadOrdinalModel_isConstantShift :
    IsConstantThresholdShift discreteSpreadOrdinalModel :=
  ⟨0, fun _ _ _ ↦ rfl⟩

/-- Direct concrete instantiation of Theorem 2.1 (`within_group_iqr_lt`) on
`discreteSpreadOrdinalModel` at categories $j = 1 < k = 2$ and quantiles
$\tau_1 = 1/4$, $\tau_2 = 3/4$. -/
theorem discreteSpreadOrdinalModel_within_group_iqr_lt :
    discreteSpreadOrdinalModel.latentQuantileX (3 / 4) -
      discreteSpreadOrdinalModel.latentQuantileX (1 / 4) <
      discreteSpreadOrdinalModel.gamma 2 - discreteSpreadOrdinalModel.gamma 1 ∧
    discreteSpreadOrdinalModel.gamma 2 - discreteSpreadOrdinalModel.gamma 1 <
      discreteSpreadOrdinalModel.latentQuantileY (3 / 4) -
        discreteSpreadOrdinalModel.latentQuantileY (1 / 4) := by
  have hFX1 : discreteSpreadOrdinalModel.ordinalCdfX 1 = 0 := by
    rw [discreteSpreadOrdinalModel.ordinalCdfX_of_mem (by omega) (show 1 ≤ 3 - 1 by omega),
      cdf_eq_real, Measure.real]
    change ((Measure.dirac (1 : ℝ)) (Set.Iic (((1 : ℕ) : ℝ) - 1))).toReal = 0
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    rw [ite_eq_right]
    · simp
    · norm_num
  have hFX2 : discreteSpreadOrdinalModel.ordinalCdfX 2 = 1 := by
    rw [discreteSpreadOrdinalModel.ordinalCdfX_of_mem (by omega) (show 2 ≤ 3 - 1 by omega),
      cdf_eq_real, Measure.real]
    change ((Measure.dirac (1 : ℝ)) (Set.Iic (((2 : ℕ) : ℝ) - 1))).toReal = 1
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    rw [ite_eq_left]
    · simp
    · norm_num
  have hFY1 : discreteSpreadOrdinalModel.ordinalCdfY 1 = 1 / 2 := by
    rw [discreteSpreadOrdinalModel.ordinalCdfY_of_mem (by omega) (show 1 ≤ 3 - 1 by omega),
      cdf_eq_real, Measure.real]
    change ((ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ))
      (Set.Iic (((1 : ℕ) : ℝ) - 1 + 0))).toReal = 1 / 2
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, smul_eq_mul]
    rw [ite_eq_left, ite_eq_right]
    · simp
    · norm_num
    · norm_num
  have hFY2 : discreteSpreadOrdinalModel.ordinalCdfY 2 = 1 / 2 := by
    rw [discreteSpreadOrdinalModel.ordinalCdfY_of_mem (by omega) (show 2 ≤ 3 - 1 by omega),
      cdf_eq_real, Measure.real]
    change ((ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ))
      (Set.Iic (((2 : ℕ) : ℝ) - 1 + 0))).toReal = 1 / 2
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, smul_eq_mul]
    rw [ite_eq_left, ite_eq_right]
    · simp
    · norm_num
    · norm_num
  exact within_group_iqr_lt discreteSpreadOrdinalModel
    discreteSpreadOrdinalModel_isConstantShift (j := 1) (k := 2) (by omega) (by omega)
    (show 2 ≤ 3 - 1 by omega)
    (by rw [hFX1, hFY1]; constructor <;> norm_num)
    (by rw [hFY2, hFX2]; constructor <;> norm_num)
    (discreteSpreadOrdinalModel.latentLawY.nonempty_setOf_le_cdf (by norm_num))

/-- Empirical single-crossing pattern from Section 4, Table 1 (rows 1–2):
general health in 2006 (`F_{2006}(1..4) = (0.0439, 0.1560, 0.4558, 0.7062)`) versus 2008
(`F_{2008}(1..4) = (0.0485, 0.1656, 0.4490, 0.6710)`) exhibits a single crossing at $m = 2$,
implying that under any latent threshold model with constant threshold shift, the latent 2008
70--16 interquantile range ($\tau_1 = 0.16$, $\tau_2 = 0.70$) is strictly wider than in 2006. -/
theorem nhis_generalHealth_2006_2008_singleCrossing (M : OrdinalThresholdModel)
    (hJ : M.J = 5) (hshift : IsConstantThresholdShift M)
    (hX1 : M.ordinalCdfX 1 = 0.0439) (hX2 : M.ordinalCdfX 2 = 0.1560)
    (hX3 : M.ordinalCdfX 3 = 0.4558) (hX4 : M.ordinalCdfX 4 = 0.7062)
    (hY1 : M.ordinalCdfY 1 = 0.0485) (hY2 : M.ordinalCdfY 2 = 0.1656)
    (hY3 : M.ordinalCdfY 3 = 0.4490) (hY4 : M.ordinalCdfY 4 = 0.6710) :
    IsOrdinalSingleCrossing M 2 ∧
      M.latentQuantileX 0.70 - M.latentQuantileX 0.16 <
        M.latentQuantileY 0.70 - M.latentQuantileY 0.16 := by
  have hsc : IsOrdinalSingleCrossing M 2 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro j hj1 hj2
      interval_cases j <;> linarith
    · intro j hj1 hj2
      have hj_cases : j = 3 ∨ j = 4 := by omega
      rcases hj_cases with rfl | rfl <;> linarith
  refine ⟨hsc, ?_⟩
  have hτ₁ : (0.16 : ℝ) ∈ singleCrossingLowSet M 2 := by
    simp only [singleCrossingLowSet, Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨2, ⟨by omega, by omega⟩, ?_⟩
    rw [hX2, hY2]
    constructor <;> norm_num
  have hτ₂ : (0.70 : ℝ) ∈ singleCrossingHighSet M 2 := by
    simp only [singleCrossingHighSet, Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨4, ⟨by omega, by omega⟩, ?_⟩
    rw [hY4, hX4]
    constructor <;> norm_num
  exact within_group_single_crossing M hshift hsc hτ₁ hτ₂
    (M.latentLawY.nonempty_setOf_le_cdf (by norm_num))

/-- Empirical between-group pattern from Section 4, Table 1 (rows 3–4):
low education (`F_X(1..4) = (0.0287, 0.1205, 0.3905, 0.6731)`) versus high education
(`F_Y(1..4) = (0.0161, 0.0734, 0.2957, 0.6427)`), where reversing $X$ and $Y$ places
$\tau = 0.35 \in (F_{\mathrm{high}}(3), F_{\mathrm{low}}(3)] = (0.2957, 0.3905]$, so under
$\Delta_{\gamma, j} \le 0$ the high-education latent $35$th percentile strictly exceeds the
low-education latent $35$th percentile. -/
theorem nhis_generalHealth_education_between (M : OrdinalThresholdModel)
    (hJ : 4 ≤ M.J) (hnonpos : IsNonposThresholdShift M)
    (hX3 : M.ordinalCdfX 3 = 0.2957) (hY3 : M.ordinalCdfY 3 = 0.3905) :
    M.latentQuantileY 0.35 < M.latentQuantileX 0.35 := by
  have hτ : (0.35 : ℝ) ∈ betweenTargetSetX M := by
    simp only [betweenTargetSetX, betweenTargetCell, Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨3, ⟨by omega, by omega⟩, ?_⟩
    rw [hX3, hY3]
    constructor <;> norm_num
  exact between_group_quantile_gt_of_lt_one M hnonpos hτ (by norm_num)

end Examples

end Papers.arxiv_2501_05338
