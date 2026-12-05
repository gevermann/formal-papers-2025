module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Measurability
public import Papers.arxiv_2501_13879.MixtureWeights

/-!
# Degenerate Components, Reduced Parameters, and $\mathrm{ZANIM}$ / $\mathrm{ZANIDM}$ Measures

This module defines the degenerate Dirac measures $\delta_{\mathbf{0}_d}$ and
$N\mathbf{e}_d^{(j)}$, the reduced-simplex probability vectors $\bm{\theta}_0^{\mathcal{K}}$, the
concentration sums $\alpha_s, \alpha_s^{\mathcal{K}}, \alpha_s^{(j)}, \alpha_s^{\mathcal{S}_j},
\alpha_s^{\mathcal{R}_{jh}}$, and the probability measures `zanimMeasure` and `zanidmMeasure` on
`Fin d → ℕ` from `arXiv:2501.13879v2`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.diracZeroMeasure` and
  `Papers.arxiv_2501_13879.singleCategoryMeasure` — the degenerate point-mass components
  $\delta_{\mathbf{0}_d}$ and $N\mathbf{e}_d^{(j)}$, product factorizations, and Dirac CDF.
* `Papers.arxiv_2501_13879.reducedSimplex` — the renormalized probability vector
  $\bm{\theta}_0^{\mathcal{K}}$ on `Convexity.StdSimplex ℝ≥0 (Fin d)`.
* `Papers.arxiv_2501_13879.zanimMeasure` and `Papers.arxiv_2501_13879.zanidmMeasure` — the
  $\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$ and
  $\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ probability laws on `Fin d → ℕ`.

## Source correspondence

* Dirac measure $\delta_{\mathbf{0}_d}$ and CDF: Definition 3 `\label{def:dirac}`
  (`00__main_arXiv.tex` L286–291) and $N\mathbf{e}_d^{(j)}$ (Proposition 1
  `\label{prop:zanim_finite_mixture}`, `00__main_arXiv.tex` L349–354).
* Reduced probabilities $\theta_j^{\mathcal{K}}$ and $\bm{\theta}_0^{\mathcal{K}}$:
  `00__main_arXiv.tex` L325, L351–356, L548.
* Concentration sums $\alpha_s, \alpha_s^{\mathcal{K}}, \alpha_s^{(j)}, \alpha_s^{\mathcal{S}_j},
  \alpha_s^{\mathcal{R}_{jh}}$: `00__main_arXiv.tex` L442–443, L575–576, L689.
* Hierarchical $\mathrm{ZANIDM}$ representation: Definition 4
  `\label{def:zanidm_stochastic_representation}` (`00__main_arXiv.tex` L392–409, including the
  explicit $\delta_{\mathbf{0}_d}(\cdot)$ branch when $z_j = 0 \ \forall j$).

## Formalization notes

None in the definitions of this module; see `Papers/arxiv_2501_13879/README.md`
(`## Formalization Notes`) for statement discrepancies in downstream closed-form expressions.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13879

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal unitInterval

/-! ### Degenerate point-mass components $\delta_{\mathbf{0}_d}$ and $N\mathbf{e}_d^{(j)}$ -/

/-- The Dirac measure $\delta_{\mathbf{0}_d}$ at the zero count vector $\mathbf{0}_d \in
\mathbb{N}^d$. -/
def diracZeroMeasure (d : ℕ) : Measure (Fin d → ℕ) :=
  Measure.dirac 0

theorem diracZeroMeasure_def (d : ℕ) :
    diracZeroMeasure d = Measure.dirac 0 := (rfl)

instance instIsProbabilityMeasureDiracZeroMeasure (d : ℕ) :
    IsProbabilityMeasure (diracZeroMeasure d) := by
  rw [diracZeroMeasure_def]; infer_instance

@[simp]
theorem diracZeroMeasure_singleton (d : ℕ) (y : Fin d → ℕ) :
    diracZeroMeasure d {y} = if y = 0 then 1 else 0 := by
  rw [diracZeroMeasure_def, Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases hy : y = 0 <;> simp [hy, eq_comm]

@[simp]
theorem diracZeroMeasure_real_singleton (d : ℕ) (y : Fin d → ℕ) :
    (diracZeroMeasure d).real {y} = if y = 0 then 1 else 0 := by
  rw [measureReal_def, diracZeroMeasure_singleton]
  split_ifs <;> simp

/-- Product factorization $\delta_{\mathbf{0}_d} = \bigotimes_{j=1}^d \delta_0$. -/
theorem diracZeroMeasure_eq_pi (d : ℕ) :
    diracZeroMeasure d = Measure.pi (fun _ : Fin d ↦ Measure.dirac (0 : ℕ)) := by
  apply Measure.ext_of_singleton
  intro y
  rw [diracZeroMeasure_singleton, Measure.pi_singleton]
  by_cases hy : y = 0
  · subst hy
    simp
  · simp only [hy, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [hj.symm]

/-- Cumulative distribution function of a univariate Dirac point mass $\delta_x$ on $\mathbb{R}$:
$F_X(a) = 1$ if $x \le a$ and $0$ otherwise. -/
theorem cdf_dirac_eq_ite (x a : ℝ) :
    cdf (Measure.dirac x) a = if x ≤ a then 1 else 0 := by
  rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : x ≤ a <;> simp [h]

/-- The $N$-inflated degenerate component $N\mathbf{e}_d^{(j)}$ placing mass $1$ on the vector with
$N$ in coordinate $j$ and $0$ in all other coordinates. -/
def singleCategoryMeasure {d : ℕ} (N : ℕ) (j : Fin d) : Measure (Fin d → ℕ) :=
  Measure.dirac (Pi.single j N)

theorem singleCategoryMeasure_def {d : ℕ} (N : ℕ) (j : Fin d) :
    singleCategoryMeasure N j = Measure.dirac (Pi.single j N) := (rfl)

instance instIsProbabilityMeasureSingleCategoryMeasure {d : ℕ} (N : ℕ) (j : Fin d) :
    IsProbabilityMeasure (singleCategoryMeasure N j) := by
  rw [singleCategoryMeasure_def]; infer_instance

@[simp]
theorem singleCategoryMeasure_singleton {d : ℕ} (N : ℕ) (j : Fin d) (y : Fin d → ℕ) :
    singleCategoryMeasure N j {y} = if y = Pi.single j N then 1 else 0 := by
  rw [singleCategoryMeasure_def, Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases hy : y = Pi.single j N <;> simp [hy, eq_comm]

@[simp]
theorem singleCategoryMeasure_real_singleton {d : ℕ} (N : ℕ) (j : Fin d) (y : Fin d → ℕ) :
    (singleCategoryMeasure N j).real {y} = if y = Pi.single j N then 1 else 0 := by
  rw [measureReal_def, singleCategoryMeasure_singleton]
  split_ifs <;> simp

/-- Product factorization of $N\mathbf{e}_d^{(j)}$ as $\delta_N$ in coordinate $j$ and $\delta_0$ in
every coordinate $k \neq j$. -/
theorem singleCategoryMeasure_eq_pi {d : ℕ} (N : ℕ) (j : Fin d) :
    singleCategoryMeasure N j =
      Measure.pi (fun k : Fin d ↦ Measure.dirac (if k = j then N else 0)) := by
  apply Measure.ext_of_singleton
  intro y
  rw [singleCategoryMeasure_singleton, Measure.pi_singleton]
  by_cases hy : y = Pi.single j N
  · subst hy
    simp only [↓reduceIte]
    symm
    apply Finset.prod_eq_one
    intro k _
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hkj : k = j <;> simp [hkj]
  · simp only [hy, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ (if k = j then N else 0) := by
      by_contra hall
      push Not at hall
      apply hy
      ext k
      rw [hall k]
      by_cases hkj : k = j <;> simp [hkj]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hne : (if k = j then N else 0) ≠ y k := hk.symm
    simp [hne]

/-! ### Reduced simplex parameters and concentration sums -/

/-- Renormalized probability $\theta_j^{\mathcal{K}} = \theta_j / (1 - \sum_{\ell \in \mathcal{K}}
\theta_\ell)$ for an uninflated category $j$. -/
def reducedTheta {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) (K : Finset (Fin d)) (j : Fin d) : ℝ :=
  (θ.weights j : ℝ) / (1 - ∑ l ∈ K, (θ.weights l : ℝ))

theorem reducedTheta_def {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) (K : Finset (Fin d)) (j : Fin d) :
    reducedTheta θ K j = (θ.weights j : ℝ) / (1 - ∑ l ∈ K, (θ.weights l : ℝ)) := (rfl)

/-- Zero-padded reduced probability vector $(\bm{\theta}_0^{\mathcal{K}})_j$, equal to $0$ for
$j \in \mathcal{K}$ and $\theta_j^{\mathcal{K}}$ for $j \notin \mathcal{K}$. -/
def reducedThetaZero {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) (K : Finset (Fin d)) (j : Fin d) : ℝ :=
  if j ∈ K then 0 else reducedTheta θ K j

theorem reducedThetaZero_def {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) (K : Finset (Fin d))
    (j : Fin d) :
    reducedThetaZero θ K j = if j ∈ K then 0 else reducedTheta θ K j := (rfl)

@[simp]
theorem reducedThetaZero_of_mem {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) {K : Finset (Fin d)}
    {j : Fin d} (hj : j ∈ K) : reducedThetaZero θ K j = 0 := by
  simp [reducedThetaZero, hj]

@[simp]
theorem reducedThetaZero_of_notMem {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) {K : Finset (Fin d)}
    {j : Fin d} (hj : j ∉ K) : reducedThetaZero θ K j = reducedTheta θ K j := by
  simp [reducedThetaZero, hj]

/-- Identity $1 - \sum_{\ell \in \mathcal{K}} \theta_\ell = \sum_{j \notin \mathcal{K}} \theta_j$
for $\bm{\theta}$ on the standard simplex. -/
theorem one_sub_sum_weights_eq_sum_compl {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d))
    (K : Finset (Fin d)) :
    1 - (∑ l ∈ K, (θ.weights l : ℝ)) = ∑ j ∈ Kᶜ, (θ.weights j : ℝ) := by
  have htot : ∑ j : Fin d, (θ.weights j : ℝ) = 1 := by
    exact_mod_cast θ.total_of_fintype
  have hsplit : (∑ l ∈ K, (θ.weights l : ℝ)) + (∑ j ∈ Kᶜ, (θ.weights j : ℝ)) = 1 := by
    rw [Finset.sum_add_sum_compl, htot]
  linarith

/-- Whenever $\sum_{j \notin \mathcal{K}} \theta_j > 0$, the denominator $1 - \sum_{\ell \in
\mathcal{K}} \theta_\ell$ is strictly positive. -/
theorem one_sub_sum_weights_pos_of_sum_compl_pos {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d))
    {K : Finset (Fin d)} (hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j) :
    0 < 1 - ∑ l ∈ K, (θ.weights l : ℝ) := by
  rw [one_sub_sum_weights_eq_sum_compl]
  exact_mod_cast hpos

/-- Under strictly positive simplex weights $\theta_j > 0$, every proper subset $\mathcal{K} \neq
\mathrm{univ}$ has $\sum_{j \notin \mathcal{K}} \theta_j > 0$. -/
theorem sum_compl_weights_pos_of_ne_univ {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ j, 0 < θ.weights j) {K : Finset (Fin d)} (hK : K ≠ Finset.univ) :
    0 < ∑ j ∈ Kᶜ, θ.weights j := by
  have hne : Kᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hc
    apply hK
    rw [← compl_compl K, hc, Finset.compl_empty]
  exact Finset.sum_pos (fun j _ ↦ hθ j) hne

/-- The reduced probability vector $\bm{\theta}_0^{\mathcal{K}} \in
\mathrm{StdSimplex}\,\mathbb{R}_{\ge 0}\,(\mathrm{Fin}\,d)$ associated to any subset $\mathcal{K}$
with $\sum_{j \notin \mathcal{K}} \theta_j > 0$. -/
def reducedSimplexOfPos {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) (K : Finset (Fin d))
    (hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j) : StdSimplex ℝ≥0 (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    if j ∈ K then 0 else θ.weights j / ∑ m ∈ Kᶜ, θ.weights m
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    have hsum : (∑ x : Fin d, if x ∈ K then (0 : ℝ≥0) else θ.weights x / ∑ m ∈ Kᶜ, θ.weights m) =
        ∑ x ∈ Kᶜ, θ.weights x / ∑ m ∈ Kᶜ, θ.weights m := by
      rw [← Finset.sum_add_sum_compl K]
      have hK0 : (∑ x ∈ K, if x ∈ K then (0 : ℝ≥0) else θ.weights x / ∑ m ∈ Kᶜ, θ.weights m) =
          0 := Finset.sum_eq_zero fun x hx ↦ by simp [hx]
      have hKc : (∑ x ∈ Kᶜ, if x ∈ K then (0 : ℝ≥0) else θ.weights x / ∑ m ∈ Kᶜ, θ.weights m) =
          ∑ x ∈ Kᶜ, θ.weights x / ∑ m ∈ Kᶜ, θ.weights m :=
        Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_compl.mp hx]
      rw [hK0, hKc, zero_add]
    rw [hsum, ← Finset.sum_div, div_self hpos.ne']

@[simp]
theorem reducedSimplexOfPos_weights_apply {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d))
    (K : Finset (Fin d)) (hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j) (j : Fin d) :
    ((reducedSimplexOfPos θ K hpos).weights j : ℝ) = reducedThetaZero θ K j := by
  simp only [reducedSimplexOfPos, Finsupp.equivFunOnFinite_symm_apply_apply, reducedThetaZero,
    reducedTheta, one_sub_sum_weights_eq_sum_compl]
  by_cases hj : j ∈ K
  · simp [hj]
  · simp [hj, NNReal.coe_div, NNReal.coe_sum]

/-- Canonical reduced simplex $\bm{\theta}_0^{\mathcal{K}}$ for strictly positive $\bm{\theta}$ and
proper subset $\mathcal{K} \neq \mathrm{univ}$. -/
def reducedSimplex {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j)
    {K : Finset (Fin d)} (hK : K ≠ Finset.univ) : StdSimplex ℝ≥0 (Fin d) :=
  reducedSimplexOfPos θ K (sum_compl_weights_pos_of_ne_univ θ hθ hK)

@[simp]
theorem reducedSimplex_weights_apply {d : ℕ} (θ : StdSimplex ℝ≥0 (Fin d))
    (hθ : ∀ j, 0 < θ.weights j) {K : Finset (Fin d)} (hK : K ≠ Finset.univ) (j : Fin d) :
    ((reducedSimplex θ hθ hK).weights j : ℝ) = reducedThetaZero θ K j :=
  reducedSimplexOfPos_weights_apply θ K _ j

/-- Total concentration $\alpha_s = \sum_{j=1}^d \alpha_j$. -/
def alphaSum {d : ℕ} (α : Fin d → ℝ) : ℝ :=
  ∑ j, α j

theorem alphaSum_def {d : ℕ} (α : Fin d → ℝ) : alphaSum α = ∑ j, α j := (rfl)

/-- Reduced concentration $\alpha_s^{\mathcal{K}} = \sum_{j \notin \mathcal{K}} \alpha_j$. -/
def alphaSubsetSum {d : ℕ} (α : Fin d → ℝ) (K : Finset (Fin d)) : ℝ :=
  ∑ j ∈ Kᶜ, α j

theorem alphaSubsetSum_def {d : ℕ} (α : Fin d → ℝ) (K : Finset (Fin d)) :
    alphaSubsetSum α K = ∑ j ∈ Kᶜ, α j := (rfl)

/-- Leave-one-out concentration $\alpha_s^{(j)} = \sum_{k \neq j} \alpha_k$. -/
def alphaOtherSum {d : ℕ} (α : Fin d → ℝ) (j : Fin d) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, α k

theorem alphaOtherSum_def {d : ℕ} (α : Fin d → ℝ) (j : Fin d) :
    alphaOtherSum α j = ∑ k ∈ Finset.univ.erase j, α k := (rfl)

/-- Marginal reduced concentration $\alpha_s^{\mathcal{S}_j} =
\sum_{k \in (\mathrm{Fin}\,d \setminus \{j\}) \setminus \mathcal{S}_j} \alpha_k$. -/
def alphaMarginalSubsetSum {d : ℕ} (α : Fin d → ℝ) (j : Fin d) (S : Finset (Fin d)) : ℝ :=
  ∑ k ∈ (Finset.univ.erase j) \ S, α k

theorem alphaMarginalSubsetSum_def {d : ℕ} (α : Fin d → ℝ) (j : Fin d) (S : Finset (Fin d)) :
    alphaMarginalSubsetSum α j S = ∑ k ∈ (Finset.univ.erase j) \ S, α k := (rfl)

/-- When $j \notin S$, $\alpha_j + \alpha_s^{\mathcal{S}_j} = \alpha_s^S$. -/
theorem add_alphaMarginalSubsetSum_eq_alphaSubsetSum {d : ℕ} (α : Fin d → ℝ) {j : Fin d}
    {S : Finset (Fin d)} (hj : j ∉ S) :
    α j + alphaMarginalSubsetSum α j S = alphaSubsetSum α S := by
  rw [alphaMarginalSubsetSum_def, alphaSubsetSum_def]
  have hmem : j ∈ Sᶜ := Finset.mem_compl.mpr hj
  have her : Sᶜ.erase j = (Finset.univ.erase j) \ S := by
    ext k; simp [Finset.mem_erase, Finset.mem_sdiff, and_comm]
  rw [← her, Finset.add_sum_erase _ _ hmem]

/-- Pairwise reduced concentration $\alpha_s^{\mathcal{R}_{jh}} = \sum_{k \notin \mathcal{R}_{jh}
\cup \{j, h\}} \alpha_k$. -/
def alphaPairSubsetSum {d : ℕ} (α : Fin d → ℝ) (j h : Fin d) (R : Finset (Fin d)) : ℝ :=
  ∑ k ∈ ((Finset.univ.erase j).erase h) \ R, α k

theorem alphaPairSubsetSum_def {d : ℕ} (α : Fin d → ℝ) (j h : Fin d) (R : Finset (Fin d)) :
    alphaPairSubsetSum α j h R = ∑ k ∈ ((Finset.univ.erase j).erase h) \ R, α k := (rfl)

/-! ### Canonical $\mathrm{ZANIM}$ and $\mathrm{ZANIDM}$ probability measures -/

/-- Real coercion of a `unitInterval`-valued zero-inflation parameter vector. -/
def zetaReal {d : ℕ} (ζ : Fin d → I) (j : Fin d) : ℝ :=
  (ζ j : ℝ)

@[simp]
theorem zetaReal_apply {d : ℕ} (ζ : Fin d → I) (j : Fin d) :
    zetaReal ζ j = (ζ j : ℝ) := (rfl)

theorem zetaReal_mem_Icc {d : ℕ} (ζ : Fin d → I) (j : Fin d) :
    zetaReal ζ j ∈ Icc (0 : ℝ) 1 :=
  (ζ j).2

/-- Subset-indexed component measure for $\mathrm{ZANIM}$: when $\sum_{j \notin S} \theta_j > 0$ it
is the multinomial law on the renormalized simplex $\bm{\theta}_0^S$, and when $\sum_{j \notin S}
\theta_j = 0$ (in particular for $S = \mathrm{univ}$) it is $\delta_{\mathbf{0}_d}$. -/
def zanimSubsetComponent {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (S : Finset (Fin d)) : Measure (Fin d → ℕ) :=
  if h : 0 < ∑ j ∈ Sᶜ, θ.weights j then
    multinomialMeasure N (reducedSimplexOfPos θ S h)
  else
    diracZeroMeasure d

theorem zanimSubsetComponent_def {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (S : Finset (Fin d)) :
    zanimSubsetComponent N θ S =
      if h : 0 < ∑ j ∈ Sᶜ, θ.weights j then
        multinomialMeasure N (reducedSimplexOfPos θ S h)
      else
        diracZeroMeasure d := (rfl)

@[simp]
theorem zanimSubsetComponent_univ {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d)) :
    zanimSubsetComponent N θ Finset.univ = diracZeroMeasure d := by
  simp [zanimSubsetComponent]

@[simp]
theorem zanimSubsetComponent_empty {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d)) :
    zanimSubsetComponent N θ ∅ = multinomialMeasure N θ := by
  have hpos : 0 < ∑ j ∈ (∅ : Finset (Fin d))ᶜ, θ.weights j := by
    simp [θ.total_of_fintype]
  rw [zanimSubsetComponent, dite_eq_left_of_eq_true (eq_true hpos)]
  congr 1
  apply StdSimplex.ext
  ext j
  have h1 : (∑ m ∈ (∅ : Finset (Fin d))ᶜ, θ.weights m) = 1 := by
    simp [θ.total_of_fintype]
  rw [reducedSimplexOfPos]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.notMem_empty, ↓reduceIte, h1,
    div_one]

theorem isProbabilityMeasure_zanimSubsetComponent {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (S : Finset (Fin d)) : IsProbabilityMeasure (zanimSubsetComponent N θ S) := by
  rw [zanimSubsetComponent]
  split_ifs with h
  · exact isProbabilityMeasure_multinomialMeasure N _
  · infer_instance

/-- The zero-and-$N$-inflated multinomial distribution $\mathrm{ZANIM}_d[N, \bm{\theta},
\bm{\zeta}]$ on `Fin d → ℕ`. -/
def zanimMeasure {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d)) (ζ : Fin d → I) :
    Measure (Fin d → ℕ) :=
  ∑ S : Finset (Fin d), ENNReal.ofReal (subsetWeight (zetaReal ζ) S) • zanimSubsetComponent N θ S

theorem zanimMeasure_def {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d)) (ζ : Fin d → I) :
    zanimMeasure N θ ζ =
      ∑ S : Finset (Fin d),
        ENNReal.ofReal (subsetWeight (zetaReal ζ) S) • zanimSubsetComponent N θ S := (rfl)

instance instIsProbabilityMeasureZanimMeasure {d : ℕ} (N : ℕ) (θ : StdSimplex ℝ≥0 (Fin d))
    (ζ : Fin d → I) : IsProbabilityMeasure (zanimMeasure N θ ζ) := by
  rw [isProbabilityMeasure_iff, zanimMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hprob : ∀ S : Finset (Fin d), zanimSubsetComponent N θ S Set.univ = 1 := fun S ↦ by
    have := isProbabilityMeasure_zanimSubsetComponent N θ S
    exact measure_univ
  simp_rw [hprob, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ subsetWeight_nonneg (zetaReal_mem_Icc ζ) S),
    sum_subsetWeight_univ, ENNReal.ofReal_one]

/-- Product Bernoulli law $\bigotimes_{j=1}^d \mathrm{Bernoulli}[1 - \zeta_j]$ for the latent
active-category indicators $z_j \in \mathrm{Bool}$. -/
def bernoulliLatentMeasure {d : ℕ} (ζ : Fin d → I) : Measure (Fin d → Bool) :=
  Measure.pi fun j ↦ bernoulliMeasure true false (unitInterval.symm (ζ j))

theorem bernoulliLatentMeasure_def {d : ℕ} (ζ : Fin d → I) :
    bernoulliLatentMeasure ζ =
      Measure.pi fun j ↦ bernoulliMeasure true false (unitInterval.symm (ζ j)) := (rfl)

instance instIsProbabilityMeasureBernoulliLatentMeasure {d : ℕ} (ζ : Fin d → I) :
    IsProbabilityMeasure (bernoulliLatentMeasure ζ) := by
  rw [bernoulliLatentMeasure_def]; infer_instance

/-- Conditional law of the latent Gamma intensities $\bm{\lambda} \mid \mathbf{z}$ in
`\label{def:zanidm_stochastic_representation}`:
$(1 - z_j)\,\delta_0 + z_j\,\mathrm{Gamma}[\alpha_j, 1]$ independently across categories. -/
def zanidmLatentLambdaLaw {d : ℕ} (α : Fin d → ℝ) (z : Fin d → Bool) : Measure (Fin d → ℝ) :=
  Measure.pi fun j ↦ if z j then gammaMeasure (α j) 1 else Measure.dirac 0

theorem zanidmLatentLambdaLaw_def {d : ℕ} (α : Fin d → ℝ) (z : Fin d → Bool) :
    zanidmLatentLambdaLaw α z =
      Measure.pi fun j ↦ if z j then gammaMeasure (α j) 1 else Measure.dirac 0 := (rfl)

/-- Conditional multinomial count law $\mathbf{Y} \mid \bm{\lambda}$ in
`\label{def:zanidm_stochastic_representation}`: explicit $\delta_{\mathbf{0}_d}(\cdot)$ branch
when $z_j = 0 \ \forall j$ (all nonnegative intensities vanish), and
$\mathrm{Multinomial}_d[N, \bm{\lambda} / \sum_k \lambda_k]$ otherwise. -/
def zanidmCountCondLaw {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) : Measure (Fin d → ℕ) :=
  if h : ∑ k : Fin d, (lam k).toNNReal = 0 then
    diracZeroMeasure d
  else
    have hne : Nonempty (Fin d) := by
      by_contra hempty
      have : IsEmpty (Fin d) := not_nonempty_iff.mp hempty
      exact h (by simp)
    multinomialMeasure N
      ((StdSimplex.single (Classical.choice hne) : StdSimplex ℝ≥0 (Fin d)).extendWeights
        (fun j ↦ (lam j).toNNReal / ∑ k : Fin d, (lam k).toNNReal))

theorem zanidmCountCondLaw_def {d : ℕ} (N : ℕ) (lam : Fin d → ℝ) :
    zanidmCountCondLaw N lam =
      if h : ∑ k : Fin d, (lam k).toNNReal = 0 then
        diracZeroMeasure d
      else
        have hne : Nonempty (Fin d) := by
          by_contra hempty
          have : IsEmpty (Fin d) := not_nonempty_iff.mp hempty
          exact h (by simp)
        multinomialMeasure N
          ((StdSimplex.single (Classical.choice hne) : StdSimplex ℝ≥0 (Fin d)).extendWeights
            (fun j ↦ (lam j).toNNReal / ∑ k : Fin d, (lam k).toNNReal)) := (rfl)

theorem measurable_zanidmCountCondLaw {d : ℕ} (N : ℕ) :
    Measurable (zanidmCountCondLaw (d := d) N) := by
  by_cases hd : Nonempty (Fin d)
  · let j₀ : Fin d := Classical.choice hd
    have heq : zanidmCountCondLaw (d := d) N = fun lam : Fin d → ℝ ↦
        if ∑ k : Fin d, (lam k).toNNReal = 0 then
          diracZeroMeasure d
        else
          multinomialMeasure N
            ((StdSimplex.single j₀ : StdSimplex ℝ≥0 (Fin d)).extendWeights
              (fun j ↦ (lam j).toNNReal / ∑ k : Fin d, (lam k).toNNReal)) := by
      ext1 lam
      rw [zanidmCountCondLaw_def]
      split_ifs <;> rfl
    rw [heq]
    have hset : MeasurableSet {lam : Fin d → ℝ | ∑ k : Fin d, (lam k).toNNReal = 0} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    refine Measurable.piecewise hset measurable_const ?_
    exact measurable_multinomialMeasure.comp (measurable_const.prodMk
      ((StdSimplex.measurable_extendWeights _).comp (by fun_prop)))
  · have : IsEmpty (Fin d) := not_nonempty_iff.mp hd
    have heq : zanidmCountCondLaw (d := d) N = fun _ ↦ diracZeroMeasure d := by
      ext1 lam; simp [zanidmCountCondLaw_def]
    rw [heq]
    exact measurable_const

/-- The zero-and-$N$-inflated Dirichlet-multinomial distribution
$\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ defined via its hierarchical stochastic
representation. -/
def zanidmMeasure {d : ℕ} (N : ℕ) (α : Fin d → ℝ) (ζ : Fin d → I) : Measure (Fin d → ℕ) :=
  ((bernoulliLatentMeasure ζ).bind (zanidmLatentLambdaLaw α)).bind (zanidmCountCondLaw N)

theorem zanidmMeasure_def {d : ℕ} (N : ℕ) (α : Fin d → ℝ) (ζ : Fin d → I) :
    zanidmMeasure N α ζ =
      ((bernoulliLatentMeasure ζ).bind (zanidmLatentLambdaLaw α)).bind (zanidmCountCondLaw N) :=
  (rfl)

end Papers.arxiv_2501_13879
