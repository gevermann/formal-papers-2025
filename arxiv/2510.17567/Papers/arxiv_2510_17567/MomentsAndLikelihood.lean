module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The modified odd Burr XII-G family of distributions: Properties and Applications",
   arXiv:2510.17567 (v1), https://arxiv.org/abs/2510.17567. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Papers.arxiv_2510_17567.MixtureConvergence
public import Papers.arxiv_2510_17567.Quantile
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Moments, Incomplete Moments, and Lorenz/Bonferroni Curves

This module formalizes Section 3.3 ("Moments", lines 272–303 of `artigo_MOBXII-G.tex`) of Ferreira
and Cordeiro (`arXiv:2510.17567v1`):

* **Unconditional quantile-integral representations on `mobxiiMeasure`**:
  * `quantile_mobxiiMeasure_eq_genInvCdf`,
    `integral_pow_mobxiiMeasure_eq_setIntegral_mobxiiQuantile`,
    `setIntegral_Iic_pow_mobxiiMeasure_eq_intervalIntegral_mobxiiQuantile`: exact unconditional
    representation of the $r$-th ordinary moment $\mathbb{E}[X^r] = \int_0^1 Q_X(u)^r\,du$ and
    incomplete moment $\int_{(-\infty, Q_X(\nu)]} x^r\,d\mu = \int_0^\nu Q_X(u)^r\,du$ on
    `mobxiiMeasure` for all $\tau, \lambda > 0$ and any baseline `IsCdf G`.
* **Series definitions, change-of-variables, and incomplete-moment convergence**:
  * `expGMomentIntegrand`, `mobxiiMomentTerm`, `mobxiiMomentSeries`,
    `mobxiiIncompleteMomentTerm`, `mobxiiIncompleteMomentSeries`,
    `intervalIntegral_pow_mul_expGPdf`, `intervalIntegral_pow_mul_expGPdf_of_quantile`,
    `intervalIntegral_pow_mul_expGPdf_zero_one`;
  * `hasSum_mobxiiIncompleteMomentTerm_one_one`, `mobxiiIncompleteMomentSeries_one_one_eq_integral`,
    `exists_pos_radius_hasSum_mobxiiIncompleteMomentTerm`: analytic convergence of the incomplete
    moment series $m_r(z)$ to $\int_{(-\infty, z]} x^r f(x)\,dx$ on $0 \le G(z) < 1$ at
    $\tau = 1, \lambda = 1$ and on $0 \le G(z) < r_{n, \lambda}$ for every integer $\tau = n \ge 1$
    and $\lambda \in \mathbb{R}$ (whereas the full moment series $\mu_r'$ at the boundary $u = 1$
    diverges even at $\tau = 1, \lambda = 1$; see `Errata.lean`).
* **Lorenz and Bonferroni curves**:
  * `measureLorenzCurve`, `measureBonferroniCurve`,
    `measureLorenzCurve_eq_mul_measureBonferroniCurve`, `measureLorenzCurve_nonneg`,
    `measureLorenzCurve_le_one`, `measureBonferroniCurve_le_one`, `bonferroniCurve`, `lorenzCurve`,
    `mobxiiBonferroniCurve`, `mobxiiLorenzCurve`, `mobxiiLorenzCurve_one_one_eq_integral_div`:
    measure-theoretic and series-level Lorenz and Bonferroni curves, structural bounds $0 \le
    L_\mu(\nu) \le 1$ and $B_\mu(\nu) \le 1$, and exact bridge in the convergent regime.

## Main declarations

* `integral_pow_mobxiiMeasure_eq_setIntegral_mobxiiQuantile`,
  `setIntegral_Iic_pow_mobxiiMeasure_eq_intervalIntegral_mobxiiQuantile`: exact moment and
  incomplete-moment representations for `mobxiiMeasure`.
* `hasSum_mobxiiIncompleteMomentTerm_one_one`,
  `exists_pos_radius_hasSum_mobxiiIncompleteMomentTerm`: convergence of
  `mobxiiIncompleteMomentSeries` to $\int_{(-\infty, z]} x^r f(x)\,dx$.
* `measureLorenzCurve`, `measureBonferroniCurve`, `measureLorenzCurve_nonneg`,
  `measureLorenzCurve_le_one`, `measureBonferroniCurve_le_one`: measure-theoretic Lorenz and
  Bonferroni curves and bounds.
* `mobxiiLorenzCurve_one_one_eq_integral_div`: bridge between series and integral Lorenz curves.

## Source correspondence

* Section 3.3 (unlabelled displays, lines 275, 281, 284) in
  `artigo_MOBXII-G.tex`:
  `integral_pow_mobxiiMeasure_eq_setIntegral_mobxiiQuantile`, `mobxiiMomentSeries`,
  `mobxiiIncompleteMomentSeries`, `hasSum_mobxiiIncompleteMomentTerm_one_one`,
  `exists_pos_radius_hasSum_mobxiiIncompleteMomentTerm`, `measureLorenzCurve`,
  `measureBonferroniCurve`, `mobxiiBonferroniCurve`, `mobxiiLorenzCurve`.

## Formalization notes

* In Section 3.3 (line 275), the full moment series $\mu_r'$ integrates termwise up to the
  boundary $u = 1$ of the convergence disk and diverges even for $\tau = 1, \lambda = 1$, uniform
  baseline $G$, and $r = 1$ (see `Errata.lean`);
  `integral_pow_mobxiiMeasure_eq_setIntegral_mobxiiQuantile` provides the exact unconditional
  moment formula $\mathbb{E}[X^r] = \int_0^1 Q_X(u)^r\,du$, while `mobxiiIncompleteMomentSeries`
  converges to $\int_{(-\infty, z]} x^r f(x)\,dx$ inside $0 \le G(z) < r_{n, \lambda}$ without
  requiring $G(0) = 0$ or derivative hypotheses at support endpoints.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2510_17567

/-! ### Exact Moment and Incomplete-Moment Representations on `mobxiiMeasure` -/

/-- On the open probability interval $(0, 1)$, `(mobxiiMeasure hG hτ hlam).quantile u` coincides
with `genInvCdf (mobxiiCdf G τ lam) u` and therefore with `mobxiiQuantile (genInvCdf G) τ lam u`. -/
theorem quantile_mobxiiMeasure_eq_genInvCdf {G : ℝ → ℝ} (hG : IsCdf G) {τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (mobxiiMeasure hG hτ hlam).quantile u = mobxiiQuantile (genInvCdf G) τ lam u := by
  rw [Measure.quantile_def, ← genInvCdf_mobxiiCdf hG hτ hlam hu, genInvCdf_apply]
  simp_rw [cdf_mobxiiMeasure hG hτ hlam]

/-- Unconditional quantile-integral representation of the $r$-th ordinary moment of
`mobxiiMeasure`: for every baseline `IsCdf G`, $\tau, \lambda > 0$, and $r \in \mathbb{N}$,
$$\int_{\mathbb{R}} x^r\,d\mu_{\text{MOBXII}}(x) =
\int_{u \in (0, 1)} Q_X(u)^r\,du = \int_0^1 Q_X(u)^r\,du.$$ -/
theorem integral_pow_mobxiiMeasure_eq_setIntegral_mobxiiQuantile {G : ℝ → ℝ} (hG : IsCdf G)
    {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (r : ℕ) :
    ∫ x, x ^ r ∂(mobxiiMeasure hG hτ hlam) =
      ∫ u in Set.Ioo (0 : ℝ) 1, (mobxiiQuantile (genInvCdf G) τ lam u) ^ r := by
  set μ := mobxiiMeasure hG hτ hlam
  have hmap : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile = μ :=
    Measure.map_quantile_volume_Ioo μ
  conv_lhs => rw [← hmap]
  rw [MeasureTheory.integral_map_of_stronglyMeasurable (Measure.measurable_quantile μ)
    (continuous_pow r).stronglyMeasurable]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  exact congrArg (· ^ r) (quantile_mobxiiMeasure_eq_genInvCdf hG hτ hlam hu)

/-- Unconditional incomplete-moment quantile-integral representation for `mobxiiMeasure` under a
continuous baseline CDF $G$: for $\nu \in (0, 1)$ and $q = Q_X(\nu)$,
$$\int_{(-\infty, q]} x^r\,d\mu_{\text{MOBXII}}(x) = \int_0^\nu Q_X(u)^r\,du.$$ -/
theorem setIntegral_Iic_pow_mobxiiMeasure_eq_intervalIntegral_mobxiiQuantile {G : ℝ → ℝ}
    (hG : IsCdf G) (hG_cont : Continuous G) {τ lam ν : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hν : ν ∈ Set.Ioo 0 1) (r : ℕ) :
    ∫ x in Set.Iic (mobxiiQuantile (genInvCdf G) τ lam ν), x ^ r ∂(mobxiiMeasure hG hτ hlam) =
      ∫ u in (0 : ℝ)..ν, (mobxiiQuantile (genInvCdf G) τ lam u) ^ r := by
  set μ := mobxiiMeasure hG hτ hlam
  have hmap : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile = μ :=
    Measure.map_quantile_volume_Ioo μ
  have hcdf_q : cdf μ (mobxiiQuantile (genInvCdf G) τ lam ν) = ν := by
    rw [cdf_mobxiiMeasure hG hτ hlam]
    exact mobxiiCdf_mobxiiQuantile_of_continuous hG hG_cont hτ hlam hν
  conv_lhs => rw [← hmap]
  rw [MeasureTheory.setIntegral_map measurableSet_Iic
    (continuous_pow r).stronglyMeasurable.aestronglyMeasurable
    (Measure.measurable_quantile μ).aemeasurable,
    Measure.restrict_restrict (Measure.measurable_quantile μ measurableSet_Iic)]
  have hpre : μ.quantile ⁻¹' Set.Iic (mobxiiQuantile (genInvCdf G) τ lam ν) ∩ Set.Ioo 0 1 =
      Set.Ioc 0 ν := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨hle, hu0, hu1⟩
      rw [Measure.quantile_le_iff μ hu0 hu1, hcdf_q] at hle
      exact ⟨hu0, hle⟩
    · rintro ⟨hu0, huν⟩
      have hu1 : u < 1 := lt_of_le_of_lt huν hν.2
      refine ⟨?_, hu0, hu1⟩
      rw [Measure.quantile_le_iff μ hu0 hu1, hcdf_q]
      exact huν
  rw [hpre, intervalIntegral.integral_of_le hν.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  exact congrArg (· ^ r)
    (quantile_mobxiiMeasure_eq_genInvCdf hG hτ hlam ⟨hu.1, hu.2.trans hν.2⟩)

/-! ### Section 3.3: Series Definitions, Change-of-Variables, and Incomplete-Moment Convergence -/

/-- Quantile-integral integrand $Q_G(u)^r u^m$ for exponentiated-G moments. -/
@[nolint defsWithUnderscore]
noncomputable def expGMomentIntegrand (QG : ℝ → ℝ) (r m : ℕ) (u : ℝ) : ℝ :=
  QG u ^ r * u ^ m

/-- Unfolding lemma for `expGMomentIntegrand`. -/
@[simp]
theorem expGMomentIntegrand_apply (QG : ℝ → ℝ) (r m : ℕ) (u : ℝ) :
    expGMomentIntegrand QG r m u = QG u ^ r * u ^ m := by
  rw [expGMomentIntegrand]

/-- The $m$-th series term $(m + 1)\varphi_{m+1}\int_0^1 Q_G(u)^r u^m\,du$ in the $r$-th moment
series $\mu_r'$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiMomentTerm (ω : ℕ → ℝ) (lam : ℝ) (QG : ℝ → ℝ) (r m : ℕ) : ℝ :=
  (m + 1 : ℝ) * mobxiiPhiCoeff ω lam (m + 1) *
    ∫ u in (0 : ℝ)..1, expGMomentIntegrand QG r m u

/-- Unfolding lemma for `mobxiiMomentTerm`. -/
theorem mobxiiMomentTerm_apply (ω : ℕ → ℝ) (lam : ℝ) (QG : ℝ → ℝ) (r m : ℕ) :
    mobxiiMomentTerm ω lam QG r m =
      (m + 1 : ℝ) * mobxiiPhiCoeff ω lam (m + 1) *
        ∫ u in (0 : ℝ)..1, QG u ^ r * u ^ m := by
  simp [mobxiiMomentTerm]

/-- Formal $r$-th moment series $\mu_r' = \sum_{m=0}^\infty (m + 1)\varphi_{m+1}\int_0^1
Q_G(u)^r u^m\,du$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiMomentSeries (ω : ℕ → ℝ) (lam : ℝ) (QG : ℝ → ℝ) (r : ℕ) : ℝ :=
  ∑' m : ℕ, mobxiiMomentTerm ω lam QG r m

/-- Unfolding lemma for `mobxiiMomentSeries`. -/
theorem mobxiiMomentSeries_def (ω : ℕ → ℝ) (lam : ℝ) (QG : ℝ → ℝ) (r : ℕ) :
    mobxiiMomentSeries ω lam QG r = ∑' m : ℕ, mobxiiMomentTerm ω lam QG r m := by
  rw [mobxiiMomentSeries]

/-- The $m$-th series term $(m + 1)\varphi_{m+1}\int_0^{G(z)} Q_G(u)^r u^m\,du$ in the $r$-th
incomplete moment series $m_r(z)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiIncompleteMomentTerm (ω : ℕ → ℝ) (lam : ℝ) (G QG : ℝ → ℝ)
    (r m : ℕ) (z : ℝ) : ℝ :=
  (m + 1 : ℝ) * mobxiiPhiCoeff ω lam (m + 1) *
    ∫ u in (0 : ℝ)..G z, expGMomentIntegrand QG r m u

/-- Unfolding lemma for `mobxiiIncompleteMomentTerm`. -/
theorem mobxiiIncompleteMomentTerm_apply (ω : ℕ → ℝ) (lam : ℝ) (G QG : ℝ → ℝ)
    (r m : ℕ) (z : ℝ) :
    mobxiiIncompleteMomentTerm ω lam G QG r m z =
      (m + 1 : ℝ) * mobxiiPhiCoeff ω lam (m + 1) *
        ∫ u in (0 : ℝ)..G z, QG u ^ r * u ^ m := by
  simp [mobxiiIncompleteMomentTerm]

/-- The $r$-th incomplete moment series
$m_r(z) = \sum_{m=0}^\infty (m + 1)\varphi_{m+1}\int_0^{G(z)} Q_G(u)^r u^m\,du$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiIncompleteMomentSeries (ω : ℕ → ℝ) (lam : ℝ) (G QG : ℝ → ℝ)
    (r : ℕ) (z : ℝ) : ℝ :=
  ∑' m : ℕ, mobxiiIncompleteMomentTerm ω lam G QG r m z

/-- Unfolding lemma for `mobxiiIncompleteMomentSeries`. -/
theorem mobxiiIncompleteMomentSeries_def (ω : ℕ → ℝ) (lam : ℝ) (G QG : ℝ → ℝ)
    (r : ℕ) (z : ℝ) :
    mobxiiIncompleteMomentSeries ω lam G QG r z =
      ∑' m : ℕ, mobxiiIncompleteMomentTerm ω lam G QG r m z := by
  rw [mobxiiIncompleteMomentSeries]

private lemma continuousOn_leftInv_image_Icc {G q : ℝ → ℝ} {a b : ℝ}
    (hG : ContinuousOn G (Set.Icc a b)) (hq : ∀ x ∈ Set.Icc a b, q (G x) = x) :
    ContinuousOn q (G '' Set.Icc a b) := by
  rw [continuousOn_iff_isClosed]
  intro s hs
  refine ⟨G '' (Set.Icc a b ∩ s),
    ((isCompact_Icc.inter_right hs).image_of_continuousOn
      (hG.mono Set.inter_subset_left)).isClosed, ?_⟩
  ext u
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hqs, x, hx, rfl⟩
    rw [hq x hx] at hqs
    exact ⟨⟨x, ⟨hx, hqs⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxs⟩, rfl⟩, _⟩
    exact ⟨by rwa [hq x hx], x, hx, rfl⟩

private lemma intervalIntegral_comp_of_hasDerivAt_Ioo {G g φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG_cont : ContinuousOn G (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt G (g x) x)
    (hφ_cont : ContinuousOn φ (G '' Set.Icc a b))
    (hint : IntervalIntegrable (fun x : ℝ ↦ φ (G x) * g x) volume a b) :
    ∫ x in a..b, φ (G x) * g x = ∫ u in G a..G b, φ u := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn hne hG_cont
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn hne hG_cont
  set m₀ : ℝ := G x_min
  set M₀ : ℝ := G x_max
  have hm₀M₀ : m₀ ≤ M₀ := hx_min hx_max_mem
  have himg_eq : G '' Set.Icc a b = Set.Icc m₀ M₀ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx_min hx, hx_max hx⟩
    · intro u hu
      have hsub : Set.uIcc x_min x_max ⊆ Set.Icc a b :=
        Set.uIcc_subset_Icc hx_min_mem hx_max_mem
      have hivt := intermediate_value_uIcc (hG_cont.mono hsub)
      have hu' : u ∈ G '' Set.uIcc x_min x_max := by
        apply hivt
        rw [Set.uIcc_of_le hm₀M₀]
        exact hu
      rcases hu' with ⟨x, hx, rfl⟩
      exact ⟨x, hsub hx, rfl⟩
  let clampG : ℝ → ℝ := fun u ↦ max m₀ (min M₀ u)
  have hclamp_cont : Continuous clampG :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clampG u ∈ Set.Icc m₀ M₀ := fun u ↦
    ⟨le_max_left _ _, max_le hm₀M₀ (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Set.Icc m₀ M₀, clampG u = u := fun u hu ↦ by
    dsimp [clampG]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  let φ_tilde : ℝ → ℝ := fun u ↦ φ (clampG u)
  have hφ_tilde_cont : Continuous φ_tilde :=
    hφ_cont.comp_continuous hclamp_cont fun u ↦ himg_eq ▸ hclamp_mem u
  let H : ℝ → ℝ := fun u ↦ ∫ t in G a..u, φ_tilde t
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (φ_tilde u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_tilde_cont.intervalIntegrable _ _)
      (hφ_tilde_cont.stronglyMeasurableAtFilter _ _) hφ_tilde_cont.continuousAt
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun u ↦ (hH_deriv u).continuousAt
  have hF_cont : ContinuousOn (fun x : ℝ ↦ H (G x)) (Set.Icc a b) :=
    hH_cont.comp_continuousOn hG_cont
  have hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ H (G t)) (φ (G x) * g x) x := by
    intro x hx
    have hx_Icc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hGx_mem : G x ∈ Set.Icc m₀ M₀ := himg_eq ▸ ⟨x, hx_Icc, rfl⟩
    have hcomp := (hH_deriv (G x)).comp x (hderiv x hx)
    dsimp only [φ_tilde] at hcomp
    rw [hclamp_eq (G x) hGx_mem] at hcomp
    exact hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv hint
  have hHa : H (G a) = 0 := intervalIntegral.integral_same
  rw [hftc, hHa, sub_zero]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hGa_mem : G a ∈ Set.Icc m₀ M₀ := himg_eq ▸ ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have hGb_mem : G b ∈ Set.Icc m₀ M₀ := himg_eq ▸ ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  change φ (clampG u) = φ u
  rw [hclamp_eq u (Set.uIcc_subset_Icc hGa_mem hGb_mem hu)]

private lemma intervalIntegral_pow_mul_expGPdf_aux {G g Q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG_cont : ContinuousOn G (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt G (g x) x) {r : ℕ}
    (hint : IntervalIntegrable (fun x : ℝ ↦ x ^ r * g x) volume a b)
    (hQ : ∀ x ∈ Set.Icc a b, Q (G x) = x) (m : ℕ) :
    ∫ x in a..b, x ^ r * expGPdf G g (m + 1 : ℝ) x =
      (m + 1 : ℝ) * ∫ u in G a..G b, expGMomentIntegrand Q r m u := by
  have hQ_cont : ContinuousOn (expGMomentIntegrand Q r m) (G '' Set.Icc a b) :=
    ((continuousOn_leftInv_image_Icc hG_cont hQ).pow r).mul (continuous_pow m).continuousOn
  have hint' :
      IntervalIntegrable (fun x : ℝ ↦ expGMomentIntegrand Q r m (G x) * g x) volume a b := by
    have hcongr : Set.EqOn (fun x : ℝ ↦ (x ^ r * g x) * G x ^ m)
        (fun x : ℝ ↦ expGMomentIntegrand Q r m (G x) * g x) (Set.uIcc a b) := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      simp only [expGMomentIntegrand_apply, hQ x hx]
      ring
    exact (hint.mul_continuousOn ((hG_cont.pow m).mono (Set.uIcc_of_le hab ▸ Set.Subset.rfl))).congr
      fun x hx ↦ hcongr (Set.uIoc_subset_uIcc hx)
  have hsub := intervalIntegral_comp_of_hasDerivAt_Ioo hab hG_cont hderiv hQ_cont hint'
  have hcongr :
      (∫ x in a..b, x ^ r * expGPdf G g (m + 1 : ℝ) x) =
        (m + 1 : ℝ) * ∫ x in a..b, expGMomentIntegrand Q r m (G x) * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab] at hx
    simp only [expGMomentIntegrand_apply, hQ x hx, expGPdf_apply]
    rw [show (m + 1 : ℝ) - 1 = (m : ℝ) by ring, Real.rpow_natCast]
    ring
  rw [hcongr, hsub]

/-- Quantile-integral change-of-variables identity for $\text{exp-G}$ moments: for any strictly
increasing continuous baseline CDF $G$ (`IsCdf G`) with continuous derivative $g$ on $[a, z]$
($a \le z$),
$$\int_a^z x^r \pi_{m+1}(x)\,dx = (m + 1)\int_{G(a)}^{G(z)} Q_G(u)^r u^m\,du.$$ -/
theorem intervalIntegral_pow_mul_expGPdf {G g : ℝ → ℝ} (hG : IsCdf G)
    (hG_cont : Continuous G) (hG_strict : StrictMono G)
    {a z : ℝ} (haz : a ≤ z)
    (hderiv : ∀ x ∈ Set.Icc a z, HasDerivAt G (g x) x)
    (hg_cont : ContinuousOn g (Set.Icc a z)) (r m : ℕ) :
    ∫ x in a..z, x ^ r * expGPdf G g (m + 1 : ℝ) x =
      (m + 1 : ℝ) * ∫ u in G a..G z, expGMomentIntegrand (genInvCdf G) r m u :=
  intervalIntegral_pow_mul_expGPdf_aux haz hG_cont.continuousOn
    (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
    (((continuousOn_pow r).mul hg_cont).intervalIntegrable_of_Icc haz)
    (fun x _ ↦ hG.genInvCdf_apply_self_of_strictMono hG_strict x) m

/-- Bounded-support moment quantile-integral identity: when $G$ is continuous on $[a, b]$ ($a \le
b$) with $G(a) = 0$, $G(b) = 1$, continuous derivative $g$ on $[a, b]$, and $Q(G(x)) = x$ on
$[a, b]$,
$$\int_a^b x^r \pi_{m+1}(x)\,dx = (m + 1)\int_0^1 Q(u)^r u^m\,du.$$ -/
theorem intervalIntegral_pow_mul_expGPdf_of_quantile {G g Q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG_cont : ContinuousOn G (Set.Icc a b))
    (hGa : G a = 0) (hGb : G b = 1)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt G (g x) x)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hQ : ∀ x ∈ Set.Icc a b, Q (G x) = x) (r m : ℕ) :
    ∫ x in a..b, x ^ r * expGPdf G g (m + 1 : ℝ) x =
      (m + 1 : ℝ) * ∫ u in (0 : ℝ)..1, expGMomentIntegrand Q r m u := by
  have h := intervalIntegral_pow_mul_expGPdf_aux hab hG_cont
    (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
    (((continuousOn_pow r).mul hg_cont).intervalIntegrable_of_Icc hab) hQ m
  rwa [hGa, hGb] at h

/-- Unit-interval support specialization with `genInvCdf G`: when $G$ is a continuous CDF with
$G(0) = 0$, $G(1) = 1$, and $G$ strictly increasing on $[0, 1]$, `genInvCdf G (G x) = x` holds for
all $x \in [0, 1]$ and
$$\int_0^1 x^r \pi_{m+1}(x)\,dx = (m + 1)\int_0^1 Q_G(u)^r u^m\,du.$$ -/
theorem intervalIntegral_pow_mul_expGPdf_zero_one {G g : ℝ → ℝ} (hG : IsCdf G)
    (hG_cont : Continuous G) (hG0 : G 0 = 0) (hG1 : G 1 = 1)
    (hG_strict : StrictMonoOn G (Set.Icc 0 1))
    (hderiv : ∀ x ∈ Set.Icc 0 1, HasDerivAt G (g x) x)
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (r m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ r * expGPdf G g (m + 1 : ℝ) x =
      (m + 1 : ℝ) * ∫ u in (0 : ℝ)..1, expGMomentIntegrand (genInvCdf G) r m u := by
  refine intervalIntegral_pow_mul_expGPdf_of_quantile zero_le_one hG_cont.continuousOn
    hG0 hG1 hderiv hg_cont (fun x hx ↦ ?_) r m
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hG0, genInvCdf_apply]
    have hset : {y : ℝ | (0 : ℝ) ≤ G y} = Set.univ := by
      ext y
      simp [hG.nonneg y]
    rw [hset, Real.sInf_univ]
  · rw [genInvCdf_apply]
    have hGx_pos : 0 < G x := by
      rw [← hG0]
      exact hG_strict ⟨le_rfl, zero_le_one⟩ hx hx_pos
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨(0 : ℝ), fun y (hy : G x ≤ G y) ↦ ?_⟩ (le_rfl : G x ≤ G x)
      by_contra! hy_neg
      have hGy : G y ≤ 0 := hG0 ▸ hG.monotone hy_neg.le
      linarith
    · refine le_csInf ⟨x, (le_rfl : G x ≤ G x)⟩ fun y (hy : G x ≤ G y) ↦ ?_
      by_contra! hyx
      rcases lt_or_ge y 0 with hy0 | hy0
      · have hGy : G y ≤ 0 := hG0 ▸ hG.monotone hy0.le
        linarith
      · have hlt := hG_strict ⟨hy0, (hyx.trans_le hx.2).le⟩ hx hyx
        linarith

/-- Helper: left-inverse identity `genInvCdf G (G x) = x` whenever
`StrictMonoOn G {t | t ≤ z ∧ 0 < G t}` and `x ≤ z` with `0 < G x`. -/
private lemma genInvCdf_apply_self_of_pos {G : ℝ → ℝ} {z : ℝ}
    (hG_strict : StrictMonoOn G {t : ℝ | t ≤ z ∧ 0 < G t})
    {x : ℝ} (hxz : x ≤ z) (hGx : 0 < G x) :
    genInvCdf G (G x) = x := by
  rw [genInvCdf_apply]
  refine le_antisymm (csInf_le ⟨x, fun y (hy : G x ≤ G y) ↦ ?_⟩ (le_rfl : G x ≤ G x))
    (le_csInf ⟨x, (le_rfl : G x ≤ G x)⟩ fun y (hy : G x ≤ G y) ↦ ?_)
  · by_contra! hyx
    rcases le_or_gt (G y) 0 with hGy | hGy
    · linarith
    · have hlt := hG_strict ⟨hyx.le.trans hxz, hGy⟩ ⟨hxz, hGx⟩ hyx
      linarith
  · by_contra! hyx
    rcases le_or_gt (G y) 0 with hGy | hGy
    · linarith
    · have hlt := hG_strict ⟨hyx.le.trans hxz, hGy⟩ ⟨hxz, hGx⟩ hyx
      linarith

/-- Helper: a monotone function `G : ℝ → ℝ` with derivative `g` at `x` has `0 ≤ g`. -/
private lemma hasDerivAt_nonneg_of_monotone {G : ℝ → ℝ} (hG : Monotone G) {g x : ℝ}
    (hg : HasDerivAt G g x) : 0 ≤ g := by
  have hslope : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ h⁻¹ * (G (x + h) - G x) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr (hG (by linarith)))
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (G (x + h) - G x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds g) := by
    have ht := (hasDerivAtFilter_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono x fun t (ht : t ∈ Set.Ioi x) ↦ ne_of_gt ht)
    have hmap : Tendsto (fun h : ℝ ↦ slope G x (x + h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds g) := by
      refine ht.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · convert (continuousAt_const.add continuousAt_id :
          ContinuousAt (fun h : ℝ ↦ x + h) 0).tendsto.mono_left nhdsWithin_le_nhds
        simp
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        change x < x + h
        linarith
    refine hmap.congr fun h ↦ ?_
    simp [slope_def_module, smul_eq_mul]
  exact ge_of_tendsto htend hslope

/-- Helper: exhausting sequence in `S = {x | x < z ∧ 0 < G x}` with `G (a k) → 0`. -/
private lemma exists_exhausting_seq_of_pos {G : ℝ → ℝ} (hG : IsCdf G) {z : ℝ}
    (hG_cont : ContinuousOn G (Set.Iic z)) (hGz : 0 < G z) :
    ∃ a : ℕ → ℝ,
      Antitone a ∧
      (∀ k : ℕ, a k < z ∧ 0 < G (a k)) ∧
      Tendsto (fun k : ℕ ↦ G (a k)) atTop (nhds 0) ∧
      (∀ x : ℝ, x < z → 0 < G x → ∃ k : ℕ, a k < x) := by
  by_cases hzero : ∃ c : ℝ, c ≤ z ∧ G c = 0
  · let A : Set ℝ := {x : ℝ | x ≤ z ∧ G x = 0}
    have hA_ne : A.Nonempty := hzero
    have hA_bdd : BddAbove A := ⟨z, fun _ hx ↦ hx.1⟩
    set a₀ : ℝ := sSup A
    have ha₀_le : a₀ ≤ z := csSup_le hA_ne fun _ hx ↦ hx.1
    have hGa₀_zero : G a₀ = 0 := by
      refine le_antisymm ?_ (hG.nonneg a₀)
      by_contra! hpos
      have hcw : ContinuousWithinAt G (Set.Iic z) a₀ := hG_cont a₀ ha₀_le
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcw (G a₀) hpos
      obtain ⟨y, hyA, hy_gt⟩ := exists_lt_of_lt_csSup hA_ne (by linarith : a₀ - δ < a₀)
      have hy_dist : dist y a₀ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hA_bdd hyA))]
        linarith
      have hdist := hδ hyA.1 hy_dist
      rw [hyA.2, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hdist
      exact lt_irrefl _ hdist
    have ha₀_lt : a₀ < z := lt_of_le_of_ne ha₀_le fun h ↦ by linarith [h ▸ hGa₀_zero]
    let a : ℕ → ℝ := fun k ↦ a₀ + (z - a₀) / ((k : ℝ) + 2)
    refine ⟨a, ?_, fun k ↦ ⟨?_, ?_⟩, ?_, fun x hxz hGx ↦ ?_⟩
    · intro j k hjk
      dsimp [a]
      have hle : (j : ℝ) + 2 ≤ (k : ℝ) + 2 := by gcongr
      exact add_le_add_right
        (div_le_div_of_nonneg_left (sub_pos.mpr ha₀_lt).le (by positivity) hle) a₀
    · dsimp [a]
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [div_lt_self (sub_pos.mpr ha₀_lt) hk]
    · dsimp [a]
      by_contra! hle
      have hGak0 : G (a k) = 0 := le_antisymm hle (hG.nonneg _)
      have hak_le_z : a k ≤ z := by
        have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [div_lt_self (sub_pos.mpr ha₀_lt) hk]
      have hle_sup : a k ≤ a₀ := le_csSup hA_bdd ⟨hak_le_z, hGak0⟩
      have hgt : a₀ < a k := by
        dsimp [a]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [div_pos (sub_pos.mpr ha₀_lt) hk_pos]
      linarith
    · have ha_tend : Tendsto a atTop (nhds a₀) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (z - a₀) / ((k : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [a] using tendsto_const_nhds.add hdiv
      have ha_mem : ∀ k : ℕ, a k ∈ Set.Iic z := fun k ↦ by
        change a₀ + (z - a₀) / ((k : ℝ) + 2) ≤ z
        have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [div_le_self (sub_pos.mpr ha₀_lt).le hk]
      rw [← hGa₀_zero]
      exact (hG_cont a₀ ha₀_le).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
          (Eventually.of_forall ha_mem))
    · have ha₀x : a₀ < x := by
        by_contra! hle
        have hGx0 : G x ≤ 0 := hGa₀_zero ▸ hG.monotone hle
        linarith
      obtain ⟨k, hk⟩ := exists_nat_gt ((z - a₀) / (x - a₀))
      refine ⟨k, ?_⟩
      dsimp [a]
      have hdiv : (z - a₀) / ((k : ℝ) + 2) < x - a₀ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have h1 : (z - a₀) / (x - a₀) < (k : ℝ) + 2 := hk.trans (by linarith)
        rw [div_lt_iff₀ (sub_pos.mpr ha₀x)] at h1
        linarith
      linarith
  · push Not at hzero
    have hpos_all : ∀ x : ℝ, x ≤ z → 0 < G x := fun x hx ↦
      lt_of_le_of_ne (hG.nonneg x) (Ne.symm (hzero x hx))
    let a : ℕ → ℝ := fun k ↦ z - ((k : ℝ) + 1)
    refine ⟨a, ?_, fun k ↦ ⟨?_, hpos_all _ ?_⟩, ?_, fun x hxz _ ↦ ?_⟩
    · intro j k hjk
      dsimp [a]
      have hle : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by gcongr
      linarith
    · dsimp [a]; linarith
    · dsimp [a]; linarith
    · have ha_bot : Tendsto a atTop atBot := by
        rw [tendsto_atBot]
        intro b
        rw [Filter.eventually_atTop]
        obtain ⟨K, hK⟩ := exists_nat_gt (z - b)
        refine ⟨K, fun k hk ↦ ?_⟩
        dsimp [a]
        have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      exact hG.tendsto_atBot.comp ha_bot
    · obtain ⟨k, hk⟩ := exists_nat_gt (z - x)
      refine ⟨k, ?_⟩
      dsimp [a]
      linarith

/-- Core termwise interval-integral interchange for `mobxiiIncompleteMomentTerm` on
$S = \{x < z \mid 0 < G(x)\}$ whenever the mixture weights satisfy
$\sum_{m=0}^\infty (m + 1)|\varphi_{m+1}| G(z)^m < \infty$ and the mixture expansion converges
pointwise on $S$ to `mobxiiPdf`. -/
private theorem hasSum_mobxiiIncompleteMomentTerm_of_summable {G g : ℝ → ℝ} (hG : IsCdf G)
    {z : ℝ} (hG_cont : ContinuousOn G (Set.Iic z))
    (hG_strict : StrictMonoOn G {x : ℝ | x ≤ z ∧ 0 < G x})
    (hderiv : ∀ x : ℝ, x < z → 0 < G x → HasDerivAt G (g x) x)
    {τ lam : ℝ}
    (hsum_coeff :
      Summable (fun m : ℕ ↦ (m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m))
    (hpdf_sum : ∀ x : ℝ, x < z → 0 < G x →
      HasSum (fun m : ℕ ↦ mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x)
        (mobxiiPdf G g τ lam x))
    {r : ℕ}
    (hint : IntegrableOn (fun x : ℝ ↦ x ^ r * g x) {x : ℝ | x < z ∧ 0 < G x}) :
    HasSum (fun m : ℕ ↦
        mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff τ) lam G (genInvCdf G) r m z)
      (∫ x in Set.Iic z, x ^ r * mobxiiPdf G g τ lam x) := by
  rcases eq_or_lt_of_le (hG.nonneg z) with hGz0 | hGz_pos
  · have hterm0 : ∀ m : ℕ,
        mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff τ) lam G (genInvCdf G) r m z = 0 := by
      intro m
      rw [mobxiiIncompleteMomentTerm_apply, ← hGz0, intervalIntegral.integral_same, mul_zero]
    have hrhs0 : (∫ x in Set.Iic z, x ^ r * mobxiiPdf G g τ lam x) = 0 := by
      have hzero : Set.EqOn (fun x : ℝ ↦ x ^ r * mobxiiPdf G g τ lam x) 0 (Set.Iic z) := by
        intro x hx
        have hGx0 : ¬ (0 < G x ∧ G x < 1) := by
          intro h
          have hle : G x ≤ G z := hG.monotone hx
          linarith [h.1]
        simp [mobxiiPdf_of_not_mem_Ioo hGx0]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hzero]
      simp
    simp_rw [hterm0, hrhs0]
    exact hasSum_zero
  · let S : Set ℝ := {x : ℝ | x < z ∧ 0 < G x}
    have hS_meas : MeasurableSet S :=
      measurableSet_Iio.inter (hG.monotone.measurable measurableSet_Ioi)
    have hg_nonneg : ∀ x ∈ S, 0 ≤ g x := fun x hx ↦
      hasDerivAt_nonneg_of_monotone hG.monotone (hderiv x hx.1 hx.2)
    have hint_abs : IntegrableOn (fun x : ℝ ↦ |x| ^ r * g x) S := by
      refine hint.norm.congr (ae_restrict_of_forall_mem hS_meas fun x hx ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hg_nonneg x hx)]
    obtain ⟨a, ha_anti, ha_mem, ha_tend, ha_cov⟩ :=
      exists_exhausting_seq_of_pos hG hG_cont hGz_pos
    have hIcc_sub : ∀ k : ℕ, Set.Icc (a k) z ⊆ {x : ℝ | x ≤ z ∧ 0 < G x} := fun k x hx ↦
      ⟨hx.2, lt_of_lt_of_le (ha_mem k).2 (hG.monotone hx.1)⟩
    have hQ_sub : ∀ k : ℕ, ∀ x ∈ Set.Icc (a k) z, genInvCdf G (G x) = x := fun k x hx ↦
      genInvCdf_apply_self_of_pos hG_strict (hIcc_sub k hx).1 (hIcc_sub k hx).2
    have hIoo_sub_S : ∀ k : ℕ, Set.Ioo (a k) z ⊆ S := fun k x hx ↦
      ⟨hx.2, lt_of_lt_of_le (ha_mem k).2 (hG.monotone hx.1.le)⟩
    have hQ_cont_Icc : ∀ k : ℕ,
        ContinuousOn (genInvCdf G) (Set.Icc (G (a k)) (G z)) := fun k ↦
      (continuousOn_leftInv_image_Icc (hG_cont.mono fun _ hx ↦ hx.2) (hQ_sub k)).mono
        (intermediate_value_Icc (ha_mem k).1.le (hG_cont.mono fun _ hx ↦ hx.2))
    have hQ_meas_Ioc : Measurable (fun u : ℝ ↦ (Set.Ioc 0 (G z)).indicator
        (fun v ↦ |genInvCdf G v| ^ r) u) ∨
        AEStronglyMeasurable (fun u : ℝ ↦ (Set.Ioc 0 (G z)).indicator
          (fun v ↦ |genInvCdf G v| ^ r) u) volume := by
      refine Or.inr (aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
        (f := fun k u ↦ (Set.Ioc (G (a k)) (G z)).indicator (fun v ↦ |genInvCdf G v| ^ r) u)
        (fun k ↦ ?_) ?_)
      · have hsm : AEStronglyMeasurable (fun v : ℝ ↦ |genInvCdf G v| ^ r)
            (volume.restrict (Set.Ioc (G (a k)) (G z))) :=
          (((hQ_cont_Icc k).abs.pow r).aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
        exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hsm
      · refine ae_of_all _ fun u ↦ ?_
        by_cases hu : u ∈ Set.Ioc 0 (G z)
        · have hev : ∀ᶠ k : ℕ in atTop,
              (Set.Ioc (G (a k)) (G z)).indicator (fun v ↦ |genInvCdf G v| ^ r) u =
                (Set.Ioc 0 (G z)).indicator (fun v ↦ |genInvCdf G v| ^ r) u := by
            filter_upwards [ha_tend.eventually (Iio_mem_nhds hu.1)] with k hk
            rw [Set.indicator_of_mem (show u ∈ Set.Ioc (G (a k)) (G z) from ⟨hk, hu.2⟩),
              Set.indicator_of_mem hu]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
        · have hnot : ∀ k : ℕ, u ∉ Set.Ioc (G (a k)) (G z) := fun k hu' ↦
            hu ⟨(ha_mem k).2.trans hu'.1, hu'.2⟩
          have hzero_k : ∀ k : ℕ,
              (Set.Ioc (G (a k)) (G z)).indicator (fun v ↦ |genInvCdf G v| ^ r) u = 0 :=
            fun k ↦ Set.indicator_of_notMem (hnot k) _
          simp only [Set.indicator_of_notMem hu, hzero_k]
          exact tendsto_const_nhds
    have h_abs_Q_meas : AEStronglyMeasurable (fun u : ℝ ↦ |genInvCdf G u| ^ r)
        (volume.restrict (Set.Ioc 0 (G z))) := by
      rcases hQ_meas_Ioc with hm | ham
      · exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mp
          hm.aestronglyMeasurable
      · exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mp ham
    have h_abs_Q_int : IntegrableOn (fun u : ℝ ↦ |genInvCdf G u| ^ r) (Set.Ioc 0 (G z)) := by
      refine ⟨h_abs_Q_meas, ?_⟩
      have hbound_k : ∀ k : ℕ,
          (∫⁻ u in Set.Ioc (G (a k)) (G z), ‖|genInvCdf G u| ^ r‖ₑ) ≤
            ENNReal.ofReal (∫ x in S, |x| ^ r * g x) := by
        intro k
        have hint_k : IntervalIntegrable (fun x : ℝ ↦ |x| ^ r * g x) volume (a k) z :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (ha_mem k).1.le).mpr
            (hint_abs.mono_set (hIoo_sub_S k))
        have hQ_cont : ContinuousOn (fun u : ℝ ↦ |genInvCdf G u| ^ r)
            (G '' Set.Icc (a k) z) :=
          ((continuousOn_leftInv_image_Icc (hG_cont.mono (fun x hx ↦ hx.2))
            (hQ_sub k)).abs).pow r
        have hint_comp : IntervalIntegrable
            (fun x : ℝ ↦ |genInvCdf G (G x)| ^ r * g x) volume (a k) z := by
          refine hint_k.congr fun x hx ↦ ?_
          rw [Set.uIoc_of_le (ha_mem k).1.le] at hx
          rw [hQ_sub k x (Set.Ioc_subset_Icc_self hx)]
        have heq_k := intervalIntegral_comp_of_hasDerivAt_Ioo (ha_mem k).1.le
          (hG_cont.mono (fun x hx ↦ hx.2))
          (fun x hx ↦ hderiv x hx.2 (lt_of_lt_of_le (ha_mem k).2 (hG.monotone hx.1.le)))
          hQ_cont hint_comp
        have heq_lhs : (∫ x in a k..z, |genInvCdf G (G x)| ^ r * g x) =
            ∫ x in Set.Ioo (a k) z, |x| ^ r * g x := by
          rw [intervalIntegral.integral_of_le (ha_mem k).1.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          rw [hQ_sub k x ⟨hx.1.le, hx.2.le⟩]
        have hle_S : (∫ x in Set.Ioo (a k) z, |x| ^ r * g x) ≤ ∫ x in S, |x| ^ r * g x :=
          MeasureTheory.setIntegral_mono_set hint_abs
            (ae_restrict_of_forall_mem hS_meas fun x hx ↦
              mul_nonneg (pow_nonneg (abs_nonneg x) r) (hg_nonneg x hx))
            (Eventually.of_forall (hIoo_sub_S k))
        have hGa_le : G (a k) ≤ G z := hG.monotone (ha_mem k).1.le
        have hnn_u : ∀ u : ℝ, 0 ≤ |genInvCdf G u| ^ r := fun u ↦ pow_nonneg (abs_nonneg _) r
        have hint_u : IntegrableOn (fun u : ℝ ↦ |genInvCdf G u| ^ r)
            (Set.Ioc (G (a k)) (G z)) :=
          (((hQ_cont_Icc k).abs.pow r).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        have heq_lint :
            (∫⁻ u in Set.Ioc (G (a k)) (G z), ‖|genInvCdf G u| ^ r‖ₑ) =
              ENNReal.ofReal (∫ u in G (a k)..G z, |genInvCdf G u| ^ r) := by
          rw [intervalIntegral.integral_of_le hGa_le,
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_u
              (ae_of_all _ hnn_u)]
          refine MeasureTheory.lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
          simp [Real.eNorm_eq_ofReal_abs]
        rw [heq_lint, ← heq_k, heq_lhs]
        exact ENNReal.ofReal_le_ofReal hle_S
      have hfatou :
          (∫⁻ u in Set.Ioc 0 (G z), ‖|genInvCdf G u| ^ r‖ₑ) ≤
            liminf (fun k : ℕ ↦ ∫⁻ u in Set.Ioc (G (a k)) (G z), ‖|genInvCdf G u| ^ r‖ₑ)
              atTop := by
        have hliminf :
            (∫⁻ u : ℝ, liminf (fun k : ℕ ↦
                (Set.Ioc (G (a k)) (G z)).indicator (fun v ↦ ‖|genInvCdf G v| ^ r‖ₑ) u)
                atTop) ≤
              liminf (fun k : ℕ ↦ ∫⁻ u : ℝ,
                (Set.Ioc (G (a k)) (G z)).indicator (fun v ↦ ‖|genInvCdf G v| ^ r‖ₑ) u)
                atTop :=
          MeasureTheory.lintegral_liminf_le' fun k ↦ by
            have hsm : AEMeasurable (fun v : ℝ ↦ ‖|genInvCdf G v| ^ r‖ₑ)
                (volume.restrict (Set.Ioc (G (a k)) (G z))) :=
              ((((hQ_cont_Icc k).abs.pow r).aestronglyMeasurable
                measurableSet_Icc).mono_measure
                (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).aemeasurable.eNorm
            exact (aemeasurable_indicator_iff measurableSet_Ioc).mpr hsm
        have h_lhs_le :
            (∫⁻ u in Set.Ioc 0 (G z), ‖|genInvCdf G u| ^ r‖ₑ) ≤
              ∫⁻ u : ℝ, liminf (fun k : ℕ ↦
                (Set.Ioc (G (a k)) (G z)).indicator (fun v ↦ ‖|genInvCdf G v| ^ r‖ₑ) u)
                atTop := by
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioc]
          refine MeasureTheory.lintegral_mono fun u ↦ ?_
          by_cases hu : u ∈ Set.Ioc 0 (G z)
          · rw [Set.indicator_of_mem hu]
            have hev : ∀ᶠ k : ℕ in atTop,
                (Set.Ioc (G (a k)) (G z)).indicator (fun v ↦ ‖|genInvCdf G v| ^ r‖ₑ) u =
                  ‖|genInvCdf G u| ^ r‖ₑ := by
              filter_upwards [ha_tend.eventually (Iio_mem_nhds hu.1)] with k hk
              rw [Set.indicator_of_mem (show u ∈ Set.Ioc (G (a k)) (G z) from ⟨hk, hu.2⟩)]
            exact le_liminf_of_le (by isBoundedDefault) (hev.mono fun _ hk ↦ hk.ge)
          · simp [Set.indicator_of_notMem hu]
        have h_rhs_eq :
            (fun k : ℕ ↦ ∫⁻ u : ℝ,
                (Set.Ioc (G (a k)) (G z)).indicator (fun v ↦ ‖|genInvCdf G v| ^ r‖ₑ) u) =
              fun k : ℕ ↦ ∫⁻ u in Set.Ioc (G (a k)) (G z), ‖|genInvCdf G u| ^ r‖ₑ :=
          funext fun k ↦ MeasureTheory.lintegral_indicator measurableSet_Ioc _
        exact h_lhs_le.trans (h_rhs_eq ▸ hliminf)
      exact hfatou.trans_lt (lt_of_le_of_lt
        (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨k, hbk, hkb⟩ := (hb.and (Eventually.of_forall hbound_k)).exists
          exact hbk.trans hkb)
        ENNReal.ofReal_lt_top)
    have h_u_int : ∀ m : ℕ,
        IntegrableOn (fun u : ℝ ↦ expGMomentIntegrand (genInvCdf G) r m u) (Set.Ioc 0 (G z)) := by
      intro m
      have ham_ind : AEStronglyMeasurable (fun u : ℝ ↦ (Set.Ioc 0 (G z)).indicator
          (expGMomentIntegrand (genInvCdf G) r m) u) volume := by
        refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
          (f := fun k u ↦ (Set.Ioc (G (a k)) (G z)).indicator
            (expGMomentIntegrand (genInvCdf G) r m) u)
          (fun k ↦ ?_) ?_
        · have hsm : AEStronglyMeasurable (expGMomentIntegrand (genInvCdf G) r m)
              (volume.restrict (Set.Ioc (G (a k)) (G z))) := by
            have hc : ContinuousOn (expGMomentIntegrand (genInvCdf G) r m)
                (Set.Icc (G (a k)) (G z)) :=
              (((hQ_cont_Icc k).pow r).mul (continuous_pow m).continuousOn).congr
                fun u _ ↦ rfl
            exact (hc.aestronglyMeasurable measurableSet_Icc).mono_measure
              (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
          exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hsm
        · refine ae_of_all _ fun u ↦ ?_
          by_cases hu : u ∈ Set.Ioc 0 (G z)
          · have hev : ∀ᶠ k : ℕ in atTop,
                (Set.Ioc (G (a k)) (G z)).indicator
                    (expGMomentIntegrand (genInvCdf G) r m) u =
                  (Set.Ioc 0 (G z)).indicator (expGMomentIntegrand (genInvCdf G) r m) u := by
              filter_upwards [ha_tend.eventually (Iio_mem_nhds hu.1)] with k hk
              rw [Set.indicator_of_mem (show u ∈ Set.Ioc (G (a k)) (G z) from ⟨hk, hu.2⟩),
                Set.indicator_of_mem hu]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
          · have hnot : ∀ k : ℕ, u ∉ Set.Ioc (G (a k)) (G z) := fun k hu' ↦
              hu ⟨(ha_mem k).2.trans hu'.1, hu'.2⟩
            have hzero_k : ∀ k : ℕ,
                (Set.Ioc (G (a k)) (G z)).indicator
                  (expGMomentIntegrand (genInvCdf G) r m) u = 0 :=
              fun k ↦ Set.indicator_of_notMem (hnot k) _
            simp only [Set.indicator_of_notMem hu, hzero_k]
            exact tendsto_const_nhds
      have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ expGMomentIntegrand (genInvCdf G) r m u)
          (volume.restrict (Set.Ioc 0 (G z))) :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mp ham_ind
      refine h_abs_Q_int.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_le : |u ^ m| ≤ 1 := by
        rw [abs_pow, abs_of_pos hu.1]
        exact pow_le_one₀ hu.1.le (hu.2.trans (hG.le_one z))
      simp only [expGMomentIntegrand_apply, Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |genInvCdf G u| ^ r * |u| ^ m ≤ |genInvCdf G u| ^ r * 1 :=
          mul_le_mul_of_nonneg_left (by simpa [abs_pow] using hu_le) (pow_nonneg (abs_nonneg _) r)
        _ = |genInvCdf G u| ^ r := mul_one _
    have hm_meas : ∀ m : ℕ, AEStronglyMeasurable
        (fun x : ℝ ↦ x ^ r * expGPdf G g (m + 1 : ℝ) x) (volume.restrict S) := by
      intro m
      have heq : Set.EqOn (fun t : ℝ ↦ t ^ r * expGPdf G g (m + 1 : ℝ) t)
          (fun t : ℝ ↦ (m + 1 : ℝ) * (t ^ r * g t) * G t ^ m) S := fun t _ ↦ by
        simp only [expGPdf_apply, show (m + 1 : ℝ) - 1 = (m : ℝ) by ring, Real.rpow_natCast]
        ring
      exact ((((hint.aestronglyMeasurable.const_mul (m + 1 : ℝ))).mul
        ((hG.monotone.measurable.pow_const m).aestronglyMeasurable))).congr
        (ae_restrict_of_forall_mem hS_meas fun t ht ↦ (heq ht).symm)
    have hterm_eq : ∀ m : ℕ,
        mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff τ) lam G (genInvCdf G) r m z =
          ∫ x in S, x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x) := by
      intro m
      have h_lhs_tend :
          Tendsto (fun k : ℕ ↦ ∫ x in a k..z, x ^ r * expGPdf G g (m + 1 : ℝ) x) atTop
            (nhds (∫ x in S, x ^ r * expGPdf G g (m + 1 : ℝ) x)) := by
        have hrew : ∀ k : ℕ,
            (∫ x in a k..z, x ^ r * expGPdf G g (m + 1 : ℝ) x) =
              ∫ x : ℝ, (Set.Ioo (a k) z).indicator (fun t ↦ t ^ r * expGPdf G g (m + 1 : ℝ) t) x :=
          fun k ↦ by
            rw [intervalIntegral.integral_of_le (ha_mem k).1.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo,
              MeasureTheory.integral_indicator measurableSet_Ioo]
        simp_rw [hrew]
        rw [← MeasureTheory.integral_indicator hS_meas]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun x ↦ S.indicator (fun t ↦ (m + 1 : ℝ) * G z ^ m * (|t| ^ r * g t)) x) ?_ ?_ ?_ ?_
        · refine Eventually.of_forall fun k ↦ ?_
          exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
            ((hm_meas m).mono_measure (Measure.restrict_mono (hIoo_sub_S k) le_rfl))
        · refine Eventually.of_forall fun k ↦ ae_of_all _ fun x ↦ ?_
          by_cases hx : x ∈ Set.Ioo (a k) z
          · have hxS : x ∈ S := hIoo_sub_S k hx
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxS, expGPdf_apply,
              show (m + 1 : ℝ) - 1 = (m : ℝ) by ring, Real.rpow_natCast, Real.norm_eq_abs]
            have hpow_le : G x ^ m ≤ G z ^ m :=
              pow_le_pow_left₀ (hG.nonneg x) (hG.monotone hx.2.le) m
            calc
              |x ^ r * ((m + 1 : ℝ) * g x * G x ^ m)|
                = (m + 1 : ℝ) * G x ^ m * (|x| ^ r * g x) := by
                  rw [abs_mul, abs_mul, abs_mul, abs_pow,
                    abs_of_pos (by positivity : (0 : ℝ) < m + 1),
                    abs_of_nonneg (hg_nonneg x hxS), abs_of_nonneg (pow_nonneg (hG.nonneg x) m)]
                  ring
              _ ≤ (m + 1 : ℝ) * G z ^ m * (|x| ^ r * g x) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                    (mul_nonneg (pow_nonneg (abs_nonneg x) r) (hg_nonneg x hxS))
          · rw [Set.indicator_of_notMem hx, norm_zero]
            by_cases hxS : x ∈ S
            · rw [Set.indicator_of_mem hxS]
              exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (hG.nonneg z) m))
                (mul_nonneg (pow_nonneg (abs_nonneg x) r) (hg_nonneg x hxS))
            · simp [Set.indicator_of_notMem hxS]
        · exact MeasureTheory.IntegrableOn.integrable_indicator
            (hint_abs.const_mul ((m + 1 : ℝ) * G z ^ m)) hS_meas
        · refine ae_of_all _ fun x ↦ ?_
          by_cases hxS : x ∈ S
          · obtain ⟨k₀, hk₀⟩ := ha_cov x hxS.1 hxS.2
            have hev : ∀ᶠ k : ℕ in atTop,
                (Set.Ioo (a k) z).indicator (fun t ↦ t ^ r * expGPdf G g (m + 1 : ℝ) t) x =
                  S.indicator (fun t ↦ t ^ r * expGPdf G g (m + 1 : ℝ) t) x := by
              filter_upwards [eventually_ge_atTop k₀] with k hk
              have hax : a k < x := (ha_anti hk).trans_lt hk₀
              rw [Set.indicator_of_mem (show x ∈ Set.Ioo (a k) z from ⟨hax, hxS.1⟩),
                Set.indicator_of_mem hxS]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
          · have hnot : ∀ k : ℕ, x ∉ Set.Ioo (a k) z := fun k hx ↦ hxS (hIoo_sub_S k hx)
            have hzero_k : ∀ k : ℕ,
                (Set.Ioo (a k) z).indicator
                  (fun t ↦ t ^ r * expGPdf G g (m + 1 : ℝ) t) x = 0 :=
              fun k ↦ Set.indicator_of_notMem (hnot k) _
            simp only [Set.indicator_of_notMem hxS, hzero_k]
            exact tendsto_const_nhds
      have h_rhs_tend :
          Tendsto (fun k : ℕ ↦
              (m + 1 : ℝ) * ∫ u in G (a k)..G z, expGMomentIntegrand (genInvCdf G) r m u)
            atTop
            (nhds ((m + 1 : ℝ) *
              ∫ u in Set.Ioc 0 (G z), expGMomentIntegrand (genInvCdf G) r m u)) := by
        refine Tendsto.const_mul (m + 1 : ℝ) ?_
        have hrew : ∀ k : ℕ,
            (∫ u in G (a k)..G z, expGMomentIntegrand (genInvCdf G) r m u) =
              ∫ u : ℝ, (Set.Ioc (G (a k)) (G z)).indicator
                (expGMomentIntegrand (genInvCdf G) r m) u := fun k ↦ by
          rw [intervalIntegral.integral_of_le (hG.monotone (ha_mem k).1.le),
            MeasureTheory.integral_indicator measurableSet_Ioc]
        simp_rw [hrew]
        rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun u ↦ (Set.Ioc 0 (G z)).indicator
            (fun t ↦ ‖expGMomentIntegrand (genInvCdf G) r m t‖) u) ?_ ?_ ?_ ?_
        · refine Eventually.of_forall fun k ↦ ?_
          have hsub_u : Set.Ioc (G (a k)) (G z) ⊆ Set.Ioc 0 (G z) := fun u hu ↦
            ⟨(ha_mem k).2.trans hu.1, hu.2⟩
          exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
            ((h_u_int m).aestronglyMeasurable.mono_measure
              (Measure.restrict_mono hsub_u le_rfl))
        · refine Eventually.of_forall fun k ↦ ae_of_all _ fun u ↦ ?_
          by_cases hu : u ∈ Set.Ioc (G (a k)) (G z)
          · have hu0 : u ∈ Set.Ioc 0 (G z) := ⟨(ha_mem k).2.trans hu.1, hu.2⟩
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu0]
          · rw [Set.indicator_of_notMem hu, norm_zero]
            by_cases hu0 : u ∈ Set.Ioc 0 (G z)
            · rw [Set.indicator_of_mem hu0]
              exact norm_nonneg _
            · simp [Set.indicator_of_notMem hu0]
        · exact MeasureTheory.IntegrableOn.integrable_indicator
            (h_u_int m).norm measurableSet_Ioc
        · refine ae_of_all _ fun u ↦ ?_
          by_cases hu0 : u ∈ Set.Ioc 0 (G z)
          · have hev : ∀ᶠ k : ℕ in atTop,
                (Set.Ioc (G (a k)) (G z)).indicator (expGMomentIntegrand (genInvCdf G) r m) u =
                  (Set.Ioc 0 (G z)).indicator (expGMomentIntegrand (genInvCdf G) r m) u := by
              filter_upwards [ha_tend.eventually (Iio_mem_nhds hu0.1)] with k hk
              rw [Set.indicator_of_mem (show u ∈ Set.Ioc (G (a k)) (G z) from ⟨hk, hu0.2⟩),
                Set.indicator_of_mem hu0]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
          · have hnot : ∀ k : ℕ, u ∉ Set.Ioc (G (a k)) (G z) := fun k hu ↦
              hu0 ⟨(ha_mem k).2.trans hu.1, hu.2⟩
            have hzero_k : ∀ k : ℕ,
                (Set.Ioc (G (a k)) (G z)).indicator
                  (expGMomentIntegrand (genInvCdf G) r m) u = 0 :=
              fun k ↦ Set.indicator_of_notMem (hnot k) _
            simp only [Set.indicator_of_notMem hu0, hzero_k]
            exact tendsto_const_nhds
      have heq_k : ∀ k : ℕ,
          (∫ x in a k..z, x ^ r * expGPdf G g (m + 1 : ℝ) x) =
            (m + 1 : ℝ) * ∫ u in G (a k)..G z, expGMomentIntegrand (genInvCdf G) r m u := by
        intro k
        have hint_k : IntervalIntegrable (fun x : ℝ ↦ x ^ r * g x) volume (a k) z :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (ha_mem k).1.le).mpr
            (hint.mono_set (hIoo_sub_S k))
        exact intervalIntegral_pow_mul_expGPdf_aux (ha_mem k).1.le
          (hG_cont.mono (fun _ hx ↦ hx.2))
          (fun x hx ↦ hderiv x hx.2 (lt_of_lt_of_le (ha_mem k).2 (hG.monotone hx.1.le)))
          hint_k (hQ_sub k) m
      have h_int_eq :
          (∫ x in S, x ^ r * expGPdf G g (m + 1 : ℝ) x) =
            (m + 1 : ℝ) * ∫ u in Set.Ioc 0 (G z), expGMomentIntegrand (genInvCdf G) r m u :=
        tendsto_nhds_unique h_lhs_tend (h_rhs_tend.congr fun k ↦ (heq_k k).symm)
      rw [mobxiiIncompleteMomentTerm_apply, ← mobxiiFamilyPhiCoeff_apply,
        intervalIntegral.integral_of_le hGz_pos.le]
      change (m + 1 : ℝ) * mobxiiFamilyPhiCoeff τ lam (m + 1) *
          (∫ u in Set.Ioc 0 (G z), expGMomentIntegrand (genInvCdf G) r m u) =
        ∫ x in S, x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x)
      rw [show (m + 1 : ℝ) * mobxiiFamilyPhiCoeff τ lam (m + 1) *
            (∫ u in Set.Ioc 0 (G z), expGMomentIntegrand (genInvCdf G) r m u) =
          mobxiiFamilyPhiCoeff τ lam (m + 1) *
            ((m + 1 : ℝ) * ∫ u in Set.Ioc 0 (G z), expGMomentIntegrand (genInvCdf G) r m u)
          by ring,
        ← h_int_eq, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hS_meas fun x _ ↦ ?_
      ring
    have hF_meas : ∀ m : ℕ, AEStronglyMeasurable
        (fun x : ℝ ↦ x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x))
        (volume.restrict S) := by
      intro m
      have heq : (fun x : ℝ ↦
          x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x)) =
          fun x : ℝ ↦ mobxiiFamilyPhiCoeff τ lam (m + 1) * (x ^ r * expGPdf G g (m + 1 : ℝ) x) :=
        funext fun x ↦ by ring
      rw [heq]
      exact (hm_meas m).const_mul _
    have hF_int : ∀ m : ℕ, Integrable
        (fun x : ℝ ↦ x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x))
        (volume.restrict S) := by
      intro m
      refine (hint_abs.const_mul
        ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m)).mono' (hF_meas m)
        (ae_restrict_of_forall_mem hS_meas fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, expGPdf_apply,
        show (m + 1 : ℝ) - 1 = (m : ℝ) by ring, Real.rpow_natCast]
      have hpow_le : G x ^ m ≤ G z ^ m :=
        pow_le_pow_left₀ (hG.nonneg x) (hG.monotone hx.1.le) m
      calc
        |x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * ((m + 1 : ℝ) * g x * G x ^ m))|
          = ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G x ^ m) *
              (|x| ^ r * g x) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
              abs_of_pos (by positivity : (0 : ℝ) < m + 1),
              abs_of_nonneg (hg_nonneg x hx), abs_of_nonneg (pow_nonneg (hG.nonneg x) m)]
            ring
        _ ≤ ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m) *
              (|x| ^ r * g x) := by
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (pow_nonneg (abs_nonneg x) r) (hg_nonneg x hx))
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hF_sum_norm : Summable (fun m : ℕ ↦
        ∫ x in S, ‖x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) *
          expGPdf G g (m + 1 : ℝ) x)‖) := by
      have hdom : Summable (fun m : ℕ ↦
          ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m) *
            ∫ x in S, |x| ^ r * g x) :=
        hsum_coeff.mul_right _
      refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ ?_) hdom
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (hF_int m).norm (hint_abs.const_mul _) hS_meas
        fun x hx ↦ ?_
      rw [Real.norm_eq_abs, expGPdf_apply,
        show (m + 1 : ℝ) - 1 = (m : ℝ) by ring, Real.rpow_natCast]
      have hpow_le : G x ^ m ≤ G z ^ m :=
        pow_le_pow_left₀ (hG.nonneg x) (hG.monotone hx.1.le) m
      calc
        |x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * ((m + 1 : ℝ) * g x * G x ^ m))|
          = ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G x ^ m) *
              (|x| ^ r * g x) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
              abs_of_pos (by positivity : (0 : ℝ) < m + 1),
              abs_of_nonneg (hg_nonneg x hx), abs_of_nonneg (pow_nonneg (hG.nonneg x) m)]
            ring
        _ ≤ ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m) *
              (|x| ^ r * g x) := by
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (pow_nonneg (abs_nonneg x) r) (hg_nonneg x hx))
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
    have hS_eq :
        (∫ x in S, ∑' m : ℕ,
            x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x)) =
          ∫ x in Set.Iic z, x ^ r * mobxiiPdf G g τ lam x := by
      have hcongr_S :
          (∫ x in S, ∑' m : ℕ,
              x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x)) =
            ∫ x in S, x ^ r * mobxiiPdf G g τ lam x := by
        refine MeasureTheory.setIntegral_congr_fun hS_meas fun x hx ↦ ?_
        exact ((hpdf_sum x hx.1 hx.2).mul_left (x ^ r)).tsum_eq
      rw [hcongr_S, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic]
      rw [← MeasureTheory.integral_indicator hS_meas,
        ← MeasureTheory.integral_indicator measurableSet_Iio]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS.1]
      · rw [Set.indicator_of_notMem hxS]
        by_cases hxz : x ∈ Set.Iio z
        · rw [Set.indicator_of_mem hxz]
          have hGx0 : ¬ (0 < G x ∧ G x < 1) := fun h ↦ hxS ⟨hxz, h.1⟩
          simp [mobxiiPdf_of_not_mem_Ioo hGx0]
        · rw [Set.indicator_of_notMem hxz]
    simp_rw [hterm_eq]
    rwa [hS_eq] at hsum_int

/-- Convergent incomplete-moment theorem on $0 \le G(z) < 1$ at $\tau = 1, \lambda = 1$: for any
baseline `IsCdf G` continuous on $(-\infty, z]$, strictly increasing on $\{x \le z \mid 0 < G(x)\}$,
differentiable on $\{x < z \mid 0 < G(x)\}$ with derivative $g$, and satisfying
$\int_{\{x < z \mid 0 < G(x)\}} |x|^r g(x)\,dx < \infty$, the incomplete moment series $m_r(z)$
converges to $\int_{(-\infty, z]} x^r f(x)\,dx$. -/
theorem hasSum_mobxiiIncompleteMomentTerm_one_one {G g : ℝ → ℝ} (hG : IsCdf G)
    {z : ℝ} (hG_cont : ContinuousOn G (Set.Iic z)) (hGz_lt : G z < 1)
    (hG_strict : StrictMonoOn G {x : ℝ | x ≤ z ∧ 0 < G x})
    (hderiv : ∀ x : ℝ, x < z → 0 < G x → HasDerivAt G (g x) x)
    {r : ℕ}
    (hint : IntegrableOn (fun x : ℝ ↦ x ^ r * g x) {x : ℝ | x < z ∧ 0 < G x}) :
    HasSum (fun m : ℕ ↦
        mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff 1) 1 G (genInvCdf G) r m z)
      (∫ x in Set.Iic z, x ^ r * mobxiiPdf G g 1 1 x) := by
  rcases eq_or_lt_of_le (hG.nonneg z) with hGz0 | hGz_pos
  · exact hasSum_mobxiiIncompleteMomentTerm_of_summable hG hG_cont hG_strict hderiv
      (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        have hm0 : m ≠ 0 := by simpa using hm
        rw [← hGz0, zero_pow hm0, mul_zero])
      (fun x hx1 hx2 ↦ absurd (lt_of_lt_of_le hx2 (hG.monotone hx1.le)) (by linarith)) hint
  · have hω_bound : ∀ m : ℕ, |mobxiiFamilyOmegaCoeff 1 m| ≤ (4 / 3 : ℝ) * (1 : ℝ) ^ m := by
      intro m
      rw [one_pow, mul_one]
      cases m with
      | zero =>
        rw [mobxiiFamilyOmegaCoeff_one_zero]
        norm_num
      | succ k =>
        rw [mobxiiFamilyOmegaCoeff_one_of_pos (by omega), abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
        have hpow1 : |(-1 : ℝ) ^ (k + 1)| = 1 := by simp
        have hpow2 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have htri : |(-1 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))| ≤ 2 := by
          calc
            |(-1 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))|
              ≤ |(-1 : ℝ) ^ (k + 1)| + |(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [hpow1, abs_of_pos (by positivity)]; linarith
            _ = 2 := by norm_num
        linarith
    obtain ⟨_, _, hsum_r⟩ := hasDerivAt_tsum_powerSeries_of_geom_bound
      (c := mobxiiFamilyOmegaCoeff 1) zero_le_one hω_bound
      (r := G z) hGz_pos (by simpa using hGz_lt) (u := 0) (by simpa using hGz_pos)
    have hsum_phi :
        Summable (fun m : ℕ ↦ (m + 1 : ℝ) * |mobxiiFamilyPhiCoeff 1 1 (m + 1)| * G z ^ m) := by
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hsum_r
      have hθ : mobxiiFamilyThetaCoeff 1 1 (m + 1) = mobxiiFamilyOmegaCoeff 1 (m + 1) := by
        rw [mobxiiFamilyThetaCoeff_apply]
        exact mobxiiThetaCoeff_one (mobxiiFamilyOmegaCoeff 1)
          (by rw [mobxiiFamilyOmegaCoeff_one_zero]; exact one_ne_zero) (m + 1)
      rw [mobxiiFamilyPhiCoeff_apply, mobxiiPhiCoeff_apply, abs_neg,
        ← mobxiiFamilyThetaCoeff_apply, hθ, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
    refine hasSum_mobxiiIncompleteMomentTerm_of_summable hG hG_cont hG_strict
      hderiv hsum_phi (fun x hxz hGx_pos ↦ ?_) hint
    exact hasSum_mobxiiPdf_one_one_expG hGx_pos ((hG.monotone hxz.le).trans_lt hGz_lt)
      (hderiv x hxz hGx_pos)

/-- Evaluation of `mobxiiIncompleteMomentSeries` at $\tau = 1, \lambda = 1$ as the exact incomplete
moment integral $\int_{(-\infty, z]} x^r f(x)\,dx$. -/
theorem mobxiiIncompleteMomentSeries_one_one_eq_integral {G g : ℝ → ℝ} (hG : IsCdf G)
    {z : ℝ} (hG_cont : ContinuousOn G (Set.Iic z)) (hGz_lt : G z < 1)
    (hG_strict : StrictMonoOn G {x : ℝ | x ≤ z ∧ 0 < G x})
    (hderiv : ∀ x : ℝ, x < z → 0 < G x → HasDerivAt G (g x) x)
    {r : ℕ}
    (hint : IntegrableOn (fun x : ℝ ↦ x ^ r * g x) {x : ℝ | x < z ∧ 0 < G x}) :
    mobxiiIncompleteMomentSeries (mobxiiFamilyOmegaCoeff 1) 1 G (genInvCdf G) r z =
      ∫ x in Set.Iic z, x ^ r * mobxiiPdf G g 1 1 x :=
  (hasSum_mobxiiIncompleteMomentTerm_one_one hG hG_cont hGz_lt hG_strict hderiv hint).tsum_eq

/-- Convergent incomplete-moment theorem for general natural shape parameters $\tau = n \ge 1$ and
arbitrary $\lambda \in \mathbb{R}$: there exists a positive radius $r_{n, \lambda} \in (0, 1]$ such
that whenever $G(z) < r_{n, \lambda}$ on a baseline `IsCdf G` continuous on $(-\infty, z]$,
strictly increasing on $\{x \le z \mid 0 < G(x)\}$, differentiable on $\{x < z \mid 0 < G(x)\}$
with derivative $g$, and satisfying $\int_{\{x < z \mid 0 < G(x)\}} |x|^r g(x)\,dx < \infty$, the
incomplete moment series $m_r(z)$ converges to $\int_{(-\infty, z]} x^r f(x)\,dx$. -/
theorem exists_pos_radius_hasSum_mobxiiIncompleteMomentTerm {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (G g : ℝ → ℝ), IsCdf G → ∀ z : ℝ,
        ContinuousOn G (Set.Iic z) → G z < r₀ →
        StrictMonoOn G {x : ℝ | x ≤ z ∧ 0 < G x} →
        (∀ x : ℝ, x < z → 0 < G x → HasDerivAt G (g x) x) →
        ∀ r : ℕ,
          IntegrableOn (fun x : ℝ ↦ x ^ r * g x) {x : ℝ | x < z ∧ 0 < G x} →
          HasSum (fun m : ℕ ↦
              mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff (n : ℝ)) lam G (genInvCdf G) r m z)
            (∫ x in Set.Iic z, x ^ r * mobxiiPdf G g (n : ℝ) lam x) := by
  obtain ⟨r₀, hr₀_pos, hr₀_le, hsum_phi, _, hpdf⟩ :=
    exists_pos_radius_mobxiiNatCast_expansions hn lam
  refine ⟨r₀, hr₀_pos, hr₀_le, fun G g hG z hG_cont hGz_lt hG_strict hderiv r hint ↦ ?_⟩
  refine hasSum_mobxiiIncompleteMomentTerm_of_summable hG hG_cont hG_strict hderiv
    (hsum_phi (G z) (hG.nonneg z) hGz_lt) (fun x hxz hGx_pos ↦ ?_) hint
  exact hpdf G g x hGx_pos ((hG.monotone hxz.le).trans_lt hGz_lt) (hderiv x hxz hGx_pos)

/-! ### Bonferroni and Lorenz Curves (Measure-Level and Series-Level) -/

/-- Canonical measure-theoretic Lorenz curve
$L_\mu(\nu) = \frac{\int_{(-\infty, Q_\mu(\nu)]} x\,d\mu}{\int x\,d\mu}$ of a Borel measure $\mu$
on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def measureLorenzCurve (μ : Measure ℝ) (ν : ℝ) : ℝ :=
  (∫ x in Set.Iic (μ.quantile ν), x ∂μ) / (∫ x, x ∂μ)

/-- Canonical measure-theoretic Bonferroni curve
$B_\mu(\nu) = \frac{\int_{(-\infty, Q_\mu(\nu)]} x\,d\mu}{\nu \int x\,d\mu}$. -/
@[nolint defsWithUnderscore]
noncomputable def measureBonferroniCurve (μ : Measure ℝ) (ν : ℝ) : ℝ :=
  (∫ x in Set.Iic (μ.quantile ν), x ∂μ) / (ν * ∫ x, x ∂μ)

/-- Relation $L_\mu(\nu) = \nu \cdot B_\mu(\nu)$ for $\nu \ne 0$. -/
theorem measureLorenzCurve_eq_mul_measureBonferroniCurve (μ : Measure ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    measureLorenzCurve μ ν = ν * measureBonferroniCurve μ ν := by
  rw [measureLorenzCurve, measureBonferroniCurve, ← mul_div_assoc, mul_div_mul_left _ _ hν]

/-- Nonnegativity $0 \le L_\mu(\nu)$ for any measure $\mu$ supported on $[0, \infty)$ with
nonnegative mean. -/
theorem measureLorenzCurve_nonneg {μ : Measure ℝ} (hsupp : ∀ᵐ x ∂μ, 0 ≤ x)
    (hmean : 0 ≤ ∫ x, x ∂μ) (ν : ℝ) :
    0 ≤ measureLorenzCurve μ ν := by
  rw [measureLorenzCurve]
  exact div_nonneg (MeasureTheory.setIntegral_nonneg_of_ae hsupp) hmean

/-- Upper bound $L_\mu(\nu) \le 1$ for any integrable measure $\mu$ supported on $[0, \infty)$ with
positive mean $\int x\,d\mu > 0$. -/
theorem measureLorenzCurve_le_one {μ : Measure ℝ} (hint : Integrable id μ)
    (hsupp : ∀ᵐ x ∂μ, 0 ≤ x) (hmean : 0 < ∫ x, x ∂μ) (ν : ℝ) :
    measureLorenzCurve μ ν ≤ 1 := by
  rw [measureLorenzCurve, div_le_one hmean]
  exact MeasureTheory.setIntegral_le_integral hint hsupp

/-- Upper bound $B_\mu(\nu) \le 1$ for any integrable probability measure $\mu$ on $\mathbb{R}$
with continuous CDF and positive mean $\int x\,d\mu > 0$ at any probability level
$\nu \in (0, 1)$. -/
theorem measureBonferroniCurve_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hint : Integrable (fun x : ℝ ↦ x) μ)
    (hmean : 0 < ∫ x, x ∂μ) {ν : ℝ} (hν : ν ∈ Set.Ioo 0 1) :
    measureBonferroniCurve μ ν ≤ 1 := by
  rw [measureBonferroniCurve, div_le_one (mul_pos hν.1 hmean)]
  set q : ℝ := μ.quantile ν
  have hcdf_q : cdf μ q = ν := Measure.cdf_quantile μ hcont hν.1 hν.2
  have hmeas_Iic : μ.real (Set.Iic q) = ν := by
    rw [← ProbabilityTheory.cdf_eq_real, hcdf_q]
  have hmeas_Ioi : μ.real (Set.Ioi q) = 1 - ν := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_q]
  have hsplit : (∫ x in Set.Iic q, x ∂μ) + (∫ x in (Set.Iic q)ᶜ, x ∂μ) = ∫ x, x ∂μ :=
    MeasureTheory.integral_add_compl measurableSet_Iic hint
  rw [Set.compl_Iic] at hsplit
  have hle_left : ∫ x in Set.Iic q, x ∂μ ≤ ν * q := by
    have hconst : ∫ _ in Set.Iic q, q ∂μ = ν * q := by
      simp [MeasureTheory.integral_const, hmeas_Iic]
    rw [← hconst]
    exact MeasureTheory.setIntegral_mono_on hint.integrableOn
      (integrable_const q).integrableOn measurableSet_Iic fun x hx ↦ hx
  have hge_right : (1 - ν) * q ≤ ∫ x in Set.Ioi q, x ∂μ := by
    have hconst : ∫ _ in Set.Ioi q, q ∂μ = (1 - ν) * q := by
      simp [MeasureTheory.integral_const, hmeas_Ioi]
    rw [← hconst]
    exact MeasureTheory.setIntegral_mono_on (integrable_const q).integrableOn
      hint.integrableOn measurableSet_Ioi fun x hx ↦ le_of_lt hx
  have h1_sub : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2.le
  have hmul1 : (1 - ν) * ∫ x in Set.Iic q, x ∂μ ≤ (1 - ν) * (ν * q) :=
    mul_le_mul_of_nonneg_left hle_left h1_sub
  have hmul2 : ν * ((1 - ν) * q) ≤ ν * ∫ x in Set.Ioi q, x ∂μ :=
    mul_le_mul_of_nonneg_left hge_right hν.1.le
  have hcomm : (1 - ν) * (ν * q) = ν * ((1 - ν) * q) := by ring
  have hcomb : (1 - ν) * ∫ x in Set.Iic q, x ∂μ ≤ ν * ∫ x in Set.Ioi q, x ∂μ :=
    hmul1.trans (hcomm ▸ hmul2)
  calc
    ∫ x in Set.Iic q, x ∂μ
      = (1 - ν) * (∫ x in Set.Iic q, x ∂μ) + ν * (∫ x in Set.Iic q, x ∂μ) := by ring
    _ ≤ ν * (∫ x in Set.Ioi q, x ∂μ) + ν * (∫ x in Set.Iic q, x ∂μ) :=
        add_le_add hcomb le_rfl
    _ = ν * ((∫ x in Set.Iic q, x ∂μ) + (∫ x in Set.Ioi q, x ∂μ)) := by ring
    _ = ν * ∫ x, x ∂μ := by rw [hsplit]

/-- Scalar Bonferroni quotient $B(\nu) = m_1(q) / (\nu \mu_1')$. -/
@[nolint defsWithUnderscore]
noncomputable def bonferroniCurve (m₁q μ₁ ν : ℝ) : ℝ :=
  m₁q / (ν * μ₁)

/-- Unfolding lemma for `bonferroniCurve`. -/
theorem bonferroniCurve_def (m₁q μ₁ ν : ℝ) :
    bonferroniCurve m₁q μ₁ ν = m₁q / (ν * μ₁) := by
  rw [bonferroniCurve]

/-- Scalar Lorenz quotient $L(\nu) = m_1(q) / \mu_1'$. -/
@[nolint defsWithUnderscore]
noncomputable def lorenzCurve (m₁q μ₁ : ℝ) : ℝ :=
  m₁q / μ₁

/-- Unfolding lemma for `lorenzCurve`. -/
theorem lorenzCurve_def (m₁q μ₁ : ℝ) :
    lorenzCurve m₁q μ₁ = m₁q / μ₁ := by
  rw [lorenzCurve]

/-- Series-level MOBXII-G Bonferroni curve $B(\nu) = m_1(Q_X(\nu)) / (\nu \mu_1')$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiBonferroniCurve (ω : ℕ → ℝ) (lam τ : ℝ) (G QG : ℝ → ℝ)
    (μ₁ ν : ℝ) : ℝ :=
  bonferroniCurve
    (mobxiiIncompleteMomentSeries ω lam G QG 1 (mobxiiQuantile QG τ lam ν)) μ₁ ν

/-- Series-level MOBXII-G Lorenz curve $L(\nu) = m_1(Q_X(\nu)) / \mu_1'$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiLorenzCurve (ω : ℕ → ℝ) (lam τ : ℝ) (G QG : ℝ → ℝ)
    (μ₁ ν : ℝ) : ℝ :=
  lorenzCurve
    (mobxiiIncompleteMomentSeries ω lam G QG 1 (mobxiiQuantile QG τ lam ν)) μ₁

/-- Relation $L(\nu) = \nu \cdot B(\nu)$ for $\nu \ne 0$. -/
theorem lorenzCurve_eq_mul_bonferroniCurve (m₁q μ₁ : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    lorenzCurve m₁q μ₁ = ν * bonferroniCurve m₁q μ₁ ν := by
  rw [lorenzCurve_def, bonferroniCurve_def, ← mul_div_assoc, mul_div_mul_left _ _ hν]

/-- Relation $L_{\text{MOBXII}}(\nu) = \nu \cdot B_{\text{MOBXII}}(\nu)$ for $\nu \ne 0$. -/
theorem mobxiiLorenzCurve_eq_mul_bonferroniCurve (ω : ℕ → ℝ) (lam τ : ℝ) (G QG : ℝ → ℝ)
    (μ₁ : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    mobxiiLorenzCurve ω lam τ G QG μ₁ ν =
      ν * mobxiiBonferroniCurve ω lam τ G QG μ₁ ν :=
  lorenzCurve_eq_mul_bonferroniCurve _ μ₁ hν

/-- For a continuous baseline CDF $G$, evaluating $G$ at $q = Q_X(\nu)$ simplifies the upper
integration limit $G(q)$ of `mobxiiIncompleteMomentSeries` to `mobxiiLinkQuantile τ lam ν`. -/
theorem mobxiiIncompleteMomentSeries_at_mobxiiQuantile {G : ℝ → ℝ} (hG : IsCdf G)
    (hG_cont : Continuous G) {τ lam ν : ℝ} (hlam : 0 < lam)
    (hν : ν ∈ Set.Ioo 0 1) (ω : ℕ → ℝ) (r : ℕ) :
    mobxiiIncompleteMomentSeries ω lam G (genInvCdf G) r
        (mobxiiQuantile (genInvCdf G) τ lam ν) =
      ∑' m : ℕ, (m + 1 : ℝ) * mobxiiPhiCoeff ω lam (m + 1) *
        ∫ u in (0 : ℝ)..mobxiiLinkQuantile τ lam ν,
          expGMomentIntegrand (genInvCdf G) r m u := by
  have hp := mobxiiLinkQuantile_mem_Ioo τ hlam hν
  simp only [mobxiiIncompleteMomentSeries, mobxiiIncompleteMomentTerm, mobxiiQuantile_apply,
    hG.apply_genInvCdf hG_cont hp.1 hp.2]

/-- Bridge theorem at $\tau = 1, \lambda = 1$: when
$\mu_1' = \int_{\mathbb{R}} x\,d\mu_{\text{MOBXII}}(x)$ is the true first moment of `mobxiiMeasure`
and $G$ is a continuous baseline strictly increasing on $\{x \le Q_X(\nu) \mid 0 < G(x)\}$ with
derivative $g$ on $\{x < Q_X(\nu) \mid 0 < G(x)\}$ and $\int_{\{x < Q_X(\nu) \mid 0 < G(x)\}} |x|
g(x)\,dx < \infty$, the series Lorenz curve `mobxiiLorenzCurve` equals
$\frac{\int_{(-\infty, Q_X(\nu)]} x f(x)\,dx}{\int_{\mathbb{R}} x\,d\mu_{\text{MOBXII}}(x)}$. -/
theorem mobxiiLorenzCurve_one_one_eq_integral_div {G g : ℝ → ℝ} (hG : IsCdf G)
    (hG_cont : Continuous G) {ν : ℝ} (hν : ν ∈ Set.Ioo 0 1)
    (hG_strict : StrictMonoOn G {x : ℝ | x ≤ mobxiiQuantile (genInvCdf G) 1 1 ν ∧ 0 < G x})
    (hderiv : ∀ x : ℝ, x < mobxiiQuantile (genInvCdf G) 1 1 ν → 0 < G x → HasDerivAt G (g x) x)
    (hint : IntegrableOn (fun x : ℝ ↦ x * g x)
      {x : ℝ | x < mobxiiQuantile (genInvCdf G) 1 1 ν ∧ 0 < G x}) :
    mobxiiLorenzCurve (mobxiiFamilyOmegaCoeff 1) 1 1 G (genInvCdf G)
        (∫ x, x ∂(mobxiiMeasure hG zero_lt_one zero_lt_one)) ν =
      (∫ x in Set.Iic (mobxiiQuantile (genInvCdf G) 1 1 ν), x * mobxiiPdf G g 1 1 x) /
        (∫ x, x ∂(mobxiiMeasure hG zero_lt_one zero_lt_one)) := by
  have hp := mobxiiLinkQuantile_mem_Ioo 1 zero_lt_one hν
  have hGq_lt : G (mobxiiQuantile (genInvCdf G) 1 1 ν) < 1 := by
    rw [mobxiiQuantile_apply, hG.apply_genInvCdf hG_cont hp.1 hp.2]
    exact hp.2
  have hint' : IntegrableOn (fun x : ℝ ↦ x ^ 1 * g x)
      {x : ℝ | x < mobxiiQuantile (genInvCdf G) 1 1 ν ∧ 0 < G x} := by
    simpa [pow_one] using hint
  rw [mobxiiLorenzCurve, lorenzCurve_def,
    mobxiiIncompleteMomentSeries_one_one_eq_integral hG hG_cont.continuousOn
      hGq_lt hG_strict hderiv hint']
  simp [pow_one]

end Papers.arxiv_2510_17567
