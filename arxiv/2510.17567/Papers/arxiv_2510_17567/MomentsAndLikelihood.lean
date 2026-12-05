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
    moment series $m_r(z)$ to $\int_0^z x^r f(x)\,dx$ on $0 < G(z) < 1$ at $\tau = 1, \lambda = 1$
    and on $0 < G(z) < r_{n, \lambda}$ for every integer $\tau = n \ge 1$ and $\lambda \in
    \mathbb{R}$ (whereas the full moment series $\mu_r'$ at the boundary $u = 1$ diverges even at
    $\tau = 1, \lambda = 1$; see `Errata.lean`).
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
  `mobxiiIncompleteMomentSeries` to $\int_0^z x^r f(x)\,dx$.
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
  converges inside the open disk $0 < G(z) < r_{n, \lambda}$.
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
noncomputable def expGMomentIntegrand (QG : ℝ → ℝ) (r m : ℕ) (u : ℝ) : ℝ :=
  QG u ^ r * u ^ m

/-- Unfolding lemma for `expGMomentIntegrand`. -/
@[simp]
theorem expGMomentIntegrand_apply (QG : ℝ → ℝ) (r m : ℕ) (u : ℝ) :
    expGMomentIntegrand QG r m u = QG u ^ r * u ^ m := by
  rw [expGMomentIntegrand]

/-- The $m$-th series term $(m + 1)\varphi_{m+1}\int_0^1 Q_G(u)^r u^m\,du$ in the $r$-th moment
series $\mu_r'$. -/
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
noncomputable def mobxiiMomentSeries (ω : ℕ → ℝ) (lam : ℝ) (QG : ℝ → ℝ) (r : ℕ) : ℝ :=
  ∑' m : ℕ, mobxiiMomentTerm ω lam QG r m

/-- Unfolding lemma for `mobxiiMomentSeries`. -/
theorem mobxiiMomentSeries_def (ω : ℕ → ℝ) (lam : ℝ) (QG : ℝ → ℝ) (r : ℕ) :
    mobxiiMomentSeries ω lam QG r = ∑' m : ℕ, mobxiiMomentTerm ω lam QG r m := by
  rw [mobxiiMomentSeries]

/-- The $m$-th series term $(m + 1)\varphi_{m+1}\int_0^{G(z)} Q_G(u)^r u^m\,du$ in the $r$-th
incomplete moment series $m_r(z)$. -/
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

private lemma intervalIntegral_pow_mul_expGPdf_aux {G g Q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG_cont : ContinuousOn G (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt G (g x) x)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hQ : ∀ x ∈ Set.Icc a b, Q (G x) = x) (r m : ℕ) :
    ∫ x in a..b, x ^ r * expGPdf G g (m + 1 : ℝ) x =
      (m + 1 : ℝ) * ∫ u in G a..G b, expGMomentIntegrand Q r m u := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hderiv' : ∀ x ∈ Set.uIcc a b, HasDerivAt G (g x) x := huIcc ▸ hderiv
  have hg_cont' : ContinuousOn g (Set.uIcc a b) := huIcc ▸ hg_cont
  have hQ_cont : ContinuousOn (expGMomentIntegrand Q r m) (G '' Set.uIcc a b) := by
    have hq_sub : ContinuousOn Q (G '' Set.uIcc a b) := by
      rw [huIcc]
      exact continuousOn_leftInv_image_Icc hG_cont hQ
    exact (hq_sub.pow r).mul (continuous_pow m).continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv' hg_cont' hQ_cont
  have hcongr :
      (∫ x in a..b, x ^ r * expGPdf G g (m + 1 : ℝ) x) =
        (m + 1 : ℝ) * ∫ x in a..b, (expGMomentIntegrand Q r m ∘ G) x * g x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    simp only [Function.comp_apply, expGMomentIntegrand_apply, hQ x hx, expGPdf_apply]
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
  intervalIntegral_pow_mul_expGPdf_aux haz hG_cont.continuousOn hderiv hg_cont
    (fun x _ ↦ hG.genInvCdf_apply_self_of_strictMono hG_strict x) r m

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
  have h := intervalIntegral_pow_mul_expGPdf_aux hab hG_cont hderiv hg_cont hQ r m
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

/-- Helper: left-inverse identity `genInvCdf G (G x) = x` on `[a, z]` when `IsCdf G`, `G a = 0`,
and `StrictMonoOn G (Set.Icc a z)`. -/
private lemma genInvCdf_apply_self_on_Icc_of_eq_zero {G : ℝ → ℝ} (hG : IsCdf G)
    {a z : ℝ} (hGa : G a = 0) (hG_strict : StrictMonoOn G (Set.Icc a z))
    {x : ℝ} (hx : x ∈ Set.Icc a z) (ha0 : a = 0 ∨ a < x) :
    genInvCdf G (G x) = x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · rcases ha0 with rfl | hlt
    · rw [hGa, genInvCdf_apply]
      have hset : {y : ℝ | (0 : ℝ) ≤ G y} = Set.univ := by ext y; simp [hG.nonneg y]
      rw [hset, Real.sInf_univ]
    · exact absurd hlt (lt_irrefl _)
  · rw [genInvCdf_apply]
    have hGx_pos : 0 < G x := by
      rw [← hGa]
      exact hG_strict ⟨le_rfl, hx.1.trans hx.2⟩ hx hx_gt
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨a, fun y (hy : G x ≤ G y) ↦ ?_⟩ (le_rfl : G x ≤ G x)
      by_contra! hy_lt
      have hGy : G y ≤ 0 := hGa ▸ hG.monotone hy_lt.le
      linarith
    · refine le_csInf ⟨x, (le_rfl : G x ≤ G x)⟩ fun y (hy : G x ≤ G y) ↦ ?_
      by_contra! hyx
      rcases lt_or_ge y a with hya | hya
      · have hGy : G y ≤ 0 := hGa ▸ hG.monotone hya.le
        linarith
      · have hlt := hG_strict ⟨hya, (hyx.trans_le hx.2).le⟩ hx hyx
        linarith

/-- Core termwise interval-integral interchange for `mobxiiIncompleteMomentTerm` whenever the
mixture weights satisfy $\sum_{m=0}^\infty (m + 1)|\varphi_{m+1}| G(z)^m < \infty$ and the
mixture expansion converges pointwise on $(0, z]$ to `mobxiiPdf`. -/
private theorem hasSum_mobxiiIncompleteMomentTerm_of_summable {G g : ℝ → ℝ} (hG : IsCdf G)
    {z : ℝ} (hz₀ : 0 ≤ z) (hG_cont : ContinuousOn G (Set.Icc 0 z)) (hG0 : G 0 = 0)
    (hG_strict : StrictMonoOn G (Set.Icc 0 z))
    (hderiv : ∀ x ∈ Set.Icc 0 z, HasDerivAt G (g x) x)
    (hg_cont : ContinuousOn g (Set.Icc 0 z))
    {τ lam : ℝ}
    (hsum_coeff :
      Summable (fun m : ℕ ↦ (m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m))
    (hpdf_sum : ∀ x ∈ Set.Ioc 0 z,
      HasSum (fun m : ℕ ↦ mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x)
        (mobxiiPdf G g τ lam x))
    (r : ℕ) :
    HasSum (fun m : ℕ ↦
        mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff τ) lam G (genInvCdf G) r m z)
      (∫ x in (0 : ℝ)..z, x ^ r * mobxiiPdf G g τ lam x) := by
  have huIcc : Set.uIcc 0 z = Set.Icc 0 z := Set.uIcc_of_le hz₀
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min z t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc 0 z := fun t ↦
    ⟨le_max_left _ _, max_le hz₀ (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc 0 z, clamp t = t := fun t ht ↦ by
    dsimp [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let f : ℕ → C(ℝ, ℝ) := fun m ↦
    ⟨fun t ↦
      (clamp t) ^ r *
        (mobxiiFamilyPhiCoeff τ lam (m + 1) *
          ((m + 1 : ℝ) * g (clamp t) * G (clamp t) ^ m)),
      (hclamp_cont.pow r).mul <| continuous_const.mul <|
        (continuous_const.mul (hg_cont.comp_continuous hclamp_cont hclamp_mem)).mul
          ((hG_cont.comp_continuous hclamp_cont hclamp_mem).pow m)⟩
  obtain ⟨Mg, hMg_ge⟩ : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x ∈ Set.Icc 0 z, |g x| ≤ Mg := by
    obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hz₀) (hg_cont.norm)
    refine ⟨‖g x₀‖, norm_nonneg _, fun x hx ↦ ?_⟩
    simpa [Real.norm_eq_abs] using hmax hx
  have hnorm_sum :
      Summable (fun m : ℕ ↦
        ‖(f m).restrict (⟨Set.uIcc 0 z, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    have hdom : Summable (fun m : ℕ ↦
        (z ^ r * Mg) * ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m)) :=
      hsum_coeff.mul_left (z ^ r * Mg)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
    have hMg0 : 0 ≤ Mg := hMg_ge.1
    have hdom_nonneg : 0 ≤ (z ^ r * Mg) *
        ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m) :=
      mul_nonneg (mul_nonneg (pow_nonneg hz₀ r) hMg0)
        (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (pow_nonneg (hG.nonneg z) m))
    rw [ContinuousMap.norm_le _ hdom_nonneg]
    rintro ⟨t, ht⟩
    have ht_Icc : t ∈ Set.Icc 0 z := by simpa [huIcc] using ht
    change |f m t| ≤ _
    dsimp [f]
    rw [hclamp_eq t ht_Icc]
    have hGx_nonneg : 0 ≤ G t := hG.nonneg t
    have hGx_le : G t ≤ G z := hG.monotone ht_Icc.2
    have hpow_t : |t ^ r| ≤ z ^ r := by
      rw [abs_pow, abs_of_nonneg ht_Icc.1]
      exact pow_le_pow_left₀ ht_Icc.1 ht_Icc.2 r
    have hpow_G : |G t ^ m| ≤ G z ^ m := by
      rw [abs_pow, abs_of_nonneg hGx_nonneg]
      exact pow_le_pow_left₀ hGx_nonneg hGx_le m
    have hg_le : |g t| ≤ Mg := hMg_ge.2 t ht_Icc
    calc
      |t ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * ((m + 1 : ℝ) * g t * G t ^ m))|
        = |t ^ r| * (|mobxiiFamilyPhiCoeff τ lam (m + 1)| *
            ((m + 1 : ℝ) * |g t| * |G t ^ m|)) := by
          simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
      _ ≤ z ^ r * (|mobxiiFamilyPhiCoeff τ lam (m + 1)| *
            ((m + 1 : ℝ) * Mg * G z ^ m)) := by
          refine mul_le_mul hpow_t ?_ (by positivity) (pow_nonneg hz₀ r)
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hg_le (by positivity)) hpow_G
            (abs_nonneg _) (mul_nonneg (by positivity) hMg0)
      _ = (z ^ r * Mg) * ((m + 1 : ℝ) * |mobxiiFamilyPhiCoeff τ lam (m + 1)| * G z ^ m) := by
          ring
  have hint_sum := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := z)
    hnorm_sum
  have hterm_eq : ∀ m : ℕ,
      (∫ t in (0 : ℝ)..z, f m t) =
        mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff τ) lam G (genInvCdf G) r m z := by
    intro m
    have hcongr :
        (∫ t in (0 : ℝ)..z, f m t) =
          mobxiiFamilyPhiCoeff τ lam (m + 1) *
            ∫ t in (0 : ℝ)..z, t ^ r * expGPdf G g (m + 1 : ℝ) t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_Icc : t ∈ Set.Icc 0 z := by simpa [huIcc] using ht
      dsimp [f]
      rw [hclamp_eq t ht_Icc, expGPdf_apply,
        show (m + 1 : ℝ) - 1 = (m : ℝ) by ring, Real.rpow_natCast]
      ring
    have hcov := intervalIntegral_pow_mul_expGPdf_aux hz₀ hG_cont hderiv hg_cont
      (fun x hx ↦ genInvCdf_apply_self_on_Icc_of_eq_zero hG hG0 hG_strict hx (Or.inl rfl)) r m
    rw [hcongr, hcov, hG0, mobxiiIncompleteMomentTerm_apply, ← mobxiiFamilyPhiCoeff_apply,
      ← mul_assoc, mul_comm (mobxiiFamilyPhiCoeff τ lam (m + 1))]
    simp_rw [← expGMomentIntegrand_apply]
  have hrhs_eq :
      (∫ t in (0 : ℝ)..z, ∑' m : ℕ, f m t) =
        ∫ x in (0 : ℝ)..z, x ^ r * mobxiiPdf G g τ lam x := by
    rw [intervalIntegral.integral_of_le hz₀, intervalIntegral.integral_of_le hz₀]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx_Icc : x ∈ Set.Icc 0 z := ⟨hx.1.le, hx.2⟩
    have hpoint := (hpdf_sum x hx).mul_left (x ^ r)
    have hfun : (fun m : ℕ ↦ f m x) =
        fun m : ℕ ↦ x ^ r * (mobxiiFamilyPhiCoeff τ lam (m + 1) * expGPdf G g (m + 1 : ℝ) x) := by
      ext m
      dsimp [f]
      rw [hclamp_eq x hx_Icc, expGPdf_apply,
        show (m + 1 : ℝ) - 1 = (m : ℝ) by ring, Real.rpow_natCast]
    rw [hfun, hpoint.tsum_eq]
  simp_rw [hterm_eq] at hint_sum
  rwa [hrhs_eq] at hint_sum

/-- Convergent incomplete-moment theorem on the full open interval $0 < G(z) < 1$ at $\tau = 1,
\lambda = 1$: for any continuous baseline `IsCdf G` supported on $[0, \infty)$ with $G(0) = 0$,
strict monotonicity and $C^1$ derivative $g$ on $[0, z]$, and $G(z) < 1$, the incomplete moment
series $m_r(z)$ converges to $\int_0^z x^r f(x)\,dx$. -/
theorem hasSum_mobxiiIncompleteMomentTerm_one_one {G g : ℝ → ℝ} (hG : IsCdf G)
    {z : ℝ} (hz_pos : 0 < z) (hG_cont : ContinuousOn G (Set.Icc 0 z)) (hG0 : G 0 = 0)
    (hGz_lt : G z < 1) (hG_strict : StrictMonoOn G (Set.Icc 0 z))
    (hderiv : ∀ x ∈ Set.Icc 0 z, HasDerivAt G (g x) x)
    (hg_cont : ContinuousOn g (Set.Icc 0 z)) (r : ℕ) :
    HasSum (fun m : ℕ ↦
        mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff 1) 1 G (genInvCdf G) r m z)
      (∫ x in (0 : ℝ)..z, x ^ r * mobxiiPdf G g 1 1 x) := by
  have hGz_pos : 0 < G z := by
    rw [← hG0]
    exact hG_strict ⟨le_rfl, hz_pos.le⟩ ⟨hz_pos.le, le_rfl⟩ hz_pos
  have hω_bound : ∀ m : ℕ, |mobxiiFamilyOmegaCoeff 1 m| ≤ (4 / 3 : ℝ) * (1 : ℝ) ^ m := by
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
  refine hasSum_mobxiiIncompleteMomentTerm_of_summable hG hz_pos.le hG_cont hG0 hG_strict
    hderiv hg_cont hsum_phi (fun x hx ↦ ?_) r
  have hGx_pos : 0 < G x := by
    rw [← hG0]
    exact hG_strict ⟨le_rfl, hz_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  have hGx_lt : G x < 1 := (hG.monotone hx.2).trans_lt hGz_lt
  exact hasSum_mobxiiPdf_one_one_expG hGx_pos hGx_lt (hderiv x ⟨hx.1.le, hx.2⟩)

/-- Evaluation of `mobxiiIncompleteMomentSeries` at $\tau = 1, \lambda = 1$ as the exact incomplete
moment integral $\int_0^z x^r f(x)\,dx$. -/
theorem mobxiiIncompleteMomentSeries_one_one_eq_integral {G g : ℝ → ℝ} (hG : IsCdf G)
    {z : ℝ} (hz_pos : 0 < z) (hG_cont : ContinuousOn G (Set.Icc 0 z)) (hG0 : G 0 = 0)
    (hGz_lt : G z < 1) (hG_strict : StrictMonoOn G (Set.Icc 0 z))
    (hderiv : ∀ x ∈ Set.Icc 0 z, HasDerivAt G (g x) x)
    (hg_cont : ContinuousOn g (Set.Icc 0 z)) (r : ℕ) :
    mobxiiIncompleteMomentSeries (mobxiiFamilyOmegaCoeff 1) 1 G (genInvCdf G) r z =
      ∫ x in (0 : ℝ)..z, x ^ r * mobxiiPdf G g 1 1 x :=
  (hasSum_mobxiiIncompleteMomentTerm_one_one hG hz_pos hG_cont hG0 hGz_lt hG_strict hderiv
    hg_cont r).tsum_eq

/-- Convergent incomplete-moment theorem for general natural shape parameters $\tau = n \ge 1$ and
arbitrary $\lambda \in \mathbb{R}$: there exists a positive radius $r_{n, \lambda} \in (0, 1]$ such
that whenever $0 < G(z) < r_{n, \lambda}$ on a $C^1$ strictly increasing baseline $G$ with
$G(0) = 0$, the incomplete moment series $m_r(z)$ converges to $\int_0^z x^r f(x)\,dx$. -/
theorem exists_pos_radius_hasSum_mobxiiIncompleteMomentTerm {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ (G g : ℝ → ℝ), IsCdf G → ∀ z : ℝ, 0 < z →
        ContinuousOn G (Set.Icc 0 z) → G 0 = 0 → G z < r₀ →
        StrictMonoOn G (Set.Icc 0 z) →
        (∀ x ∈ Set.Icc 0 z, HasDerivAt G (g x) x) →
        ContinuousOn g (Set.Icc 0 z) →
        ∀ r : ℕ,
          HasSum (fun m : ℕ ↦
              mobxiiIncompleteMomentTerm (mobxiiFamilyOmegaCoeff (n : ℝ)) lam G (genInvCdf G) r m z)
            (∫ x in (0 : ℝ)..z, x ^ r * mobxiiPdf G g (n : ℝ) lam x) := by
  obtain ⟨r₀, hr₀_pos, hr₀_le, hsum_phi, _, hpdf⟩ :=
    exists_pos_radius_mobxiiNatCast_expansions hn lam
  refine ⟨r₀, hr₀_pos, hr₀_le, fun G g hG z hz_pos hG_cont hG0 hGz_lt hG_strict
    hderiv hg_cont r ↦ ?_⟩
  refine hasSum_mobxiiIncompleteMomentTerm_of_summable hG hz_pos.le hG_cont hG0 hG_strict
    hderiv hg_cont (hsum_phi (G z) (hG.nonneg z) hGz_lt) (fun x hx ↦ ?_) r
  have hGx_pos : 0 < G x := by
    rw [← hG0]
    exact hG_strict ⟨le_rfl, hz_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  exact hpdf G g x hGx_pos ((hG.monotone hx.2).trans_lt hGz_lt) (hderiv x ⟨hx.1.le, hx.2⟩)

/-! ### Bonferroni and Lorenz Curves (Measure-Level and Series-Level) -/

/-- Canonical measure-theoretic Lorenz curve
$L_\mu(\nu) = \frac{\int_{(-\infty, Q_\mu(\nu)]} x\,d\mu}{\int x\,d\mu}$ of a Borel measure $\mu$
on $\mathbb{R}$. -/
noncomputable def measureLorenzCurve (μ : Measure ℝ) (ν : ℝ) : ℝ :=
  (∫ x in Set.Iic (μ.quantile ν), x ∂μ) / (∫ x, x ∂μ)

/-- Canonical measure-theoretic Bonferroni curve
$B_\mu(\nu) = \frac{\int_{(-\infty, Q_\mu(\nu)]} x\,d\mu}{\nu \int x\,d\mu}$. -/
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
noncomputable def bonferroniCurve (m₁q μ₁ ν : ℝ) : ℝ :=
  m₁q / (ν * μ₁)

/-- Unfolding lemma for `bonferroniCurve`. -/
theorem bonferroniCurve_def (m₁q μ₁ ν : ℝ) :
    bonferroniCurve m₁q μ₁ ν = m₁q / (ν * μ₁) := by
  rw [bonferroniCurve]

/-- Scalar Lorenz quotient $L(\nu) = m_1(q) / \mu_1'$. -/
noncomputable def lorenzCurve (m₁q μ₁ : ℝ) : ℝ :=
  m₁q / μ₁

/-- Unfolding lemma for `lorenzCurve`. -/
theorem lorenzCurve_def (m₁q μ₁ : ℝ) :
    lorenzCurve m₁q μ₁ = m₁q / μ₁ := by
  rw [lorenzCurve]

/-- Series-level MOBXII-G Bonferroni curve $B(\nu) = m_1(Q_X(\nu)) / (\nu \mu_1')$. -/
noncomputable def mobxiiBonferroniCurve (ω : ℕ → ℝ) (lam τ : ℝ) (G QG : ℝ → ℝ)
    (μ₁ ν : ℝ) : ℝ :=
  bonferroniCurve
    (mobxiiIncompleteMomentSeries ω lam G QG 1 (mobxiiQuantile QG τ lam ν)) μ₁ ν

/-- Series-level MOBXII-G Lorenz curve $L(\nu) = m_1(Q_X(\nu)) / \mu_1'$. -/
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
and $G$ is a continuous strictly-increasing $C^1$ baseline on $[0, Q_X(\nu)]$ with $G(0) = 0$, the
series Lorenz curve `mobxiiLorenzCurve` equals
$\frac{\int_0^{Q_X(\nu)} x f(x)\,dx}{\int_{\mathbb{R}} x\,d\mu_{\text{MOBXII}}(x)}$. -/
theorem mobxiiLorenzCurve_one_one_eq_integral_div {G g : ℝ → ℝ} (hG : IsCdf G)
    (hG_cont : Continuous G) (hG0 : G 0 = 0) {ν : ℝ} (hν : ν ∈ Set.Ioo 0 1)
    (hq_pos : 0 < mobxiiQuantile (genInvCdf G) 1 1 ν)
    (hG_strict : StrictMonoOn G (Set.Icc 0 (mobxiiQuantile (genInvCdf G) 1 1 ν)))
    (hderiv : ∀ x ∈ Set.Icc 0 (mobxiiQuantile (genInvCdf G) 1 1 ν), HasDerivAt G (g x) x)
    (hg_cont : ContinuousOn g (Set.Icc 0 (mobxiiQuantile (genInvCdf G) 1 1 ν))) :
    mobxiiLorenzCurve (mobxiiFamilyOmegaCoeff 1) 1 1 G (genInvCdf G)
        (∫ x, x ∂(mobxiiMeasure hG zero_lt_one zero_lt_one)) ν =
      (∫ x in (0 : ℝ)..mobxiiQuantile (genInvCdf G) 1 1 ν, x * mobxiiPdf G g 1 1 x) /
        (∫ x, x ∂(mobxiiMeasure hG zero_lt_one zero_lt_one)) := by
  have hp := mobxiiLinkQuantile_mem_Ioo 1 zero_lt_one hν
  have hGq_lt : G (mobxiiQuantile (genInvCdf G) 1 1 ν) < 1 := by
    rw [mobxiiQuantile_apply, hG.apply_genInvCdf hG_cont hp.1 hp.2]
    exact hp.2
  rw [mobxiiLorenzCurve, lorenzCurve_def,
    mobxiiIncompleteMomentSeries_one_one_eq_integral hG hq_pos hG_cont.continuousOn hG0
      hGq_lt hG_strict hderiv hg_cont 1]
  simp [pow_one]

end Papers.arxiv_2510_17567
