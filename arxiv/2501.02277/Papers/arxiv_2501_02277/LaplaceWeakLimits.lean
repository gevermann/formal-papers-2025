module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosto V. Mitov, Nikolay M. Yanev, "On a
   class of critical Markov branching processes with non-homogeneous Poisson immigration",
   arXiv:2501.02277, https://arxiv.org/abs/2501.02277v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Power

/-!
# Lévy Continuity, Limit Laws, and Tauberian Tail Asymptotics on $[0, \infty)$

This module formalizes the Laplace-transform weak convergence, canonical positive limit laws, and
regularly varying tail asymptotics used in the limit theorems of Kosto V. Mitov and Nikolay M.
Yanev, *On a class of critical Markov branching processes with non-homogeneous Poisson
immigration* (`arXiv:2501.02277`, Sections 4–5):

- **Lévy continuity theorem on $\mathbb{R}_{\ge 0}$**
  (`tendsto_probabilityMeasure_of_tendsto_laplaceTransform`): pointwise convergence of Laplace
  transforms $\mathcal{L}_{\mu_i}(t) \to \mathcal{L}_\mu(t)$ for $t \ge 0$ implies weak
  convergence $\mu_i \to \mu$ in `ProbabilityMeasure ℝ≥0`, proved via Markov tail tightness,
  continuous cutoff on $[0, R + 1]$, and Stone--Weierstrass polynomial approximation on $[0, 1]$.
- **Canonical positive limit laws** (`stableLawAlpha`, `gammaDomainLaw`, and their
  `ProbabilityMeasure ℝ≥0` counterparts `stableProbMeasureAlpha`, `gammaDomainProbMeasure`):
  one-sided positive $\alpha$-stable laws with Laplace transform $\mathrm{e}^{-t^\alpha}$
  ($0 < \alpha \le 1$) and Mittag-Leffler / gamma-domain laws with Laplace transform
  $(1 + t^\gamma)^{-c}$ ($0 < \gamma \le 1$, $c \ge 0$), constructed via Bernstein's theorem.
- **Tauberian tail asymptotics** (`isEquivalent_tail_of_isEquivalent_one_sub_laplaceTransform`,
  `isEquivalent_tail_stableLawAlpha`, `isEquivalent_tail_gammaDomainLaw`): if
  $1 - \mathcal{L}_\mu(s) \sim c s^\beta$ as $s \to 0^+$ with $0 < \beta < 1$ and $c > 0$, then
  $\mu((x, \infty)) \sim c x^{-\beta} / \Gamma(1 - \beta)$ as $x \to +\infty$, deduced via
  Fubini's theorem, the Hardy--Littlewood--Karamata Tauberian theorem, and the Landau--Karamata
  monotone density theorem.

## Main declarations

- `Papers.arxiv_2501_02277.tendsto_probabilityMeasure_of_tendsto_laplaceTransform`: Lévy
  continuity theorem for Laplace transforms on $\mathbb{R}_{\ge 0}$.
- `Papers.arxiv_2501_02277.stableLawAlpha`,
  `Papers.arxiv_2501_02277.isProbabilityMeasure_stableLawAlpha`,
  `Papers.arxiv_2501_02277.laplaceTransform_stableLawAlpha`,
  `Papers.arxiv_2501_02277.stableProbMeasureAlpha`: positive $\alpha$-stable limit law.
- `Papers.arxiv_2501_02277.gammaDomainLaw`,
  `Papers.arxiv_2501_02277.isContinuousCompletelyMonotoneOnIoi_one_add_rpow_neg`,
  `Papers.arxiv_2501_02277.isProbabilityMeasure_gammaDomainLaw`,
  `Papers.arxiv_2501_02277.laplaceTransform_gammaDomainLaw`,
  `Papers.arxiv_2501_02277.gammaDomainProbMeasure`: $(1 + t^\gamma)^{-c}$ limit law.
- `Papers.arxiv_2501_02277.isEquivalent_tail_of_isEquivalent_one_sub_laplaceTransform`,
  `Papers.arxiv_2501_02277.isEquivalent_tail_stableLawAlpha`,
  `Papers.arxiv_2501_02277.isEquivalent_tail_gammaDomainLaw`: Tauberian tail asymptotics.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02277`, Section 5):
- Laplace-transform weak convergence in `\label{thm4.6}`(i)–(ii):
  `tendsto_probabilityMeasure_of_tendsto_laplaceTransform`.
- Limiting Laplace transforms $\mathrm{e}^{-\lambda^\alpha}$ and $(1 + \lambda^\gamma)^{-c}$:
  `stableLawAlpha`, `gammaDomainLaw`.
- Tauberian tail decay for $1 - \mathcal{L}_\mu(s) \sim c s^\beta$:
  `isEquivalent_tail_of_isEquivalent_one_sub_laplaceTransform`, `isEquivalent_tail_stableLawAlpha`,
  `isEquivalent_tail_gammaDomainLaw`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Polynomial
open scoped Topology NNReal BoundedContinuousFunction Asymptotics

namespace Papers.arxiv_2501_02277

/-! ### 1. Lévy Continuity Theorem for Laplace Transforms on `ℝ≥0` -/

private lemma integrable_exp_neg_nat_mul (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (k : ℕ) :
    Integrable (fun x : ℝ≥0 ↦ Real.exp (-((k : ℝ) * (x : ℝ)))) ν := by
  refine Integrable.of_bound
    ((Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe).neg).aestronglyMeasurable) 1
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg k) x.coe_nonneg)

private lemma integral_polynomial_exp_neg (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (P : ℝ[X]) :
    ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂ν =
      ∑ k ∈ P.support, P.coeff k * TauCeti.laplaceTransform ν k := by
  have heval : ∀ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) =
      ∑ k ∈ P.support, P.coeff k * Real.exp (-((k : ℝ) * (x : ℝ))) := fun x ↦ by
    rw [P.eval_eq_sum, P.sum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  simp_rw [heval]
  rw [integral_finsetSum P.support fun k _ ↦
    (integrable_exp_neg_nat_mul ν k).const_mul (P.coeff k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, TauCeti.laplaceTransform_apply]

private lemma tendsto_integral_polynomial_exp_neg
    {ι : Type*} {F : Filter ι} (μs : ι → ProbabilityMeasure ℝ≥0) (μ : ProbabilityMeasure ℝ≥0)
    (hlap : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i ↦ TauCeti.laplaceTransform (μs i : Measure ℝ≥0) t) F
        (𝓝 (TauCeti.laplaceTransform (μ : Measure ℝ≥0) t)))
    (P : ℝ[X]) :
    Tendsto (fun i ↦ ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μs i : Measure ℝ≥0)) F
      (𝓝 (∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μ : Measure ℝ≥0))) := by
  simp_rw [integral_polynomial_exp_neg]
  exact tendsto_finsetSum P.support fun k _ ↦
    (hlap k (Nat.cast_nonneg k)).const_mul (P.coeff k)

private def cutoffFn (R x : ℝ) : ℝ := max 0 (min 1 (R + 1 - x))

private lemma cutoffFn_nonneg (R x : ℝ) : 0 ≤ cutoffFn R x := le_max_left _ _

private lemma cutoffFn_le_one (R x : ℝ) : cutoffFn R x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma cutoffFn_eq_one {R x : ℝ} (hx : x ≤ R) : cutoffFn R x = 1 := by
  unfold cutoffFn
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma cutoffFn_eq_zero {R x : ℝ} (hx : R + 1 ≤ x) : cutoffFn R x = 0 := by
  unfold cutoffFn
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma continuous_cutoffFn (R : ℝ) : Continuous (cutoffFn R) := by
  unfold cutoffFn
  fun_prop

private lemma exists_polynomial_cutoff_approx (f : ℝ≥0 →ᵇ ℝ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ[X], ∀ x : ℝ≥0, |P.eval (Real.exp (-(x : ℝ))) - f x * cutoffFn R x| < ε := by
  let g : ℝ → ℝ := fun y ↦
    if 0 < y then f (-Real.log y).toNNReal * cutoffFn R (-Real.log y) else 0
  have hg_left : ContinuousOn g (Iio (Real.exp (-(R + 1)))) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun y (hy : y < Real.exp (-(R + 1))) ↦ ?_
    dsimp only [g]
    split_ifs with hy0
    · have hlog : Real.log y < -(R + 1) := (Real.log_lt_iff_lt_exp hy0).mpr hy
      rw [cutoffFn_eq_zero (by linarith), mul_zero]
    · rfl
  have hg_right : ContinuousOn g (Ioi (0 : ℝ)) := by
    have hlog : ContinuousOn (fun y : ℝ ↦ -Real.log y) (Ioi 0) :=
      (Real.continuousOn_log.mono fun y hy ↦ ne_of_gt hy).neg
    have hnn : ContinuousOn (fun y : ℝ ↦ (-Real.log y).toNNReal) (Ioi 0) :=
      continuous_real_toNNReal.comp_continuousOn hlog
    have hprod : ContinuousOn
        (fun y : ℝ ↦ f (-Real.log y).toNNReal * cutoffFn R (-Real.log y))
        (Ioi 0) :=
      (f.continuous.comp_continuousOn hnn).mul ((continuous_cutoffFn R).comp_continuousOn hlog)
    exact hprod.congr fun y (hy : 0 < y) ↦ by
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    refine (hg_left.union_of_isOpen hg_right isOpen_Iio isOpen_Ioi).mono fun y _ ↦ ?_
    by_cases hlt : y < Real.exp (-(R + 1))
    · exact Or.inl hlt
    · exact Or.inr ((Real.exp_pos _).trans_le (not_lt.mp hlt))
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg_cont ε hε
  refine ⟨P, fun x ↦ ?_⟩
  have hy_mem : Real.exp (-(x : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr x.coe_nonneg)⟩
  have hgx : g (Real.exp (-(x : ℝ))) = f x * cutoffFn R x := by
    dsimp only [g]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Real.exp_pos _) h), Real.log_exp, neg_neg,
      Real.toNNReal_coe]
  simpa only [hgx, Real.dist_eq] using hP _ hy_mem

private lemma abs_integral_sub_integral_poly_le
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (f : ℝ≥0 →ᵇ ℝ) (P : ℝ[X])
    {R ε : ℝ} (_hε : 0 < ε)
    (hP : ∀ x : ℝ≥0, |P.eval (Real.exp (-(x : ℝ))) - f x * cutoffFn R x| < ε) :
    |∫ x : ℝ≥0, f x ∂ν - ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂ν| ≤
      max ‖f‖ 1 * ν.real (Metric.closedBall (0 : ℝ≥0) R)ᶜ + ε := by
  set M : ℝ := max ‖f‖ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  set S : Set ℝ≥0 := (Metric.closedBall (0 : ℝ≥0) R)ᶜ
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
  have hint_P : Integrable (fun x : ℝ≥0 ↦ P.eval (Real.exp (-(x : ℝ)))) ν := by
    have h1 : Integrable (fun x : ℝ≥0 ↦ P.eval (Real.exp (-(x : ℝ))) - f x * cutoffFn R x) ν :=
      Integrable.of_bound
        ((P.continuous.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)).sub
          (f.continuous.mul ((continuous_cutoffFn R).comp NNReal.continuous_coe))
          ).aestronglyMeasurable ε (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]; exact (hP x).le)
    have h2 : Integrable (fun x : ℝ≥0 ↦ f x * cutoffFn R x) ν :=
      Integrable.of_bound
        ((f.continuous.mul ((continuous_cutoffFn R).comp NNReal.continuous_coe)
          ).aestronglyMeasurable)
        M (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoffFn_nonneg R x)]
          calc |f x| * cutoffFn R x ≤ ‖f‖ * 1 :=
                mul_le_mul (f.norm_coe_le_norm x) (cutoffFn_le_one R x) (cutoffFn_nonneg R x)
                  (norm_nonneg f)
            _ ≤ M := by rw [mul_one]; exact le_max_left _ _)
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ sub_add_cancel _ _)
  have hint_ind : Integrable (fun x : ℝ≥0 ↦ S.indicator (fun _ ↦ M) x + ε) ν :=
    ((integrable_const M).indicator hS_meas).add (integrable_const ε)
  have hpt : ∀ x : ℝ≥0, |f x - P.eval (Real.exp (-(x : ℝ)))| ≤
      S.indicator (fun _ ↦ M) x + ε := fun x ↦ by
    have htri : |f x - P.eval (Real.exp (-(x : ℝ)))| ≤
        |f x * (1 - cutoffFn R x)| + |P.eval (Real.exp (-(x : ℝ))) - f x * cutoffFn R x| := by
      have hid : f x - P.eval (Real.exp (-(x : ℝ))) =
          f x * (1 - cutoffFn R x) - (P.eval (Real.exp (-(x : ℝ))) - f x * cutoffFn R x) := by
        ring
      rw [hid]
      exact abs_sub _ _
    refine htri.trans (add_le_add ?_ (hP x).le)
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (cutoffFn_le_one R x))]
      calc |f x| * (1 - cutoffFn R x) ≤ ‖f‖ * 1 :=
            mul_le_mul (f.norm_coe_le_norm x) (by linarith [cutoffFn_nonneg R x])
              (sub_nonneg.mpr (cutoffFn_le_one R x)) (norm_nonneg f)
        _ ≤ M := by rw [mul_one]; exact le_max_left _ _
    · rw [indicator_of_notMem hxS]
      have hxR : (x : ℝ) ≤ R := by
        have hball : x ∈ Metric.closedBall (0 : ℝ≥0) R := not_not.mp hxS
        simpa [Metric.mem_closedBall, NNReal.dist_eq] using hball
      rw [cutoffFn_eq_one hxR, sub_self, mul_zero, abs_zero]
  have hf_int : Integrable (fun x : ℝ≥0 ↦ f x) ν :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  calc |∫ x : ℝ≥0, f x ∂ν - ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂ν|
      = |∫ x : ℝ≥0, (f x - P.eval (Real.exp (-(x : ℝ)))) ∂ν| := by
        rw [integral_sub hf_int hint_P]
    _ ≤ ∫ x : ℝ≥0, |f x - P.eval (Real.exp (-(x : ℝ)))| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ≥0, (S.indicator (fun _ ↦ M) x + ε) ∂ν :=
        integral_mono (hf_int.sub hint_P).abs hint_ind hpt
    _ = M * ν.real S + ε := by
        rw [integral_add ((integrable_const M).indicator hS_meas) (integrable_const ε),
          integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm,
          integral_const, probReal_univ, one_smul]

/-- **Lévy continuity theorem for Laplace transforms on $\mathbb{R}_{\ge 0}$**: if a net of
probability measures $(\mu_i)_{i \in \iota}$ on $\mathbb{R}_{\ge 0}$ has pointwise convergent
Laplace transforms $\mathcal{L}_{\mu_i}(t) \to \mathcal{L}_\mu(t)$ for every $t \ge 0$, then
$\mu_i \to \mu$ weakly in `ProbabilityMeasure ℝ≥0`. -/
theorem tendsto_probabilityMeasure_of_tendsto_laplaceTransform
    {ι : Type*} {F : Filter ι} (μs : ι → ProbabilityMeasure ℝ≥0) (μ : ProbabilityMeasure ℝ≥0)
    (hlap : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i ↦ TauCeti.laplaceTransform (μs i : Measure ℝ≥0) t) F
        (𝓝 (TauCeti.laplaceTransform (μ : Measure ℝ≥0) t))) :
    Tendsto μs F (𝓝 μ) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := max ‖f‖ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hcont0 : ContinuousWithinAt (TauCeti.laplaceTransform (μ : Measure ℝ≥0)) (Ici 0) 0 :=
    TauCeti.continuousOn_Ici_laplaceTransform (μ : Measure ℝ≥0) 0 (mem_Ici.mpr le_rfl)
  have hlap0 : TauCeti.laplaceTransform (μ : Measure ℝ≥0) 0 = 1 := by
    rw [TauCeti.laplaceTransform_zero, probReal_univ]
  have hev0 : ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      1 - TauCeti.laplaceTransform (μ : Measure ℝ≥0) t < ε / (32 * M) := by
    have hnhds := (Metric.tendsto_nhds.mp hcont0) (ε / (32 * M)) (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    refine ⟨δ, hδ_pos, fun t ht0 htδ ↦ ?_⟩
    have hdist : dist t 0 < δ := by
      simpa [Real.dist_eq, abs_of_nonneg ht0] using htδ
    have hres := hδ hdist (mem_Ici.mpr ht0)
    rw [hlap0, Real.dist_eq] at hres
    linarith [(abs_lt.mp hres).1]
  obtain ⟨δ, hδ_pos, hδ⟩ := hev0
  let lam0 : ℝ := δ / 2
  have hlam0_pos : 0 < lam0 := half_pos hδ_pos
  have hμ_gap : 1 - TauCeti.laplaceTransform (μ : Measure ℝ≥0) lam0 < ε / (32 * M) :=
    hδ lam0 hlam0_pos.le (by dsimp only [lam0]; linarith)
  let R : ℝ := max 1 (1 / lam0)
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hexp_half : Real.exp (-(lam0 * R)) ≤ 1 / 2 := by
    have h1 : 1 ≤ lam0 * R := by
      have hR_ge : 1 / lam0 ≤ R := le_max_right _ _
      calc 1 = lam0 * (1 / lam0) := by field_simp [hlam0_pos.ne']
        _ ≤ lam0 * R := mul_le_mul_of_nonneg_left hR_ge hlam0_pos.le
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-(lam0 * R)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hexp1
  have htail_bound : ∀ (ν : Measure ℝ≥0) [IsProbabilityMeasure ν],
      ν.real (Metric.closedBall (0 : ℝ≥0) R)ᶜ ≤
        2 * (1 - TauCeti.laplaceTransform ν lam0) := fun ν _ ↦ by
    have hm := TauCeti.measure_compl_closedBall_le_sub_laplaceTransform_div ν hlam0_pos hR_pos
    rw [probReal_univ] at hm
    have hden_pos : 0 < 1 - Real.exp (-(lam0 * R)) := by linarith
    have hreal : ν.real (Metric.closedBall (0 : ℝ≥0) R)ᶜ ≤
        (1 - TauCeti.laplaceTransform ν lam0) / (1 - Real.exp (-(lam0 * R))) := by
      rw [Measure.real, ← ENNReal.ofReal_le_ofReal_iff (div_nonneg
        (by
          have hle : TauCeti.laplaceTransform ν lam0 ≤ 1 := by
            rw [← probReal_univ (μ := ν), ← TauCeti.laplaceTransform_zero]
            exact (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform ν).antitoneOn
              (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlam0_pos.le) hlam0_pos.le
          linarith) hden_pos.le),
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
      exact hm
    calc ν.real (Metric.closedBall (0 : ℝ≥0) R)ᶜ
        ≤ (1 - TauCeti.laplaceTransform ν lam0) / (1 - Real.exp (-(lam0 * R))) := hreal
      _ ≤ (1 - TauCeti.laplaceTransform ν lam0) / (1 / 2) :=
          div_le_div_of_nonneg_left
            (by
              have hle : TauCeti.laplaceTransform ν lam0 ≤ 1 := by
                rw [← probReal_univ (μ := ν), ← TauCeti.laplaceTransform_zero]
                exact (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform ν).antitoneOn
                  (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlam0_pos.le) hlam0_pos.le
              linarith)
            (by positivity) (by linarith)
      _ = 2 * (1 - TauCeti.laplaceTransform ν lam0) := by ring
  obtain ⟨P, hP⟩ := exists_polynomial_cutoff_approx f R (ε := ε / 16) (by positivity)
  have hμ_approx :
      |∫ x : ℝ≥0, f x ∂(μ : Measure ℝ≥0) -
        ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μ : Measure ℝ≥0)| < ε / 8 := by
    calc |∫ x : ℝ≥0, f x ∂(μ : Measure ℝ≥0) -
          ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μ : Measure ℝ≥0)|
        ≤ M * (μ : Measure ℝ≥0).real (Metric.closedBall (0 : ℝ≥0) R)ᶜ + ε / 16 :=
          abs_integral_sub_integral_poly_le (μ : Measure ℝ≥0) f P (by positivity) hP
      _ ≤ M * (2 * (1 - TauCeti.laplaceTransform (μ : Measure ℝ≥0) lam0)) + ε / 16 := by
          gcongr; exact htail_bound _
      _ < M * (2 * (ε / (32 * M))) + ε / 16 := by
          gcongr
      _ = ε / 8 := by field_simp [hM_pos.ne']; ring
  have hev_lap : ∀ᶠ i in F,
      1 - TauCeti.laplaceTransform (μs i : Measure ℝ≥0) lam0 < ε / (32 * M) := by
    have hlim := (Metric.tendsto_nhds.mp (hlap lam0 hlam0_pos.le))
      (ε / (32 * M) - (1 - TauCeti.laplaceTransform (μ : Measure ℝ≥0) lam0)) (by linarith)
    filter_upwards [hlim] with i hi
    rw [Real.dist_eq] at hi
    linarith [(abs_lt.mp hi).1]
  have hev_poly : ∀ᶠ i in F,
      |∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μs i : Measure ℝ≥0) -
        ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μ : Measure ℝ≥0)| < ε / 4 := by
    have hlim := (Metric.tendsto_nhds.mp (tendsto_integral_polynomial_exp_neg μs μ hlap P))
      (ε / 4) (by positivity)
    filter_upwards [hlim] with i hi
    simpa only [Real.dist_eq] using hi
  filter_upwards [hev_lap, hev_poly] with i hi_gap hi_poly
  have hi_approx :
      |∫ x : ℝ≥0, f x ∂(μs i : Measure ℝ≥0) -
        ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μs i : Measure ℝ≥0)| < ε / 8 := by
    calc |∫ x : ℝ≥0, f x ∂(μs i : Measure ℝ≥0) -
          ∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μs i : Measure ℝ≥0)|
        ≤ M * (μs i : Measure ℝ≥0).real (Metric.closedBall (0 : ℝ≥0) R)ᶜ + ε / 16 :=
          abs_integral_sub_integral_poly_le (μs i : Measure ℝ≥0) f P (by positivity) hP
      _ ≤ M * (2 * (1 - TauCeti.laplaceTransform (μs i : Measure ℝ≥0) lam0)) + ε / 16 := by
          gcongr; exact htail_bound _
      _ < M * (2 * (ε / (32 * M))) + ε / 16 := by
          gcongr
      _ = ε / 8 := by field_simp [hM_pos.ne']; ring
  rw [Real.dist_eq]
  have hμ_symm : |∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μ : Measure ℝ≥0) -
      ∫ x : ℝ≥0, f x ∂(μ : Measure ℝ≥0)| < ε / 8 := by
    rwa [abs_sub_comm]
  have htri1 := abs_sub_le
    (∫ x : ℝ≥0, f x ∂(μs i : Measure ℝ≥0))
    (∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μs i : Measure ℝ≥0))
    (∫ x : ℝ≥0, f x ∂(μ : Measure ℝ≥0))
  have htri2 := abs_sub_le
    (∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μs i : Measure ℝ≥0))
    (∫ x : ℝ≥0, P.eval (Real.exp (-(x : ℝ))) ∂(μ : Measure ℝ≥0))
    (∫ x : ℝ≥0, f x ∂(μ : Measure ℝ≥0))
  linarith

/-! ### 2. Canonical Positive Limit Laws on `ℝ≥0` -/

/-- The one-sided positive $\alpha$-stable distribution on $\mathbb{R}_{\ge 0}$, defined via
Bernstein's theorem as the representing measure of the completely monotone Laplace transform
$u \mapsto \mathrm{e}^{-u^\alpha}$. -/
noncomputable def stableLawAlpha (α : ℝ) : Measure ℝ≥0 :=
  TauCeti.bernsteinMeasure (fun u ↦ Real.exp (-(u ^ α)))

/-- Definitional unfolding of `stableLawAlpha`. -/
lemma stableLawAlpha_def (α : ℝ) :
    stableLawAlpha α = TauCeti.bernsteinMeasure (fun u ↦ Real.exp (-(u ^ α))) := rfl

private lemma isContinuousCompletelyMonotoneOnIoi_exp_neg_rpow
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun u : ℝ ↦ Real.exp (-(u ^ α))) := by
  simpa only [neg_one_mul] using
    TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow zero_le_one hα0 hα1

/-- For $0 < \alpha \le 1$, `stableLawAlpha α` is a probability measure on $\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_stableLawAlpha {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsProbabilityMeasure (stableLawAlpha α) :=
  TauCeti.isProbabilityMeasure_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_exp_neg_rpow hα0.le hα1)
    (by simp [Real.zero_rpow hα0.ne'])

/-- For $0 < \alpha \le 1$ and $t \ge 0$, the Laplace transform of `stableLawAlpha α` at $t$ is
$\mathrm{e}^{-t^\alpha}$. -/
theorem laplaceTransform_stableLawAlpha {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.laplaceTransform (stableLawAlpha α) t = Real.exp (-(t ^ α)) :=
  TauCeti.laplaceTransform_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_exp_neg_rpow hα0.le hα1) ht

/-- The one-sided positive $\alpha$-stable law bundled as a `ProbabilityMeasure ℝ≥0`. -/
noncomputable def stableProbMeasureAlpha {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨stableLawAlpha α, isProbabilityMeasure_stableLawAlpha hα0 hα1⟩

@[simp]
lemma coe_stableProbMeasureAlpha {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (stableProbMeasureAlpha hα0 hα1 : Measure ℝ≥0) = stableLawAlpha α := rfl

/-- The positive limit law on $\mathbb{R}_{\ge 0}$ with Laplace transform
$u \mapsto (1 + u^\gamma)^{-c}$, constructed via Bernstein's theorem. -/
noncomputable def gammaDomainLaw (γ c : ℝ) : Measure ℝ≥0 :=
  TauCeti.bernsteinMeasure (fun u ↦ (1 + u ^ γ) ^ (-c))

/-- Definitional unfolding of `gammaDomainLaw`. -/
lemma gammaDomainLaw_def (γ c : ℝ) :
    gammaDomainLaw γ c = TauCeti.bernsteinMeasure (fun u ↦ (1 + u ^ γ) ^ (-c)) := rfl

/-- For $0 \le \gamma \le 1$ and $c \ge 0$, the function $u \mapsto (1 + u^\gamma)^{-c}$ is
continuous on $[0, \infty)$ and completely monotone on $(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_one_add_rpow_neg
    {γ c : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun u : ℝ ↦ (1 + u ^ γ) ^ (-c)) := by
  have h1 : TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ (t + 1) ^ (-c)) :=
    TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
      ((TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hc).isCompletelyMonotone_comp_add_const
        zero_lt_one)
  have h2 := h1.comp_isBernsteinFunction (TauCeti.isBernsteinFunction_rpow hγ0 hγ1)
  exact h2.congr fun u _ ↦ by dsimp only [Function.comp_apply]; rw [add_comm]

/-- For $0 < \gamma \le 1$ and $c \ge 0$, `gammaDomainLaw γ c` is a probability measure on
$\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_gammaDomainLaw
    {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) :
    IsProbabilityMeasure (gammaDomainLaw γ c) :=
  TauCeti.isProbabilityMeasure_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_one_add_rpow_neg hγ0.le hγ1 hc)
    (by simp [Real.zero_rpow hγ0.ne'])

/-- For $0 < \gamma \le 1$, $c \ge 0$, and $t \ge 0$, the Laplace transform of `gammaDomainLaw γ c`
at $t$ is $(1 + t^\gamma)^{-c}$. -/
theorem laplaceTransform_gammaDomainLaw
    {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.laplaceTransform (gammaDomainLaw γ c) t = (1 + t ^ γ) ^ (-c) :=
  TauCeti.laplaceTransform_bernsteinMeasure
    (isContinuousCompletelyMonotoneOnIoi_one_add_rpow_neg hγ0.le hγ1 hc) ht

/-- The $(1 + t^\gamma)^{-c}$ limit law bundled as a `ProbabilityMeasure ℝ≥0`. -/
noncomputable def gammaDomainProbMeasure
    {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨gammaDomainLaw γ c, isProbabilityMeasure_gammaDomainLaw hγ0 hγ1 hc⟩

@[simp]
lemma coe_gammaDomainProbMeasure
    {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) :
    (gammaDomainProbMeasure hγ0 hγ1 hc : Measure ℝ≥0) = gammaDomainLaw γ c := rfl

/-! ### 3. Tauberian Tail Asymptotics -/

private lemma integrableOn_exp_neg_mul_Ioi_pos {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x)) (Ioi 0) volume := by
  have h := ((integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x)) 0 hs).mpr
    (by simpa [mul_zero] using integrableOn_exp_neg_Ioi (0 : ℝ)))
  exact h.congr_fun (fun x _ ↦ by dsimp only; congr 1; ring) measurableSet_Ioi

private lemma integral_Ioi_exp_neg_mul_indicator_lt {s : ℝ} (hs : 0 < s) (y : ℝ≥0) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) *
        {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) (x, y) =
      (1 - Real.exp (-s * (y : ℝ))) / s := by
  have hrew : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-s * x) *
      {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) (x, y) =
      (Ioo (0 : ℝ) (y : ℝ)).indicator (fun x ↦ Real.exp (-s * x)) x := by
    intro x (hx : 0 < x)
    by_cases hxy : x < (y : ℝ)
    · have hp : (x, y) ∈ {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)} := hxy
      rw [indicator_of_mem hp, indicator_of_mem (s := Ioo (0 : ℝ) (y : ℝ)) ⟨hx, hxy⟩, mul_one]
    · have hnot : (x, y) ∉ {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)} := hxy
      rw [indicator_of_notMem hnot,
        indicator_of_notMem (s := Ioo (0 : ℝ) (y : ℝ)) (fun h ↦ hxy h.2), mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le y.coe_nonneg]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (y : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-s * t) / s) (Real.exp (-s * x)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -(Real.exp (-s * t))) (s * Real.exp (-s * x)) x := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t)) (-s * Real.exp (-s * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-s)).exp
      simpa [neg_mul] using hd1.fun_neg
    simpa [mul_div_cancel_left₀ _ hs.ne'] using hd.div_const s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma integrable_and_integral_exp_neg_mul_tail
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * μ.real (Ioi x.toNNReal)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * μ.real (Ioi x.toNNReal) =
        (1 - TauCeti.laplaceTransform μ s) / s := by
  let E : Set (ℝ × ℝ≥0) := {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_fst (NNReal.continuous_coe.measurable.comp measurable_snd)
  let F : ℝ × ℝ≥0 → ℝ := fun p ↦ Real.exp (-s * p.1) * E.indicator (fun _ ↦ (1 : ℝ)) p
  have hdom : Integrable (fun p : ℝ × ℝ≥0 ↦ Real.exp (-s * p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    (integrableOn_exp_neg_mul_Ioi_pos hs).integrable.comp_fst μ
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable).mul
      ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator hE)
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    refine hdom.mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp, mul_one]
    · rw [indicator_of_notMem hp, mul_zero]; exact Real.exp_nonneg _
  have h_inner_x : ∀ x ∈ Ioi (0 : ℝ),
      ∫ y : ℝ≥0, F (x, y) ∂μ = Real.exp (-s * x) * μ.real (Ioi x.toNNReal) := by
    intro x (hx : 0 < x)
    have hset : {y : ℝ≥0 | (x, y) ∈ E} = Ioi x.toNNReal := by
      ext y
      simp only [E, mem_ofPred_eq, mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx.le]
    have hfun : (fun y : ℝ≥0 ↦ F (x, y)) =
        fun y : ℝ≥0 ↦ Real.exp (-s * x) * (Ioi x.toNNReal).indicator (fun _ ↦ (1 : ℝ)) y := by
      ext y
      dsimp only [F]
      congr 1
      by_cases hy : y ∈ Ioi x.toNNReal
      · have hp : (x, y) ∈ E := by rwa [← hset] at hy
        rw [indicator_of_mem hp, indicator_of_mem hy]
      · have hp : (x, y) ∉ E := by rwa [← hset] at hy
        rw [indicator_of_notMem hp, indicator_of_notMem hy]
    simp_rw [hfun]
    rw [integral_const_mul, integral_indicator measurableSet_Ioi, setIntegral_const,
      smul_eq_mul, mul_one]
  refine ⟨?_, ?_⟩
  · have hleft_int : IntegrableOn (fun x : ℝ ↦ ∫ y : ℝ≥0, F (x, y) ∂μ) (Ioi 0) volume :=
      hF_int.integral_prod_left
    exact hleft_int.congr_fun h_inner_x measurableSet_Ioi
  · have hleft : ∫ p, F p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * μ.real (Ioi x.toNNReal) := by
      rw [integral_prod F hF_int]
      exact setIntegral_congr_fun measurableSet_Ioi h_inner_x
    have hright : ∫ p, F p ∂((volume.restrict (Ioi (0 : ℝ))).prod μ) =
        (1 - TauCeti.laplaceTransform μ s) / s := by
      rw [integral_prod_symm F hF_int]
      have hinner_y : ∀ y : ℝ≥0,
          ∫ x in Ioi (0 : ℝ), F (x, y) = (1 - Real.exp (-s * (y : ℝ))) / s := fun y ↦
        integral_Ioi_exp_neg_mul_indicator_lt hs y
      simp_rw [hinner_y]
      have hexp_int : Integrable (fun y : ℝ≥0 ↦ Real.exp (-s * (y : ℝ))) μ := by
        refine Integrable.of_bound
          ((Real.continuous_exp.comp
            (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable) 1
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        nlinarith [y.coe_nonneg]
      rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hexp_int,
        integral_const, probReal_univ, one_smul, TauCeti.laplaceTransform_apply]
      congr 2
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [neg_mul]
    rw [← hleft, hright]

/-- **Tauberian tail theorem for Laplace transforms on $\mathbb{R}_{\ge 0}$**: if $\mu$ is a
probability measure on $\mathbb{R}_{\ge 0}$ such that
$1 - \mathcal{L}_\mu(s) \sim c s^\beta$ as $s \to 0^+$ with $0 < \beta < 1$ and $c > 0$, then
$\mu((x, \infty)) \sim \frac{c}{\Gamma(1 - \beta)} x^{-\beta}$ as $x \to +\infty$. -/
theorem isEquivalent_tail_of_isEquivalent_one_sub_laplaceTransform
    {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {β c : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hlap : (fun s : ℝ ↦ 1 - TauCeti.laplaceTransform μ s) ~[𝓝[>] 0] (fun s ↦ c * s ^ β)) :
    (fun x : ℝ ↦ μ.real (Ioi x.toNNReal)) ~[atTop]
      (fun x ↦ c * x ^ (-β) / Real.Gamma (1 - β)) := by
  let u : ℝ → ℝ := fun x ↦ μ.real (Ioi x.toNNReal)
  have hanti : Antitone u := fun x y hxy ↦
    measureReal_mono (Ioi_subset_Ioi (Real.toNNReal_mono hxy))
  have hloc : LocallyIntegrableOn u (Ici (0 : ℝ)) volume :=
    hanti.locallyIntegrable.locallyIntegrableOn _
  have heq_lap : (fun s : ℝ ↦ ∫ x in Ioi 0, Real.exp (-s * x) * u x) ~[𝓝[>] 0]
      (fun s ↦ c * s ^ (-(1 - β)) * (fun _ : ℝ ↦ (1 : ℝ)) s⁻¹) := by
    have hdiv := hlap.div (Asymptotics.IsEquivalent.refl (u := fun s : ℝ ↦ s))
    refine (EventuallyEq.isEquivalent ?_).trans (hdiv.trans (EventuallyEq.isEquivalent ?_))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact (integrable_and_integral_exp_neg_mul_tail μ hs).2
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hpow : s ^ β / s = s ^ (-(1 - β)) := by
        have hsub : β - 1 = -(1 - β) := by ring
        rw [← Real.rpow_sub_one hs.ne', hsub]
      change (c * s ^ β) / s = c * s ^ (-(1 - β)) * 1
      rw [mul_div_assoc, hpow, mul_one]
  have heq_int : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, u t) ~[atTop]
      (fun T ↦ (c / Real.Gamma (1 - β + 1)) * T ^ (1 - β) * (fun _ : ℝ ↦ (1 : ℝ)) T) :=
    (Asymptotics.isSlowlyVarying_const zero_lt_one).isEquivalent_integral_of_isEquivalent_laplace
      (by linarith) hc hloc (fun s hs ↦ (integrable_and_integral_exp_neg_mul_tail μ hs).1)
      (fun _ _ ↦ measureReal_nonneg) heq_lap
  let SV1 : ℝ → ℝ := fun _ ↦ 1
  have heq_u :=
    (Asymptotics.isSlowlyVarying_const zero_lt_one
      ).isEquivalent_of_integral_isEquivalent_of_monotone
      (div_pos hc (Real.Gamma_pos_of_pos (by linarith))) (by linarith)
      (Or.inr (hanti.antitoneOn _)) hloc heq_int (L := SV1)
  refine heq_u.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ ?_))
  have h1β : 1 - β ≠ 0 := by linarith
  have hgam : Real.Gamma (1 - β + 1) = (1 - β) * Real.Gamma (1 - β) := Real.Gamma_add_one h1β
  have hexp : (1 - β) - 1 = -β := by ring
  dsimp only [SV1]
  rw [hgam, hexp]
  field_simp [h1β]

/-- Tauberian tail asymptotics for the one-sided positive $\alpha$-stable law ($0 < \alpha < 1$):
$\mathbb{P}(S_\alpha > x) \sim x^{-\alpha} / \Gamma(1 - \alpha)$ as $x \to +\infty$. -/
theorem isEquivalent_tail_stableLawAlpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun x : ℝ ↦ (stableLawAlpha α).real (Ioi x.toNNReal)) ~[atTop]
      (fun x ↦ x ^ (-α) / Real.Gamma (1 - α)) := by
  have : IsProbabilityMeasure (stableLawAlpha α) := isProbabilityMeasure_stableLawAlpha hα0 hα1.le
  have h_rpow : Tendsto (fun s : ℝ ↦ s ^ α) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa [Real.zero_rpow hα0.ne'] using
        (Real.continuous_rpow_const hα0.le).tendsto (0 : ℝ)),
       eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ Real.rpow_pos_of_pos hs α⟩
  have h_exp : (fun y : ℝ ↦ 1 - Real.exp (-y)) ~[𝓝[>] 0] (fun y : ℝ ↦ y) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) ↦ hy.ne')]
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1)
    refine hd.tendsto_slope_zero_right.congr' (eventually_mem_nhdsWithin.mono fun y _ ↦ ?_)
    simp [div_eq_inv_mul]
  have hlap : (fun s : ℝ ↦ 1 - TauCeti.laplaceTransform (stableLawAlpha α) s) ~[𝓝[>] 0]
      (fun s ↦ 1 * s ^ α) := by
    refine (EventuallyEq.isEquivalent ?_).trans
      ((h_exp.comp_tendsto h_rpow).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun s ↦ by
        simp [Function.comp_apply])))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [laplaceTransform_stableLawAlpha hα0 hα1.le hs.le]
    rfl
  simpa only [one_mul] using
    isEquivalent_tail_of_isEquivalent_one_sub_laplaceTransform hα0 hα1 zero_lt_one hlap

/-- Tauberian tail asymptotics for the $(1 + t^\gamma)^{-c}$ limit law
($0 < \gamma < 1$, $c > 0$):
$\mathbb{P}(Y_{\gamma, c} > x) \sim c x^{-\gamma} / \Gamma(1 - \gamma)$ as $x \to +\infty$. -/
theorem isEquivalent_tail_gammaDomainLaw
    {γ c : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 < c) :
    (fun x : ℝ ↦ (gammaDomainLaw γ c).real (Ioi x.toNNReal)) ~[atTop]
      (fun x ↦ c * x ^ (-γ) / Real.Gamma (1 - γ)) := by
  have : IsProbabilityMeasure (gammaDomainLaw γ c) :=
    isProbabilityMeasure_gammaDomainLaw hγ0 hγ1.le hc.le
  have h_rpow : Tendsto (fun s : ℝ ↦ s ^ γ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa [Real.zero_rpow hγ0.ne'] using
        (Real.continuous_rpow_const hγ0.le).tendsto (0 : ℝ)),
       eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ Real.rpow_pos_of_pos hs γ⟩
  have h_pow : (fun y : ℝ ↦ 1 - (1 + y) ^ (-c)) ~[𝓝[>] 0] (fun y : ℝ ↦ c * y) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) ↦ mul_ne_zero hc.ne' hy.ne')]
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - (1 + y) ^ (-c)) c 0 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      have h2 := h1.rpow_const (p := -c) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
      simpa using h2.const_sub 1
    have hlim := hd.tendsto_slope_zero_right.div_const c
    rw [div_self hc.ne'] at hlim
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun y _ ↦ ?_)
    simp [mul_comm c y, div_eq_inv_mul, mul_assoc]
  have hlap : (fun s : ℝ ↦ 1 - TauCeti.laplaceTransform (gammaDomainLaw γ c) s) ~[𝓝[>] 0]
      (fun s ↦ c * s ^ γ) := by
    refine (EventuallyEq.isEquivalent ?_).trans
      ((h_pow.comp_tendsto h_rpow).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun s ↦ by
        simp [Function.comp_apply])))
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [laplaceTransform_gammaDomainLaw hγ0 hγ1.le hc.le hs.le]
    rfl
  exact isEquivalent_tail_of_isEquivalent_one_sub_laplaceTransform hγ0 hγ1 hc hlap

end Papers.arxiv_2501_02277
