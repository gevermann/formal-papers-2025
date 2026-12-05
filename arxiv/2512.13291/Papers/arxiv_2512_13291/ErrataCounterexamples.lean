module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.Solutions

import Papers.arxiv_2512_13291.QuenchingCriteria
import Papers.arxiv_2512_13291.WellPosedness
import Papers.arxiv_2512_13291.SimultaneousRates
import Papers.arxiv_2512_13291.SimultaneousLogRates

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Counterexamples to Source Discrepancies in Theorems 1.1(iii) and 1.4(ii)–(iv)

Rigorous counterexamples on genuine carriers for the source discrepancies in
`quenching_system_with_extra_terms_251021.tex`
(`arXiv:2512.13291v1`):

1. `Papers.arxiv_2512_13291.theorem1_4_case_ii_printed_log_exponent_false`,
   `Papers.arxiv_2512_13291.theorem1_4_case_ii_printed_rate_false`, and
   `Papers.arxiv_2512_13291.theorem1_4_case_iii_printed_rate_false`:
   In Theorem 1.4(ii) (`lema.qrate.sim`), for $p - \beta > 1 = q - \alpha$, the paper prints
   the logarithmic exponent $\frac{-p}{(1 - p - \beta)(1 + \alpha)}$ for $u(x_u(t), t)$ instead
   of $\frac{p}{(p - 1 - \beta)(1 + \alpha)} = \frac{-p}{(1 - p + \beta)(1 + \alpha)}$.
   Mistyping $1 - p + \beta$ as $1 - p - \beta$ produces the strictly smaller positive
   logarithmic exponent $\frac{p}{(p - 1 + \beta)(1 + \alpha)} = 1/2$ rather than $3/2$ at
   $(p, q, \alpha, \beta) = (3, 2, 1, 1)$ (symmetrically, in Theorem 1.4(iii) for
   $p - \beta = 1 < q - \alpha$, $1 - q + \alpha$ is mistyped as $1 - q - \alpha$ in the
   $v$-rate). Here `theorem1_4_case_ii_printed_log_exponent_false` refutes asymptotic equivalence
   at $T = 1/2$, while the PDE-carrier theorems `theorem1_4_case_ii_printed_rate_false` and
   `theorem1_4_case_iii_printed_rate_false` construct explicit quenching classical solutions on
   `smallBall1D` with `gauss1D` refuting the printed Theorem 1.4(ii)–(iii) rates.

2. `Papers.arxiv_2512_13291.theorem1_1_iii_unrestricted_stationary_monotonicity_false`:
   In Theorem 1.1(iii) (`teo.estacionarias`), the paper claims that if $(w_1, z_1)$ and $(w_2, z_2)$
   are arbitrary stationary solutions for $(\lambda_1, \mu_1)$ and $(\lambda_2, \mu_2)$ with
   $\lambda_1 \le \lambda_2$ and $\mu_1 \le \mu_2$, then $w_1 \ge w_2$ and $z_1 \ge z_2$ on
   $\overline{\Omega}$, omitting the assumption that $(w_1, z_1)$ is the maximal stationary
   solution. On an open 1D ball $\Omega = B_R(0) \subset \mathbb{R}^1$ with normalized Gaussian
   kernel $J_1$ and $p = q = \alpha = \beta = 1$, we construct explicit $\lambda = \mu > 0$ and
   two distinct positive stationary solutions $(w_1, w_1)$ and $(w_2, w_2)$ for the same
   $(\lambda, \lambda)$ satisfying $w_1(x) < w_2(x)$ for every $x \in \overline{\Omega}$.

3. `Papers.arxiv_2512_13291.theorem1_4_case_iv_printed_exponent_false` and
   `Papers.arxiv_2512_13291.theorem1_4_case_iv_printed_rate_false`:
   In Theorem 1.4(iv) (`lema.qrate.sim`), for $p - \beta = 1 = q - \alpha$, the paper prints
   the quenching exponents $\frac{\lambda}{\lambda + \mu}$ and $\frac{\mu}{\lambda + \mu}$
   instead of $\frac{\lambda}{(1 + \alpha)\lambda + (1 + \beta)\mu}$ and
   $\frac{\mu}{(1 + \alpha)\lambda + (1 + \beta)\mu}$ (missing the factors $q = 1 + \alpha$ and
   $p = 1 + \beta$ from integrating $u_t \sim -u^{-(\alpha + p\mu/\lambda)}$). Here
   `theorem1_4_case_iv_printed_exponent_false` refutes asymptotic equivalence of $(T - t)^{1/4}$
   and $(T - t)^{1/2}$ at $T = 1/4$, while `theorem1_4_case_iv_printed_rate_false` constructs a
   genuine quenching classical solution $(u, v)$ on `smallBall1D` with `gauss1D`,
   $(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 2, 2, 1, 1)$, and constant positive initial
   data $(1/4, 1/4)$ via `afjWellPosedness` and `finite_time_quenching_of_small_point`, whose
   true rate $(T - t)^{1/4}$ violates the printed rate $(T - t)^{1/2}$.

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex`
  (`arXiv:2512.13291v1`): Theorem 1.1(iii) (`teo.estacionarias`, line 167), Theorem 1.4(ii)
  (`lema.qrate.sim`, lines 241–248 and lines 958–967), Theorem 1.4(iii) (`lema.qrate.sim`,
  lines 250–257 and line 973), and Theorem 1.4(iv) (`lema.qrate.sim`, lines 259–266 and
  line 975).

## Formalization Notes

See `Papers/arxiv_2512_13291/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Shared 1D Gaussian Ball Setup and Asymptotic Helpers -/

section CounterexampleSetup

/-- Standard normalized Gaussian kernel $J_1$ in dimension $1$. -/
private def gauss1D : EuclideanSpace ℝ (Fin 1) → ℝ :=
  gaussianKernel (N := 1) 1

private lemma gauss1D_isNonlocal : IsNonlocalKernel gauss1D :=
  isNonlocalKernel_gaussian (N := 1) zero_lt_one

/-- Positivity radius $\delta_0 > 0$ on which $J_1 > 0$. -/
private def gaussPosRadius : ℝ :=
  Classical.choose gauss1D_isNonlocal.exists_ball_pos

private lemma gaussPosRadius_pos : 0 < gaussPosRadius :=
  (Classical.choose_spec gauss1D_isNonlocal.exists_ball_pos).1

private lemma gauss1D_pos_on_ball {s : EuclideanSpace ℝ (Fin 1)}
    (hs : s ∈ Metric.ball 0 gaussPosRadius) : 0 < gauss1D s :=
  (Classical.choose_spec gauss1D_isNonlocal.exists_ball_pos).2 s hs

/-- Open 1D ball $\Omega = B_{\delta_0 / 4}(0) \subset \mathbb{R}^1$ admissible for the system. -/
private def smallBall1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.ball 0 (gaussPosRadius / 4)

private lemma smallBall1D_isNonlocal : IsNonlocalDomain smallBall1D :=
  isNonlocalDomain_ball Nat.zero_lt_one 0 (div_pos gaussPosRadius_pos (by norm_num))

private lemma asympEquiv_neg_of_asympEquiv {T : ℝ} {trueRate printedRate actual : ℝ → ℝ}
    (htrue : AsympEquiv T trueRate actual) (hneq : ¬ AsympEquiv T trueRate printedRate) :
    ¬ AsympEquiv T printedRate actual :=
  fun h ↦ hneq (htrue.trans h.symm)

private lemma exists_smallBall1D_quenches_of_params {lam mu p q alpha beta : ℝ}
    (hp : IsPosParams lam mu p q alpha beta) :
    ∃ (u₀ v₀ : C(closure smallBall1D, ℝ)) (T_fin : ℝ) (u v : ℝ → C(closure smallBall1D, ℝ)),
      IsClassicalSolution smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
        lam mu p q alpha beta u₀ v₀ (T_fin : WithTop ℝ) u v ∧
      Quenches T_fin u v := by
  let : CompactSpace (closure smallBall1D) := smallBall1D_isNonlocal.compactSpace_closure
  let x₀ : closure smallBall1D :=
    ⟨0, subset_closure (Metric.mem_ball_self (div_pos gaussPosRadius_pos (by norm_num)))⟩
  let c : ℝ := min (1 / 4) (min ((mu / 2) ^ (1 / q)) ((lam / 2) ^ (1 / p)))
  have hc_pos : 0 < c := lt_min (by norm_num)
    (lt_min (Real.rpow_pos_of_pos (half_pos hp.mu_pos) _)
      (Real.rpow_pos_of_pos (half_pos hp.lam_pos) _))
  have hc_le1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let u₀ : C(closure smallBall1D, ℝ) := ContinuousMap.const _ c
  let v₀ : C(closure smallBall1D, ℝ) := u₀
  have hnorm_u : ‖u₀‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro y
    simp [u₀, Real.norm_of_nonneg hc_pos.le, hc_le1]
  have hmax_u : max 1 ‖u₀‖ = 1 := max_eq_left hnorm_u
  have hu₀_small : u₀ x₀ ≤ (mu / ((max 1 ‖v₀‖) ^ (1 + beta) + 1)) ^ (1 / q) := by
    rw [hmax_u, Real.one_rpow]
    norm_num
    rw [← one_div]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hv₀_small : v₀ x₀ ≤ (lam / ((max 1 ‖u₀‖) ^ (1 + alpha) + 1)) ^ (1 / p) := by
    rw [hmax_u, Real.one_rpow]
    norm_num
    rw [← one_div]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hwp := (afjWellPosednessHypothesis_iff smallBall1D gauss1D lam mu p q alpha beta).mp
    (afjWellPosedness smallBall1D gauss1D lam mu p q alpha beta)
  obtain ⟨T, u, v, hsol, hdich, -⟩ :=
    hwp smallBall1D_isNonlocal gauss1D_isNonlocal hp u₀ v₀ (fun _ ↦ ⟨hc_pos, hc_pos⟩)
  have hT_le := (finite_time_quenching_of_small_point smallBall1D_isNonlocal gauss1D_isNonlocal
    hp zero_lt_one x₀ hu₀_small hv₀_small hsol).2.2
  rcases hdich with rfl | ⟨T_fin, rfl, hq⟩
  · simp at hT_le
  · exact ⟨u₀, v₀, T_fin, u, v, hsol, hq⟩

end CounterexampleSetup

/-! ### Discrepancy 1: Logarithmic Quenching Exponents in Theorem 1.4(ii)–(iii) -/

section DiscrepancyTheorem14CaseII

private lemma not_asympEquiv_case_ii_of_pos {T : ℝ} :
    ¬ AsympEquiv T
      (fun t ↦ (T - t) ^ ((1 : ℝ) / (1 + 1)) *
        |Real.log (T - t)| ^ ((3 : ℝ) / ((3 - 1 - 1) * (1 + 1))))
      (fun t ↦ (T - t) ^ ((1 : ℝ) / (1 + 1)) *
        |Real.log (T - t)| ^ (-(3 : ℝ) / ((1 - 3 - 1) * (1 + 1)))) := by
  rw [asympEquiv_iff]
  rintro ⟨C₁, hC₁, C₂, _, t₀, ht₀, hbound⟩
  let δ : ℝ := min ((T - t₀) / 2) (Real.exp (-(C₁⁻¹ + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith [ht₀.2]) (Real.exp_pos _)
  have hδ_le_half : δ ≤ (T - t₀) / 2 := min_le_left _ _
  have hδ_le_exp : δ ≤ Real.exp (-(C₁⁻¹ + 1)) := min_le_right _ _
  let t : ℝ := T - δ
  have ht_mem : t ∈ Set.Ico t₀ T := ⟨by linarith [ht₀.2], by linarith⟩
  have hsub_eq : T - t = δ := by simp [t]
  have hlog_le : Real.log δ ≤ -(C₁⁻¹ + 1) := by
    calc Real.log δ
        ≤ Real.log (Real.exp (-(C₁⁻¹ + 1))) := Real.log_le_log hδ_pos hδ_le_exp
      _ = -(C₁⁻¹ + 1) := Real.log_exp _
  have hinv_pos : 0 < C₁⁻¹ := inv_pos.mpr hC₁
  have hlog_neg : Real.log δ < 0 := by linarith
  have habs_log : |Real.log δ| = -Real.log δ := abs_of_neg hlog_neg
  have hL_ge : C₁⁻¹ + 1 ≤ |Real.log δ| := by linarith
  have hL_pos : 0 < |Real.log δ| := by linarith
  have hexp_true : (3 : ℝ) / ((3 - 1 - 1) * (1 + 1)) = (1 : ℝ) / (1 + 1) + 1 := by norm_num
  have hexp_print : -(3 : ℝ) / ((1 - 3 - 1) * (1 + 1)) = (1 : ℝ) / (1 + 1) := by norm_num
  have h1 := (hbound t ht_mem).1
  rw [hsub_eq, hexp_true, hexp_print, Real.rpow_add hL_pos, Real.rpow_one] at h1
  have hfac_pos : 0 < δ ^ ((1 : ℝ) / (1 + 1)) * |Real.log δ| ^ ((1 : ℝ) / (1 + 1)) :=
    mul_pos (Real.rpow_pos_of_pos hδ_pos _) (Real.rpow_pos_of_pos hL_pos _)
  have hcancel : C₁ * |Real.log δ| ≤ 1 := by
    nlinarith [show C₁ * (δ ^ ((1 : ℝ) / (1 + 1)) *
        (|Real.log δ| ^ ((1 : ℝ) / (1 + 1)) * |Real.log δ|)) =
        (δ ^ ((1 : ℝ) / (1 + 1)) * |Real.log δ| ^ ((1 : ℝ) / (1 + 1))) *
          (C₁ * |Real.log δ|) by ring]
  have h1_lt : 1 < C₁ * |Real.log δ| := by
    calc (1 : ℝ) = C₁ * C₁⁻¹ := (mul_inv_cancel₀ hC₁.ne').symm
      _ < C₁ * (C₁⁻¹ + 1) := mul_lt_mul_of_pos_left (by linarith) hC₁
      _ ≤ C₁ * |Real.log δ| := mul_le_mul_of_nonneg_left hL_ge hC₁.le
  linarith

/-- Counterexample to the printed logarithmic exponent in Theorem 1.4(ii) (`lema.qrate.sim`):
for admissible parameters $(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 3, 2, 1, 1)$ satisfying
$p - \beta = 2 > 1 = q - \alpha$ and $T = 1/2$, the true rate
$(T - t)^{\frac{1}{1+\alpha}} |\log(T - t)|^{\frac{p}{(p - 1 - \beta)(1 + \alpha)}}$
and the printed rate
$(T - t)^{\frac{1}{1+\alpha}} |\log(T - t)|^{\frac{-p}{(1 - p - \beta)(1 + \alpha)}}$
are not asymptotically equivalent as $t \nearrow T$. -/
theorem theorem1_4_case_ii_printed_log_exponent_false :
    let lam : ℝ := 1
    let mu : ℝ := 1
    let p : ℝ := 3
    let q : ℝ := 2
    let alpha : ℝ := 1
    let beta : ℝ := 1
    let T : ℝ := 1 / 2
    let trueRate : ℝ → ℝ := fun t ↦
      (T - t) ^ ((1 : ℝ) / (1 + alpha)) *
        |Real.log (T - t)| ^ (p / ((p - 1 - beta) * (1 + alpha)))
    let printedRate : ℝ → ℝ := fun t ↦
      (T - t) ^ ((1 : ℝ) / (1 + alpha)) *
        |Real.log (T - t)| ^ (-p / ((1 - p - beta) * (1 + alpha)))
    IsPosParams lam mu p q alpha beta ∧
    1 < p - beta ∧
    q - alpha = 1 ∧
    0 < T ∧
    ¬ AsympEquiv T trueRate printedRate := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, by norm_num, not_asympEquiv_case_ii_of_pos⟩
  exact (isPosParams_iff 1 1 3 2 1 1).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- PDE-carrier counterexample to the printed $u$-component rate in Theorem 1.4(ii)
(`lema.qrate.sim`): on `smallBall1D` with Gaussian kernel `gauss1D` and admissible parameters
$(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 3, 2, 1, 1)$ ($p - \beta = 2 > 1 = q - \alpha$),
there exists a quenching classical solution $(u, v)$ on $[0, T_{\mathrm{fin}})$ whose spatial
minimum $u(x_u(t), t)$ is not asymptotically equivalent to the printed rate
$(T_{\mathrm{fin}} - t)^{\frac{1}{1 + \alpha}}
  |\log(T_{\mathrm{fin}} - t)|^{\frac{-p}{(1 - p - \beta)(1 + \alpha)}}$. -/
theorem theorem1_4_case_ii_printed_rate_false :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (J : EuclideanSpace ℝ (Fin 1) → ℝ)
      (lam mu p q alpha beta : ℝ) (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ)
      (u v : ℝ → C(closure Ω, ℝ)) (hΩ : IsNonlocalDomain Ω),
      IsNonlocalKernel J ∧
      IsPosParams lam mu p q alpha beta ∧
      1 < p - beta ∧
      q - alpha = 1 ∧
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
        (T_fin : WithTop ℝ) u v ∧
      Quenches T_fin u v ∧
      let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
      ¬ AsympEquiv T_fin
        (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + alpha)) *
          |Real.log (T_fin - t)| ^ (-p / ((1 - p - beta) * (1 + alpha))))
        (fun t ↦ u t (x_u t)) := by
  have hp : IsPosParams 1 1 3 2 1 1 := (isPosParams_iff 1 1 3 2 1 1).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨u₀, v₀, T_fin, u, v, hsol, hq⟩ := exists_smallBall1D_quenches_of_params hp
  have hrate := (simultaneous_quenching_rate_case_ii smallBall1D_isNonlocal gauss1D_isNonlocal
    hp hsol hq (by norm_num) (by norm_num)).1
  dsimp only at hrate
  refine ⟨smallBall1D, gauss1D, 1, 1, 3, 2, 1, 1, u₀, v₀, T_fin, u, v,
    smallBall1D_isNonlocal, gauss1D_isNonlocal, hp, by norm_num, by norm_num, hsol, hq, ?_⟩
  exact asympEquiv_neg_of_asympEquiv hrate not_asympEquiv_case_ii_of_pos

/-- PDE-carrier counterexample to the printed $v$-component rate in Theorem 1.4(iii)
(`lema.qrate.sim`): on `smallBall1D` with Gaussian kernel `gauss1D` and admissible parameters
$(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 2, 3, 1, 1)$ ($p - \beta = 1 < 2 = q - \alpha$),
there exists a quenching classical solution $(u, v)$ on $[0, T_{\mathrm{fin}})$ whose spatial
minimum $v(x_v(t), t)$ is not asymptotically equivalent to the printed rate
$(T_{\mathrm{fin}} - t)^{\frac{1}{1 + \beta}}
  |\log(T_{\mathrm{fin}} - t)|^{\frac{-q}{(1 - q - \alpha)(1 + \beta)}}$. -/
theorem theorem1_4_case_iii_printed_rate_false :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (J : EuclideanSpace ℝ (Fin 1) → ℝ)
      (lam mu p q alpha beta : ℝ) (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ)
      (u v : ℝ → C(closure Ω, ℝ)) (hΩ : IsNonlocalDomain Ω),
      IsNonlocalKernel J ∧
      IsPosParams lam mu p q alpha beta ∧
      p - beta = 1 ∧
      1 < q - alpha ∧
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
        (T_fin : WithTop ℝ) u v ∧
      Quenches T_fin u v ∧
      let x_v : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (v t)
      ¬ AsympEquiv T_fin
        (fun t ↦ (T_fin - t) ^ ((1 : ℝ) / (1 + beta)) *
          |Real.log (T_fin - t)| ^ (-q / ((1 - q - alpha) * (1 + beta))))
        (fun t ↦ v t (x_v t)) := by
  have hp : IsPosParams 1 1 2 3 1 1 := (isPosParams_iff 1 1 2 3 1 1).mpr
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨u₀, v₀, T_fin, u, v, hsol, hq⟩ := exists_smallBall1D_quenches_of_params hp
  have hrate := (simultaneous_quenching_rate_case_iii smallBall1D_isNonlocal gauss1D_isNonlocal
    hp hsol hq (by norm_num) (by norm_num)).2.2.2
  dsimp only at hrate
  refine ⟨smallBall1D, gauss1D, 1, 1, 2, 3, 1, 1, u₀, v₀, T_fin, u, v,
    smallBall1D_isNonlocal, gauss1D_isNonlocal, hp, by norm_num, by norm_num, hsol, hq, ?_⟩
  exact asympEquiv_neg_of_asympEquiv hrate not_asympEquiv_case_ii_of_pos

end DiscrepancyTheorem14CaseII

/-! ### Discrepancy 2: Non-Uniqueness / Non-Monotonicity of General Stationary Solutions -/

section DiscrepancyTheorem11iii

/-- Minimum exterior kernel mass $c_0 = \min_{x \in \overline{\Omega}}
\int_{\Omega^c} J_1(x - y)\,dy$ on $\overline{\Omega}$. -/
private def exteriorMassLower : ℝ :=
  sInf (Set.range fun x : closure smallBall1D ↦ complementIntegral smallBall1D gauss1D x.1)

private lemma exteriorMassLower_le_complementIntegral (x : closure smallBall1D) :
    exteriorMassLower ≤ complementIntegral smallBall1D gauss1D x.1 := by
  have : CompactSpace (closure smallBall1D) := smallBall1D_isNonlocal.compactSpace_closure
  have hcont :
      Continuous (fun z : closure smallBall1D ↦ complementIntegral smallBall1D gauss1D z.1) :=
    continuous_complementIntegral smallBall1D_isNonlocal.isBounded
      smallBall1D_isNonlocal.measurableSet gauss1D_isNonlocal
  exact csInf_le (isCompact_range hcont).bddBelow ⟨x, rfl⟩

private lemma complementIntegral_pos_on_smallBall1D (x : closure smallBall1D) :
    0 < complementIntegral smallBall1D gauss1D x.1 := by
  let δ := gaussPosRadius
  have hδ : 0 < δ := gaussPosRadius_pos
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by rw [PiLp.norm_single, norm_one]
  let c : EuclideanSpace ℝ (Fin 1) := (δ / 2) • e0
  let r : ℝ := δ / 8
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball c r
  have hr_pos : 0 < r := by positivity
  have hx_norm : ‖x.1‖ ≤ δ / 4 := by
    have hx_cl : x.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (δ / 4) :=
      Metric.closure_ball_subset_closedBall x.2
    simpa [Metric.mem_closedBall, dist_zero_right] using hx_cl
  have hB_sub : B ⊆ smallBall1Dᶜ := by
    intro y hy hy_mem
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [smallBall1D, Metric.mem_ball, dist_zero_right] at hy_mem
    have hc_norm : ‖c‖ = δ / 2 := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have htri : ‖c‖ ≤ ‖y - c‖ + ‖y‖ := by
      have heq : c = y - (y - c) := by abel
      calc ‖c‖ = ‖y - (y - c)‖ := congrArg norm heq
        _ ≤ ‖y‖ + ‖y - c‖ := norm_sub_le _ _
        _ = ‖y - c‖ + ‖y‖ := add_comm _ _
    have hr_eq : r = δ / 8 := rfl
    linarith
  have hB_near : ∀ y ∈ B, x.1 - y ∈ Metric.ball 0 δ := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right]
    have hc_norm : ‖c‖ = δ / 2 := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hy_norm : ‖y‖ ≤ δ / 2 + δ / 8 := by
      calc ‖y‖ = ‖(y - c) + c‖ := by simp
        _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ r + δ / 2 := add_le_add hy.le hc_norm.le
        _ = δ / 2 + δ / 8 := by ring
    calc ‖x.1 - y‖ ≤ ‖x.1‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ δ / 4 + (δ / 2 + δ / 8) := add_le_add hx_norm hy_norm
      _ < δ := by linarith
  have hball_pos : 0 < ∫ y in B, gauss1D (x.1 - y) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (.of_forall fun _ ↦ gauss1D_isNonlocal.nonneg _)
      ((gauss1D_isNonlocal.integrable_sub_left x.1).integrableOn)).mpr ?_
    have hsub : B ⊆ Function.support (fun y ↦ gauss1D (x.1 - y)) := fun y hy ↦
      (gauss1D_pos_on_ball (hB_near y hy)).ne'
    exact (Metric.measure_ball_pos volume c hr_pos).trans_le
      (measure_mono (Set.subset_inter hsub Set.Subset.rfl))
  rw [complementIntegral_def]
  exact hball_pos.trans_le
    (setIntegral_mono_set ((gauss1D_isNonlocal.integrable_sub_left x.1).integrableOn)
      (.of_forall fun _ ↦ gauss1D_isNonlocal.nonneg _) (Eventually.of_forall hB_sub))

private lemma exteriorMassLower_pos : 0 < exteriorMassLower := by
  have : CompactSpace (closure smallBall1D) := smallBall1D_isNonlocal.compactSpace_closure
  have : Nonempty (closure smallBall1D) := smallBall1D_isNonlocal.nonempty_closure.to_subtype
  have hcont :
      Continuous (fun z : closure smallBall1D ↦ complementIntegral smallBall1D gauss1D z.1) :=
    continuous_complementIntegral smallBall1D_isNonlocal.isBounded
      smallBall1D_isNonlocal.measurableSet gauss1D_isNonlocal
  obtain ⟨x_min, hx_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : complementIntegral smallBall1D gauss1D x_min.1 ≤ exteriorMassLower := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact hx_min.2 (Set.mem_univ y)
  exact lt_of_lt_of_le (complementIntegral_pos_on_smallBall1D x_min) hle

private lemma exteriorMassLower_le_one : exteriorMassLower ≤ 1 := by
  let x₀ : closure smallBall1D :=
    ⟨0, subset_closure (Metric.mem_ball_self (div_pos gaussPosRadius_pos (by norm_num)))⟩
  exact (exteriorMassLower_le_complementIntegral x₀).trans
    (complementIntegral_le_one smallBall1D_isNonlocal.measurableSet gauss1D_isNonlocal x₀.1)

/-- Chosen equal coupling parameter $\lambda = \mu = (c_0 / 4)^3 > 0$. -/
private def counterexampleLam : ℝ := (exteriorMassLower / 4) ^ 3

private lemma counterexampleLam_pos : 0 < counterexampleLam :=
  pow_pos (div_pos exteriorMassLower_pos (by norm_num)) 3

/-- Scalar profile $f_\lambda(r) = r + \lambda r^{-2}$ for $r > 0$. -/
private def branchFn (r : ℝ) : ℝ := r + counterexampleLam / r ^ 2

private lemma branchFn_continuousOn : ContinuousOn branchFn (Set.Ioi 0) := by
  refine continuousOn_id.add (continuousOn_const.div (continuousOn_id.pow 2) ?_)
  intro r hr
  exact pow_ne_zero 2 (ne_of_gt hr)

private lemma branchFn_sub_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    branchFn x - branchFn y =
      (y - x) * (counterexampleLam * (x + y) / (x ^ 2 * y ^ 2) - 1) := by
  dsimp only [branchFn]
  field_simp
  ring

/-- Lower branch endpoints $r_a = \sqrt{\lambda / 2}$ and $r_b = c_0 / 4$. -/
private def lowerLeft : ℝ := Real.sqrt (counterexampleLam / 2)
private def lowerRight : ℝ := exteriorMassLower / 4

private lemma lowerLeft_pos : 0 < lowerLeft :=
  Real.sqrt_pos.mpr (half_pos counterexampleLam_pos)

private lemma lowerLeft_lt_lowerRight : lowerLeft < lowerRight := by
  have hc₀ := exteriorMassLower_pos
  have hc₁ := exteriorMassLower_le_one
  have hsq : lowerLeft ^ 2 < lowerRight ^ 2 := by
    rw [lowerLeft, Real.sq_sqrt (half_pos counterexampleLam_pos).le, lowerRight, counterexampleLam]
    nlinarith [sq_nonneg (exteriorMassLower / 4)]
  nlinarith [lowerLeft_pos, show 0 < lowerRight from div_pos hc₀ (by norm_num)]

private lemma branchFn_lowerLeft_gt_one : 1 < branchFn lowerLeft := by
  have hsq : lowerLeft ^ 2 = counterexampleLam / 2 :=
    Real.sq_sqrt (half_pos counterexampleLam_pos).le
  have hdiv : counterexampleLam / lowerLeft ^ 2 = 2 := by
    rw [hsq]
    have hne : counterexampleLam ≠ 0 := counterexampleLam_pos.ne'
    field_simp
  dsimp only [branchFn]
  linarith [lowerLeft_pos]

private lemma branchFn_lowerRight_lt : branchFn lowerRight < exteriorMassLower := by
  have hc₀ := exteriorMassLower_pos
  have hdiv : counterexampleLam / lowerRight ^ 2 = lowerRight := by
    rw [counterexampleLam, lowerRight]
    have hne : exteriorMassLower / 4 ≠ 0 := (div_pos hc₀ (by norm_num)).ne'
    field_simp
  dsimp only [branchFn]
  have hlr : lowerRight = exteriorMassLower / 4 := rfl
  linarith

private lemma branchFn_lower_lip {x y : ℝ}
    (hx : x ∈ Set.Icc lowerLeft lowerRight) (hy : y ∈ Set.Icc lowerLeft lowerRight)
    (hxy : x ≤ y) :
    y - x ≤ branchFn x - branchFn y := by
  have hx_pos : 0 < x := lt_of_lt_of_le lowerLeft_pos hx.1
  have hy_pos : 0 < y := lt_of_lt_of_le lowerLeft_pos hy.1
  have hy3 : y ^ 3 ≤ counterexampleLam := by
    rw [counterexampleLam]
    exact pow_le_pow_left₀ hy_pos.le hy.2 3
  have h1 : x ^ 2 * y ^ 2 ≤ x * counterexampleLam := by
    calc x ^ 2 * y ^ 2 = x * (x * y ^ 2) := by ring
      _ ≤ x * (y * y ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxy (sq_nonneg y)) hx_pos.le
      _ = x * y ^ 3 := by ring
      _ ≤ x * counterexampleLam := mul_le_mul_of_nonneg_left hy3 hx_pos.le
  have h2 : x ^ 2 * y ^ 2 ≤ y * counterexampleLam := by
    calc x ^ 2 * y ^ 2 ≤ y ^ 2 * y ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx_pos.le hxy 2) (sq_nonneg y)
      _ = y * y ^ 3 := by ring
      _ ≤ y * counterexampleLam := mul_le_mul_of_nonneg_left hy3 hy_pos.le
  have hsum : 2 * (x ^ 2 * y ^ 2) ≤ counterexampleLam * (x + y) := by linarith
  have hden_pos : 0 < x ^ 2 * y ^ 2 := mul_pos (sq_pos_of_pos hx_pos) (sq_pos_of_pos hy_pos)
  have hdiv : 2 ≤ counterexampleLam * (x + y) / (x ^ 2 * y ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  rw [branchFn_sub_eq hx_pos.ne' hy_pos.ne']
  nlinarith [sub_nonneg.mpr hxy]

/-- Lower inverse branch $g_- : [c_0, 1] \to [r_a, r_b]$ satisfying $f_\lambda(g_-(s)) = s$. -/
private def lowerInv (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc exteriorMassLower 1 then
    Classical.choose (intermediate_value_Icc' lowerLeft_lt_lowerRight.le
      (branchFn_continuousOn.mono fun _ hz ↦ lt_of_lt_of_le lowerLeft_pos hz.1)
      ⟨branchFn_lowerRight_lt.le.trans hs.1, hs.2.trans branchFn_lowerLeft_gt_one.le⟩)
  else lowerLeft

private lemma lowerInv_mem {s : ℝ} (hs : s ∈ Set.Icc exteriorMassLower 1) :
    lowerInv s ∈ Set.Icc lowerLeft lowerRight := by
  simp only [lowerInv, hs, ↓reduceDIte]
  exact (Classical.choose_spec (intermediate_value_Icc' lowerLeft_lt_lowerRight.le
    (branchFn_continuousOn.mono fun _ hz ↦ lt_of_lt_of_le lowerLeft_pos hz.1)
    ⟨branchFn_lowerRight_lt.le.trans hs.1, hs.2.trans branchFn_lowerLeft_gt_one.le⟩)).1

private lemma branchFn_lowerInv {s : ℝ} (hs : s ∈ Set.Icc exteriorMassLower 1) :
    branchFn (lowerInv s) = s := by
  simp only [lowerInv, hs, ↓reduceDIte]
  exact (Classical.choose_spec (intermediate_value_Icc' lowerLeft_lt_lowerRight.le
    (branchFn_continuousOn.mono fun _ hz ↦ lt_of_lt_of_le lowerLeft_pos hz.1)
    ⟨branchFn_lowerRight_lt.le.trans hs.1, hs.2.trans branchFn_lowerLeft_gt_one.le⟩)).2

private lemma lowerInv_lip {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc exteriorMassLower 1) (hs₂ : s₂ ∈ Set.Icc exteriorMassLower 1) :
    |lowerInv s₁ - lowerInv s₂| ≤ |s₁ - s₂| := by
  have hm₁ := lowerInv_mem hs₁
  have hm₂ := lowerInv_mem hs₂
  rcases le_total (lowerInv s₁) (lowerInv s₂) with hle | hle
  · have h := branchFn_lower_lip hm₁ hm₂ hle
    rw [branchFn_lowerInv hs₁, branchFn_lowerInv hs₂] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    calc -(lowerInv s₁ - lowerInv s₂) = lowerInv s₂ - lowerInv s₁ := by ring
      _ ≤ s₁ - s₂ := h
      _ ≤ |s₁ - s₂| := le_abs_self _
  · have h := branchFn_lower_lip hm₂ hm₁ hle
    rw [branchFn_lowerInv hs₁, branchFn_lowerInv hs₂] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    calc lowerInv s₁ - lowerInv s₂ ≤ s₂ - s₁ := h
      _ = -(s₁ - s₂) := by ring
      _ ≤ |s₁ - s₂| := neg_le_abs _

private lemma lowerInv_continuousOn : ContinuousOn lowerInv (Set.Icc exteriorMassLower 1) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  refine ⟨ε, hε, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact (lowerInv_lip hs hs₀).trans_lt hdist

/-- Upper branch endpoints $r_+ = c_0 / 2$ and $1$. -/
private def upperLeft : ℝ := exteriorMassLower / 2

private lemma upperLeft_pos : 0 < upperLeft :=
  div_pos exteriorMassLower_pos (by norm_num)

private lemma upperLeft_lt_one : upperLeft < 1 := by
  have := exteriorMassLower_le_one
  dsimp only [upperLeft]
  linarith

private lemma lowerRight_lt_upperLeft : lowerRight < upperLeft := by
  have := exteriorMassLower_pos
  dsimp only [lowerRight, upperLeft]
  linarith

private lemma branchFn_upperLeft_lt : branchFn upperLeft < exteriorMassLower := by
  have hc₀ := exteriorMassLower_pos
  have hdiv : counterexampleLam / upperLeft ^ 2 = exteriorMassLower / 16 := by
    rw [counterexampleLam, upperLeft]
    have hne : exteriorMassLower ≠ 0 := hc₀.ne'
    field_simp
    ring
  dsimp only [branchFn]
  have hul : upperLeft = exteriorMassLower / 2 := rfl
  linarith

private lemma branchFn_one_gt : 1 < branchFn 1 := by
  have := counterexampleLam_pos
  dsimp only [branchFn]
  norm_num
  linarith

private lemma branchFn_upper_strictMono :
    StrictMonoOn branchFn (Set.Icc upperLeft 1) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le upperLeft_pos hx.1
  have hy_pos : 0 < y := lt_of_lt_of_le upperLeft_pos hy.1
  have hu3 : 8 * counterexampleLam = upperLeft ^ 3 := by
    rw [counterexampleLam, upperLeft]
    ring
  have hx3 : 8 * counterexampleLam ≤ x ^ 3 :=
    hu3.le.trans (pow_le_pow_left₀ upperLeft_pos.le hx.1 3)
  have h1 : 8 * (counterexampleLam * x) ≤ x ^ 2 * y ^ 2 := by
    calc 8 * (counterexampleLam * x) = (8 * counterexampleLam) * x := by ring
      _ ≤ x ^ 3 * x := mul_le_mul_of_nonneg_right hx3 hx_pos.le
      _ = x ^ 2 * x ^ 2 := by ring
      _ ≤ x ^ 2 * y ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hxy.le 2) (sq_nonneg x)
  have h2 : 8 * (counterexampleLam * y) ≤ x ^ 2 * y ^ 2 := by
    calc 8 * (counterexampleLam * y) = (8 * counterexampleLam) * y := by ring
      _ ≤ x ^ 3 * y := mul_le_mul_of_nonneg_right hx3 hy_pos.le
      _ = x ^ 2 * (x * y) := by ring
      _ ≤ x ^ 2 * (y * y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxy.le hy_pos.le) (sq_nonneg x)
      _ = x ^ 2 * y ^ 2 := by ring
  have hsum : 4 * (counterexampleLam * (x + y)) ≤ x ^ 2 * y ^ 2 := by linarith
  have hden_pos : 0 < x ^ 2 * y ^ 2 := mul_pos (sq_pos_of_pos hx_pos) (sq_pos_of_pos hy_pos)
  have hdiv : counterexampleLam * (x + y) / (x ^ 2 * y ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have hsub : branchFn y - branchFn x =
      (y - x) * (1 - counterexampleLam * (x + y) / (x ^ 2 * y ^ 2)) := by
    have h := branchFn_sub_eq hx_pos.ne' hy_pos.ne'
    linarith [show (y - x) * (counterexampleLam * (x + y) / (x ^ 2 * y ^ 2) - 1) =
      -((y - x) * (1 - counterexampleLam * (x + y) / (x ^ 2 * y ^ 2))) by ring]
  have hpos : 0 < branchFn y - branchFn x := by
    rw [hsub]
    nlinarith [sub_pos.mpr hxy]
  linarith

/-- Upper inverse branch $g_+ : [c_0, 1] \to [r_+, 1]$ satisfying $f_\lambda(g_+(s)) = s$. -/
private def upperInv (s : ℝ) : ℝ :=
  if hs : s ∈ Set.Icc exteriorMassLower 1 then
    Classical.choose (intermediate_value_Icc upperLeft_lt_one.le
      (branchFn_continuousOn.mono fun _ hz ↦ lt_of_lt_of_le upperLeft_pos hz.1)
      ⟨branchFn_upperLeft_lt.le.trans hs.1, hs.2.trans branchFn_one_gt.le⟩)
  else 1

private lemma upperInv_mem {s : ℝ} (hs : s ∈ Set.Icc exteriorMassLower 1) :
    upperInv s ∈ Set.Icc upperLeft 1 := by
  simp only [upperInv, hs, ↓reduceDIte]
  exact (Classical.choose_spec (intermediate_value_Icc upperLeft_lt_one.le
    (branchFn_continuousOn.mono fun _ hz ↦ lt_of_lt_of_le upperLeft_pos hz.1)
    ⟨branchFn_upperLeft_lt.le.trans hs.1, hs.2.trans branchFn_one_gt.le⟩)).1

private lemma branchFn_upperInv {s : ℝ} (hs : s ∈ Set.Icc exteriorMassLower 1) :
    branchFn (upperInv s) = s := by
  simp only [upperInv, hs, ↓reduceDIte]
  exact (Classical.choose_spec (intermediate_value_Icc upperLeft_lt_one.le
    (branchFn_continuousOn.mono fun _ hz ↦ lt_of_lt_of_le upperLeft_pos hz.1)
    ⟨branchFn_upperLeft_lt.le.trans hs.1, hs.2.trans branchFn_one_gt.le⟩)).2

private lemma upperInv_mono {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc exteriorMassLower 1) (hs₂ : s₂ ∈ Set.Icc exteriorMassLower 1)
    (h12 : s₁ ≤ s₂) : upperInv s₁ ≤ upperInv s₂ := by
  by_contra hlt
  push Not at hlt
  have hstrict := branchFn_upper_strictMono (upperInv_mem hs₂) (upperInv_mem hs₁) hlt
  rw [branchFn_upperInv hs₁, branchFn_upperInv hs₂] at hstrict
  linarith

private lemma upperInv_continuousOn : ContinuousOn upperInv (Set.Icc exteriorMassLower 1) := by
  have hsub_pos : Set.Icc upperLeft 1 ⊆ Set.Ioi 0 := fun _ hz ↦
    lt_of_lt_of_le upperLeft_pos hz.1
  have hcont_dom : Continuous ((Set.Icc upperLeft 1).domRestrict branchFn) :=
    continuousOn_iff_continuous_domRestrict.mp (branchFn_continuousOn.mono hsub_pos)
  let Dom : Set (Set.Icc upperLeft 1) := {r | branchFn r.1 ∈ Set.Icc exteriorMassLower 1}
  have hDom_closed : IsClosed Dom := isClosed_Icc.preimage hcont_dom
  have hDom_comp : IsCompact Dom := hDom_closed.isCompact
  have : CompactSpace Dom := isCompact_iff_compactSpace.mp hDom_comp
  let f_res : Dom → Set.Icc exteriorMassLower 1 := fun r ↦ ⟨branchFn r.1.1, r.2⟩
  have hf_cont : Continuous f_res :=
    (hcont_dom.comp continuous_subtype_val).subtype_mk fun r ↦ r.2
  have hf_bij : Function.Bijective f_res := by
    refine ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (branchFn_upper_strictMono.injOn
      a.1.2 b.1.2 (congrArg Subtype.val hab))), fun s ↦ ?_⟩
    have hm : upperInv s.1 ∈ Set.Icc upperLeft 1 := upperInv_mem s.2
    have hbr : branchFn (upperInv s.1) ∈ Set.Icc exteriorMassLower 1 := by
      rw [branchFn_upperInv s.2]
      exact s.2
    exact ⟨⟨⟨upperInv s.1, hm⟩, hbr⟩, Subtype.ext (branchFn_upperInv s.2)⟩
  let e : Dom ≃ₜ Set.Icc exteriorMassLower 1 :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_res hf_bij)
  have hinv_eq : ∀ s : Set.Icc exteriorMassLower 1, (e.symm s).1.1 = upperInv s.1 := by
    intro s
    have h1 : f_res (e.symm s) = s := e.apply_symm_apply s
    have h2 : branchFn (e.symm s).1.1 = branchFn (upperInv s.1) :=
      (congrArg Subtype.val h1).trans (branchFn_upperInv s.2).symm
    exact branchFn_upper_strictMono.injOn (e.symm s).1.2 (upperInv_mem s.2) h2
  rw [continuousOn_iff_continuous_domRestrict]
  have hsub : (Set.Icc exteriorMassLower 1).domRestrict upperInv = fun s ↦ (e.symm s).1.1 :=
    funext fun s ↦ (hinv_eq s).symm
  rw [hsub]
  exact continuous_subtype_val.comp (continuous_subtype_val.comp e.symm.continuous)

/-- Non-local source operator $S(u)(x) = (K_{J_1} u)(x) + \int_{\Omega^c} J_1(x - y)\,dy$. -/
private def sourceOp (u : C(closure smallBall1D, ℝ)) : C(closure smallBall1D, ℝ) :=
  kernelOp smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
    gauss1D_isNonlocal.continuous u +
  ⟨fun x ↦ complementIntegral smallBall1D gauss1D x.1,
    continuous_complementIntegral smallBall1D_isNonlocal.isBounded
      smallBall1D_isNonlocal.measurableSet gauss1D_isNonlocal⟩

private lemma sourceOp_apply (u : C(closure smallBall1D, ℝ)) (x : closure smallBall1D) :
    sourceOp u x =
      kernelOp smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
        gauss1D_isNonlocal.continuous u x +
      complementIntegral smallBall1D gauss1D x.1 := rfl

private lemma sourceOp_mem_Icc {u : C(closure smallBall1D, ℝ)}
    (hu₀ : ∀ x, 0 ≤ u x) (hu₁ : ∀ x, u x ≤ 1) (x : closure smallBall1D) :
    sourceOp u x ∈ Set.Icc exteriorMassLower 1 := by
  rw [sourceOp_apply]
  refine ⟨?_, ?_⟩
  · have hk_nonneg := kernelOp_nonneg smallBall1D_isNonlocal.isBounded
      gauss1D_isNonlocal.continuous gauss1D_isNonlocal.nonneg hu₀ x
    linarith [exteriorMassLower_le_complementIntegral x]
  · have hk_one : kernelOp smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
        gauss1D_isNonlocal.continuous u x ≤
        kernelOp smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
          gauss1D_isNonlocal.continuous 1 x :=
      kernelOp_mono smallBall1D_isNonlocal.isBounded gauss1D_isNonlocal.continuous
        gauss1D_isNonlocal.nonneg hu₁ x
    rw [kernelOp_apply_one] at hk_one
    have hsum := integral_domain_add_complementIntegral smallBall1D_isNonlocal.measurableSet
      gauss1D_isNonlocal x.1
    linarith

private lemma sourceOp_mono {u v : C(closure smallBall1D, ℝ)} (huv : ∀ x, u x ≤ v x)
    (x : closure smallBall1D) : sourceOp u x ≤ sourceOp v x := by
  rw [sourceOp_apply, sourceOp_apply]
  linarith [kernelOp_mono smallBall1D_isNonlocal.isBounded gauss1D_isNonlocal.continuous
    gauss1D_isNonlocal.nonneg huv x]

private lemma sourceOp_lip (u v : C(closure smallBall1D, ℝ)) {M : ℝ}
    (hM : ∀ y : closure smallBall1D, |u y - v y| ≤ M) (x : closure smallBall1D) :
    |sourceOp u x - sourceOp v x| ≤ (1 - exteriorMassLower) * M := by
  rw [sourceOp_apply, sourceOp_apply, add_sub_add_right_eq_sub,
    ← ContinuousMap.sub_apply, ← map_sub]
  have hle : ∀ y : closure smallBall1D, (u - v) y ≤ (ContinuousMap.const _ M) y := fun y ↦ by
    rw [ContinuousMap.sub_apply, ContinuousMap.const_apply]
    exact (le_abs_self _).trans (hM y)
  have hge : ∀ y : closure smallBall1D, (ContinuousMap.const _ (-M)) y ≤ (u - v) y := fun y ↦ by
    rw [ContinuousMap.sub_apply, ContinuousMap.const_apply]
    linarith [(abs_le.mp (hM y)).1]
  have h1 := kernelOp_mono smallBall1D_isNonlocal.isBounded gauss1D_isNonlocal.continuous
    gauss1D_isNonlocal.nonneg hle x
  have h2 := kernelOp_mono smallBall1D_isNonlocal.isBounded gauss1D_isNonlocal.continuous
    gauss1D_isNonlocal.nonneg hge x
  rw [kernelOp_apply_const] at h1 h2
  have hint_le : ∫ y in smallBall1D, gauss1D (x.1 - y) ≤ 1 - exteriorMassLower := by
    have hsum := integral_domain_add_complementIntegral smallBall1D_isNonlocal.measurableSet
      gauss1D_isNonlocal x.1
    linarith [exteriorMassLower_le_complementIntegral x]
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hbound : M * ∫ y in smallBall1D, gauss1D (x.1 - y) ≤
      (1 - exteriorMassLower) * M := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hint_le hM_nonneg
  rw [abs_le]
  refine ⟨?_, h1.trans hbound⟩
  have hneg : (-M) * ∫ y in smallBall1D, gauss1D (x.1 - y) =
      -(M * ∫ y in smallBall1D, gauss1D (x.1 - y)) := by ring
  linarith

private lemma stationary_of_branchEq {w : C(closure smallBall1D, ℝ)}
    (hw_pos : ∀ x : closure smallBall1D, 0 < w x)
    (hw_eq : ∀ x : closure smallBall1D, branchFn (w x) = sourceOp w x) :
    IsStationarySolution smallBall1D gauss1D
      counterexampleLam counterexampleLam 1 1 1 1 w w := by
  rw [isStationarySolution_iff]
  refine ⟨fun x ↦ ⟨hw_pos x, hw_pos x⟩, fun x ↦ ?_⟩
  have hdiff : nonlocalDiff smallBall1D gauss1D w x = sourceOp w x - w x := by
    rw [nonlocalDiff_def, sourceOp_apply,
      kernelOp_apply smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
        gauss1D_isNonlocal.continuous w x]
  have hrpow : (w x) ^ (-(1 : ℝ)) * (w x) ^ (-(1 : ℝ)) = ((w x) ^ 2)⁻¹ := by
    rw [Real.rpow_neg_one, sq, mul_inv]
  have hbr := hw_eq x
  dsimp only [branchFn] at hbr
  have hgoal : nonlocalDiff smallBall1D gauss1D w x -
      counterexampleLam * ((w x) ^ (-(1 : ℝ)) * (w x) ^ (-(1 : ℝ))) = 0 := by
    rw [hdiff, hrpow, ← hbr, div_eq_mul_inv]
    ring
  refine ⟨?_, ?_⟩ <;> linarith [show counterexampleLam * (w x) ^ (-(1 : ℝ)) * (w x) ^ (-(1 : ℝ)) =
    counterexampleLam * ((w x) ^ (-(1 : ℝ)) * (w x) ^ (-(1 : ℝ))) by ring]

/-- Existence of the lower stationary solution $w_1$ taking values in $[r_a, r_b]$. -/
private lemma exists_lower_stationary :
    ∃ w₁ : C(closure smallBall1D, ℝ),
      (∀ x : closure smallBall1D, w₁ x ∈ Set.Icc lowerLeft lowerRight) ∧
      IsStationarySolution smallBall1D gauss1D
        counterexampleLam counterexampleLam 1 1 1 1 w₁ w₁ := by
  have : CompactSpace (closure smallBall1D) := smallBall1D_isNonlocal.compactSpace_closure
  let E : Set (C(closure smallBall1D, ℝ)) :=
    {u | ∀ x : closure smallBall1D, u x ∈ Set.Icc lowerLeft lowerRight}
  have hE_closed : IsClosed E := by
    have heq : E = ⋂ x : closure smallBall1D,
        (fun u : C(closure smallBall1D, ℝ) ↦ u x) ⁻¹' Set.Icc lowerLeft lowerRight := by
      ext u
      simp [E]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_Icc.preimage (continuous_eval_const x)
  have hE_complete : CompleteSpace E := hE_closed.completeSpace_coe
  have hsub_unit : ∀ u : E, (∀ x, 0 ≤ u.1 x) ∧ (∀ x, u.1 x ≤ 1) := by
    intro u
    refine ⟨fun x ↦ le_trans lowerLeft_pos.le (u.2 x).1, fun x ↦ ?_⟩
    have hr_le : lowerRight ≤ 1 := by
      have := exteriorMassLower_le_one
      dsimp only [lowerRight]
      linarith
    exact (u.2 x).2.trans hr_le
  let Φ : E → E := fun u ↦
    ⟨⟨fun x ↦ lowerInv (sourceOp u.1 x),
      lowerInv_continuousOn.comp_continuous (sourceOp u.1).continuous fun x ↦
        sourceOp_mem_Icc (hsub_unit u).1 (hsub_unit u).2 x⟩,
     fun x ↦ lowerInv_mem (sourceOp_mem_Icc (hsub_unit u).1 (hsub_unit u).2 x)⟩
  let K : ℝ≥0 := ⟨1 - exteriorMassLower, sub_nonneg.mpr exteriorMassLower_le_one⟩
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe]
    change 1 - exteriorMassLower < 1
    linarith [exteriorMassLower_pos]
  have hcontr : ContractingWith K Φ := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro x
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    have h1 := lowerInv_lip
      (sourceOp_mem_Icc (hsub_unit u).1 (hsub_unit u).2 x)
      (sourceOp_mem_Icc (hsub_unit v).1 (hsub_unit v).2 x)
    have h2 := sourceOp_lip u.1 v.1 (fun y ↦ (u.1 - v.1).norm_coe_le_norm y) x
    rw [Subtype.dist_eq, dist_eq_norm]
    exact h1.trans h2
  let u₀ : E := ⟨ContinuousMap.const _ lowerLeft, fun _ ↦ ⟨le_rfl, lowerLeft_lt_lowerRight.le⟩⟩
  obtain ⟨w₁, hfix, -⟩ := hcontr.exists_fixedPoint u₀ (edist_ne_top _ _)
  refine ⟨w₁.1, w₁.2, stationary_of_branchEq
    (fun x ↦ lt_of_lt_of_le lowerLeft_pos (w₁.2 x).1) fun x ↦ ?_⟩
  have hx : (Φ w₁).1 x = w₁.1 x := congrArg (fun f : E ↦ f.1 x) hfix
  dsimp only [Φ, ContinuousMap.coe_mk] at hx
  rw [← hx]
  exact branchFn_lowerInv (sourceOp_mem_Icc (hsub_unit w₁).1 (hsub_unit w₁).2 x)

/-- Existence of the upper stationary solution $w_2$ taking values in $[r_+, 1]$. -/
private lemma exists_upper_stationary :
    ∃ w₂ : C(closure smallBall1D, ℝ),
      (∀ x : closure smallBall1D, w₂ x ∈ Set.Icc upperLeft 1) ∧
      IsStationarySolution smallBall1D gauss1D
        counterexampleLam counterexampleLam 1 1 1 1 w₂ w₂ := by
  have : CompactSpace (closure smallBall1D) := smallBall1D_isNonlocal.compactSpace_closure
  have : IsFiniteMeasure (domainMeasure smallBall1D) :=
    isFiniteMeasure_domainMeasure smallBall1D_isNonlocal.isBounded
  let F : Set (C(closure smallBall1D, ℝ)) :=
    {u | ∀ x : closure smallBall1D, u x ∈ Set.Icc upperLeft 1}
  have hF_sub : ∀ u ∈ F, (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ 1) := fun u hu ↦
    ⟨fun x ↦ le_trans upperLeft_pos.le (hu x).1, fun x ↦ (hu x).2⟩
  let Ψ : F → F := fun u ↦
    ⟨⟨fun x ↦ upperInv (sourceOp u.1 x),
      upperInv_continuousOn.comp_continuous (sourceOp u.1).continuous fun x ↦
        sourceOp_mem_Icc (hF_sub u.1 u.2).1 (hF_sub u.1 u.2).2 x⟩,
     fun x ↦ upperInv_mem (sourceOp_mem_Icc (hF_sub u.1 u.2).1 (hF_sub u.1 u.2).2 x)⟩
  let u₀ : F := ⟨1, fun _ ↦ ⟨upperLeft_lt_one.le, le_rfl⟩⟩
  let seq : ℕ → F := Nat.rec u₀ (fun _ prev ↦ Ψ prev)
  have hseq_anti : ∀ n : ℕ, ∀ x : closure smallBall1D, (seq (n + 1)).1 x ≤ (seq n).1 x := by
    intro n
    induction n with
    | zero =>
      intro x
      exact ((seq 1).2 x).2
    | succ n ih =>
      intro x
      exact upperInv_mono
        (sourceOp_mem_Icc (hF_sub (seq (n + 1)).1 (seq (n + 1)).2).1
          (hF_sub (seq (n + 1)).1 (seq (n + 1)).2).2 x)
        (sourceOp_mem_Icc (hF_sub (seq n).1 (seq n).2).1
          (hF_sub (seq n).1 (seq n).2).2 x)
        (sourceOp_mono ih x)
  let K_op := kernelOp smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
    gauss1D_isNonlocal.continuous
  have hK_comp : IsCompact (closure (K_op '' Metric.closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (K_op : C(closure smallBall1D, ℝ) →ₗ[ℝ] C(closure smallBall1D, ℝ)) zero_lt_one).mp
      (isCompactOperator_kernelOp smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
        gauss1D_isNonlocal.continuous)
  have hseq_in_ball : ∀ n : ℕ, (seq n).1 ∈ Metric.closedBall (0 : C(closure smallBall1D, ℝ)) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ zero_le_one]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg ((hF_sub (seq n).1 (seq n).2).1 x)]
    exact ((seq n).2 x).2
  obtain ⟨h_lim, -, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.tendsto_subseq fun n ↦ subset_closure ⟨(seq n).1, hseq_in_ball n, rfl⟩
  let complMap : C(closure smallBall1D, ℝ) :=
    ⟨fun x ↦ complementIntegral smallBall1D gauss1D x.1,
      continuous_complementIntegral smallBall1D_isNonlocal.isBounded
        smallBall1D_isNonlocal.measurableSet gauss1D_isNonlocal⟩
  have hS_lim : Tendsto (fun k ↦ sourceOp (seq (φ k)).1) atTop (nhds (h_lim + complMap)) :=
    hφ_lim.add tendsto_const_nhds
  have hS_mem : ∀ k : ℕ, ∀ x : closure smallBall1D,
      sourceOp (seq (φ k)).1 x ∈ Set.Icc exteriorMassLower 1 := fun k x ↦
    sourceOp_mem_Icc (hF_sub (seq (φ k)).1 (seq (φ k)).2).1
      (hF_sub (seq (φ k)).1 (seq (φ k)).2).2 x
  have hlim_mem : ∀ x : closure smallBall1D,
      (h_lim + complMap) x ∈ Set.Icc exteriorMassLower 1 := by
    intro x
    have hev : Tendsto (fun k ↦ sourceOp (seq (φ k)).1 x) atTop (nhds ((h_lim + complMap) x)) :=
      (continuous_eval_const x).continuousAt.tendsto.comp hS_lim
    exact isClosed_Icc.mem_of_tendsto hev (Eventually.of_forall fun k ↦ hS_mem k x)
  let w₂ : C(closure smallBall1D, ℝ) :=
    ⟨fun x ↦ upperInv ((h_lim + complMap) x),
      upperInv_continuousOn.comp_continuous (h_lim + complMap).continuous hlim_mem⟩
  have hw₂_mem : ∀ x : closure smallBall1D, w₂ x ∈ Set.Icc upperLeft 1 := fun x ↦
    upperInv_mem (hlim_mem x)
  have hpt_lim : ∀ x : closure smallBall1D,
      Tendsto (fun n ↦ (seq n).1 x) atTop (nhds (w₂ x)) := by
    intro x
    have h_anti : Antitone (fun n ↦ (seq n).1 x) := antitone_nat_of_succ_le fun n ↦ hseq_anti n x
    have h_bdd : BddBelow (Set.range fun n ↦ (seq n).1 x) :=
      ⟨upperLeft, by rintro _ ⟨n, rfl⟩; exact ((seq n).2 x).1⟩
    have h_inf := tendsto_atTop_ciInf h_anti h_bdd
    have h_sub1 : Tendsto (fun k ↦ (seq (φ k + 1)).1 x) atTop
        (nhds (⨅ n, (seq n).1 x)) :=
      h_inf.comp (hφ_mono.add_const 1).tendsto_atTop
    have h_sub2 : Tendsto (fun k ↦ (seq (φ k + 1)).1 x) atTop (nhds (w₂ x)) := by
      have hev_S : Tendsto (fun k ↦ sourceOp (seq (φ k)).1 x) atTop
          (nhds ((h_lim + complMap) x)) :=
        (continuous_eval_const x).continuousAt.tendsto.comp hS_lim
      have hcont_at : ContinuousWithinAt upperInv (Set.Icc exteriorMassLower 1)
          ((h_lim + complMap) x) :=
        upperInv_continuousOn _ (hlim_mem x)
      exact hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hev_S (Eventually.of_forall fun k ↦ hS_mem k x))
    have heq_val : (⨅ n, (seq n).1 x) = w₂ x := tendsto_nhds_unique h_sub1 h_sub2
    rwa [heq_val] at h_inf
  have hK_pt : ∀ x : closure smallBall1D,
      Tendsto (fun n ↦ K_op (seq n).1 x) atTop (nhds (K_op w₂ x)) := by
    intro x
    have heq_n : ∀ n : ℕ, K_op (seq n).1 x =
        ∫ y : closure smallBall1D, gauss1D (x.1 - y.1) * (seq n).1 y ∂(domainMeasure smallBall1D) :=
      fun n ↦ kernelOp_def smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
        gauss1D_isNonlocal.continuous (seq n).1 x
    have heq_w : K_op w₂ x =
        ∫ y : closure smallBall1D, gauss1D (x.1 - y.1) * w₂ y ∂(domainMeasure smallBall1D) :=
      kernelOp_def smallBall1D smallBall1D_isNonlocal.isBounded gauss1D
        gauss1D_isNonlocal.continuous w₂ x
    simp_rw [heq_n, heq_w]
    have hcont_g : Continuous (fun y : closure smallBall1D ↦ gauss1D (x.1 - y.1)) :=
      gauss1D_isNonlocal.continuous.comp (continuous_const.sub continuous_subtype_val)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y : closure smallBall1D ↦ gauss1D (x.1 - y.1)) ?_ ?_ ?_ ?_
    · intro n
      exact (hcont_g.mul (seq n).1.continuous).aestronglyMeasurable
    · exact hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · intro n
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss1D_isNonlocal.nonneg _),
        abs_of_nonneg ((hF_sub (seq n).1 (seq n).2).1 y)]
      exact mul_le_of_le_one_right (gauss1D_isNonlocal.nonneg _) ((seq n).2 y).2
    · exact Eventually.of_forall fun y ↦ tendsto_const_nhds.mul (hpt_lim y)
  refine ⟨w₂, hw₂_mem, stationary_of_branchEq
    (fun x ↦ lt_of_lt_of_le upperLeft_pos (hw₂_mem x).1) fun x ↦ ?_⟩
  have hS_full : Tendsto (fun n ↦ sourceOp (seq n).1 x) atTop (nhds (sourceOp w₂ x)) :=
    (hK_pt x).add tendsto_const_nhds
  have hS_w₂_mem : sourceOp w₂ x ∈ Set.Icc exteriorMassLower 1 :=
    sourceOp_mem_Icc (fun y ↦ le_trans upperLeft_pos.le (hw₂_mem y).1)
      (fun y ↦ (hw₂_mem y).2) x
  have hnext1 : Tendsto (fun n ↦ (seq (n + 1)).1 x) atTop (nhds (w₂ x)) :=
    (hpt_lim x).comp (tendsto_add_atTop_nat 1)
  have hnext2 : Tendsto (fun n ↦ (seq (n + 1)).1 x) atTop (nhds (upperInv (sourceOp w₂ x))) := by
    have hcont_at : ContinuousWithinAt upperInv (Set.Icc exteriorMassLower 1) (sourceOp w₂ x) :=
      upperInv_continuousOn _ hS_w₂_mem
    exact hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hS_full (Eventually.of_forall fun n ↦
        sourceOp_mem_Icc (hF_sub (seq n).1 (seq n).2).1 (hF_sub (seq n).1 (seq n).2).2 x))
  have hw₂_fix : w₂ x = upperInv (sourceOp w₂ x) := tendsto_nhds_unique hnext1 hnext2
  rw [hw₂_fix]
  exact branchFn_upperInv hS_w₂_mem

/-- Counterexample to the unrestricted monotonicity statement in Theorem 1.1(iii)
(`teo.estacionarias`): on a bounded open 1D domain $\Omega \subset \mathbb{R}^1$ with normalized
Gaussian kernel $J_1$ and exponents $p = q = \alpha = \beta = 1$, there exist positive parameters
$\lambda_1 = \lambda_2 = \mu_1 = \mu_2 = \lambda > 0$ and two stationary solutions $(w_1, z_1)$ and
$(w_2, z_2)$ for $(\lambda_1, \mu_1)$ and $(\lambda_2, \mu_2)$ respectively such that
$w_1(x) < w_2(x)$ and $z_1(x) < z_2(x)$ for every $x \in \overline{\Omega}$, refuting the
unqualified conclusion $w_1(x) \ge w_2(x)$ and $z_1(x) \ge z_2(x)$ when $(w_1, z_1)$ is not
assumed to be the maximal stationary solution. -/
theorem theorem1_1_iii_unrestricted_stationary_monotonicity_false :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (J : EuclideanSpace ℝ (Fin 1) → ℝ)
      (lam₁ mu₁ lam₂ mu₂ p q alpha beta : ℝ) (w₁ z₁ w₂ z₂ : C(closure Ω, ℝ)),
      IsNonlocalDomain Ω ∧
      IsNonlocalKernel J ∧
      IsPosParams lam₁ mu₁ p q alpha beta ∧
      IsPosParams lam₂ mu₂ p q alpha beta ∧
      lam₁ ≤ lam₂ ∧
      mu₁ ≤ mu₂ ∧
      IsStationarySolution Ω J lam₁ mu₁ p q alpha beta w₁ z₁ ∧
      IsStationarySolution Ω J lam₂ mu₂ p q alpha beta w₂ z₂ ∧
      (∀ x : closure Ω, w₁ x < w₂ x ∧ z₁ x < z₂ x) := by
  obtain ⟨w₁, hw₁_mem, hw₁_stat⟩ := exists_lower_stationary
  obtain ⟨w₂, hw₂_mem, hw₂_stat⟩ := exists_upper_stationary
  have hp : IsPosParams counterexampleLam counterexampleLam 1 1 1 1 :=
    (isPosParams_iff _ _ _ _ _ _).mpr
      ⟨counterexampleLam_pos, counterexampleLam_pos,
        zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩
  refine ⟨smallBall1D, gauss1D, counterexampleLam, counterexampleLam,
    counterexampleLam, counterexampleLam, 1, 1, 1, 1, w₁, w₁, w₂, w₂,
    smallBall1D_isNonlocal, gauss1D_isNonlocal, hp, hp, le_rfl, le_rfl,
    hw₁_stat, hw₂_stat, fun x ↦ ?_⟩
  have hlt : w₁ x < w₂ x :=
    lt_of_le_of_lt (hw₁_mem x).2 (lt_of_lt_of_le lowerRight_lt_upperLeft (hw₂_mem x).1)
  exact ⟨hlt, hlt⟩

end DiscrepancyTheorem11iii

/-! ### Discrepancy 3: Quenching Exponents in Theorem 1.4(iv) -/

section DiscrepancyTheorem14CaseIV

private lemma not_asympEquiv_case_iv_of_pos {T : ℝ} :
    ¬ AsympEquiv T
      (fun t ↦ (T - t) ^ ((1 : ℝ) / ((1 + 1) * 1 + (1 + 1) * 1)))
      (fun t ↦ (T - t) ^ ((1 : ℝ) / (1 + 1))) := by
  rw [asympEquiv_iff]
  rintro ⟨C₁, hC₁, _, _, t₀, ht₀, hbound⟩
  have ht₀_lt : t₀ < T := ht₀.2
  let b : ℝ := C₁ / 2
  have hb_pos : 0 < b := half_pos hC₁
  let δ : ℝ := min ((T - t₀) / 2) (b ^ (4 : ℕ))
  have hδ_le_left : δ ≤ (T - t₀) / 2 := min_le_left _ _
  have hδ_pos : 0 < δ := lt_min (by linarith) (pow_pos hb_pos 4)
  let t : ℝ := T - δ
  have ht_mem : t ∈ Set.Ico t₀ T := ⟨by linarith, by linarith⟩
  have h1 := (hbound t ht_mem).1
  have hsub : T - t = δ := by simp [t]
  have hexp_true : (1 : ℝ) / ((1 + 1) * 1 + (1 + 1) * 1) = (1 : ℝ) / 4 := by norm_num
  have hexp_print : (1 : ℝ) / (1 + 1) = (1 : ℝ) / 2 := by norm_num
  rw [hsub, hexp_true, hexp_print] at h1
  let r : ℝ := δ ^ ((1 : ℝ) / 4)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hδ_pos _
  have hr_le : r ≤ b := by
    have hpow_le : r ^ (4 : ℕ) ≤ b ^ (4 : ℕ) := by
      have hr4 : r ^ (4 : ℕ) = δ := by
        rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hδ_pos.le]
        norm_num
      rw [hr4]
      exact min_le_right _ _
    have hsq1 : (r ^ 2) ^ 2 ≤ (b ^ 2) ^ 2 := by
      calc (r ^ 2) ^ 2 = r ^ (4 : ℕ) := by ring
        _ ≤ b ^ (4 : ℕ) := hpow_le
        _ = (b ^ 2) ^ 2 := by ring
    have hsq2 : r ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg b]
    nlinarith [sq_nonneg (r - b)]
  have hhalf : δ ^ ((1 : ℝ) / 2) = r ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hδ_pos.le]
    norm_num
  rw [hhalf] at h1
  have hr_lt : r < C₁ := by linarith [show b = C₁ / 2 from rfl]
  nlinarith [show (r : ℝ) = δ ^ ((1 : ℝ) / 4) from rfl]

/-- Counterexample to the printed quenching exponents in Theorem 1.4(iv) (`lema.qrate.sim`):
for admissible parameters $(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 2, 2, 1, 1)$ satisfying
$p - \beta = 1 = q - \alpha$ and $T = 1/4 > 0$, the true rate
$(T - t)^{\frac{\lambda}{(1 + \alpha)\lambda + (1 + \beta)\mu}} = (T - t)^{1/4}$ and the printed
rate $(T - t)^{\frac{\lambda}{\lambda + \mu}} = (T - t)^{1/2}$ are not asymptotically equivalent
as $t \nearrow T$ (`¬ AsympEquiv T trueRate printedRate`). -/
theorem theorem1_4_case_iv_printed_exponent_false :
    let lam : ℝ := 1
    let mu : ℝ := 1
    let p : ℝ := 2
    let q : ℝ := 2
    let alpha : ℝ := 1
    let beta : ℝ := 1
    let T : ℝ := 1 / 4
    let trueRate : ℝ → ℝ := fun t ↦
      (T - t) ^ (lam / ((1 + alpha) * lam + (1 + beta) * mu))
    let printedRate : ℝ → ℝ := fun t ↦
      (T - t) ^ (lam / (lam + mu))
    IsPosParams lam mu p q alpha beta ∧
    p - beta = 1 ∧
    q - alpha = 1 ∧
    0 < T ∧
    ¬ AsympEquiv T trueRate printedRate := by
  dsimp only
  refine ⟨?_, by norm_num, by norm_num, by norm_num, not_asympEquiv_case_iv_of_pos⟩
  exact (isPosParams_iff 1 1 2 2 1 1).mpr
    ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, zero_lt_one, zero_lt_one⟩

/-- PDE-carrier counterexample to the printed $u$-component rate in Theorem 1.4(iv)
(`lema.qrate.sim`): on `smallBall1D` with Gaussian kernel `gauss1D`, admissible parameters
$(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 2, 2, 1, 1)$ ($p - \beta = 1 = q - \alpha$), and
constant positive initial data $(1/4, 1/4)$, there exists a quenching classical solution
$(u, v)$ on $[0, T_{\mathrm{fin}})$ whose spatial minimum $u(x_u(t), t)$ has true rate
$(T_{\mathrm{fin}} - t)^{1/4}$ and is not asymptotically equivalent to the printed rate
$(T_{\mathrm{fin}} - t)^{\frac{\lambda}{\lambda + \mu}} = (T_{\mathrm{fin}} - t)^{1/2}$. -/
theorem theorem1_4_case_iv_printed_rate_false :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (J : EuclideanSpace ℝ (Fin 1) → ℝ)
      (lam mu p q alpha beta : ℝ) (u₀ v₀ : C(closure Ω, ℝ)) (T_fin : ℝ)
      (u v : ℝ → C(closure Ω, ℝ)) (hΩ : IsNonlocalDomain Ω),
      IsNonlocalKernel J ∧
      IsPosParams lam mu p q alpha beta ∧
      p - beta = 1 ∧
      q - alpha = 1 ∧
      IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀
        (T_fin : WithTop ℝ) u v ∧
      Quenches T_fin u v ∧
      let x_u : ℝ → closure Ω := fun t ↦ spatialMinPt hΩ.nonempty hΩ.isBounded (u t)
      ¬ AsympEquiv T_fin
        (fun t ↦ (T_fin - t) ^ (lam / (lam + mu)))
        (fun t ↦ u t (x_u t)) := by
  have hp : IsPosParams 1 1 2 2 1 1 := (isPosParams_iff 1 1 2 2 1 1).mpr
    ⟨zero_lt_one, zero_lt_one, by norm_num, by norm_num, zero_lt_one, zero_lt_one⟩
  obtain ⟨u₀, v₀, T_fin, u, v, hsol, hq⟩ := exists_smallBall1D_quenches_of_params hp
  have hrate := (simultaneous_quenching_rate_case_iv smallBall1D_isNonlocal gauss1D_isNonlocal
    hp hsol hq (by norm_num) (by norm_num)).1
  dsimp only at hrate
  refine ⟨smallBall1D, gauss1D, 1, 1, 2, 2, 1, 1, u₀, v₀, T_fin, u, v,
    smallBall1D_isNonlocal, gauss1D_isNonlocal, hp, by norm_num, by norm_num, hsol, hq, ?_⟩
  exact asympEquiv_neg_of_asympEquiv hrate not_asympEquiv_case_iv_of_pos

end DiscrepancyTheorem14CaseIV

end Papers.arxiv_2512_13291
