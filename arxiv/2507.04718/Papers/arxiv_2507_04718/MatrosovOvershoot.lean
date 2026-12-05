module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Akbarian, "Beyond the stability",
   arXiv:2507.04718, https://arxiv.org/abs/2507.04718v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04718.MatrosovCriterion
public import Papers.arxiv_2507_04718.OvershootStability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Overshoot Lyapunov Construction from Matrosov's Stability Criterion

Formalizes Corollary 1 and its proof structure (`report.tex`, lines 113–188, equations
`(equ.10)`–`(equ.16)`) of Majid Akbarian, *Beyond the stability*, `arXiv:2507.04718v1` (2025),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04718.matrosovAnnularSet` and
  `dwell_and_integral_abs_lyapunovDeriv_le`: annular neighborhood of $E(V^* = 0)$ (`(equ.13)`)
  and single-visit dwell-time and $|\dot{W}|$ integral bounds (`(equ.14)`).
- `Papers.arxiv_2507_04718.rawMatrosovOvershoot`, `rawMatrosovDecayRate`,
  `lyapunovDeriv_sub_max_rawMatrosovOvershoot_le`, and
  `not_continuousOn_rawMatrosov_planarDampedOscillator`: the piecewise definitions from
  `(equ.12)` and `(equ.16)`, their pointwise dissipation inequality, and their discontinuity on
  every neighborhood of the origin for the planar linear damped oscillator.
- `Papers.arxiv_2507_04718.exists_overshoot_of_uas`,
  `exists_overshoot_of_matrosov`, and `corollary1_exists_overshoot_of_matrosov`: dyadic
  hinge-series construction producing a continuous positive-definite $V_3$, continuous
  $W^*(t, x) = V_3(x)$ with $W^*(t, 0) = 0$, and bounded continuous $M$ with $M(0) = 0$ on a
  neighborhood $B_c(0) \subseteq B_H(0)$ (`(equ.10)`) satisfying all conditions of Theorem 2
  (both finite-horizon and improper-integral forms) with the same $V$.
- `Papers.arxiv_2507_04718.planarDampedOscillator_corollary1_witness`: concrete intended-domain
  instantiation of Corollary 1 on `ODE.planarDampedOscillator`.

## Source correspondence

- Annular neighborhood `(equ.13)` and single-visit integral bound `(equ.14)`
  (`report.tex:138-153`): `matrosovAnnularSet`, `mem_matrosovAnnularSet_iff_infDist`,
  `dwell_and_integral_abs_lyapunovDeriv_le`.
- Corollary 1 (`report.tex:113-188`, `\label{equ.10}`–`\label{equ.16}`):
  `exists_overshoot_of_uas`, `exists_overshoot_of_matrosov`,
  `corollary1_exists_overshoot_of_matrosov`, `planarDampedOscillator_corollary1_witness`.

## Formalization Notes

- **Errata 3 (discontinuity of raw piecewise $W^*$ and $V_3$ in Corollary 1)**: In the proof of
  Corollary 1, `(equ.12)` (`report.tex:125-131`) defines $W^*(t, x) = 0$ for $V^*(x) < 0$ and
  $|\dot{W}(t, x)|$ for $V^*(x) = 0$, and `report.tex:181-185` defines $V_3$ piecewise by
  $-V^*(x)$ for $V^*(x) < 0$ and $|\dot{W}(t, x)|$ for $V^*(x) = 0$. On the autonomous planar
  damped oscillator $\dot{x} = (x_2, -x_1 - x_2)$
  (`not_continuousOn_rawMatrosov_planarDampedOscillator`), both piecewise functions fail continuity
  at every nonzero point $(r, 0)$ of $E(V^* = 0)$ on every ball $B_c(0)$ ($c > 0$), violating the
  continuity hypotheses on $W^*$ and $V_3$ in Theorems 1 and 2. Replacing the discontinuous
  indicator switch by a uniformly convergent dyadic hinge series on the attraction ball $B_c(0)$
  from `(equ.10)` restores full continuity, positive definiteness, boundedness, and integrability
  while preserving the original $V$.
-/

public section

namespace Papers.arxiv_2507_04718

open ODE Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

/-! ### 1. Annular Ensemble Neighborhood & Single-Visit Integral Bounds (`(equ.13)`–`(equ.14)`) -/

/-- Annular neighborhood $U = \{x \in D \mid \alpha < \|x\| < A,\; \exists x_0 \in E(V^* = 0),\;
\mathrm{dist}(x, x_0) < r_1\}$ around the zero-dissipation ensemble. -/
def matrosovAnnularSet {E : Type*} [NormedAddCommGroup E] (D : Set E) (Vstar : E → ℝ)
    (α A r₁ : ℝ) : Set E :=
  {x ∈ D | α < ‖x‖ ∧ ‖x‖ < A ∧ ∃ x₀ ∈ zeroDissipationEnsemble D Vstar, dist x x₀ < r₁}

theorem matrosovAnnularSet_def {E : Type*} [NormedAddCommGroup E] (D : Set E) (Vstar : E → ℝ)
    (α A r₁ : ℝ) :
    matrosovAnnularSet D Vstar α A r₁ =
      {x ∈ D | α < ‖x‖ ∧ ‖x‖ < A ∧ ∃ x₀ ∈ zeroDissipationEnsemble D Vstar, dist x x₀ < r₁} := by
  rfl

@[simp, grind =]
theorem mem_matrosovAnnularSet_iff {E : Type*} [NormedAddCommGroup E] {D : Set E}
    {Vstar : E → ℝ} {α A r₁ : ℝ} {x : E} :
    x ∈ matrosovAnnularSet D Vstar α A r₁ ↔
      x ∈ D ∧ α < ‖x‖ ∧ ‖x‖ < A ∧ ∃ x₀ ∈ zeroDissipationEnsemble D Vstar, dist x x₀ < r₁ := by
  rfl

/-- When $0 \in D$ and $V^*(0) = 0$, membership in `matrosovAnnularSet D Vstar α A r₁` is
equivalent to $\alpha < \|x\| < A$ and $\mathrm{infDist}(x, E(V^* = 0)) < r_1$ on $D$. -/
theorem mem_matrosovAnnularSet_iff_infDist {E : Type*} [NormedAddCommGroup E] {D : Set E}
    {Vstar : E → ℝ} {α A r₁ : ℝ} (h0D : (0 : E) ∈ D) (hVstar0 : Vstar 0 = 0) {x : E} :
    x ∈ matrosovAnnularSet D Vstar α A r₁ ↔
      x ∈ D ∧ α < ‖x‖ ∧ ‖x‖ < A ∧
        Metric.infDist x (zeroDissipationEnsemble D Vstar) < r₁ := by
  rw [mem_matrosovAnnularSet_iff,
    Metric.infDist_lt_iff (nonempty_zeroDissipationEnsemble h0D hVstar0)]

private lemma sign_const_on_Icc_of_abs_gt {g : ℝ → ℝ} {a b ξ : ℝ} (hξ : 0 < ξ)
    (hcont : ContinuousOn g (Icc a b)) (habs : ∀ τ ∈ Icc a b, ξ < |g τ|) :
    (∀ τ ∈ Icc a b, ξ < g τ) ∨ (∀ τ ∈ Icc a b, g τ < -ξ) := by
  by_cases hab : a ≤ b
  · rcases lt_abs.mp (habs a (left_mem_Icc.mpr hab)) with hpos | hneg
    · refine Or.inl fun τ hτ ↦ (lt_abs.mp (habs τ hτ)).resolve_right fun hgτ ↦ ?_
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' hτ.1 (hcont.mono (Icc_subset_Icc_right hτ.2))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (g τ) (g a))
      linarith [habs s ⟨hs.1, hs.2.trans hτ.2⟩, show |g s| = 0 by simp [hgs]]
    · refine Or.inr fun τ hτ ↦ ?_
      rcases lt_abs.mp (habs τ hτ) with hgτ | hgτ
      · obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc hτ.1
          (hcont.mono (Icc_subset_Icc_right hτ.2))
          (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (g a) (g τ))
        linarith [habs s ⟨hs.1, hs.2.trans hτ.2⟩, show |g s| = 0 by simp [hgs]]
      · linarith
  · exact Or.inl fun τ hτ ↦ False.elim (hab (hτ.1.trans hτ.2))

/-- **Single-visit dwell-time and $|\dot{W}|$ integral bound**: along any local solution $x$ on
$[a, b]$ within an open domain $D$ on which $|\dot{W}(\tau, x(\tau))| > \xi > 0$ and
$|W(\tau, x(\tau))| \le B$, the visit duration satisfies $b - a \le 2 B / \xi$ and the integral of
$|\dot{W}|$ equals $|W(b, x(b)) - W(a, x(a))| \le 2 B$. -/
theorem dwell_and_integral_abs_lyapunovDeriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E → E} {D : Set E} {W : ℝ → E → ℝ}
    {a b ξ B : ℝ} {x₀ : E} {x : ℝ → E}
    (hD : IsOpen D) (hξ : 0 < ξ)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ D))
    (hf_lip : IsLocallyLipschitzInState f D)
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ D))
    (hx : IsNonautLocalSol f D a b x₀ x)
    (habs : ∀ τ ∈ Icc a b, ξ < |lyapunovDeriv W f τ (x τ)|)
    (hW_le : ∀ τ ∈ Icc a b, |W τ (x τ)| ≤ B) :
    b - a ≤ 2 * B / ξ ∧
      ∫ τ in a..b, |lyapunovDeriv W f τ (x τ)| = |W b (x b) - W a (x a)| ∧
      ∫ τ in a..b, |lyapunovDeriv W f τ (x τ)| ≤ 2 * B := by
  have hab : a ≤ b := hx.le_t₁
  let g : ℝ → ℝ := fun τ ↦ lyapunovDeriv W f τ (x τ)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (continuousOn_lyapunovDeriv hD hW hf_cont).comp (continuousOn_id.prodMk hx.continuousOn)
      fun τ hτ ↦ ⟨hx.nonneg_t₀.trans hτ.1, hx.mem_domain hτ⟩
  obtain ⟨hint_g, hftc⟩ := lyapunov_sub_eq_intervalIntegral hD hW
    (IsPiecewiseContinuousInTime.of_continuousOn hf_cont) hf_lip hx
  have hint_abs : IntervalIntegrable (fun τ ↦ |g τ|) volume a b :=
    hg_cont.abs.intervalIntegrable_of_Icc hab
  have hWa := abs_le.mp (hW_le a (left_mem_Icc.mpr hab))
  have hWb := abs_le.mp (hW_le b (right_mem_Icc.mpr hab))
  have hint_eq : ∫ τ in a..b, |g τ| = |W b (x b) - W a (x a)| := by
    rcases sign_const_on_Icc_of_abs_gt hξ hg_cont habs with hpos | hneg
    · have hcongr : EqOn (fun τ ↦ |g τ|) g (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact fun τ hτ ↦ abs_of_pos (hξ.trans (hpos τ hτ))
      rw [intervalIntegral.integral_congr hcongr, ← hftc]
      have hge : 0 ≤ ∫ τ in a..b, g τ :=
        intervalIntegral.integral_nonneg hab fun τ hτ ↦ (hξ.trans (hpos τ hτ)).le
      exact (abs_of_nonneg (hftc ▸ hge)).symm
    · have hcongr : EqOn (fun τ ↦ |g τ|) (fun τ ↦ -g τ) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact fun τ hτ ↦ abs_of_neg ((hneg τ hτ).trans (neg_lt_zero.mpr hξ))
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, ← hftc]
      have hge : 0 ≤ ∫ τ in a..b, -g τ :=
        intervalIntegral.integral_nonneg hab fun τ hτ ↦ by linarith [hneg τ hτ, hξ]
      rw [intervalIntegral.integral_neg, ← hftc] at hge
      exact (abs_of_nonpos (by linarith)).symm
  have hdiff_le : |W b (x b) - W a (x a)| ≤ 2 * B :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hxi_le : (b - a) * ξ ≤ ∫ τ in a..b, |g τ| := by
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_abs
      fun τ hτ ↦ (habs τ hτ).le
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  exact ⟨(le_div_iff₀ hξ).mpr (hxi_le.trans (hint_eq.le.trans hdiff_le)),
    hint_eq, hint_eq.le.trans hdiff_le⟩

/-! ### 2. Discontinuity of the Raw Piecewise Ansatz (Errata 3) -/

/-- Raw piecewise overshoot function switching from $0$ on $\{V^* < 0\}$ to $|\dot{W}(t, x)|$ on
$\{V^* \ge 0\}$. -/
noncomputable def rawMatrosovOvershoot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Vstar : E → ℝ) (W : ℝ → E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) : ℝ :=
  if Vstar x < 0 then 0 else |lyapunovDeriv W f t x|

theorem rawMatrosovOvershoot_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Vstar : E → ℝ) (W : ℝ → E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) :
    rawMatrosovOvershoot Vstar W f t x =
      (if Vstar x < 0 then 0 else |lyapunovDeriv W f t x|) := by rfl

@[simp, grind =]
theorem rawMatrosovOvershoot_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Vstar : E → ℝ) (W : ℝ → E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) :
    rawMatrosovOvershoot Vstar W f t x =
      (if Vstar x < 0 then 0 else |lyapunovDeriv W f t x|) := by rfl

/-- Raw piecewise decay function switching from $-V^*(x)$ on $\{V^* < 0\}$ to $|\dot{W}(t, x)|$ on
$\{V^* \ge 0\}$. -/
noncomputable def rawMatrosovDecayRate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Vstar : E → ℝ) (W : ℝ → E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) : ℝ :=
  if Vstar x < 0 then -Vstar x else |lyapunovDeriv W f t x|

theorem rawMatrosovDecayRate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Vstar : E → ℝ) (W : ℝ → E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) :
    rawMatrosovDecayRate Vstar W f t x =
      (if Vstar x < 0 then -Vstar x else |lyapunovDeriv W f t x|) := by rfl

@[simp, grind =]
theorem rawMatrosovDecayRate_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Vstar : E → ℝ) (W : ℝ → E → ℝ) (f : ℝ → E → E) (t : ℝ) (x : E) :
    rawMatrosovDecayRate Vstar W f t x =
      (if Vstar x < 0 then -Vstar x else |lyapunovDeriv W f t x|) := by rfl

/-- Pointwise algebraic dissipation inequality for `rawMatrosovOvershoot` and
`rawMatrosovDecayRate` whenever $\dot{V}(t, x) \le V^*(x) \le 0$. -/
theorem lyapunovDeriv_sub_max_rawMatrosovOvershoot_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V W : ℝ → E → ℝ} {f : ℝ → E → E} {Vstar : E → ℝ} {t : ℝ} {x : E}
    (hV_deriv : lyapunovDeriv V f t x ≤ Vstar x) (hVstar_nonpos : Vstar x ≤ 0) :
    lyapunovDeriv V f t x - max (rawMatrosovOvershoot Vstar W f t x) 0 ≤
      -rawMatrosovDecayRate Vstar W f t x := by
  rw [rawMatrosovOvershoot_apply, rawMatrosovDecayRate_apply]
  split_ifs with hlt
  · simp only [max_self, sub_zero, neg_neg]
    exact hV_deriv
  · rw [max_eq_left (abs_nonneg (lyapunovDeriv W f t x))]
    have h0 : Vstar x = 0 := le_antisymm hVstar_nonpos (not_lt.mp hlt)
    linarith

private lemma lyapunovDeriv_coordProd_planarDampedOscillator (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lyapunovDeriv (fun _ (y : EuclideanSpace ℝ (Fin 2)) ↦ y 0 * y 1)
      planarDampedOscillator t x = x 1 ^ 2 - x 0 ^ 2 - x 0 * x 1 := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 1)
      (proj0 x • proj1 + proj1 x • proj0) x :=
    proj0.hasFDerivAt.mul proj1.hasFDerivAt
  rw [lyapunovDeriv_const_time, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  dsimp only [proj0, proj1]
  simp only [EuclideanSpace.proj, PiLp.proj_apply, planarDampedOscillator_apply_zero,
    planarDampedOscillator_apply_one]
  ring

/-- **Counterexample to continuity of the raw piecewise ansatz**: on `ODE.planarDampedOscillator`
with $V^*(x) = -x_2^2$ and $W(t, x) = x_1 x_2$, all Matrosov hypotheses hold on `ball 0 1` and
`rawMatrosovDecayRate` is independent of $t$, yet for **every** neighborhood radius $c > 0$,
neither `Function.uncurry (rawMatrosovOvershoot ...)` on $[0, \infty) \times B_c(0)$ nor
`rawMatrosovDecayRate ... 0` on $B_c(0)$ is continuous. -/
theorem not_continuousOn_rawMatrosov_planarDampedOscillator :
    let Vstar : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 1) ^ 2
    let W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 * x 1
    IsNonautUniformlyAsymptoticallyStable planarDampedOscillator (ball 0 1) ∧
    (∀ t₁ t₂ x, rawMatrosovDecayRate Vstar W planarDampedOscillator t₁ x =
      rawMatrosovDecayRate Vstar W planarDampedOscillator t₂ x) ∧
    ∀ c > 0,
      ¬ ContinuousOn
        (Function.uncurry (rawMatrosovOvershoot Vstar W planarDampedOscillator))
        (Ici 0 ×ˢ ball 0 c) ∧
      ¬ ContinuousOn (rawMatrosovDecayRate Vstar W planarDampedOscillator 0) (ball 0 c) := by
  dsimp only
  refine ⟨isNonautUniformlyAsymptoticallyStable_planarDampedOscillator, fun t₁ t₂ x ↦ ?_,
    fun c hc ↦ ?_⟩
  · simp only [rawMatrosovDecayRate_apply, lyapunovDeriv_coordProd_planarDampedOscillator]
  · let r : ℝ := min (c / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hc) (by norm_num)
    have hr_lt_c : r < c := (min_le_left _ _).trans_lt (half_lt_self hc)
    let xstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
    have hxstar_mem : xstar ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) c := by
      rw [mem_ball_zero_iff]
      have hsq : ‖xstar‖ ^ 2 = r ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [xstar, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg xstar]
    let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![r, 1 / ((k : ℝ) + 1)]
    have h0_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq_tendsto : Tendsto seq atTop (𝓝 xstar) := by
      have hseq_eq_add : seq = fun k : ℕ ↦
          xstar + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext k i; fin_cases i <;> simp [seq, xstar]
      simpa [hseq_eq_add] using
        tendsto_const_nhds.add (h0_nat.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hVstar_neg : ∀ k : ℕ, -(seq k 1) ^ 2 < 0 := fun k ↦ by
      have hpos : 0 < seq k 1 := by
        dsimp only [seq]
        change 0 < 1 / ((k : ℝ) + 1)
        positivity
      exact neg_lt_zero.mpr (sq_pos_of_pos hpos)
    have hVstar_xstar : ¬ (-(xstar 1) ^ 2 < 0) := by simp [xstar]
    have hW_xstar : |lyapunovDeriv (fun _ (y : EuclideanSpace ℝ (Fin 2)) ↦ y 0 * y 1)
        planarDampedOscillator 0 xstar| = r ^ 2 := by
      rw [lyapunovDeriv_coordProd_planarDampedOscillator]
      simp [xstar, abs_of_nonneg (sq_nonneg r)]
    constructor
    · intro hcont
      have hp_mem : ((0 : ℝ), xstar) ∈ Ici (0 : ℝ) ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) c :=
        ⟨le_rfl, hxstar_mem⟩
      have hp_tendsto : Tendsto (fun k : ℕ ↦ ((0 : ℝ), seq k)) atTop
          (𝓝[Ici (0 : ℝ) ×ˢ ball 0 c] ((0 : ℝ), xstar)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds hseq_tendsto, ?_⟩
        filter_upwards [(isOpen_ball.mem_nhds hxstar_mem |> hseq_tendsto.eventually)] with k hk
        exact ⟨le_rfl, hk⟩
      have hlim := (hcont ((0 : ℝ), xstar) hp_mem).tendsto.comp hp_tendsto
      have hzero : (fun k : ℕ ↦ rawMatrosovOvershoot (fun x ↦ -(x 1) ^ 2)
          (fun _ x ↦ x 0 * x 1) planarDampedOscillator 0 (seq k)) = fun _ ↦ (0 : ℝ) := by
        ext k
        rw [rawMatrosovOvershoot_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h (hVstar_neg k))]
      have hval : rawMatrosovOvershoot (fun x ↦ -(x 1) ^ 2)
          (fun _ x ↦ x 0 * x 1) planarDampedOscillator 0 xstar = r ^ 2 := by
        rw [rawMatrosovOvershoot_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hVstar_xstar h),
          hW_xstar]
      change Tendsto (fun k : ℕ ↦ rawMatrosovOvershoot (fun x ↦ -(x 1) ^ 2)
        (fun _ x ↦ x 0 * x 1) planarDampedOscillator 0 (seq k)) atTop
        (𝓝 (rawMatrosovOvershoot (fun x ↦ -(x 1) ^ 2)
          (fun _ x ↦ x 0 * x 1) planarDampedOscillator 0 xstar)) at hlim
      rw [hzero, hval] at hlim
      have heq : (0 : ℝ) = r ^ 2 := tendsto_nhds_unique tendsto_const_nhds hlim
      nlinarith [sq_pos_of_pos hr_pos]
    · intro hcont
      have hcat := hcont.continuousAt (isOpen_ball.mem_nhds hxstar_mem)
      have hlim := hcat.tendsto.comp hseq_tendsto
      have hseq_eq : (fun k : ℕ ↦ rawMatrosovDecayRate (fun x ↦ -(x 1) ^ 2)
          (fun _ x ↦ x 0 * x 1) planarDampedOscillator 0 (seq k)) =
          fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2 := by
        ext k
        rw [rawMatrosovDecayRate_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h (hVstar_neg k)),
          neg_neg]
        dsimp only [seq]
        rfl
      have hval : rawMatrosovDecayRate (fun x ↦ -(x 1) ^ 2)
          (fun _ x ↦ x 0 * x 1) planarDampedOscillator 0 xstar = r ^ 2 := by
        rw [rawMatrosovDecayRate_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hVstar_xstar h),
          hW_xstar]
      change Tendsto (fun k : ℕ ↦ rawMatrosovDecayRate (fun x ↦ -(x 1) ^ 2)
        (fun _ x ↦ x 0 * x 1) planarDampedOscillator 0 (seq k)) atTop
        (𝓝 (rawMatrosovDecayRate (fun x ↦ -(x 1) ^ 2)
          (fun _ x ↦ x 0 * x 1) planarDampedOscillator 0 xstar)) at hlim
      rw [hseq_eq, hval] at hlim
      have h02 : (0 : ℝ) ^ 2 = 0 := by norm_num
      have ht0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) :=
        h02 ▸ h0_nat.pow 2
      have heq : (0 : ℝ) = r ^ 2 := tendsto_nhds_unique ht0 hlim
      nlinarith [sq_pos_of_pos hr_pos]

/-! ### 3. Dyadic Hinge-Series Construction & Repaired Corollary 1 -/

section DyadicHingeConstruction

private noncomputable def dyadicHinge {E : Type*} [SeminormedAddCommGroup E]
    (Tk : ℕ → ℝ) (k : ℕ) (x : E) : ℝ :=
  ((1 : ℝ) / 2 / 2 ^ k / max (Tk k) 1) * max (min (‖x‖ - (1 / 2 : ℝ) ^ k) 1) 0

private noncomputable def dyadicRamp {E : Type*} [SeminormedAddCommGroup E]
    (δk : ℕ → ℝ) (k : ℕ) (x : E) : ℝ :=
  ((1 : ℝ) / 2 / 2 ^ k) * min (2 * ‖x‖ / δk k) 1

private lemma dyadicHinge_bounds {E : Type*} [SeminormedAddCommGroup E]
    (Tk : ℕ → ℝ) (k : ℕ) (x : E) :
    0 ≤ dyadicHinge Tk k x ∧ dyadicHinge Tk k x ≤ (1 : ℝ) / 2 / 2 ^ k := by
  have hT : 1 ≤ max (Tk k) 1 := le_max_right _ _
  have hT_pos : 0 < max (Tk k) 1 := zero_lt_one.trans_le hT
  have hm0 : 0 ≤ max (min (‖x‖ - (1 / 2 : ℝ) ^ k) 1) 0 := le_max_right _ _
  have hm1 : max (min (‖x‖ - (1 / 2 : ℝ) ^ k) 1) 0 ≤ 1 :=
    max_le (min_le_right _ _) zero_le_one
  have hc_nonneg : 0 ≤ (1 : ℝ) / 2 / 2 ^ k := by positivity
  unfold dyadicHinge
  refine ⟨by positivity, ?_⟩
  calc ((1 : ℝ) / 2 / 2 ^ k / max (Tk k) 1) * max (min (‖x‖ - (1 / 2 : ℝ) ^ k) 1) 0
    _ ≤ ((1 : ℝ) / 2 / 2 ^ k / max (Tk k) 1) * 1 :=
        mul_le_mul_of_nonneg_left hm1 (div_nonneg hc_nonneg hT_pos.le)
    _ = ((1 : ℝ) / 2 / 2 ^ k) / max (Tk k) 1 := mul_one _
    _ ≤ (1 : ℝ) / 2 / 2 ^ k := div_le_self hc_nonneg hT

private lemma dyadicRamp_bounds {E : Type*} [SeminormedAddCommGroup E]
    {δk : ℕ → ℝ} (hδk : ∀ k, 0 < δk k) (k : ℕ) (x : E) :
    0 ≤ dyadicRamp δk k x ∧ dyadicRamp δk k x ≤ (1 : ℝ) / 2 / 2 ^ k := by
  have hm0 : 0 ≤ min (2 * ‖x‖ / δk k) 1 := le_min (by have := hδk k; positivity) zero_le_one
  have hm1 : min (2 * ‖x‖ / δk k) 1 ≤ 1 := min_le_right _ _
  unfold dyadicRamp
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity) hm1⟩

private lemma integrableOn_Ici_and_le_of_intervalIntegral_le {g : ℝ → ℝ} {t₀ B : ℝ}
    (hg_cont : ∀ t₁ ≥ t₀, ContinuousOn g (Icc t₀ t₁)) (hg_nonneg : ∀ τ ≥ t₀, 0 ≤ g τ)
    (hle : ∀ t₁ ≥ t₀, ∫ τ in t₀..t₁, g τ ≤ B) :
    IntegrableOn g (Ici t₀) ∧ ∫ τ in Ici t₀, g τ ≤ B := by
  let b : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ)
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left atTop t₀ tendsto_natCast_atTop_atTop
  have hfi : ∀ k : ℕ, IntegrableOn g (Ioc t₀ (b k)) volume := fun k ↦ by
    have hk : t₀ ≤ b k := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hk).mp
      ((hg_cont (b k) hk).intervalIntegrable_of_Icc hk)
  have hnorm_le : ∀ᶠ k : ℕ in atTop, (∫ τ in t₀..b k, ‖g τ‖) ≤ B := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hk : t₀ ≤ b k := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcongr : EqOn (fun τ ↦ ‖g τ‖) g (uIcc t₀ (b k)) := by
      rw [uIcc_of_le hk]
      exact fun τ hτ ↦ Real.norm_of_nonneg (hg_nonneg τ hτ.1)
    rw [intervalIntegral.integral_congr hcongr]
    exact hle (b k) hk
  have hint_Ioi : IntegrableOn g (Ioi t₀) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded B t₀ hfi hb hnorm_le
  have htend := intervalIntegral_tendsto_integral_Ioi t₀ hint_Ioi hb
  have hval_Ioi : ∫ τ in Ioi t₀, g τ ≤ B :=
    le_of_tendsto htend <| Filter.Eventually.of_forall fun k ↦
      hle (b k) (by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k])
  exact ⟨hint_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm,
    (integral_Ici_eq_integral_Ioi (f := g)).trans_le hval_Ioi⟩

private lemma integral_dyadicHinge_le_dyadicRamp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {H : ℝ} {δk Tk : ℕ → ℝ}
    (hδk_pos : ∀ k, 0 < δk k)
    {k : ℕ} {t₀ t₁ : ℝ} (ht₁ : t₀ ≤ t₁) {x₀ : E} {y : ℝ → E}
    (hy : IsNonautGlobalSol f (ball 0 H) t₀ x₀ y)
    (h_stay : ‖x₀‖ < δk k → ∀ τ ≥ t₀, ‖y τ‖ < (1 / 2 : ℝ) ^ k)
    (h_attr : ∀ τ ≥ t₀ + Tk k, ‖y τ‖ < (1 / 2 : ℝ) ^ k) :
    ∫ τ in t₀..t₁, dyadicHinge Tk k (y τ) ≤ dyadicRamp δk k x₀ := by
  have hy_loc := hy.localSol ht₁
  have hφ_cont : Continuous (dyadicHinge Tk k : E → ℝ) := by
    unfold dyadicHinge; fun_prop
  by_cases hsmall : ‖x₀‖ ≤ δk k / 2
  · have hlt_δ : ‖x₀‖ < δk k := hsmall.trans_lt (half_lt_self (hδk_pos k))
    have hzero : EqOn (fun τ ↦ dyadicHinge Tk k (y τ)) (fun _ ↦ (0 : ℝ)) (uIcc t₀ t₁) := by
      rw [uIcc_of_le ht₁]
      intro τ hτ
      have hyτ : ‖y τ‖ - (1 / 2 : ℝ) ^ k ≤ 0 :=
        sub_nonpos.mpr (h_stay hlt_δ τ hτ.1).le
      have hmin_nonpos : min (‖y τ‖ - (1 / 2 : ℝ) ^ k) 1 ≤ 0 :=
        (min_le_left _ _).trans hyτ
      dsimp only [dyadicHinge]
      rw [max_eq_right hmin_nonpos, mul_zero]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    exact (dyadicRamp_bounds hδk_pos k x₀).1
  · push Not at hsmall
    have hramp_eq : dyadicRamp δk k x₀ = (1 : ℝ) / 2 / 2 ^ k := by
      have hge1 : 1 ≤ 2 * ‖x₀‖ / δk k := (le_div_iff₀ (hδk_pos k)).mpr (by linarith)
      unfold dyadicRamp
      rw [min_eq_right hge1, mul_one]
    rw [hramp_eq]
    let Tbar : ℝ := max (Tk k) 1
    have hTbar_pos : 0 < Tbar := zero_lt_one.trans_le (le_max_right _ _)
    let m : ℝ := min t₁ (t₀ + Tbar)
    have ht₀m : t₀ ≤ m := le_min ht₁ (by linarith)
    have hmt₁ : m ≤ t₁ := min_le_left _ _
    have hint_all : IntervalIntegrable (fun τ ↦ dyadicHinge Tk k (y τ)) volume t₀ t₁ :=
      (hφ_cont.comp_continuousOn hy_loc.continuousOn).intervalIntegrable_of_Icc ht₁
    have hm_mem : m ∈ uIcc t₀ t₁ := mem_uIcc.mpr (Or.inl ⟨ht₀m, hmt₁⟩)
    have hint1 := hint_all.mono_set (uIcc_subset_uIcc_left hm_mem)
    have hint2 := hint_all.mono_set (uIcc_subset_uIcc_right hm_mem)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have htail_zero : ∫ τ in m..t₁, dyadicHinge Tk k (y τ) = 0 := by
      rcases eq_or_lt_of_le hmt₁ with heq | hlt
      · rw [heq]; simp
      · have hm_eq : m = t₀ + Tbar := min_eq_right_of_lt (by
          by_contra hge; exact hlt.ne (min_eq_left (not_lt.mp hge)))
        have hzero : EqOn (fun τ ↦ dyadicHinge Tk k (y τ)) (fun _ ↦ (0 : ℝ)) (uIcc m t₁) := by
          rw [uIcc_of_le hmt₁]
          intro τ hτ
          have hτ_ge : t₀ + Tk k ≤ τ := by
            have : Tk k ≤ Tbar := le_max_left _ _
            linarith [hτ.1, hm_eq]
          have hyτ : ‖y τ‖ - (1 / 2 : ℝ) ^ k ≤ 0 :=
            sub_nonpos.mpr (h_attr τ hτ_ge).le
          dsimp only [dyadicHinge]
          rw [max_eq_right ((min_le_left _ _).trans hyτ), mul_zero]
        rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    rw [htail_zero, add_zero]
    have hcap : ∀ τ ∈ Icc t₀ m, dyadicHinge Tk k (y τ) ≤ (1 : ℝ) / 2 / 2 ^ k / Tbar := fun τ _ ↦ by
      have hm1 : max (min (‖y τ‖ - (1 / 2 : ℝ) ^ k) 1) 0 ≤ 1 :=
        max_le (min_le_right _ _) zero_le_one
      unfold dyadicHinge
      exact mul_le_of_le_one_right (by positivity) hm1
    have h1 := intervalIntegral.integral_mono_on ht₀m hint1 intervalIntegrable_const hcap
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hm_sub : m - t₀ ≤ Tbar := by
      have : m ≤ t₀ + Tbar := min_le_right _ _
      linarith
    calc ∫ τ in t₀..m, dyadicHinge Tk k (y τ)
      _ ≤ (m - t₀) * ((1 : ℝ) / 2 / 2 ^ k / Tbar) := h1
      _ ≤ Tbar * ((1 : ℝ) / 2 / 2 ^ k / Tbar) :=
          mul_le_mul_of_nonneg_right hm_sub (by positivity)
      _ = (1 : ℝ) / 2 / 2 ^ k := by field_simp [hTbar_pos.ne']

private lemma intervalIntegrable_and_integral_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ → ℝ} {a b : ℝ} (hF : ∀ k ∈ s, IntervalIntegrable (F k) volume a b) :
    IntervalIntegrable (fun τ ↦ ∑ k ∈ s, F k τ) volume a b ∧
      (∫ τ in a..b, ∑ k ∈ s, F k τ) = ∑ k ∈ s, ∫ τ in a..b, F k τ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons j s hj ih =>
    have hF_j : IntervalIntegrable (F j) volume a b := hF j (Finset.mem_cons_self j s)
    have hF_s : ∀ k ∈ s, IntervalIntegrable (F k) volume a b :=
      fun k hk ↦ hF k (Finset.mem_cons.mpr (Or.inr hk))
    obtain ⟨hint_s, heq_s⟩ := ih hF_s
    have hfun : (fun τ ↦ ∑ k ∈ s.cons j hj, F k τ) = fun τ ↦ F j τ + ∑ k ∈ s, F k τ := by
      ext τ; exact Finset.sum_cons hj
    rw [hfun, Finset.sum_cons hj]
    exact ⟨hF_j.add hint_s, (intervalIntegral.integral_add hF_j hint_s).trans (by rw [heq_s])⟩

/-- **General overshoot Lyapunov construction from uniform asymptotic stability**: if $x = 0$ is
uniformly asymptotically stable on `ball 0 H` in a proper real Banach space $E$, and $V$ is a
decrescent $C^1$ Lyapunov function with $\dot{V}(t, x) \le 0$ on $[0, \infty) \times B_H(0)$,
then there exist an attraction radius $c \in (0, H]$, a continuous positive-definite rate $V_3$,
a continuous overshoot rate $W^*(t, x) = V_3(x)$ with $W^*(t, 0) = 0$, and a bounded continuous
bound $M$ with $0 \le M(x_0) \le 1$ and $M(0) = 0$ satisfying all overshoot asymptotic stability
hypotheses (both finite-horizon and improper-integral forms) on `ball 0 c` with the same $V$. -/
theorem exists_overshoot_of_uas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : ℝ → E → E} {H : ℝ} {V : ℝ → E → ℝ} {V₁ V₂ : E → ℝ}
    (hH : 0 < H) (hf_pc : IsPiecewiseContinuousInTime f (ball 0 H))
    (hf_lip : IsLocallyLipschitzInState f (ball 0 H))
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ ball 0 H))
    (hV₁_cont : ContinuousOn V₁ (ball 0 H)) (hV₁_pd : IsPositiveDefiniteOn V₁ (ball 0 H))
    (hV₂_cont : ContinuousOn V₂ (ball 0 H)) (hV₂_pd : IsPositiveDefiniteOn V₂ (ball 0 H))
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V₁ x ≤ V t x)
    (hV_hi : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V t x ≤ V₂ x)
    (hV_nonpos : ∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x ≤ 0)
    (huas : IsNonautUniformlyAsymptoticallyStable f (ball 0 H)) :
    ∃ c ∈ Ioc 0 H, ∃ (Wstar : ℝ → E → ℝ) (V₃ M : E → ℝ),
      let D₀ : Set E := ball 0 c
      ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D₀) ∧
      (∀ t ≥ 0, Wstar t 0 = 0) ∧
      ContinuousOn V₃ D₀ ∧ IsPositiveDefiniteOn V₃ D₀ ∧
      ContinuousOn M D₀ ∧ M 0 = 0 ∧ (∀ x₀ ∈ D₀, 0 ≤ M x₀ ∧ |M x₀| ≤ 1) ∧
      (∀ t₀ ≥ 0, ∀ x₀ ∈ D₀, ∃ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y) ∧
      (∀ t₀ ≥ 0, ∀ x₀ ∈ D₀, ∀ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y →
        IntegrableOn (fun τ ↦ max (Wstar τ (y τ)) 0) (Ici t₀) ∧
          ∫ τ in Ici t₀, max (Wstar τ (y τ)) 0 ≤ M x₀) ∧
      (∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D₀, ∀ x, IsNonautLocalSol f D₀ t₀ t₁ x₀ x →
        ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀) ∧
      (∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x) ∧
      IsNonautUniformlyAsymptoticallyStable f D₀ := by
  obtain ⟨hstab, c₀, hc₀_pos, hc₀_glob, hattr⟩ :=
    isNonautUniformlyAsymptoticallyStable_iff.mp huas
  obtain ⟨_, hf0, hmod⟩ := isNonautUniformlyStable_iff.mp hstab
  let c : ℝ := min c₀ H
  have hc_pos : 0 < c := lt_min hc₀_pos hH
  have hc_le_H : c ≤ H := min_le_right _ _
  have hsub : ball (0 : E) c ⊆ ball 0 H := ball_subset_ball hc_le_H
  have h_δ : ∀ k : ℕ, ∃ δ > 0, ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ ball 0 H,
      ∀ x, IsNonautLocalSol f (ball 0 H) t₀ t₁ x₀ x → ‖x₀‖ < δ →
        ∀ t ∈ Icc t₀ t₁, ‖x t‖ < (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨δ, hδ_pos, _, hstay⟩ := hmod ((1 / 2 : ℝ) ^ k) (by positivity)
    exact ⟨δ, hδ_pos, hstay⟩
  choose δk hδk_pos hδk_stay using h_δ
  have h_T : ∀ k : ℕ, ∃ T > 0, ∀ t₀ ≥ 0, ∀ x₀ ∈ ball 0 H,
      ∀ x, IsNonautGlobalSol f (ball 0 H) t₀ x₀ x → ‖x₀‖ < c₀ →
        ∀ t ≥ t₀ + T, ‖x t‖ < (1 / 2 : ℝ) ^ k :=
    fun k ↦ hattr ((1 / 2 : ℝ) ^ k) (by positivity)
  choose Tk _ hTk_attr using h_T
  let V₃ : E → ℝ := fun x ↦ ∑' k : ℕ, dyadicHinge Tk k x
  let Wstar : ℝ → E → ℝ := fun _ x ↦ V₃ x
  let M : E → ℝ := fun x ↦ ∑' k : ℕ, dyadicRamp δk k x
  have hsum_geom : Summable fun k : ℕ ↦ (1 : ℝ) / 2 / 2 ^ k := summable_geometric_two' 1
  have htsum_geom : (∑' k : ℕ, (1 : ℝ) / 2 / 2 ^ k) = 1 := tsum_geometric_two' 1
  have hV₃_cont_all : Continuous V₃ :=
    continuous_tsum (fun k ↦ by unfold dyadicHinge; fun_prop) hsum_geom fun k x ↦ by
      rw [Real.norm_of_nonneg (dyadicHinge_bounds Tk k x).1]
      exact (dyadicHinge_bounds Tk k x).2
  have hM_cont_all : Continuous M :=
    continuous_tsum (fun k ↦ by unfold dyadicRamp; fun_prop) hsum_geom fun k x ↦ by
      rw [Real.norm_of_nonneg (dyadicRamp_bounds hδk_pos k x).1]
      exact (dyadicRamp_bounds hδk_pos k x).2
  have hsum_V₃ : ∀ x : E, Summable fun k : ℕ ↦ dyadicHinge Tk k x := fun x ↦
    Summable.of_nonneg_of_le (fun k ↦ (dyadicHinge_bounds Tk k x).1)
      (fun k ↦ (dyadicHinge_bounds Tk k x).2) hsum_geom
  have hsum_M : ∀ x : E, Summable fun k : ℕ ↦ dyadicRamp δk k x := fun x ↦
    Summable.of_nonneg_of_le (fun k ↦ (dyadicRamp_bounds hδk_pos k x).1)
      (fun k ↦ (dyadicRamp_bounds hδk_pos k x).2) hsum_geom
  have hV₃_zero : V₃ 0 = 0 := by
    have h0 : ∀ k : ℕ, dyadicHinge Tk k (0 : E) = 0 := fun k ↦ by
      unfold dyadicHinge
      have hle : ‖(0 : E)‖ - (1 / 2 : ℝ) ^ k ≤ 0 := by
        rw [norm_zero]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
      rw [max_eq_right ((min_le_left _ _).trans hle), mul_zero]
    simp [V₃, h0]
  have hV₃_pos : ∀ x : E, x ≠ 0 → 0 < V₃ x := fun x hx ↦ by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) (by norm_num : (1 / 2 : ℝ) < 1)
    have hmin_pos : 0 < min (‖x‖ - (1 / 2 : ℝ) ^ k) 1 := lt_min (sub_pos.mpr hk) zero_lt_one
    have hmax_pos : 0 < max (min (‖x‖ - (1 / 2 : ℝ) ^ k) 1) 0 :=
      hmin_pos.trans_le (le_max_left _ _)
    have hT_pos : 0 < max (Tk k) 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hφ_pos : 0 < dyadicHinge Tk k x := by unfold dyadicHinge; positivity
    exact hφ_pos.trans_le
      ((hsum_V₃ x).le_tsum k fun j _ ↦ (dyadicHinge_bounds Tk j x).1)
  have hV₃_nonneg : ∀ x : E, 0 ≤ V₃ x := fun x ↦
    tsum_nonneg fun k ↦ (dyadicHinge_bounds Tk k x).1
  have hM_zero : M 0 = 0 := by simp [M, dyadicRamp]
  have hM_bnds : ∀ x : E, 0 ≤ M x ∧ |M x| ≤ 1 := fun x ↦ by
    have h0 : 0 ≤ M x := tsum_nonneg fun k ↦ (dyadicRamp_bounds hδk_pos k x).1
    have h1 : M x ≤ 1 :=
      ((hsum_M x).tsum_le_tsum (fun k ↦ (dyadicRamp_bounds hδk_pos k x).2) hsum_geom).trans_eq
        htsum_geom
    exact ⟨h0, (abs_of_nonneg h0).trans_le h1⟩
  have hmax_W : ∀ t : ℝ, ∀ x : E, max (Wstar t x) 0 = V₃ x := fun _ x ↦
    max_eq_left (hV₃_nonneg x)
  have hglob_D₀ : ∀ t₀ ≥ 0, ∀ x₀ ∈ ball (0 : E) c, ∃ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y :=
    fun t₀ ht₀ x₀ hx₀ ↦
      hc₀_glob t₀ ht₀ x₀ (hsub hx₀) ((mem_ball_zero_iff.mp hx₀).trans_le (min_le_left _ _))
  have hfin_glob : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ ball (0 : E) c,
      ∀ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y →
        ∫ τ in t₀..t₁, V₃ (y τ) ≤ M x₀ := by
    intro t₀ ht₀ t₁ ht₁ x₀ hx₀ y hy
    have hy_loc := hy.localSol ht₁
    have hx₀_c₀ : ‖x₀‖ < c₀ := (mem_ball_zero_iff.mp hx₀).trans_le (min_le_left _ _)
    have hint_V₃ : IntervalIntegrable (fun τ ↦ V₃ (y τ)) volume t₀ t₁ :=
      (hV₃_cont_all.comp_continuousOn hy_loc.continuousOn).intervalIntegrable_of_Icc ht₁
    have hN_bound : ∀ N : ℕ, ∫ τ in t₀..t₁, V₃ (y τ) ≤
        M x₀ + (t₁ - t₀) * (1 / 2 : ℝ) ^ N := fun N ↦ by
      have htail_le : ∀ x : E, (∑' j : ℕ, dyadicHinge Tk (j + N) x) ≤ (1 / 2 : ℝ) ^ N := fun x ↦ by
        have h1 := ((hsum_V₃ x).comp_injective (add_left_injective N)).tsum_le_tsum
          (fun j ↦ (dyadicHinge_bounds Tk (j + N) x).2)
          (hsum_geom.comp_injective (add_left_injective N))
        have hgeom_shift : (∑' j : ℕ, (1 : ℝ) / 2 / 2 ^ (j + N)) = (1 / 2 : ℝ) ^ N := by
          have hrew : (fun j : ℕ ↦ (1 : ℝ) / 2 / 2 ^ (j + N)) =
              fun j : ℕ ↦ (1 / 2 : ℝ) ^ N * ((1 : ℝ) / 2 / 2 ^ j) := by
            ext j; rw [pow_add, one_div_pow]; field_simp
          rw [hrew, tsum_mul_left, htsum_geom, mul_one]
        exact h1.trans_eq hgeom_shift
      have hpt : ∀ τ ∈ Icc t₀ t₁, V₃ (y τ) ≤
          (∑ k ∈ Finset.range N, dyadicHinge Tk k (y τ)) + (1 / 2 : ℝ) ^ N := fun τ _ ↦ by
        have hsplit := (hsum_V₃ (y τ)).sum_add_tsum_nat_add N
        linarith [htail_le (y τ)]
      have hint_part : ∀ k ∈ Finset.range N,
          IntervalIntegrable (fun τ ↦ dyadicHinge Tk k (y τ)) volume t₀ t₁ := fun k _ ↦
        ((by unfold dyadicHinge; fun_prop : Continuous (dyadicHinge Tk k)).comp_continuousOn
          hy_loc.continuousOn).intervalIntegrable_of_Icc ht₁
      obtain ⟨hint_sum, hsum_eq⟩ :=
        intervalIntegrable_and_integral_sum (Finset.range N) hint_part
      have hmono := intervalIntegral.integral_mono_on ht₁ hint_V₃
        (hint_sum.add intervalIntegrable_const) hpt
      rw [intervalIntegral.integral_add hint_sum intervalIntegrable_const,
        hsum_eq, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hterm_le : ∑ k ∈ Finset.range N, ∫ τ in t₀..t₁, dyadicHinge Tk k (y τ) ≤
          ∑ k ∈ Finset.range N, dyadicRamp δk k x₀ :=
        Finset.sum_le_sum fun k _ ↦
          integral_dyadicHinge_le_dyadicRamp hδk_pos ht₁ hy
            (fun hδ τ hτ ↦ hδk_stay k t₀ ht₀ τ hτ x₀ (hsub hx₀) y
              (hy.localSol hτ) hδ τ (right_mem_Icc.mpr hτ))
            (fun τ hτ ↦ hTk_attr k t₀ ht₀ x₀ (hsub hx₀) y hy hx₀_c₀ τ hτ)
      have hpart_M : ∑ k ∈ Finset.range N, dyadicRamp δk k x₀ ≤ M x₀ :=
        (hsum_M x₀).sum_le_tsum (Finset.range N) fun k _ ↦ (dyadicRamp_bounds hδk_pos k x₀).1
      linarith
    have htend : Tendsto (fun N : ℕ ↦ M x₀ + (t₁ - t₀) * (1 / 2 : ℝ) ^ N) atTop (𝓝 (M x₀)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul (t₁ - t₀))
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hN_bound)
  have himp_glob : ∀ t₀ ≥ 0, ∀ x₀ ∈ ball (0 : E) c,
      ∀ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y →
        IntegrableOn (fun τ ↦ max (Wstar τ (y τ)) 0) (Ici t₀) ∧
          ∫ τ in Ici t₀, max (Wstar τ (y τ)) 0 ≤ M x₀ := by
    intro t₀ ht₀ x₀ hx₀ y hy
    simp_rw [hmax_W]
    exact integrableOn_Ici_and_le_of_intervalIntegral_le
      (fun t₁ ht₁ ↦ hV₃_cont_all.comp_continuousOn (hy.localSol ht₁).continuousOn)
      (fun τ _ ↦ hV₃_nonneg (y τ))
      (fun t₁ ht₁ ↦ hfin_glob t₀ ht₀ t₁ ht₁ x₀ hx₀ y hy)
  have hfin_loc : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ ball (0 : E) c,
      ∀ x, IsNonautLocalSol f (ball 0 c) t₀ t₁ x₀ x →
        ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀ := by
    intro t₀ ht₀ t₁ ht₁ x₀ hx₀ x hx
    obtain ⟨y, hy⟩ := hglob_D₀ t₀ ht₀ x₀ hx₀
    have heq : EqOn x y (Icc t₀ t₁) := (hx.mono hsub).eqOn (hy.localSol ht₁) hf_lip
    have hcongr : EqOn (fun τ ↦ max (Wstar τ (x τ)) 0) (fun τ ↦ V₃ (y τ)) (uIcc t₀ t₁) := by
      rw [uIcc_of_le ht₁]
      intro τ hτ
      dsimp only
      rw [heq hτ, hmax_W τ (y τ)]
    rw [intervalIntegral.integral_congr hcongr]
    exact hfin_glob t₀ ht₀ t₁ ht₁ x₀ hx₀ y hy
  have hdissip : ∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x := by
    intro t ht x hx
    rw [hmax_W t x]
    linarith [hV_nonpos t ht x hx]
  have hW_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ ball 0 c) :=
    (hV₃_cont_all.comp continuous_snd).continuousOn
  have hV₃_pd : IsPositiveDefiniteOn V₃ (ball 0 c) :=
    isPositiveDefiniteOn_iff.mpr ⟨hV₃_zero, fun x _ hne ↦ hV₃_pos x hne⟩
  have huas_D₀ : IsNonautUniformlyAsymptoticallyStable f (ball 0 c) :=
    isNonautUniformlyAsymptoticallyStable_of_overshoot isOpen_ball (mem_ball_self hc_pos) hf0
      (hf_pc.mono hsub) (hf_lip.mono hsub)
      (hV.mono (prod_mono_right hsub))
      (hV₁_cont.mono hsub) (hV₁_pd.mono hsub)
      (hV₂_cont.mono hsub) (hV₂_pd.mono hsub)
      hV₃_cont_all.continuousOn hV₃_pd
      (fun t ht x hx ↦ hV_lo t ht x (hsub hx))
      (fun t ht x hx ↦ hV_hi t ht x (hsub hx))
      hW_cont hM_cont_all.continuousOn hM_zero hfin_loc
      (fun t ht x hx ↦ hdissip t ht x (hsub hx))
  exact ⟨c, ⟨hc_pos, hc_le_H⟩, Wstar, V₃, M, hW_cont, fun _ _ ↦ hV₃_zero,
    hV₃_cont_all.continuousOn, hV₃_pd, hM_cont_all.continuousOn, hM_zero,
    fun x₀ _ ↦ hM_bnds x₀, hglob_D₀, himp_glob, hfin_loc, hdissip, huas_D₀⟩

/-- **Overshoot Lyapunov construction from Matrosov's theorem on proper Banach spaces**: under the
hypotheses of `ODE.isNonautUniformlyAsymptoticallyStable_matrosov` on `ball 0 H`, the same $C^1$
function $V$ pairs with a continuous $W^*$, continuous positive-definite $V_3$, and bounded
continuous $M$ ($M(0) = 0$) satisfying all overshoot asymptotic stability conditions on a ball
`ball 0 c ⊆ ball 0 H`. -/
theorem exists_overshoot_of_matrosov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : ℝ → E → E} {H X L : ℝ} {V W : ℝ → E → ℝ} {V₁ V₂ Vstar : E → ℝ}
    (hH : 0 < H) (hX : 0 < X) (hL : 0 < L) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ ball 0 H))
    (hf_lip : IsLocallyLipschitzInState f (ball 0 H))
    (hf_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, ‖f t x‖ ≤ X)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ ball 0 H))
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ ball 0 H))
    (hV₁_cont : ContinuousOn V₁ (ball 0 H)) (hV₁_pd : IsPositiveDefiniteOn V₁ (ball 0 H))
    (hV₂_cont : ContinuousOn V₂ (ball 0 H)) (hV₂_pd : IsPositiveDefiniteOn V₂ (ball 0 H))
    (hVstar_cont : ContinuousOn Vstar (ball 0 H))
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V₁ x ≤ V t x)
    (hV_hi : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V t x ≤ V₂ x)
    (hV_deriv : ∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x ≤ Vstar x)
    (hVstar_nonpos : ∀ x ∈ ball 0 H, Vstar x ≤ 0)
    (hW_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, |W t x| ≤ L)
    (hW_def : IsDefinitelyNonzeroOn (lyapunovDeriv W f)
      (zeroDissipationEnsemble (ball 0 H) Vstar) H) :
    ∃ c ∈ Ioc 0 H, ∃ (Wstar : ℝ → E → ℝ) (V₃ M : E → ℝ),
      let D₀ : Set E := ball 0 c
      ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D₀) ∧
      (∀ t ≥ 0, Wstar t 0 = 0) ∧
      ContinuousOn V₃ D₀ ∧ IsPositiveDefiniteOn V₃ D₀ ∧
      ContinuousOn M D₀ ∧ M 0 = 0 ∧ (∀ x₀ ∈ D₀, 0 ≤ M x₀ ∧ |M x₀| ≤ 1) ∧
      (∀ t₀ ≥ 0, ∀ x₀ ∈ D₀, ∃ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y) ∧
      (∀ t₀ ≥ 0, ∀ x₀ ∈ D₀, ∀ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y →
        IntegrableOn (fun τ ↦ max (Wstar τ (y τ)) 0) (Ici t₀) ∧
          ∫ τ in Ici t₀, max (Wstar τ (y τ)) 0 ≤ M x₀) ∧
      (∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D₀, ∀ x, IsNonautLocalSol f D₀ t₀ t₁ x₀ x →
        ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀) ∧
      (∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x) ∧
      IsNonautUniformlyAsymptoticallyStable f D₀ :=
  exists_overshoot_of_uas hH (IsPiecewiseContinuousInTime.of_continuousOn hf_cont) hf_lip hV
    hV₁_cont hV₁_pd hV₂_cont hV₂_pd hV_lo hV_hi
    (fun t ht x hx ↦ (hV_deriv t ht x hx).trans (hVstar_nonpos x hx))
    (isNonautUniformlyAsymptoticallyStable_matrosov hH hX hL hf0 hf_cont hf_lip hf_bnd hV hW
      hV₁_cont hV₁_pd hV₂_cont hV₂_pd hVstar_cont hV_lo hV_hi hV_deriv hVstar_nonpos hW_bnd
      (zeroDissipationEnsemble_def (ball 0 H) Vstar ▸ hW_def))

/-- **Euclidean specialization of the Matrosov-to-overshoot construction**: on
`EuclideanSpace ℝ (Fin n)`, whenever $f$, $V$, $W$, and $V^*$ satisfy Matrosov's uniform
asymptotic stability hypotheses on `ball 0 H`, there exist an attraction radius $c \in (0, H]$ and
functions $(W^*, V_3, M)$ such that $(V, W^*)$ satisfies all conditions of the overshoot uniform
asymptotic stability criterion (both finite-horizon and improper-integral forms) on `ball 0 c`. -/
theorem corollary1_exists_overshoot_of_matrosov {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {H X L : ℝ}
    {V W : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {V₁ V₂ Vstar : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : 0 < H) (hX : 0 < X) (hL : 0 < L) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ ball 0 H))
    (hf_lip : IsLocallyLipschitzInState f (ball 0 H))
    (hf_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, ‖f t x‖ ≤ X)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ ball 0 H))
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) (Ici 0 ×ˢ ball 0 H))
    (hV₁_cont : ContinuousOn V₁ (ball 0 H)) (hV₁_pd : IsPositiveDefiniteOn V₁ (ball 0 H))
    (hV₂_cont : ContinuousOn V₂ (ball 0 H)) (hV₂_pd : IsPositiveDefiniteOn V₂ (ball 0 H))
    (hVstar_cont : ContinuousOn Vstar (ball 0 H))
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V₁ x ≤ V t x)
    (hV_hi : ∀ t ≥ 0, ∀ x ∈ ball 0 H, V t x ≤ V₂ x)
    (hV_deriv : ∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x ≤ Vstar x)
    (hVstar_nonpos : ∀ x ∈ ball 0 H, Vstar x ≤ 0)
    (hW_bnd : ∀ t ≥ 0, ∀ x ∈ ball 0 H, |W t x| ≤ L)
    (hW_def : IsDefinitelyNonzeroOn (lyapunovDeriv W f)
      (zeroDissipationEnsemble (ball 0 H) Vstar) H) :
    ∃ c ∈ Ioc 0 H,
      ∃ (Wstar : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
        (V₃ M : EuclideanSpace ℝ (Fin n) → ℝ),
        ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ ball 0 c) ∧
        (∀ t ≥ 0, Wstar t 0 = 0) ∧
        ContinuousOn V₃ (ball 0 c) ∧ IsPositiveDefiniteOn V₃ (ball 0 c) ∧
        ContinuousOn M (ball 0 c) ∧ M 0 = 0 ∧ (∀ x₀ ∈ ball 0 c, 0 ≤ M x₀ ∧ |M x₀| ≤ 1) ∧
        (∀ t₀ ≥ 0, ∀ x₀ ∈ ball 0 c, ∃ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y) ∧
        (∀ t₀ ≥ 0, ∀ x₀ ∈ ball 0 c, ∀ y, IsNonautGlobalSol f (ball 0 H) t₀ x₀ y →
          IntegrableOn (fun τ ↦ max (Wstar τ (y τ)) 0) (Ici t₀) ∧
            ∫ τ in Ici t₀, max (Wstar τ (y τ)) 0 ≤ M x₀) ∧
        (∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ ball 0 c, ∀ x,
          IsNonautLocalSol f (ball 0 c) t₀ t₁ x₀ x →
            ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀) ∧
        (∀ t ≥ 0, ∀ x ∈ ball 0 H, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x) ∧
        IsNonautUniformlyAsymptoticallyStable f (ball 0 c) :=
  exists_overshoot_of_matrosov hH hX hL hf0 hf_cont hf_lip hf_bnd hV hW hV₁_cont hV₁_pd
    hV₂_cont hV₂_pd hVstar_cont hV_lo hV_hi hV_deriv hVstar_nonpos hW_bnd hW_def

/-- **Concrete intended-domain instantiation on the planar damped oscillator**: although the raw
piecewise overshoot ansatz is discontinuous on `ODE.planarDampedOscillator`, the repaired dyadic
hinge construction produces continuous $(W^*, V_3, M)$ on a ball $B_c(0) \subseteq B_1(0)$
certifying uniform asymptotic stability with the original quadratic energy
$V(x) = \frac{1}{2}\|x\|^2$. -/
theorem planarDampedOscillator_corollary1_witness :
    let V : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ halfNormSq 2
    ∃ c ∈ Ioc (0 : ℝ) 1,
      ∃ (Wstar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (V₃ M : EuclideanSpace ℝ (Fin 2) → ℝ),
        ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ ball 0 c) ∧
        (∀ t ≥ 0, Wstar t 0 = 0) ∧
        ContinuousOn V₃ (ball 0 c) ∧ IsPositiveDefiniteOn V₃ (ball 0 c) ∧
        ContinuousOn M (ball 0 c) ∧ M 0 = 0 ∧ (∀ x₀ ∈ ball 0 c, 0 ≤ M x₀ ∧ |M x₀| ≤ 1) ∧
        (∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ ball 0 c, ∀ x,
          IsNonautLocalSol planarDampedOscillator (ball 0 c) t₀ t₁ x₀ x →
            ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀) ∧
        (∀ t ≥ 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          lyapunovDeriv V planarDampedOscillator t x - max (Wstar t x) 0 ≤ -V₃ x) ∧
        IsNonautUniformlyAsymptoticallyStable planarDampedOscillator (ball 0 c) := by
  dsimp only
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hf_cd : ContDiff ℝ 1 (Function.uncurry planarDampedOscillator) := by
    have heq : Function.uncurry planarDampedOscillator =
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          proj1 p.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (-proj0 p.2 - proj1 p.2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext ⟨_, x⟩ i; fin_cases i <;> simp [planarDampedOscillator_def, proj0, proj1]
    rw [heq]
    exact ((proj1.contDiff.comp contDiff_snd).smul contDiff_const).add
      ((((proj0.contDiff.comp contDiff_snd).neg).sub (proj1.contDiff.comp contDiff_snd)).smul
        contDiff_const)
  have hV_cd : ContDiffOn ℝ 1 (Function.uncurry fun (_ : ℝ) ↦ halfNormSq 2)
      (Ici 0 ×ˢ ball 0 1) := by
    rw [halfNormSq_def]
    exact (contDiff_const.mul (contDiff_snd.norm_sq ℝ)).contDiffOn
  have hVc : ContinuousOn (halfNormSq 2) (ball 0 1) := by
    rw [halfNormSq_def]; exact (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hVpd : IsPositiveDefiniteOn (halfNormSq 2) (ball 0 1) :=
    isPositiveDefiniteOn_iff.mpr ⟨by simp,
      fun x _ hne ↦ by rw [halfNormSq_apply]; positivity [norm_pos_iff.mpr hne]⟩
  have hV_nonpos : ∀ t ≥ 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      lyapunovDeriv (fun _ ↦ halfNormSq 2) planarDampedOscillator t x ≤ 0 := by
    intro t _ x _
    have hsq : HasFDerivAt (halfNormSq 2) (innerSL ℝ x) x := by
      rw [halfNormSq_def]
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ x) x := by
        simpa using (hasFDerivAt_id x).norm_sq
      exact (h1.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [two_smul]; ring)
    rw [lyapunovDeriv_const_time, hsq.fderiv, innerSL_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, planarDampedOscillator_apply_zero,
      planarDampedOscillator_apply_one]
    nlinarith [sq_nonneg (x 1)]
  obtain ⟨c, hc, Wstar, V₃, M, hWc, hW0, hV₃c, hV₃pd, hMc, hM0, hMb, _, _, hfin, hdiss, huas⟩ :=
    exists_overshoot_of_uas zero_lt_one
      (IsPiecewiseContinuousInTime.of_continuousOn hf_cd.continuous.continuousOn)
      (IsLocallyLipschitzInState.of_contDiffOn isOpen_ball hf_cd.contDiffOn)
      hV_cd hVc hVpd hVc hVpd (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) hV_nonpos
      isNonautUniformlyAsymptoticallyStable_planarDampedOscillator
  exact ⟨c, hc, Wstar, V₃, M, hWc, hW0, hV₃c, hV₃pd, hMc, hM0, hMb, hfin, hdiss, huas⟩

end DyadicHingeConstruction

end Papers.arxiv_2507_04718
