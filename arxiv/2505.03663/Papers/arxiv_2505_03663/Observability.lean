module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hind El Baggari, Ilham Ouelddris,
   "Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic
   Equations with Robin Boundary Conditions", arXiv:2505.03663v1,
   https://arxiv.org/abs/2505.03663v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03663.CarlemanCommutatorOdi
public import Papers.arxiv_2505_03663.ClassicalRegularity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frequency Monotonicity, Three-Point Log-Convexity, and Single-Time Observability

Formalization of Section 3.2 (Steps 2, 5, 6, and 7), Lemma 3.1 (`\label{lem3}`), and Lemma 1.3
(`\label{lem1}`) of `arXiv:2505.03663`:
1. Global $L^2(0, 1)$ energy dissipation along classical solutions of `\eqref{1.2}` (`Lemma 3.1`,
   `\label{lem3}`) and along contraction semigroup orbits (`norm_semigroup_antitone`).
2. Rayleigh frequency quotient $\mathcal{N}(t) = \langle -\mathcal{S} w, w \rangle / \|w\|^2$
   and the coupled differential inequalities `\eqref{1.4}` (`Step 5`).
3. Integrating-factor solution of `\eqref{1.4}` yielding three-point logarithmic convexity
   $\|w(\cdot, t_2)\|^{1 + M} \le \|w(\cdot, t_1)\|^M \|w(\cdot, t_3)\|$ (`\eqref{eqq5}`).
4. Weight-extremum extraction on $\omega = (0, \kappa)$ (`Step 6`), dyadic time grid
   $t_3 = T, t_2 = T - l h, t_1 = T - 2 l h$ (`Step 7`), optimization over $h > 0$, and the
   single-time observability estimate (`Lemma 1.3`, `\label{lem1}`, `\eqref{ob}`).

## Main declarations

* `Papers.«arxiv-2505.03663».norm_sq_antitone_of_classical` and
  `Papers.«arxiv-2505.03663».norm_L2_antitone_of_classical`: `Lemma 3.1` (`\label{lem3}`),
  showing $t \mapsto \|u(\cdot, t)\|_{L^2(0, 1)}$ is nonincreasing on $[0, T]$.
* `Papers.«arxiv-2505.03663».carlemanConjFrequency` and
  `Papers.«arxiv-2505.03663».carlemanFrequency_odi`: frequency quotient $\mathcal{N}(t)$ and the
  differential inequality system `\eqref{1.4}`.
* `Papers.«arxiv-2505.03663».carlemanInterpExp` and
  `Papers.«arxiv-2505.03663».three_point_log_convex`: three-point logarithmic convexity
  `\eqref{eqq5}` for $0 < t_1 < t_2 < t_3 \le T$.
* `Papers.«arxiv-2505.03663».single_time_observability` and
  `Papers.«arxiv-2505.03663».single_time_observability_semigroup`: single-time observability
  estimate (`Lemma 1.3`, `\label{lem1}`, `\eqref{ob}`) for classical solutions and contraction
  semigroup orbits.

## Source correspondence

- `main.tex`:
  - `Lemma 3.1` (`\label{lem3}`, lines 539–554) — `norm_sq_antitone_of_classical`,
    `norm_L2_antitone_of_classical`, `norm_semigroup_antitone`.
  - `Section 3.2` Step 5 (`\eqref{1.4}`–`\eqref{eqq5}`, lines 518–536) —
    `carlemanFrequency_odi`, `carlemanInterpExp`, `three_point_log_convex`.
  - `Section 3.2` Steps 6–7 & `Lemma 1.3` (`\label{lem1}`, `\eqref{ob}`, lines 157–171,
    555–644) — `exists_large_dyadic_param`, `single_time_observability`,
    `single_time_observability_semigroup`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval InnerProductSpace

namespace Papers.arxiv_2505_03663

/-! ### Global $L^2(0, 1)$ Dissipation (`Lemma 3.1`, `\label{lem3}`) -/

/-- Squared $L^2(0, 1)$ norm dissipation along classical solutions of `\eqref{1.2}` (`Lemma 3.1`,
lines 539–554): under Hypothesis 1 ($\beta_0 \beta_1 \ge 0$, $\beta_1 \ne 0$),
$t \mapsto \|u(\cdot, t)\|_{L^2(0, 1)}^2$ is nonincreasing on $[0, T]$. -/
theorem norm_sq_antitone_of_classical {α κ β₀ β₁ T : ℝ}
    (hH : IsRobinControlHypothesis κ β₀ β₁) {u : ℝ → ℝ → ℝ}
    {uL2 : ℝ → L2Unit} (hcont : ContinuousOn uL2 (Icc 0 T))
    (hderiv : ∀ t ∈ Ioc 0 T, HasDerivAt (fun s ↦ ‖uL2 s‖ ^ 2)
      (2 * ∫ x in (0 : ℝ)..1, deriv (fun s ↦ u s x) t * u t x) t)
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ u s x) t - degenerateRobinOp α (u t) x = 0)
    (hdom : ∀ t ∈ Ioc 0 T, MemDegenerateRobinDomain α β₀ β₁ (u t)) :
    AntitoneOn (fun t ↦ ‖uL2 t‖ ^ 2) (Icc 0 T) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (hcont.norm.pow 2) ?_ ?_
  · rw [interior_Icc]
    intro t ht
    exact (hderiv t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
    rw [(hderiv t ht').deriv]
    have hint_eq : (∫ x in (0 : ℝ)..1, deriv (fun s ↦ u s x) t * u t x) =
        ∫ x in (0 : ℝ)..1, degenerateRobinOp α (u t) x * u t x := by
      refine intervalIntegral.integral_congr_uIoo ?_
      rw [uIoo_of_le zero_le_one]
      intro x hx
      have h0 := hpde t ht' x hx
      have h1 : deriv (fun s ↦ u s x) t = degenerateRobinOp α (u t) x := sub_eq_zero.mp h0
      dsimp only
      rw [h1]
    rw [hint_eq]
    have hnonpos := integral_degenerateRobinOp_mul_self_nonpos hH (hdom t ht')
    linarith

/-- `Lemma 3.1` (`\label{lem3}`, lines 539–554): under Hypothesis 1, $t \mapsto \|u(\cdot, t)\|$
is nonincreasing on $[0, T]$ for every classical solution of `\eqref{1.2}`. -/
theorem norm_L2_antitone_of_classical {α κ β₀ β₁ T : ℝ}
    (hH : IsRobinControlHypothesis κ β₀ β₁) {u : ℝ → ℝ → ℝ}
    {uL2 : ℝ → L2Unit} (hcont : ContinuousOn uL2 (Icc 0 T))
    (hderiv : ∀ t ∈ Ioc 0 T, HasDerivAt (fun s ↦ ‖uL2 s‖ ^ 2)
      (2 * ∫ x in (0 : ℝ)..1, deriv (fun s ↦ u s x) t * u t x) t)
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ u s x) t - degenerateRobinOp α (u t) x = 0)
    (hdom : ∀ t ∈ Ioc 0 T, MemDegenerateRobinDomain α β₀ β₁ (u t)) :
    AntitoneOn (fun t ↦ ‖uL2 t‖) (Icc 0 T) := by
  have hsq := norm_sq_antitone_of_classical hH hcont hderiv hpde hdom
  intro t₁ ht₁ t₂ ht₂ hle
  have h1 := hsq ht₁ ht₂ hle
  nlinarith [norm_nonneg (uL2 t₁), norm_nonneg (uL2 t₂)]

/-- Contraction semigroup norm monotonicity along $[0, \infty)$: for any contraction semigroup $S$
on $L^2(0, 1)$ and any $u_0 \in L^2(0, 1)$, $t \mapsto \|S(t) u_0\|$ is nonincreasing on
$[0, \infty)$. -/
theorem norm_semigroup_antitone (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (u₀ : L2Unit) :
    AntitoneOn (fun t ↦ ‖S.realOperator t u₀‖) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  have hdiff : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  have hsplit : t₂ = (t₂ - t₁) + t₁ := (sub_add_cancel t₂ t₁).symm
  rw [hsplit, S.realOperator_add (t₂ - t₁) t₁ hdiff ht₁, ContinuousLinearMap.comp_apply]
  calc ‖S.realOperator (t₂ - t₁) (S.realOperator t₁ u₀)‖
      ≤ ‖S.realOperator (t₂ - t₁)‖ * ‖S.realOperator t₁ u₀‖ :=
        (S.realOperator (t₂ - t₁)).le_opNorm _
    _ ≤ 1 * ‖S.realOperator t₁ u₀‖ :=
        mul_le_mul_of_nonneg_right (S.contracting_real (t₂ - t₁)) (norm_nonneg _)
    _ = ‖S.realOperator t₁ u₀‖ := one_mul _

/-! ### Frequency Function and Differential Inequalities (`Step 5`, `\eqref{1.4}`) -/

/-- Rayleigh frequency quotient $\mathcal{N}(t) = \frac{\langle -\mathcal{S} w, w \rangle}{\|w\|^2}$
(`Step 2`, line 299). -/
def carlemanConjFrequency (D_w E_w : ℝ → ℝ) (t : ℝ) : ℝ :=
  D_w t / E_w t

/-- Pointwise evaluation formula for `carlemanConjFrequency`. -/
@[simp]
theorem carlemanConjFrequency_apply (D_w E_w : ℝ → ℝ) (t : ℝ) :
    carlemanConjFrequency D_w E_w t = D_w t / E_w t :=
  rfl

/-- System of differential inequalities `\eqref{1.4}` (`Step 5`, lines 519–524):
$\frac{1}{2} \partial_t E_w(t) + \mathcal{N}(t) E_w(t) = 0$ and
$\partial_t \mathcal{N}(t) \le \frac{1 + C_0}{\theta(t)} \mathcal{N}(t)$ for all $t \in (0, T)$
where $E_w(t) > 0$. -/
theorem carlemanFrequency_odi {α κ β₀ β₁ T s h : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁)
    (hs : s ∈ Ioo 0 1) (hh : 0 < h)
    {E_w D_w Sw_sq : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hdom : ∀ t ∈ Ioo 0 T, MemDegenerateRobinDomain α β₀ β₁ (w t))
    (hEd : ∀ t ∈ Ioo 0 T, HasDerivAt E_w (-2 * D_w t) t)
    (hDd : ∀ t ∈ Ioo 0 T, HasDerivAt D_w (deriv D_w t) t)
    (hD_le : ∀ t ∈ Ioo 0 T, deriv D_w t ≤ -2 * Sw_sq t + carlemanQuadBound α β₀ β₁ T s h t (w t))
    (hCS : ∀ t ∈ Ioo 0 T, D_w t ^ 2 ≤ Sw_sq t * E_w t)
    (hD_eq : ∀ t ∈ Ioo 0 T, D_w t = ∫ x in (0 : ℝ)..1, (-carlemanSymOp α T s h t (w t) x) * w t x)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hE_pos : 0 < E_w t) :
    HasDerivAt E_w (-2 * carlemanConjFrequency D_w E_w t * E_w t) t ∧
      HasDerivAt (carlemanConjFrequency D_w E_w) (deriv (carlemanConjFrequency D_w E_w) t) t ∧
      deriv (carlemanConjFrequency D_w E_w) t ≤
        ((1 + carlemanCommConstant s) / carlemanTheta T h t) * carlemanConjFrequency D_w E_w t := by
  have hθ : 0 < carlemanTheta T h t := carlemanTheta_pos hh ht.2.le
  have hE_ne : E_w t ≠ 0 := hE_pos.ne'
  have h1 : HasDerivAt E_w (-2 * carlemanConjFrequency D_w E_w t * E_w t) t := by
    refine (hEd t ht).congr_deriv ?_
    rw [carlemanConjFrequency_apply]
    field_simp [hE_ne]
  have hquot : HasDerivAt (carlemanConjFrequency D_w E_w)
      ((deriv D_w t * E_w t - D_w t * (-2 * D_w t)) / E_w t ^ 2) t :=
    (hDd t ht).div (hEd t ht) hE_ne
  have hcomm := carlemanQuadBound_le hα hH hs hθ (hdom t ht)
  rw [← hD_eq t ht] at hcomm
  have hnum : deriv D_w t * E_w t - D_w t * (-2 * D_w t) ≤
      (((1 + carlemanCommConstant s) / carlemanTheta T h t) * D_w t) * E_w t := by
    have hD_step : deriv D_w t ≤ -2 * Sw_sq t +
        ((1 + carlemanCommConstant s) / carlemanTheta T h t) * D_w t :=
      (hD_le t ht).trans (by linarith)
    nlinarith [hD_step, hCS t ht, hE_pos]
  have hbound : deriv (carlemanConjFrequency D_w E_w) t ≤
      ((1 + carlemanCommConstant s) / carlemanTheta T h t) * carlemanConjFrequency D_w E_w t := by
    rw [hquot.deriv, carlemanConjFrequency_apply]
    calc (deriv D_w t * E_w t - D_w t * (-2 * D_w t)) / E_w t ^ 2
        ≤ (((1 + carlemanCommConstant s) / carlemanTheta T h t) * D_w t * E_w t) / E_w t ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = ((1 + carlemanCommConstant s) / carlemanTheta T h t) * (D_w t / E_w t) := by
          field_simp [hE_ne]
  exact ⟨h1, hquot.deriv ▸ hquot, hbound⟩

/-! ### Integrating the Frequency ODI & Three-Point Log-Convexity (`Step 5`, `\eqref{eqq5}`) -/

/-- Interpolation exponent $M = \frac{\int_{t_2}^{t_3} (T - t + h)^{-(1+C_0)}\,dt}
{\int_{t_1}^{t_2} (T - t + h)^{-(1+C_0)}\,dt}$ (`Step 5`, line 531). -/
def carlemanInterpExp (C₀ T h t₁ t₂ t₃ : ℝ) : ℝ :=
  (∫ t in t₂..t₃, (T - t + h) ^ (-(1 + C₀))) /
    (∫ t in t₁..t₂, (T - t + h) ^ (-(1 + C₀)))

/-- Closed-form evaluation of $\int_a^b (T - t + h)^{-(1+C_0)}\,dt$ for $a \le b \le T$, $h > 0$,
and $C_0 > 0$: equals $\frac{1}{C_0} ((T - b + h)^{-C_0} - (T - a + h)^{-C_0})$. -/
theorem integral_rpow_carlemanTheta {C₀ T h a b : ℝ} (hab : a ≤ b) (hbT : b ≤ T)
    (hh : 0 < h) (hC₀ : 0 < C₀) :
    ∫ t in a..b, (T - t + h) ^ (-(1 + C₀)) =
      ((T - b + h) ^ (-C₀) - (T - a + h) ^ (-C₀)) / C₀ := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ (T - s + h) ^ (-C₀) / C₀) ((T - t + h) ^ (-(1 + C₀))) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hθ_pos : 0 < T - t + h := by linarith [ht.2]
    have hlin : HasDerivAt (fun s ↦ T - s + h) (-1) t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id t)).add_const h).congr_deriv (by ring)
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl hθ_pos.ne') (p := -C₀)).comp t hlin
    refine (hpow.div_const C₀).congr_deriv ?_
    have hexp : -C₀ - 1 = -(1 + C₀) := by ring
    rw [hexp]
    field_simp [hC₀.ne']
  have hint : IntervalIntegrable (fun t ↦ (T - t + h) ^ (-(1 + C₀))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    have hcont_lin : ContinuousOn (fun t ↦ T - t + h) (Icc a b) :=
      ((continuous_const.sub continuous_id).add continuous_const).continuousOn
    exact hcont_lin.rpow_const fun t ht ↦ Or.inl (by linarith [ht.2] : T - t + h ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Positivity of $\int_a^b (T - t + h)^{-(1+C_0)}\,dt$ when $a < b \le T$, $h > 0$, $C_0 > 0$. -/
theorem integral_rpow_carlemanTheta_pos {C₀ T h a b : ℝ} (hab : a < b) (hbT : b ≤ T)
    (hh : 0 < h) (hC₀ : 0 < C₀) :
    0 < ∫ t in a..b, (T - t + h) ^ (-(1 + C₀)) := by
  rw [integral_rpow_carlemanTheta hab.le hbT hh hC₀]
  refine div_pos ?_ hC₀
  have hθb : 0 < T - b + h := by linarith
  have hlt : T - b + h < T - a + h := by linarith
  have hpow : (T - a + h) ^ (-C₀) < (T - b + h) ^ (-C₀) :=
    Real.rpow_lt_rpow_of_neg hθb hlt (neg_lt_zero.mpr hC₀)
  linarith

/-- Strict positivity of `carlemanInterpExp C₀ T h t₁ t₂ t₃` for $t_1 < t_2 < t_3 \le T$. -/
theorem carlemanInterpExp_pos {C₀ T h t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ < t₂) (ht₂₃ : t₂ < t₃)
    (ht₃T : t₃ ≤ T) (hh : 0 < h) (hC₀ : 0 < C₀) :
    0 < carlemanInterpExp C₀ T h t₁ t₂ t₃ :=
  div_pos (integral_rpow_carlemanTheta_pos ht₂₃ ht₃T hh hC₀)
    (integral_rpow_carlemanTheta_pos ht₁₂ (ht₂₃.le.trans ht₃T) hh hC₀)

/-- Integrating factor monotonicity: if
$\mathcal{N}'(t) \le \frac{1 + C_0}{T - t + h} \mathcal{N}(t)$ on $(t_1, t_3)$, then
$t \mapsto (T - t + h)^{1 + C_0} \mathcal{N}(t)$ is nonincreasing on $[t_1, t_3]$. -/
theorem integratingFactor_antitone {C₀ T h t₁ t₃ : ℝ} {N : ℝ → ℝ}
    (ht₃T : t₃ ≤ T) (hh : 0 < h)
    (hN_cont : ContinuousOn N (Icc t₁ t₃))
    (hN_deriv : ∀ t ∈ Ioo t₁ t₃, HasDerivAt N (deriv N t) t)
    (hN_odi : ∀ t ∈ Ioo t₁ t₃, deriv N t ≤ ((1 + C₀) / (T - t + h)) * N t) :
    AntitoneOn (fun t ↦ (T - t + h) ^ (1 + C₀) * N t) (Icc t₁ t₃) := by
  have hcont_pow : ContinuousOn (fun t ↦ (T - t + h) ^ (1 + C₀)) (Icc t₁ t₃) := by
    have hlin : ContinuousOn (fun t ↦ T - t + h) (Icc t₁ t₃) :=
      ((continuous_const.sub continuous_id).add continuous_const).continuousOn
    exact hlin.rpow_const fun t ht ↦ Or.inl (by linarith [ht.2] : T - t + h ≠ 0)
  refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₃) (hcont_pow.mul hN_cont) ?_ ?_
  · rw [interior_Icc]
    intro t ht
    have hθ_pos : 0 < T - t + h := by linarith [ht.2]
    have hlin : HasDerivAt (fun s ↦ T - s + h) (-1) t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id t)).add_const h).congr_deriv (by ring)
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl hθ_pos.ne') (p := 1 + C₀)).comp t hlin
    exact (hpow.mul (hN_deriv t ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hθ_pos : 0 < T - t + h := by linarith [ht.2]
    have hlin : HasDerivAt (fun s ↦ T - s + h) (-1) t :=
      (((hasDerivAt_const t T).sub (hasDerivAt_id t)).add_const h).congr_deriv (by ring)
    have hpow := (Real.hasDerivAt_rpow_const (Or.inl hθ_pos.ne') (p := 1 + C₀)).comp t hlin
    have hd := (hpow.mul (hN_deriv t ht)).deriv
    change deriv (((fun x ↦ x ^ (1 + C₀)) ∘ fun s ↦ T - s + h) * N) t ≤ 0
    rw [hd]
    have hpow_split : (T - t + h) ^ (1 + C₀) =
        (T - t + h) ^ (1 + C₀ - 1) * (T - t + h) := by
      calc (T - t + h) ^ (1 + C₀)
          = (T - t + h) ^ ((1 + C₀ - 1) + 1) := by ring_nf
        _ = (T - t + h) ^ (1 + C₀ - 1) * (T - t + h) ^ (1 : ℝ) :=
            Real.rpow_add hθ_pos (1 + C₀ - 1) 1
        _ = (T - t + h) ^ (1 + C₀ - 1) * (T - t + h) := by rw [Real.rpow_one]
    have h1 : (1 + C₀) * (T - t + h) ^ (1 + C₀ - 1) * (-1) * N t +
        (T - t + h) ^ (1 + C₀) * deriv N t =
        (T - t + h) ^ (1 + C₀) * (deriv N t - ((1 + C₀) / (T - t + h)) * N t) := by
      rw [hpow_split]
      field_simp [hθ_pos.ne']
      ring
    simp only [Function.comp_apply]
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hθ_pos.le _)
      (sub_nonpos.mpr (hN_odi t ht))

/-- `Step 5` (`\eqref{eqq5}`, lines 525–536): three-point logarithmic convexity bound
$\|w(\cdot, t_2)\|^{1 + M} \le \|w(\cdot, t_1)\|^M \|w(\cdot, t_3)\|$ for
$0 < t_1 < t_2 < t_3 \le T$ with $M = \text{carlemanInterpExp } C_0\,T\,h\,t_1\,t_2\,t_3$. -/
theorem three_point_log_convex {C₀ T h t₁ t₂ t₃ : ℝ} {E_w N : ℝ → ℝ}
    (ht₁₂ : t₁ < t₂) (ht₂₃ : t₂ < t₃) (ht₃T : t₃ ≤ T)
    (hh : 0 < h) (hC₀ : 0 < C₀)
    (hE_cont : ContinuousOn E_w (Icc t₁ t₃)) (hN_cont : ContinuousOn N (Icc t₁ t₃))
    (hE_pos : ∀ t ∈ Icc t₁ t₃, 0 < E_w t)
    (hE_deriv : ∀ t ∈ Ioo t₁ t₃, HasDerivAt E_w (-2 * N t * E_w t) t)
    (hN_deriv : ∀ t ∈ Ioo t₁ t₃, HasDerivAt N (deriv N t) t)
    (hN_odi : ∀ t ∈ Ioo t₁ t₃, deriv N t ≤ ((1 + C₀) / (T - t + h)) * N t) :
    Real.sqrt (E_w t₂) ^ (1 + carlemanInterpExp C₀ T h t₁ t₂ t₃) ≤
      Real.sqrt (E_w t₁) ^ carlemanInterpExp C₀ T h t₁ t₂ t₃ * Real.sqrt (E_w t₃) := by
  have ht₁₃ : t₁ ≤ t₃ := (ht₁₂.trans ht₂₃).le
  have ht₁_mem : t₁ ∈ Icc t₁ t₃ := ⟨le_rfl, ht₁₃⟩
  have ht₂_mem : t₂ ∈ Icc t₁ t₃ := ⟨ht₁₂.le, ht₂₃.le⟩
  have ht₃_mem : t₃ ∈ Icc t₁ t₃ := ⟨ht₁₃, le_rfl⟩
  have hanti := integratingFactor_antitone ht₃T hh hN_cont hN_deriv hN_odi
  have hθ₂_pos : 0 < T - t₂ + h := by linarith
  set A : ℝ := N t₂ * (T - t₂ + h) ^ (1 + C₀)
  have hint_weight : ∀ a b, t₁ ≤ a → a ≤ b → b ≤ t₃ →
      IntervalIntegrable (fun t ↦ A * (T - t + h) ^ (-(1 + C₀))) volume a b := by
    intro a b ha hab hb
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    have hsub : Icc a b ⊆ Icc t₁ t₃ := Icc_subset_Icc ha hb
    have hlin : ContinuousOn (fun t ↦ T - t + h) (Icc a b) :=
      ((continuous_const.sub continuous_id).add continuous_const).continuousOn
    exact continuousOn_const.mul
      (hlin.rpow_const fun t ht ↦ Or.inl (by linarith [(hsub ht).2] : T - t + h ≠ 0))
  have hbound1 : A * (∫ t in t₁..t₂, (T - t + h) ^ (-(1 + C₀))) ≤ ∫ t in t₁..t₂, N t := by
    rw [← intervalIntegral.integral_const_mul]
    have hN_int1 : IntervalIntegrable N volume t₁ t₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht₁₂.le]
      exact hN_cont.mono (Icc_subset_Icc le_rfl ht₂₃.le)
    refine intervalIntegral.integral_mono_on ht₁₂.le (hint_weight t₁ t₂ le_rfl ht₁₂.le ht₂₃.le)
      hN_int1 fun t ht ↦ ?_
    have hθ_pos : 0 < T - t + h := by linarith [ht.2]
    have hmon := hanti ⟨ht.1, ht.2.trans ht₂₃.le⟩ ht₂_mem ht.2
    dsimp only at hmon
    have hinv : (T - t + h) ^ (1 + C₀) * (T - t + h) ^ (-(1 + C₀)) = 1 := by
      rw [← Real.rpow_add hθ_pos (1 + C₀) (-(1 + C₀)), add_neg_cancel, Real.rpow_zero]
    calc A * (T - t + h) ^ (-(1 + C₀))
        = (N t₂ * (T - t₂ + h) ^ (1 + C₀)) * (T - t + h) ^ (-(1 + C₀)) := rfl
      _ ≤ ((T - t + h) ^ (1 + C₀) * N t) * (T - t + h) ^ (-(1 + C₀)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hθ_pos.le _)
      _ = N t * ((T - t + h) ^ (1 + C₀) * (T - t + h) ^ (-(1 + C₀))) := by ring
      _ = N t := by rw [hinv, mul_one]
  have hbound2 : (∫ t in t₂..t₃, N t) ≤ A * (∫ t in t₂..t₃, (T - t + h) ^ (-(1 + C₀))) := by
    rw [← intervalIntegral.integral_const_mul]
    have hN_int2 : IntervalIntegrable N volume t₂ t₃ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht₂₃.le]
      exact hN_cont.mono (Icc_subset_Icc ht₁₂.le le_rfl)
    refine intervalIntegral.integral_mono_on ht₂₃.le
      hN_int2 (hint_weight t₂ t₃ ht₁₂.le ht₂₃.le le_rfl) fun t ht ↦ ?_
    have hθ_pos : 0 < T - t + h := by linarith [ht.2]
    have hmon := hanti ht₂_mem ⟨ht₁₂.le.trans ht.1, ht.2⟩ ht.1
    dsimp only at hmon
    have hinv : (T - t + h) ^ (1 + C₀) * (T - t + h) ^ (-(1 + C₀)) = 1 := by
      rw [← Real.rpow_add hθ_pos (1 + C₀) (-(1 + C₀)), add_neg_cancel, Real.rpow_zero]
    calc N t = N t * ((T - t + h) ^ (1 + C₀) * (T - t + h) ^ (-(1 + C₀))) := by
          rw [hinv, mul_one]
      _ = ((T - t + h) ^ (1 + C₀) * N t) * (T - t + h) ^ (-(1 + C₀)) := by ring
      _ ≤ (N t₂ * (T - t₂ + h) ^ (1 + C₀)) * (T - t + h) ^ (-(1 + C₀)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hθ_pos.le _)
      _ = A * (T - t + h) ^ (-(1 + C₀)) := rfl
  set I₁ := ∫ t in t₁..t₂, (T - t + h) ^ (-(1 + C₀))
  set I₂ := ∫ t in t₂..t₃, (T - t + h) ^ (-(1 + C₀))
  have hI₁_pos : 0 < I₁ := integral_rpow_carlemanTheta_pos ht₁₂ (ht₂₃.le.trans ht₃T) hh hC₀
  have hI₂_pos : 0 < I₂ := integral_rpow_carlemanTheta_pos ht₂₃ ht₃T hh hC₀
  set M := carlemanInterpExp C₀ T h t₁ t₂ t₃
  have hM_def : M = I₂ / I₁ := rfl
  have hM_pos : 0 < M := div_pos hI₂_pos hI₁_pos
  have hN_int_le : (∫ t in t₂..t₃, N t) ≤ M * (∫ t in t₁..t₂, N t) := by
    have h1 := mul_le_mul_of_nonneg_left hbound1 hM_pos.le
    have hcancel : M * (A * I₁) = A * I₂ := by
      rw [hM_def]; field_simp [hI₁_pos.ne']
    linarith
  have hlog_deriv : ∀ a b, t₁ ≤ a → a ≤ b → b ≤ t₃ →
      Real.log (E_w b) - Real.log (E_w a) = -2 * ∫ t in a..b, N t := by
    intro a b ha hab hb
    have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ Real.log (E_w s)) (-2 * N t) t := by
      intro t ht
      have ht_mem : t ∈ Icc t₁ t₃ := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
      have ht_ioo : t ∈ Ioo t₁ t₃ := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
      refine ((hE_deriv t ht_ioo).log (hE_pos t ht_mem).ne').congr_deriv ?_
      field_simp [(hE_pos t ht_mem).ne']
    have hint_N : IntervalIntegrable (fun t ↦ -2 * N t) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact continuousOn_const.mul (hN_cont.mono (Icc_subset_Icc ha hb))
    have hcont_log : ContinuousOn (fun s ↦ Real.log (E_w s)) (Icc a b) :=
      (hE_cont.mono (Icc_subset_Icc ha hb)).log fun t ht ↦
        (hE_pos t ⟨ha.trans ht.1, ht.2.trans hb⟩).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_log hd hint_N
    rw [intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have hlog12 := hlog_deriv t₁ t₂ le_rfl ht₁₂.le ht₂₃.le
  have hlog23 := hlog_deriv t₂ t₃ ht₁₂.le ht₂₃.le le_rfl
  have hlog_comb : (1 + M) * Real.log (E_w t₂) ≤ M * Real.log (E_w t₁) + Real.log (E_w t₃) := by
    nlinarith [hlog12, hlog23, hN_int_le]
  have hsqrt_ineq : (1 + M) * Real.log (Real.sqrt (E_w t₂)) ≤
      M * Real.log (Real.sqrt (E_w t₁)) + Real.log (Real.sqrt (E_w t₃)) := by
    rw [Real.log_sqrt (hE_pos t₂ ht₂_mem).le, Real.log_sqrt (hE_pos t₁ ht₁_mem).le,
      Real.log_sqrt (hE_pos t₃ ht₃_mem).le]
    linarith
  have hexp := Real.exp_monotone hsqrt_ineq
  have hs1 : 0 < Real.sqrt (E_w t₁) := Real.sqrt_pos.mpr (hE_pos t₁ ht₁_mem)
  have hs2 : 0 < Real.sqrt (E_w t₂) := Real.sqrt_pos.mpr (hE_pos t₂ ht₂_mem)
  have hs3 : 0 < Real.sqrt (E_w t₃) := Real.sqrt_pos.mpr (hE_pos t₃ ht₃_mem)
  calc Real.sqrt (E_w t₂) ^ (1 + M)
      = Real.exp (Real.log (Real.sqrt (E_w t₂)) * (1 + M)) := Real.rpow_def_of_pos hs2 _
    _ = Real.exp ((1 + M) * Real.log (Real.sqrt (E_w t₂))) := by ring_nf
    _ ≤ Real.exp (M * Real.log (Real.sqrt (E_w t₁)) + Real.log (Real.sqrt (E_w t₃))) := hexp
    _ = Real.exp (Real.log (Real.sqrt (E_w t₁)) * M) *
          Real.exp (Real.log (Real.sqrt (E_w t₃))) := by
        rw [Real.exp_add]; ring_nf
    _ = Real.sqrt (E_w t₁) ^ M * Real.sqrt (E_w t₃) := by
        rw [← Real.rpow_def_of_pos hs1, Real.exp_log hs3]

/-! ### Dyadic Time Grid, Weight Extrema, and Single-Time Observability
(`Lemma 1.3`, `\label{lem1}`) -/

/-- Dyadic interpolation exponent $M_l = \frac{(l+1)^{C_0} - 1}{1 - ((l+1)/(2l+1))^{C_0}}$ for
$t_3 = T$, $t_2 = T - l h$, $t_1 = T - 2 l h$ (`Step 7`, line 600). -/
def dyadicInterpExp (C₀ l : ℝ) : ℝ :=
  ((l + 1) ^ C₀ - 1) / (1 - ((l + 1) / (2 * l + 1)) ^ C₀)

/-- Exact evaluation of `carlemanInterpExp C₀ T h (T - 2*l*h) (T - l*h) T = dyadicInterpExp C₀ l`
(`Step 7`, line 600). -/
theorem carlemanInterpExp_dyadic {C₀ T h l : ℝ} (hl : 0 < l) (hh : 0 < h) (hC₀ : 0 < C₀) :
    carlemanInterpExp C₀ T h (T - 2 * l * h) (T - l * h) T = dyadicInterpExp C₀ l := by
  have ht₁₂ : T - 2 * l * h ≤ T - l * h := by nlinarith
  have ht₂₃ : T - l * h ≤ T := by nlinarith
  dsimp only [carlemanInterpExp, dyadicInterpExp]
  rw [integral_rpow_carlemanTheta ht₂₃ le_rfl hh hC₀,
    integral_rpow_carlemanTheta ht₁₂ ht₂₃ hh hC₀]
  have hθ₃ : T - T + h = h := by ring
  have hθ₂ : T - (T - l * h) + h = (l + 1) * h := by ring
  have hθ₁ : T - (T - 2 * l * h) + h = (2 * l + 1) * h := by ring
  rw [hθ₃, hθ₂, hθ₁,
    Real.mul_rpow (by linarith) hh.le,
    Real.mul_rpow (by linarith) hh.le,
    Real.div_rpow (by linarith) (by linarith)]
  have hh_pow : h ^ (-C₀) ≠ 0 := (Real.rpow_pos_of_pos hh (-C₀)).ne'
  have hl2_pow : (2 * l + 1) ^ C₀ ≠ 0 := (Real.rpow_pos_of_pos (by linarith) C₀).ne'
  have hrel1 : (l + 1) ^ (-C₀) * (l + 1) ^ C₀ = 1 := by
    rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
  have hrel2 : (2 * l + 1) ^ C₀ * (2 * l + 1) ^ (-C₀) = 1 := by
    rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
  have hden_ne : (l + 1) ^ (-C₀) * h ^ (-C₀) - (2 * l + 1) ^ (-C₀) * h ^ (-C₀) ≠ 0 := by
    have hlt : (2 * l + 1) ^ (-C₀) < (l + 1) ^ (-C₀) :=
      Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (neg_lt_zero.mpr hC₀)
    exact sub_ne_zero.mpr (mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hh (-C₀))).ne'
  have hden2_ne : 1 - (l + 1) ^ C₀ / (2 * l + 1) ^ C₀ ≠ 0 := by
    have hlt : (l + 1) ^ C₀ < (2 * l + 1) ^ C₀ :=
      Real.rpow_lt_rpow (by linarith) (by linarith) hC₀
    rw [sub_ne_zero, ne_comm]
    intro h
    exact hlt.ne ((div_eq_one_iff_eq hl2_pow).mp h)
  rw [div_div_div_cancel_right₀ hC₀.ne', div_eq_div_iff hden_ne hden2_ne]
  have hfrac_id : 1 - (l + 1) ^ C₀ / (2 * l + 1) ^ C₀ =
      ((2 * l + 1) ^ C₀ - (l + 1) ^ C₀) / (2 * l + 1) ^ C₀ := by
    field_simp [hl2_pow]
  have hquot_id : ((l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ - 1) / (2 * l + 1) ^ C₀ =
      (l + 1) ^ (-C₀) - (2 * l + 1) ^ (-C₀) := by
    rw [div_eq_iff hl2_pow]
    calc (l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ - 1
        = (l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ -
            (2 * l + 1) ^ C₀ * (2 * l + 1) ^ (-C₀) := by rw [hrel2]
      _ = ((l + 1) ^ (-C₀) - (2 * l + 1) ^ (-C₀)) * (2 * l + 1) ^ C₀ := by ring
  calc (h ^ (-C₀) - (l + 1) ^ (-C₀) * h ^ (-C₀)) * (1 - (l + 1) ^ C₀ / (2 * l + 1) ^ C₀)
      = h ^ (-C₀) * (((1 - (l + 1) ^ (-C₀)) *
          ((2 * l + 1) ^ C₀ - (l + 1) ^ C₀)) / (2 * l + 1) ^ C₀) := by
          rw [hfrac_id]; ring
    _ = h ^ (-C₀) * (((l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ - 1) * ((l + 1) ^ C₀ - 1) /
          (2 * l + 1) ^ C₀) := by
          congr 2
          calc (1 - (l + 1) ^ (-C₀)) * ((2 * l + 1) ^ C₀ - (l + 1) ^ C₀)
              = (2 * l + 1) ^ C₀ - (l + 1) ^ C₀ -
                  (l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ + (l + 1) ^ (-C₀) * (l + 1) ^ C₀ := by ring
            _ = (2 * l + 1) ^ C₀ - (l + 1) ^ C₀ -
                  (l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ + 1 := by rw [hrel1]
            _ = ((l + 1) ^ (-C₀) * (l + 1) ^ C₀) * (2 * l + 1) ^ C₀ -
                  (l + 1) ^ C₀ - (l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ + 1 := by rw [hrel1, one_mul]
            _ = ((l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ - 1) * ((l + 1) ^ C₀ - 1) := by ring
    _ = ((l + 1) ^ C₀ - 1) *
          (h ^ (-C₀) * (((l + 1) ^ (-C₀) * (2 * l + 1) ^ C₀ - 1) / (2 * l + 1) ^ C₀)) := by ring
    _ = ((l + 1) ^ C₀ - 1) * ((l + 1) ^ (-C₀) * h ^ (-C₀) - (2 * l + 1) ^ (-C₀) * h ^ (-C₀)) := by
          rw [hquot_id]; ring

/-- Monotonicity of $\varphi(x) = -\frac{1}{2(2-\alpha)^2} x^{2-\alpha}$ on $[0, \infty)$:
since $\alpha \in (0, 1)$, $2 - \alpha > 0$, so $\varphi$ is nonincreasing on $[0, \infty)$. -/
theorem carlemanPhiSpace_antitoneOn {α : ℝ} (hα : IsDegeneracyRate α) :
    AntitoneOn (carlemanPhiSpace α) (Ici 0) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hc : 0 ≤ 1 / (2 * (2 - α) ^ 2) := by positivity
  intro x hx y hy hxy
  rw [carlemanPhiSpace_apply, carlemanPhiSpace_apply]
  have hrpow : x ^ (2 - α) ≤ y ^ (2 - α) := Real.rpow_le_rpow hx hxy h2α.le
  nlinarith

/-- Existence of large dyadic parameter $l > 1$ making both $C_1 > 0$ and $C_2 > 0$ (`Step 7`,
lines 600–613). -/
theorem exists_large_dyadic_param {α κ s : ℝ} (hα : IsDegeneracyRate α) (hκ : κ ∈ Ioo 0 1)
    (hs : s ∈ Ioo 0 1) :
    ∃ l > (1 : ℝ),
      let M_l := dyadicInterpExp (carlemanCommConstant s) l
      let C₁ := (s * (1 + M_l)) / (4 * (2 - α) ^ 2 * (1 + l))
      let C₂ := (s / (4 * (2 - α) ^ 2)) * (κ ^ (2 - α) - (1 + M_l) / (1 + l))
      0 < M_l ∧ 0 < C₁ ∧ 0 < C₂ := by
  have hC₀ : carlemanCommConstant s ∈ Ioo 0 1 := carlemanCommConstant_mem_Ioo hs
  set C₀ := carlemanCommConstant s
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have hκ_pow : 0 < κ ^ (2 - α) := Real.rpow_pos_of_pos hκ.1 (2 - α)
  set δ : ℝ := 1 - (2 / 3 : ℝ) ^ C₀
  have hδ : 0 < δ := by
    have hlt : (2 / 3 : ℝ) ^ C₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hC₀.1
    linarith
  have hadd_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hadd_top
  have hlim2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 - C₀)) / δ) atTop (𝓝 0) := by
    have hr := (tendsto_rpow_neg_atTop (sub_pos.mpr hC₀.2)).comp hadd_top
    simpa using hr.div_const δ
  have hsum_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) +
      ((n : ℝ) + 1) ^ (-(1 - C₀)) / δ) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  obtain ⟨N, hN_ge, hN_lt⟩ :=
    ((eventually_ge_atTop 2).and (hsum_lim.eventually (gt_mem_nhds hκ_pow))).exists
  refine ⟨(N : ℝ), by exact_mod_cast (show 1 < N by omega), ?_⟩
  dsimp only
  set l : ℝ := (N : ℝ)
  have hl1 : 1 < l := by dsimp only [l]; exact_mod_cast (show 1 < N by omega)
  have hl_pos : 0 < l := by linarith
  have hMl_pos : 0 < dyadicInterpExp C₀ l := by
    rw [← carlemanInterpExp_dyadic (T := 1) (h := 1 / (4 * l)) hl_pos (by positivity) hC₀.1]
    refine carlemanInterpExp_pos ?_ ?_ le_rfl (by positivity) hC₀.1
    · field_simp [hl_pos.ne']; linarith
    · field_simp [hl_pos.ne']; linarith
  have hMl_lt : dyadicInterpExp C₀ l < ((l + 1) ^ C₀ - 1) / δ := by
    dsimp only [dyadicInterpExp]
    have hnum_pos : 0 < (l + 1) ^ C₀ - 1 := by
      have hgt : (1 : ℝ) < (l + 1) ^ C₀ := Real.one_lt_rpow (by linarith) hC₀.1
      linarith
    have hratio : (l + 1) / (2 * l + 1) < 2 / 3 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hpow_lt : ((l + 1) / (2 * l + 1)) ^ C₀ < (2 / 3 : ℝ) ^ C₀ :=
      Real.rpow_lt_rpow (by positivity) hratio hC₀.1
    have hden_pos : 0 < 1 - ((l + 1) / (2 * l + 1)) ^ C₀ := by linarith
    exact div_lt_div_of_pos_left hnum_pos hδ (by linarith)
  have hquot_lt : (1 + dyadicInterpExp C₀ l) / (1 + l) < κ ^ (2 - α) := by
    have h1 : (1 + dyadicInterpExp C₀ l) / (1 + l) <
        1 / (l + 1) + ((l + 1) ^ C₀ - 1) / (δ * (l + 1)) := by
      calc (1 + dyadicInterpExp C₀ l) / (1 + l)
          = 1 / (l + 1) + dyadicInterpExp C₀ l / (l + 1) := by ring
        _ < 1 / (l + 1) + (((l + 1) ^ C₀ - 1) / δ) / (l + 1) := by gcongr
        _ = 1 / (l + 1) + ((l + 1) ^ C₀ - 1) / (δ * (l + 1)) := by rw [div_div]
    have h2 : ((l + 1) ^ C₀ - 1) / (δ * (l + 1)) ≤ (l + 1) ^ (-(1 - C₀)) / δ := by
      have hsub_le : (l + 1) ^ C₀ - 1 ≤ (l + 1) ^ C₀ := by linarith
      have hrpow_id : (l + 1) ^ C₀ / (l + 1) = (l + 1) ^ (-(1 - C₀)) := by
        have hpos : 0 < l + 1 := by linarith
        calc (l + 1) ^ C₀ / (l + 1)
            = (l + 1) ^ C₀ * (l + 1) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
          _ = (l + 1) ^ (C₀ + -1) := (Real.rpow_add hpos C₀ (-1)).symm
          _ = (l + 1) ^ (-(1 - C₀)) := by ring_nf
      calc ((l + 1) ^ C₀ - 1) / (δ * (l + 1))
          ≤ (l + 1) ^ C₀ / (δ * (l + 1)) :=
            div_le_div_of_nonneg_right hsub_le (by positivity)
        _ = ((l + 1) ^ C₀ / (l + 1)) / δ := by
            field_simp [(show l + 1 ≠ 0 by linarith), hδ.ne']
        _ = (l + 1) ^ (-(1 - C₀)) / δ := by rw [hrpow_id]
    linarith
  have hC1_pos : 0 < s * (1 + dyadicInterpExp C₀ l) / (4 * (2 - α) ^ 2 * (1 + l)) :=
    div_pos (mul_pos hs.1 (by linarith))
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h2α)) (by linarith))
  have hC2_pos : 0 < s / (4 * (2 - α) ^ 2) * (κ ^ (2 - α) - (1 + dyadicInterpExp C₀ l) / (1 + l)) :=
    mul_pos (div_pos hs.1 (mul_pos (by norm_num) (sq_pos_of_pos h2α))) (sub_pos.mpr hquot_lt)
  exact ⟨hMl_pos, hC1_pos, hC2_pos⟩

/-- `Step 6` (`\eqref{eqq6}`–`\eqref{ing7}`, lines 555–617): weighted norm comparisons converting
three-point log-convexity of $w = e^{\phi/2} u$ into the local-vs-global bound on $(0, \kappa)$
for every $h \in (0, T / (2 l))$. -/
theorem weighted_to_local_bound {α κ β₀ β₁ T s h l : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁)
    (hs : s ∈ Ioo 0 1) (hh : h ∈ Ioc 0 1) (hl : 1 < l) (h2lh : 2 * l * h < T)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} {uL2 : ℝ → L2Unit}
    (hu0 : uL2 0 = u₀)
    (hae : ∀ t ∈ Ioc 0 T, (uL2 t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u t)
    (hanti : AntitoneOn (fun t ↦ ‖uL2 t‖) (Icc 0 T))
    (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u) :
    let M_l := dyadicInterpExp (carlemanCommConstant s) l
    let C₁ := (s * (1 + M_l)) / (4 * (2 - α) ^ 2 * (1 + l))
    let C₂ := (s / (4 * (2 - α) ^ 2)) * (κ ^ (2 - α) - (1 + M_l) / (1 + l))
    ‖uL2 T‖ ^ (1 + M_l) ≤
      Real.exp (C₁ / h) * ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T)‖ +
        Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l) := by
  dsimp only
  set C₀ := carlemanCommConstant s
  have hC₀ : C₀ ∈ Ioo 0 1 := carlemanCommConstant_mem_Ioo hs
  set M_l := dyadicInterpExp C₀ l
  set C₁ := (s * (1 + M_l)) / (4 * (2 - α) ^ 2 * (1 + l))
  set C₂ := (s / (4 * (2 - α) ^ 2)) * (κ ^ (2 - α) - (1 + M_l) / (1 + l))
  by_cases huT_zero : uL2 T = 0
  · rw [huT_zero, norm_zero]
    have hM_pos : 0 < 1 + M_l := by
      have : 0 < M_l := by
        dsimp only [M_l]
        rw [← carlemanInterpExp_dyadic (T := T) (h := h) (by linarith) hh.1 hC₀.1]
        have hlh : 0 < l * h := mul_pos (by linarith) hh.1
        exact carlemanInterpExp_pos (by linarith) (by linarith) le_rfl hh.1 hC₀.1
      linarith
    rw [Real.zero_rpow hM_pos.ne']
    positivity
  have huT_pos : 0 < ‖uL2 T‖ := norm_pos_iff.mpr huT_zero
  set E_w := carlemanConjEnergy α T s h u
  set D_w := carlemanConjDirichlet α T s h u
  have hEw_def : ∀ t ∈ Icc 0 T, E_w t = ∫ x in (0 : ℝ)..1, carlemanConjState α T s h u t x ^ 2 :=
    fun t _ ↦ carlemanConjEnergy_def α T s h u t
  have hEw_cont := continuousOn_carlemanConjEnergy hs hh hsol
  have hDw_cont := continuousOn_carlemanConjDirichlet hs hh hsol
  have h2α_pos : 0 < 2 - α := by linarith [hα.2]
  have hφ_anti := carlemanPhiSpace_antitoneOn hα
  have hφ0 : carlemanPhiSpace α 0 = 0 := by
    rw [carlemanPhiSpace_apply, Real.zero_rpow h2α_pos.ne']; ring
  have hφ1 : carlemanPhiSpace α 1 = -(1 / (2 * (2 - α) ^ 2)) := by
    rw [carlemanPhiSpace_apply, Real.one_rpow]; ring
  have hφκ : carlemanPhiSpace α κ = -(1 / (2 * (2 - α) ^ 2)) * κ ^ (2 - α) := rfl
  have hEw_bounds : ∀ t ∈ Ioc 0 T,
      Real.exp (s * carlemanPhiSpace α 1 / carlemanTheta T h t) * ‖uL2 t‖ ^ 2 ≤ E_w t ∧
      E_w t ≤ ‖uL2 t‖ ^ 2 := by
    intro t ht
    have hθ_pos : 0 < carlemanTheta T h t := carlemanTheta_pos hh.1 ht.2
    have hnorm_sq : ‖uL2 t‖ ^ 2 = ∫ x in (0 : ℝ)..1, u t x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hae t ht] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx]; ring
    have hint_u_ioo : IntegrableOn (fun x ↦ u t x ^ 2) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.congr_fun_ae (Lp.memLp (uL2 t)).integrable_sq
        ((hae t ht).mono fun x hx ↦ by dsimp only; rw [hx])
    have hint_u : IntervalIntegrable (fun x ↦ u t x ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_u_ioo
    have hcont_exp : ContinuousOn (fun x ↦ Real.exp (carlemanWeight α T s h x t)) (Icc 0 1) := by
      refine Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
      simp_rw [carlemanWeight_apply, carlemanPhiSpace_apply]
      exact (continuousOn_const.mul
        ((continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr h2α_pos.le).continuousOn).div_const _))
    have haesm_w : AEStronglyMeasurable (fun x ↦ carlemanConjState α T s h u t x ^ 2)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine (((hcont_exp.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).mul hint_u_ioo.aestronglyMeasurable).congr
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [carlemanConjState_apply, mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have hint_w_ioo : IntegrableOn (fun x ↦ carlemanConjState α T s h u t x ^ 2)
        (Ioo (0 : ℝ) 1) volume := by
      refine hint_u_ioo.mono' haesm_w
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), carlemanConjState_apply, carlemanWeight_apply,
        mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (s * (carlemanPhiSpace α x /
          carlemanTheta T h t) / 2) = s * (carlemanPhiSpace α x / carlemanTheta T h t) by
          push_cast; ring]
      have hφ_le : carlemanPhiSpace α x ≤ 0 := by
        rw [← hφ0]; exact hφ_anti (by norm_num) hx.1.le hx.1.le
      have hexp_le : Real.exp (s * (carlemanPhiSpace α x / carlemanTheta T h t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hs.1.le
          (div_nonpos_of_nonpos_of_nonneg hφ_le hθ_pos.le)
      calc Real.exp (s * (carlemanPhiSpace α x / carlemanTheta T h t)) * u t x ^ 2
          ≤ 1 * u t x ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        _ = u t x ^ 2 := one_mul _
    have hint_w : IntervalIntegrable (fun x ↦ carlemanConjState α T s h u t x ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_w_ioo
    rw [hEw_def t ⟨ht.1.le, ht.2⟩, hnorm_sq, ← intervalIntegral.integral_const_mul]
    refine ⟨intervalIntegral.integral_mono_on zero_le_one (hint_u.const_mul _) hint_w fun x hx ↦ ?_,
      intervalIntegral.integral_mono_on zero_le_one hint_w hint_u fun x hx ↦ ?_⟩
    · rw [carlemanConjState_apply, carlemanWeight_apply, mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * (s * (carlemanPhiSpace α x /
          carlemanTheta T h t) / 2) = s * (carlemanPhiSpace α x / carlemanTheta T h t) by
          push_cast; ring]
      have hφ_le : carlemanPhiSpace α 1 ≤ carlemanPhiSpace α x :=
        hφ_anti hx.1 (by norm_num) hx.2
      have hexp_le : Real.exp (s * carlemanPhiSpace α 1 / carlemanTheta T h t) ≤
          Real.exp (s * (carlemanPhiSpace α x / carlemanTheta T h t)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hφ_le hθ_pos.le) hs.1.le
      exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
    · rw [carlemanConjState_apply, carlemanWeight_apply, mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * (s * (carlemanPhiSpace α x /
          carlemanTheta T h t) / 2) = s * (carlemanPhiSpace α x / carlemanTheta T h t) by
          push_cast; ring]
      have hφ_le : carlemanPhiSpace α x ≤ 0 := by
        rw [← hφ0]; exact hφ_anti (by norm_num) hx.1 hx.1
      have hexp_le : Real.exp (s * (carlemanPhiSpace α x / carlemanTheta T h t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hs.1.le
          (div_nonpos_of_nonpos_of_nonneg hφ_le hθ_pos.le)
      calc Real.exp (s * (carlemanPhiSpace α x / carlemanTheta T h t)) * u t x ^ 2
          ≤ 1 * u t x ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        _ = u t x ^ 2 := one_mul _
  set t₁ := T - 2 * l * h
  set t₂ := T - l * h
  have hlh : 0 < l * h := mul_pos (by linarith) hh.1
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
  have ht₁₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
  have ht₂T : t₂ < T := by dsimp only [t₂]; linarith
  have hEw_pos : ∀ t ∈ Icc t₁ T, 0 < E_w t := by
    intro t ht
    have ht_ioc : t ∈ Ioc 0 T := ⟨ht₁_pos.trans_le ht.1, ht.2⟩
    have hu_ge : ‖uL2 T‖ ≤ ‖uL2 t‖ :=
      hanti ⟨ht₁_pos.le.trans ht.1, ht.2⟩ ⟨by linarith, le_rfl⟩ ht.2
    have hpos_u : 0 < ‖uL2 t‖ ^ 2 := sq_pos_of_pos (huT_pos.trans_le hu_ge)
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos_u) (hEw_bounds t ht_ioc).1
  have hodi_on : ∀ t ∈ Ioo t₁ T,
      HasDerivAt E_w (-2 * carlemanConjFrequency D_w E_w t * E_w t) t ∧
      HasDerivAt (carlemanConjFrequency D_w E_w) (deriv (carlemanConjFrequency D_w E_w) t) t ∧
      deriv (carlemanConjFrequency D_w E_w) t ≤
        ((1 + C₀) / (T - t + h)) * carlemanConjFrequency D_w E_w t := by
    intro t ht
    have ht0T : t ∈ Ioo 0 T := ⟨ht₁_pos.trans ht.1, ht.2⟩
    have ⟨_, _, _, _, _, _, hdom, _, _, _⟩ := hsol
    exact carlemanFrequency_odi hα hH hs hh.1
      (fun r hr ↦ memDegenerateRobinDomain_carlemanConjState (s := s) hα
        (carlemanTheta_pos hh.1 hr.2.le).ne' (hdom r ⟨hr.1, hr.2.le⟩))
      (fun r hr ↦ hasDerivAt_carlemanConjEnergy hα hs hh hsol hr)
      (fun r hr ↦ (deriv_carlemanConjDirichlet_le hα hH.2.2 hs hh hsol hr).1)
      (fun r hr ↦ (deriv_carlemanConjDirichlet_le hα hH.2.2 hs hh hsol hr).2)
      (fun r hr ↦ carlemanConjDirichlet_sq_le hα
        (carlemanTheta_pos hh.1 hr.2.le).ne' hsol hr)
      (fun r _ ↦ carlemanConjDirichlet_def α T s h u r)
      ht0T (hEw_pos t ⟨ht.1.le, ht.2.le⟩)
  have hN_cont : ContinuousOn (carlemanConjFrequency D_w E_w) (Icc t₁ T) :=
    (hDw_cont.mono (Icc_subset_Icc ht₁_pos.le le_rfl)).div
      (hEw_cont.mono (Icc_subset_Icc ht₁_pos.le le_rfl)) fun t ht ↦ (hEw_pos t ht).ne'
  have h3pt := three_point_log_convex ht₁₂ ht₂T le_rfl hh.1 hC₀.1
    (hEw_cont.mono (Icc_subset_Icc ht₁_pos.le le_rfl)) hN_cont hEw_pos
    (fun t ht ↦ (hodi_on t ht).1) (fun t ht ↦ (hodi_on t ht).2.1)
    (fun t ht ↦ (hodi_on t ht).2.2)
  rw [carlemanInterpExp_dyadic (by linarith) hh.1 hC₀.1] at h3pt
  -- Compare `‖uL2 T‖` to `Real.sqrt (E_w t₂)`, `Real.sqrt (E_w t₁)` to `‖u₀‖`, and
  -- `Real.sqrt (E_w T)` to `‖restrictControl κ hH.1 (uL2 T)‖ + exp(...) * ‖u₀‖`.
  have hM_pos : 0 < M_l := by
    dsimp only [M_l]
    rw [← carlemanInterpExp_dyadic (T := T) (h := h) (by linarith) hh.1 hC₀.1]
    exact carlemanInterpExp_pos ht₁₂ ht₂T le_rfl hh.1 hC₀.1
  have hstep_t₂ : ‖uL2 T‖ ^ (1 + M_l) ≤ Real.exp (C₁ / h) * Real.sqrt (E_w t₂) ^ (1 + M_l) := by
    have hu_ge : ‖uL2 T‖ ≤ ‖uL2 t₂‖ :=
      hanti ⟨ht₁_pos.le.trans ht₁₂.le, ht₂T.le⟩ ⟨by linarith, le_rfl⟩ ht₂T.le
    have hE2 := (hEw_bounds t₂ ⟨ht₁_pos.trans ht₁₂, ht₂T.le⟩).1
    have hθ₂ : carlemanTheta T h t₂ = (1 + l) * h := by
      rw [carlemanTheta_apply]; dsimp only [t₂]; ring
    rw [hθ₂, hφ1] at hE2
    have hsqrt2 : Real.exp (s * (-(1 / (2 * (2 - α) ^ 2))) / ((1 + l) * h) / 2) * ‖uL2 T‖ ≤
        Real.sqrt (E_w t₂) := by
      calc Real.exp (s * (-(1 / (2 * (2 - α) ^ 2))) / ((1 + l) * h) / 2) * ‖uL2 T‖
          ≤ Real.exp (s * (-(1 / (2 * (2 - α) ^ 2))) / ((1 + l) * h) / 2) * ‖uL2 t₂‖ :=
            mul_le_mul_of_nonneg_left hu_ge (Real.exp_nonneg _)
        _ = Real.sqrt (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2))) / ((1 + l) * h)) *
              ‖uL2 t₂‖ ^ 2) := by
            rw [Real.sqrt_mul (Real.exp_nonneg _), Real.sqrt_sq (norm_nonneg _),
              ← Real.exp_half]
        _ ≤ Real.sqrt (E_w t₂) := Real.sqrt_le_sqrt hE2
    have hrpow2 := Real.rpow_le_rpow (by positivity) hsqrt2 (by linarith : 0 ≤ 1 + M_l)
    rw [Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _), ← Real.exp_mul] at hrpow2
    have hexp_eq : s * (-(1 / (2 * (2 - α) ^ 2))) / ((1 + l) * h) / 2 * (1 + M_l) =
        -(C₁ / h) := by
      dsimp only [C₁]
      field_simp [h2α_pos.ne', hh.1.ne', (show 1 + l ≠ 0 by linarith)]
      ring
    rw [hexp_eq, Real.exp_neg] at hrpow2
    calc ‖uL2 T‖ ^ (1 + M_l)
        = Real.exp (C₁ / h) * ((Real.exp (C₁ / h))⁻¹ * ‖uL2 T‖ ^ (1 + M_l)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
      _ ≤ Real.exp (C₁ / h) * Real.sqrt (E_w t₂) ^ (1 + M_l) :=
          mul_le_mul_of_nonneg_left hrpow2 (Real.exp_nonneg _)
  have hstep_t₁ : Real.sqrt (E_w t₁) ^ M_l ≤ ‖u₀‖ ^ M_l := by
    have hu_le : ‖uL2 t₁‖ ≤ ‖u₀‖ := by
      rw [← hu0]
      exact hanti ⟨le_rfl, by linarith⟩ ⟨ht₁_pos.le, by linarith⟩ ht₁_pos.le
    have hE1 := (hEw_bounds t₁ ⟨ht₁_pos, by linarith⟩).2
    have hsqrt1 : Real.sqrt (E_w t₁) ≤ ‖u₀‖ :=
      (Real.sqrt_le_sqrt hE1).trans ((Real.sqrt_sq (norm_nonneg _)).le.trans hu_le)
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt1 hM_pos.le
  set C₃ := (s / (4 * (2 - α) ^ 2)) * κ ^ (2 - α)
  have hstep_T : Real.sqrt (E_w T) ≤
      ‖restrictControl κ hH.1 (uL2 T)‖ + Real.exp (-C₃ / h) * ‖u₀‖ := by
    have hT_pos : 0 < T := by linarith
    have hθT : carlemanTheta T h T = h := by rw [carlemanTheta_apply]; ring
    have hsub : Ioo (0 : ℝ) κ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hH.1.2.le
    have hint_w_ioo : IntegrableOn (fun x ↦ carlemanConjState α T s h u T x ^ 2)
        (Ioo (0 : ℝ) 1) volume := by
      have hcont_exp : ContinuousOn (fun x ↦ Real.exp (carlemanWeight α T s h x T)) (Icc 0 1) := by
        refine Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
        simp_rw [carlemanWeight_apply, carlemanPhiSpace_apply]
        exact continuousOn_const.mul
          ((continuousOn_const.mul
            (continuous_id.rpow_const fun _ ↦ Or.inr h2α_pos.le).continuousOn).div_const _)
      have hint_u_ioo : IntegrableOn (fun x ↦ u T x ^ 2) (Ioo (0 : ℝ) 1) volume :=
        IntegrableOn.congr_fun_ae (Lp.memLp (uL2 T)).integrable_sq
          ((hae T ⟨hT_pos, le_rfl⟩).mono fun x hx ↦ by dsimp only; rw [hx])
      have haesm_w : AEStronglyMeasurable (fun x ↦ carlemanConjState α T s h u T x ^ 2)
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        refine (((hcont_exp.mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo).mul hint_u_ioo.aestronglyMeasurable).congr
          (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.mul_apply]
        rw [carlemanConjState_apply, mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      refine hint_u_ioo.mono' haesm_w
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), carlemanConjState_apply, carlemanWeight_apply,
        mul_pow, ← Real.exp_nat_mul, hθT,
        show (2 : ℕ) * (s * (carlemanPhiSpace α x / h) / 2) =
          s * (carlemanPhiSpace α x / h) by push_cast; ring]
      have hφ_le : carlemanPhiSpace α x ≤ 0 := by
        rw [← hφ0]; exact hφ_anti (by norm_num) hx.1.le hx.1.le
      have hexp_le : Real.exp (s * (carlemanPhiSpace α x / h)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hs.1.le (div_nonpos_of_nonpos_of_nonneg hφ_le hh.1.le)
      calc Real.exp (s * (carlemanPhiSpace α x / h)) * u T x ^ 2
          ≤ 1 * u T x ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        _ = u T x ^ 2 := one_mul _
    have hsplit := setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Ioo.diff measurableSet_Ioo)
      (hint_w_ioo.mono_set hsub) (hint_w_ioo.mono_set sdiff_subset)
    rw [union_sdiff_cancel hsub] at hsplit
    have hEwT : E_w T = (∫ x in Ioo (0 : ℝ) κ, carlemanConjState α T s h u T x ^ 2) +
        ∫ x in Ioo (0 : ℝ) 1 \ Ioo (0 : ℝ) κ, carlemanConjState α T s h u T x ^ 2 := by
      rw [hEw_def T ⟨hT_pos.le, le_rfl⟩, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, hsplit]
    have hpart1 : (∫ x in Ioo (0 : ℝ) κ, carlemanConjState α T s h u T x ^ 2) ≤
        ‖restrictControl κ hH.1 (uL2 T)‖ ^ 2 := by
      have hr_norm : ‖restrictControl κ hH.1 (uL2 T)‖ ^ 2 = ∫ x in Ioo (0 : ℝ) κ, u T x ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hr_ae : (restrictControlVal κ hH.1 (uL2 T) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) κ)]
            (uL2 T : ℝ → ℝ) := MemLp.coeFn_toLp _
        have hae_r : (fun x ↦ ⟪(restrictControl κ hH.1 (uL2 T) : ℝ → ℝ) x,
            (restrictControl κ hH.1 (uL2 T) : ℝ → ℝ) x⟫_ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) κ)]
            fun x ↦ u T x ^ 2 := by
          filter_upwards [hr_ae,
            ae_restrict_of_ae_restrict_of_subset hsub (hae T ⟨hT_pos, le_rfl⟩)] with x hx1 hx2
          rw [RCLike.inner_apply, conj_trivial, restrictControl_apply, hx1, hx2]; ring
        exact integral_congr_ae hae_r
      rw [hr_norm]
      have hint_u_sub : IntegrableOn (fun x ↦ u T x ^ 2) (Ioo (0 : ℝ) κ) volume :=
        (IntegrableOn.congr_fun_ae (Lp.memLp (uL2 T)).integrable_sq
          ((hae T ⟨hT_pos, le_rfl⟩).mono fun x hx ↦ by dsimp only; rw [hx])).mono_set hsub
      refine setIntegral_mono_on (hint_w_ioo.mono_set hsub) hint_u_sub
        measurableSet_Ioo fun x hx ↦ ?_
      rw [carlemanConjState_apply, carlemanWeight_apply, mul_pow, ← Real.exp_nat_mul, hθT,
        show (2 : ℕ) * (s * (carlemanPhiSpace α x / h) / 2) =
          s * (carlemanPhiSpace α x / h) by push_cast; ring]
      have hφ_le : carlemanPhiSpace α x ≤ 0 := by
        rw [← hφ0]; exact hφ_anti (by norm_num) hx.1.le hx.1.le
      have hexp_le : Real.exp (s * (carlemanPhiSpace α x / h)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hs.1.le (div_nonpos_of_nonpos_of_nonneg hφ_le hh.1.le)
      calc Real.exp (s * (carlemanPhiSpace α x / h)) * u T x ^ 2
          ≤ 1 * u T x ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        _ = u T x ^ 2 := one_mul _
    have hpart2 : (∫ x in Ioo (0 : ℝ) 1 \ Ioo (0 : ℝ) κ,
        carlemanConjState α T s h u T x ^ 2) ≤ (Real.exp (-C₃ / h) * ‖u₀‖) ^ 2 := by
      have hint_u_ioo : IntegrableOn (fun x ↦ u T x ^ 2) (Ioo (0 : ℝ) 1) volume :=
        IntegrableOn.congr_fun_ae (Lp.memLp (uL2 T)).integrable_sq
          ((hae T ⟨hT_pos, le_rfl⟩).mono fun x hx ↦ by dsimp only; rw [hx])
      have hmono2 : (∫ x in Ioo (0 : ℝ) 1 \ Ioo (0 : ℝ) κ,
          carlemanConjState α T s h u T x ^ 2) ≤
          ∫ x in Ioo (0 : ℝ) 1 \ Ioo (0 : ℝ) κ,
            Real.exp (-2 * C₃ / h) * u T x ^ 2 := by
        refine setIntegral_mono_on (hint_w_ioo.mono_set sdiff_subset)
          ((hint_u_ioo.mono_set sdiff_subset).const_mul _)
          (measurableSet_Ioo.diff measurableSet_Ioo) fun x hx ↦ ?_
        have hκx : κ ≤ x := by
          simp only [Set.mem_sdiff, mem_Ioo, not_and_or, not_lt] at hx
          rcases hx.2 with h1 | h2
          · linarith [hx.1.1]
          · exact h2
        rw [carlemanConjState_apply, carlemanWeight_apply, mul_pow, ← Real.exp_nat_mul, hθT,
          show (2 : ℕ) * (s * (carlemanPhiSpace α x / h) / 2) =
            s * (carlemanPhiSpace α x / h) by push_cast; ring]
        have hφ_le : carlemanPhiSpace α x ≤ carlemanPhiSpace α κ :=
          hφ_anti hH.1.1.le hx.1.1.le hκx
        have hexp_le : Real.exp (s * (carlemanPhiSpace α x / h)) ≤ Real.exp (-2 * C₃ / h) := by
          refine Real.exp_le_exp.mpr ?_
          have hκ_eq : s * (carlemanPhiSpace α κ / h) = -2 * C₃ / h := by
            rw [hφκ]; dsimp only [C₃]; field_simp [h2α_pos.ne', hh.1.ne']; ring
          rw [← hκ_eq]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hφ_le hh.1.le) hs.1.le
        exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
      rw [integral_const_mul] at hmono2
      have hset_le : (∫ x in Ioo (0 : ℝ) 1 \ Ioo (0 : ℝ) κ, u T x ^ 2) ≤ ‖u₀‖ ^ 2 := by
        have h1 : (∫ x in Ioo (0 : ℝ) 1 \ Ioo (0 : ℝ) κ, u T x ^ 2) ≤
            ∫ x in Ioo (0 : ℝ) 1, u T x ^ 2 :=
          setIntegral_mono_set hint_u_ioo (Eventually.of_forall fun _ ↦ sq_nonneg _)
            sdiff_subset.eventuallySubset
        have h2 : (∫ x in Ioo (0 : ℝ) 1, u T x ^ 2) = ‖uL2 T‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hae T ⟨hT_pos, le_rfl⟩] with x hx
          rw [RCLike.inner_apply, conj_trivial, hx]; ring
        have hu_le : ‖uL2 T‖ ≤ ‖u₀‖ := by
          rw [← hu0]; exact hanti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
        nlinarith [norm_nonneg (uL2 T), norm_nonneg u₀]
      have hsq_exp : (Real.exp (-C₃ / h) * ‖u₀‖) ^ 2 = Real.exp (-2 * C₃ / h) * ‖u₀‖ ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hsq_exp]
      exact hmono2.trans (mul_le_mul_of_nonneg_left hset_le (Real.exp_nonneg _))
    have hEwT_le : E_w T ≤ (‖restrictControl κ hH.1 (uL2 T)‖ + Real.exp (-C₃ / h) * ‖u₀‖) ^ 2 := by
      have ha : 0 ≤ ‖restrictControl κ hH.1 (uL2 T)‖ := norm_nonneg _
      have hb : 0 ≤ Real.exp (-C₃ / h) * ‖u₀‖ := by positivity
      nlinarith [hEwT, hpart1, hpart2]
    calc Real.sqrt (E_w T)
        ≤ Real.sqrt ((‖restrictControl κ hH.1 (uL2 T)‖ + Real.exp (-C₃ / h) * ‖u₀‖) ^ 2) :=
          Real.sqrt_le_sqrt hEwT_le
      _ = ‖restrictControl κ hH.1 (uL2 T)‖ + Real.exp (-C₃ / h) * ‖u₀‖ :=
          Real.sqrt_sq (by positivity)
  have hcomb : Real.sqrt (E_w t₁) ^ M_l * Real.sqrt (E_w T) ≤
      ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T)‖ +
        Real.exp (-C₃ / h) * ‖u₀‖ ^ (1 + M_l) := by
    calc Real.sqrt (E_w t₁) ^ M_l * Real.sqrt (E_w T)
        ≤ ‖u₀‖ ^ M_l * (‖restrictControl κ hH.1 (uL2 T)‖ + Real.exp (-C₃ / h) * ‖u₀‖) :=
          mul_le_mul hstep_t₁ hstep_T (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T)‖ +
            Real.exp (-C₃ / h) * (‖u₀‖ ^ M_l * ‖u₀‖) := by ring
      _ = ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T)‖ +
            Real.exp (-C₃ / h) * ‖u₀‖ ^ (1 + M_l) := by
          rcases (norm_nonneg u₀).eq_or_lt with hu0_zero | hu0_pos
          · rw [← hu0_zero, Real.zero_rpow hM_pos.ne', zero_mul,
              Real.zero_rpow (by linarith : 1 + M_l ≠ 0), mul_zero]
          · congr 2
            calc ‖u₀‖ ^ M_l * ‖u₀‖
                = ‖u₀‖ ^ M_l * ‖u₀‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = ‖u₀‖ ^ (M_l + 1) := (Real.rpow_add hu0_pos M_l 1).symm
              _ = ‖u₀‖ ^ (1 + M_l) := by ring_nf
  have hexp_C2 : Real.exp (C₁ / h) * Real.exp (-C₃ / h) = Real.exp (-C₂ / h) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [C₁, C₂, C₃]
    field_simp [h2α_pos.ne', hh.1.ne', (show 1 + l ≠ 0 by linarith)]
    ring
  calc ‖uL2 T‖ ^ (1 + M_l)
      ≤ Real.exp (C₁ / h) * Real.sqrt (E_w t₂) ^ (1 + M_l) := hstep_t₂
    _ ≤ Real.exp (C₁ / h) * (Real.sqrt (E_w t₁) ^ M_l * Real.sqrt (E_w T)) :=
        mul_le_mul_of_nonneg_left h3pt (Real.exp_nonneg _)
    _ ≤ Real.exp (C₁ / h) * (‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T)‖ +
          Real.exp (-C₃ / h) * ‖u₀‖ ^ (1 + M_l)) :=
        mul_le_mul_of_nonneg_left hcomb (Real.exp_nonneg _)
    _ = Real.exp (C₁ / h) * ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T)‖ +
          (Real.exp (C₁ / h) * Real.exp (-C₃ / h)) * ‖u₀‖ ^ (1 + M_l) := by ring
    _ = Real.exp (C₁ / h) * ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T)‖ +
          Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l) := by rw [hexp_C2]

private lemma exp_optimize_rpow {p q r M C₁ C₂ B : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hr : 0 ≤ r)
    (hM : 0 < M) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hB : 0 < B)
    (hall : ∀ h > (0 : ℝ), p ^ (1 + M) ≤
      Real.exp (C₁ / h) * q ^ M * r + Real.exp B * Real.exp (-C₂ / h) * q ^ (1 + M)) :
    p ^ (1 + M + (1 + M) * (C₁ / C₂)) ≤
      Real.exp (1 + (C₁ / C₂) * (1 + B)) * q ^ (M + (1 + M) * (C₁ / C₂)) * r := by
  have hq : 0 < q := hp.trans_le hpq
  have hr_pos : 0 < r := by
    rcases hr.eq_or_lt with rfl | hrp
    · exfalso
      have hadd_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      have hlim : Tendsto (fun n : ℕ ↦
          Real.exp B * Real.exp (-C₂ * ((n : ℝ) + 1)) * q ^ (1 + M)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := Real.exp B)).mul
          (Real.tendsto_exp_atBot.comp (hadd_top.const_mul_atTop_of_neg
            (neg_lt_zero.mpr hC₂)))).mul_const (q ^ (1 + M))
      have hle0 : p ^ (1 + M) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun n : ℕ ↦ by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h1 := hall (1 / ((n : ℝ) + 1)) (div_pos one_pos hn)
          rw [mul_zero, zero_add] at h1
          have hdiv_eq : -C₂ / (1 / ((n : ℝ) + 1)) = -C₂ * ((n : ℝ) + 1) := by field_simp [hn.ne']
          rwa [hdiv_eq] at h1)
      linarith [Real.rpow_pos_of_pos hp (1 + M)]
    · exact hrp
  set R : ℝ := q / p
  have hR1 : 1 ≤ R := (one_le_div hp).mpr hpq
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR1
  set D : ℝ := Real.log 2 + B + (1 + M) * Real.log R
  have hD : 0 < D := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log R := Real.log_nonneg hR1
    positivity
  set hStar : ℝ := C₂ / D
  have hhStar : 0 < hStar := div_pos hC₂ hD
  have hC2_h : C₂ / hStar = D := by dsimp only [hStar]; field_simp [hD.ne', hC₂.ne']
  have hC1_h : C₁ / hStar = (C₁ / C₂) * D := by dsimp only [hStar]; field_simp [hD.ne', hC₂.ne']
  have hsecond : Real.exp B * Real.exp (-C₂ / hStar) * q ^ (1 + M) = (1 / 2) * p ^ (1 + M) := by
    rw [neg_div, hC2_h]
    have hexp_s : Real.exp (-D) = (1 / 2) * Real.exp (-B) * (R ^ (1 + M))⁻¹ := by
      have hD_eq : -D = -Real.log 2 + -B + -(Real.log R * (1 + M)) := by dsimp only [D]; ring
      rw [hD_eq, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
        Real.exp_neg, Real.exp_neg, ← Real.rpow_def_of_pos hR_pos (1 + M)]
      ring
    rw [hexp_s, show R ^ (1 + M) = q ^ (1 + M) / p ^ (1 + M) from Real.div_rpow hq.le hp.le _]
    have hq_ne : q ^ (1 + M) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hp_ne : p ^ (1 + M) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    calc Real.exp B * ((1 / 2) * Real.exp (-B) * (q ^ (1 + M) / p ^ (1 + M))⁻¹) * q ^ (1 + M)
        = (1 / 2) * (Real.exp B * Real.exp (-B)) *
            ((q ^ (1 + M) / p ^ (1 + M))⁻¹ * q ^ (1 + M)) := by ring
      _ = (1 / 2) * 1 * p ^ (1 + M) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          congr 1; field_simp [hq_ne, hp_ne]
      _ = (1 / 2) * p ^ (1 + M) := by ring
  have h1 := hall hStar hhStar
  rw [hsecond] at h1
  have h2_mul : p ^ (1 + M) ≤ 2 * Real.exp ((C₁ / C₂) * D) * q ^ M * r := by
    rw [← hC1_h]; linarith
  have hlog2_le1 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hscalar : 2 * Real.exp ((C₁ / C₂) * D) ≤
      Real.exp (1 + (C₁ / C₂) * (1 + B)) * R ^ ((1 + M) * (C₁ / C₂)) := by
    have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    rw [h2_eq, ← Real.exp_add, Real.rpow_def_of_pos hR_pos, ← Real.exp_add, Real.exp_le_exp]
    have hD_le : Real.log 2 + (C₁ / C₂) * D ≤
        1 + (C₁ / C₂) * (1 + B) + Real.log R * ((1 + M) * (C₁ / C₂)) := by
      dsimp only [D]
      nlinarith [show 0 < C₁ / C₂ by positivity]
    exact hD_le
  set E_k := (1 + M) * (C₁ / C₂)
  have hp_ek : 0 < p ^ E_k := Real.rpow_pos_of_pos hp E_k
  have hR_div : R ^ E_k = q ^ E_k / p ^ E_k := Real.div_rpow hq.le hp.le E_k
  have hexp_p : 2 * Real.exp ((C₁ / C₂) * D) * p ^ E_k ≤
      Real.exp (1 + (C₁ / C₂) * (1 + B)) * q ^ E_k := by
    have hm := mul_le_mul_of_nonneg_right hscalar hp_ek.le
    rw [hR_div] at hm
    calc 2 * Real.exp ((C₁ / C₂) * D) * p ^ E_k
        ≤ Real.exp (1 + (C₁ / C₂) * (1 + B)) * (q ^ E_k / p ^ E_k) * p ^ E_k := hm
      _ = Real.exp (1 + (C₁ / C₂) * (1 + B)) * q ^ E_k := by field_simp [hp_ek.ne']
  calc p ^ (1 + M + E_k)
      = p ^ (1 + M) * p ^ E_k := Real.rpow_add hp (1 + M) E_k
    _ ≤ (2 * Real.exp ((C₁ / C₂) * D) * q ^ M * r) * p ^ E_k :=
        mul_le_mul_of_nonneg_right h2_mul hp_ek.le
    _ = (2 * Real.exp ((C₁ / C₂) * D) * p ^ E_k) * q ^ M * r := by ring
    _ ≤ (Real.exp (1 + (C₁ / C₂) * (1 + B)) * q ^ E_k) * q ^ M * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_p (Real.rpow_nonneg hq.le _)) hr
    _ = Real.exp (1 + (C₁ / C₂) * (1 + B)) * (q ^ E_k * q ^ M) * r := by ring
    _ = Real.exp (1 + (C₁ / C₂) * (1 + B)) * q ^ (M + E_k) * r := by
        rw [← Real.rpow_add hq, add_comm E_k M]

/-- Single-time observability inequality on an arbitrary positive horizon $T' > 0$ (`Lemma 1.3`,
`\label{lem1}`, `\eqref{ob}`, lines 157–171 and 618–644): there exist constants $\mathcal{C} > 0$
and $\rho \in (0, 1)$ depending only on $\alpha$ and $\kappa$ such that for every $T' > 0$,
$u_0 \in L^2(0, 1)$, and classical solution $u$ of `\eqref{1.2}` on $[0, T']$,
$\|u(\cdot, T')\| \le \left(e^{\mathcal{C}(1 + 1/T')} \|u(\cdot, T')\|_{L^2(\omega)}\right)^\rho
\|u_0\|^{1 - \rho}$. -/
theorem single_time_observability_on_horizon {α κ β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁) :
    ∃ C > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (T' : ℝ), 0 < T' → ∀ (u₀ : L2Unit) (u : ℝ → ℝ → ℝ) (uL2 : ℝ → L2Unit),
        ContinuousOn uL2 (Icc 0 T') → uL2 0 = u₀ →
        (∀ t ∈ Ioc 0 T', (uL2 t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u t) →
        AntitoneOn (fun t ↦ ‖uL2 t‖) (Icc 0 T') →
        IsClassicalDegenerateRobinSol α β₀ β₁ T' u₀ u →
        ‖uL2 T'‖ ≤ (Real.exp (C * (1 + 1 / T')) * ‖restrictControl κ hH.1 (uL2 T')‖) ^ ρ *
          ‖u₀‖ ^ (1 - ρ) := by
  have hs : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨l, hl1, hMl_pos, hC₁_pos, hC₂_pos⟩ := exists_large_dyadic_param hα hH.1 hs
  set C₀ := carlemanCommConstant (1 / 2)
  set M_l := dyadicInterpExp C₀ l
  set C₁ := ((1 / 2 : ℝ) * (1 + M_l)) / (4 * (2 - α) ^ 2 * (1 + l))
  set C₂ := ((1 / 2 : ℝ) / (4 * (2 - α) ^ 2)) * (κ ^ (2 - α) - (1 + M_l) / (1 + l))
  set P_exp : ℝ := 1 + M_l + (1 + M_l) * (C₁ / C₂)
  have hP_gt1 : 1 < P_exp := by
    have : 0 < (1 + M_l) * (C₁ / C₂) := by positivity
    dsimp only [P_exp]; linarith
  set ρ : ℝ := 1 / P_exp
  have hρ_mem : ρ ∈ Ioo 0 1 :=
    ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr hP_gt1⟩
  have h1ρ : 1 - ρ = (M_l + (1 + M_l) * (C₁ / C₂)) / P_exp := by
    dsimp only [ρ, P_exp]
    field_simp [(show 1 + M_l + (1 + M_l) * (C₁ / C₂) ≠ 0 by linarith)]
    ring
  set C : ℝ := 4 * l * (1 + C₁ / C₂) * max C₁ 1
  have hC_pos : 0 < C := by
    have : 0 < max C₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  refine ⟨C, hC_pos, ρ, hρ_mem, fun T' hT' u₀ u uL2 _hcont hu0 hae hanti hsol ↦ ?_⟩
  by_cases huT_zero : uL2 T' = 0
  · rw [huT_zero, norm_zero]
    positivity
  have huT_pos : 0 < ‖uL2 T'‖ := norm_pos_iff.mpr huT_zero
  have huT_le_u0 : ‖uL2 T'‖ ≤ ‖u₀‖ := by
    rw [← hu0]; exact hanti ⟨le_rfl, hT'.le⟩ ⟨hT'.le, le_rfl⟩ hT'.le
  set T₀ := min T' 1
  have hT₀_pos : 0 < T₀ := lt_min hT' one_pos
  set B := (2 * l / T₀) * C₂
  have hB_pos : 0 < B := by positivity
  have hall_h : ∀ h > (0 : ℝ), ‖uL2 T'‖ ^ (1 + M_l) ≤
      Real.exp (C₁ / h) * ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T')‖ +
        Real.exp B * Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l) := by
    intro h hh
    by_cases h2lh : 2 * l * h < T₀
    · have hh_le1 : h ≤ 1 := by
        have hT₀_le1 : T₀ ≤ 1 := min_le_right T' 1
        nlinarith
      have h2lh_T' : 2 * l * h < T' := h2lh.trans_le (min_le_left T' 1)
      have hw := weighted_to_local_bound hα hH hs ⟨hh, hh_le1⟩ hl1 h2lh_T' hu0 hae hanti hsol
      dsimp only at hw
      have hexp_ge1 : 1 ≤ Real.exp B := Real.one_le_exp hB_pos.le
      have hterm2 : Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l) ≤
          Real.exp B * Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l) := by
        calc Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l)
            = 1 * (Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l)) := (one_mul _).symm
          _ ≤ Real.exp B * (Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l)) :=
              mul_le_mul_of_nonneg_right hexp_ge1 (by positivity)
          _ = Real.exp B * Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l) := by ring
      linarith
    · push Not at h2lh
      have hexp_ge1 : 1 ≤ Real.exp B * Real.exp (-C₂ / h) := by
        rw [← Real.exp_add, Real.one_le_exp_iff, neg_div]
        have hdiv : C₂ / h ≤ B := by
          dsimp only [B]
          rw [div_le_iff₀ hh]
          calc C₂ = (C₂ / T₀) * T₀ := (div_mul_cancel₀ _ hT₀_pos.ne').symm
            _ ≤ (C₂ / T₀) * (2 * l * h) := mul_le_mul_of_nonneg_left h2lh (by positivity)
            _ = (2 * l / T₀) * C₂ * h := by ring
        linarith
      have hpow_le : ‖uL2 T'‖ ^ (1 + M_l) ≤ ‖u₀‖ ^ (1 + M_l) :=
        Real.rpow_le_rpow (norm_nonneg _) huT_le_u0 (by linarith)
      have hterm1_nn : 0 ≤ Real.exp (C₁ / h) * ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T')‖ :=
        by positivity
      calc ‖uL2 T'‖ ^ (1 + M_l)
          ≤ 1 * ‖u₀‖ ^ (1 + M_l) := by linarith
        _ ≤ (Real.exp B * Real.exp (-C₂ / h)) * ‖u₀‖ ^ (1 + M_l) :=
            mul_le_mul_of_nonneg_right hexp_ge1 (by positivity)
        _ ≤ Real.exp (C₁ / h) * ‖u₀‖ ^ M_l * ‖restrictControl κ hH.1 (uL2 T')‖ +
              Real.exp B * Real.exp (-C₂ / h) * ‖u₀‖ ^ (1 + M_l) := by linarith
  have hopt := exp_optimize_rpow huT_pos huT_le_u0 (norm_nonneg _) hMl_pos hC₁_pos hC₂_pos hB_pos
    hall_h
  have hexp_C_le : Real.exp (1 + (C₁ / C₂) * (1 + B)) ≤ Real.exp (C * (1 + 1 / T')) := by
    refine Real.exp_le_exp.mpr ?_
    have h2l_T0 : 2 * l / T₀ ≤ 2 * l * (1 + 1 / T') := by
      dsimp only [T₀]
      rcases le_total T' 1 with hT1 | h1T
      · rw [min_eq_left hT1]
        have hpos1 : (0 : ℝ) < 2 * l := by positivity
        calc 2 * l / T' = 2 * l * (0 + 1 / T') := by ring
          _ ≤ 2 * l * (1 + 1 / T') := by gcongr; norm_num
      · rw [min_eq_right h1T, div_one]
        have hpos2 : (0 : ℝ) < 2 * l := by positivity
        have hpos3 : (0 : ℝ) ≤ 1 / T' := by positivity
        nlinarith
    have hC1_le : C₁ ≤ max C₁ 1 := le_max_left C₁ 1
    have h1_le : 1 ≤ max C₁ 1 := le_max_right C₁ 1
    have h2l_gt1 : 1 ≤ 2 * l * (1 + 1 / T') := by
      have : 1 ≤ 1 + 1 / T' := by linarith [show (0 : ℝ) ≤ 1 / T' by positivity]
      nlinarith
    have hR_ge1 : 1 ≤ 1 + C₁ / C₂ := by linarith [show 0 < C₁ / C₂ by positivity]
    have hprod1 : 1 + C₁ / C₂ ≤ (2 * l * (1 + 1 / T')) * (1 + C₁ / C₂) * max C₁ 1 := by
      have h1 : 1 + C₁ / C₂ ≤ (1 + C₁ / C₂) * max C₁ 1 := by nlinarith
      nlinarith [show 0 < (1 + C₁ / C₂) * max C₁ 1 by positivity]
    have hprod2 : C₁ * (2 * l * (1 + 1 / T')) ≤
        (2 * l * (1 + 1 / T')) * (1 + C₁ / C₂) * max C₁ 1 := by
      have h1 : C₁ * (2 * l * (1 + 1 / T')) ≤ max C₁ 1 * (2 * l * (1 + 1 / T')) := by
        nlinarith
      nlinarith [show 0 < max C₁ 1 * (2 * l * (1 + 1 / T')) by positivity]
    calc 1 + (C₁ / C₂) * (1 + B)
        = 1 + (C₁ / C₂) + C₁ * (2 * l / T₀) := by
          dsimp only [B]; field_simp [hC₂_pos.ne']; ring
      _ ≤ 1 + (C₁ / C₂) + C₁ * (2 * l * (1 + 1 / T')) := by
          nlinarith [h2l_T0, hC₁_pos]
      _ ≤ 2 * ((2 * l * (1 + 1 / T')) * (1 + C₁ / C₂) * max C₁ 1) := by linarith
      _ = C * (1 + 1 / T') := by dsimp only [C]; ring
  have hmain_pow : ‖uL2 T'‖ ^ P_exp ≤
      Real.exp (C * (1 + 1 / T')) * ‖u₀‖ ^ (M_l + (1 + M_l) * (C₁ / C₂)) *
        ‖restrictControl κ hH.1 (uL2 T')‖ :=
    hopt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp_C_le (Real.rpow_nonneg (norm_nonneg _) _))
      (norm_nonneg _))
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hmain_pow hρ_mem.1.le
  have hP_ne : P_exp ≠ 0 := by linarith
  rw [← Real.rpow_mul (norm_nonneg _),
    show P_exp * ρ = 1 by dsimp only [ρ]; field_simp [hP_ne],
    Real.rpow_one,
    Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.mul_rpow (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _),
    show (M_l + (1 + M_l) * (C₁ / C₂)) * ρ = 1 - ρ by rw [h1ρ]; dsimp only [ρ]; ring] at hraise
  calc ‖uL2 T'‖
      ≤ (Real.exp (C * (1 + 1 / T'))) ^ ρ * ‖u₀‖ ^ (1 - ρ) *
          ‖restrictControl κ hH.1 (uL2 T')‖ ^ ρ := hraise
    _ = ((Real.exp (C * (1 + 1 / T'))) ^ ρ * ‖restrictControl κ hH.1 (uL2 T')‖ ^ ρ) *
          ‖u₀‖ ^ (1 - ρ) := by ring
    _ = (Real.exp (C * (1 + 1 / T')) * ‖restrictControl κ hH.1 (uL2 T')‖) ^ ρ *
          ‖u₀‖ ^ (1 - ρ) := by
        rw [← Real.mul_rpow (Real.exp_nonneg _) (norm_nonneg _)]

/-- `Lemma 1.3` (`\label{lem1}`, `\eqref{ob}`, lines 157–171): single-time observability at $T$
with prefactor $e^{\mathcal{C}(1 + \frac{1}{T - \tau})}$ for $0 < \tau < T$. -/
theorem single_time_observability {α κ β₀ β₁ T τ : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁)
    (hτ : IsImpulseHorizon T τ) :
    ∃ C > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (u₀ : L2Unit) (u : ℝ → ℝ → ℝ) (uL2 : ℝ → L2Unit),
        ContinuousOn uL2 (Icc 0 T) → uL2 0 = u₀ →
        (∀ t ∈ Ioc 0 T, (uL2 t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u t) →
        AntitoneOn (fun t ↦ ‖uL2 t‖) (Icc 0 T) →
        IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u →
        ‖uL2 T‖ ≤ (Real.exp (C * (1 + 1 / (T - τ))) * ‖restrictControl κ hH.1 (uL2 T)‖) ^ ρ *
          ‖u₀‖ ^ (1 - ρ) := by
  obtain ⟨C, hC, ρ, hρ, hobs⟩ := single_time_observability_on_horizon hα hH
  refine ⟨C, hC, ρ, hρ, fun u₀ u uL2 hcont hu0 hae hanti hsol ↦ ?_⟩
  have h1 := hobs T hτ.pos u₀ u uL2 hcont hu0 hae hanti hsol
  have hdiv_le : 1 + 1 / T ≤ 1 + 1 / (T - τ) := by
    gcongr
    · exact hτ.sub_pos
    · linarith [hτ.1]
  have hexp_le : Real.exp (C * (1 + 1 / T)) ≤ Real.exp (C * (1 + 1 / (T - τ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiv_le hC.le)
  have hrpow_le : (Real.exp (C * (1 + 1 / T)) * ‖restrictControl κ hH.1 (uL2 T)‖) ^ ρ ≤
      (Real.exp (C * (1 + 1 / (T - τ))) * ‖restrictControl κ hH.1 (uL2 T)‖) ^ ρ :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) hρ.1.le
  exact h1.trans (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg (norm_nonneg _) _))

/-- Semigroup form of `Lemma 1.3` (`\label{lem1}`, `\eqref{ob}`): for the canonical degenerate
Robin contraction semigroup `degenerateRobinSemigroup hα hH.2.1 hH.2.2` and any positive horizon
$T' > 0$, every initial state $v_0 \in L^2(0, 1)$ satisfies
$\|e^{T'\mathcal{A}} v_0\| \le \left(e^{\mathcal{C}(1 + 1/T')}
\|e^{T'\mathcal{A}} v_0\|_{L^2(\omega)}\right)^\rho \|v_0\|^{1 - \rho}$. -/
theorem single_time_observability_semigroup {α κ β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁) :
    ∃ C > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ (T' : ℝ), 0 < T' → ∀ v₀ : L2Unit,
        ‖(degenerateRobinSemigroup hα hH.2.1 hH.2.2).realOperator T' v₀‖ ≤
          (Real.exp (C * (1 + 1 / T')) *
            ‖restrictControl κ hH.1
              ((degenerateRobinSemigroup hα hH.2.1 hH.2.2).realOperator T' v₀)‖) ^ ρ *
            ‖v₀‖ ^ (1 - ρ) := by
  obtain ⟨C, hC, ρ, hρ, hobs⟩ := single_time_observability_on_horizon hα hH
  refine ⟨C, hC, ρ, hρ, fun T' hT' v₀ ↦ ?_⟩
  set S := degenerateRobinSemigroup hα hH.2.1 hH.2.2
  let f : L2Unit → ℝ := fun v ↦ ‖S.realOperator T' v‖
  let g : L2Unit → ℝ := fun v ↦
    (Real.exp (C * (1 + 1 / T')) *
      ‖restrictControl κ hH.1 (S.realOperator T' v)‖) ^ ρ * ‖v‖ ^ (1 - ρ)
  have hf : Continuous f := (S.realOperator T').continuous.norm
  have hg : Continuous g := by
    have h1 : Continuous (fun v : L2Unit ↦
        Real.exp (C * (1 + 1 / T')) * ‖restrictControl κ hH.1 (S.realOperator T' v)‖) :=
      continuous_const.mul
        ((restrictControl κ hH.1).continuous.comp (S.realOperator T').continuous).norm
    exact (h1.rpow_const fun _ ↦ Or.inr hρ.1.le).mul
      (continuous_norm.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hρ.2.le))
  have hdense_le : ∀ u₀ ∈ ((degenerateRobinPMap α β₀ β₁ hα).domainPow 2 : Set L2Unit),
      f u₀ ≤ g u₀ := by
    intro u₀ hu₀
    have hclass := isClassicalDegenerateRobinSol_of_mem_domainPow_two hα hH.2.1 hH.2.2 hT' hu₀
    have hcont : ContinuousOn (fun t ↦ S.realOperator t u₀) (Icc 0 T') :=
      (S.toStronglyContinuousSemigroup.continuous_realOperator_apply u₀).continuousOn
    have hu0 : S.realOperator 0 u₀ = u₀ :=
      S.toStronglyContinuousSemigroup.realOperator_zero_apply u₀
    have hae : ∀ t ∈ Ioc 0 T',
        (S.realOperator t u₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          classicalOrbitRep hα hH.2.1 hH.2.2 hu₀ t :=
      fun t _ ↦ classicalOrbitRep_ae_eq hα hH.2.1 hH.2.2 hu₀ t
    have hanti : AntitoneOn (fun t ↦ ‖S.realOperator t u₀‖) (Icc 0 T') :=
      fun s hs t ht hst ↦ norm_semigroup_antitone S u₀ hs.1 ht.1 hst
    exact hobs T' hT' u₀ (classicalOrbitRep hα hH.2.1 hH.2.2 hu₀)
      (fun t ↦ S.realOperator t u₀) hcont hu0 hae hanti hclass
  have hcl : closure ((degenerateRobinPMap α β₀ β₁ hα).domainPow 2 : Set L2Unit) ⊆
      {v : L2Unit | f v ≤ g v} :=
    closure_minimal hdense_le (isClosed_le hf hg)
  rw [(degenerateRobinPMap_dense_domainPow hα hH.2.1 hH.2.2 2).closure_eq] at hcl
  exact hcl (Set.mem_univ v₀)

end Papers.arxiv_2505_03663
