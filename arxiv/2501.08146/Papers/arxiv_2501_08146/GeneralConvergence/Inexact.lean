module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_08146.Defs
public import Papers.arxiv_2501_08146.GeneralConvergence.Exact

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Inexact Multi-Step Proximal Point Convergence Over General Functions

Formalization of Section 5.4 ("Inexact proximal steps") of Yushen Huang and Yifan Sun,
*Proximal Flow Inspired Multi-Step Methods* (`arXiv:2501.08146v1`), on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `inexactKappa`, `inexactCoeffDelta`: effective inexactness amplification factor
  `\kappa = \gamma (1 + \beta L) / (1 - \gamma)` and repaired history-difference coefficient
  `\delta_{\mathrm{in}} = (1 + \kappa)^2 \delta(\xi)`.
* `inexactPPM_stronglyConvex_rate_at`, `inexactPPM_stronglyConvex_rate`,
  `inexactPPM_stronglyConvex_rate_lt`: repaired linear convergence rates and sharp contraction
  criterion for `\gamma`-contractive approximate multi-step PPM on strongly convex functions.
* `inexactPPM_weaklyConvex_stationarity`: repaired `O(\sqrt{1/k})` gradient-norm stationarity
  rate for `\gamma`-contractive approximate multi-step PPM on `L`-smooth weakly convex
  functions.
* `counterexample_inexact_stronglyConvex_bdf2`, `counterexample_inexact_weaklyConvex_tau1`:
  counterexamples to the un-weighted `\gamma` threshold in Theorem 5.7 and invalid `D_k`
  bound / missing smoothness assumption in Theorem 5.8.
* `vec2`, `logSqFun`, `logSqGrad`, `witness_bdf2_stronglyConvex_exact_and_inexact`,
  `witness_bdf2_nonconvex_log_exact_and_inexact`: intended-domain joint non-vacuity witnesses
  for BDF2 exact and inexact multi-step PPM on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Anchored to `theoretical.tex` (`arXiv:2501.08146v1`, lines
409--628):
* Theorem 5.7 (`\label{th:approx-strongly-convex}`, lines 425--450):
  `inexactPPM_stronglyConvex_rate_at`, `inexactPPM_stronglyConvex_rate`,
  `inexactPPM_stronglyConvex_rate_lt`.
* Theorem 5.8 (`\label{th:Nonconvex_approx_conv}`, lines 492--623): `inexactKappa`,
  `inexactCoeffDelta`, `inexactPPM_weaklyConvex_stationarity`.

## Formalization Notes

* Theorem 5.7 (`th:approx-strongly-convex`, lines 425--439): omits `\eta = \sum_i |\xi_i|` on
  the `\gamma` term in both the rate `\gamma + (1 + \gamma) \eta / (1 + \beta \mu)` and the
  convergence threshold `\gamma < (\beta \mu - \eta + 1) / (\beta \mu + \eta + 1)`, and writes
  ceiling `\lceil (k+1)/\tau \rceil` instead of floor `\lfloor k/\tau \rfloor` (witnessed by
  `counterexample_inexact_stronglyConvex_bdf2`).
* Theorem 5.8 (`th:Nonconvex_approx_conv`, lines 492--623): omits global `L`-smoothness of `F`,
  mixes `\mu` and `L` in `\delta = (1 + \gamma^2 (1 + \beta \mu)^2) \delta_*`, claims the
  invalid inequality `\|D_k\| \le \gamma (1 + \beta L) \|C_k\|` (false even for `\tau = 1`,
  `F(x) = \frac{1}{2}\|x\|^2`), and indexes the minimum over `0 \le s \le k` (witnessed by
  `counterexample_inexact_weaklyConvex_tau1` and
  `counterexample_weaklyConvex_min_window_zero`).
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace Gradient NNReal

namespace Papers.arxiv_2501_08146

/-! ### Inexact Multi-Step Amplification Parameters and Convergence Theorems -/

section InexactConvergence

/-- Effective inexactness amplification factor `κ = γ (1 + β L) / (1 - γ)`. -/
noncomputable def inexactKappa (γ β L : ℝ) : ℝ := γ * (1 + β * L) / (1 - γ)

/-- Definitional unfolding of `inexactKappa`. -/
theorem inexactKappa_def (γ β L : ℝ) : inexactKappa γ β L = γ * (1 + β * L) / (1 - γ) := by rfl

/-- Repaired history coefficient `δ_{\mathrm{in}} = (1 + κ)^2 δ(ξ)`. -/
noncomputable def inexactCoeffDelta {τ : ℕ} (ξ : Fin τ → ℝ) (γ β L : ℝ) : ℝ :=
  (1 + inexactKappa γ β L) ^ 2 * weakConvexCoeffDelta ξ

/-- Definitional unfolding of `inexactCoeffDelta`. -/
theorem inexactCoeffDelta_def {τ : ℕ} (ξ : Fin τ → ℝ) (γ β L : ℝ) :
    inexactCoeffDelta ξ γ β L = (1 + inexactKappa γ β L) ^ 2 * weakConvexCoeffDelta ξ := by rfl

/-- Repaired linear convergence rate toward a given global minimizer `x_star` for
`γ`-contractive inexact multi-step PPM on a `μ`-strongly convex function (`μ > 0`, `∑ ξ_i = 1`,
`0 ≤ γ`, floor `⌊k / τ⌋`). -/
theorem inexactPPM_stronglyConvex_rate_at {n τ : ℕ} (hτ : 1 ≤ τ)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β γ : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ F) (hβ : 0 < β)
    {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1) (hγ₀ : 0 ≤ γ)
    (hr : γ * (∑ i : Fin τ, |ξ i|) + (1 + γ) * (∑ i : Fin τ, |ξ i|) / (1 + β * μ) ≤ 1)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsInexactMultiStepPPM F β γ ξ x)
    {x_star : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn F Set.univ x_star) :
    ∀ k : ℕ, ‖x k - x_star‖ ≤
      (γ * (∑ i : Fin τ, |ξ i|) + (1 + γ) * (∑ i : Fin τ, |ξ i|) / (1 + β * μ)) ^ (k / τ) *
        Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun j : Fin τ ↦ ‖x j - x_star‖) := by
  set c : ℝ := γ + (1 + γ) / (1 + β * μ); have hc : 0 ≤ c := by positivity
  have hc_mul : c * ∑ i : Fin τ, |ξ i| =
      γ * (∑ i : Fin τ, |ξ i|) + (1 + γ) * (∑ i : Fin τ, |ξ i|) / (1 + β * μ) := by
    simp only [c]; ring
  have hx' := (isInexactMultiStepPPM_iff F β γ ξ x).1 hx
  have hrec : ∀ m : ℕ, τ ≤ m →
      ‖x m - x_star‖ ≤ c * ∑ i : Fin τ, |ξ i| * ‖x (m - τ + i.1) - x_star‖ := fun m hm ↦ by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel (le_trans hτ hm)).symm⟩
    set x_ex := proxOp F β (multistepMix ξ x k)
    have htri2 : ‖multistepMix ξ x k - x_ex‖ ≤ ‖multistepMix ξ x k - x_star‖ + ‖x_ex - x_star‖ := by
      rw [norm_sub_rev x_ex x_star]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hstep2 : ‖x (k + 1) - x_star‖ ≤ c * ‖multistepMix ξ x k - x_star‖ := by
      have hcontr := norm_proxOp_sub_min_le_of_strongConvexOn hμ hF hβ hmin (multistepMix ξ x k)
      have h1 := mul_le_mul_of_nonneg_left hcontr (by linarith : 0 ≤ 1 + γ)
      nlinarith [norm_sub_le_norm_sub_add_norm_sub (x (k + 1)) x_ex x_star,
        isApproxProxContractive_iff.1 (hx' k (by omega)), mul_le_mul_of_nonneg_left htri2 hγ₀,
        show c * ‖multistepMix ξ x k - x_star‖ = γ * ‖multistepMix ξ x k - x_star‖ +
          (1 + γ) * ((1 / (1 + β * μ)) * ‖multistepMix ξ x k - x_star‖) by simp only [c]; ring]
    exact hstep2.trans (mul_le_mul_of_nonneg_left (norm_multistepMix_sub_le hξ_sum x x_star k) hc)
  have hbound := sublinear_seq_bound_of_weights hτ hc (fun i ↦ |ξ i|)
    (fun k ↦ norm_nonneg (x k - x_star)) (by simpa [abs_abs, hc_mul] using hr) hrec
  simpa [abs_abs, hc_mul] using hbound

/-- Repaired linear convergence rate and global minimizer existence/uniqueness for
`γ`-contractive inexact multi-step PPM on strongly convex functions. -/
theorem inexactPPM_stronglyConvex_rate {n τ : ℕ} (hτ : 1 ≤ τ)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β γ : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ F) (hβ : 0 < β)
    {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1) (hγ₀ : 0 ≤ γ)
    (hr : γ * (∑ i : Fin τ, |ξ i|) + (1 + γ) * (∑ i : Fin τ, |ξ i|) / (1 + β * μ) ≤ 1)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsInexactMultiStepPPM F β γ ξ x) :
    ∃! x_star : EuclideanSpace ℝ (Fin n), IsMinOn F Set.univ x_star ∧
      ∀ k : ℕ, ‖x k - x_star‖ ≤
        (γ * (∑ i : Fin τ, |ξ i|) + (1 + γ) * (∑ i : Fin τ, |ξ i|) / (1 + β * μ)) ^ (k / τ) *
          Finset.univ.sup' ⟨⟨0, hτ⟩, Finset.mem_univ _⟩ (fun j : Fin τ ↦ ‖x j - x_star‖) := by
  obtain ⟨x_star, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hF
  exact ⟨x_star, ⟨hmin, inexactPPM_stronglyConvex_rate_at hτ hμ hF hβ hξ_sum hγ₀ hr hx hmin⟩,
    fun y ⟨hy, _⟩ ↦ huniq y hy⟩

/-- Sharp convergence criterion `γ < (1 + β μ - η) / (η (2 + β μ))` ensuring `x k → x_star`. -/
theorem inexactPPM_stronglyConvex_rate_lt {n τ : ℕ} (hτ : 1 ≤ τ)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β γ : ℝ} (hμ : 0 < μ)
    (hF : StrongConvexOn Set.univ μ F) (hβ : 0 < β)
    {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1) (hγ₀ : 0 ≤ γ)
    (hγ_lt : γ < (1 + β * μ - ∑ i : Fin τ, |ξ i|) / ((∑ i : Fin τ, |ξ i|) * (2 + β * μ)))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsInexactMultiStepPPM F β γ ξ x) :
    ∃! x_star : EuclideanSpace ℝ (Fin n), IsMinOn F Set.univ x_star ∧
      Tendsto x atTop (𝓝 x_star) := by
  set η : ℝ := ∑ i : Fin τ, |ξ i|
  have hη_ge1 : 1 ≤ η := by
    rw [← hξ_sum]; exact (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
  have hlt1 : γ * η + (1 + γ) * η / (1 + β * μ) < 1 := by
    have hmul := (lt_div_iff₀ (mul_pos (by linarith) (by positivity))).1 hγ_lt
    have hpos : 1 + β * μ ≠ 0 := by positivity
    rw [← sub_pos, show 1 - (γ * η + (1 + γ) * η / (1 + β * μ)) =
      (1 + β * μ - η - γ * (η * (2 + β * μ))) / (1 + β * μ) by field_simp; ring]
    exact div_pos (by linarith) (by positivity)
  obtain ⟨x_star, hmin, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn hμ hF
  refine ⟨x_star, ⟨hmin, ?_⟩, fun y hy ↦ huniq y hy.1⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (inexactPPM_stronglyConvex_rate_at hτ hμ hF hβ hξ_sum hγ₀ hlt1.le hx hmin) ?_
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).comp
    (Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b * τ, fun k hk ↦
      (Nat.le_div_iff_mul_le hτ).2 hk⟩)).mul_const _

private lemma inexact_quad_sq_bound {E : Type*} [NormedAddCommGroup E]
    {A C D d : E} {κ : ℝ} (hA : A = -C - D) (hD : ‖D‖ ≤ κ * (‖C‖ + ‖d‖)) :
    ‖A‖ ^ 2 ≤ 2 * (1 + κ) ^ 2 * ‖C‖ ^ 2 + 2 * κ ^ 2 * ‖d‖ ^ 2 := by
  have hAn : ‖A‖ ≤ (1 + κ) * ‖C‖ + κ * ‖d‖ := by
    rw [hA, show -C - D = -(C + D) by abel, norm_neg]
    linarith [norm_add_le C D]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hAn 2, sq_nonneg ((1 + κ) * ‖C‖ - κ * ‖d‖)]

/-- Repaired gradient-norm stationarity rate for `γ`-contractive inexact multi-step PPM on an
`L`-smooth `μ`-weakly convex function (`IsWeaklyConvex (-μ) F`, `0 ≤ γ < 1`,
`2 κ^2 + 2 δ_in ≤ 1 + β μ`). -/
theorem inexactPPM_weaklyConvex_stationarity {n τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} {μ β γ L F_star : ℝ}
    (hF : NonsmoothOptimization.IsWeaklyConvex (-μ) F)
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgrad : ∀ z, HasGradientAt F (gradF z) z)
    (hL₀ : 0 ≤ L) (hL : ∀ z w, ‖gradF z - gradF w‖ ≤ L * ‖z - w‖) (hF_lb : ∀ z, F_star ≤ F z)
    {ξ : Fin τ → ℝ} (hξ_sum : ∑ i, ξ i = 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ_pos : 0 < β) (hβμ_pos : 0 < 1 + β * μ)
    (hstep : 2 * inexactKappa γ β L ^ 2 + 2 * inexactCoeffDelta ξ γ β L ≤ 1 + β * μ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : IsInexactMultiStepPPM F β γ ξ x) :
    ∃ s ∈ Finset.Icc 1 k, ‖gradF (x (τ + s))‖ ≤ Real.sqrt (2 * (F (x τ) - F_star) / (k * β) +
      2 * inexactCoeffDelta ξ γ β L * (∑ r : Fin τ, ‖x (r.1 + 1) - x r.1‖ ^ 2) / (k * β ^ 2)) := by
  have hρβ : 0 < 1 - (-μ) * β := by linarith
  have hβne : β ≠ 0 := hβ_pos.ne'; set κ : ℝ := inexactKappa γ β L
  have hx' := (isInexactMultiStepPPM_iff F β γ ξ x).1 hx
  have hstep_j : ∀ p : ℕ, F (x (τ + p)) - F (x (τ + p + 1)) ≥
      (β / 2) * ‖gradF (x (τ + p + 1))‖ ^ 2 +
        ((1 - 2 * κ ^ 2) / (2 * β) + μ / 2) * ‖x (τ + p + 1) - x (τ + p)‖ ^ 2 -
        ((1 + κ) ^ 2 / β) * ‖multistepMix ξ x (τ + p) - x (τ + p)‖ ^ 2 := fun p ↦ by
    set x_cur := x (τ + p); set x_nxt := x (τ + p + 1)
    set x_mix := multistepMix ξ x (τ + p); set x_ex := proxOp F β x_mix
    have hsub := subgradient_le_of_hasGradientAt_isWeaklyConvex hF hgrad x_nxt x_cur
    have hns := norm_sub_sq_real (β • gradF x_nxt) (x_cur - x_nxt)
    have hcomp : ⟪gradF x_nxt, x_cur - x_nxt⟫ = (1 / (2 * β)) * (β ^ 2 * ‖gradF x_nxt‖ ^ 2 +
        ‖x_nxt - x_cur‖ ^ 2 - ‖x_cur - x_nxt - β • gradF x_nxt‖ ^ 2) := by
      rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hβ_pos.le, mul_pow,
        norm_sub_rev x_cur x_nxt] at hns
      rw [show x_cur - x_nxt - β • gradF x_nxt = -(β • gradF x_nxt - (x_cur - x_nxt)) by abel,
        norm_neg]; field_simp at hns ⊢; linarith
    have hopt := proxOp_eq_sub_smul_grad hF hβ_pos hρβ hgrad x_mix
    set A := x_cur - x_nxt - β • gradF x_nxt; set C := x_mix - x_cur
    set D := (x_nxt - x_ex) + β • (gradF x_nxt - gradF x_ex)
    have hA_eq : A = -C - D := by
      rw [show C = x_mix - x_cur from rfl, show x_mix = proxOp F β x_mix +
        β • gradF (proxOp F β x_mix) by nth_rw 1 [hopt]; abel]
      simp only [A, D, x_ex]; module
    have hD_le1 : ‖D‖ ≤ (1 + β * L) * ‖x_nxt - x_ex‖ := by
      have h1 := (norm_add_le (x_nxt - x_ex) (β • (gradF x_nxt - gradF x_ex))).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg hβ_pos.le])
      nlinarith [mul_le_mul_of_nonneg_left (hL x_nxt x_ex) hβ_pos.le]
    have hx_ex_le : ‖x_nxt - x_ex‖ ≤ (γ / (1 - γ)) * (‖C‖ + ‖x_nxt - x_cur‖) := by
      have hgam : ‖x_nxt - x_ex‖ ≤ γ * ‖x_mix - x_ex‖ :=
        isApproxProxContractive_iff.1 (hx' (τ + p) (by omega))
      have htri2 : ‖x_mix - x_nxt‖ ≤ ‖C‖ + ‖x_nxt - x_cur‖ := by
        rw [show x_mix - x_nxt = C - (x_nxt - x_cur) by simp only [C]; abel]; exact norm_sub_le _ _
      rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hγ₁)]
      nlinarith [hgam, mul_le_mul_of_nonneg_left
        (norm_sub_le_norm_sub_add_norm_sub x_mix x_nxt x_ex) hγ₀,
        mul_le_mul_of_nonneg_left htri2 hγ₀]
    have hdiv_A := mul_le_mul_of_nonneg_left (inexact_quad_sq_bound (κ := κ) (d := x_nxt - x_cur)
      hA_eq (hD_le1.trans
      ((mul_le_mul_of_nonneg_left hx_ex_le (by positivity)).trans_eq
        (by simp only [κ, inexactKappa_def]; ring)))) (by positivity : 0 ≤ 1 / (2 * β))
    rw [hcomp, show (1 / (2 * β)) * (β ^ 2 * ‖gradF x_nxt‖ ^ 2 + ‖x_nxt - x_cur‖ ^ 2 - ‖A‖ ^ 2) =
      (β / 2) * ‖gradF x_nxt‖ ^ 2 + (1 / (2 * β)) * ‖x_nxt - x_cur‖ ^ 2 -
        (1 / (2 * β)) * ‖A‖ ^ 2 by field_simp, norm_sub_rev x_cur x_nxt] at hsub
    rw [show (1 / (2 * β)) * (2 * (1 + κ) ^ 2 * ‖C‖ ^ 2 + 2 * κ ^ 2 * ‖x_nxt - x_cur‖ ^ 2) =
      ((1 + κ) ^ 2 / β) * ‖C‖ ^ 2 + (κ ^ 2 / β) * ‖x_nxt - x_cur‖ ^ 2 by field_simp] at hdiv_A
    linarith [show (1 / (2 * β)) * ‖x_nxt - x_cur‖ ^ 2 - (-μ / 2) * ‖x_nxt - x_cur‖ ^ 2 -
      (κ ^ 2 / β) * ‖x_nxt - x_cur‖ ^ 2 =
      ((1 - 2 * κ ^ 2) / (2 * β) + μ / 2) * ‖x_nxt - x_cur‖ ^ 2 by field_simp; ring]
  have hcoef : ((1 + κ) ^ 2 / β) * weakConvexCoeffDelta ξ ≤ (1 - 2 * κ ^ 2) / (2 * β) + μ / 2 := by
    rw [← sub_nonneg, show (1 - 2 * κ ^ 2) / (2 * β) + μ / 2 -
      ((1 + κ) ^ 2 / β) * weakConvexCoeffDelta ξ =
      (1 + β * μ - (2 * κ ^ 2 + 2 * inexactCoeffDelta ξ γ β L)) / (2 * β) by
        simp only [inexactCoeffDelta_def, κ]; field_simp; ring]
    exact div_nonneg (sub_nonneg.2 hstep) (by positivity)
  obtain ⟨p₀, hp₀, hp₀_le⟩ := stationarity_avg_bound_of_descent hτ hk hF_lb hβ_pos hξ_sum
    (fun m ↦ norm_nonneg (gradF (x m))) (by positivity) hcoef hstep_j
  rw [show 2 * (((1 + κ) ^ 2 / β) * β) * weakConvexCoeffDelta ξ = 2 * inexactCoeffDelta ξ γ β L by
    simp only [inexactCoeffDelta_def, κ]; field_simp] at hp₀_le
  exact ⟨p₀ + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simpa [Nat.add_assoc] using hp₀_le⟩

end InexactConvergence

/-! ### Source-Preprint Inexact Counterexamples on `EuclideanSpace ℝ (Fin 1)` -/

section InexactCounterexamples

private noncomputable def twoStepPair {E : Type*} (a b : E) (s : ℕ → E → E → E) : ℕ → E × E
  | 0 => (a, b)
  | m + 1 => let p := twoStepPair a b s m; (p.2, s m p.1 p.2)

private noncomputable def twoStepSeq {E : Type*} (a b : E) (s : ℕ → E → E → E) (k : ℕ) : E :=
  (twoStepPair a b s k).1

private lemma twoStepSeq_zero {E : Type*} (a b : E) (s : ℕ → E → E → E) :
    twoStepSeq a b s 0 = a := by rfl

private lemma twoStepSeq_one {E : Type*} (a b : E) (s : ℕ → E → E → E) :
    twoStepSeq a b s 1 = b := by rfl

private lemma twoStepSeq_add_two {E : Type*} (a b : E) (s : ℕ → E → E → E) (m : ℕ) :
    twoStepSeq a b s (m + 2) = s m (twoStepSeq a b s m) (twoStepSeq a b s (m + 1)) := by rfl

/-- Counterexample showing that omitting the `η = ∑ |ξ_i|` weight factor on `γ` leads to
exponential divergence under BDF2 weights `![-1/3, 4/3]` even when `γ < (β μ - η + 1) /
(β μ + η + 1)`, and showing that `⌈(k+1)/τ⌉` fails for inexact steps. -/
theorem counterexample_inexact_stronglyConvex_bdf2 :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let ξ : Fin 2 → ℝ := ![-1 / 3, 4 / 3]
    ((9 / 10 : ℝ) < (100 * 1 - (∑ i : Fin 2, |ξ i|) + 1) /
        (100 * 1 + (∑ i : Fin 2, |ξ i|) + 1) ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 1),
        x 0 = vec1 1 ∧ x 1 = vec1 (-6 / 5) ∧
        IsInexactMultiStepPPM F 100 (9 / 10) ξ x ∧ ∀ k : ℕ, (6 / 5 : ℝ) ^ k ≤ ‖x k‖) ∧
    (∃ y : ℕ → EuclideanSpace ℝ (Fin 1),
      y 0 = vec1 (-1) ∧ y 1 = vec1 1 ∧ IsInexactMultiStepPPM F 100 (3 / 5) ξ y ∧
      (3 / 5 + (1 + 3 / 5) * (∑ i : Fin 2, |ξ i|) / (1 + 100 * 1)) ^ 1 *
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j : Fin 2 ↦ ‖y j‖) < ‖y 2‖) := by
  intro F ξ
  have hsum_abs : ∑ i : Fin 2, |ξ i| = 5 / 3 := by simp [ξ, Fin.sum_univ_two]; norm_num
  refine ⟨⟨by rw [hsum_abs]; norm_num, ?_⟩, ?_⟩
  · let c : ℕ → ℝ := twoStepSeq 1 (6 / 5) fun _ a b ↦ (89 / 101 : ℝ) * ((1 / 3) * a + (4 / 3) * b)
    let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ vec1 ((-1 : ℝ) ^ k * c k)
    have hc_growth : ∀ k : ℕ, (6 / 5 : ℝ) ^ k ≤ c k := fun k ↦ by
      induction k using Nat.twoStepInduction with
      | zero => exact le_rfl | one => simp [c, twoStepSeq_one]
      | more k ih0 ih1 =>
        rw [show c (k + 2) = (89 / 101 : ℝ) * ((1 / 3) * c k + (4 / 3) * c (k + 1)) from rfl,
          show (6 / 5 : ℝ) ^ (k + 2) = (36 / 25) * (6 / 5) ^ k by ring]
        rw [show (6 / 5 : ℝ) ^ (k + 1) = (6 / 5) * (6 / 5) ^ k by ring] at ih1
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) k]
    have hinex : IsInexactMultiStepPPM F 100 (9 / 10) ξ x := by
      rw [isInexactMultiStepPPM_iff]; intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      rw [isApproxProxContractive_iff, show m + 1 + 1 = m + 2 by omega, multistepMix_two,
        show ξ 0 • x m + ξ 1 • x (m + 1) = vec1 ((-1 : ℝ) ^ (m + 1) * ((1 / 3) * c m +
          (4 / 3) * c (m + 1))) by
          simp only [ξ, x, vec1_smul, vec1_add]; congr 1; norm_num [pow_succ]; ring,
        proxOp_half_norm_sq (by norm_num), vec1_smul, show x (m + 2) - vec1
        ((1 / (1 + 100 : ℝ)) * ((-1 : ℝ) ^ (m + 1) * ((1 / 3) * c m + (4 / 3) * c (m + 1)))) =
        vec1 (-(90 / 101 : ℝ) * ((-1 : ℝ) ^ (m + 1) * ((1 / 3) * c m + (4 / 3) * c (m + 1)))) by
          simp only [x, show c (m + 2) = (89 / 101 : ℝ) * ((1 / 3) * c m + (4 / 3) * c (m + 1))
            from rfl, vec1_sub]; congr 1; ring,
        show vec1 ((-1 : ℝ) ^ (m + 1) * ((1 / 3) * c m + (4 / 3) * c (m + 1))) - vec1
          ((1 / (1 + 100 : ℝ)) * ((-1 : ℝ) ^ (m + 1) * ((1 / 3) * c m + (4 / 3) * c (m + 1)))) =
          vec1 ((100 / 101 : ℝ) * ((-1 : ℝ) ^ (m + 1) * ((1 / 3) * c m + (4 / 3) * c (m + 1)))) by
            rw [vec1_sub]; congr 1; ring,
        norm_vec1, norm_vec1, abs_mul, abs_mul,
        show |-(90 / 101 : ℝ)| = (9 / 10) * |(100 / 101 : ℝ)| by norm_num, mul_assoc]
      simp only [abs_mul]; exact le_rfl
    refine ⟨x, by simp [x, c, twoStepSeq_zero],
      by simp [x, c, twoStepSeq_one]; congr 1; norm_num, hinex, fun k ↦ ?_⟩
    simp only [x, norm_vec1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (le_trans (by positivity) (hc_growth k)), hc_growth k]
  · let w := twoStepSeq (vec1 (-1)) (vec1 1) fun m a b ↦
      if m = 0 then vec1 (305 / 303) else proxOp F 100 (ξ 0 • a + ξ 1 • b)
    have hinex_w : IsInexactMultiStepPPM F 100 (3 / 5) ξ w := by
      rw [isInexactMultiStepPPM_iff]; intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      rw [isApproxProxContractive_iff, show m + 1 + 1 = m + 2 by omega, multistepMix_two]
      dsimp only [w]; rw [twoStepSeq_add_two]; cases m with
      | zero =>
        change ‖vec1 (305 / 303) - proxOp F 100 (ξ 0 • vec1 (-1) + ξ 1 • vec1 1)‖ ≤ 3 / 5 *
          ‖ξ 0 • vec1 (-1) + ξ 1 • vec1 1 - proxOp F 100 (ξ 0 • vec1 (-1) + ξ 1 • vec1 1)‖
        rw [show ξ 0 • vec1 (-1) + ξ 1 • vec1 1 = vec1 (5 / 3) by
          simp only [ξ, vec1_smul, vec1_add]; congr 1; norm_num,
          proxOp_half_norm_sq (by norm_num : (0 : ℝ) < 100), vec1_smul, vec1_sub, vec1_sub,
          norm_vec1, norm_vec1]; norm_num
      | succ _ => simp
    refine ⟨w, rfl, rfl, hinex_w, ?_⟩
    rw [hsum_abs, sup'_fin2]; dsimp only [w]
    simp only [twoStepSeq_add_two, Fin.isValue, Fin.val_zero, Fin.val_one, twoStepSeq_zero,
      twoStepSeq_one, ↓reduceIte, norm_vec1]; norm_num

/-- Counterexample showing that omitting `L`-smoothness and the amplification factor
`κ = γ (1 + β L) / (1 - γ)` (using `δ = 0` for `τ = 1`) fails for `L = 1`, `μ = -1/1000`,
`β = 100`, and `γ = 99 / 100` on `F(z) = (1 / 2) * ‖z‖ ^ 2`. -/
theorem counterexample_inexact_weaklyConvex_tau1 :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let ξ : Fin 1 → ℝ := ![1]
    NonsmoothOptimization.IsWeaklyConvex (-(-1 / 1000 : ℝ)) F ∧
    (∀ z, HasGradientAt F (gradF z) z) ∧ (∀ z w, ‖gradF z - gradF w‖ ≤ 1 * ‖z - w‖) ∧
    (∀ z, (0 : ℝ) ≤ F z) ∧ (100 : ℝ) ≤ (2 - 0) / -(-1 / 1000 : ℝ) ∧
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 1),
      x 0 = vec1 101 ∧ x 1 = vec1 1 ∧ IsInexactMultiStepPPM F 100 (99 / 100) ξ x ∧
      Real.sqrt (2 * (F (x 1) - 0) / (1 * 100) +
        weakConvexCoeffDelta ξ * (∑ r : Fin 1, ‖x (r.1 + 1) - x r.1‖ ^ 2) / (1 * 100 ^ 2)) <
        ‖gradF (x 2)‖ := by
  intro F gradF ξ
  have hwc : NonsmoothOptimization.IsWeaklyConvex (-(-1 / 1000 : ℝ)) F :=
    (isWeaklyConvex_neg_of_strongConvexOn (strongConvexOn_half_norm_sq 1)).mono (by norm_num)
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ match k with
    | 0 => vec1 101 | 1 => vec1 1 | 2 => vec1 (100 / 101) | _ => vec1 0
  have hpx : ∀ t : ℝ, proxOp F 100 (vec1 t) = vec1 (t / 101) := fun t ↦ by
    change proxOp (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) 100 (vec1 t) = _
    rw [proxOp_half_norm_sq (by norm_num : (0 : ℝ) < 100), vec1_smul]; congr 1; ring
  refine ⟨hwc, fun z ↦ hasGradientAt_half_norm_sq z, fun z w ↦ by simp [gradF],
    fun z ↦ by positivity, by norm_num, x, rfl, rfl, ?_, ?_⟩
  · rw [isInexactMultiStepPPM_iff]; intro k _
    rw [isApproxProxContractive_iff, multistepMix_one]; rcases k with _ | _ | _ | _
    · change ‖vec1 1 - proxOp F 100 (vec1 101)‖ ≤
        99 / 100 * ‖vec1 101 - proxOp F 100 (vec1 101)‖
      rw [hpx, vec1_sub, vec1_sub, norm_vec1, norm_vec1]; norm_num
    · change ‖vec1 (100 / 101) - proxOp F 100 (vec1 1)‖ ≤
        99 / 100 * ‖vec1 1 - proxOp F 100 (vec1 1)‖
      rw [hpx, vec1_sub, vec1_sub, norm_vec1, norm_vec1]; norm_num
    · change ‖vec1 0 - proxOp F 100 (vec1 (100 / 101))‖ ≤
        99 / 100 * ‖vec1 (100 / 101) - proxOp F 100 (vec1 (100 / 101))‖
      rw [hpx, vec1_sub, vec1_sub, norm_vec1, norm_vec1]; norm_num
    · change ‖vec1 0 - proxOp F 100 (vec1 0)‖ ≤ 99 / 100 * ‖vec1 0 - proxOp F 100 (vec1 0)‖
      rw [hpx, vec1_sub, norm_vec1]; norm_num
  · rw [weakConvexCoeffDelta_one, zero_mul, zero_div, add_zero,
      show F (x 1) = 1 / 2 by change (1 / 2 : ℝ) * ‖vec1 1‖ ^ 2 = 1 / 2; rw [norm_vec1]; norm_num,
      show ‖gradF (x 2)‖ = 100 / 101 by
        change ‖vec1 (100 / 101)‖ = 100 / 101; rw [norm_vec1]; norm_num,
      show Real.sqrt (2 * (1 / 2 - 0) / (1 * 100)) = 1 / 10 by
        rw [show (2 : ℝ) * (1 / 2 - 0) / (1 * 100) = (1 / 10 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    norm_num

end InexactCounterexamples

/-! ### Intended-Domain Joint Non-Vacuity Witnesses (BDF2 on `EuclideanSpace ℝ (Fin 2)`) -/

section NonVacuityWitnesses

/-- Standard 2-dimensional Euclidean point `(a, b) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

/-- Zero-coordinate evaluation of `vec2`. -/
@[simp, grind =] theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := by rfl

/-- First-coordinate evaluation of `vec2`. -/
@[simp, grind =] theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := by rfl

private lemma norm_sq_vec2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]

/-- Smooth nonconvex `(-1/4)`-weakly convex separable log-quadratic objective on `ℝ²`:
`F(x) = \log(1 + x_0^2) + \log(1 + x_1^2)`. -/
noncomputable def logSqFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (1 + x 0 ^ 2) + Real.log (1 + x 1 ^ 2)

/-- Definitional unfolding of `logSqFun`. -/
theorem logSqFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    logSqFun x = Real.log (1 + x 0 ^ 2) + Real.log (1 + x 1 ^ 2) := by rfl

/-- Exact gradient of `logSqFun`. -/
noncomputable def logSqGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 * x 0 / (1 + x 0 ^ 2)) (2 * x 1 / (1 + x 1 ^ 2))

/-- Definitional unfolding of `logSqGrad`. -/
theorem logSqGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    logSqGrad x = vec2 (2 * x 0 / (1 + x 0 ^ 2)) (2 * x 1 / (1 + x 1 ^ 2)) := by rfl

private lemma hasDerivAt_log_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2)) (2 * t / (1 + t ^ 2)) t := by
  simpa [mul_div_assoc] using ((hasDerivAt_pow 2 t).const_add 1).log (by positivity)

private lemma hasDerivAt_log_one_add_sq_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2)) (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) t := by
  convert (by simpa using (hasDerivAt_id t).const_mul 2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t).div
    (by simpa using (hasDerivAt_pow 2 t).const_add 1 :
      HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t) (by positivity) using 1; ring

private lemma hasGradientAt_logSqFun (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt logSqFun (logSqGrad x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show logSqFun = fun z ↦
    Real.log (1 + z 0 ^ 2) + Real.log (1 + z 1 ^ 2) from funext logSqFun_def]
  refine (((hasDerivAt_log_one_add_sq (x 0)).hasFDerivAt.comp x
    (by simpa [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two] using
      (innerSL ℝ (vec2 1 0)).hasFDerivAt (x := x))).add
    ((hasDerivAt_log_one_add_sq (x 1)).hasFDerivAt.comp x
      (by simpa [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two] using
        (innerSL ℝ (vec2 0 1)).hasFDerivAt (x := x)))).congr_fderiv ?_
  ext d; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, logSqGrad_def]

private lemma lipschitz_logSqGrad (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖logSqGrad x - logSqGrad y‖ ≤ 2 * ‖x - y‖ := by
  let g1 : ℝ → ℝ := fun t ↦ 2 * t / (1 + t ^ 2)
  have h1d : ∀ a b : ℝ, |g1 a - g1 b| ≤ 2 * |a - b| := fun a b ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g1)
      (f' := fun t ↦ 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
      (fun t _ ↦ (hasDerivAt_log_one_add_sq_deriv t).hasDerivWithinAt) (fun t _ ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2),
          div_le_iff₀ (by positivity), abs_le]
        constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)])
      convex_univ (mem_univ b) (mem_univ a)
  have hsq_bd : ∀ a b : ℝ, (g1 a - g1 b) ^ 2 ≤ 4 * (a - b) ^ 2 := fun a b ↦ by
    have h := pow_le_pow_left₀ (abs_nonneg (g1 a - g1 b)) (h1d a b) 2
    rw [sq_abs, mul_pow, sq_abs] at h; linarith
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_sq_vec2, mul_pow, norm_sq_vec2]
  simp only [PiLp.sub_apply, logSqGrad_def, vec2_zero, vec2_one]
  linarith [hsq_bd (x 0) (y 0), hsq_bd (x 1) (y 1)]

private lemma isWeaklyConvex_logSqFun :
    NonsmoothOptimization.IsWeaklyConvex (1 / 4 : ℝ) logSqFun := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t ^ 2) + (1 / 8) * t ^ 2
  let ψ' : ℝ → ℝ := fun t ↦ 2 * t / (1 + t ^ 2) + (1 / 4) * t
  let ψ'' : ℝ → ℝ := fun t ↦ 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 + 1 / 4
  have hψ1 : ∀ t ∈ interior (Set.univ : Set ℝ), HasDerivWithinAt ψ (ψ' t) (interior Set.univ) t :=
    fun t _ ↦ (((hasDerivAt_log_one_add_sq t).add ((hasDerivAt_pow 2 t).const_mul
      (1 / 8 : ℝ))).congr_deriv (by simp only [ψ']; ring)).hasDerivWithinAt
  have hψ2 : ∀ t ∈ interior (Set.univ : Set ℝ), HasDerivWithinAt ψ' (ψ'' t) (interior Set.univ) t :=
    fun t _ ↦ (((hasDerivAt_log_one_add_sq_deriv t).add ((hasDerivAt_id t).const_mul
      (1 / 4 : ℝ))).congr_deriv (by simp only [ψ'']; ring)).hasDerivWithinAt
  have hψ_conv := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (Continuous.continuousOn <| ((continuous_const.add (continuous_pow 2)).log
      fun t ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t))).add
        (continuous_const.mul (continuous_pow 2))) hψ1 hψ2
    (fun t _ ↦ by
      rw [show ψ'' t = (t ^ 2 - 3) ^ 2 / (4 * (1 + t ^ 2) ^ 2) by
        have hpos : 1 + t ^ 2 ≠ 0 := by positivity
        simp only [ψ'']; field_simp; ring]; positivity)
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h0 := hψ_conv.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
  have h1 := hψ_conv.2 (mem_univ (x 1)) (mem_univ (y 1)) ha hb hab
  simp only [smul_eq_mul] at h0 h1; simp only [smul_eq_mul]
  rw [show logSqFun (a • x + b • y) + (1 / 4 / 2) * ‖a • x + b • y‖ ^ 2 =
    ψ (a * x 0 + b * y 0) + ψ (a * x 1 + b * y 1) by
      rw [norm_sq_vec2]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, logSqFun_def, ψ]
      ring,
    show a * (logSqFun x + (1 / 4 / 2) * ‖x‖ ^ 2) + b * (logSqFun y + (1 / 4 / 2) * ‖y‖ ^ 2) =
      (a * ψ (x 0) + b * ψ (y 0)) + (a * ψ (x 1) + b * ψ (y 1)) by
      rw [norm_sq_vec2, norm_sq_vec2]; simp only [logSqFun_def, ψ]; ring]
  exact add_le_add h0 h1

private lemma bdf2_exact_inexact_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (β : ℝ) (ξ : Fin 2 → ℝ) (x₀ x₁ : E) :
    ∃ x_ex x_in : ℕ → E,
      x_ex 0 = x₀ ∧ x_ex 1 = x₁ ∧ x_in 0 = x₀ ∧ x_in 1 = x₁ ∧
      IsExactMultiStepPPM F β ξ x_ex ∧ IsInexactMultiStepPPM F β (1 / 10) ξ x_in := by
  let x_ex := twoStepSeq x₀ x₁ fun _ a b ↦ proxOp F β (ξ 0 • a + ξ 1 • b)
  let x_in := twoStepSeq x₀ x₁ fun _ a b ↦
    let mix := ξ 0 • a + ξ 1 • b; proxOp F β mix + (1 / 10 : ℝ) • (mix - proxOp F β mix)
  refine ⟨x_ex, x_in, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [isExactMultiStepPPM_iff]; intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [multistepMix_two, show m + 1 + 1 = m + 2 by omega]; exact twoStepSeq_add_two _ _ _ m
  · rw [isInexactMultiStepPPM_iff]; intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [isApproxProxContractive_iff, multistepMix_two, show m + 1 + 1 = m + 2 by omega]
    dsimp only [x_in]
    rw [twoStepSeq_add_two, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- Intended-domain joint non-vacuity witness for strongly convex exact and inexact multi-step
PPM with BDF2 weights `ξ = ![-1/3, 4/3]` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_bdf2_stronglyConvex_exact_and_inexact :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2)
    let ξ : Fin 2 → ℝ := ![-1 / 3, 4 / 3]
    StrongConvexOn Set.univ 1 F ∧ IsMinOn F Set.univ 0 ∧ (∑ i : Fin 2, ξ i = 1) ∧
    ((∑ i : Fin 2, |ξ i| - 1) / 1 ≤ (2 : ℝ)) ∧
    ((1 / 10 : ℝ) * (∑ i : Fin 2, |ξ i|) +
      (1 + 1 / 10) * (∑ i : Fin 2, |ξ i|) / (1 + 2 * 1) < 1) ∧
    (∃ x_ex x_in : ℕ → EuclideanSpace ℝ (Fin 2),
      x_ex 0 = vec2 1 0 ∧ x_ex 1 = vec2 0 1 ∧ x_in 0 = vec2 1 0 ∧ x_in 1 = vec2 0 1 ∧
      IsExactMultiStepPPM F 2 ξ x_ex ∧ IsInexactMultiStepPPM F 2 (1 / 10) ξ x_in) := by
  intro F ξ
  have hF : StrongConvexOn Set.univ (1 : ℝ) F := by
    rw [strongConvexOn_iff_convex, show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        F x - (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x ↦ (1 / 2 : ℝ) * x 1 ^ 2 by
      ext x; rw [norm_sq_vec2]; simp only [F]; ring]
    exact ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (mul_nonneg ha hb))
        (sq_nonneg (x 1 - y 1)), show (a + b) * (a * ((1 / 2 : ℝ) * x 1 ^ 2) +
          b * ((1 / 2 : ℝ) * y 1 ^ 2)) - (1 / 2 : ℝ) * (a * x 1 + b * y 1) ^ 2 =
          (1 / 2 : ℝ) * a * b * (x 1 - y 1) ^ 2 by ring, hab]⟩
  have hξ_abs : ∑ i : Fin 2, |ξ i| = 5 / 3 := by simp [ξ, Fin.sum_univ_two]; norm_num
  exact ⟨hF, (isMinOn_univ_iff.2 fun z ↦ by
      simp only [F, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero]; positivity),
    by simp [ξ, Fin.sum_univ_two]; norm_num, by rw [hξ_abs]; norm_num, by rw [hξ_abs]; norm_num,
    bdf2_exact_inexact_exists F 2 ξ (vec2 1 0) (vec2 0 1)⟩

/-- Intended-domain joint non-vacuity witness for nonconvex `L`-smooth `μ`-weakly convex exact
and inexact multi-step PPM with BDF2 weights `ξ = ![-1/3, 4/3]` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_bdf2_nonconvex_log_exact_and_inexact :
    let ξ : Fin 2 → ℝ := ![-1 / 3, 4 / 3]
    ¬ ConvexOn ℝ Set.univ logSqFun ∧
    NonsmoothOptimization.IsWeaklyConvex (-(-1 / 4 : ℝ)) logSqFun ∧
    (∀ z, HasGradientAt logSqFun (logSqGrad z) z) ∧
    (∀ z w, ‖logSqGrad z - logSqGrad w‖ ≤ 2 * ‖z - w‖) ∧
    (∀ z, (0 : ℝ) ≤ logSqFun z) ∧ (∑ i : Fin 2, ξ i = 1) ∧
    weakConvexCoeffDelta ξ < 1 ∧ (0 : ℝ) < 1 + (1 / 2) * (-1 / 4) ∧
    weakConvexCoeffDelta ξ ≤ 1 + (1 / 2) * (-1 / 4) ∧
    2 * inexactKappa (1 / 10) (1 / 2) 2 ^ 2 +
      2 * inexactCoeffDelta ξ (1 / 10) (1 / 2) 2 ≤ 1 + (1 / 2) * (-1 / 4) ∧
    (∃ x_ex x_in : ℕ → EuclideanSpace ℝ (Fin 2),
      x_ex 0 = vec2 1 0 ∧ x_ex 1 = vec2 2 0 ∧ x_in 0 = vec2 1 0 ∧ x_in 1 = vec2 2 0 ∧
      IsExactMultiStepPPM logSqFun (1 / 2) ξ x_ex ∧
      IsInexactMultiStepPPM logSqFun (1 / 2) (1 / 10) ξ x_in) := by
  intro ξ
  have hnot_conv : ¬ ConvexOn ℝ Set.univ logSqFun := fun hc ↦ by
    have hmid := hc.2 (mem_univ (vec2 1 0)) (mem_univ (vec2 3 0))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, logSqFun_def, PiLp.add_apply, PiLp.smul_apply, vec2_zero, vec2_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.log_one] at hmid
    norm_num at hmid
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 20) (by norm_num : (20 : ℝ) < 25),
      show Real.log 25 = 2 * Real.log 5 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num,
      show Real.log 20 = Real.log 2 + Real.log 10 by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
  have hδ : weakConvexCoeffDelta ξ = 1 / 9 := by rw [weakConvexCoeffDelta_two]; simp [ξ]; norm_num
  exact ⟨hnot_conv, by rw [show (-(-1 / 4 : ℝ)) = 1 / 4 by norm_num]; exact isWeaklyConvex_logSqFun,
    hasGradientAt_logSqFun, lipschitz_logSqGrad,
    fun z ↦ add_nonneg (Real.log_nonneg (by linarith [sq_nonneg (z 0)]))
      (Real.log_nonneg (by linarith [sq_nonneg (z 1)])),
    by simp [ξ, Fin.sum_univ_two]; norm_num, by linarith, by norm_num, by linarith,
    by rw [inexactCoeffDelta_def, inexactKappa_def, hδ]; norm_num,
    bdf2_exact_inexact_exists logSqFun (1 / 2) ξ (vec2 1 0) (vec2 2 0)⟩

end NonVacuityWitnesses

end Papers.arxiv_2501_08146
