module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.FellerMassAndFlux
public import Papers.arxiv_2501_18721.FellerSingularSolutions
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Transformed CEV Fundamental Solution, Asymptotics, Moments, and Convolution

Formalization of $\bar{\mathcal{E}}_\alpha(t, x; \eta) =
\mathcal{E}_\alpha(t, y(\eta); y(x))\,|dy/d\eta|$, boundary/infinity asymptotics, exact
zeroth and first $\eta$-moments via Feller duality ($2 - \alpha$), and `\eqref{SolE}` from
Section 2 (`main.tex` L242--270) of Ladykova and Rozanova (`arXiv:2501.18721v1`).

## Main declarations

- **Transformed CEV fundamental solution `\eqref{E}`**:
  - `Papers.arxiv_2501_18721.cevFundSol`,
    `Papers.arxiv_2501_18721.cevFundSol_pos`,
    `Papers.arxiv_2501_18721.cevFundSol_solvesCEVPDEOn`.
- **Boundary and infinity asymptotics (`x, η → 0⁺, +∞`)**:
  - `Papers.arxiv_2501_18721.tendsto_cevFundSol_div_self_nhdsGT_zero_of_lt_one`,
    `Papers.arxiv_2501_18721.cevFundSol_le_exp_x_of_lt_one`,
    `Papers.arxiv_2501_18721.not_isBigO_cevFundSol_eta_nhdsGT_zero`,
    `Papers.arxiv_2501_18721.tendsto_cevFundSol_nhdsGT_zero_eta_half`,
    `Papers.arxiv_2501_18721.tendsto_cevFundSol_atTop_x_of_one_lt`,
    `Papers.arxiv_2501_18721.not_isBigO_cevFundSol_inv_atTop_of_one_lt`,
    `Papers.arxiv_2501_18721.tendsto_cevFundSol_mul_rpow_atTop_eta_of_one_lt`.
- **Exact moments and CEV convolution `\eqref{SolE}`**:
  - `Papers.arxiv_2501_18721.integral_cevFundSol_Ioi_eta_of_one_lt`,
    `Papers.arxiv_2501_18721.integral_cevFundSol_Ioi_eta_of_lt_one`,
    `Papers.arxiv_2501_18721.integral_mul_cevFundSol_Ioi_eta_of_lt_one`,
    `Papers.arxiv_2501_18721.integral_mul_cevFundSol_Ioi_eta_of_one_lt`,
    `Papers.arxiv_2501_18721.cevConvolutionSol`,
    `Papers.arxiv_2501_18721.abs_cevConvolutionSol_le_of_linearGrowth`,
    `Papers.arxiv_2501_18721.cevConvolutionSol_id_of_lt_one`,
    `Papers.arxiv_2501_18721.cevConvolutionSol_id_of_one_lt`,
    `Papers.arxiv_2501_18721.cevConvolutionSol_bdd_of_one_lt`.

## Source correspondence

- **CEV fundamental kernel and convolution `\eqref{SolE}`** (Section 2,
  `main.tex` lines 242--270; Section 5.3, lines 380--391):
  `Papers.arxiv_2501_18721.cevFundSol`, `Papers.arxiv_2501_18721.cevConvolutionSol`,
  `Papers.arxiv_2501_18721.abs_cevConvolutionSol_le_of_linearGrowth`,
  `Papers.arxiv_2501_18721.cevConvolutionSol_bdd_of_one_lt`,
  `Papers.arxiv_2501_18721.cevConvolutionSol_id_of_one_lt`.

## Formalization Notes
- **L255--260 ($\alpha > 1$)**: $\bar{\mathcal{E}}_\alpha > 0$ (`cevFundSol_pos`), tends to a
  positive constant as $x \to \infty$ (not $O(1/x)$: `tendsto_cevFundSol_atTop_x_of_one_lt`,
  `not_isBigO_cevFundSol_inv_atTop_of_one_lt`), and
  $\bar{\mathcal{E}}_\alpha = \Theta(\eta^{-2\alpha})$ as $\eta \to \infty$
  (`tendsto_cevFundSol_mul_rpow_atTop_eta_of_one_lt`), so $\Phi(\eta)=\eta$
  and call payoffs integrate (`integrableOn_mul_cevFundSol_eta`, `cevConvolutionSol_bdd_of_one_lt`).
- **L252 ($0 < \alpha < 1$, $\eta \to 0^+$)**:
  $\bar{\mathcal{E}}_\alpha \asymp \eta^{1-2\alpha}$
  (`tendsto_cevFundSol_div_rpow_nhdsGT_zero_eta_of_lt_one`), refuting $O(\eta)$
  (`not_isBigO_cevFundSol_eta_nhdsGT_zero`) and positive at $\alpha = 1/2$
  (`tendsto_cevFundSol_nhdsGT_zero_eta_half`).
-/

public section
open scoped Topology
namespace Papers.arxiv_2501_18721
open Filter Set MeasureTheory Asymptotics

/-! ### 1. Transformed CEV Kernel, Positivity, and PDE -/

/-- Transformed CEV fundamental solution $\bar{\mathcal{E}}_\alpha(t, x; \eta)$. -/
noncomputable def cevFundSol (σ α t x η : ℝ) : ℝ :=
  fellerFundSol α t (fellerCoord σ α η) (fellerCoord σ α x) * |deriv (fellerCoord σ α) η|

/-- Unfolding formula for `cevFundSol`. -/
theorem cevFundSol_def (σ α t x η : ℝ) : cevFundSol σ α t x η =
    fellerFundSol α t (fellerCoord σ α η) (fellerCoord σ α x) *
      |deriv (fellerCoord σ α) η| := by rfl

@[simp, grind =]
theorem cevFundSol_apply (σ α t x η : ℝ) : cevFundSol σ α t x η =
    fellerFundSol α t (fellerCoord σ α η) (fellerCoord σ α x) *
      |deriv (fellerCoord σ α) η| := by rfl

/-- Explicit Jacobian $|dy/d\eta| = \frac{2}{\sigma^2 |1-\alpha|} \eta^{1 - 2\alpha}$. -/
theorem abs_deriv_fellerCoord {σ α η : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hη : 0 < η) :
    |deriv (fellerCoord σ α) η| = (2 / (σ ^ 2 * |1 - α|)) * η ^ (1 - 2 * α) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hd : HasDerivAt (fellerCoord σ α)
      ((2 * (1 - α) * η ^ (2 * (1 - α) - 1)) / (σ ^ 2 * (1 - α) ^ 2)) η := by
    rw [show fellerCoord σ α = fun x ↦ x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
      funext fun x ↦ fellerCoord_def σ α x]
    exact (Real.hasDerivAt_rpow_const (p := 2 * (1 - α)) (Or.inl hη.ne')).div_const _
  rw [hd.deriv, abs_div, abs_mul, abs_mul, Nat.abs_ofNat,
    abs_of_pos (Real.rpow_pos_of_pos hη _),
    abs_of_pos (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1)),
    show 2 * (1 - α) - 1 = 1 - 2 * α by ring, ← sq_abs (1 - α)]
  field_simp [hσ.ne', abs_ne_zero.mpr h1]

/-- **Source Erratum 2c**: $\bar{\mathcal{E}}_\alpha(t, x; \eta) > 0$ on $(0, \infty)^3$. -/
theorem cevFundSol_pos {σ α t x η : ℝ} (hσ : 0 < σ) (hα : α ≠ 1)
    (ht : 0 < t) (hx : 0 < x) (hη : 0 < η) : 0 < cevFundSol σ α t x η := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [cevFundSol_def, abs_deriv_fellerCoord hσ hα hη]
  exact mul_pos (fellerFundSol_pos ht (fellerCoord_pos hσ hα hη) (fellerCoord_pos hσ hα hx))
    (mul_pos (div_pos two_pos (mul_pos (sq_pos_of_pos hσ) (abs_pos.mpr h1)))
      (Real.rpow_pos_of_pos hη _))

/-- $(t, x) \mapsto \bar{\mathcal{E}}_\alpha(t, x; \eta)$ solves the zero-rate CEV PDE. -/
theorem cevFundSol_solvesCEVPDEOn {σ α η : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hη : 0 < η) :
    SolvesCEVPDEOn σ α (Set.Ioi 0) (fun t x ↦ cevFundSol σ α t x η) := by
  have hbase := (solvesCEVPDEOn_comp_fellerCoord_iff hσ hα).mpr
    (fellerFundSol_swap_solvesFellerEqOn hα (fellerCoord_pos hσ hα hη))
  simpa only [cevFundSol_def, mul_comm |deriv (fellerCoord σ α) η|] using
    hbase.const_mul |deriv (fellerCoord σ α) η|

/-! ### 2. Private Coordinate and Exponential-Decay Helpers -/

private lemma rpow_mul_exp_neg_div_le {p a z : ℝ} (ha : 0 < a) (hz : 2 * a ≤ z) :
    z ^ p * Real.exp (-z / a) ≤
      (2 * a) ^ p * ((Nat.ceil p).factorial : ℝ) * Real.exp (-z / (2 * a)) := by
  set n := Nat.ceil p; set u := z / (2 * a)
  have hu1 : 1 ≤ u := (one_le_div (by positivity)).mpr hz
  have hu0 : 0 ≤ u := by linarith
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : u ^ p ≤ u ^ n := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil p)
  have hexp_fac : u ^ n * Real.exp (-u) ≤ (n.factorial : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp u hu0 n)
      (mul_nonneg (Nat.cast_nonneg n.factorial) (Real.exp_pos (-u)).le)
    calc u ^ n * Real.exp (-u)
        = (u ^ n / (n.factorial : ℝ)) * ((n.factorial : ℝ) * Real.exp (-u)) := by field_simp [hfac]
      _ ≤ Real.exp u * ((n.factorial : ℝ) * Real.exp (-u)) := h2
      _ = (n.factorial : ℝ) := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]
  have hzpow : z ^ p = (2 * a) ^ p * u ^ p := by
    rw [← Real.mul_rpow (by positivity) hu0, mul_div_cancel₀ _ (by positivity)]
  have hexp_eq : Real.exp (-z / a) = Real.exp (-u) * Real.exp (-z / (2 * a)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  calc z ^ p * Real.exp (-z / a)
      = (2 * a) ^ p * (u ^ p * Real.exp (-u)) * Real.exp (-z / (2 * a)) := by
        rw [hzpow, hexp_eq]; ring
    _ ≤ (2 * a) ^ p * ((n.factorial : ℝ)) * Real.exp (-z / (2 * a)) := by
        gcongr; exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-u)).le).trans hexp_fac

private lemma tendsto_rpow_mul_exp_neg_div_atTop (p : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℝ ↦ z ^ p * Real.exp (-z / a)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun z : ℝ ↦ -z / (2 * a)) atTop atBot := by
    simpa [div_eq_mul_inv] using
      tendsto_neg_atTop_atBot.atBot_mul_const (inv_pos.mpr (by positivity : 0 < 2 * a))
  have hexp : Tendsto (fun z : ℝ ↦ (2 * a) ^ p * ((Nat.ceil p).factorial : ℝ) *
      Real.exp (-z / (2 * a))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (eventually_gt_atTop (0 : ℝ) |>.mono fun _ _ ↦ by positivity)
    (eventually_ge_atTop (2 * a) |>.mono fun z hz ↦ rpow_mul_exp_neg_div_le ha hz)

private lemma tendsto_exp_neg_mul_rpow_atTop {C₁ C₂ p : ℝ} (hC₂ : 0 < C₂) (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ C₁ * Real.exp (-C₂ * x ^ p)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ -C₂ * x ^ p) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hp).const_mul_atTop hC₂)).congr
      fun x ↦ (neg_mul C₂ (x ^ p)).symm
  simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C₁

private lemma rpow_mul_fellerFundSol_le_exp_of_lt_one {α t ξ : ℝ} (p : ℝ)
    (hα : α < 1) (ht : 0 < t) (hξ : 0 < ξ) :
    ∃ C > 0, ∀ {y : ℝ}, 16 * ξ ≤ y → 8 * t ≤ y →
      y ^ p * fellerFundSol α t y ξ ≤ C * Real.exp (-y / (8 * t)) := by
  have hgam : 0 < Real.Gamma (-fellerNu α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [neg_pos.mpr (fellerNu_neg hα)])
  set K := (ξ ^ (-fellerNu α) / 2 ^ (-fellerNu α + 1)) * t ^ (-(-fellerNu α + 1)) /
    Real.Gamma (-fellerNu α + 1)
  refine ⟨K * (8 * t) ^ p * ((Nat.ceil p).factorial : ℝ), by positivity, fun {y} hy16 hy8 ↦ ?_⟩
  have hy : 0 < y := by linarith
  have hfle := fellerFundSol_le_exp (α := α) (y := y) (ξ := ξ) ht hξ hy16
  rw [abs_of_neg (fellerNu_neg hα), show (-fellerNu α - fellerNu α) / 2 = -fellerNu α by ring,
    show (fellerNu α + -fellerNu α) / 2 = (0 : ℝ) by ring, Real.rpow_zero, mul_one] at hfle
  have h1 : y ^ p * fellerFundSol α t y ξ ≤ K * (y ^ p * Real.exp (-y / (4 * t))) :=
    (mul_le_mul_of_nonneg_left hfle (Real.rpow_pos_of_pos hy p).le).trans_eq
      (by dsimp only [K]; ring)
  have h2 := mul_le_mul_of_nonneg_left
    (rpow_mul_exp_neg_div_le (p := p) (a := 4 * t) (z := y) (by positivity) (by linarith))
    (by positivity : 0 ≤ K)
  exact h1.trans (h2.trans_eq (by rw [show (2 : ℝ) * (4 * t) = 8 * t by ring]; ring))

private lemma tendsto_rpow_mul_fellerFundSol_atTop_of_one_lt {α t ξ : ℝ} (p : ℝ)
    (hα : 1 < α) (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y ↦ y ^ p * fellerFundSol α t y ξ) atTop (𝓝 0) := by
  have hgam : 0 < Real.Gamma (fellerNu α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [fellerNu_pos hα])
  set K := (2 ^ (fellerNu α + 1))⁻¹ * t ^ (-(fellerNu α + 1)) / Real.Gamma (fellerNu α + 1)
  have hdom : Tendsto (fun y ↦ K * (y ^ (p + fellerNu α) * Real.exp (-y / (4 * t))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_div_atTop (p + fellerNu α) (by positivity : 0 < 4 * t)).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦
      mul_nonneg (Real.rpow_pos_of_pos hy _).le (fellerFundSol_pos ht hy hξ).le) ?_
  filter_upwards [eventually_ge_atTop (16 * ξ), eventually_gt_atTop (0 : ℝ)] with y hy16 hy
  have hfle := fellerFundSol_le_exp (α := α) (y := y) (ξ := ξ) ht hξ hy16
  rw [abs_of_pos (fellerNu_pos hα), sub_self, zero_div, Real.rpow_zero, one_div,
    show (fellerNu α + fellerNu α) / 2 = fellerNu α by ring] at hfle
  exact (mul_le_mul_of_nonneg_left hfle (Real.rpow_pos_of_pos hy _).le).trans_eq
    (by rw [Real.rpow_add hy]; dsimp only [K]; ring)

private lemma tendsto_fellerCoord_nhdsGT_zero_of_lt_one {σ α : ℝ} (hσ : 0 < σ) (hα : α < 1) :
    Tendsto (fellerCoord σ α) (𝓝[>] 0) (𝓝[>] 0) := by
  have h1 : 0 < 2 * (1 - α) := by linarith
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,
    Eventually.mono self_mem_nhdsWithin fun _ h ↦ fellerCoord_pos hσ hα.ne h⟩
  have hcont : Continuous (fellerCoord σ α) := by
    rw [show fellerCoord σ α = fun x ↦ x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
      funext fun x ↦ fellerCoord_def σ α x]
    exact (continuous_id.rpow_const fun _ ↦ Or.inr h1.le).div_const _
  simpa [fellerCoord_def, Real.zero_rpow h1.ne'] using hcont.tendsto 0

private lemma tendsto_fellerCoord_atTop_of_lt_one {σ α : ℝ} (hσ : 0 < σ) (hα : α < 1) :
    Tendsto (fellerCoord σ α) atTop atTop := by
  rw [show fellerCoord σ α = fun x ↦ x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
    funext fun x ↦ fellerCoord_def σ α x]
  exact (tendsto_rpow_atTop (by linarith)).atTop_div_const
    (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (by linarith)))

private lemma tendsto_fellerCoord_nhdsGT_zero_of_one_lt {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) :
    Tendsto (fellerCoord σ α) (𝓝[>] 0) atTop := by
  have hden : 0 < σ ^ 2 * (1 - α) ^ 2 :=
    mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (by linarith))
  refine (((tendsto_rpow_atTop (by linarith : 0 < 2 * (α - 1))).comp
    tendsto_inv_nhdsGT_zero).atTop_div_const hden).congr'
    (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
  rw [Function.comp_apply, fellerCoord_def, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
    show -(2 * (α - 1)) = 2 * (1 - α) by ring]

private lemma tendsto_fellerCoord_atTop_of_one_lt {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) :
    Tendsto (fellerCoord σ α) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,
    (eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ fellerCoord_pos hσ hα.ne' h⟩
  have hdiv := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (α - 1))).div_const
    (σ ^ 2 * (1 - α) ^ 2)
  rw [zero_div] at hdiv
  exact hdiv.congr fun x ↦ by rw [fellerCoord_def, show -(2 * (α - 1)) = 2 * (1 - α) by ring]

/-! ### 3. Subcritical ($\alpha < 1$) Asymptotics (`main.tex` lines 250--253) -/

/-- For $\alpha < 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) / x$ has a positive limit as
$x \to 0^+$. -/
theorem tendsto_cevFundSol_div_self_nhdsGT_zero_of_lt_one {σ α t η : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hη : 0 < η) :
    Tendsto (fun x ↦ cevFundSol σ α t x η / x) (𝓝[>] 0)
      (𝓝 ((1 / (2 * t)) * (σ ^ 2 * (1 - α) ^ 2 * (2 * t)) ^ fellerNu α *
        Real.exp (-fellerCoord σ α η / (2 * t)) / Real.Gamma (1 - fellerNu α) *
        |deriv (fellerCoord σ α) η|)) := by
  set yη := fellerCoord σ α η
  have hyη : 0 < yη := fellerCoord_pos hσ hα.ne hη
  have h1α : 0 < 1 - α := by linarith
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1α.ne')
  have hlim := (((tendsto_fellerFundSol_nhdsGT_zero_of_lt_one hα ht hyη).comp
    (tendsto_fellerCoord_nhdsGT_zero_of_lt_one hσ hα)).const_mul
    (yη ^ fellerNu α * (σ ^ 2 * (1 - α) ^ 2) ^ fellerNu α)).mul_const |deriv (fellerCoord σ α) η|
  have hpow_y : yη ^ fellerNu α * (yη / (2 * t)) ^ (-fellerNu α) = (2 * t) ^ fellerNu α := by
    rw [Real.div_rpow hyη.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      neg_neg, ← mul_assoc, ← Real.rpow_add hyη, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [show yη ^ fellerNu α * (σ ^ 2 * (1 - α) ^ 2) ^ fellerNu α * ((1 / (2 * t)) *
      (yη / (2 * t)) ^ (-fellerNu α) * Real.exp (-yη / (2 * t)) / Real.Gamma (1 - fellerNu α)) *
      |deriv (fellerCoord σ α) η| = (1 / (2 * t)) * (σ ^ 2 * (1 - α) ^ 2 * (2 * t)) ^ fellerNu α *
      Real.exp (-yη / (2 * t)) / Real.Gamma (1 - fellerNu α) * |deriv (fellerCoord σ α) η| by
    rw [Real.mul_rpow hA.le (by positivity)]; linear_combination ((1 / (2 * t)) *
      (σ ^ 2 * (1 - α) ^ 2) ^ fellerNu α * Real.exp (-yη / (2 * t)) /
      Real.Gamma (1 - fellerNu α) * |deriv (fellerCoord σ α) η|) * hpow_y] at hlim
  refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
  have hξx : 0 < fellerCoord σ α x := fellerCoord_pos hσ hα.ne hx
  have hexp : 2 * (1 - α) * (-fellerNu α) = 1 := by rw [fellerNu_def]; field_simp [h1α.ne']
  have hpow_x : (yη / fellerCoord σ α x) ^ fellerNu α / x =
      yη ^ fellerNu α * (σ ^ 2 * (1 - α) ^ 2) ^ fellerNu α := by
    rw [Real.div_rpow hyη.le hξx.le, div_eq_mul_inv (yη ^ fellerNu α), ← Real.rpow_neg hξx.le,
      fellerCoord_def, Real.div_rpow (Real.rpow_nonneg hx.le _) hA.le, ← Real.rpow_mul hx.le,
      hexp, Real.rpow_one, div_eq_mul_inv x, ← Real.rpow_neg hA.le, neg_neg]
    field_simp [hx.ne']
  dsimp only [Function.comp_def, yη]
  rw [cevFundSol_def, fellerFundSol_swap hξx hyη]
  calc yη ^ fellerNu α * (σ ^ 2 * (1 - α) ^ 2) ^ fellerNu α *
        fellerFundSol α t (fellerCoord σ α x) yη * |deriv (fellerCoord σ α) η|
      = ((yη / fellerCoord σ α x) ^ fellerNu α / x) *
          fellerFundSol α t (fellerCoord σ α x) yη * |deriv (fellerCoord σ α) η| := by rw [hpow_x]
    _ = _ := by dsimp only [yη]; ring

/-- For $\alpha < 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) \to 0$ as $x \to 0^+$. -/
theorem tendsto_cevFundSol_nhdsGT_zero_x_of_lt_one {σ α t η : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hη : 0 < η) :
    Tendsto (fun x ↦ cevFundSol σ α t x η) (𝓝[>] 0) (𝓝 0) := by
  have hprod : Tendsto (fun x ↦ cevFundSol σ α t x η / x * x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_cevFundSol_div_self_nhdsGT_zero_of_lt_one hσ hα ht hη).mul
        (tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id)
  exact hprod.congr' (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ div_mul_cancel₀ _ hx.ne')

/-- For $\alpha < 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) \le C_1 \exp(-C_2 x^{2(1-\alpha)})$
for large $x$ (`main.tex` line 251). -/
theorem cevFundSol_le_exp_x_of_lt_one {σ α t η : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hη : 0 < η) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ x in atTop,
      cevFundSol σ α t x η ≤ C₁ * Real.exp (-C₂ * x ^ (2 * (1 - α))) := by
  set yη := fellerCoord σ α η
  have hyη : 0 < yη := fellerCoord_pos hσ hα.ne hη
  have hder : 0 < |deriv (fellerCoord σ α) η| := by
    rw [abs_deriv_fellerCoord hσ hα.ne hη]; positivity
  obtain ⟨K, hK, hbd⟩ := rpow_mul_fellerFundSol_le_exp_of_lt_one (-fellerNu α) hα ht hyη
  set C₁ := yη ^ fellerNu α * |deriv (fellerCoord σ α) η| * K
  set C₂ := (8 * t * (σ ^ 2 * (1 - α) ^ 2))⁻¹
  refine ⟨C₁, by positivity, C₂, by positivity, ?_⟩
  filter_upwards [(tendsto_fellerCoord_atTop_of_lt_one hσ hα).eventually_ge_atTop (16 * yη),
    (tendsto_fellerCoord_atTop_of_lt_one hσ hα).eventually_ge_atTop (8 * t),
    eventually_gt_atTop (0 : ℝ)] with x hx16 hx8 hx
  have hξx : 0 < fellerCoord σ α x := fellerCoord_pos hσ hα.ne hx
  have hC2 : -fellerCoord σ α x / (8 * t) = -C₂ * x ^ (2 * (1 - α)) := by
    dsimp only [C₂]; rw [fellerCoord_def]; field_simp [hσ.ne', (by linarith : 1 - α ≠ 0), ht.ne']
  rw [cevFundSol_def, fellerFundSol_swap hξx hyη, Real.div_rpow hyη.le hξx.le, div_eq_mul_inv,
    ← Real.rpow_neg hξx.le]
  calc yη ^ fellerNu α * fellerCoord σ α x ^ (-fellerNu α) *
        fellerFundSol α t (fellerCoord σ α x) yη * |deriv (fellerCoord σ α) η|
      = (yη ^ fellerNu α * |deriv (fellerCoord σ α) η|) *
          (fellerCoord σ α x ^ (-fellerNu α) * fellerFundSol α t (fellerCoord σ α x) yη) := by ring
    _ ≤ (yη ^ fellerNu α * |deriv (fellerCoord σ α) η|) *
          (K * Real.exp (-fellerCoord σ α x / (8 * t))) :=
        mul_le_mul_of_nonneg_left (hbd hx16 hx8) (by positivity)
    _ = C₁ * Real.exp (-C₂ * x ^ (2 * (1 - α))) := by rw [hC2]; dsimp only [C₁]; ring

/-- For $\alpha < 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) \to 0$ as $x \to +\infty$. -/
theorem tendsto_cevFundSol_atTop_x_of_lt_one {σ α t η : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hη : 0 < η) :
    Tendsto (fun x ↦ cevFundSol σ α t x η) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hC₂, hbd⟩ := cevFundSol_le_exp_x_of_lt_one hσ hα ht hη
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_rpow_atTop hC₂ (by linarith))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ (cevFundSol_pos hσ hα.ne ht hx hη).le) hbd

/-- For $\alpha < 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) / \eta^{1 - 2\alpha}$ has a positive
limit as $\eta \to 0^+$. -/
theorem tendsto_cevFundSol_div_rpow_nhdsGT_zero_eta_of_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    Tendsto (fun η ↦ cevFundSol σ α t x η / η ^ (1 - 2 * α)) (𝓝[>] 0)
      (𝓝 (((1 / (2 * t)) * (fellerCoord σ α x / (2 * t)) ^ (-fellerNu α) *
        Real.exp (-fellerCoord σ α x / (2 * t)) / Real.Gamma (1 - fellerNu α)) *
        (2 / (σ ^ 2 * (1 - α))))) := by
  refine (((tendsto_fellerFundSol_nhdsGT_zero_of_lt_one hα ht (fellerCoord_pos hσ hα.ne hx)).comp
    (tendsto_fellerCoord_nhdsGT_zero_of_lt_one hσ hα)).mul_const
    (2 / (σ ^ 2 * (1 - α)))).congr' (Eventually.mono self_mem_nhdsWithin fun η (hη : 0 < η) ↦ ?_)
  dsimp only [Function.comp_def]
  rw [cevFundSol_def, abs_deriv_fellerCoord hσ hα.ne hη, abs_of_pos (by linarith : 0 < 1 - α)]
  field_simp [(Real.rpow_pos_of_pos hη _).ne']

/-- **Source Erratum 2d ($\alpha = 1/2$)**: $\bar{\mathcal{E}}_{1/2}(t, x; \eta)$ converges to
$\frac{4x}{\sigma^4 t^2}\exp(-\frac{2x}{\sigma^2 t}) > 0$ as $\eta \to 0^+$. -/
theorem tendsto_cevFundSol_nhdsGT_zero_eta_half {σ t x : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (hx : 0 < x) :
    Tendsto (fun η ↦ cevFundSol σ (1 / 2) t x η) (𝓝[>] 0)
      (𝓝 ((4 * x / (σ ^ 4 * t ^ 2)) * Real.exp (-2 * x / (σ ^ 2 * t)))) := by
  have hlim :=
    tendsto_cevFundSol_div_rpow_nhdsGT_zero_eta_of_lt_one (α := 1 / 2) hσ (by norm_num) ht hx
  have hnu : fellerNu (1 / 2) = -1 := by rw [fellerNu_def]; norm_num
  have hcoord : fellerCoord σ (1 / 2) x = 4 * x / σ ^ 2 := by rw [fellerCoord_def]; norm_num; ring
  have hexp_arg : -(fellerCoord σ (1 / 2) x) / (2 * t) = -2 * x / (σ ^ 2 * t) := by
    rw [hcoord]; field_simp [hσ.ne', ht.ne']; ring
  have hval : (1 / (2 * t)) * (fellerCoord σ (1 / 2) x / (2 * t)) ^ (-fellerNu (1 / 2)) *
      Real.exp (-fellerCoord σ (1 / 2) x / (2 * t)) / Real.Gamma (1 - fellerNu (1 / 2)) *
      (2 / (σ ^ 2 * (1 - 1 / 2))) =
      (4 * x / (σ ^ 4 * t ^ 2)) * Real.exp (-2 * x / (σ ^ 2 * t)) := by
    rw [hnu, hexp_arg, hcoord]
    norm_num [Real.Gamma_two]
    field_simp [hσ.ne', ht.ne']
  rw [hval] at hlim
  exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun η _ ↦ by norm_num)

/-- **Source Erratum 2d**: For every $0 < \alpha < 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta)$ is
NOT $O(\eta)$ as $\eta \to 0^+$. -/
theorem not_isBigO_cevFundSol_eta_nhdsGT_zero {σ α t x : ℝ}
    (hσ : 0 < σ) (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) (hx : 0 < x) :
    ¬ ((fun η ↦ cevFundSol σ α t x η) =O[𝓝[>] 0] (fun η ↦ η)) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have hL := tendsto_cevFundSol_div_rpow_nhdsGT_zero_eta_of_lt_one hσ hα₁ ht hx
  have hξx := fellerCoord_pos hσ hα₁.ne hx
  have hgam : 0 < Real.Gamma (1 - fellerNu α) :=
    Real.Gamma_pos_of_pos (by linarith [fellerNu_neg hα₁])
  have hL_pos : 0 < ((1 / (2 * t)) * (fellerCoord σ α x / (2 * t)) ^ (-fellerNu α) *
      Real.exp (-fellerCoord σ α x / (2 * t)) / Real.Gamma (1 - fellerNu α)) *
      (2 / (σ ^ 2 * (1 - α))) := by positivity
  have hbound : ∀ᶠ η in 𝓝[>] 0, cevFundSol σ α t x η / η ^ (1 - 2 * α) ≤ C * η ^ (2 * α) := by
    filter_upwards [hC, self_mem_nhdsWithin] with η hη_le (hη : 0 < η)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (cevFundSol_pos hσ hα₁.ne ht hx hη),
      abs_of_pos hη] at hη_le
    have hpow : η / η ^ (1 - 2 * α) = η ^ (2 * α) := by
      calc η / η ^ (1 - 2 * α) = η ^ (1 : ℝ) / η ^ (1 - 2 * α) := by rw [Real.rpow_one]
        _ = η ^ (2 * α) := by rw [← Real.rpow_sub hη]; congr 1; ring
    exact (div_le_div_of_nonneg_right hη_le (Real.rpow_pos_of_pos hη _).le).trans_eq
      (by rw [mul_div_assoc, hpow])
  have hzero : Tendsto (fun η : ℝ ↦ C * η ^ (2 * α)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun η : ℝ ↦ C * η ^ (2 * α)) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ (2 * α))) :=
      ((continuous_const.mul (continuous_id.rpow_const fun _ ↦
        Or.inr (by linarith))).tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [Real.zero_rpow (by linarith), mul_zero] at hlim
  exact absurd (le_of_tendsto_of_tendsto hL hzero hbound) (not_le_of_gt hL_pos)

/-- For $\alpha < 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) \le C_1 \exp(-C_2 \eta^{2(1-\alpha)})$
for large $\eta$ (`main.tex` line 252). -/
theorem cevFundSol_le_exp_eta_of_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ η in atTop,
      cevFundSol σ α t x η ≤ C₁ * Real.exp (-C₂ * η ^ (2 * (1 - α))) := by
  set ξx := fellerCoord σ α x
  have hξx : 0 < ξx := fellerCoord_pos hσ hα.ne hx
  have h1α : 0 < 1 - α := by linarith
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1α.ne')
  set p := (1 - 2 * α) / (2 * (1 - α))
  obtain ⟨K, hK, hbd⟩ := rpow_mul_fellerFundSol_le_exp_of_lt_one p hα ht hξx
  set C₁ := (2 / (σ ^ 2 * (1 - α))) * (σ ^ 2 * (1 - α) ^ 2) ^ p * K
  set C₂ := (8 * t * (σ ^ 2 * (1 - α) ^ 2))⁻¹
  refine ⟨C₁, by positivity, C₂, by positivity, ?_⟩
  filter_upwards [(tendsto_fellerCoord_atTop_of_lt_one hσ hα).eventually_ge_atTop (16 * ξx),
    (tendsto_fellerCoord_atTop_of_lt_one hσ hα).eventually_ge_atTop (8 * t),
    eventually_gt_atTop (0 : ℝ)] with η hη16 hη8 hη
  have hη_pow : η ^ (1 - 2 * α) = (σ ^ 2 * (1 - α) ^ 2) ^ p * fellerCoord σ α η ^ p := by
    rw [← Real.mul_rpow hA.le (fellerCoord_pos hσ hα.ne hη).le, fellerCoord_def,
      mul_div_cancel₀ _ hA.ne', ← Real.rpow_mul hη.le]
    congr 1; dsimp only [p]; field_simp [h1α.ne']
  have hC2 : -fellerCoord σ α η / (8 * t) = -C₂ * η ^ (2 * (1 - α)) := by
    dsimp only [C₂]; rw [fellerCoord_def]; field_simp [hσ.ne', h1α.ne', ht.ne']
  rw [cevFundSol_def, abs_deriv_fellerCoord hσ hα.ne hη, abs_of_pos h1α, hη_pow]
  calc fellerFundSol α t (fellerCoord σ α η) ξx *
        ((2 / (σ ^ 2 * (1 - α))) * ((σ ^ 2 * (1 - α) ^ 2) ^ p * fellerCoord σ α η ^ p))
      = ((2 / (σ ^ 2 * (1 - α))) * (σ ^ 2 * (1 - α) ^ 2) ^ p) *
          (fellerCoord σ α η ^ p * fellerFundSol α t (fellerCoord σ α η) ξx) := by ring
    _ ≤ ((2 / (σ ^ 2 * (1 - α))) * (σ ^ 2 * (1 - α) ^ 2) ^ p) *
          (K * Real.exp (-fellerCoord σ α η / (8 * t))) :=
        mul_le_mul_of_nonneg_left (hbd hη16 hη8) (by positivity)
    _ = C₁ * Real.exp (-C₂ * η ^ (2 * (1 - α))) := by rw [hC2]; dsimp only [C₁]; ring

/-- For $\alpha < 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) \to 0$ as $\eta \to +\infty$. -/
theorem tendsto_cevFundSol_atTop_eta_of_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    Tendsto (fun η ↦ cevFundSol σ α t x η) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hC₂, hbd⟩ := cevFundSol_le_exp_eta_of_lt_one hσ hα ht hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_mul_rpow_atTop hC₂ (by linarith))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hη ↦ (cevFundSol_pos hσ hα.ne ht hx hη).le) hbd

/-! ### 4. Supercritical ($\alpha > 1$) Asymptotics (`main.tex` lines 255--260) -/

/-- For $\alpha > 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) \to 0$ as $x \to 0^+$. -/
theorem tendsto_cevFundSol_nhdsGT_zero_x_of_one_lt {σ α t η : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hη : 0 < η) :
    Tendsto (fun x ↦ cevFundSol σ α t x η) (𝓝[>] 0) (𝓝 0) := by
  set yη := fellerCoord σ α η
  have hyη : 0 < yη := fellerCoord_pos hσ hα.ne' hη
  have hlim : Tendsto (fun x ↦ yη ^ fellerNu α * |deriv (fellerCoord σ α) η| *
      (fellerCoord σ α x ^ (-fellerNu α) * fellerFundSol α t (fellerCoord σ α x) yη))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_fellerFundSol_atTop_of_one_lt (-fellerNu α) hα ht hyη).comp
        (tendsto_fellerCoord_nhdsGT_zero_of_one_lt hσ hα)).const_mul
        (yη ^ fellerNu α * |deriv (fellerCoord σ α) η|)
  refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
  have hξx : 0 < fellerCoord σ α x := fellerCoord_pos hσ hα.ne' hx
  dsimp only
  rw [cevFundSol_def, fellerFundSol_swap hξx hyη, Real.div_rpow hyη.le hξx.le, div_eq_mul_inv,
    ← Real.rpow_neg hξx.le]
  dsimp only [yη]; ring

/-- **Source Erratum 2c ($x \to +\infty$ limit for $\alpha > 1$)**:
$\bar{\mathcal{E}}_\alpha(t, x; \eta)$ converges as $x \to +\infty$ to a strictly positive
constant (not $O(1/x)$). -/
theorem tendsto_cevFundSol_atTop_x_of_one_lt {σ α t η : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hη : 0 < η) :
    Tendsto (fun x ↦ cevFundSol σ α t x η) atTop
      (𝓝 (((1 / (2 * t)) * (fellerCoord σ α η) ^ fellerNu α * (2 * t) ^ (-fellerNu α) *
        Real.exp (-fellerCoord σ α η / (2 * t)) / Real.Gamma (fellerNu α + 1)) *
        |deriv (fellerCoord σ α) η|)) := by
  set yη := fellerCoord σ α η
  have hyη : 0 < yη := fellerCoord_pos hσ hα.ne' hη
  have hlim := (((tendsto_fellerFundSol_div_rpow_nhdsGT_zero_of_one_lt hα ht hyη).comp
    (tendsto_fellerCoord_atTop_of_one_lt hσ hα)).const_mul (yη ^ fellerNu α)).mul_const
    |deriv (fellerCoord σ α) η|
  rw [show yη ^ fellerNu α * ((1 / (2 * t)) * (2 * t) ^ (-fellerNu α) * Real.exp (-yη / (2 * t)) /
      Real.Gamma (fellerNu α + 1)) * |deriv (fellerCoord σ α) η| =
    ((1 / (2 * t)) * yη ^ fellerNu α * (2 * t) ^ (-fellerNu α) *
      Real.exp (-yη / (2 * t)) / Real.Gamma (fellerNu α + 1)) *
      |deriv (fellerCoord σ α) η| by ring] at hlim
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  have hξx : 0 < fellerCoord σ α x := fellerCoord_pos hσ hα.ne' hx
  dsimp only [Function.comp_def]
  rw [cevFundSol_def, fellerFundSol_swap hyη hξx, Real.div_rpow hξx.le hyη.le]
  have hξ_ne : fellerCoord σ α x ^ fellerNu α ≠ 0 := (Real.rpow_pos_of_pos hξx _).ne'
  have hy_ne : fellerCoord σ α η ^ fellerNu α ≠ 0 :=
    (Real.rpow_pos_of_pos (fellerCoord_pos hσ hα.ne' hη) _).ne'
  dsimp only [yη]; field_simp [hξ_ne, hy_ne]

/-- **Source Erratum 2c**: For $\alpha > 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta)$ is NOT
$O(1/x)$ as $x \to +\infty$. -/
theorem not_isBigO_cevFundSol_inv_atTop_of_one_lt {σ α t η : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hη : 0 < η) :
    ¬ ((fun x ↦ cevFundSol σ α t x η) =O[atTop] (fun x ↦ x⁻¹)) := by
  intro hO
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  have hyη := fellerCoord_pos hσ hα.ne' hη
  have hgam : 0 < Real.Gamma (fellerNu α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [fellerNu_pos hα])
  have hder : 0 < |deriv (fellerCoord σ α) η| := by
    have : 0 < α - 1 := by linarith
    rw [abs_deriv_fellerCoord hσ hα.ne' hη, abs_of_neg (by linarith : 1 - α < 0), neg_sub]
    positivity
  have hL_pos : 0 < ((1 / (2 * t)) * (fellerCoord σ α η) ^ fellerNu α * (2 * t) ^ (-fellerNu α) *
      Real.exp (-fellerCoord σ α η / (2 * t)) / Real.Gamma (fellerNu α + 1)) *
      |deriv (fellerCoord σ α) η| := by positivity
  have hzero : Tendsto (fun x : ℝ ↦ C * |x⁻¹|) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.abs).const_mul C
  have hbd : ∀ᶠ x in atTop, cevFundSol σ α t x η ≤ C * |x⁻¹| := by
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with x hle hx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (cevFundSol_pos hσ hα.ne' ht hx hη)] at hle
  exact absurd (le_of_tendsto_of_tendsto
    (tendsto_cevFundSol_atTop_x_of_one_lt hσ hα ht hη) hzero hbd) (not_le_of_gt hL_pos)

/-- For $\alpha > 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) \to 0$ as $\eta \to 0^+$. -/
theorem tendsto_cevFundSol_nhdsGT_zero_eta_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    Tendsto (fun η ↦ cevFundSol σ α t x η) (𝓝[>] 0) (𝓝 0) := by
  have hξx : 0 < fellerCoord σ α x := fellerCoord_pos hσ hα.ne' hx
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (by linarith))
  set q := (2 * α - 1) / (2 * (α - 1))
  have hlim : Tendsto (fun η ↦ (2 / (σ ^ 2 * (α - 1))) * (σ ^ 2 * (1 - α) ^ 2) ^ q *
      (fellerCoord σ α η ^ q * fellerFundSol α t (fellerCoord σ α η) (fellerCoord σ α x)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_mul_fellerFundSol_atTop_of_one_lt q hα ht hξx).comp
        (tendsto_fellerCoord_nhdsGT_zero_of_one_lt hσ hα)).const_mul
        ((2 / (σ ^ 2 * (α - 1))) * (σ ^ 2 * (1 - α) ^ 2) ^ q)
  refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun η (hη : 0 < η) ↦ ?_)
  have hη_pow : η ^ (1 - 2 * α) = (σ ^ 2 * (1 - α) ^ 2) ^ q * fellerCoord σ α η ^ q := by
    rw [← Real.mul_rpow hA.le (fellerCoord_pos hσ hα.ne' hη).le, fellerCoord_def,
      mul_div_cancel₀ _ hA.ne', ← Real.rpow_mul hη.le]
    congr 1; dsimp only [q]; field_simp [(by linarith : α - 1 ≠ 0)]; ring
  dsimp only
  rw [cevFundSol_def, abs_deriv_fellerCoord hσ hα.ne' hη,
    abs_of_neg (by linarith : 1 - α < 0), neg_sub, hη_pow]
  ring

/-- For $\alpha > 1$, $\eta^{2\alpha} \bar{\mathcal{E}}_\alpha(t, x; \eta)$ converges as
$\eta \to +\infty$ to a strictly positive finite constant. -/
theorem tendsto_cevFundSol_mul_rpow_atTop_eta_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    Tendsto (fun η ↦ η ^ (2 * α) * cevFundSol σ α t x η) atTop
      (𝓝 (((1 / (2 * t)) * (2 * t) ^ (-fellerNu α) * Real.exp (-fellerCoord σ α x / (2 * t)) /
        Real.Gamma (fellerNu α + 1)) *
        ((2 / (σ ^ 2 * (α - 1))) * (σ ^ 2 * (1 - α) ^ 2) ^ (-fellerNu α)))) := by
  set ξx := fellerCoord σ α x
  have hξx : 0 < ξx := fellerCoord_pos hσ hα.ne' hx
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (by linarith))
  have hlim := ((tendsto_fellerFundSol_div_rpow_nhdsGT_zero_of_one_lt hα ht hξx).comp
    (tendsto_fellerCoord_atTop_of_one_lt hσ hα)).mul_const
    ((2 / (σ ^ 2 * (α - 1))) * (σ ^ 2 * (1 - α) ^ 2) ^ (-fellerNu α))
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun η hη ↦ ?_)
  have hyη : 0 < fellerCoord σ α η := fellerCoord_pos hσ hα.ne' hη
  have hcancel : fellerCoord σ α η ^ fellerNu α * |deriv (fellerCoord σ α) η| * η ^ (2 * α) =
      (2 / (σ ^ 2 * (α - 1))) * (σ ^ 2 * (1 - α) ^ 2) ^ (-fellerNu α) := by
    have hpow_neg1 : 2 * (1 - α) * fellerNu α = -1 := by
      rw [fellerNu_def]; field_simp [(by linarith : 1 - α ≠ 0)]
    rw [fellerCoord_def, Real.div_rpow (Real.rpow_nonneg hη.le _) hA.le, ← Real.rpow_mul hη.le,
      hpow_neg1, abs_deriv_fellerCoord hσ hα.ne' hη, abs_of_neg (by linarith : 1 - α < 0), neg_sub,
      div_eq_mul_inv (η ^ (-1 : ℝ)), ← Real.rpow_neg hA.le]
    calc (η ^ (-1 : ℝ) * (σ ^ 2 * (1 - α) ^ 2) ^ (-fellerNu α)) *
          ((2 / (σ ^ 2 * (α - 1))) * η ^ (1 - 2 * α)) * η ^ (2 * α)
        = (η ^ (-1 : ℝ) * η ^ (1 - 2 * α) * η ^ (2 * α)) *
            ((2 / (σ ^ 2 * (α - 1))) * (σ ^ 2 * (1 - α) ^ 2) ^ (-fellerNu α)) := by ring
      _ = _ := by rw [← Real.rpow_add hη, ← Real.rpow_add hη,
          show (-1 : ℝ) + (1 - 2 * α) + 2 * α = 0 by ring, Real.rpow_zero, one_mul]
  dsimp only [Function.comp_def, ξx]
  rw [cevFundSol_def, ← hcancel]
  field_simp [(Real.rpow_pos_of_pos hyη _).ne']

/-- For $\alpha > 1$, $\bar{\mathcal{E}}_\alpha(t, x; \eta) \to 0$ as $\eta \to +\infty$. -/
theorem tendsto_cevFundSol_atTop_eta_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    Tendsto (fun η ↦ cevFundSol σ α t x η) atTop (𝓝 0) := by
  have hprod := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α)).mul
    (tendsto_cevFundSol_mul_rpow_atTop_eta_of_one_lt hσ hα ht hx)
  rw [zero_mul] at hprod
  refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun η hη ↦ ?_)
  rw [Real.rpow_neg hη.le, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hη _).ne', one_mul]

/-! ### 5. Exact $\eta$-Integrals, First Moment, and Convolution `\eqref{SolE}` -/

private lemma fellerCoord_jacobian_factor {σ α η : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hη : 0 < η) :
    |deriv (fellerCoord σ α) η| =
      (σ ^ 2 * (1 - α) ^ 2)⁻¹ * (|2 * (1 - α)| * η ^ (2 * (1 - α) - 1)) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [abs_deriv_fellerCoord hσ hα hη, abs_mul, Nat.abs_ofNat,
    show 2 * (1 - α) - 1 = 1 - 2 * α by ring, ← sq_abs (1 - α)]
  field_simp [hσ.ne', abs_ne_zero.mpr h1]

/-- Change-of-variables integrability equivalence along $y = y(\eta)$ on $(0, \infty)$. -/
theorem integrableOn_comp_fellerCoord_mul_abs_deriv_iff {σ α : ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (g : ℝ → ℝ) :
    IntegrableOn (fun η ↦ g (fellerCoord σ α η) * |deriv (fellerCoord σ α) η|) (Ioi 0) ↔
      IntegrableOn g (Ioi 0) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  set c := (σ ^ 2 * (1 - α) ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1))
  have hcongr : IntegrableOn (fun η ↦ g (fellerCoord σ α η) * |deriv (fellerCoord σ α) η|) (Ioi 0) ↔
      IntegrableOn (fun η ↦ (|2 * (1 - α)| * η ^ (2 * (1 - α) - 1)) •
        (c * g (c * η ^ (2 * (1 - α))))) (Ioi 0) :=
    integrableOn_congr_fun (fun η (hη : 0 < η) ↦ by
      rw [fellerCoord_def, fellerCoord_jacobian_factor hσ hα hη, div_eq_inv_mul, smul_eq_mul]; ring)
      measurableSet_Ioi
  have hmul := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0 hc
  rw [mul_zero] at hmul
  rw [hcongr, MeasureTheory.integrableOn_Ioi_comp_rpow_iff (fun z ↦ c * g (c * z))
    (mul_ne_zero two_ne_zero h1), ← hmul]
  exact ⟨fun h ↦ IntegrableOn.congr_fun (h.const_mul c⁻¹) (fun z _ ↦ by simp [hc.ne'])
    measurableSet_Ioi, fun h ↦ h.const_mul c⟩

/-- Change-of-variables integral formula along $y = y(\eta)$ on $(0, \infty)$. -/
theorem integral_comp_fellerCoord_mul_abs_deriv {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (g : ℝ → ℝ) :
    ∫ η in Ioi 0, g (fellerCoord σ α η) * |deriv (fellerCoord σ α) η| = ∫ y in Ioi 0, g y := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  set c := (σ ^ 2 * (1 - α) ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1))
  calc ∫ η in Ioi 0, g (fellerCoord σ α η) * |deriv (fellerCoord σ α) η|
      = ∫ η in Ioi 0, (|2 * (1 - α)| * η ^ (2 * (1 - α) - 1)) •
          (c * g (c * η ^ (2 * (1 - α)))) :=
        setIntegral_congr_fun measurableSet_Ioi fun η (hη : 0 < η) ↦ by
          rw [fellerCoord_def, fellerCoord_jacobian_factor hσ hα hη, div_eq_inv_mul, smul_eq_mul]
          ring
    _ = ∫ z in Ioi 0, c * g (c * z) :=
        MeasureTheory.integral_comp_rpow_Ioi (fun z ↦ c * g (c * z)) (mul_ne_zero two_ne_zero h1)
    _ = ∫ y in Ioi 0, g y := by
        rw [integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi g 0 hc, mul_zero,
          smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- $\eta \mapsto \bar{\mathcal{E}}_\alpha(t, x; \eta)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_cevFundSol_eta {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht : 0 < t) (hx : 0 < x) :
    IntegrableOn (fun η ↦ cevFundSol σ α t x η) (Ioi 0) := by
  simp_rw [cevFundSol_def]
  rw [integrableOn_comp_fellerCoord_mul_abs_deriv_iff hσ hα
    (fun y ↦ fellerFundSol α t y (fellerCoord σ α x))]
  exact integrableOn_fellerFundSol_Ioi hα ht (fellerCoord_pos hσ hα hx)

/-- For $\alpha > 1$, $\int_0^\infty \bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta = 1$. -/
theorem integral_cevFundSol_Ioi_eta_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, cevFundSol σ α t x η = 1 := by
  simp_rw [cevFundSol_def]
  rw [integral_comp_fellerCoord_mul_abs_deriv hσ hα.ne'
    (fun y ↦ fellerFundSol α t y (fellerCoord σ α x))]
  exact integral_fellerFundSol_Ioi_of_one_lt hα ht (fellerCoord_pos hσ hα.ne' hx)

/-- For $\alpha < 1$, $\int_0^\infty \bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta =
P(-\nu, y(x)/(2t))$. -/
theorem integral_cevFundSol_Ioi_eta_of_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, cevFundSol σ α t x η =
      TauCeti.regularizedGamma (-fellerNu α) (fellerCoord σ α x / (2 * t)) := by
  simp_rw [cevFundSol_def]
  rw [integral_comp_fellerCoord_mul_abs_deriv hσ hα.ne
    (fun y ↦ fellerFundSol α t y (fellerCoord σ α x)),
    integral_fellerFundSol_Ioi_of_lt_one hα ht (fellerCoord_pos hσ hα.ne hx),
    TauCeti.regularizedGamma_eq_div]

/-- For $\alpha < 1$, $\int_0^\infty \bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta < 1$. -/
theorem integral_cevFundSol_Ioi_eta_lt_one_of_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, cevFundSol σ α t x η < 1 := by
  rw [integral_cevFundSol_Ioi_eta_of_lt_one hσ hα ht hx]; exact TauCeti.regularizedGamma_lt_one _ _

/-- For all $\alpha \ne 1$, $\int_0^\infty \bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta \le 1$. -/
theorem integral_cevFundSol_Ioi_eta_le_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, cevFundSol σ α t x η ≤ 1 := by
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · exact (integral_cevFundSol_Ioi_eta_lt_one_of_lt_one hσ hlt ht hx).le
  · exact (integral_cevFundSol_Ioi_eta_of_one_lt hσ hgt ht hx).le

/-- Duality identity: $\eta\,\bar{\mathcal{E}}_\alpha(t, x; \eta) =
x\,\mathcal{E}_{2 - \alpha}(t, y(\eta); y(x))\,|dy/d\eta|$. -/
theorem mul_cevFundSol_eq_mul_fellerFundSol_two_sub {σ α t x η : ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (hx : 0 < x) (hη : 0 < η) :
    η * cevFundSol σ α t x η =
      x * (fellerFundSol (2 - α) t (fellerCoord σ α η) (fellerCoord σ α x) *
        |deriv (fellerCoord σ α) η|) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero h1)
  have hnu : fellerNu (2 - α) = -fellerNu α := by
    rw [fellerNu_def, fellerNu_def, show 1 - (2 - α) = -(1 - α) by ring]; field_simp [h1]
  have hratio : (fellerCoord σ α η / fellerCoord σ α x) ^ fellerNu α = x / η := by
    have hdiv : fellerCoord σ α η / fellerCoord σ α x = (η / x) ^ (2 * (1 - α)) := by
      rw [fellerCoord_def, fellerCoord_def, div_div_div_cancel_right₀ hA.ne',
        Real.div_rpow hη.le hx.le]
    rw [hdiv, ← Real.rpow_mul (div_nonneg hη.le hx.le),
      show 2 * (1 - α) * fellerNu α = -1 by rw [fellerNu_def]; field_simp [h1],
      Real.rpow_neg_one, inv_div]
  have hpow : (fellerCoord σ α η / fellerCoord σ α x) ^ (fellerNu α / 2) =
      (x / η) * (fellerCoord σ α η / fellerCoord σ α x) ^ (fellerNu (2 - α) / 2) := by
    rw [← hratio, hnu, ← Real.rpow_add (div_pos (fellerCoord_pos hσ hα hη)
      (fellerCoord_pos hσ hα hx))]; congr 1; ring
  rw [cevFundSol_def, fellerFundSol_def, fellerFundSol_def, hpow, hnu, abs_neg]
  field_simp [hη.ne']

/-- $\eta \mapsto \eta\,\bar{\mathcal{E}}_\alpha(t, x; \eta)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_mul_cevFundSol_eta {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht : 0 < t) (hx : 0 < x) :
    IntegrableOn (fun η ↦ η * cevFundSol σ α t x η) (Ioi 0) :=
  IntegrableOn.congr_fun
    (((integrableOn_comp_fellerCoord_mul_abs_deriv_iff hσ hα
      (fun y ↦ fellerFundSol (2 - α) t y (fellerCoord σ α x))).mpr
      (integrableOn_fellerFundSol_Ioi (α := 2 - α) (fun h ↦ hα (by linarith)) ht
        (fellerCoord_pos hσ hα hx))).const_mul x)
    (fun η (hη : 0 < η) ↦ (mul_cevFundSol_eq_mul_fellerFundSol_two_sub hσ hα hx hη).symm)
    measurableSet_Ioi

/-- For $\alpha < 1$, $\int_0^\infty \eta\,\bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta = x$. -/
theorem integral_mul_cevFundSol_Ioi_eta_of_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, η * cevFundSol σ α t x η = x := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun η (hη : 0 < η) ↦ mul_cevFundSol_eq_mul_fellerFundSol_two_sub hσ hα.ne hx hη),
    integral_const_mul, integral_comp_fellerCoord_mul_abs_deriv hσ hα.ne
      (fun y ↦ fellerFundSol (2 - α) t y (fellerCoord σ α x)),
    integral_fellerFundSol_Ioi_of_one_lt (by linarith) ht (fellerCoord_pos hσ hα.ne hx), mul_one]

/-- For $\alpha > 1$, $\int_0^\infty \eta\,\bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta =
x\,P(\nu, y(x)/(2t))$. -/
theorem integral_mul_cevFundSol_Ioi_eta_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, η * cevFundSol σ α t x η =
      x * TauCeti.regularizedGamma (fellerNu α) (fellerCoord σ α x / (2 * t)) := by
  have hnu : -fellerNu (2 - α) = fellerNu α := by
    rw [fellerNu_def, fellerNu_def, show 1 - (2 - α) = -(1 - α) by ring]
    field_simp [(by linarith : 1 - α ≠ 0)]
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun η (hη : 0 < η) ↦ mul_cevFundSol_eq_mul_fellerFundSol_two_sub hσ hα.ne' hx hη),
    integral_const_mul, integral_comp_fellerCoord_mul_abs_deriv hσ hα.ne'
      (fun y ↦ fellerFundSol (2 - α) t y (fellerCoord σ α x)),
    integral_fellerFundSol_Ioi_of_lt_one (by linarith) ht (fellerCoord_pos hσ hα.ne' hx),
    hnu, TauCeti.regularizedGamma_eq_div]

/-- For $\alpha > 1$, $\int_0^\infty \eta\,\bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta < x$. -/
theorem integral_mul_cevFundSol_Ioi_eta_lt_self_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, η * cevFundSol σ α t x η < x := by
  rw [integral_mul_cevFundSol_Ioi_eta_of_one_lt hσ hα ht hx]
  exact mul_lt_of_lt_one_right hx (TauCeti.regularizedGamma_lt_one _ _)

/-- For all $\alpha \ne 1$,
$\int_0^\infty \eta\,\bar{\mathcal{E}}_\alpha(t, x; \eta)\,d\eta \le x$. -/
theorem integral_mul_cevFundSol_Ioi_eta_le_self {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, η * cevFundSol σ α t x η ≤ x := by
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · exact (integral_mul_cevFundSol_Ioi_eta_of_lt_one hσ hlt ht hx).le
  · exact (integral_mul_cevFundSol_Ioi_eta_lt_self_of_one_lt hσ hgt ht hx).le

/-- Uniform-in-$x$ bound for $\alpha > 1$: $\int_0^\infty \eta\,\bar{\mathcal{E}}_\alpha(t, x; \eta)
\,d\eta \le (2\nu^2 / (\sigma^2 t))^\nu / \Gamma(\nu + 1)$. -/
theorem integral_mul_cevFundSol_Ioi_eta_le_const_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    ∫ η in Ioi 0, η * cevFundSol σ α t x η ≤
      (2 * fellerNu α ^ 2 / (σ ^ 2 * t)) ^ fellerNu α / Real.Gamma (fellerNu α + 1) := by
  set ν := fellerNu α
  have hν : 0 < ν := fellerNu_pos hα
  set z := fellerCoord σ α x / (2 * t)
  have hz : 0 < z := div_pos (fellerCoord_pos hσ hα.ne' hx) (by positivity)
  have hgam : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hint_le : TauCeti.lowerIncompleteGamma ν z ≤ z ^ ν / ν := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hz.le]
    refine (intervalIntegral.integral_mono_on hz.le
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 z)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun u hu ↦
        mul_le_of_le_one_right (Real.rpow_nonneg hu.1 _)
          (Real.exp_le_one_iff.mpr (by linarith [hu.1]))).trans_eq ?_
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : ν - 1 + 1 ≠ 0),
      sub_zero, sub_add_cancel]
  have hreg_le : TauCeti.regularizedGamma ν z ≤ z ^ ν / Real.Gamma (ν + 1) := by
    rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hν.ne']
    exact (div_le_div_of_nonneg_right hint_le hgam.le).trans_eq (by ring)
  have hxz : x * z ^ ν = (2 * ν ^ 2 / (σ ^ 2 * t)) ^ ν := by
    have hz_eq : z = (2 * ν ^ 2 / (σ ^ 2 * t)) * x ^ (-1 / ν) := by
      dsimp only [z]; rw [fellerCoord_eq_nu_form hα.ne']; ring
    rw [hz_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
      show (-1 / ν) * ν = (-1 : ℝ) by field_simp [hν.ne'], Real.rpow_neg_one]
    linear_combination (2 * ν ^ 2 / (σ ^ 2 * t)) ^ ν * (mul_inv_cancel₀ hx.ne')
  rw [integral_mul_cevFundSol_Ioi_eta_of_one_lt hσ hα ht hx]
  exact (mul_le_mul_of_nonneg_left hreg_le hx.le).trans_eq (by rw [← hxz]; ring)

/-- CEV convolution solution operator `\eqref{SolE}`. -/
noncomputable def cevConvolutionSol (σ α : ℝ) (Φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ η in Ioi 0, Φ η * cevFundSol σ α t x η

/-- Unfolding formula for `cevConvolutionSol`. -/
theorem cevConvolutionSol_def (σ α : ℝ) (Φ : ℝ → ℝ) (t x : ℝ) :
    cevConvolutionSol σ α Φ t x = ∫ η in Ioi 0, Φ η * cevFundSol σ α t x η := by rfl

@[simp, grind =]
theorem cevConvolutionSol_apply (σ α : ℝ) (Φ : ℝ → ℝ) (t x : ℝ) :
    cevConvolutionSol σ α Φ t x = ∫ η in Ioi 0, Φ η * cevFundSol σ α t x η := by rfl

private lemma nonneg_of_abs_le_linear {Φ : ℝ → ℝ} {A B : ℝ}
    (hΦ : ∀ η > 0, |Φ η| ≤ A + B * η) : 0 ≤ A ∧ 0 ≤ B := by
  have hB : 0 ≤ B := by
    by_contra hlt; push Not at hlt
    have h1 := (abs_nonneg (Φ ((|A| + 1) / (-B)))).trans
      (hΦ _ (div_pos (by positivity) (neg_pos.mpr hlt)))
    have h2 : B * ((|A| + 1) / (-B)) = -(|A| + 1) := by field_simp [hlt.ne]
    linarith [le_abs_self A]
  have hA : 0 ≤ A := by
    by_contra hlt; push Not at hlt
    rcases eq_or_lt_of_le hB with rfl | hBp
    · linarith [(abs_nonneg (Φ 1)).trans (hΦ 1 one_pos)]
    · have h1 := (abs_nonneg (Φ ((-A) / (2 * B)))).trans
        (hΦ _ (div_pos (neg_pos.mpr hlt) (by positivity)))
      have h2 : B * ((-A) / (2 * B)) = (-A) / 2 := by field_simp [hBp.ne']
      linarith
  exact ⟨hA, hB⟩

/-- Measurable linearly growing data $\Phi$ is integrable against $\bar{\mathcal{E}}_\alpha$. -/
theorem integrableOn_mul_cevFundSol_of_linearGrowth {σ α t x A B : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht : 0 < t) (hx : 0 < x)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioi 0)))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    IntegrableOn (fun η ↦ Φ η * cevFundSol σ α t x η) (Ioi 0) := by
  have hdom := ((integrableOn_cevFundSol_eta hσ hα ht hx).const_mul A).add
    ((integrableOn_mul_cevFundSol_eta hσ hα ht hx).const_mul B)
  have hmeas : AEStronglyMeasurable (fun η ↦ cevFundSol σ α t x η) (volume.restrict (Ioi 0)) := by
    have hm : Measurable (fun η ↦ fellerFundSol α t (fellerCoord σ α η) (fellerCoord σ α x) *
        ((2 / (σ ^ 2 * |1 - α|)) * η ^ (1 - 2 * α))) := by
      simp_rw [fellerFundSol_def, fellerCoord_def]; fun_prop [Real.measurable_besselI]
    exact hm.aestronglyMeasurable.congr (ae_restrict_mem measurableSet_Ioi |>.mono fun η hη ↦ by
      dsimp only; rw [cevFundSol_def, abs_deriv_fellerCoord hσ hα hη])
  refine hdom.mono' (hΦ_meas.mul hmeas) (ae_restrict_mem measurableSet_Ioi |>.mono fun η hη ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cevFundSol_pos hσ hα ht hx hη)]
  exact (mul_le_mul_of_nonneg_right (hΦ_bound η hη)
    (cevFundSol_pos hσ hα ht hx hη).le).trans_eq (by ring)

private lemma abs_cevConvolutionSol_le_integral_combo {σ α t x A B : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht : 0 < t) (hx : 0 < x)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioi 0)))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    |cevConvolutionSol σ α Φ t x| ≤
      A * (∫ η in Ioi 0, cevFundSol σ α t x η) +
        B * (∫ η in Ioi 0, η * cevFundSol σ α t x η) := by
  have hint := integrableOn_mul_cevFundSol_of_linearGrowth hσ hα ht hx hΦ_meas hΦ_bound
  have h1 := integrableOn_cevFundSol_eta hσ hα ht hx
  have h2 := integrableOn_mul_cevFundSol_eta hσ hα ht hx
  calc |cevConvolutionSol σ α Φ t x|
      = ‖∫ η in Ioi 0, Φ η * cevFundSol σ α t x η‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ η in Ioi 0, ‖Φ η * cevFundSol σ α t x η‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ η in Ioi 0, (A * cevFundSol σ α t x η + B * (η * cevFundSol σ α t x η)) := by
        refine setIntegral_mono_on hint.norm ((h1.const_mul A).add (h2.const_mul B))
          measurableSet_Ioi fun η (hη : 0 < η) ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cevFundSol_pos hσ hα ht hx hη)]
        exact (mul_le_mul_of_nonneg_right (hΦ_bound η hη)
          (cevFundSol_pos hσ hα ht hx hη).le).trans_eq (by ring)
    _ = A * (∫ η in Ioi 0, cevFundSol σ α t x η) +
          B * (∫ η in Ioi 0, η * cevFundSol σ α t x η) := by
        rw [integral_add (h1.const_mul A) (h2.const_mul B), integral_const_mul, integral_const_mul]

/-- Linear-growth bound $|U(t, x)| \le A + B x$ for `cevConvolutionSol` across $\alpha \ne 1$. -/
theorem abs_cevConvolutionSol_le_of_linearGrowth {σ α t x A B : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≠ 1) (ht : 0 < t) (hx : 0 < x)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioi 0)))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    |cevConvolutionSol σ α Φ t x| ≤ A + B * x := by
  obtain ⟨hA, hB⟩ := nonneg_of_abs_le_linear hΦ_bound
  refine (abs_cevConvolutionSol_le_integral_combo hσ hα ht hx hΦ_meas hΦ_bound).trans ?_
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (integral_cevFundSol_Ioi_eta_le_one hσ hα ht hx) hA)
    (mul_le_mul_of_nonneg_left (integral_mul_cevFundSol_Ioi_eta_le_self hσ hα ht hx) hB)).trans_eq
    (by ring)

/-- For $\alpha > 1$, the convolution of constant data $\Phi \equiv 1$ equals $1$. -/
theorem cevConvolutionSol_const_one_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    cevConvolutionSol σ α (fun _ ↦ 1) t x = 1 := by
  rw [cevConvolutionSol_def]
  simpa only [one_mul] using integral_cevFundSol_Ioi_eta_of_one_lt hσ hα ht hx

/-- For $\alpha < 1$, the convolution of $\Phi \equiv 1$ equals $P(-\nu, y(x)/(2t))$. -/
theorem cevConvolutionSol_const_one_of_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    cevConvolutionSol σ α (fun _ ↦ 1) t x =
      TauCeti.regularizedGamma (-fellerNu α) (fellerCoord σ α x / (2 * t)) := by
  rw [cevConvolutionSol_def]
  simpa only [one_mul] using integral_cevFundSol_Ioi_eta_of_lt_one hσ hα ht hx

/-- For $\alpha < 1$, the convolution of identity payoff $\Phi(\eta) = \eta$ reproduces $x$. -/
theorem cevConvolutionSol_id_of_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    cevConvolutionSol σ α (fun η ↦ η) t x = x :=
  integral_mul_cevFundSol_Ioi_eta_of_lt_one hσ hα ht hx

/-- For $\alpha > 1$, the convolution of $\Phi(\eta) = \eta$ equals $x\,P(\nu, y(x)/(2t))$. -/
theorem cevConvolutionSol_id_eq_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    cevConvolutionSol σ α (fun η ↦ η) t x =
      x * TauCeti.regularizedGamma (fellerNu α) (fellerCoord σ α x / (2 * t)) :=
  integral_mul_cevFundSol_Ioi_eta_of_one_lt hσ hα ht hx

/-- For $\alpha > 1$, the convolution of identity payoff $\Phi(\eta) = \eta$ is strictly $< x$. -/
theorem cevConvolutionSol_id_of_one_lt {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    cevConvolutionSol σ α (fun η ↦ η) t x < x :=
  integral_mul_cevFundSol_Ioi_eta_lt_self_of_one_lt hσ hα ht hx

/-- **Uniform spatial boundedness for $\alpha > 1$**: For fixed $t > 0$ and measurable
$|\Phi(\eta)| \le A + B\eta$, `cevConvolutionSol σ α Φ t x` is uniformly bounded in $x > 0$. -/
theorem cevConvolutionSol_bdd_of_one_lt {σ α t x A B : ℝ} {Φ : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x)
    (hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioi 0)))
    (hΦ_bound : ∀ η > 0, |Φ η| ≤ A + B * η) :
    |cevConvolutionSol σ α Φ t x| ≤
      A + B * ((2 * fellerNu α ^ 2 / (σ ^ 2 * t)) ^ fellerNu α / Real.Gamma (fellerNu α + 1)) := by
  obtain ⟨_, hB⟩ := nonneg_of_abs_le_linear hΦ_bound
  refine (abs_cevConvolutionSol_le_integral_combo hσ hα.ne' ht hx hΦ_meas hΦ_bound).trans ?_
  rw [integral_cevFundSol_Ioi_eta_of_one_lt hσ hα ht hx, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (integral_mul_cevFundSol_Ioi_eta_le_const_of_one_lt hσ hα ht hx) hB) A

end Papers.arxiv_2501_18721
