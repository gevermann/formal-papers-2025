module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11770.FokkerPlanckDistances
public import Papers.arxiv_2503_11770.LinearLimit

import Mathlib.Analysis.Calculus.MeanValue

/-!
# High-Dimensional Cutoff Phenomenon for Fast Diffusion and Porous Medium Equations

Formalization of the main cutoff theorems (Theorems `\label{th:main}` and `\label{th:fixed_exp}`,
and Section `\label{sec:initialdata}` for polynomial initial ball radii $r\,d^\theta$) of
Djalil Chafaï, Max Fathi, and Nikita Simonov, *On the cutoff phenomenon for fast diffusion and
porous medium equations* (`arXiv:2503.11770`), Sections 1, 3, and 4, proved under standard Lean
axioms.

## Main declarations

- Elementary dilation & second-order entropy cancellation bounds: `one_sub_rpow_bounds`,
  `one_sub_rpow_two_α_sub_one_bounds`, `entropy_cancellation_bounds`, `entropy_cancellation_lower`,
  `sSup_add_mul_norm_sq_closedBall`.
- Exact closed-ball suprema along `fpSolution`: `sSup_wassersteinSq_fpSolution_fixedAlpha`,
  `sSup_tsallisRelEntropy_fpSolution_fixedAlpha`, `sSup_relFisherInfo_fpSolution_fixedAlpha`,
  `sSup_wassersteinSq_fpSolution_fixedExponent`,
  `sSup_tsallisRelEntropy_fpSolution_fixedExponent`, `sSup_relFisherInfo_fpSolution_fixedExponent`.
- Main cutoff theorems:
  - `cutoff_generalRadiusExponent_fixedAlpha` & `cutoff_fixedAlpha` (`\label{th:main}`): cutoff at
    critical time $\max(\alpha/2, \theta)\log d$ ($\frac{\max(1, \alpha)}{2}\log d$ when
    $\theta = 1/2$) for fixed $\alpha \in (0, 1/2) \cup (1/2, \infty)$ across $W_2^2$,
    $\mathrm{H}_m$, and $\mathrm{I}_m$.
  - `cutoff_generalRadiusExponent_fixedExponent` & `cutoff_fixedExponent` (`\label{th:fixed_exp}`):
    cutoff at critical time $\theta\log d$ ($\frac{1}{2}\log d$ when $\theta = 1/2$) for fixed
    $m > 1$ across $W_2^2$, $\mathrm{H}_m$, and $\mathrm{I}_m$.
- Joint intended-domain non-vacuity witness: `cutoff_witness_d3_alpha1`.
-/

@[expose] public section

public noncomputable section

open Asymptotics Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_11770

/-! ### Elementary dilation bounds and second-order entropy cancellation -/

/-- First-order Taylor envelope for $1 - (1 - u)^\alpha$ on $u \in (0, 1/2]$ and $\alpha > 0$. -/
theorem one_sub_rpow_bounds {u α : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) (hα : 0 < α) :
    α * min 1 ((1 / 2 : ℝ) ^ (α - 1)) * u ≤ 1 - (1 - u) ^ α ∧
      1 - (1 - u) ^ α ≤ α * max 1 ((1 / 2 : ℝ) ^ (α - 1)) * u := by
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ge : 1 / 2 ≤ 1 - u := by linarith
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) u,
      HasDerivAt (fun x : ℝ ↦ (1 - x) ^ α) (-α * (1 - s) ^ (α - 1)) s := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd := HasDerivAt.rpow_const (p := α)
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) (Or.inl hs1.ne')
    refine hd.congr_deriv ?_
    dsimp only [Pi.sub_apply, id_eq]; ring
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ α) (Icc 0 u) :=
    ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
      Or.inl (by linarith [hs.2])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (1 - x) ^ α)
    (fun x ↦ -α * (1 - x) ^ (α - 1)) hu0 hcont hderiv
  have h1ξ_pos : 0 < 1 - ξ := by linarith [hξ.2]
  have h1ξ_ge : 1 / 2 ≤ 1 - ξ := by linarith [hξ.2]
  have hpow_le : (1 - ξ) ^ (α - 1) ≤ max 1 ((1 / 2 : ℝ) ^ (α - 1)) := by
    rcases le_or_gt 1 α with hα1 | hα1
    · exact le_trans (Real.rpow_le_one h1ξ_pos.le (by linarith [hξ.1]) (sub_nonneg.mpr hα1))
        (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) h1ξ_ge (sub_nonpos.mpr hα1.le))
        (le_max_right _ _)
  have hpow_ge : min 1 ((1 / 2 : ℝ) ^ (α - 1)) ≤ (1 - ξ) ^ (α - 1) := by
    rcases le_or_gt 1 α with hα1 | hα1
    · exact le_trans (min_le_right _ _)
        (Real.rpow_le_rpow (by norm_num) h1ξ_ge (sub_nonneg.mpr hα1))
    · exact le_trans (min_le_left _ _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1ξ_pos (by linarith [hξ.1])
          (sub_nonpos.mpr hα1.le))
  have heq : 1 - (1 - u) ^ α = α * (1 - ξ) ^ (α - 1) * u := by
    rw [sub_zero, sub_zero, Real.one_rpow, eq_div_iff hu0.ne'] at hslope
    linarith
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge hα.le) hu0.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hα.le) hu0.le⟩

/-- Sign-uniform linear envelope for $\frac{\alpha}{2\alpha - 1}(1 - (1 - u)^{2\alpha - 1})$ on
$u \in (0, 1/2]$ and $\alpha \in (0, 1/2) \cup (1/2, \infty)$. -/
theorem one_sub_rpow_two_α_sub_one_bounds {u α : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) (hα : 0 < α) (h2α : 2 * α - 1 ≠ 0) :
    0 ≤ (α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) ∧
      (α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) ≤
        α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u := by
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ge : 1 / 2 ≤ 1 - u := by linarith
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) u,
      HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (2 * α - 1))
        (-(2 * α - 1) * (1 - s) ^ (2 * α - 2)) s := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd := HasDerivAt.rpow_const (p := 2 * α - 1)
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) (Or.inl hs1.ne')
    refine hd.congr_deriv ?_
    dsimp only [Pi.sub_apply, id_eq]
    rw [show 2 * α - 1 - 1 = 2 * α - 2 by ring]; ring
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (2 * α - 1)) (Icc 0 u) :=
    ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
      Or.inl (by linarith [hs.2])
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ (1 - x) ^ (2 * α - 1))
    (fun x ↦ -(2 * α - 1) * (1 - x) ^ (2 * α - 2)) hu0 hcont hderiv
  have h1ξ_pos : 0 < 1 - ξ := by linarith [hξ.2]
  have h1ξ_ge : 1 / 2 ≤ 1 - ξ := by linarith [hξ.2]
  have hval : (α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) =
      α * (1 - ξ) ^ (2 * α - 2) * u := by
    rw [sub_zero, sub_zero, Real.one_rpow, eq_div_iff hu0.ne'] at hslope
    have h1 : 1 - (1 - u) ^ (2 * α - 1) = (2 * α - 1) * (1 - ξ) ^ (2 * α - 2) * u := by
      linarith
    calc
      (α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) =
          (α * ((1 - ξ) ^ (2 * α - 2) * u)) * (2 * α - 1) / (2 * α - 1) := by rw [h1]; ring
      _ = α * (1 - ξ) ^ (2 * α - 2) * u := by
          rw [mul_div_cancel_right₀ _ (b := 2 * α - 1) h2α]; ring
  rw [hval]
  refine ⟨by positivity, ?_⟩
  have hpow_le : (1 - ξ) ^ (2 * α - 2) ≤ max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) := by
    rcases le_or_gt 0 (2 * α - 2) with he | he
    · exact le_trans (Real.rpow_le_one h1ξ_pos.le (by linarith [hξ.1]) he) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) h1ξ_ge he.le) (le_max_right _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hα.le) hu0.le

/-- Second-order upper bound for the relative-entropy dilation combination
$g(u) = \frac{\alpha}{2\alpha - 1}(1 - (1 - u)^{2\alpha - 1}) + \frac{(1 - u)^{2\alpha} - 1}{2}$
(`\eqref{inequality-hm}`). -/
theorem entropy_cancellation_bounds {u α : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) (hα : 0 < α) (h2α : 2 * α - 1 ≠ 0) :
    let g := (α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) + ((1 - u) ^ (2 * α) - 1) / 2
    0 ≤ g ∧ g ≤ α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u ^ 2 := by
  intro g
  set f : ℝ → ℝ := fun x ↦
    (α / (2 * α - 1)) * (1 - (1 - x) ^ (2 * α - 1)) + ((1 - x) ^ (2 * α) - 1) / 2
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) u, HasDerivAt f (α * s * (1 - s) ^ (2 * α - 2)) s := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd1 := HasDerivAt.rpow_const (p := 2 * α - 1)
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) (Or.inl hs1.ne')
    have hd2 := HasDerivAt.rpow_const (p := 2 * α)
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) (Or.inl hs1.ne')
    have hd := (((hd1.const_sub 1).const_mul (α / (2 * α - 1))).add
      ((hd2.sub_const 1).div_const 2))
    refine hd.congr_deriv ?_
    dsimp only [Pi.sub_apply, id_eq]
    set c := (1 - s) ^ (2 * α - 2)
    have hsplit : (1 - s) ^ (2 * α - 1 - 1) = c := by dsimp only [c]; congr 1; ring
    have hsplit2 : (1 - s) ^ (2 * α - 1) = (1 - s) * c := by
      dsimp only [c]
      conv_lhs => rw [show 2 * α - 1 = 1 + (2 * α - 2) by ring, Real.rpow_add hs1, Real.rpow_one]
    rw [hsplit, hsplit2]
    calc
      α / (2 * α - 1) * -((0 - 1) * (2 * α - 1) * c) + (0 - 1) * (2 * α) * ((1 - s) * c) / 2
      _ = (α * c) * ((2 * α - 1) / (2 * α - 1)) - α * (1 - s) * c := by ring
      _ = α * c - α * (1 - s) * c := by rw [div_self h2α, mul_one]
      _ = α * s * c := by ring
  have hcont : ContinuousOn f (Icc 0 u) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (2 * α - 1)) (Icc 0 u) :=
      ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.2])
    have h2 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (2 * α)) (Icc 0 u) :=
      ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.2])
    exact (continuousOn_const.mul (continuousOn_const.sub h1)).add
      ((h2.sub continuousOn_const).div_const 2)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f
    (fun s ↦ α * s * (1 - s) ^ (2 * α - 2)) hu0 hcont hderiv
  have h1ξ_pos : 0 < 1 - ξ := by linarith [hξ.2]
  have h1ξ_ge : 1 / 2 ≤ 1 - ξ := by linarith [hξ.2]
  have hg_eq : g = α * ξ * (1 - ξ) ^ (2 * α - 2) * u := by
    change f u = _
    rw [hf0, sub_zero, sub_zero, eq_div_iff hu0.ne'] at hslope
    exact hslope.symm
  rw [hg_eq]
  refine ⟨by have := hξ.1.le; positivity, ?_⟩
  have hpow_le : (1 - ξ) ^ (2 * α - 2) ≤ max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) := by
    rcases le_or_gt 0 (2 * α - 2) with he | he
    · exact le_trans (Real.rpow_le_one h1ξ_pos.le (by linarith [hξ.1]) he) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num) h1ξ_ge he.le) (le_max_right _ _)
  have hξu : ξ ≤ u := hξ.2.le
  calc
    α * ξ * (1 - ξ) ^ (2 * α - 2) * u ≤
        α * u * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u := by
      have h1 : α * ξ * (1 - ξ) ^ (2 * α - 2) ≤ α * u * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hξu hα.le) hpow_le
          (Real.rpow_nonneg h1ξ_pos.le _) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hu0.le
    _ = α * max 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u ^ 2 := by ring

/-- Second-order lower bound $g(u) \ge \frac{\alpha}{8}\min(1, 2^{2 - 2\alpha}) u^2$ for the
relative-entropy dilation combination (`\eqref{inequality-hm}`). -/
theorem entropy_cancellation_lower {u α : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) (hα : 0 < α) (h2α : 2 * α - 1 ≠ 0) :
    (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u ^ 2 ≤
      (α / (2 * α - 1)) * (1 - (1 - u) ^ (2 * α - 1)) + ((1 - u) ^ (2 * α) - 1) / 2 := by
  set f : ℝ → ℝ := fun x ↦
    (α / (2 * α - 1)) * (1 - (1 - x) ^ (2 * α - 1)) + ((1 - x) ^ (2 * α) - 1) / 2
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) u, HasDerivAt f (α * s * (1 - s) ^ (2 * α - 2)) s := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd1 := HasDerivAt.rpow_const (p := 2 * α - 1)
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) (Or.inl hs1.ne')
    have hd2 := HasDerivAt.rpow_const (p := 2 * α)
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) (Or.inl hs1.ne')
    have hd := (((hd1.const_sub 1).const_mul (α / (2 * α - 1))).add
      ((hd2.sub_const 1).div_const 2))
    refine hd.congr_deriv ?_
    dsimp only [Pi.sub_apply, id_eq]
    set c := (1 - s) ^ (2 * α - 2)
    have hsplit : (1 - s) ^ (2 * α - 1 - 1) = c := by dsimp only [c]; congr 1; ring
    have hsplit2 : (1 - s) ^ (2 * α - 1) = (1 - s) * c := by
      dsimp only [c]
      conv_lhs => rw [show 2 * α - 1 = 1 + (2 * α - 2) by ring, Real.rpow_add hs1, Real.rpow_one]
    rw [hsplit, hsplit2]
    calc
      α / (2 * α - 1) * -((0 - 1) * (2 * α - 1) * c) + (0 - 1) * (2 * α) * ((1 - s) * c) / 2
      _ = (α * c) * ((2 * α - 1) / (2 * α - 1)) - α * (1 - s) * c := by ring
      _ = α * c - α * (1 - s) * c := by rw [div_self h2α, mul_one]
      _ = α * s * c := by ring
  have hcont : ContinuousOn f (Icc 0 u) := by
    have h1 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (2 * α - 1)) (Icc 0 u) :=
      ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.2])
    have h2 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (2 * α)) (Icc 0 u) :=
      ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.2])
    exact (continuousOn_const.mul (continuousOn_const.sub h1)).add
      ((h2.sub continuousOn_const).div_const 2)
  have hu2 : 0 < u / 2 := half_pos hu0
  have hlt2 : u / 2 < u := half_lt_self hu0
  have hmono : f 0 ≤ f (u / 2) := by
    obtain ⟨ζ, hζ, hsl⟩ := exists_hasDerivAt_eq_slope f
      (fun s ↦ α * s * (1 - s) ^ (2 * α - 2)) hu2
      (hcont.mono (Icc_subset_Icc_right (by linarith)))
      (fun s hs ↦ hderiv s ⟨hs.1, by linarith [hs.2]⟩)
    rw [hf0, sub_zero, sub_zero, eq_div_iff hu2.ne'] at hsl
    have h1ζ : 0 < 1 - ζ := by linarith [hζ.2]
    have hζ0 : 0 ≤ ζ := hζ.1.le
    nlinarith [mul_nonneg (mul_nonneg hα.le hζ0) (Real.rpow_nonneg h1ζ.le (2 * α - 2))]
  obtain ⟨η, hη, hsl2⟩ := exists_hasDerivAt_eq_slope f
    (fun s ↦ α * s * (1 - s) ^ (2 * α - 2)) hlt2
    (hcont.mono (Icc_subset_Icc_left (by linarith)))
    (fun s hs ↦ hderiv s ⟨by linarith [hs.1], hs.2⟩)
  rw [eq_div_iff (sub_pos.mpr hlt2).ne'] at hsl2
  have h1η_pos : 0 < 1 - η := by linarith [hη.2]
  have h1η_ge : 1 / 2 ≤ 1 - η := by linarith [hη.2]
  have hpow_η : min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) ≤ (1 - η) ^ (2 * α - 2) := by
    rcases le_or_gt 0 (2 * α - 2) with he | he
    · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow (by norm_num) h1η_ge he)
    · exact le_trans (min_le_left _ _)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1η_pos (by linarith [hη.1]) he.le)
  have hη_ge : u / 2 ≤ η := hη.1.le
  have hsub : u - u / 2 = u / 2 := by ring
  change f u ≥ _
  rw [hf0] at hmono
  have hmin_nn : 0 ≤ min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) := by positivity
  calc
    (α / 8) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2)) * u ^ 2 =
        (α * (u / 2) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2))) * (u / 2) / 2 := by ring
    _ ≤ (α * (u / 2) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2))) * (u / 2) := by
        have : 0 ≤ (α * (u / 2) * min 1 ((1 / 2 : ℝ) ^ (2 * α - 2))) * (u / 2) := by positivity
        linarith
    _ ≤ (α * η * (1 - η) ^ (2 * α - 2)) * (u - u / 2) := by
        rw [hsub]
        refine mul_le_mul_of_nonneg_right ?_ hu2.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hη_ge hα.le) hpow_η hmin_nn
          (mul_nonneg hα.le (hu2.le.trans hη_ge))
    _ = f u - f (u / 2) := hsl2
    _ ≤ f u := by linarith

/-- Exact evaluation of $\sup_{\|x_0\| \le R} (A + B \|x_0\|^2)$ on `EuclideanSpace ℝ (Fin d)`
for $d \ge 1, R \ge 0, B \ge 0$. -/
theorem sSup_add_mul_norm_sq_closedBall {d : ℕ} (hd : 1 ≤ d) (A : ℝ) {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) :
    sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧ y = A + B * ‖x₀‖ ^ 2} =
      A + B * R ^ 2 := by
  have hne : {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧ y = A + B * ‖x₀‖ ^ 2}.Nonempty :=
    ⟨A + B * ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2, 0, by simp [hR], rfl⟩
  refine le_antisymm (csSup_le hne ?_) (le_csSup ⟨A + B * R ^ 2, ?_⟩ ?_)
  · rintro _ ⟨x₀, hx₀, rfl⟩
    gcongr
  · rintro _ ⟨x₀, hx₀, rfl⟩
    gcongr
  · refine ⟨EuclideanSpace.single ⟨0, hd⟩ R, ?_, ?_⟩
    · rw [PiLp.norm_single, Real.norm_of_nonneg hR]
    · rw [PiLp.norm_single, Real.norm_of_nonneg hR]

/-! ### Exact closed-ball suprema along `fpSolution` -/

/-- Closed-form second moment $M_2(d, \alpha)$ of the normalized stationary Barenblatt profile
for fixed $\alpha \in (0, 1/2) \cup (1/2, \infty)$. -/
def fixedAlphaSecondMoment (d : ℕ) (α : ℝ) : ℝ :=
  if 1 / 2 < α then fdeSecondMomentFormula d α else pmeSecondMomentFormula d α

theorem fixedAlphaSecondMoment_def (d : ℕ) (α : ℝ) :
    fixedAlphaSecondMoment d α =
      if 1 / 2 < α then fdeSecondMomentFormula d α else pmeSecondMomentFormula d α := rfl

theorem fixedAlphaSecondMoment_of_gt (d : ℕ) {α : ℝ} (hα : 1 / 2 < α) :
    fixedAlphaSecondMoment d α = fdeSecondMomentFormula d α :=
  ite_eq_left_iff.mpr fun h ↦ absurd hα h

theorem fixedAlphaSecondMoment_of_lt (d : ℕ) {α : ℝ} (hα : α < 1 / 2) :
    fixedAlphaSecondMoment d α = pmeSecondMomentFormula d α :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le)

/-- Closed-form $L^m$-mass power $N_m(d, \alpha)$ of the normalized stationary Barenblatt profile
for fixed $\alpha \in (0, 1/2) \cup (1/2, \infty)$. -/
def fixedAlphaMassPow (d : ℕ) (α : ℝ) : ℝ :=
  if 1 / 2 < α then fdeMassPowFormula d α else pmeMassPowFormula d α

theorem fixedAlphaMassPow_def (d : ℕ) (α : ℝ) :
    fixedAlphaMassPow d α =
      if 1 / 2 < α then fdeMassPowFormula d α else pmeMassPowFormula d α := rfl

theorem fixedAlphaMassPow_of_gt (d : ℕ) {α : ℝ} (hα : 1 / 2 < α) :
    fixedAlphaMassPow d α = fdeMassPowFormula d α :=
  ite_eq_left_iff.mpr fun h ↦ absurd hα h

theorem fixedAlphaMassPow_of_lt (d : ℕ) {α : ℝ} (hα : α < 1 / 2) :
    fixedAlphaMassPow d α = pmeMassPowFormula d α :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le)

theorem fixedAlphaSecondMoment_pos {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) (hdα : 4 * α - 2 < (d : ℝ)) :
    0 < fixedAlphaSecondMoment d α := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases lt_or_gt_of_ne hα_ne with hα_lt | hα_gt
  · rw [fixedAlphaSecondMoment, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα_lt.le),
      pmeSecondMomentFormula_def]
    have h12α : 0 < 1 - 2 * α := by linarith
    have hden : 0 < α * ((d : ℝ) - 2) + 1 := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · norm_num; linarith
      · have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith
    positivity
  · rw [fixedAlphaSecondMoment, ite_eq_left_iff.mpr fun h ↦ absurd hα_gt h,
      fdeSecondMomentFormula_def]
    have h2α : 0 < 2 * α - 1 := by linarith
    have hden : 0 < α * ((d : ℝ) - 2) + 1 := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · norm_num at hdα ⊢; linarith
      · have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith
    have hd4 : 0 < (d : ℝ) + 2 - 4 * α := by linarith
    positivity

theorem fixedAlphaMassPow_pos {d : ℕ} {α : ℝ}
    (hd : 1 ≤ d) (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) (hdα : 4 * α - 2 < (d : ℝ)) :
    0 < fixedAlphaMassPow d α := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases lt_or_gt_of_ne hα_ne with hα_lt | hα_gt
  · rw [fixedAlphaMassPow, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα_lt.le),
      pmeMassPowFormula_def]
    have h12α : 0 < 1 - 2 * α := by linarith
    have hden : 0 < α * ((d : ℝ) - 2) + 1 := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · norm_num; linarith
      · have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith
    positivity
  · rw [fixedAlphaMassPow, ite_eq_left_iff.mpr fun h ↦ absurd hα_gt h,
      fdeMassPowFormula_def]
    have h2α : 0 < 2 * α - 1 := by linarith
    have hden : 0 < α * ((d : ℝ) - 2) + 1 := by
      rcases eq_or_lt_of_le hd with rfl | hd2
      · norm_num at hdα ⊢; linarith
      · have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith
    have hd4 : 0 < (d : ℝ) + 2 - 4 * α := by linarith
    have hnum : 0 < 2 * α * ((d : ℝ) - 2) + 2 := by linarith
    positivity

theorem fixedAlpha_equilibrium_data {d : ℕ} {α : ℝ}
    (hd : 3 ≤ d) (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) (hdα : 4 * α - 2 < (d : ℝ)) :
    let m := barenblattExponentOfAlpha d α
    let C := barenblattNormalizedC d m
    0 < m ∧ m ≠ 1 ∧ barenblattAlpha d m = α ∧ 2 - (d : ℝ) * (1 - m) ≠ 0 ∧
      Integrable (fpEquilibrium d m C) volume ∧
      ∫ x, fpEquilibrium d m C x = 1 ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume ∧
      ∫ x, ‖x‖ ^ 2 * fpEquilibrium d m C x = fixedAlphaSecondMoment d α ∧
      Integrable (fun x ↦ (fpEquilibrium d m C x) ^ m) volume ∧
      ∫ x, (fpEquilibrium d m C x) ^ m = fixedAlphaMassPow d α := by
  intro m C
  have hd1 : 1 ≤ d := by omega
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
  have hm_eq := barenblattExponentOfAlpha_of_ne (d := d) (by omega) hα0.ne'
  have hm1_eq : m - 1 = (1 - 2 * α) / ((d : ℝ) * α) := by
    dsimp only [m]; rw [barenblattExponentOfAlpha_eq_one_add (by omega) hα0.ne']; ring
  have hm1 : m ≠ 1 := by
    rw [sub_ne_zero.symm, hm1_eq]
    exact div_ne_zero (sub_ne_zero.mpr fun h ↦ hα_ne (by linarith)) (mul_ne_zero hd0 hα0.ne')
  have hden_val : 2 - (d : ℝ) * (1 - m) = 1 / α := by
    have h1m : 1 - m = -(m - 1) := by ring
    rw [h1m, hm1_eq]; field_simp [hd0, hα0.ne']; ring
  have hden : 2 - (d : ℝ) * (1 - m) ≠ 0 := by rw [hden_val]; positivity
  have hα_back : barenblattAlpha d m = α := by
    rw [barenblattAlpha_of_ne hden, hden_val, one_div_one_div]
  have hm_pos : 0 < m := by
    rcases lt_or_gt_of_ne hα_ne with hα_lt | hα_gt
    · have : 1 < m := by
        rw [← sub_pos, hm1_eq]; exact div_pos (by linarith) (mul_pos (by positivity) hα0)
      linarith
    · have hnum : 0 < ((d : ℝ) - 2) * α + 1 := by nlinarith
      dsimp only [m]; rw [hm_eq]; positivity
  have hmass := integral_fpEquilibrium_barenblattNormalizedC_eq_one (d := d) (m := m) hd1 hm_pos hm1
    (by rw [hden_val]; positivity)
  have hint : Integrable (fpEquilibrium d m C) volume :=
    Integrable.of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  have hm2_eq : ∫ x, ‖x‖ ^ 2 * fpEquilibrium d m C x = fixedAlphaSecondMoment d α := by
    rcases lt_or_gt_of_ne hα_ne with hα_lt | hα_gt
    · have hm_gt : 1 < m := by
        rw [← sub_pos, hm1_eq]; exact div_pos (by linarith) (mul_pos (by positivity) hα0)
      have hfn : (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) =
          fun x ↦ ‖x‖ ^ 2 * compactBarenblatt d (1 / (m - 1)) ((m - 1) / (2 * m)) x :=
        funext fun x ↦ by rw [fpEquilibrium_barenblattNormalizedC_of_one_lt hm_gt x]
      rw [hfn, compactBarenblatt_secondMoment_eq_formula hd1 hα0 hα_lt,
        fixedAlphaSecondMoment, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα_lt.le)]
    · have hm_lt : m < 1 := by
        rw [← sub_neg, hm1_eq]
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos (by positivity) hα0)
      have hp : (d : ℝ) / 2 < 1 / (1 - m) := by
        rw [lt_div_iff₀ (sub_pos.mpr hm_lt)]; linarith [show 0 < 2 - (d : ℝ) * (1 - m) by
          rw [hden_val]; positivity]
      have hfn : (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) =
          fun x ↦ ‖x‖ ^ 2 * fullSpaceBarenblatt d (1 / (1 - m)) ((1 - m) / (2 * m)) x :=
        funext fun x ↦ by rw [fpEquilibrium_barenblattNormalizedC_of_lt_one hm_pos hm_lt hp x]
      rw [hfn, fullSpaceBarenblatt_secondMoment_eq_formula hd1 hα_gt hdα,
        fixedAlphaSecondMoment, ite_eq_left_iff.mpr fun h ↦ absurd hα_gt h]
  have hmm_eq : ∫ x, (fpEquilibrium d m C x) ^ m = fixedAlphaMassPow d α := by
    rcases lt_or_gt_of_ne hα_ne with hα_lt | hα_gt
    · have hm_gt : 1 < m := by
        rw [← sub_pos, hm1_eq]; exact div_pos (by linarith) (mul_pos (by positivity) hα0)
      have hfn : (fun x ↦ (fpEquilibrium d m C x) ^ m) =
          fun x ↦ (compactBarenblatt d (1 / (m - 1)) ((m - 1) / (2 * m)) x) ^ m :=
        funext fun x ↦ by rw [fpEquilibrium_barenblattNormalizedC_of_one_lt hm_gt x]
      rw [hfn, compactBarenblatt_rpow_eq_formula hd1 hα0 hα_lt,
        fixedAlphaMassPow, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα_lt.le)]
    · have hm_lt : m < 1 := by
        rw [← sub_neg, hm1_eq]
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos (by positivity) hα0)
      have hp : (d : ℝ) / 2 < 1 / (1 - m) := by
        rw [lt_div_iff₀ (sub_pos.mpr hm_lt)]; linarith [show 0 < 2 - (d : ℝ) * (1 - m) by
          rw [hden_val]; positivity]
      have hfn : (fun x ↦ (fpEquilibrium d m C x) ^ m) =
          fun x ↦ (fullSpaceBarenblatt d (1 / (1 - m)) ((1 - m) / (2 * m)) x) ^ m :=
        funext fun x ↦ by rw [fpEquilibrium_barenblattNormalizedC_of_lt_one hm_pos hm_lt hp x]
      rw [hfn, fullSpaceBarenblatt_rpow_eq_formula hd1 hα_gt hdα,
        fixedAlphaMassPow, ite_eq_left_iff.mpr fun h ↦ absurd hα_gt h]
  have hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume :=
    Integrable.of_integral_ne_zero
      (by rw [hm2_eq]; exact (fixedAlphaSecondMoment_pos hd1 hα0 hα_ne hdα).ne')
  have hintm : Integrable (fun x ↦ (fpEquilibrium d m C x) ^ m) volume :=
    Integrable.of_integral_ne_zero
      (by rw [hmm_eq]; exact (fixedAlphaMassPow_pos hd1 hα0 hα_ne hdα).ne')
  exact ⟨hm_pos, hm1, hα_back, hden, hint, hmass, hint2, hm2_eq, hintm, hmm_eq⟩

/-- Exact closed-ball supremum of $W_2^2(\mu_\infty, \mu_t)$ along fixed $\alpha$. -/
theorem sSup_wassersteinSq_fpSolution_fixedAlpha {d : ℕ} {α t R : ℝ}
    (hd : 3 ≤ d) (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) (hdα : 4 * α - 2 < (d : ℝ))
    (ht : 0 < t) (hR : 0 ≤ R) :
    let m := barenblattExponentOfAlpha d α
    let C := barenblattNormalizedC d m
    sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = wassersteinSq (fpEquilibriumMeasure d m C) (fpSolutionMeasure d m C t x₀)} =
      (fpScaleA α t - 1) ^ 2 * fixedAlphaSecondMoment d α + R ^ 2 * Real.exp (-2 * t) := by
  intro m C
  obtain ⟨hm_pos, hm1, hα_back, hden, hint, hmass, hint2, hm2_eq, _, _⟩ :=
    fixedAlpha_equilibrium_data hd hα0 hα_ne hdα
  have hα' : 0 < barenblattAlpha d m := by rwa [hα_back]
  have hset : {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = wassersteinSq (fpEquilibriumMeasure d m C) (fpSolutionMeasure d m C t x₀)} =
      {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
        y = (fpScaleA α t - 1) ^ 2 * fixedAlphaSecondMoment d α +
          Real.exp (-2 * t) * ‖x₀‖ ^ 2} := by
    ext y
    simp only [mem_ofPred_eq]
    refine exists_congr fun x₀ ↦ and_congr_right fun _ ↦ ?_
    have hw := wassersteinSq_fpSolution (C := C) ht hm_pos.ne' hm1 hα' hden hint hmass hint2 x₀
    dsimp only at hw
    rw [hw, hα_back, hm2_eq]
    ring_nf
  rw [hset, sSup_add_mul_norm_sq_closedBall (by omega) _ (Real.exp_nonneg _) hR]
  ring

/-- Exact closed-ball supremum of $\mathrm{H}_m(v(t) \mid v_\infty)$ along fixed $\alpha$. -/
theorem sSup_tsallisRelEntropy_fpSolution_fixedAlpha {d : ℕ} {α t R : ℝ}
    (hd : 3 ≤ d) (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) (hdα : 4 * α - 2 < (d : ℝ))
    (ht : 0 < t) (hR : 0 ≤ R) :
    let m := barenblattExponentOfAlpha d α
    let C := barenblattNormalizedC d m
    sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = tsallisRelEntropy d m (fpSolution d m (fpSolutionConst d m C) t x₀)
        (fpEquilibrium d m C)} =
      (α * (d : ℝ) / (2 * α - 1)) * (1 - (fpScaleA α t) ^ ((2 * α - 1) / α)) *
          fixedAlphaMassPow d α +
        (((fpScaleA α t) ^ 2 - 1) / 2) * fixedAlphaSecondMoment d α +
        (Real.exp (-2 * t) * R ^ 2) / 2 := by
  intro m C
  obtain ⟨hm_pos, hm1, hα_back, hden, hint, hmass, hint2, hm2_eq, hintm, hmm_eq⟩ :=
    fixedAlpha_equilibrium_data hd hα0 hα_ne hdα
  have hα' : 0 < barenblattAlpha d m := by rwa [hα_back]
  have h2α : 2 * barenblattAlpha d m - 1 ≠ 0 := by
    rw [hα_back]; exact sub_ne_zero.mpr fun h ↦ hα_ne (by linarith)
  have hset : {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = tsallisRelEntropy d m (fpSolution d m (fpSolutionConst d m C) t x₀)
        (fpEquilibrium d m C)} =
      {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
        y = ((α * (d : ℝ) / (2 * α - 1)) * (1 - (fpScaleA α t) ^ ((2 * α - 1) / α)) *
              fixedAlphaMassPow d α +
            (((fpScaleA α t) ^ 2 - 1) / 2) * fixedAlphaSecondMoment d α) +
          (Real.exp (-2 * t) / 2) * ‖x₀‖ ^ 2} := by
    ext y
    simp only [mem_ofPred_eq]
    refine exists_congr fun x₀ ↦ and_congr_right fun _ ↦ ?_
    have hh := tsallisRelEntropy_fpSolution (C := C) ht hm_pos hm1 hα' hden h2α
      hint hmass hint2 hintm x₀
    dsimp only at hh
    rw [hh, hα_back, hm2_eq, hmm_eq]
    ring_nf
  rw [hset, sSup_add_mul_norm_sq_closedBall (by omega) _ (by positivity) hR]
  ring

/-- Exact closed-ball supremum of $\mathrm{I}_m(v(t))$ along fixed $\alpha$. -/
theorem sSup_relFisherInfo_fpSolution_fixedAlpha {d : ℕ} {α t R : ℝ}
    (hd : 3 ≤ d) (hα0 : 0 < α) (hα_ne : α ≠ 1 / 2) (hdα : 4 * α - 2 < (d : ℝ))
    (ht : 0 < t) (hR : 0 ≤ R) :
    let m := barenblattExponentOfAlpha d α
    let C := barenblattNormalizedC d m
    sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = relFisherInfo d m (fpSolution d m (fpSolutionConst d m C) t x₀)} =
      R ^ 2 * Real.exp (-2 * t) +
        (fpScaleA α t) ^ 2 * (1 - (fpScaleA α t) ^ (-1 / α)) ^ 2 *
          fixedAlphaSecondMoment d α := by
  intro m C
  obtain ⟨hm_pos, hm1, hα_back, hden, hint, hmass, hint2, hm2_eq, _, _⟩ :=
    fixedAlpha_equilibrium_data hd hα0 hα_ne hdα
  have hα' : 0 < barenblattAlpha d m := by rwa [hα_back]
  have hset : {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = relFisherInfo d m (fpSolution d m (fpSolutionConst d m C) t x₀)} =
      {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
        y = ((fpScaleA α t) ^ 2 * (1 - (fpScaleA α t) ^ (-1 / α)) ^ 2 *
              fixedAlphaSecondMoment d α) +
          Real.exp (-2 * t) * ‖x₀‖ ^ 2} := by
    ext y
    simp only [mem_ofPred_eq]
    refine exists_congr fun x₀ ↦ and_congr_right fun _ ↦ ?_
    have hi := relFisherInfo_fpSolution (C := C) ht hm_pos hm1 hα' hden hint hmass hint2 x₀
    dsimp only at hi
    rw [hi, hα_back, hm2_eq]
    ring_nf
  rw [hset, sSup_add_mul_norm_sq_closedBall (by omega) _ (Real.exp_nonneg _) hR]
  ring

theorem fixedExponent_equilibrium_data {d : ℕ} {m : ℝ} (hd : 1 ≤ d) (hm : 1 < m) :
    let C := barenblattNormalizedC d m
    let α := barenblattAlpha d m
    0 < m ∧ m ≠ 1 ∧ 0 < α ∧ 2 * α - 1 ≠ 0 ∧ 2 - (d : ℝ) * (1 - m) ≠ 0 ∧
      Integrable (fpEquilibrium d m C) volume ∧
      ∫ x, fpEquilibrium d m C x = 1 ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume ∧
      ∫ x, ‖x‖ ^ 2 * fpEquilibrium d m C x = pmeFixedExpSecondMoment d m ∧
      Integrable (fun x ↦ (fpEquilibrium d m C x) ^ m) volume ∧
      ∫ x, (fpEquilibrium d m C x) ^ m = pmeFixedExpMassPow d m := by
  intro C α
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hm1 : m ≠ 1 := hm.ne'
  have hden_pos : 0 < 2 - (d : ℝ) * (1 - m) := by nlinarith
  have hα_eq : α = 1 / (2 - (d : ℝ) * (1 - m)) := barenblattAlpha_of_ne hden_pos.ne'
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have h2α : 2 * α - 1 ≠ 0 := by
    rw [hα_eq]
    have hlt : 2 * (1 / (2 - (d : ℝ) * (1 - m))) < 1 := by
      rw [mul_one_div, div_lt_one hden_pos]; nlinarith
    linarith
  have hmass := integral_fpEquilibrium_barenblattNormalizedC_eq_one hd hm0 hm1 hden_pos
  have hint : Integrable (fpEquilibrium d m C) volume :=
    Integrable.of_integral_ne_zero (by rw [hmass]; exact one_ne_zero)
  have hm2_eq : ∫ x, ‖x‖ ^ 2 * fpEquilibrium d m C x = pmeFixedExpSecondMoment d m := by
    have hfn : (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) =
        fun x ↦ ‖x‖ ^ 2 * compactBarenblatt d (1 / (m - 1)) ((m - 1) / (2 * m)) x :=
      funext fun x ↦ by rw [fpEquilibrium_barenblattNormalizedC_of_one_lt hm x]
    rw [hfn, compactBarenblatt_secondMoment_fixedExponent_eq hd hm]
  have hmm_eq : ∫ x, (fpEquilibrium d m C x) ^ m = pmeFixedExpMassPow d m := by
    have hfn : (fun x ↦ (fpEquilibrium d m C x) ^ m) =
        fun x ↦ (compactBarenblatt d (1 / (m - 1)) ((m - 1) / (2 * m)) x) ^ m :=
      funext fun x ↦ by rw [fpEquilibrium_barenblattNormalizedC_of_one_lt hm x]
    rw [hfn, compactBarenblatt_rpow_fixedExponent_eq hd hm]
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  have hp_pos : 0 < 1 / (m - 1) := one_div_pos.mpr hm1_pos
  have hb_pos : 0 < (m - 1) / (2 * m) := div_pos hm1_pos (mul_pos two_pos hm0)
  have hm2_pos : 0 < pmeFixedExpSecondMoment d m := by
    rw [pmeFixedExpSecondMoment_def]
    positivity
  have hmm_pos : 0 < pmeFixedExpMassPow d m := by
    rw [pmeFixedExpMassPow_def]
    positivity
  have hint2 : Integrable (fun x ↦ ‖x‖ ^ 2 * fpEquilibrium d m C x) volume :=
    Integrable.of_integral_ne_zero (by rw [hm2_eq]; exact hm2_pos.ne')
  have hintm : Integrable (fun x ↦ (fpEquilibrium d m C x) ^ m) volume :=
    Integrable.of_integral_ne_zero (by rw [hmm_eq]; exact hmm_pos.ne')
  exact ⟨hm0, hm1, hα_pos, h2α, hden_pos.ne', hint, hmass, hint2, hm2_eq, hintm, hmm_eq⟩

/-- Exact closed-ball supremum of $W_2^2(\mu_\infty, \mu_t)$ for fixed $m > 1$
(`\eqref{eq:aux:fixed:m}`). -/
theorem sSup_wassersteinSq_fpSolution_fixedExponent {d : ℕ} {m t R : ℝ}
    (hd : 1 ≤ d) (hm : 1 < m) (ht : 0 < t) (hR : 0 ≤ R) :
    let C := barenblattNormalizedC d m
    let α := barenblattAlpha d m
    sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = wassersteinSq (fpEquilibriumMeasure d m C) (fpSolutionMeasure d m C t x₀)} =
      (fpScaleA α t - 1) ^ 2 * pmeFixedExpSecondMoment d m + R ^ 2 * Real.exp (-2 * t) := by
  intro C α
  obtain ⟨hm0, hm1, hα_pos, _, hden, hint, hmass, hint2, hm2_eq, _, _⟩ :=
    fixedExponent_equilibrium_data hd hm
  have hset : {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = wassersteinSq (fpEquilibriumMeasure d m C) (fpSolutionMeasure d m C t x₀)} =
      {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
        y = (fpScaleA α t - 1) ^ 2 * pmeFixedExpSecondMoment d m +
          Real.exp (-2 * t) * ‖x₀‖ ^ 2} := by
    ext y
    simp only [mem_ofPred_eq]
    refine exists_congr fun x₀ ↦ and_congr_right fun _ ↦ ?_
    have hw := wassersteinSq_fpSolution (C := C) ht hm0.ne' hm1 hα_pos hden hint hmass hint2 x₀
    dsimp only at hw
    rw [hw, hm2_eq]
    dsimp only [α]
    ring_nf
  rw [hset, sSup_add_mul_norm_sq_closedBall hd _ (Real.exp_nonneg _) hR]
  ring

/-- Exact closed-ball supremum of $\mathrm{H}_m(v(t) \mid v_\infty)$ for fixed $m > 1$. -/
theorem sSup_tsallisRelEntropy_fpSolution_fixedExponent {d : ℕ} {m t R : ℝ}
    (hd : 1 ≤ d) (hm : 1 < m) (ht : 0 < t) (hR : 0 ≤ R) :
    let C := barenblattNormalizedC d m
    let α := barenblattAlpha d m
    sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = tsallisRelEntropy d m (fpSolution d m (fpSolutionConst d m C) t x₀)
        (fpEquilibrium d m C)} =
      (α * (d : ℝ) / (2 * α - 1)) * (1 - (fpScaleA α t) ^ ((2 * α - 1) / α)) *
          pmeFixedExpMassPow d m +
        (((fpScaleA α t) ^ 2 - 1) / 2) * pmeFixedExpSecondMoment d m +
        (Real.exp (-2 * t) * R ^ 2) / 2 := by
  intro C α
  obtain ⟨hm0, hm1, hα_pos, h2α, hden, hint, hmass, hint2, hm2_eq, hintm, hmm_eq⟩ :=
    fixedExponent_equilibrium_data hd hm
  have hset : {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = tsallisRelEntropy d m (fpSolution d m (fpSolutionConst d m C) t x₀)
        (fpEquilibrium d m C)} =
      {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
        y = ((α * (d : ℝ) / (2 * α - 1)) * (1 - (fpScaleA α t) ^ ((2 * α - 1) / α)) *
              pmeFixedExpMassPow d m +
            (((fpScaleA α t) ^ 2 - 1) / 2) * pmeFixedExpSecondMoment d m) +
          (Real.exp (-2 * t) / 2) * ‖x₀‖ ^ 2} := by
    ext y
    simp only [mem_ofPred_eq]
    refine exists_congr fun x₀ ↦ and_congr_right fun _ ↦ ?_
    have hh := tsallisRelEntropy_fpSolution (C := C) ht hm0 hm1 hα_pos hden h2α
      hint hmass hint2 hintm x₀
    dsimp only at hh
    rw [hh, hm2_eq, hmm_eq]
    dsimp only [α]
    ring_nf
  rw [hset, sSup_add_mul_norm_sq_closedBall hd _ (by positivity) hR]
  ring

/-- Exact closed-ball supremum of $\mathrm{I}_m(v(t))$ for fixed $m > 1$. -/
theorem sSup_relFisherInfo_fpSolution_fixedExponent {d : ℕ} {m t R : ℝ}
    (hd : 1 ≤ d) (hm : 1 < m) (ht : 0 < t) (hR : 0 ≤ R) :
    let C := barenblattNormalizedC d m
    let α := barenblattAlpha d m
    sSup {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = relFisherInfo d m (fpSolution d m (fpSolutionConst d m C) t x₀)} =
      R ^ 2 * Real.exp (-2 * t) +
        (fpScaleA α t) ^ 2 * (1 - (fpScaleA α t) ^ (-1 / α)) ^ 2 *
          pmeFixedExpSecondMoment d m := by
  intro C α
  obtain ⟨hm0, hm1, hα_pos, _, hden, hint, hmass, hint2, hm2_eq, _, _⟩ :=
    fixedExponent_equilibrium_data hd hm
  have hset : {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
      y = relFisherInfo d m (fpSolution d m (fpSolutionConst d m C) t x₀)} =
      {y : ℝ | ∃ x₀ : EuclideanSpace ℝ (Fin d), ‖x₀‖ ≤ R ∧
        y = ((fpScaleA α t) ^ 2 * (1 - (fpScaleA α t) ^ (-1 / α)) ^ 2 *
              pmeFixedExpSecondMoment d m) +
          Real.exp (-2 * t) * ‖x₀‖ ^ 2} := by
    ext y
    simp only [mem_ofPred_eq]
    refine exists_congr fun x₀ ↦ and_congr_right fun _ ↦ ?_
    have hi := relFisherInfo_fpSolution (C := C) ht hm0 hm1 hα_pos hden hint hmass hint2 x₀
    dsimp only at hi
    rw [hi, hm2_eq]
    dsimp only [α]
    ring_nf
  rw [hset, sSup_add_mul_norm_sq_closedBall hd _ (Real.exp_nonneg _) hR]
  ring

/-! ### Polynomial initial-radius decay rates -/

theorem radius_decay_eval {r θ c : ℝ} {d : ℕ} (hd : 2 ≤ d) :
    let R := r * (d : ℝ) ^ θ
    let t := c * Real.log (d : ℝ)
    R ^ 2 * Real.exp (-2 * t) = r ^ 2 * (d : ℝ) ^ (2 * (θ - c)) := by
  intro R t
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  dsimp only [R, t]
  rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ θ) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat,
    show -2 * (c * Real.log (d : ℝ)) = Real.log (d : ℝ) * (-2 * c) by ring,
    Real.exp_mul, Real.exp_log hd_pos, mul_assoc, ← Real.rpow_add hd_pos]
  congr 2; ring

theorem tendsto_radius_decay_zero {r θ c : ℝ} (hc : θ < c) :
    Tendsto (fun d : ℕ ↦ (r * (d : ℝ) ^ θ) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ))))
      atTop (𝓝 0) := by
  have hexp_pos : 0 < -(2 * (θ - c)) := by linarith
  have hpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (2 * (θ - c))) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).congr
      (fun d ↦ by simp)
  simpa only [mul_zero] using (hpow.const_mul (r ^ 2)).congr' (by
    filter_upwards [eventually_ge_atTop 2] with d hd
    rw [radius_decay_eval hd])

theorem tendsto_radius_decay_atTop {r θ c : ℝ} (hr : 0 < r) (hc : c < θ) :
    Tendsto (fun d : ℕ ↦ (r * (d : ℝ) ^ θ) ^ 2 * Real.exp (-2 * (c * Real.log (d : ℝ))))
      atTop atTop := by
  have hexp_pos : 0 < 2 * (θ - c) := by linarith
  have hpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (2 * (θ - c))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  refine (hpow.const_mul_atTop (sq_pos_of_pos hr)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [radius_decay_eval hd]


end Papers.arxiv_2503_11770
end
