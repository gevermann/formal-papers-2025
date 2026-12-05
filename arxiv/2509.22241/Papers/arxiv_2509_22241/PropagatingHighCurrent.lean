module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Antiferromagnetic domain walls under spin-orbit torque", arXiv:2509.22241 (v2),
   https://arxiv.org/abs/2509.22241. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22241.SphericalAndHyperbolic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# High-Current Domain-Wall Propagation, Critical No-Go, and Power-Law Walls

Formalization of Section 3.2 (*High currents*) of G. Theodorou and
S. Komineas, *Antiferromagnetic domain walls under spin-orbit torque* (`arXiv:2509.22241v2`),
importing only `SphericalAndHyperbolic` and Mathlib leaves.

## Main declarations

- `isContinuumSigmaModelSOT_critical_speed_one_iff`, `critical_rhs_at_half`: critical
  traveling-wave ODE at `v = 1`, `Φ = 0`.
- `tilted_polar_mem_Ico_and_sin`, `critical_rhs_eq_zero_at_midpoint`,
  `no_traveling_wall_at_speed_one`, `no_traveling_wall_at_speed_one_rev`,
  `no_traveling_wall_at_speed_one_of_polar`, `no_traveling_wall_at_speed_one_rev_of_polar`,
  `no_continuum_sigma_model_traveling_wall_at_speed_one`,
  `no_continuum_sigma_model_traveling_wall_at_speed_one_deriv`,
  `no_continuum_sigma_model_dm_traveling_wall_at_speed_one_deriv`: fixed point and `v = 1` no-go
  for `0 ≤ β < 1 / 2` (including arbitrary interfacial DM `λ`, `DWcurrent.tex:503`).
- `powerLawWall`, `hasDerivAt_deriv_powerLawWall`, `isContinuumSigmaModelSOT_dm_powerLawWall_deriv`,
  `isContinuumSigmaModelSOT_powerLawWall_deriv`,
  `nonvacuity_isContinuumSigmaModelSOT_e2_powerLawWall`: critical power-law domain wall at `β =
  1 / 2`, `v = 1`, with 1st/2nd derivatives, full
  literal-`deriv` DM-invariant PDE solutions (`DWcurrent.tex:503`), non-vacuity, tangent forms,
  limits, and `1 / ξ` tails.
- `inv_deriv_powerLawWall_inflection`, `inv_abs_deriv_powerLawWall_inflection`,
  `inv_deriv_powerLawWall_center`, `inv_abs_deriv_powerLawWall_center`, `lorentzWidth`,
  `inv_deriv_dwTheta_lorentzWidth`, `inv_deriv_dwTheta_neg_one_lorentzWidth`,
  `dwTheta_lorentzWidth_solves_conservative_ode`: wall widths.
- `traveling_ode_at_half_shift_five_pi_div_four`, `abs_sin_sq_sub_sq_le`, `powerLawTail`,
  `powerLawTail_satisfies_asymptotic_ode`, `tendsto_powerLawTail_second_deriv_ratio_atBot`:
  nonlinear trailing power-law tail as `ξ → -∞` at `β = 1 / 2`.
- `linearTailDiscriminant`, `linearTailPosRoot`, `linearTailNegRoot`,
  `exp_satisfies_linearized_tail_ode_iff`, `linearTailNegRoot_at_half`,
  `tendsto_linearTailPosRoot_nhdsLT_half`, `tendsto_linearTailNegRoot_nhdsLT_half`:
  linearized tail decay rates and `β → (1 / 2)⁻` limits.

## Source correspondence

- `DWcurrent.tex` (`arXiv:2509.22241v2`), Section 3.2, lines 422–505.
-/

public section

namespace Papers.arxiv_2509_22241

open Filter Topology

/-! ### Critical traveling-wave equation at `v = 1` -/

/-- Exact reduction of the planar (`Φ = 0`) traveling-wave `σ`-model PDE with `p̂ = ê₂` at
critical speed `v = 1`. -/
theorem isContinuumSigmaModelSOT_critical_speed_one_iff (α β Θ Θ' Θ'' : ℝ) :
    IsContinuumSigmaModelSOT 0 α β e2
      (neelSpherical Θ 0) (nDotSpherical Θ 0 (-Θ') 0) (nDDotSpherical Θ 0 (-Θ') Θ'' 0 0)
      (nDotSpherical Θ 0 Θ' 0) (nDDotSpherical Θ 0 Θ' Θ'' 0 0) ↔
    α * Θ' = (1 / 2) * Real.sin (2 * Θ) - β := by
  have h := isContinuumSigmaModelSOT_spherical_traveling_e2_iff α β 1 Θ 0 Θ' Θ'' 0 0
  have hn : (-(1 : ℝ) * Θ') = -Θ' ∧ (-(1 : ℝ) * 0) = 0 ∧
      ((1 : ℝ) ^ 2 * Θ'') = Θ'' ∧ ((1 : ℝ) ^ 2 * 0) = 0 := ⟨by ring, by ring, by ring, by ring⟩
  rw [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2] at h
  rw [h, Real.sin_two_mul]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_self, zero_mul, add_zero, sq,
    one_mul, and_true]
  constructor <;> intro heq <;> linarith

/-- Equivalence between `(1 / 2) * sin (2 * Θ) - 1 / 2` and `-cos (Θ + π / 4) ^ 2`. -/
theorem critical_rhs_at_half (Θ : ℝ) :
    (1 / 2) * Real.sin (2 * Θ) - 1 / 2 = -(Real.cos (Θ + Real.pi / 4) ^ 2) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq Θ
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  nlinarith

/-! ### Fixed points and no-go theorem at `v = 1` for `0 ≤ β < 1 / 2` -/

/-- For `0 ≤ β < 1 / 2`, `(1 / 2) * arcsin (2 * β) ∈ [0, π / 4)` satisfies
`sin (2 * Θ_P) = 2 * β`. -/
theorem tilted_polar_mem_Ico_and_sin {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) :
    (1 / 2) * Real.arcsin (2 * β) ∈ Set.Ico 0 (Real.pi / 4) ∧
      Real.sin (2 * ((1 / 2) * Real.arcsin (2 * β))) = 2 * β := by
  have has0 : 0 ≤ Real.arcsin (2 * β) := Real.arcsin_nonneg.mpr (by linarith)
  have has1 : Real.arcsin (2 * β) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [show 2 * ((1 / 2) * Real.arcsin (2 * β)) = Real.arcsin (2 * β) by ring,
    Real.sin_arcsin (by linarith) (by linarith)]

/-- The tilted polar angles `Θ_P` and `π + Θ_P` are zeros of `(1 / 2) * sin (2 * Θ) - β`. -/
theorem critical_rhs_eq_zero_at_polar {β Θ_P : ℝ} (hsin : Real.sin (2 * Θ_P) = 2 * β) :
    (1 / 2) * Real.sin (2 * Θ_P) - β = 0 ∧
      (1 / 2) * Real.sin (2 * (Real.pi + Θ_P)) - β = 0 := by
  refine ⟨by linarith, ?_⟩
  rw [show 2 * (Real.pi + Θ_P) = 2 * Θ_P + 2 * Real.pi by ring, Real.sin_add_two_pi]
  linarith

/-- Whenever `Θ_P ∈ (-π / 4, π / 4)`, `Θ_P < π / 2 - Θ_P < π + Θ_P`. -/
theorem critical_midpoint_bounds {Θ_P : ℝ}
    (hlo : -(Real.pi / 4) < Θ_P) (hhi : Θ_P < Real.pi / 4) :
    Θ_P < Real.pi / 2 - Θ_P ∧ Real.pi / 2 - Θ_P < Real.pi + Θ_P :=
  ⟨by linarith, by linarith⟩

/-- The intermediate angle `π / 2 - Θ_P` is also a zero of `(1 / 2) * sin (2 * Θ) - β`. -/
theorem critical_rhs_eq_zero_at_midpoint {β Θ_P : ℝ} (hsin : Real.sin (2 * Θ_P) = 2 * β) :
    (1 / 2) * Real.sin (2 * (Real.pi / 2 - Θ_P)) - β = 0 := by
  rw [show 2 * (Real.pi / 2 - Θ_P) = Real.pi - 2 * Θ_P by ring, Real.sin_pi_sub, hsin]; ring

/-- On `(Θ_P, π / 2 - Θ_P)`, the critical vector field `(1 / 2) * sin (2 * Θ) - β` is positive. -/
theorem critical_rhs_pos_on_lower_interval {β Θ_P Θ : ℝ}
    (hlo : -(Real.pi / 4) < Θ_P) (hhi : Θ_P < Real.pi / 4) (hsin : Real.sin (2 * Θ_P) = 2 * β)
    (hΘ : Θ ∈ Set.Ioo Θ_P (Real.pi / 2 - Θ_P)) : 0 < (1 / 2) * Real.sin (2 * Θ) - β := by
  have hbu : |2 * Θ - Real.pi / 2| < Real.pi / 2 - 2 * Θ_P :=
    abs_lt.mpr ⟨by linarith [hΘ.1], by linarith [hΘ.2]⟩
  have hb_le : Real.pi / 2 - 2 * Θ_P ≤ Real.pi := by linarith
  have hcos_lt : Real.cos (Real.pi / 2 - 2 * Θ_P) < Real.cos |2 * Θ - Real.pi / 2| :=
    Real.strictAntiOn_cos ⟨abs_nonneg _, hbu.le.trans hb_le⟩ ⟨by linarith, hb_le⟩ hbu
  have hcos_u : Real.cos |2 * Θ - Real.pi / 2| = Real.sin (2 * Θ) := by
    rw [Real.cos_abs, ← Real.cos_neg (2 * Θ - Real.pi / 2), neg_sub, Real.cos_pi_div_two_sub]
  have hcos_b : Real.cos (Real.pi / 2 - 2 * Θ_P) = 2 * β := by
    rw [Real.cos_pi_div_two_sub, hsin]
  linarith

/-- On `(π / 2 - Θ_P, π + Θ_P)`, `(1 / 2) * sin (2 * Θ) - β` is strictly negative. -/
theorem critical_rhs_neg_on_upper_interval {β Θ_P Θ : ℝ}
    (hlo : -(Real.pi / 4) < Θ_P) (hhi : Θ_P < Real.pi / 4) (hsin : Real.sin (2 * Θ_P) = 2 * β)
    (hΘ : Θ ∈ Set.Ioo (Real.pi / 2 - Θ_P) (Real.pi + Θ_P)) :
    (1 / 2) * Real.sin (2 * Θ) - β < 0 := by
  have hcu : |2 * Θ - 3 * Real.pi / 2| < Real.pi / 2 + 2 * Θ_P :=
    abs_lt.mpr ⟨by linarith [hΘ.1], by linarith [hΘ.2]⟩
  have hc_le : Real.pi / 2 + 2 * Θ_P ≤ Real.pi := by linarith
  have hcos_lt : Real.cos (Real.pi / 2 + 2 * Θ_P) < Real.cos |2 * Θ - 3 * Real.pi / 2| :=
    Real.strictAntiOn_cos ⟨abs_nonneg _, hcu.le.trans hc_le⟩ ⟨by linarith, hc_le⟩ hcu
  have hcos_u : Real.cos |2 * Θ - 3 * Real.pi / 2| = -Real.sin (2 * Θ) := by
    rw [Real.cos_abs, show 2 * Θ = (2 * Θ - 3 * Real.pi / 2) + Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi]
    ring_nf
  have hcos_c : Real.cos (Real.pi / 2 + 2 * Θ_P) = -2 * β := by
    rw [show Real.pi / 2 + 2 * Θ_P = Real.pi / 2 - -(2 * Θ_P) by ring, Real.cos_pi_div_two_sub,
      Real.sin_neg, hsin]
    ring
  linarith

private lemma exists_deriv_pos_on_Ioo {f : ℝ → ℝ} {a b y₁ y₂ : ℝ}
    (hdiff : Differentiable ℝ f) (hab : a < b) (hy : y₁ < y₂) (ha : f a < y₁) (hb : y₂ < f b) :
    ∃ ξ, f ξ ∈ Set.Ioo y₁ y₂ ∧ 0 < deriv f ξ := by
  let S : Set ℝ := {x ∈ Set.Icc a b | f x ≤ y₁}
  have hS_c : IsClosed S := isClosed_Icc.inter (isClosed_le hdiff.continuous continuous_const)
  have hS_b : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  let c := sSup S
  have hcm : c ∈ S := hS_c.csSup_mem ⟨a, ⟨le_rfl, hab.le⟩, ha.le⟩ hS_b
  have hcb : c < b := lt_of_le_of_ne hcm.1.2 fun h ↦ by rw [h] at hcm; linarith [hcm.2]
  have hgt : ∀ x ∈ Set.Ioo c b, y₁ < f x := fun x hx ↦ by
    by_contra hnx
    exact absurd (le_csSup hS_b ⟨⟨hcm.1.1.trans hx.1.le, hx.2.le⟩, not_lt.mp hnx⟩)
      (not_le.mpr hx.1)
  let T : Set ℝ := {x ∈ Set.Icc c b | y₂ ≤ f x}
  have hT_c : IsClosed T := isClosed_Icc.inter (isClosed_le continuous_const hdiff.continuous)
  have hT_b : BddBelow T := ⟨c, fun _ hx ↦ hx.1.1⟩
  let d := sInf T
  have hdm : d ∈ T := hT_c.csInf_mem ⟨b, ⟨hcb.le, le_rfl⟩, hb.le⟩ hT_b
  have hcd : c < d := lt_of_le_of_ne hdm.1.1 fun h ↦ by
    rw [← h] at hdm; linarith [hcm.2, hdm.2]
  have hIoo : ∀ x ∈ Set.Ioo c d, f x ∈ Set.Ioo y₁ y₂ := fun x hx ↦ by
    refine ⟨hgt x ⟨hx.1, hx.2.trans_le hdm.1.2⟩, ?_⟩
    by_contra hny
    exact absurd (csInf_le hT_b ⟨⟨hx.1.le, hx.2.le.trans hdm.1.2⟩, not_lt.mp hny⟩)
      (not_le.mpr hx.2)
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_deriv_eq_slope f hcd hdiff.continuous.continuousOn hdiff.differentiableOn
  exact ⟨ξ, hIoo ξ hξ, hslope ▸ div_pos (by linarith [hcm.2, hdm.2]) (sub_pos.mpr hcd)⟩

private lemma exists_deriv_neg_on_Ioo {f : ℝ → ℝ} {a b y₁ y₂ : ℝ}
    (hdiff : Differentiable ℝ f) (hab : a < b) (hy : y₁ < y₂) (ha : y₂ < f a) (hb : f b < y₁) :
    ∃ ξ, f ξ ∈ Set.Ioo y₁ y₂ ∧ deriv f ξ < 0 := by
  obtain ⟨ξ, hξ, hpos⟩ := exists_deriv_pos_on_Ioo (f := fun x ↦ -f x) hdiff.neg hab
    (neg_lt_neg hy) (neg_lt_neg ha) (neg_lt_neg hb)
  have hd : deriv (fun x ↦ -f x) ξ = -deriv f ξ := (hdiff ξ).hasDerivAt.neg.deriv
  exact ⟨ξ, ⟨by linarith [hξ.2], by linarith [hξ.1]⟩, by linarith⟩

/-- Analytical no-go theorem at `v = 1` for a general tilted equilibrium `Θ_P ∈ (-π / 4, π / 4)`:
no differentiable solution of `α * Θ' = (1 / 2) * sin (2 * Θ) - β` (`α > 0`) can connect `Θ_P`
at `-∞` to `π + Θ_P` at `+∞`. -/
theorem no_traveling_wall_at_speed_one_of_polar {α β Θ_P : ℝ} (hα : 0 < α)
    (hlo : -(Real.pi / 4) < Θ_P) (hhi : Θ_P < Real.pi / 4) (hsin : Real.sin (2 * Θ_P) = 2 * β)
    {Θ : ℝ → ℝ} (hdiff : Differentiable ℝ Θ)
    (hode : ∀ ξ : ℝ, α * deriv Θ ξ = (1 / 2) * Real.sin (2 * Θ ξ) - β)
    (hbot : Tendsto Θ atBot (nhds Θ_P))
    (htop : Tendsto Θ atTop (nhds (Real.pi + Θ_P))) : False := by
  obtain ⟨hΘP_lt, hy⟩ := critical_midpoint_bounds hlo hhi
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot.eventually_lt_const hΘP_lt)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (htop.eventually_const_lt
    (by linarith : (Real.pi / 2 - Θ_P + (Real.pi + Θ_P)) / 2 < Real.pi + Θ_P))
  obtain ⟨ξ, hξ_mem, hξ_pos⟩ := exists_deriv_pos_on_Ioo hdiff
    (by linarith [min_le_left A B, le_max_left A B] : min A B - 1 < max A B + 1)
    (by linarith : Real.pi / 2 - Θ_P < (Real.pi / 2 - Θ_P + (Real.pi + Θ_P)) / 2)
    (hA (min A B - 1) (by linarith [min_le_left A B]))
    (hB (max A B + 1) (by linarith [le_max_right A B]))
  have hrhs := critical_rhs_neg_on_upper_interval hlo hhi hsin
    ⟨hξ_mem.1, hξ_mem.2.trans (by linarith)⟩
  linarith [hode ξ, mul_pos hα hξ_pos]

/-- Reverse analytical no-go theorem at `v = 1`: no differentiable solution of
`α * Θ' = (1 / 2) * sin (2 * Θ) - β` (`α > 0`) can connect `π + Θ_P` at `-∞` to `Θ_P` at `+∞`. -/
theorem no_traveling_wall_at_speed_one_rev_of_polar {α β Θ_P : ℝ} (hα : 0 < α)
    (hlo : -(Real.pi / 4) < Θ_P) (hhi : Θ_P < Real.pi / 4) (hsin : Real.sin (2 * Θ_P) = 2 * β)
    {Θ : ℝ → ℝ} (hdiff : Differentiable ℝ Θ)
    (hode : ∀ ξ : ℝ, α * deriv Θ ξ = (1 / 2) * Real.sin (2 * Θ ξ) - β)
    (hbot : Tendsto Θ atBot (nhds (Real.pi + Θ_P)))
    (htop : Tendsto Θ atTop (nhds Θ_P)) : False := by
  obtain ⟨hyP₂, hy₂π⟩ := critical_midpoint_bounds hlo hhi
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot.eventually_const_lt hy₂π)
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (htop.eventually_lt_const (by linarith : Θ_P < (Θ_P + (Real.pi / 2 - Θ_P)) / 2))
  obtain ⟨ξ, hξ_mem, hξ_neg⟩ := exists_deriv_neg_on_Ioo hdiff
    (by linarith [min_le_left A B, le_max_left A B] : min A B - 1 < max A B + 1)
    (by linarith : (Θ_P + (Real.pi / 2 - Θ_P)) / 2 < Real.pi / 2 - Θ_P)
    (hA (min A B - 1) (by linarith [min_le_left A B]))
    (hB (max A B + 1) (by linarith [le_max_right A B]))
  have hrhs := critical_rhs_pos_on_lower_interval hlo hhi hsin
    ⟨(by linarith : Θ_P < (Θ_P + (Real.pi / 2 - Θ_P)) / 2).trans hξ_mem.1, hξ_mem.2⟩
  linarith [hode ξ, mul_neg_of_pos_of_neg hα hξ_neg]

/-- Explicit no-go theorem at `v = 1` for `0 ≤ β < 1 / 2` and `0 < α`: no differentiable solution
of `α * Θ' = (1 / 2) * sin (2 * Θ) - β` connects `Θ_P = (1 / 2) * arcsin (2 * β)` at `-∞` to
`π + Θ_P` at `+∞`. -/
theorem no_traveling_wall_at_speed_one {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    {Θ : ℝ → ℝ} (hdiff : Differentiable ℝ Θ)
    (hode : ∀ ξ : ℝ, α * deriv Θ ξ = (1 / 2) * Real.sin (2 * Θ ξ) - β)
    (hbot : Tendsto Θ atBot (nhds ((1 / 2) * Real.arcsin (2 * β))))
    (htop : Tendsto Θ atTop (nhds (Real.pi + (1 / 2) * Real.arcsin (2 * β)))) : False := by
  obtain ⟨hmem, hsin⟩ := tilted_polar_mem_Ico_and_sin hβ0 hβ1
  exact no_traveling_wall_at_speed_one_of_polar hα
    (by linarith [Real.pi_pos, hmem.1]) hmem.2 hsin hdiff hode hbot htop

/-- Explicit reverse no-go theorem at `v = 1` for `0 ≤ β < 1 / 2` and `0 < α`: no differentiable
solution connects `π + Θ_P` at `-∞` to `Θ_P = (1 / 2) * arcsin (2 * β)` at `+∞`. -/
theorem no_traveling_wall_at_speed_one_rev {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    {Θ : ℝ → ℝ} (hdiff : Differentiable ℝ Θ)
    (hode : ∀ ξ : ℝ, α * deriv Θ ξ = (1 / 2) * Real.sin (2 * Θ ξ) - β)
    (hbot : Tendsto Θ atBot (nhds (Real.pi + (1 / 2) * Real.arcsin (2 * β))))
    (htop : Tendsto Θ atTop (nhds ((1 / 2) * Real.arcsin (2 * β)))) : False := by
  obtain ⟨hmem, hsin⟩ := tilted_polar_mem_Ico_and_sin hβ0 hβ1
  exact no_traveling_wall_at_speed_one_rev_of_polar hα
    (by linarith [Real.pi_pos, hmem.1]) hmem.2 hsin hdiff hode hbot htop

/-- Continuum `σ`-model PDE corollary of `no_traveling_wall_at_speed_one`. -/
theorem no_continuum_sigma_model_traveling_wall_at_speed_one {α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) {Θ : ℝ → ℝ} (hdiff : Differentiable ℝ Θ)
    (hpde : ∀ ξ : ℝ, IsContinuumSigmaModelSOT 0 α β e2
      (neelSpherical (Θ ξ) 0) (nDotSpherical (Θ ξ) 0 (-deriv Θ ξ) 0)
      (nDDotSpherical (Θ ξ) 0 (-deriv Θ ξ) (deriv (deriv Θ) ξ) 0 0)
      (nDotSpherical (Θ ξ) 0 (deriv Θ ξ) 0)
      (nDDotSpherical (Θ ξ) 0 (deriv Θ ξ) (deriv (deriv Θ) ξ) 0 0))
    (hbot : Tendsto Θ atBot (nhds ((1 / 2) * Real.arcsin (2 * β))))
    (htop : Tendsto Θ atTop (nhds (Real.pi + (1 / 2) * Real.arcsin (2 * β)))) : False :=
  no_traveling_wall_at_speed_one hα hβ0 hβ1 hdiff
    (fun ξ ↦ (isContinuumSigmaModelSOT_critical_speed_one_iff α β (Θ ξ) (deriv Θ ξ)
      (deriv (deriv Θ) ξ)).mp (hpde ξ)) hbot htop

private lemma isContinuumSigmaModelSOT_dm_traveling_speed_one_deriv_iff (lam α β : ℝ)
    {Θ Θ' Θ'' : ℝ → ℝ} (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ)
    (hΘ' : ∀ ξ, HasDerivAt Θ' (Θ'' ξ) ξ) (x τ : ℝ) :
    IsContinuumSigmaModelSOT lam α β e2 (neelSpherical (Θ (x - τ)) 0)
      (deriv (fun t ↦ neelSpherical (Θ (x - t)) 0) τ)
      (deriv (fun t ↦ deriv (fun s ↦ neelSpherical (Θ (x - s)) 0) t) τ)
      (deriv (fun y ↦ neelSpherical (Θ (y - τ)) 0) x)
      (deriv (fun y ↦ deriv (fun z ↦ neelSpherical (Θ (z - τ)) 0) y) x) ↔
    α * Θ' (x - τ) = (1 / 2) * Real.sin (2 * Θ (x - τ)) - β := by
  have hsub_t : ∀ t, HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := fun t ↦
    (hasDerivAt_id t).const_sub x
  have ht1 : ∀ t, HasDerivAt (fun s ↦ Θ (x - s)) (-Θ' (x - t)) t := fun t ↦
    ((hΘ (x - t)).comp t (hsub_t t)).congr_deriv (by ring)
  have ht2 : HasDerivAt (fun t ↦ -Θ' (x - t)) (Θ'' (x - τ)) τ :=
    (((hΘ' (x - τ)).comp τ (hsub_t τ)).fun_neg).congr_deriv (by ring)
  have hnt1 : ∀ t, HasDerivAt (fun s ↦ neelSpherical (Θ (x - s)) 0)
      (nDotSpherical (Θ (x - t)) 0 (-Θ' (x - t)) 0) t := fun t ↦
    hasDerivAt_neelSpherical (ht1 t) (hasDerivAt_const t 0)
  have hnt2 : HasDerivAt (fun t ↦ deriv (fun s ↦ neelSpherical (Θ (x - s)) 0) t)
      (nDDotSpherical (Θ (x - τ)) 0 (-Θ' (x - τ)) (Θ'' (x - τ)) 0 0) τ := by
    rw [show (fun t ↦ deriv (fun s ↦ neelSpherical (Θ (x - s)) 0) t) =
        fun t ↦ nDotSpherical (Θ (x - t)) 0 (-Θ' (x - t)) 0 from
      funext fun t ↦ (hnt1 t).deriv]
    exact hasDerivAt_nDotSpherical (ht1 τ) ht2 (hasDerivAt_const τ 0) (hasDerivAt_const τ 0)
  have hsub_x : ∀ y, HasDerivAt (fun z : ℝ ↦ z - τ) 1 y := fun y ↦
    (hasDerivAt_id y).sub_const τ
  have hx1_th : ∀ y, HasDerivAt (fun z ↦ Θ (z - τ)) (Θ' (y - τ)) y := fun y ↦
    ((hΘ (y - τ)).comp y (hsub_x y)).congr_deriv (by ring)
  have hx2_th : HasDerivAt (fun y ↦ Θ' (y - τ)) (Θ'' (x - τ)) x :=
    ((hΘ' (x - τ)).comp x (hsub_x x)).congr_deriv (by ring)
  have hnx1 : ∀ y, HasDerivAt (fun z ↦ neelSpherical (Θ (z - τ)) 0)
      (nDotSpherical (Θ (y - τ)) 0 (Θ' (y - τ)) 0) y := fun y ↦
    hasDerivAt_neelSpherical (hx1_th y) (hasDerivAt_const y 0)
  have hnx2 : HasDerivAt (fun y ↦ deriv (fun z ↦ neelSpherical (Θ (z - τ)) 0) y)
      (nDDotSpherical (Θ (x - τ)) 0 (Θ' (x - τ)) (Θ'' (x - τ)) 0 0) x := by
    rw [show (fun y ↦ deriv (fun z ↦ neelSpherical (Θ (z - τ)) 0) y) =
        fun y ↦ nDotSpherical (Θ (y - τ)) 0 (Θ' (y - τ)) 0 from
      funext fun y ↦ (hnx1 y).deriv]
    exact hasDerivAt_nDotSpherical (hx1_th x) hx2_th (hasDerivAt_const x 0)
      (hasDerivAt_const x 0)
  rw [(hnt1 τ).deriv, hnt2.deriv, (hnx1 x).deriv, hnx2.deriv,
    isContinuumSigmaModelSOT_dm_e2_phi_zero_iff]
  exact isContinuumSigmaModelSOT_critical_speed_one_iff α β (Θ (x - τ)) (Θ' (x - τ))
    (Θ'' (x - τ))

/-- Derivative-form continuum `σ`-model PDE corollary of `no_traveling_wall_at_speed_one`. -/
theorem no_continuum_sigma_model_traveling_wall_at_speed_one_deriv {α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) {Θ Θ' Θ'' : ℝ → ℝ}
    (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ' (Θ'' ξ) ξ)
    (hpde : ∀ x τ : ℝ,
      let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (Θ (y - t)) 0
      IsContinuumSigmaModelSOT 0 α β e2 (n x τ)
        (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
        (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x))
    (hbot : Tendsto Θ atBot (nhds ((1 / 2) * Real.arcsin (2 * β))))
    (htop : Tendsto Θ atTop (nhds (Real.pi + (1 / 2) * Real.arcsin (2 * β)))) : False := by
  have hode : ∀ ξ : ℝ, α * deriv Θ ξ = (1 / 2) * Real.sin (2 * Θ ξ) - β := fun ξ ↦ by
    have hxt := hpde ξ 0
    dsimp only at hxt
    have ht1 : ∀ t, HasDerivAt (fun s ↦ Θ (ξ - s)) (-Θ' (ξ - t)) t := fun t ↦
      ((hΘ (ξ - t)).comp t (by simpa using ((hasDerivAt_id t).const_sub ξ))).congr_deriv
        (by ring)
    have ht2 : HasDerivAt (fun t ↦ -Θ' (ξ - t)) (Θ'' ξ) 0 := by
      have h : HasDerivAt (fun t ↦ Θ' (ξ - t)) (-Θ'' ξ) 0 :=
        ((hΘ' (ξ - 0)).comp 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).const_sub ξ))).congr_deriv
            (by simp [sub_zero])
      simpa using h.fun_neg
    have hnt1 : ∀ t, HasDerivAt (fun s ↦ neelSpherical (Θ (ξ - s)) 0)
        (nDotSpherical (Θ (ξ - t)) 0 (-Θ' (ξ - t)) 0) t := fun t ↦
      hasDerivAt_neelSpherical (ht1 t) (hasDerivAt_const t 0)
    have hnt2 : HasDerivAt (fun t ↦ deriv (fun s ↦ neelSpherical (Θ (ξ - s)) 0) t)
        (nDDotSpherical (Θ ξ) 0 (-Θ' ξ) (Θ'' ξ) 0 0) 0 := by
      rw [show (fun t ↦ deriv (fun s ↦ neelSpherical (Θ (ξ - s)) 0) t) =
          fun t ↦ nDotSpherical (Θ (ξ - t)) 0 (-Θ' (ξ - t)) 0 from
        funext fun t ↦ (hnt1 t).deriv]
      simpa [sub_zero] using hasDerivAt_nDotSpherical (ht1 0) ht2 (hasDerivAt_const 0 0)
        (hasDerivAt_const 0 0)
    have hx1 : ∀ y, HasDerivAt (fun z ↦ neelSpherical (Θ (z - 0)) 0)
        (nDotSpherical (Θ y) 0 (Θ' y) 0) y := fun y ↦ by
      simpa only [sub_zero] using hasDerivAt_neelSpherical (hΘ y) (hasDerivAt_const y 0)
    have hx2 : HasDerivAt (fun y ↦ deriv (fun z ↦ neelSpherical (Θ (z - 0)) 0) y)
        (nDDotSpherical (Θ ξ) 0 (Θ' ξ) (Θ'' ξ) 0 0) ξ := by
      rw [show (fun y ↦ deriv (fun z ↦ neelSpherical (Θ (z - 0)) 0) y) =
          fun y ↦ nDotSpherical (Θ y) 0 (Θ' y) 0 from funext fun y ↦ (hx1 y).deriv]
      exact hasDerivAt_nDotSpherical (hΘ ξ) (hΘ' ξ) (hasDerivAt_const ξ 0) (hasDerivAt_const ξ 0)
    rw [sub_zero, (hnt1 0).deriv, hnt2.deriv, (hx1 ξ).deriv, hx2.deriv] at hxt
    have hxt' : IsContinuumSigmaModelSOT 0 α β e2 (neelSpherical (Θ ξ) 0)
        (nDotSpherical (Θ ξ) 0 (-Θ' ξ) 0) (nDDotSpherical (Θ ξ) 0 (-Θ' ξ) (Θ'' ξ) 0 0)
        (nDotSpherical (Θ ξ) 0 (Θ' ξ) 0) (nDDotSpherical (Θ ξ) 0 (Θ' ξ) (Θ'' ξ) 0 0) := by
      simpa [sub_zero] using hxt
    rw [(hΘ ξ).deriv]
    exact (isContinuumSigmaModelSOT_critical_speed_one_iff α β (Θ ξ) (Θ' ξ) (Θ'' ξ)).mp hxt'
  exact no_traveling_wall_at_speed_one hα hβ0 hβ1 (fun ξ ↦ (hΘ ξ).differentiableAt) hode hbot htop

/-- Derivative-form continuum `σ`-model PDE no-go at `v = 1` for `0 ≤ β < 1 / 2` and `0 < α`
with arbitrary interfacial DM coupling `lam : ℝ` (`\label{eq:v=1}`, `DWcurrent.tex:503`). -/
theorem no_continuum_sigma_model_dm_traveling_wall_at_speed_one_deriv {lam α β : ℝ}
    (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) {Θ Θ' Θ'' : ℝ → ℝ}
    (hΘ : ∀ ξ, HasDerivAt Θ (Θ' ξ) ξ) (hΘ' : ∀ ξ, HasDerivAt Θ' (Θ'' ξ) ξ)
    (hpde : ∀ x τ : ℝ,
      let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (Θ (y - t)) 0
      IsContinuumSigmaModelSOT lam α β e2 (n x τ)
        (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
        (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x))
    (hbot : Tendsto Θ atBot (nhds ((1 / 2) * Real.arcsin (2 * β))))
    (htop : Tendsto Θ atTop (nhds (Real.pi + (1 / 2) * Real.arcsin (2 * β)))) : False := by
  have hode : ∀ ξ : ℝ, α * deriv Θ ξ = (1 / 2) * Real.sin (2 * Θ ξ) - β := fun ξ ↦ by
    have hxt := hpde ξ 0
    dsimp only at hxt
    rw [isContinuumSigmaModelSOT_dm_traveling_speed_one_deriv_iff lam α β hΘ hΘ' ξ 0,
      sub_zero] at hxt
    rw [(hΘ ξ).deriv]
    exact hxt
  exact no_traveling_wall_at_speed_one hα hβ0 hβ1 (fun ξ ↦ (hΘ ξ).differentiableAt)
    hode hbot htop

/-! ### Power-law critical domain wall at `β = 1 / 2, v = 1` -/

/-- Exact power-law critical domain-wall profile `Θ(ξ) = 3π / 4 - arctan ((ξ - ξ₀) / α)` at
`β = 1 / 2` and `v = 1`. -/
noncomputable def powerLawWall (α ξ₀ ξ : ℝ) : ℝ :=
  3 * Real.pi / 4 - Real.arctan ((ξ - ξ₀) / α)

lemma powerLawWall_def (α ξ₀ ξ : ℝ) :
    powerLawWall α ξ₀ ξ = 3 * Real.pi / 4 - Real.arctan ((ξ - ξ₀) / α) := by rw [powerLawWall]

@[simp] theorem powerLawWall_self (α ξ₀ : ℝ) : powerLawWall α ξ₀ ξ₀ = 3 * Real.pi / 4 := by
  rw [powerLawWall_def, sub_self, zero_div, Real.arctan_zero, sub_zero]

theorem powerLawWall_mem_Ioo (α ξ₀ ξ : ℝ) :
    powerLawWall α ξ₀ ξ ∈ Set.Ioo (Real.pi / 4) (5 * Real.pi / 4) := by
  rw [powerLawWall_def]
  exact ⟨by linarith [Real.arctan_lt_pi_div_two ((ξ - ξ₀) / α)],
    by linarith [Real.neg_pi_div_two_lt_arctan ((ξ - ξ₀) / α)]⟩

/-- Choosing `ξ₀ = -α` centers the power-law wall at `Θ(0) = π / 2`. -/
@[simp] theorem powerLawWall_shift_neg_at_zero {α : ℝ} (hα : α ≠ 0) :
    powerLawWall α (-α) 0 = Real.pi / 2 := by
  rw [powerLawWall_def, sub_neg_eq_add, zero_add, div_self hα, Real.arctan_one]; ring

/-- Shifted tangent identity `tan (Θ + π / 4) = -(ξ - ξ₀) / α`. -/
theorem tan_powerLawWall_add_pi_div_four (α ξ₀ ξ : ℝ) :
    Real.tan (powerLawWall α ξ₀ ξ + Real.pi / 4) = -(ξ - ξ₀) / α := by
  rw [powerLawWall_def,
    show 3 * Real.pi / 4 - Real.arctan ((ξ - ξ₀) / α) + Real.pi / 4 =
      Real.pi - Real.arctan ((ξ - ξ₀) / α) by ring,
    Real.tan_pi_sub, Real.tan_arctan, neg_div]

/-- Tangent form `tan Θ = ((ξ - ξ₀) + α) / ((ξ - ξ₀) - α)`. -/
theorem tan_powerLawWall {α ξ₀ ξ : ℝ} (hα : α ≠ 0) (hdiff : ξ - ξ₀ ≠ α) :
    Real.tan (powerLawWall α ξ₀ ξ) = ((ξ - ξ₀) + α) / ((ξ - ξ₀) - α) := by
  rw [powerLawWall_def, Real.tan_eq_sin_div_cos,
    show 3 * Real.pi / 4 - Real.arctan ((ξ - ξ₀) / α) =
      Real.pi - (Real.pi / 4 + Real.arctan ((ξ - ξ₀) / α)) by ring,
    Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_add, Real.cos_add,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hcos_pos : 0 < Real.cos (Real.arctan ((ξ - ξ₀) / α)) := by
    rw [Real.cos_arctan]; positivity
  have hsin : Real.sin (Real.arctan ((ξ - ξ₀) / α)) =
      ((ξ - ξ₀) / α) * Real.cos (Real.arctan ((ξ - ξ₀) / α)) := by
    rw [Real.sin_arctan, Real.cos_arctan]; ring
  have hne : Real.sqrt 2 / 2 * Real.cos (Real.arctan ((ξ - ξ₀) / α)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero) hcos_pos.ne'
  rw [hsin, show Real.sqrt 2 / 2 * Real.cos (Real.arctan ((ξ - ξ₀) / α)) +
      Real.sqrt 2 / 2 * ((ξ - ξ₀) / α * Real.cos (Real.arctan ((ξ - ξ₀) / α))) =
      Real.sqrt 2 / 2 * Real.cos (Real.arctan ((ξ - ξ₀) / α)) * (1 + (ξ - ξ₀) / α) by ring,
    show -(Real.sqrt 2 / 2 * Real.cos (Real.arctan ((ξ - ξ₀) / α)) -
      Real.sqrt 2 / 2 * ((ξ - ξ₀) / α * Real.cos (Real.arctan ((ξ - ξ₀) / α)))) =
      Real.sqrt 2 / 2 * Real.cos (Real.arctan ((ξ - ξ₀) / α)) * ((ξ - ξ₀) / α - 1) by ring,
    mul_div_mul_left _ _ hne]
  have hsub : (ξ - ξ₀) - α ≠ 0 := sub_ne_zero.mpr hdiff
  field_simp [hα, hsub]
  ring

/-- First-order derivative `HasDerivAt` of `powerLawWall` (`α ≠ 0`). -/
theorem hasDerivAt_powerLawWall {α : ℝ} (hα : α ≠ 0) (ξ₀ ξ : ℝ) :
    HasDerivAt (powerLawWall α ξ₀) (-α / (α ^ 2 + (ξ - ξ₀) ^ 2)) ξ := by
  have hat := ((Real.hasDerivAt_arctan ((ξ - ξ₀) / α)).comp ξ
    (((hasDerivAt_id ξ).sub_const ξ₀).div_const α)).const_sub (3 * Real.pi / 4)
  have hfun : (fun x : ℝ ↦ 3 * Real.pi / 4 - (Real.arctan ∘ fun x ↦ (id x - ξ₀) / α) x) =
      powerLawWall α ξ₀ := funext fun x ↦ (powerLawWall_def α ξ₀ x).symm
  rw [hfun] at hat
  refine hat.congr_deriv ?_
  field_simp [hα]

theorem deriv_powerLawWall {α : ℝ} (hα : α ≠ 0) (ξ₀ ξ : ℝ) :
    deriv (powerLawWall α ξ₀) ξ = -α / (α ^ 2 + (ξ - ξ₀) ^ 2) :=
  (hasDerivAt_powerLawWall hα ξ₀ ξ).deriv

/-- `powerLawWall α ξ₀` solves `α * Θ' = -cos (Θ + π / 4) ^ 2 = (1 / 2) * (sin (2 * Θ) - 1)`. -/
theorem powerLawWall_satisfies_critical_ode {α : ℝ} (hα : α ≠ 0) (ξ₀ ξ : ℝ) :
    α * deriv (powerLawWall α ξ₀) ξ =
      (1 / 2) * (Real.sin (2 * powerLawWall α ξ₀ ξ) - 1) := by
  rw [deriv_powerLawWall hα]
  have hmul : α * (-α / (α ^ 2 + (ξ - ξ₀) ^ 2)) = -(α ^ 2 / (α ^ 2 + (ξ - ξ₀) ^ 2)) := by ring
  have hcos : Real.cos (powerLawWall α ξ₀ ξ + Real.pi / 4) ^ 2 =
      α ^ 2 / (α ^ 2 + (ξ - ξ₀) ^ 2) := by
    rw [powerLawWall_def,
      show 3 * Real.pi / 4 - Real.arctan ((ξ - ξ₀) / α) + Real.pi / 4 =
        Real.pi - Real.arctan ((ξ - ξ₀) / α) by ring,
      Real.cos_pi_sub, neg_sq, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [hα]
  linarith [critical_rhs_at_half (powerLawWall α ξ₀ ξ), hcos, hmul]

/-- `powerLawWall α ξ₀` yields an exact `v = 1` traveling-wave solution of the continuum
`σ`-model PDE at `β = 1 / 2`. -/
theorem isContinuumSigmaModelSOT_powerLawWall {α : ℝ} (hα : α ≠ 0) (ξ₀ ξ : ℝ) :
    IsContinuumSigmaModelSOT 0 α (1 / 2) e2
      (neelSpherical (powerLawWall α ξ₀ ξ) 0)
      (nDotSpherical (powerLawWall α ξ₀ ξ) 0 (-deriv (powerLawWall α ξ₀) ξ) 0)
      (nDDotSpherical (powerLawWall α ξ₀ ξ) 0 (-deriv (powerLawWall α ξ₀) ξ)
        (deriv (deriv (powerLawWall α ξ₀)) ξ) 0 0)
      (nDotSpherical (powerLawWall α ξ₀ ξ) 0 (deriv (powerLawWall α ξ₀) ξ) 0)
      (nDDotSpherical (powerLawWall α ξ₀ ξ) 0 (deriv (powerLawWall α ξ₀) ξ)
        (deriv (deriv (powerLawWall α ξ₀)) ξ) 0 0) := by
  rw [isContinuumSigmaModelSOT_critical_speed_one_iff]
  linarith [powerLawWall_satisfies_critical_ode hα ξ₀ ξ]

/-- Second-order `HasDerivAt` of `powerLawWall` (`α ≠ 0`). -/
theorem hasDerivAt_deriv_powerLawWall {α : ℝ} (hα : α ≠ 0) (ξ₀ ξ : ℝ) :
    HasDerivAt (deriv (powerLawWall α ξ₀))
      (2 * α * (ξ - ξ₀) / (α ^ 2 + (ξ - ξ₀) ^ 2) ^ 2) ξ := by
  have hden : 0 < α ^ 2 + (ξ - ξ₀) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα) (sq_nonneg _)
  have hsub : HasDerivAt (fun x : ℝ ↦ x - ξ₀) 1 ξ := (hasDerivAt_id ξ).sub_const ξ₀
  have hden_deriv : HasDerivAt (fun x : ℝ ↦ α ^ 2 + (x - ξ₀) ^ 2) (2 * (ξ - ξ₀)) ξ := by
    exact ((hsub.pow 2).const_add (α ^ 2)).congr_deriv (by norm_num)
  rw [funext (deriv_powerLawWall hα ξ₀)]
  exact ((hasDerivAt_const ξ (-α)).div hden_deriv hden.ne').congr_deriv (by ring)

/-- Literal-`deriv` continuum `σ`-model PDE solution for `powerLawWall` at `β = 1 / 2`, `v = 1`,
valid for arbitrary interfacial Dzyaloshinskii-Moriya coupling `lam : ℝ` (`DWcurrent.tex:503`). -/
theorem isContinuumSigmaModelSOT_dm_powerLawWall_deriv (lam : ℝ) {α : ℝ} (hα : α ≠ 0)
    (ξ₀ x τ : ℝ) :
    let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (powerLawWall α ξ₀ (y - t)) 0
    IsContinuumSigmaModelSOT lam α (1 / 2) e2 (n x τ)
      (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
      (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) := by
  intro n
  dsimp only [n]
  have hΘ : ∀ ξ, HasDerivAt (powerLawWall α ξ₀) (deriv (powerLawWall α ξ₀) ξ) ξ := fun ξ ↦ by
    have h := hasDerivAt_powerLawWall hα ξ₀ ξ
    rwa [← h.deriv] at h
  have hΘ' : ∀ ξ, HasDerivAt (deriv (powerLawWall α ξ₀))
      (deriv (deriv (powerLawWall α ξ₀)) ξ) ξ := fun ξ ↦ by
    have h := hasDerivAt_deriv_powerLawWall hα ξ₀ ξ
    rwa [← h.deriv] at h
  rw [isContinuumSigmaModelSOT_dm_traveling_speed_one_deriv_iff lam α (1 / 2) hΘ hΘ' x τ]
  linarith [powerLawWall_satisfies_critical_ode hα ξ₀ (x - τ)]

/-- Literal-`deriv` continuum `σ`-model PDE solution for `powerLawWall` without DM (`lam = 0`). -/
theorem isContinuumSigmaModelSOT_powerLawWall_deriv {α : ℝ} (hα : α ≠ 0) (ξ₀ x τ : ℝ) :
    let n : ℝ → ℝ → Vec3 := fun y t ↦ neelSpherical (powerLawWall α ξ₀ (y - t)) 0
    IsContinuumSigmaModelSOT 0 α (1 / 2) e2 (n x τ)
      (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
      (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) :=
  isContinuumSigmaModelSOT_dm_powerLawWall_deriv 0 hα ξ₀ x τ

/-- Non-vacuity witness for `IsContinuumSigmaModelSOT` with `p̂ = ê₂`, positive DM coupling `lam`,
and positive damping `α` via `powerLawWall` (`DWcurrent.tex:503`). -/
theorem nonvacuity_isContinuumSigmaModelSOT_e2_powerLawWall :
    ∃ (lam α : ℝ) (n : ℝ → ℝ → Vec3),
      0 < lam ∧ 0 < α ∧ (∀ x τ, dot3 (n x τ) (n x τ) = 1) ∧ n 0 0 ≠ n 1 0 ∧
      ∀ x τ, IsContinuumSigmaModelSOT lam α (1 / 2) e2 (n x τ)
        (deriv (fun t ↦ n x t) τ) (deriv (fun t ↦ deriv (fun s ↦ n x s) t) τ)
        (deriv (fun y ↦ n y τ) x) (deriv (fun y ↦ deriv (fun z ↦ n z τ) y) x) := by
  refine ⟨1, 1, fun y t ↦ neelSpherical (powerLawWall 1 0 (y - t)) 0,
    one_pos, one_pos, fun x τ ↦ dot3_neelSpherical_self _ 0, ?_,
    fun x τ ↦ isContinuumSigmaModelSOT_dm_powerLawWall_deriv 1 one_ne_zero 0 x τ⟩
  intro h
  have h2 := congrFun h 2
  dsimp only at h2
  have h0 : powerLawWall 1 0 (0 - 0) = 3 * Real.pi / 4 := by
    rw [sub_zero, powerLawWall_self]
  have h1 : powerLawWall 1 0 (1 - 0) = Real.pi / 2 := by
    rw [sub_zero, powerLawWall_def, sub_zero, div_one, Real.arctan_one]
    ring
  rw [neelSpherical_two, neelSpherical_two, h0, h1, Real.cos_pi_div_two,
    show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four] at h2
  linarith [Real.sqrt_pos.mpr two_pos]

/-- Left asymptotic limit `powerLawWall α ξ₀ ξ → 5π / 4` as `ξ → -∞` (for `α > 0`). -/
theorem tendsto_powerLawWall_atBot {α : ℝ} (hα : 0 < α) (ξ₀ : ℝ) :
    Tendsto (powerLawWall α ξ₀) atBot (nhds (5 * Real.pi / 4)) := by
  have harg := (tendsto_atBot_add_const_right atBot (-ξ₀) tendsto_id).atBot_div_const hα
  have hlim := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp harg).const_sub
    (3 * Real.pi / 4)
  rw [show 3 * Real.pi / 4 - -(Real.pi / 2) = 5 * Real.pi / 4 by ring] at hlim
  rwa [show powerLawWall α ξ₀ = fun ξ ↦ 3 * Real.pi / 4 - Real.arctan ((ξ - ξ₀) / α) from
    funext (powerLawWall_def α ξ₀)]

/-- Right asymptotic limit `powerLawWall α ξ₀ ξ → π / 4` as `ξ → +∞` (for `α > 0`). -/
theorem tendsto_powerLawWall_atTop {α : ℝ} (hα : 0 < α) (ξ₀ : ℝ) :
    Tendsto (powerLawWall α ξ₀) atTop (nhds (Real.pi / 4)) := by
  have harg := (tendsto_atTop_add_const_right atTop (-ξ₀) tendsto_id).atTop_div_const hα
  have hlim := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg).const_sub
    (3 * Real.pi / 4)
  rw [show 3 * Real.pi / 4 - Real.pi / 2 = Real.pi / 4 by ring] at hlim
  rwa [show powerLawWall α ξ₀ = fun ξ ↦ 3 * Real.pi / 4 - Real.arctan ((ξ - ξ₀) / α) from
    funext (powerLawWall_def α ξ₀)]

/-- Algebraic power-law tail asymptotic at `-∞`:
`((ξ - ξ₀) / α) * (powerLawWall α ξ₀ ξ - 5π / 4) → 1` as `ξ → -∞`. -/
theorem tendsto_powerLawWall_tail_atBot {α : ℝ} (hα : 0 < α) (ξ₀ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ((ξ - ξ₀) / α) * (powerLawWall α ξ₀ ξ - 5 * Real.pi / 4))
      atBot (nhds 1) := by
  have h0 := (Real.hasDerivAt_arctan 0).tendsto_slope.mono_left
    (nhdsWithin_mono (0 : ℝ) (fun (_ : ℝ) (hx : _ ∈ Set.Iio (0 : ℝ)) ↦ ne_of_lt hx))
  have hslope : Tendsto (fun x : ℝ ↦ slope Real.arctan 0 x⁻¹) atBot (nhds 1) := by
    have h1 := h0.comp tendsto_inv_atBot_nhdsLT_zero; norm_num at h1; exact h1
  have hsub : Tendsto (fun x : ℝ ↦ x * (-(Real.pi / 2) - Real.arctan x)) atBot (nhds 1) := by
    refine hslope.congr' (eventually_atBot.mpr ⟨-1, fun x hx ↦ ?_⟩)
    have hinv := Real.arctan_inv_of_neg (by linarith : x < 0)
    rw [slope_def_field, Real.arctan_zero, sub_zero, sub_zero, div_eq_mul_inv, inv_inv, hinv]
    ring
  have harg := (tendsto_atBot_add_const_right atBot (-ξ₀) tendsto_id).atBot_div_const hα
  exact (hsub.comp harg).congr fun ξ ↦ by
    simp only [Function.comp_apply, id_eq, powerLawWall_def]; ring_nf

/-- Algebraic power-law tail asymptotic at `+∞`:
`((ξ - ξ₀) / α) * (powerLawWall α ξ₀ ξ - π / 4) → 1` as `ξ → +∞`. -/
theorem tendsto_powerLawWall_tail_atTop {α : ℝ} (hα : 0 < α) (ξ₀ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ ((ξ - ξ₀) / α) * (powerLawWall α ξ₀ ξ - Real.pi / 4))
      atTop (nhds 1) := by
  have h0 := (Real.hasDerivAt_arctan 0).tendsto_slope.mono_left
    (nhdsWithin_mono (0 : ℝ) (fun (_ : ℝ) (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx))
  have hslope : Tendsto (fun x : ℝ ↦ slope Real.arctan 0 x⁻¹) atTop (nhds 1) := by
    have h1 := h0.comp tendsto_inv_atTop_nhdsGT_zero; norm_num at h1; exact h1
  have hsub : Tendsto (fun x : ℝ ↦ x * (Real.pi / 2 - Real.arctan x)) atTop (nhds 1) := by
    refine hslope.congr' (eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
    have hinv := Real.arctan_inv_of_pos (by linarith : 0 < x)
    rw [slope_def_field, Real.arctan_zero, sub_zero, sub_zero, div_eq_mul_inv, inv_inv, hinv]
    ring
  have harg := (tendsto_atTop_add_const_right atTop (-ξ₀) tendsto_id).atTop_div_const hα
  exact (hsub.comp harg).congr fun ξ ↦ by
    simp only [Function.comp_apply, id_eq, powerLawWall_def]; ring_nf

/-- The centered power-law wall `powerLawWall α (-α)` is asymmetric around `Θ = π / 2` at
`ξ = 0`. -/
theorem powerLawWall_asymmetric_about_pi_div_two {α : ℝ} (hα : α ≠ 0) :
    powerLawWall α (-α) (-α) - Real.pi / 2 ≠ -(powerLawWall α (-α) α - Real.pi / 2) := by
  rw [powerLawWall_self, powerLawWall_def, sub_neg_eq_add,
    show (α + α) / α = 2 by field_simp [hα]; ring]
  exact fun h ↦ (Real.arctan_lt_pi_div_two 2).ne (by linarith)

/-! ### Domain-wall width formulas and Lorentz-invariant comparison -/

/-- Signed inflection inverse slope `1 / Θ'(ξ₀) = -α` of the critical power-law domain wall. -/
theorem inv_deriv_powerLawWall_inflection {α : ℝ} (hα : α ≠ 0) (ξ₀ : ℝ) :
    1 / deriv (powerLawWall α ξ₀) ξ₀ = -α := by
  rw [deriv_powerLawWall hα]; field_simp [hα]; ring

/-- Inflection width `1 / |Θ'(ξ₀)| = |α|` of the critical power-law domain wall. -/
theorem inv_abs_deriv_powerLawWall_inflection {α : ℝ} (hα : α ≠ 0) (ξ₀ : ℝ) :
    1 / |deriv (powerLawWall α ξ₀) ξ₀| = |α| := by
  rw [← abs_one, ← abs_div, inv_deriv_powerLawWall_inflection hα ξ₀, abs_neg]

/-- Signed inverse slope `1 / Θ'` evaluated at `Θ = π / 2` (`ξ₀ = -α`, `ξ = 0`) equals `-2 * α`. -/
theorem inv_deriv_powerLawWall_center {α : ℝ} (hα : α ≠ 0) :
    1 / deriv (powerLawWall α (-α)) 0 = -2 * α := by
  rw [deriv_powerLawWall hα]; field_simp [hα]; ring

/-- Wall width `1 / |Θ'|` evaluated at `Θ = π / 2` (`ξ₀ = -α`, `ξ = 0`) equals `2 * |α|`. -/
theorem inv_abs_deriv_powerLawWall_center {α : ℝ} (hα : α ≠ 0) :
    1 / |deriv (powerLawWall α (-α)) 0| = 2 * |α| := by
  rw [← abs_one, ← abs_div, inv_deriv_powerLawWall_center hα, abs_mul, abs_neg,
    abs_of_pos two_pos]

/-- Lorentz-invariant domain-wall width `ℓ(v) = √(1 - v²)`. -/
noncomputable def lorentzWidth (v : ℝ) : ℝ := Real.sqrt (1 - v ^ 2)

lemma lorentzWidth_def (v : ℝ) : lorentzWidth v = Real.sqrt (1 - v ^ 2) := by rw [lorentzWidth]

@[simp] theorem lorentzWidth_zero : lorentzWidth 0 = 1 := by rw [lorentzWidth_def]; norm_num
@[simp] theorem lorentzWidth_one : lorentzWidth 1 = 0 := by rw [lorentzWidth_def]; norm_num
@[simp] theorem lorentzWidth_neg (v : ℝ) : lorentzWidth (-v) = lorentzWidth v := by
  rw [lorentzWidth_def, lorentzWidth_def, neg_sq]

theorem lorentzWidth_pos {v : ℝ} (hv : |v| < 1) : 0 < lorentzWidth v := by
  rw [lorentzWidth_def, Real.sqrt_pos]; nlinarith [abs_lt.mp hv]

/-- For `|v| < 1`, the Lorentz-contracted width `1 / Θ'` at `Θ = π / 2` matches
`lorentzWidth v = √(1 - v²)`. -/
theorem inv_deriv_dwTheta_lorentzWidth {v : ℝ} (hv : |v| < 1) :
    1 / deriv (dwTheta 1 0 (lorentzWidth v)) 0 = lorentzWidth v := by
  have hpos := lorentzWidth_pos hv
  rw [deriv_dwTheta hpos.ne']
  simp only [sub_self, mul_zero, zero_div, Real.cosh_zero, inv_one, mul_one]
  field_simp [hpos.ne']

/-- For `|v| < 1` and descending wall polarity `σ = -1`, the width `1 / |Θ'|` at `Θ = π / 2`
also matches `lorentzWidth v = √(1 - v²)`. -/
theorem inv_deriv_dwTheta_neg_one_lorentzWidth {v : ℝ} (hv : |v| < 1) :
    1 / |deriv (dwTheta (-1) 0 (lorentzWidth v)) 0| = lorentzWidth v := by
  have hpos := lorentzWidth_pos hv
  rw [deriv_dwTheta hpos.ne']
  simp only [sub_self, mul_zero, zero_div, Real.cosh_zero, inv_one, mul_one, abs_div, abs_neg,
    abs_one, abs_of_pos hpos]
  field_simp [hpos.ne']

/-- For `|v| < 1` and `σ² = 1`, `dwTheta σ ξ₀ (lorentzWidth v)` solves the conservative (`α = 0`,
`β = 0`) traveling-wave equation `(1 - v²) Θ'' = sin Θ cos Θ`. -/
theorem dwTheta_lorentzWidth_solves_conservative_ode {σ : ℝ} (hσ : σ ^ 2 = 1)
    {v : ℝ} (hv : |v| < 1) (ξ₀ ξ : ℝ) :
    (1 - v ^ 2) * deriv (deriv (dwTheta σ ξ₀ (lorentzWidth v))) ξ =
      Real.sin (dwTheta σ ξ₀ (lorentzWidth v) ξ) *
        Real.cos (dwTheta σ ξ₀ (lorentzWidth v) ξ) := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith [abs_lt.mp hv]
  rw [(hasDerivAt_deriv_dwTheta_of_sq_eq_one hσ (lorentzWidth_pos hv).ne' ξ₀ ξ).deriv,
    lorentzWidth_def, Real.sq_sqrt h1v.le]
  field_simp [h1v.ne']

/-! ### Nonlinear trailing power-law tail at `β = 1 / 2` (`ξ → -∞`) -/

/-- Exact trigonometric reduction of the traveling-wave ODE at `β = 1 / 2` under the shift
`Θ = 5π / 4 + θ`: `(1 - v²) θ'' + α v θ' = sin(5π / 4 + θ) cos(5π / 4 + θ) - 1 / 2` is
equivalent to `(1 - v²) θ'' + α v θ' + sin² θ = 0`. -/
theorem traveling_ode_at_half_shift_five_pi_div_four (α v θ θ' θ'' : ℝ) :
    (1 - v ^ 2) * θ'' + α * v * θ' =
        Real.sin (5 * Real.pi / 4 + θ) * Real.cos (5 * Real.pi / 4 + θ) - 1 / 2 ↔
      (1 - v ^ 2) * θ'' + α * v * θ' + Real.sin θ ^ 2 = 0 := by
  have hsc : Real.sin (5 * Real.pi / 4 + θ) * Real.cos (5 * Real.pi / 4 + θ) - 1 / 2 =
      -(Real.sin θ ^ 2) := by
    have h2 : Real.sin (2 * (5 * Real.pi / 4 + θ)) = Real.cos (2 * θ) := by
      rw [show 2 * (5 * Real.pi / 4 + θ) = (2 * θ + Real.pi / 2) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_pi_div_two]
    have hsin2 := Real.sin_two_mul (5 * Real.pi / 4 + θ)
    have hcos2 := Real.cos_two_mul' θ
    have hpyth := Real.sin_sq_add_cos_sq θ
    linarith
  rw [hsc]
  constructor <;> intro h <;> linarith

/-- Elementary `O(θ⁴)` remainder bound `|sin² θ - θ²| ≤ θ⁴ / 3`, justifying the small-angle
asymptotic equation `(1 - v²) θ'' + α v θ' + θ² = 0` from `(1 - v²) θ'' + α v θ' + sin² θ = 0`. -/
theorem abs_sin_sq_sub_sq_le (θ : ℝ) : |Real.sin θ ^ 2 - θ ^ 2| ≤ θ ^ 4 / 3 := by
  have hnn : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → f 0 = 0 →
      (∀ t, 0 ≤ t → 0 ≤ f' t) → ∀ x, 0 ≤ x → 0 ≤ f x := fun hf h0 hge x hx ↦
    h0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hf t).deriv ▸ hge t (interior_subset ht)) le_rfl hx hx
  have h1 : ∀ x, 0 ≤ x → 0 ≤ x ^ 2 / 2 - (1 - Real.cos x) :=
    hnn (fun t ↦ (((hasDerivAt_pow 2 t).div_const 2).sub
      ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))).congr_deriv (by ring))
      (by norm_num) (fun t ht ↦ sub_nonneg.mpr (Real.sin_le ht))
  have h2 : ∀ x, 0 ≤ x → 0 ≤ x ^ 3 / 6 - (x - Real.sin x) :=
    hnn (fun t ↦ (((hasDerivAt_pow 3 t).div_const 6).sub
      ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))).congr_deriv (by ring))
      (by norm_num) h1
  have habs : 0 ≤ |θ| := abs_nonneg θ
  have hsin_sq : Real.sin |θ| ^ 2 = Real.sin θ ^ 2 := by
    rcases le_total 0 θ with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
  have hle : Real.sin |θ| ≤ |θ| := Real.sin_le habs
  have hge : -|θ| ≤ Real.sin |θ| := by
    have := (abs_le.mp (Real.abs_sin_le_abs (x := |θ|))).1; rwa [abs_of_nonneg habs] at this
  have hprod : (|θ| - Real.sin |θ|) * (|θ| + Real.sin |θ|) ≤ (|θ| ^ 3 / 6) * (2 * |θ|) :=
    mul_le_mul (by linarith [h2 |θ| habs]) (by linarith) (by linarith) (by positivity)
  have hpow4 : |θ| ^ 4 = θ ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [← hsin_sq, ← sq_abs θ, abs_of_nonpos (by nlinarith [sub_nonneg.mpr hle]), neg_sub]
  nlinarith [hprod, hpow4]

/-- Trailing algebraic power-law tail profile `θ(ξ) = α v / ξ`. -/
noncomputable def powerLawTail (α v ξ : ℝ) : ℝ := α * v / ξ

lemma powerLawTail_def (α v ξ : ℝ) : powerLawTail α v ξ = α * v / ξ := by rw [powerLawTail]

theorem hasDerivAt_powerLawTail (α v : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (powerLawTail α v) (-(α * v) / ξ ^ 2) ξ := by
  have h := (hasDerivAt_inv hξ).const_mul (α * v)
  rw [show (fun x : ℝ ↦ α * v * x⁻¹) = powerLawTail α v from
    funext fun x ↦ by rw [powerLawTail_def, div_eq_mul_inv]] at h
  exact h.congr_deriv (by ring)

theorem deriv_powerLawTail (α v : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (powerLawTail α v) ξ = -(α * v) / ξ ^ 2 :=
  (hasDerivAt_powerLawTail α v hξ).deriv

theorem hasDerivAt_deriv_powerLawTail (α v : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (deriv (powerLawTail α v)) (2 * α * v / ξ ^ 3) ξ := by
  have hd := ((hasDerivAt_pow 2 ξ).inv (pow_ne_zero 2 hξ)).const_mul (-(α * v))
  rw [show (fun y : ℝ ↦ -(α * v) * (fun x : ℝ ↦ x ^ 2)⁻¹ y) = fun x : ℝ ↦ -(α * v) / x ^ 2 from
    funext fun x ↦ by simp [div_eq_mul_inv]] at hd
  refine (hd.congr_deriv (by field_simp [hξ]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hξ] with x hx using deriv_powerLawTail α v hx

theorem deriv_deriv_powerLawTail (α v : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (deriv (powerLawTail α v)) ξ = 2 * α * v / ξ ^ 3 :=
  (hasDerivAt_deriv_powerLawTail α v hξ).deriv

/-- `powerLawTail α v` solves the leading asymptotic balance `α v θ' + θ² = 0` (`ξ ≠ 0`). -/
theorem powerLawTail_satisfies_asymptotic_ode (α v : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    α * v * deriv (powerLawTail α v) ξ + powerLawTail α v ξ ^ 2 = 0 := by
  rw [deriv_powerLawTail α v hξ, powerLawTail_def]; field_simp [hξ]; ring

/-- Along `powerLawTail α v`, the inertial term `(1 - v²) θ''` is subleading relative to the
damping term `α v θ'` as `ξ → -∞` (`α ≠ 0`, `v ≠ 0`). -/
theorem tendsto_powerLawTail_second_deriv_ratio_atBot {α v : ℝ} (hα : α ≠ 0) (hv : v ≠ 0) :
    Tendsto (fun ξ : ℝ ↦ ((1 - v ^ 2) * deriv (deriv (powerLawTail α v)) ξ) /
      (α * v * deriv (powerLawTail α v) ξ)) atBot (nhds 0) := by
  have hlim : Tendsto (fun ξ : ℝ ↦ (-(2 * (1 - v ^ 2)) / (α * v)) * ξ⁻¹) atBot (nhds 0) := by
    simpa only [mul_zero] using
      ((tendsto_inv_atBot_nhdsLT_zero (𝕜 := ℝ)).mono_right nhdsWithin_le_nhds).const_mul
        (-(2 * (1 - v ^ 2)) / (α * v))
  refine hlim.congr' (eventually_atBot.mpr ⟨-1, fun ξ hξ ↦ ?_⟩)
  have hξ0 : ξ ≠ 0 := by linarith
  dsimp only
  rw [deriv_deriv_powerLawTail α v hξ0, deriv_powerLawTail α v hξ0]; field_simp [hα, hv, hξ0]

/-! ### Linearized tail decay rates for `0 ≤ β < 1 / 2` and `0 < v < 1` -/

/-- Discriminant `(α v)² + 4(1 - v²) √(1 - 4β²)` of the linearized tail characteristic
quadratic. -/
noncomputable def linearTailDiscriminant (α v β : ℝ) : ℝ :=
  (α * v) ^ 2 + 4 * (1 - v ^ 2) * Real.sqrt (1 - 4 * β ^ 2)

/-- Positive characteristic root `r₁ > 0` of `(1 - v²) r² + α v r - cos(2 Θ_P) = 0`. -/
noncomputable def linearTailPosRoot (α v β : ℝ) : ℝ :=
  (-(α * v) + Real.sqrt (linearTailDiscriminant α v β)) / (2 * (1 - v ^ 2))

/-- Negative characteristic root `r₂ < -α v / (1 - v²) < 0` of
`(1 - v²) r² + α v r - cos(2 Θ_P) = 0`. -/
noncomputable def linearTailNegRoot (α v β : ℝ) : ℝ :=
  (-(α * v) - Real.sqrt (linearTailDiscriminant α v β)) / (2 * (1 - v ^ 2))

lemma linearTailDiscriminant_def (α v β : ℝ) : linearTailDiscriminant α v β =
    (α * v) ^ 2 + 4 * (1 - v ^ 2) * Real.sqrt (1 - 4 * β ^ 2) := by rw [linearTailDiscriminant]

lemma linearTailPosRoot_def (α v β : ℝ) : linearTailPosRoot α v β =
    (-(α * v) + Real.sqrt (linearTailDiscriminant α v β)) / (2 * (1 - v ^ 2)) := by
  rw [linearTailPosRoot]

lemma linearTailNegRoot_def (α v β : ℝ) : linearTailNegRoot α v β =
    (-(α * v) - Real.sqrt (linearTailDiscriminant α v β)) / (2 * (1 - v ^ 2)) := by
  rw [linearTailNegRoot]

/-- Relation `cos (2 * Θ_P) = √(1 - 4 β²)` for `Θ_P ∈ (-π / 4, π / 4)` with
`sin (2 * Θ_P) = 2 * β`. -/
theorem cos_two_tilted_polar {β Θ_P : ℝ} (hlo : -(Real.pi / 4) < Θ_P) (hhi : Θ_P < Real.pi / 4)
    (hsin : Real.sin (2 * Θ_P) = 2 * β) : Real.cos (2 * Θ_P) = Real.sqrt (1 - 4 * β ^ 2) := by
  have hcos_pos : 0 < Real.cos (2 * Θ_P) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsq : Real.cos (2 * Θ_P) ^ 2 = 1 - 4 * β ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * Θ_P); rw [hsin] at hsc; linarith
  rw [← hsq, Real.sqrt_sq hcos_pos.le]

/-- Explicit `arcsin` specialization of `cos (2 * Θ_P) = √(1 - 4 β²)`. -/
theorem cos_two_arcsin_tilted_polar (β : ℝ) :
    Real.cos (2 * ((1 / 2) * Real.arcsin (2 * β))) = Real.sqrt (1 - 4 * β ^ 2) := by
  rw [show 2 * ((1 / 2) * Real.arcsin (2 * β)) = Real.arcsin (2 * β) by ring, Real.cos_arcsin]
  ring_nf

/-- Linearization of `(1 - v²) Θ'' + α v Θ' - ((1 / 2) sin (2 Θ) - β)` along
`Θ(ξ) = Θ_P + ε δ(ξ)` at `ε = 0` yields `(1 - v²) δ'' + α v δ' - cos (2 Θ_P) δ`. -/
theorem hasDerivAt_traveling_ode_linearization (α β v Θ_P : ℝ) (δ δ' δ'' : ℝ → ℝ) (ξ : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ (1 - v ^ 2) * (ε * δ'' ξ) + α * v * (ε * δ' ξ) -
        ((1 / 2) * Real.sin (2 * (Θ_P + ε * δ ξ)) - β))
      ((1 - v ^ 2) * δ'' ξ + α * v * δ' ξ - Real.cos (2 * Θ_P) * δ ξ) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (δ'' ξ)).const_mul (1 - v ^ 2)
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const (δ' ξ)).const_mul (α * v)
  have harg := ((((hasDerivAt_id (0 : ℝ)).mul_const (δ ξ)).const_add Θ_P)).const_mul 2
  have h3 :=
    (((Real.hasDerivAt_sin (2 * (Θ_P + 0 * δ ξ))).comp 0 harg).const_mul (1 / 2)).sub_const β
  refine ((h1.add h2).sub h3).congr_deriv ?_
  simp only [zero_mul, add_zero, one_mul]
  ring

/-- An exponential mode `ξ ↦ exp (r * ξ)` satisfies `(1 - v²) δ'' + α v δ' = c δ` iff `r` solves
`(1 - v²) r² + α v r - c = 0`. -/
theorem exp_satisfies_linearized_tail_ode_iff (α v c r ξ : ℝ) :
    (1 - v ^ 2) * deriv (deriv (fun t ↦ Real.exp (r * t))) ξ +
        α * v * deriv (fun t ↦ Real.exp (r * t)) ξ = c * Real.exp (r * ξ) ↔
      (1 - v ^ 2) * r ^ 2 + α * v * r - c = 0 := by
  have hd1 : ∀ t : ℝ, deriv (fun s ↦ Real.exp (r * s)) t = r * Real.exp (r * t) := fun t ↦ by
    have h := (Real.hasDerivAt_exp (r * t)).comp t ((hasDerivAt_id t).const_mul r)
    change HasDerivAt (fun s ↦ Real.exp (r * s)) (Real.exp (r * t) * (r * 1)) t at h
    rw [h.deriv]; ring
  have hd2 : deriv (deriv (fun t ↦ Real.exp (r * t))) ξ = r ^ 2 * Real.exp (r * ξ) := by
    rw [show deriv (fun t ↦ Real.exp (r * t)) = fun t ↦ r * Real.exp (r * t) from funext hd1]
    have h := ((Real.hasDerivAt_exp (r * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul r)).const_mul r
    change HasDerivAt (fun t ↦ r * Real.exp (r * t)) (r * (Real.exp (r * ξ) * (r * 1))) ξ at h
    rw [h.deriv]; ring
  rw [hd1 ξ, hd2, ← sub_eq_zero,
    show (1 - v ^ 2) * (r ^ 2 * Real.exp (r * ξ)) + α * v * (r * Real.exp (r * ξ)) -
        c * Real.exp (r * ξ) =
      ((1 - v ^ 2) * r ^ 2 + α * v * r - c) * Real.exp (r * ξ) by ring,
    mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (Real.exp_pos (r * ξ)).ne', fun h ↦ Or.inl h⟩

private lemma discriminant_gt_sq {α v β : ℝ} (hv1 : |v| < 1) (hβ1 : |β| < 1 / 2) :
    (α * v) ^ 2 < linearTailDiscriminant α v β := by
  rw [linearTailDiscriminant_def]
  have h1v : 0 < 1 - v ^ 2 := by nlinarith [abs_lt.mp hv1]
  have hsq : 0 < Real.sqrt (1 - 4 * β ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hβ1])
  nlinarith

/-- Sign of the positive characteristic root: `linearTailPosRoot α v β > 0`. -/
theorem linearTailPosRoot_pos {α v β : ℝ}
    (hα : 0 < α) (hv0 : 0 < v) (hv1 : v < 1) (hβ0 : -(1 / 2) < β) (hβ1 : β < 1 / 2) :
    0 < linearTailPosRoot α v β := by
  rw [linearTailPosRoot_def]
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hdisc := discriminant_gt_sq (α := α)
    (abs_lt.mpr ⟨by linarith, hv1⟩) (abs_lt.mpr ⟨hβ0, hβ1⟩)
  have hsqrt : α * v < Real.sqrt (linearTailDiscriminant α v β) :=
    (Real.lt_sqrt (mul_pos hα hv0).le).mpr hdisc
  exact div_pos (by linarith) (by linarith)

/-- Strict upper bound on the negative characteristic root:
`linearTailNegRoot α v β < -α v / (1 - v²) < 0`. -/
theorem linearTailNegRoot_lt_asymptotic_rate {α v β : ℝ}
    (hα : 0 < α) (hv0 : 0 < v) (hv1 : v < 1) (hβ0 : -(1 / 2) < β) (hβ1 : β < 1 / 2) :
    linearTailNegRoot α v β < -(α * v) / (1 - v ^ 2) ∧ -(α * v) / (1 - v ^ 2) < 0 := by
  rw [linearTailNegRoot_def]
  have h1v : 0 < 1 - v ^ 2 := by nlinarith
  have hdisc := discriminant_gt_sq (α := α)
    (abs_lt.mpr ⟨by linarith, hv1⟩) (abs_lt.mpr ⟨hβ0, hβ1⟩)
  have hav : 0 < α * v := mul_pos hα hv0
  have hsqrt : α * v < Real.sqrt (linearTailDiscriminant α v β) := (Real.lt_sqrt hav.le).mpr hdisc
  refine ⟨?_, div_neg_of_neg_of_pos (neg_lt_zero.mpr hav) h1v⟩
  rw [div_lt_div_iff₀ (by linarith) h1v]; nlinarith

private lemma linearTailRoot_isRoot {α v β s : ℝ} (hs : s ^ 2 = 1)
    (hv1 : |v| < 1) (hβ : |β| ≤ 1 / 2) :
    let r := (-(α * v) + s * Real.sqrt (linearTailDiscriminant α v β)) / (2 * (1 - v ^ 2))
    (1 - v ^ 2) * r ^ 2 + α * v * r - Real.sqrt (1 - 4 * β ^ 2) = 0 := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith [abs_lt.mp hv1]
  have h1β : 0 ≤ 1 - 4 * β ^ 2 := by nlinarith [abs_le.mp hβ]
  have hdisc_nn : 0 ≤ linearTailDiscriminant α v β := by
    rw [linearTailDiscriminant_def]; positivity
  have hsq : Real.sqrt (linearTailDiscriminant α v β) ^ 2 =
      (α * v) ^ 2 + 4 * (1 - v ^ 2) * Real.sqrt (1 - 4 * β ^ 2) := by
    rw [Real.sq_sqrt hdisc_nn, linearTailDiscriminant_def]
  dsimp only
  field_simp [h1v.ne']
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> linear_combination hsq

/-- `linearTailPosRoot α v β` solves `(1 - v²) r² + α v r - √(1 - 4β²) = 0`. -/
theorem linearTailPosRoot_isRoot {α v β : ℝ} (hv1 : |v| < 1) (hβ : |β| ≤ 1 / 2) :
    (1 - v ^ 2) * linearTailPosRoot α v β ^ 2 + α * v * linearTailPosRoot α v β -
      Real.sqrt (1 - 4 * β ^ 2) = 0 := by
  rw [linearTailPosRoot_def]
  simpa using linearTailRoot_isRoot (α := α) (v := v) (β := β) (s := 1) (one_pow 2) hv1 hβ

/-- `linearTailNegRoot α v β` solves `(1 - v²) r² + α v r - √(1 - 4β²) = 0`. -/
theorem linearTailNegRoot_isRoot {α v β : ℝ} (hv1 : |v| < 1) (hβ : |β| ≤ 1 / 2) :
    (1 - v ^ 2) * linearTailNegRoot α v β ^ 2 + α * v * linearTailNegRoot α v β -
      Real.sqrt (1 - 4 * β ^ 2) = 0 := by
  rw [linearTailNegRoot_def]
  simpa [sub_eq_add_neg, neg_mul] using
    linearTailRoot_isRoot (α := α) (v := v) (β := β) (s := -1) neg_one_sq hv1 hβ

/-- Vieta identities `r₁ + r₂ = -α v / (1 - v²)` and `r₁ * r₂ = -cos(2 Θ_P) / (1 - v²)` for a
tilted equilibrium `Θ_P ∈ (-π / 4, π / 4)` with `sin (2 * Θ_P) = 2 * β`. -/
theorem linearTailRoots_sum_and_prod {α v β Θ_P : ℝ} (hv1 : |v| < 1)
    (hlo : -(Real.pi / 4) < Θ_P) (hhi : Θ_P < Real.pi / 4) (hsin : Real.sin (2 * Θ_P) = 2 * β) :
    linearTailPosRoot α v β + linearTailNegRoot α v β = -(α * v) / (1 - v ^ 2) ∧
      linearTailPosRoot α v β * linearTailNegRoot α v β = -Real.cos (2 * Θ_P) / (1 - v ^ 2) := by
  have h1v : 0 < 1 - v ^ 2 := by nlinarith [abs_lt.mp hv1]
  have hcos := cos_two_tilted_polar hlo hhi hsin
  have h1β : 0 ≤ 1 - 4 * β ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * Θ_P)
    rw [hsin] at hsc; nlinarith [sq_nonneg (Real.cos (2 * Θ_P))]
  have hsq : Real.sqrt (linearTailDiscriminant α v β) ^ 2 =
      (α * v) ^ 2 + 4 * (1 - v ^ 2) * Real.sqrt (1 - 4 * β ^ 2) := by
    rw [Real.sq_sqrt (by rw [linearTailDiscriminant_def]; positivity), linearTailDiscriminant_def]
  rw [linearTailPosRoot_def, linearTailNegRoot_def, hcos]
  refine ⟨by field_simp [h1v.ne']; ring, ?_⟩
  field_simp [h1v.ne']
  linear_combination -hsq

/-- Exponential modes with rates `linearTailPosRoot` and `linearTailNegRoot` satisfy the
linearized ODE `(1 - v²) δ'' + α v δ' = cos (2 Θ_P) δ`. -/
theorem exp_linearTailRoots_solve_ode {α v β : ℝ} (hv1 : |v| < 1) (hβ : |β| ≤ 1 / 2) (ξ : ℝ) :
    let Θ_P := (1 / 2) * Real.arcsin (2 * β)
    ((1 - v ^ 2) * deriv (deriv (fun t ↦ Real.exp (linearTailPosRoot α v β * t))) ξ +
        α * v * deriv (fun t ↦ Real.exp (linearTailPosRoot α v β * t)) ξ =
      Real.cos (2 * Θ_P) * Real.exp (linearTailPosRoot α v β * ξ)) ∧
    ((1 - v ^ 2) * deriv (deriv (fun t ↦ Real.exp (linearTailNegRoot α v β * t))) ξ +
        α * v * deriv (fun t ↦ Real.exp (linearTailNegRoot α v β * t)) ξ =
      Real.cos (2 * Θ_P) * Real.exp (linearTailNegRoot α v β * ξ)) := by
  intro Θ_P
  rw [cos_two_arcsin_tilted_polar β, exp_satisfies_linearized_tail_ode_iff,
    exp_satisfies_linearized_tail_ode_iff]
  exact ⟨linearTailPosRoot_isRoot hv1 hβ, linearTailNegRoot_isRoot hv1 hβ⟩

/-- Decay at `+∞` and blowup at `-∞` of the negative-root mode `exp (r₂ ξ)`, versus decay at `-∞`
and blowup at `+∞` of `exp (r₁ ξ)`. -/
theorem exp_linearTail_asymptotics {α v β : ℝ}
    (hα : 0 < α) (hv0 : 0 < v) (hv1 : v < 1) (hβ0 : -(1 / 2) < β) (hβ1 : β < 1 / 2) :
    Tendsto (fun ξ ↦ Real.exp (linearTailNegRoot α v β * ξ)) atTop (nhds 0) ∧
    Tendsto (fun ξ ↦ Real.exp (linearTailNegRoot α v β * ξ)) atBot atTop ∧
    Tendsto (fun ξ ↦ Real.exp (linearTailPosRoot α v β * ξ)) atBot (nhds 0) ∧
    Tendsto (fun ξ ↦ Real.exp (linearTailPosRoot α v β * ξ)) atTop atTop := by
  have hr1 := linearTailPosRoot_pos hα hv0 hv1 hβ0 hβ1
  have hr2' := linearTailNegRoot_lt_asymptotic_rate hα hv0 hv1 hβ0 hβ1
  have hr2 : linearTailNegRoot α v β < 0 := hr2'.1.trans hr2'.2
  exact ⟨Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hr2 tendsto_id),
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atBot_of_neg hr2 tendsto_id),
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hr1 tendsto_id),
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hr1 tendsto_id)⟩

/-- Exact evaluation of the decaying linearized tail rate `linearTailNegRoot` at `β = 1 / 2`:
`r₂ = -α v / (1 - v²)` (`0 ≤ α * v`). -/
theorem linearTailNegRoot_at_half {α v : ℝ} (hαv : 0 ≤ α * v) :
    linearTailNegRoot α v (1 / 2) = -(α * v) / (1 - v ^ 2) := by
  rw [linearTailNegRoot_def, linearTailDiscriminant_def]
  have h0 : 1 - 4 * (1 / 2 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0, Real.sqrt_zero, mul_zero, add_zero, Real.sqrt_sq hαv,
    show -(α * v) - α * v = 2 * -(α * v) by ring, mul_div_mul_left _ _ two_ne_zero]

private lemma tendsto_sqrt_linearTailDiscriminant_half (α v : ℝ) (hα : 0 < α) (hv : 0 < v) :
    Tendsto (fun β ↦ Real.sqrt (linearTailDiscriminant α v β)) (nhds (1 / 2)) (nhds (α * v)) := by
  have hcont : Continuous (fun β : ℝ ↦ Real.sqrt (linearTailDiscriminant α v β)) := by
    simp only [funext (linearTailDiscriminant_def α v)]; fun_prop
  have hlim := hcont.tendsto (1 / 2)
  have hval : Real.sqrt (linearTailDiscriminant α v (1 / 2)) = α * v := by
    rw [linearTailDiscriminant_def]; norm_num; rw [Real.sqrt_sq (mul_pos hα hv).le]
  rwa [hval] at hlim

/-- As `β → (1 / 2)⁻`, the positive linearized tail decay rate `r₁` vanishes (`r₁ → 0`). -/
theorem tendsto_linearTailPosRoot_nhdsLT_half {α v : ℝ} (hα : 0 < α) (hv0 : 0 < v) (hv1 : v < 1) :
    Tendsto (linearTailPosRoot α v) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) (nhds 0) := by
  have hv : 1 - v ^ 2 ≠ 0 := by nlinarith
  have hdisc := tendsto_sqrt_linearTailDiscriminant_half α v hα hv0
  have hlim := (((tendsto_const_nhds (x := -(α * v))).add hdisc).div_const
    (2 * (1 - v ^ 2))).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
  rw [show (-(α * v) + α * v) / (2 * (1 - v ^ 2)) = 0 by field_simp [hv]; ring] at hlim
  rwa [show linearTailPosRoot α v =
    fun β ↦ (-(α * v) + Real.sqrt (linearTailDiscriminant α v β)) / (2 * (1 - v ^ 2)) from
    funext (linearTailPosRoot_def α v)]

/-- As `β → (1 / 2)⁻`, the negative linearized tail decay rate `r₂` approaches
`-α v / (1 - v²)`. -/
theorem tendsto_linearTailNegRoot_nhdsLT_half {α v : ℝ}
    (hα : 0 < α) (hv0 : 0 < v) (hv1 : v < 1) :
    Tendsto (linearTailNegRoot α v) (nhdsWithin (1 / 2) (Set.Iio (1 / 2)))
      (nhds (-(α * v) / (1 - v ^ 2))) := by
  have hv : 1 - v ^ 2 ≠ 0 := by nlinarith
  have hdisc := tendsto_sqrt_linearTailDiscriminant_half α v hα hv0
  have hlim := (((tendsto_const_nhds (x := -(α * v))).sub hdisc).div_const
    (2 * (1 - v ^ 2))).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
  rw [show (-(α * v) - α * v) / (2 * (1 - v ^ 2)) = -(α * v) / (1 - v ^ 2) by
    field_simp [hv]; ring] at hlim
  rwa [show linearTailNegRoot α v =
    fun β ↦ (-(α * v) - Real.sqrt (linearTailDiscriminant α v β)) / (2 * (1 - v ^ 2)) from
    funext (linearTailNegRoot_def α v)]

end Papers.arxiv_2509_22241
