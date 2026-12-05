module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2507_21227.CharacteristicOperator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Closed-Ball Invariance, Banach Contraction, and Local Fixed Point

Closed-ball invariance (`\eqref{sizeofR}`, `\eqref{sizeofdeltatau}`), Lipschitz contraction
estimate (`\eqref{sizeofM}`), Banach fixed point `localFixedPoint`, and existence of a local
contraction step `exists_local_window` on `LocalCharSpace τ₀ τ₁` from Appendix B of
`Expanding_rod.tex`.

## Main declarations

- `ballRadius`, `smallTimeCond`, `contractionConst`: quantitative radius `R`, step condition
  `Δτ`, and Lipschitz constant `M`.
- `mapsTo_closedBall_charOp`, `dist_charOpRaw_le_aux`, `lipschitzOn_charOp`,
  `contractingWith_charOp`: invariance and contraction estimates for `charOpRaw` and `charOp`.
- `localFixedPoint`, `localFixedPoint_mem_closedBall`, `isFixedPt_localFixedPoint`,
  `tendsto_iterate_localFixedPoint`, `exists_local_window`: unique local fixed point and local
  step existence.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`): `\eqref{sizeofR}`,
  `\eqref{sizeofdeltatau}`, `\eqref{sizeofM}`, and Banach fixed point.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Contraction Radius, Small-Time Condition, and Lipschitz Constant -/

/-- Closed-ball radius `R` from `\eqref{sizeofR}`. -/
def ballRadius (bc : BdryCondition) (f g : ℝ → ℝ) : ℝ :=
  rodSupNorm f + 2 * rodSupNorm g + 2 * rodSupNorm (derivWithin f rodInterval) +
    4 * bcoeff bc * Real.sinh (rodSupNorm f) + 1

theorem ballRadius_def (bc : BdryCondition) (f g : ℝ → ℝ) :
    ballRadius bc f g = rodSupNorm f + 2 * rodSupNorm g +
      2 * rodSupNorm (derivWithin f rodInterval) +
      4 * bcoeff bc * Real.sinh (rodSupNorm f) + 1 := by rfl

/-- Lower bound `1 ≤ ballRadius bc f g`. -/
theorem one_le_ballRadius (bc : BdryCondition) (f g : ℝ → ℝ) : 1 ≤ ballRadius bc f g := by
  have := rodSupNorm_nonneg f; have := rodSupNorm_nonneg g
  have := rodSupNorm_nonneg (derivWithin f rodInterval)
  have := Real.sinh_nonneg_iff.mpr (rodSupNorm_nonneg f); have := bcoeff_nonneg bc
  rw [ballRadius_def]; nlinarith

/-- Positivity `0 < ballRadius bc f g`. -/
theorem ballRadius_pos (bc : BdryCondition) (f g : ℝ → ℝ) : 0 < ballRadius bc f g :=
  lt_of_lt_of_le zero_lt_one (one_le_ballRadius bc f g)

/-- Bound `rodSupNorm f + 1 ≤ ballRadius bc f g`. -/
theorem rodSupNorm_add_one_le_ballRadius (bc : BdryCondition) (f g : ℝ → ℝ) :
    rodSupNorm f + 1 ≤ ballRadius bc f g := by
  have := rodSupNorm_nonneg g; have := rodSupNorm_nonneg (derivWithin f rodInterval)
  have := Real.sinh_nonneg_iff.mpr (rodSupNorm_nonneg f); have := bcoeff_nonneg bc
  rw [ballRadius_def]; nlinarith

/-- Small-time closed-ball invariance condition `\eqref{sizeofdeltatau}`. -/
def smallTimeCond (bc : BdryCondition) (f g : ℝ → ℝ) (K : ℝ × ℝ → ℝ) (τ₀ τ₁ : ℝ) : Prop :=
  let R := ballRadius bc f g; let Δτ := τ₁ - τ₀
  R * Δτ + 4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * Δτ +
    4 * bcoeff bc * Real.sinh (rodSupNorm f + R * Δτ) -
    4 * bcoeff bc * Real.sinh (rodSupNorm f) ≤ 1

theorem smallTimeCond_def (bc : BdryCondition) (f g : ℝ → ℝ) (K : ℝ × ℝ → ℝ) (τ₀ τ₁ : ℝ) :
    smallTimeCond bc f g K τ₀ τ₁ ↔ ballRadius bc f g * (τ₁ - τ₀) +
      4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * ballRadius bc f g) * (τ₁ - τ₀) +
      4 * bcoeff bc * Real.sinh (rodSupNorm f + ballRadius bc f g * (τ₁ - τ₀)) -
      4 * bcoeff bc * Real.sinh (rodSupNorm f) ≤ 1 := by exact Iff.rfl

/-- Under `smallTimeCond`, `rodSupNorm f + ballRadius * (τ₁ - τ₀) ≤ ballRadius`. -/
theorem smallTimeCond.rodSupNorm_add_le {bc : BdryCondition} {f g : ℝ → ℝ}
    {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hst : smallTimeCond bc f g K τ₀ τ₁) :
    rodSupNorm f + ballRadius bc f g * (τ₁ - τ₀) ≤ ballRadius bc f g := by
  rw [smallTimeCond_def] at hst; set R := ballRadius bc f g
  have hΔ : 0 ≤ τ₁ - τ₀ := sub_nonneg.mpr hτ
  have hR0 : 0 ≤ R := (ballRadius_pos bc f g).le
  have hK0 : 0 ≤ stripSupNorm τ₀ τ₁ K := stripSupNorm_nonneg τ₀ τ₁ K
  have hexp : 0 ≤ 4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) := by positivity
  have hsinh := Real.sinh_le_sinh.mpr (by nlinarith : rodSupNorm f ≤ rodSupNorm f + R * (τ₁ - τ₀))
  have hdiff : 0 ≤ 4 * bcoeff bc * Real.sinh (rodSupNorm f + R * (τ₁ - τ₀)) -
      4 * bcoeff bc * Real.sinh (rodSupNorm f) := by have := bcoeff_nonneg bc; nlinarith
  exact (add_le_add_right (by linarith : R * (τ₁ - τ₀) ≤ 1) (rodSupNorm f)).trans
    (rodSupNorm_add_one_le_ballRadius bc f g)

/-- Contraction factor `M` from `\eqref{sizeofM}`. -/
def contractionConst (bc : BdryCondition) (K : ℝ × ℝ → ℝ) (R τ₀ τ₁ : ℝ) : ℝ :=
  max (8 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R)) (1 + 4 * bcoeff bc * Real.cosh R)

theorem contractionConst_def (bc : BdryCondition) (K : ℝ × ℝ → ℝ) (R τ₀ τ₁ : ℝ) :
    contractionConst bc K R τ₀ τ₁ =
      max (8 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R))
        (1 + 4 * bcoeff bc * Real.cosh R) := by rfl

/-- Lower bound `1 ≤ contractionConst bc K R τ₀ τ₁`. -/
theorem one_le_contractionConst (bc : BdryCondition) (K : ℝ × ℝ → ℝ) (R τ₀ τ₁ : ℝ) :
    1 ≤ contractionConst bc K R τ₀ τ₁ :=
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (bcoeff_nonneg bc))
    (Real.cosh_pos R).le)).trans (le_max_right _ _)

/-- Positivity `0 < contractionConst bc K R τ₀ τ₁`. -/
theorem contractionConst_pos (bc : BdryCondition) (K : ℝ × ℝ → ℝ) (R τ₀ τ₁ : ℝ) :
    0 < contractionConst bc K R τ₀ τ₁ :=
  lt_of_lt_of_le zero_lt_one (one_le_contractionConst bc K R τ₀ τ₁)

/-! ### 2. Closed-Ball Invariance and Lipschitz Contraction Estimates -/

private theorem abs_uTrace_le {u₀ : ℝ → ℝ} (hu₀ : ContinuousOn u₀ rodInterval)
    {τ₀ τ₁ R y₀ b : ℝ} (hτ : τ₀ ≤ τ₁) (hR : 0 ≤ R) (hy₀ : y₀ ∈ rodInterval)
    (hb0 : τ₀ ≤ b) (hb1 : b ≤ τ₁) {v w : C(compactStrip τ₀ τ₁, ℝ)} (hvw : ‖v‖ + ‖w‖ ≤ R)
    (y : ℝ) :
    |u₀ y₀ + (1 / 2) * ∫ s in τ₀..b, (stripExt hτ v (s, y) + stripExt hτ w (s, y))| ≤
      rodSupNorm u₀ + R * (τ₁ - τ₀) :=
  (abs_add_le _ _).trans
    (add_le_add (abs_le_rodSupNorm hu₀ hy₀) (abs_half_integral_le le_rfl hb0 hb1 hR hτ hvw y))

private theorem abs_charOp_branch_le (bc : BdryCondition) {u₀ vw₀ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ rodInterval) (hvw₀ : ContinuousOn vw₀ rodInterval)
    {K : ℝ × ℝ → ℝ} {τ₀ τ₁ R : ℝ} (hτ : τ₀ ≤ τ₁) (hR : 0 ≤ R)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (v w u : C(compactStrip τ₀ τ₁, ℝ))
    (hu : ‖u‖ ≤ R) (hvw : ‖v‖ + ‖w‖ ≤ R) {y₀ y₁ b₁ a₂ b₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hy₀ : y₀ ∈ rodInterval) (hy₁ : y₁ ∈ rodInterval) (hb1a : τ₀ ≤ b₁) (hb1b : b₁ ≤ τ₁)
    (ha2 : τ₀ ≤ a₂) (hab2 : a₂ ≤ b₂) (hb2 : b₂ ≤ τ₁) :
    |bdryTerm bc
        (u₀ y₀ + (1 / 2) * ∫ s in τ₀..b₁, (stripExt hτ v (s, y₀) + stripExt hτ w (s, y₀)))
        (vw₀ y₁ - ∫ s in τ₀..b₁, K (stripClamp τ₀ τ₁ hτ (γ₁ s)).1 *
          Real.exp (-2 * stripExt hτ u (γ₁ s))) -
      ∫ s in a₂..b₂, K (stripClamp τ₀ τ₁ hτ (γ₂ s)).1 *
        Real.exp (-2 * stripExt hτ u (γ₂ s))| ≤
      rodSupNorm vw₀ + 2 * (stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀)) +
        2 * bcoeff bc * Real.sinh (rodSupNorm u₀ + R * (τ₁ - τ₀)) := by
  have hC : 0 ≤ stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) :=
    mul_nonneg (stripSupNorm_nonneg τ₀ τ₁ K) (Real.exp_pos _).le
  have hint1 : |∫ s in τ₀..b₁, kernExt K hτ u (γ₁ s)| ≤
      stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) :=
    abs_integral_le_const_mul le_rfl hb1a hb1b hC fun s _ ↦ abs_kernExt_le hτ hK hu (γ₁ s)
  have hint2 : |∫ s in a₂..b₂, kernExt K hτ u (γ₂ s)| ≤
      stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) :=
    abs_integral_le_const_mul ha2 hab2 hb2 hC fun s _ ↦ abs_kernExt_le hτ hK hu (γ₂ s)
  simp only [kernExt_def] at hint1 hint2
  have hb := (abs_bdryTerm_le bc (abs_uTrace_le hu₀ hτ hR hy₀ hb1a hb1b hvw y₀)).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (abs_le_rodSupNorm hvw₀ hy₁) hint1)) le_rfl)
  linarith [(abs_sub _ _).trans (add_le_add hb hint2)]

private theorem rodSupNorm_add_sub_le {g df : ℝ → ℝ} (hg : ContinuousOn g rodInterval)
    (hdf : ContinuousOn df rodInterval) :
    rodSupNorm (g + df) ≤ rodSupNorm g + rodSupNorm df ∧
      rodSupNorm (g - df) ≤ rodSupNorm g + rodSupNorm df :=
  ⟨(rodSupNorm_le_iff (hg.add hdf)).mpr fun y hy ↦ (abs_add_le (g y) (df y)).trans
      (add_le_add (abs_le_rodSupNorm hg hy) (abs_le_rodSupNorm hdf hy)),
    (rodSupNorm_le_iff (hg.sub hdf)).mpr fun y hy ↦ (abs_sub (g y) (df y)).trans
      (add_le_add (abs_le_rodSupNorm hg hy) (abs_le_rodSupNorm hdf hy))⟩

private theorem abs_charOp_init_sub_le {g df h₀ : ℝ → ℝ} (hh₀ : ContinuousOn h₀ rodInterval)
    {K : ℝ × ℝ → ℝ} {τ₀ τ₁ R : ℝ} (hτ : τ₀ ≤ τ₁)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (u : C(compactStrip τ₀ τ₁, ℝ)) (hu : ‖u‖ ≤ R)
    (hbound : rodSupNorm h₀ ≤ rodSupNorm g + rodSupNorm df)
    (p : compactStrip τ₀ τ₁) {y₀ : ℝ} (hy₀ : y₀ ∈ rodInterval) (γ : ℝ → ℝ × ℝ) :
    |h₀ y₀ - ∫ s in τ₀..p.1.1, K (stripClamp τ₀ τ₁ hτ (γ s)).1 *
        Real.exp (-2 * stripExt hτ u (γ s))| ≤
      rodSupNorm g + rodSupNorm df + stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) := by
  have hC : 0 ≤ stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) :=
    mul_nonneg (stripSupNorm_nonneg τ₀ τ₁ K) (Real.exp_pos _).le
  have hτp := (mem_compactStrip_iff.mp p.2).1
  have hi : |∫ s in τ₀..p.1.1, kernExt K hτ u (γ s)| ≤
      stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) :=
    abs_integral_le_const_mul le_rfl hτp.1 hτp.2 hC fun s _ ↦ abs_kernExt_le hτ hK hu (γ s)
  simp only [kernExt_def] at hi
  exact (abs_sub _ _).trans (add_le_add ((abs_le_rodSupNorm hh₀ hy₀).trans hbound) hi)

/-- Closed-ball invariance `\eqref{sizeofR}`, `\eqref{sizeofdeltatau}`: under `smallTimeCond`,
`charOp` maps `Metric.closedBall 0 (ballRadius bc f g)` into itself. -/
theorem mapsTo_closedBall_charOp (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    (hst : smallTimeCond bc f g K τ₀ τ₁) :
    MapsTo (charOp bc f g hτ hsmall hK hinit)
      (Metric.closedBall 0 (ballRadius bc f g)) (Metric.closedBall 0 (ballRadius bc f g)) := by
  intro z hz; set R := ballRadius bc f g
  have hR0 : 0 ≤ R := (ballRadius_pos bc f g).le
  have hz_le : ‖z 0‖ + ‖z 1‖ + ‖z 2‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz0 : ‖z 0‖ ≤ R := by linarith [norm_nonneg (z 1), norm_nonneg (z 2)]
  have hz12 : ‖z 1‖ + ‖z 2‖ ≤ R := by linarith [norm_nonneg (z 0)]
  have hC : 0 ≤ stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) :=
    mul_nonneg (stripSupNorm_nonneg τ₀ τ₁ K) (Real.exp_pos _).le
  have hΔ : 0 ≤ τ₁ - τ₀ := sub_nonneg.mpr hτ
  set B₁ := rodSupNorm g + rodSupNorm (derivWithin f rodInterval)
  set CΔ := stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀)
  set Bv := B₁ + 2 * CΔ + 2 * bcoeff bc * Real.sinh (rodSupNorm f + R * (τ₁ - τ₀))
  have hnon : 0 ≤ CΔ + 2 * bcoeff bc * Real.sinh (rodSupNorm f + R * (τ₁ - τ₀)) := by
    have := mul_nonneg hC hΔ
    have := mul_nonneg (mul_nonneg zero_le_two (bcoeff_nonneg bc))
      (Real.sinh_nonneg_iff.mpr (add_nonneg (rodSupNorm_nonneg f) (mul_nonneg hR0 hΔ)))
    linarith
  have hBv0 : 0 ≤ Bv := by
    have := rodSupNorm_nonneg g; have := rodSupNorm_nonneg (derivWithin f rodInterval)
    have := mul_nonneg hC hΔ; dsimp [Bv, B₁]; linarith
  have hgd := rodSupNorm_add_sub_le hinit.continuousOn_g hinit.continuousOn_deriv_f
  have hu_le : ‖charOp bc f g hτ hsmall hK hinit z 0‖ ≤ rodSupNorm f + R * (τ₁ - τ₀) := by
    rw [ContinuousMap.norm_le _ (add_nonneg (rodSupNorm_nonneg f) (mul_nonneg hR0 hΔ))]
    intro p; rw [Real.norm_eq_abs, charOp_apply_u]
    exact abs_uTrace_le hinit.continuousOn_f hτ hR0 (mem_compactStrip_iff.mp p.2).2
      (mem_compactStrip_iff.mp p.2).1.1 (mem_compactStrip_iff.mp p.2).1.2 hz12 p.1.2
  have hv_le : ‖charOp bc f g hτ hsmall hK hinit z 1‖ ≤ Bv := by
    rw [ContinuousMap.norm_le _ hBv0]; intro p; rw [Real.norm_eq_abs]
    have hτp := (mem_compactStrip_iff.mp p.2).1
    have hlam := mem_rodInterval_iff.mp (mem_compactStrip_iff.mp p.2).2
    by_cases hle : p.1.1 + p.1.2 ≤ 1 + τ₀
    · rw [charOp_apply_v_le bc f g hτ hsmall hK hinit z hle]
      have h1 := abs_charOp_init_sub_le (hinit.continuousOn_g.add hinit.continuousOn_deriv_f) hτ hK
        (z 0) hz0 hgd.1 p (mem_rodInterval_plus_init p.2 hle) (fun s ↦ (s, p.1.2 + p.1.1 - s))
      rw [Pi.add_apply] at h1
      dsimp [Bv, B₁, CΔ]; linarith
    · have hge : 1 + τ₀ ≤ p.1.1 + p.1.2 := le_of_not_ge hle
      rw [charOp_apply_v_ge bc f g hτ hsmall hK hinit z hge, uRight_def, wRight_def]
      have hb := abs_charOp_branch_le bc hinit.continuousOn_f
        (hinit.continuousOn_g.sub hinit.continuousOn_deriv_f) hτ hR0 hK (z 1) (z 2) (z 0)
        hz0 hz12 (γ₁ := fun s ↦ (s, 2 - p.1.1 - p.1.2 + s))
        (γ₂ := fun s ↦ (s, p.1.2 + p.1.1 - s))
        one_mem_rodInterval (clampIcc_mem_rodInterval (2 - p.1.1 - p.1.2 + τ₀))
        (le_max_left τ₀ (p.1.1 + p.1.2 - 1)) (max_le hτ (by linarith [hτp.2, hlam.2]))
        (by linarith [hge] : τ₀ ≤ p.1.1 + p.1.2 - 1)
        (by linarith [hlam.2] : p.1.1 + p.1.2 - 1 ≤ p.1.1) hτp.2
      have h2 := hgd.2; dsimp [Bv, B₁, CΔ] at *; linarith
  have hw_le : ‖charOp bc f g hτ hsmall hK hinit z 2‖ ≤ Bv := by
    rw [ContinuousMap.norm_le _ hBv0]; intro p; rw [Real.norm_eq_abs]
    have hτp := (mem_compactStrip_iff.mp p.2).1
    have hlam := mem_rodInterval_iff.mp (mem_compactStrip_iff.mp p.2).2
    by_cases hle : p.1.1 - p.1.2 ≤ τ₀
    · rw [charOp_apply_w_le bc f g hτ hsmall hK hinit z hle]
      have h1 := abs_charOp_init_sub_le (hinit.continuousOn_g.sub hinit.continuousOn_deriv_f) hτ hK
        (z 0) hz0 hgd.2 p (mem_rodInterval_minus_init p.2 hle) (fun s ↦ (s, p.1.2 - p.1.1 + s))
      rw [Pi.sub_apply] at h1
      dsimp [Bv, B₁, CΔ]; linarith
    · have hge : τ₀ ≤ p.1.1 - p.1.2 := le_of_not_ge hle
      rw [charOp_apply_w_ge bc f g hτ hsmall hK hinit z hge, uLeft_def, vLeft_def]
      have hb := abs_charOp_branch_le bc hinit.continuousOn_f
        (hinit.continuousOn_g.add hinit.continuousOn_deriv_f) hτ hR0 hK (z 1) (z 2) (z 0)
        hz0 hz12 (γ₁ := fun s ↦ (s, p.1.1 - p.1.2 - s))
        (γ₂ := fun s ↦ (s, p.1.2 - p.1.1 + s))
        zero_mem_rodInterval (clampIcc_mem_rodInterval (p.1.1 - p.1.2 - τ₀))
        (le_max_left τ₀ (p.1.1 - p.1.2)) (max_le hτ (by linarith [hτp.2, hlam.1]))
        hge (by linarith [hlam.1] : p.1.1 - p.1.2 ≤ p.1.1) hτp.2
      have h1 := hgd.1; dsimp [Bv, B₁, CΔ] at *; linarith
  rw [Metric.mem_closedBall, dist_zero_right, norm_localCharSpace]; rw [smallTimeCond_def] at hst
  have hsum := add_le_add (add_le_add hu_le hv_le) hw_le
  have hR_eq : (rodSupNorm f + R * (τ₁ - τ₀)) + Bv + Bv =
      (R - 1 - 4 * bcoeff bc * Real.sinh (rodSupNorm f)) +
        (R * (τ₁ - τ₀) + 4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) +
          4 * bcoeff bc * Real.sinh (rodSupNorm f + R * (τ₁ - τ₀))) := by
    simp only [Bv, B₁, CΔ, R, ballRadius_def]; ring
  linarith

private theorem abs_charOp_branch_sub_le (bc : BdryCondition) {u₀ vw₀ : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ rodInterval) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ R R₀ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hR0 : rodSupNorm u₀ + R * (τ₁ - τ₀) ≤ R₀) {z₁ z₂ : LocalCharSpace τ₀ τ₁}
    (hz₁0 : ‖z₁ 0‖ ≤ R) (hz₂0 : ‖z₂ 0‖ ≤ R)
    (hz₁12 : ‖z₁ 1‖ + ‖z₁ 2‖ ≤ R) (hz₂12 : ‖z₂ 1‖ + ‖z₂ 2‖ ≤ R)
    {y₀ y₁ b₁ a₂ b₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hy₀ : y₀ ∈ rodInterval) (hb1a : τ₀ ≤ b₁) (hb1b : b₁ ≤ τ₁)
    (ha2 : τ₀ ≤ a₂) (hab2 : a₂ ≤ b₂) (hb2 : b₂ ≤ τ₁) :
    |(bdryTerm bc (u₀ y₀ + (1 / 2) * ∫ s in τ₀..b₁,
          (stripExt hτ (z₁ 1) (s, y₀) + stripExt hτ (z₁ 2) (s, y₀)))
        (vw₀ y₁ - ∫ s in τ₀..b₁, K (stripClamp τ₀ τ₁ hτ (γ₁ s)).1 *
          Real.exp (-2 * stripExt hτ (z₁ 0) (γ₁ s))) -
        ∫ s in a₂..b₂, K (stripClamp τ₀ τ₁ hτ (γ₂ s)).1 *
          Real.exp (-2 * stripExt hτ (z₁ 0) (γ₂ s))) -
      (bdryTerm bc (u₀ y₀ + (1 / 2) * ∫ s in τ₀..b₁,
          (stripExt hτ (z₂ 1) (s, y₀) + stripExt hτ (z₂ 2) (s, y₀)))
        (vw₀ y₁ - ∫ s in τ₀..b₁, K (stripClamp τ₀ τ₁ hτ (γ₁ s)).1 *
          Real.exp (-2 * stripExt hτ (z₂ 0) (γ₁ s))) -
        ∫ s in a₂..b₂, K (stripClamp τ₀ τ₁ hτ (γ₂ s)).1 *
          Real.exp (-2 * stripExt hτ (z₂ 0) (γ₂ s)))| ≤
      2 * (2 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) * dist (z₁ 0) (z₂ 0)) +
        2 * bcoeff bc * Real.cosh R₀ *
          ((τ₁ - τ₀) * (dist (z₁ 1) (z₂ 1) + dist (z₁ 2) (z₂ 2))) := by
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg _) hz₁0
  have hu_diff : |(u₀ y₀ + (1 / 2) * ∫ s in τ₀..b₁,
        (stripExt hτ (z₁ 1) (s, y₀) + stripExt hτ (z₁ 2) (s, y₀))) -
      (u₀ y₀ + (1 / 2) * ∫ s in τ₀..b₁,
        (stripExt hτ (z₂ 1) (s, y₀) + stripExt hτ (z₂ 2) (s, y₀)))| ≤
      (τ₁ - τ₀) * (dist (z₁ 1) (z₂ 1) + dist (z₁ 2) (z₂ 2)) := by
    rw [add_sub_add_left_eq_sub]
    exact abs_half_integral_sub_le le_rfl hb1a hb1b hτ (z₁ 1) (z₂ 1) (z₁ 2) (z₂ 2) y₀
  have hvw_diff : |(vw₀ y₁ - ∫ s in τ₀..b₁, kernExt K hτ (z₁ 0) (γ₁ s)) -
      (vw₀ y₁ - ∫ s in τ₀..b₁, kernExt K hτ (z₂ 0) (γ₁ s))| ≤
      2 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) * dist (z₁ 0) (z₂ 0) := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_kernIntegral_sub_le hτ hK hz₁0 hz₂0 hγ₁ le_rfl hb1a hb1b
  have hb := (abs_bdryTerm_sub_le bc ((abs_uTrace_le hu₀ hτ hR_nn hy₀ hb1a hb1b hz₁12 y₀).trans
      hR0) ((abs_uTrace_le hu₀ hτ hR_nn hy₀ hb1a hb1b hz₂12 y₀).trans hR0)).trans
    (add_le_add hvw_diff (mul_le_mul_of_nonneg_left hu_diff
      (mul_nonneg (mul_nonneg zero_le_two (bcoeff_nonneg bc)) (Real.cosh_pos R₀).le)))
  have hsub := (abs_sub _ _).trans (add_le_add hb (abs_kernIntegral_sub_le hτ hK hz₁0 hz₂0 hγ₂ ha2
    hab2 hb2))
  simp only [kernExt_def] at hsub; change |(_ - _) - (_ - _)| ≤ _
  rw [sub_sub_sub_comm]; linarith

/-- Lipschitz estimate for `charOpRaw` on `Metric.closedBall 0 R` with factor
`contractionConst bc K R₀ τ₀ τ₁ * (τ₁ - τ₀)`. -/
theorem dist_charOpRaw_le_aux (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple bc u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ R R₀ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hR0 : rodSupNorm u₀ + R * (τ₁ - τ₀) ≤ R₀) (_hRR0 : R ≤ R₀)
    {z₁ z₂ : LocalCharSpace τ₀ τ₁}
    (hz₁ : z₁ ∈ Metric.closedBall 0 R) (hz₂ : z₂ ∈ Metric.closedBall 0 R) :
    dist (charOpRaw bc hinit hτ hsmall hK z₁) (charOpRaw bc hinit hτ hsmall hK z₂) ≤
      contractionConst bc K R₀ τ₀ τ₁ * (τ₁ - τ₀) * dist z₁ z₂ := by
  have hz₁_le : ‖z₁ 0‖ + ‖z₁ 1‖ + ‖z₁ 2‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz₁
  have hz₂_le : ‖z₂ 0‖ + ‖z₂ 1‖ + ‖z₂ 2‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz₂
  have hz₁0 : ‖z₁ 0‖ ≤ R := by linarith [norm_nonneg (z₁ 1), norm_nonneg (z₁ 2)]
  have hz₂0 : ‖z₂ 0‖ ≤ R := by linarith [norm_nonneg (z₂ 1), norm_nonneg (z₂ 2)]
  have hz₁12 : ‖z₁ 1‖ + ‖z₁ 2‖ ≤ R := by linarith [norm_nonneg (z₁ 0)]
  have hz₂12 : ‖z₂ 1‖ + ‖z₂ 2‖ ≤ R := by linarith [norm_nonneg (z₂ 0)]
  have hΔ : 0 ≤ τ₁ - τ₀ := sub_nonneg.mpr hτ
  set KexpΔ := 2 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀) * dist (z₁ 0) (z₂ 0)
  set Δvw := (τ₁ - τ₀) * (dist (z₁ 1) (z₂ 1) + dist (z₁ 2) (z₂ 2))
  set Bvw := 2 * KexpΔ + 2 * bcoeff bc * Real.cosh R₀ * Δvw
  have hKexp0 : 0 ≤ KexpΔ := by have := stripSupNorm_nonneg τ₀ τ₁ K; positivity
  have hΔvw0 : 0 ≤ Δvw := mul_nonneg hΔ (add_nonneg dist_nonneg dist_nonneg)
  have hbc0 : 0 ≤ 2 * bcoeff bc * Real.cosh R₀ :=
    mul_nonneg (mul_nonneg zero_le_two (bcoeff_nonneg bc)) (Real.cosh_pos R₀).le
  have hBvw0 : 0 ≤ Bvw := add_nonneg (mul_nonneg zero_le_two hKexp0) (mul_nonneg hbc0 hΔvw0)
  have hdu : dist (charOpRaw bc hinit hτ hsmall hK z₁ 0)
      (charOpRaw bc hinit hτ hsmall hK z₂ 0) ≤ Δvw := by
    rw [ContinuousMap.dist_le hΔvw0]; intro p
    rw [Real.dist_eq, charOpRaw_apply_u, charOpRaw_apply_u, add_sub_add_left_eq_sub]
    exact abs_half_integral_sub_le le_rfl (mem_compactStrip_iff.mp p.2).1.1
      (mem_compactStrip_iff.mp p.2).1.2 hτ (z₁ 1) (z₂ 1) (z₁ 2) (z₂ 2) p.1.2
  have hdv : dist (charOpRaw bc hinit hτ hsmall hK z₁ 1)
      (charOpRaw bc hinit hτ hsmall hK z₂ 1) ≤ Bvw := by
    rw [ContinuousMap.dist_le hBvw0]; intro p; rw [Real.dist_eq]
    have hτp := (mem_compactStrip_iff.mp p.2).1
    have hlam := mem_rodInterval_iff.mp (mem_compactStrip_iff.mp p.2).2
    have hγ : Continuous fun s : ℝ ↦ (s, p.1.2 + p.1.1 - s) :=
      continuous_id.prodMk (continuous_const.sub continuous_id)
    by_cases hle : p.1.1 + p.1.2 ≤ 1 + τ₀
    · rw [charOpRaw_apply_v_le bc hinit hτ hsmall hK z₁ hle,
        charOpRaw_apply_v_le bc hinit hτ hsmall hK z₂ hle, sub_sub_sub_cancel_left, abs_sub_comm]
      have hint := abs_kernIntegral_sub_le hτ hK hz₁0 hz₂0 hγ le_rfl hτp.1 hτp.2
      simp only [kernExt_def] at hint
      exact hint.trans (by have := mul_nonneg hbc0 hΔvw0; dsimp [Bvw]; linarith)
    · have hge : 1 + τ₀ ≤ p.1.1 + p.1.2 := le_of_not_ge hle
      rw [charOpRaw_apply_v_ge bc hinit hτ hsmall hK z₁ hge,
        charOpRaw_apply_v_ge bc hinit hτ hsmall hK z₂ hge]
      simp only [uRight_def, wRight_def]
      have hγ₁ : Continuous fun s : ℝ ↦ (s, 2 - p.1.1 - p.1.2 + s) :=
        continuous_id.prodMk (continuous_const.add continuous_id)
      exact abs_charOp_branch_sub_le bc hinit.cont_u hτ hK hR0 hz₁0 hz₂0 hz₁12 hz₂12
        hγ₁ hγ one_mem_rodInterval (le_max_left _ _)
        (max_le hτ (by linarith [hτp.2, hlam.2])) (by linarith [hge]) (by linarith [hlam.2])
        hτp.2
  have hdw : dist (charOpRaw bc hinit hτ hsmall hK z₁ 2)
      (charOpRaw bc hinit hτ hsmall hK z₂ 2) ≤ Bvw := by
    rw [ContinuousMap.dist_le hBvw0]; intro p; rw [Real.dist_eq]
    have hτp := (mem_compactStrip_iff.mp p.2).1
    have hlam := mem_rodInterval_iff.mp (mem_compactStrip_iff.mp p.2).2
    have hγ : Continuous fun s : ℝ ↦ (s, p.1.2 - p.1.1 + s) :=
      continuous_id.prodMk (continuous_const.add continuous_id)
    by_cases hle : p.1.1 - p.1.2 ≤ τ₀
    · rw [charOpRaw_apply_w_le bc hinit hτ hsmall hK z₁ hle,
        charOpRaw_apply_w_le bc hinit hτ hsmall hK z₂ hle, sub_sub_sub_cancel_left, abs_sub_comm]
      have hint := abs_kernIntegral_sub_le hτ hK hz₁0 hz₂0 hγ le_rfl hτp.1 hτp.2
      simp only [kernExt_def] at hint
      exact hint.trans (by have := mul_nonneg hbc0 hΔvw0; dsimp [Bvw]; linarith)
    · have hge : τ₀ ≤ p.1.1 - p.1.2 := le_of_not_ge hle
      rw [charOpRaw_apply_w_ge bc hinit hτ hsmall hK z₁ hge,
        charOpRaw_apply_w_ge bc hinit hτ hsmall hK z₂ hge]
      simp only [uLeft_def, vLeft_def]
      have hγ₁ : Continuous fun s : ℝ ↦ (s, p.1.1 - p.1.2 - s) :=
        continuous_id.prodMk (continuous_const.sub continuous_id)
      exact abs_charOp_branch_sub_le bc hinit.cont_u hτ hK hR0 hz₁0 hz₂0 hz₁12 hz₂12
        hγ₁ hγ zero_mem_rodInterval (le_max_left _ _)
        (max_le hτ (by linarith [hτp.2, hlam.1])) hge (by linarith [hlam.1]) hτp.2
  have hM1 : 8 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) ≤ contractionConst bc K R₀ τ₀ τ₁ :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (mul_nonneg (by norm_num) (stripSupNorm_nonneg τ₀ τ₁ K))).trans (le_max_left _ _)
  have hM2 : 1 + 4 * bcoeff bc * Real.cosh R₀ ≤ contractionConst bc K R₀ τ₀ τ₁ := le_max_right _ _
  rw [dist_localCharSpace]
  calc dist (charOpRaw bc hinit hτ hsmall hK z₁ 0) (charOpRaw bc hinit hτ hsmall hK z₂ 0) +
        dist (charOpRaw bc hinit hτ hsmall hK z₁ 1) (charOpRaw bc hinit hτ hsmall hK z₂ 1) +
        dist (charOpRaw bc hinit hτ hsmall hK z₁ 2) (charOpRaw bc hinit hτ hsmall hK z₂ 2)
      ≤ Δvw + Bvw + Bvw := add_le_add (add_le_add hdu hdv) hdw
    _ = (8 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R)) * ((τ₁ - τ₀) * dist (z₁ 0) (z₂ 0)) +
          (1 + 4 * bcoeff bc * Real.cosh R₀) * Δvw := by simp only [Bvw, KexpΔ, Δvw]; ring
    _ ≤ contractionConst bc K R₀ τ₀ τ₁ * ((τ₁ - τ₀) * dist (z₁ 0) (z₂ 0)) +
          contractionConst bc K R₀ τ₀ τ₁ * Δvw :=
        add_le_add (mul_le_mul_of_nonneg_right hM1 (mul_nonneg hΔ dist_nonneg))
          (mul_le_mul_of_nonneg_right hM2 hΔvw0)
    _ = contractionConst bc K R₀ τ₀ τ₁ * (τ₁ - τ₀) * dist z₁ z₂ := by
        simp only [Δvw, dist_localCharSpace]; ring

/-- Lipschitz bound `\eqref{sizeofM}` on `Metric.closedBall 0 (ballRadius bc f g)`. -/
theorem lipschitzOn_charOp (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    (hst : smallTimeCond bc f g K τ₀ τ₁) :
    LipschitzOnWith ⟨contractionConst bc K (ballRadius bc f g) τ₀ τ₁ * (τ₁ - τ₀),
        mul_nonneg (contractionConst_pos _ _ _ _ _).le (sub_nonneg.mpr hτ)⟩
      (charOp bc f g hτ hsmall hK hinit) (Metric.closedBall 0 (ballRadius bc f g)) := by
  rw [charOp_def]
  exact LipschitzOnWith.of_dist_le_mul fun _ hz₁ _ hz₂ ↦ dist_charOpRaw_le_aux bc
    hinit.compatibleInitTriple hτ hsmall hK (hst.rodSupNorm_add_le hτ) le_rfl hz₁ hz₂

/-- `ContractingWith` instance for `charOp` on `Metric.closedBall 0 (ballRadius bc f g)`. -/
theorem contractingWith_charOp (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    (hst : smallTimeCond bc f g K τ₀ τ₁)
    (hm : contractionConst bc K (ballRadius bc f g) τ₀ τ₁ * (τ₁ - τ₀) < 1) :
    ContractingWith ⟨contractionConst bc K (ballRadius bc f g) τ₀ τ₁ * (τ₁ - τ₀),
        mul_nonneg (contractionConst_pos _ _ _ _ _).le (sub_nonneg.mpr hτ)⟩
      ((mapsTo_closedBall_charOp bc f g hτ hsmall hK hinit hst).restrict
        (charOp bc f g hτ hsmall hK hinit) _ _) :=
  ⟨hm, lipschitzOnWith_iff_restrict.mp (lipschitzOn_charOp bc f g hτ hsmall hK hinit hst)⟩

/-! ### 3. Local Banach Fixed Point and Existence of a Contraction Step -/

/-- Unique local fixed point `(u, v, w)` of `\eqref{IBVP4}` in `Metric.closedBall 0 R`. -/
def localFixedPoint (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    (hst : smallTimeCond bc f g K τ₀ τ₁)
    (hm : contractionConst bc K (ballRadius bc f g) τ₀ τ₁ * (τ₁ - τ₀) < 1) :
    LocalCharSpace τ₀ τ₁ :=
  ContractingWith.efixedPoint' (charOp bc f g hτ hsmall hK hinit)
    isComplete_closedBall_localCharSpace (mapsTo_closedBall_charOp bc f g hτ hsmall hK hinit hst)
    (contractingWith_charOp bc f g hτ hsmall hK hinit hst hm) 0
    (Metric.mem_closedBall_self (ballRadius_pos bc f g).le) (edist_ne_top _ _)

/-- Membership of `localFixedPoint` in `Metric.closedBall 0 (ballRadius bc f g)`. -/
theorem localFixedPoint_mem_closedBall (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    (hst : smallTimeCond bc f g K τ₀ τ₁)
    (hm : contractionConst bc K (ballRadius bc f g) τ₀ τ₁ * (τ₁ - τ₀) < 1) :
    localFixedPoint bc f g hτ hsmall hK hinit hst hm ∈
      Metric.closedBall 0 (ballRadius bc f g) :=
  ContractingWith.efixedPoint_mem' isComplete_closedBall_localCharSpace
    (mapsTo_closedBall_charOp bc f g hτ hsmall hK hinit hst)
    (contractingWith_charOp bc f g hτ hsmall hK hinit hst hm)
    (Metric.mem_closedBall_self (ballRadius_pos bc f g).le) (edist_ne_top _ _)

/-- Fixed-point property `charOp ... (localFixedPoint ...) = localFixedPoint ...`. -/
theorem isFixedPt_localFixedPoint (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    (hst : smallTimeCond bc f g K τ₀ τ₁)
    (hm : contractionConst bc K (ballRadius bc f g) τ₀ τ₁ * (τ₁ - τ₀) < 1) :
    IsFixedPt (charOp bc f g hτ hsmall hK hinit)
      (localFixedPoint bc f g hτ hsmall hK hinit hst hm) :=
  ContractingWith.efixedPoint_isFixedPt' isComplete_closedBall_localCharSpace
    (mapsTo_closedBall_charOp bc f g hτ hsmall hK hinit hst)
    (contractingWith_charOp bc f g hτ hsmall hK hinit hst hm)
    (Metric.mem_closedBall_self (ballRadius_pos bc f g).le) (edist_ne_top _ _)

/-- Picard iteration convergence `(charOp)^[n] 0 → localFixedPoint`. -/
theorem tendsto_iterate_localFixedPoint (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    (hst : smallTimeCond bc f g K τ₀ τ₁)
    (hm : contractionConst bc K (ballRadius bc f g) τ₀ τ₁ * (τ₁ - τ₀) < 1) :
    Tendsto (fun n ↦ (charOp bc f g hτ hsmall hK hinit)^[n] 0) atTop
      (𝓝 (localFixedPoint bc f g hτ hsmall hK hinit hst hm)) :=
  ContractingWith.tendsto_iterate_efixedPoint' isComplete_closedBall_localCharSpace
    (mapsTo_closedBall_charOp bc f g hτ hsmall hK hinit hst)
    (contractingWith_charOp bc f g hτ hsmall hK hinit hst hm)
    (Metric.mem_closedBall_self (ballRadius_pos bc f g).le) (edist_ne_top _ _)

/-- Existence of a local contraction step `τ₁ ∈ (τ₀, Tlim]` depending only on `ballRadius`,
`rodSupNorm f`, and `stripSupNorm τ₀ Tlim K`. -/
theorem exists_local_window (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ Tlim : ℝ} (hτT : τ₀ < Tlim) (hK : ContinuousOn K (compactStrip τ₀ Tlim)) :
    ∃ τ₁ : ℝ, τ₀ < τ₁ ∧ τ₁ ≤ Tlim ∧ τ₁ - τ₀ < 1 / 2 ∧ smallTimeCond bc f g K τ₀ τ₁ ∧
      contractionConst bc K (ballRadius bc f g) τ₀ τ₁ * (τ₁ - τ₀) < 1 := by
  set R := ballRadius bc f g; set K₀ := stripSupNorm τ₀ Tlim K
  set M₀ := max (8 * K₀ * Real.exp (2 * R)) (1 + 4 * bcoeff bc * Real.cosh R)
  have hM₀ : 1 ≤ M₀ := (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
    (bcoeff_nonneg bc)) (Real.cosh_pos R).le)).trans (le_max_right _ _)
  let Φ : ℝ → ℝ := fun δ ↦ R * δ + 4 * K₀ * Real.exp (2 * R) * δ +
    4 * bcoeff bc * Real.sinh (rodSupNorm f + R * δ) - 4 * bcoeff bc * Real.sinh (rodSupNorm f)
  have hΦcont : Continuous Φ := (((continuous_const.mul continuous_id).add
    (continuous_const.mul continuous_id)).add (continuous_const.mul (Real.continuous_sinh.comp
      (continuous_const.add (continuous_const.mul continuous_id))))).sub continuous_const
  rcases Metric.eventually_nhds_iff.mp ((hΦcont.continuousAt.tendsto).eventually
    (gt_mem_nhds (by simp [Φ] : Φ 0 < 1))) with ⟨δ₁, hδ₁pos, hδ₁⟩
  let δ : ℝ := min (Tlim - τ₀) (min (1 / 4) (min (δ₁ / 2) (1 / (2 * M₀))))
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hτT) (lt_min (by norm_num)
    (lt_min (half_pos hδ₁pos) (one_div_pos.mpr (by linarith))))
  have hδ_Tlim : δ ≤ Tlim - τ₀ := min_le_left _ _
  have hδ_14 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1 : δ ≤ δ₁ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_M₀ : δ ≤ 1 / (2 * M₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKmono : stripSupNorm τ₀ (τ₀ + δ) K ≤ K₀ :=
    stripSupNorm_mono le_rfl (by linarith) (by linarith) hK
  refine ⟨τ₀ + δ, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have hΦd : Φ δ < 1 := hδ₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
      exact lt_of_le_of_lt hδ_1 (half_lt_self hδ₁pos))
    rw [smallTimeCond_def]; simp only [add_sub_cancel_left]
    have hexp0 : 0 ≤ 4 * Real.exp (2 * R) * δ := by positivity
    nlinarith [hΦd]
  · have hM_le : contractionConst bc K R τ₀ (τ₀ + δ) ≤ M₀ := by
      rw [contractionConst_def]
      exact max_le_max (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKmono (by norm_num)) (Real.exp_pos _).le) le_rfl
    have hprod := mul_le_mul hM_le hδ_M₀ hδpos.le (by linarith)
    have hhalf : M₀ * (1 / (2 * M₀)) = 1 / 2 := by field_simp [show M₀ ≠ 0 by linarith]
    simp only [add_sub_cancel_left]; linarith

end Papers.arxiv_2507_21227
