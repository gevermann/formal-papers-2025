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

public import Papers.arxiv_2507_21227.CharacteristicUniqueness
public import Papers.arxiv_2507_21227.CharacteristicFubini

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# C¹ Regularity of Characteristic Fixed Points and Converse Representation

Upgrades any fixed point `z = (u, v, w)` of `charOp` on `compactStrip τ₀ τ₁` (`τ₀ < τ₁`,
`τ₁ - τ₀ < 1/2`) to a `C^1` characteristic wave solution with `L⁺ u = v`, `L⁻ u = w`, initial
data `(f, g)`, and Dirichlet/Robin boundary data, and proves the converse representation.

## Main declarations
- `contDiffOn_one_compactStrip_of_partials`, `contDiffOn_one_of_isFixedPt`: `C^1` regularity.
- `partialTauOn_of_isFixedPt`, `partialLambda_of_isFixedPt`, `nullPlusOn_of_isFixedPt`,
  `nullMinusOn_of_isFixedPt`, `characteristicWave_of_isFixedPt`: characteristic wave identities.
- `init_of_isFixedPt`, `bdry_dirichlet_of_isFixedPt`, `bdry_robin_of_isFixedPt`: data & BCs.
- `isFixedPt_charOpRaw_of_characteristicWave`, `isFixedPt_of_characteristicWave`: converse.

## Source correspondence
- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`), `\eqref{uutilde}`, `\eqref{IBVP4}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Product-Domain `C^1` Regularity from Continuous Partial Derivatives -/

private theorem abs_sub_le_of_mem_uIcc {a b r : ℝ} (hr : r ∈ Set.uIcc a b) : |r - a| ≤ |b - a| := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hr
    rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (sub_nonneg.mpr hab)]; linarith [hr.2]
  · rw [Set.uIcc_of_ge hba] at hr
    rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (sub_nonpos.mpr hba)]; linarith [hr.1]

private theorem slice_sub_mul_norm_le (φ dφ : ℝ → ℝ) {s : Set ℝ}
    (hIcc : ∀ ⦃x y : ℝ⦄, x ∈ s → y ∈ s → Set.uIcc x y ⊆ s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (c ε : ℝ)
    (hd : ∀ r ∈ Set.uIcc a b, HasDerivWithinAt φ (dφ r) s r)
    (hbd : ∀ r ∈ Set.uIcc a b, |dφ r - c| ≤ ε) :
    |φ b - φ a - c * (b - a)| ≤ ε * |b - a| := by
  have hmvt := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ ((hd r hr).mono (hIcc ha hb)).sub
      (by simpa using ((hasDerivAt_id r).const_mul c).hasDerivWithinAt))
    (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hbd r hr)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Pi.sub_apply, Real.norm_eq_abs,
    show φ b - c * b - (φ a - c * a) = φ b - φ a - c * (b - a) by ring] using hmvt

/-- A function on `compactStrip τ₀ τ₁` (`τ₀ < τ₁`) with continuous slice partial derivatives
`ut`, `ul` is `ContDiffOn ℝ 1` on `compactStrip τ₀ τ₁` with `partialTauOn = ut` and
`partialLambda = ul`. -/
theorem contDiffOn_one_compactStrip_of_partials {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁)
    {u ut ul : ℝ × ℝ → ℝ} (hut : ContinuousOn ut (compactStrip τ₀ τ₁))
    (hul : ContinuousOn ul (compactStrip τ₀ τ₁))
    (hdt : ∀ p ∈ compactStrip τ₀ τ₁,
      HasDerivWithinAt (fun τ ↦ u (τ, p.2)) (ut p) (Set.Icc τ₀ τ₁) p.1)
    (hdl : ∀ p ∈ compactStrip τ₀ τ₁,
      HasDerivWithinAt (fun y ↦ u (p.1, y)) (ul p) rodInterval p.2) :
    ContDiffOn ℝ 1 u (compactStrip τ₀ τ₁) ∧
      (∀ p ∈ compactStrip τ₀ τ₁, partialTauOn (Set.Icc τ₀ τ₁) u p = ut p) ∧
      (∀ p ∈ compactStrip τ₀ τ₁, partialLambda u p = ul p) := by
  let S : Set (ℝ × ℝ) := compactStrip τ₀ τ₁
  let L : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    ut p • ContinuousLinearMap.fst ℝ ℝ ℝ + ul p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hrod_sub : ∀ ⦃x y : ℝ⦄, x ∈ rodInterval → y ∈ rodInterval →
      Set.uIcc x y ⊆ rodInterval := fun x y hx hy ↦ by
    rw [rodInterval_def] at hx hy ⊢; exact Set.uIcc_subset_Icc hx hy
  have hfd : ∀ p ∈ S, HasFDerivWithinAt u (L p) S p := by
    intro p hp; rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δt, hδt_pos, hδt⟩ := Metric.continuousWithinAt_iff.mp (hut p hp) (ε / 2) hε2
    obtain ⟨δl, hδl_pos, hδl⟩ := Metric.continuousWithinAt_iff.mp (hul p hp) (ε / 2) hε2
    rw [Metric.nhdsWithin_basis_ball.eventually_iff]
    refine ⟨min δt δl, lt_min hδt_pos hδl_pos, fun q ⟨hqp, hqS⟩ ↦ ?_⟩
    rw [Metric.mem_ball] at hqp
    have hp_m := mem_compactStrip_iff.mp hp; have hq_m := mem_compactStrip_iff.mp hqS
    have hqp_m : max |q.1 - p.1| |q.2 - p.2| < min δt δl := by
      simpa [Prod.dist_eq, Real.dist_eq] using hqp
    have hr_mem : ∀ {r}, r ∈ Set.uIcc p.1 q.1 → (r, p.2) ∈ S := fun hr ↦
      mem_compactStrip_iff.mpr ⟨Set.uIcc_subset_Icc hp_m.1 hq_m.1 hr, hp_m.2⟩
    have hs_mem : ∀ {s}, s ∈ Set.uIcc p.2 q.2 → (q.1, s) ∈ S := fun hs ↦
      mem_compactStrip_iff.mpr ⟨hq_m.1, hrod_sub hp_m.2 hq_m.2 hs⟩
    have ht_est : |u (q.1, p.2) - u p - ut p * (q.1 - p.1)| ≤ (ε / 2) * |q.1 - p.1| :=
      slice_sub_mul_norm_le (fun τ ↦ u (τ, p.2)) (fun τ ↦ ut (τ, p.2))
        (fun _ _ hx hy ↦ Set.uIcc_subset_Icc hx hy) hp_m.1 hq_m.1 (ut p) (ε / 2)
        (fun r hr ↦ hdt (r, p.2) (hr_mem hr))
        fun r hr ↦ (hδt (x := (r, p.2)) (hr_mem hr) (by
          simpa [Prod.dist_eq, Real.dist_eq] using (abs_sub_le_of_mem_uIcc hr).trans_lt
            ((le_max_left _ _).trans_lt (hqp_m.trans_le (min_le_left _ _))))).le
    have hl_est : |u q - u (q.1, p.2) - ul p * (q.2 - p.2)| ≤ (ε / 2) * |q.2 - p.2| :=
      slice_sub_mul_norm_le (fun y ↦ u (q.1, y)) (fun y ↦ ul (q.1, y))
        hrod_sub hp_m.2 hq_m.2 (ul p) (ε / 2) (fun s hs ↦ hdl (q.1, s) (hs_mem hs))
        fun s hs ↦ (hδl (x := (q.1, s)) (hs_mem hs) (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt ((le_max_left _ _).trans_lt (hqp_m.trans_le (min_le_right _ _)))
            ((abs_sub_le_of_mem_uIcc hs).trans_lt
              ((le_max_right _ _).trans_lt (hqp_m.trans_le (min_le_right _ _)))))).le
    rw [Real.norm_eq_abs, show L p (q - p) = ut p * (q.1 - p.1) + ul p * (q.2 - p.2) by
        simp [L, smul_eq_mul], Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have htri := abs_add_le (u q - u (q.1, p.2) - ul p * (q.2 - p.2))
      (u (q.1, p.2) - u p - ut p * (q.1 - p.1))
    rw [show u q - u (q.1, p.2) - ul p * (q.2 - p.2) + (u (q.1, p.2) - u p - ut p * (q.1 - p.1)) =
      u q - u p - (ut p * (q.1 - p.1) + ul p * (q.2 - p.2)) by ring] at htri
    nlinarith [ht_est, hl_est, hε2, le_max_left |q.1 - p.1| |q.2 - p.2|,
      le_max_right |q.1 - p.1| |q.2 - p.2|]
  refine ⟨?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [← zero_add (1 : ℕ∞ω),
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_compactStrip hτ)]
    exact ⟨fun h ↦ by simp at h, L,
      contDiffOn_zero.mpr ((hut.smul continuousOn_const).add (hul.smul continuousOn_const)), hfd⟩
  · rw [partialTauOn_def]
    exact (hdt p hp).derivWithin (uniqueDiffOn_Icc hτ p.1 (mem_compactStrip_iff.mp hp).1)
  · rw [partialLambda_def]
    exact (hdl p hp).derivWithin (uniqueDiffOn_rodInterval p.2 (mem_compactStrip_iff.mp hp).2)

/-! ### 2. Characteristic Integral Relations and Potential Identity for Fixed Points -/

private theorem kern_integral_eq_strip {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁)
    (u : C(compactStrip τ₀ τ₁, ℝ)) {a b : ℝ} (hab : a ≤ b) {γ : ℝ → ℝ}
    (hmem : ∀ s ∈ Set.Icc a b, (s, γ s) ∈ compactStrip τ₀ τ₁) :
    ∫ s in a..b, kernExt K hτ u (s, γ s) =
      ∫ s in a..b, K (s, γ s) * Real.exp (-2 * stripExt hτ u (s, γ s)) :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [kernExt_def, stripClamp_coe_eq_self hτ (hmem s (Set.uIcc_of_le hab ▸ hs))]

private theorem v_along_minus_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {s₁ s₂ ξ : ℝ} (hs : s₁ ≤ s₂) (hs₁ : s₁ ∈ Set.Icc τ₀ τ₁) (hs₂ : s₂ ∈ Set.Icc τ₀ τ₁)
    (hy₁ : ξ - s₁ ∈ rodInterval) (hy₂ : ξ - s₂ ∈ rodInterval) :
    stripExt hτ.le (z 1) (s₂, ξ - s₂) - stripExt hτ.le (z 1) (s₁, ξ - s₁) =
      -∫ s in s₁..s₂, K (s, ξ - s) * Real.exp (-2 * stripExt hτ.le (z 0) (s, ξ - s)) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ kernExt K hτ.le (z 0) (s, ξ - s)) volume a b :=
    fun a b ↦ ((continuous_kernExt hτ.le hK (z 0)).comp
      (continuous_id.prodMk (continuous_const.sub continuous_id))).intervalIntegrable a b
  rw [← kern_integral_eq_strip hτ.le (z 0) hs fun s hsm ↦ mem_compactStrip_iff.mpr
    ⟨⟨hs₁.1.trans hsm.1, hsm.2.trans hs₂.2⟩, mem_rodInterval_iff.mpr
      ⟨by linarith [(mem_rodInterval_iff.mp hy₂).1, hsm.2],
       by linarith [(mem_rodInterval_iff.mp hy₁).2, hsm.1]⟩⟩]
  have hzpt : ∀ {s : ℝ} (hsm : s ∈ Set.Icc τ₀ τ₁) (hym : ξ - s ∈ rodInterval),
      stripExt hτ.le (z 1) (s, ξ - s) = charOp bc f g hτ.le hsmall hK hinit z 1
        ⟨(s, ξ - s), mem_compactStrip_iff.mpr ⟨hsm, hym⟩⟩ := fun {s} hsm hym ↦ by
    let p : compactStrip τ₀ τ₁ := ⟨(s, ξ - s), mem_compactStrip_iff.mpr ⟨hsm, hym⟩⟩
    rw [stripExt_eq_apply hτ.le _ p.2]; exact congrArg (fun φ ↦ φ 1 p) hz.eq.symm
  have hz₁ := hzpt hs₁ hy₁; have hz₂ := hzpt hs₂ hy₂
  by_cases hξ : ξ ≤ 1 + τ₀
  · rw [charOp_apply_v_le bc f g hτ.le hsmall hK hinit z (by dsimp; linarith)] at hz₁ hz₂
    simp only [← kernExt_def] at hz₁ hz₂; simp_rw [sub_add_cancel] at hz₁ hz₂
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint τ₀ s₁) (hint s₁ s₂)]
  · push Not at hξ
    rw [charOp_apply_v_ge bc f g hτ.le hsmall hK hinit z (by dsimp; linarith)] at hz₁ hz₂
    simp only [uRight_def, wRight_def, ← kernExt_def,
      show s₁ + (ξ - s₁) - 1 = ξ - 1 by ring, show s₂ + (ξ - s₂) - 1 = ξ - 1 by ring,
      show 2 - s₁ - (ξ - s₁) = 2 - ξ by ring, show 2 - s₂ - (ξ - s₂) = 2 - ξ by ring] at hz₁ hz₂
    simp_rw [sub_add_cancel] at hz₁ hz₂
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint (ξ - 1) s₁) (hint s₁ s₂)]

private theorem w_along_plus_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {s₁ s₂ η : ℝ} (hs : s₁ ≤ s₂) (hs₁ : s₁ ∈ Set.Icc τ₀ τ₁) (hs₂ : s₂ ∈ Set.Icc τ₀ τ₁)
    (hy₁ : η + s₁ ∈ rodInterval) (hy₂ : η + s₂ ∈ rodInterval) :
    stripExt hτ.le (z 2) (s₂, η + s₂) - stripExt hτ.le (z 2) (s₁, η + s₁) =
      -∫ s in s₁..s₂, K (s, η + s) * Real.exp (-2 * stripExt hτ.le (z 0) (s, η + s)) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ kernExt K hτ.le (z 0) (s, η + s)) volume a b :=
    fun a b ↦ ((continuous_kernExt hτ.le hK (z 0)).comp
      (continuous_id.prodMk (continuous_const.add continuous_id))).intervalIntegrable a b
  rw [← kern_integral_eq_strip hτ.le (z 0) hs fun s hsm ↦ mem_compactStrip_iff.mpr
    ⟨⟨hs₁.1.trans hsm.1, hsm.2.trans hs₂.2⟩, mem_rodInterval_iff.mpr
      ⟨by linarith [(mem_rodInterval_iff.mp hy₁).1, hsm.1],
       by linarith [(mem_rodInterval_iff.mp hy₂).2, hsm.2]⟩⟩]
  have hzpt : ∀ {s : ℝ} (hsm : s ∈ Set.Icc τ₀ τ₁) (hym : η + s ∈ rodInterval),
      stripExt hτ.le (z 2) (s, η + s) = charOp bc f g hτ.le hsmall hK hinit z 2
        ⟨(s, η + s), mem_compactStrip_iff.mpr ⟨hsm, hym⟩⟩ := fun {s} hsm hym ↦ by
    let p : compactStrip τ₀ τ₁ := ⟨(s, η + s), mem_compactStrip_iff.mpr ⟨hsm, hym⟩⟩
    rw [stripExt_eq_apply hτ.le _ p.2]; exact congrArg (fun φ ↦ φ 2 p) hz.eq.symm
  have hz₁ := hzpt hs₁ hy₁; have hz₂ := hzpt hs₂ hy₂
  by_cases hη : -η ≤ τ₀
  · rw [charOp_apply_w_le bc f g hτ.le hsmall hK hinit z (by dsimp; linarith)] at hz₁ hz₂
    simp only [← kernExt_def] at hz₁ hz₂; simp_rw [add_sub_cancel_right] at hz₁ hz₂
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint τ₀ s₁) (hint s₁ s₂)]
  · push Not at hη
    rw [charOp_apply_w_ge bc f g hτ.le hsmall hK hinit z (by dsimp; linarith)] at hz₁ hz₂
    simp only [uLeft_def, vLeft_def, ← kernExt_def,
      show s₁ - (η + s₁) = -η by ring, show s₂ - (η + s₂) = -η by ring] at hz₁ hz₂
    simp_rw [add_sub_cancel_right] at hz₁ hz₂
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint (-η) s₁) (hint s₁ s₂)]

private theorem vw_sub_init_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {y : ℝ} (hy : y ∈ rodInterval) :
    stripExt hτ.le (z 1) (τ₀, y) = g y + derivWithin f rodInterval y ∧
      stripExt hτ.le (z 2) (τ₀, y) = g y - derivWithin f rodInterval y := by
  have hy_m := mem_rodInterval_iff.mp hy
  let p₀ : compactStrip τ₀ τ₁ := ⟨(τ₀, y), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ.le⟩, hy⟩⟩
  have hzpt (i : Fin 3) : stripExt hτ.le (z i) p₀.1 = charOp bc f g hτ.le hsmall hK hinit z i p₀ :=
    by rw [stripExt_eq_apply hτ.le _ p₀.2]; exact congrArg (fun φ ↦ φ i p₀) hz.eq.symm
  have hz1 := hzpt 1; have hz2 := hzpt 2
  rw [charOp_apply_v_le bc f g hτ.le hsmall hK hinit z (p := p₀)
    (by dsimp [p₀]; linarith [hy_m.2])] at hz1
  rw [charOp_apply_w_le bc f g hτ.le hsmall hK hinit z (p := p₀)
    (by dsimp [p₀]; linarith [hy_m.1])] at hz2
  simp only [p₀, intervalIntegral.integral_same, sub_zero, add_sub_cancel_right,
    sub_add_cancel] at hz1 hz2; exact ⟨hz1, hz2⟩

private theorem potential_sub_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {τ a b : ℝ} (hτmem : τ ∈ Set.Icc τ₀ τ₁) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    stripExt hτ.le (z 0) (τ, b) - stripExt hτ.le (z 0) (τ, a) =
      (1 / 2) * ∫ y in a..b, (stripExt hτ.le (z 1) (τ, y) - stripExt hτ.le (z 2) (τ, y)) := by
  have hsub_rod : Set.Icc a b ⊆ rodInterval := by
    rw [rodInterval_def]; exact Set.Icc_subset_Icc ha hb
  have hsub_rect : Set.Icc τ₀ τ ×ˢ Set.Icc a b ⊆ compactStrip τ₀ τ₁ := fun ⟨s, y⟩ ⟨hs, hy⟩ ↦
    mem_compactStrip_iff.mpr ⟨⟨hs.1, hs.2.trans hτmem.2⟩, hsub_rod hy⟩
  have hrect := rect_potential_sub_eq_of_char hτmem.1 hab
    ((hK.mul (Real.continuous_exp.comp_continuousOn
      ((continuous_stripExt hτ.le (z 0)).continuousOn.const_smul (-2 : ℝ)))).mono hsub_rect)
    ((continuous_stripExt hτ.le (z 1)).continuousOn.mono hsub_rect)
    ((continuous_stripExt hτ.le (z 2)).continuousOn.mono hsub_rect)
    (fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ v_along_minus_of_isFixedPt bc f g hτ hsmall hK hinit hz hs
      ⟨hs₁.1, hs₁.2.trans hτmem.2⟩ ⟨hs₂.1, hs₂.2.trans hτmem.2⟩ (hsub_rod hy₁) (hsub_rod hy₂))
    (fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ w_along_plus_of_isFixedPt bc f g hτ hsmall hK hinit hz hs
      ⟨hs₁.1, hs₁.2.trans hτmem.2⟩ ⟨hs₂.1, hs₂.2.trans hτmem.2⟩ (hsub_rod hy₁) (hsub_rod hy₂))
  have hf1 : ContDiffOn ℝ 1 f rodInterval :=
    ((compatibleInitData_def bc f g).mp hinit).1.of_le one_le_two
  have hftc : ∫ y in a..b, derivWithin f rodInterval y = f b - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hf1.continuousOn.mono hsub_rod) (fun y hy ↦ ?_)
      (ii_Icc hab (hinit.continuousOn_deriv_f.mono hsub_rod))
    have hy_r : y ∈ rodInterval := hsub_rod ⟨hy.1.le, hy.2.le⟩
    have hd := (hf1.differentiableOn one_ne_zero y hy_r).hasDerivWithinAt
    rw [← hd.derivWithin (uniqueDiffOn_rodInterval y hy_r)]
    exact hd.hasDerivAt
      (rodInterval_def ▸ Icc_mem_nhds (by linarith [hy.1]) (by linarith [hy.2]))
  have hinit_int :
      ∫ y in a..b, (stripExt hτ.le (z 1) (τ₀, y) - stripExt hτ.le (z 2) (τ₀, y)) =
        2 * (f b - f a) := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y hy ↦ by
      have hvw := vw_sub_init_of_isFixedPt bc f g hτ hsmall hK hinit hz
        (hsub_rod (Set.uIcc_of_le hab ▸ hy))
      rw [hvw.1, hvw.2]; ring
  have hu_at {y : ℝ} (hy : y ∈ rodInterval) : stripExt hτ.le (z 0) (τ, y) =
      f y + (1 / 2) * ∫ s in τ₀..τ,
        (stripExt hτ.le (z 1) (s, y) + stripExt hτ.le (z 2) (s, y)) := by
    have hp : (τ, y) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr ⟨hτmem, hy⟩
    rw [stripExt_eq_apply hτ.le _ hp, congrArg (fun φ ↦ φ 0 ⟨(τ, y), hp⟩) hz.eq.symm,
      charOp_apply_u]
  linarith [hu_at (hsub_rod ⟨le_rfl, hab⟩), hu_at (hsub_rod ⟨hab, le_rfl⟩)]

private theorem regularity_tuple_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    ContDiffOn ℝ 1 (stripExt hτ.le (z 0)) (compactStrip τ₀ τ₁) ∧
      (∀ p ∈ compactStrip τ₀ τ₁,
        partialTauOn (Set.Icc τ₀ τ₁) (stripExt hτ.le (z 0)) p =
          (1 / 2) * (stripExt hτ.le (z 1) p + stripExt hτ.le (z 2) p)) ∧
      (∀ p ∈ compactStrip τ₀ τ₁,
        partialLambda (stripExt hτ.le (z 0)) p =
          (1 / 2) * (stripExt hτ.le (z 1) p - stripExt hτ.le (z 2) p)) := by
  let ut : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (stripExt hτ.le (z 1) p + stripExt hτ.le (z 2) p)
  let ul : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (stripExt hτ.le (z 1) p - stripExt hτ.le (z 2) p)
  have hut_c : Continuous ut := continuous_const.mul
    ((continuous_stripExt hτ.le (z 1)).add (continuous_stripExt hτ.le (z 2)))
  have hul_c : Continuous ul := continuous_const.mul
    ((continuous_stripExt hτ.le (z 1)).sub (continuous_stripExt hτ.le (z 2)))
  refine contDiffOn_one_compactStrip_of_partials hτ hut_c.continuousOn hul_c.continuousOn ?_ ?_
  · intro p hp; have hp_m := mem_compactStrip_iff.mp hp
    have hφ_c : Continuous (fun s ↦ ut (s, p.2)) :=
      hut_c.comp (continuous_id.prodMk continuous_const)
    have hu_eq : ∀ τ ∈ Set.Icc τ₀ τ₁,
        stripExt hτ.le (z 0) (τ, p.2) = f p.2 + ∫ s in τ₀..τ, ut (s, p.2) := fun τ hτm ↦ by
      have hτp : (τ, p.2) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr ⟨hτm, hp_m.2⟩
      rw [stripExt_eq_apply hτ.le _ hτp, congrArg (fun ψ ↦ ψ 0 ⟨(τ, p.2), hτp⟩) hz.eq.symm,
        charOp_apply_u]; simp [ut, intervalIntegral.integral_const_mul]
    exact ((intervalIntegral.integral_hasDerivAt_right (hφ_c.intervalIntegrable τ₀ p.1)
      (hφ_c.stronglyMeasurableAtFilter _ _) hφ_c.continuousAt).const_add
      (f p.2)).hasDerivWithinAt.congr hu_eq (hu_eq p.1 hp_m.1)
  · intro p hp; have hp_m := mem_compactStrip_iff.mp hp
    have hψ_c : Continuous (fun y ↦ ul (p.1, y)) :=
      hul_c.comp (continuous_const.prodMk continuous_id)
    have hu_eq : ∀ y ∈ rodInterval,
        stripExt hτ.le (z 0) (p.1, y) = stripExt hτ.le (z 0) (p.1, 0) +
          ∫ r in (0 : ℝ)..y, ul (p.1, r) := fun y hy ↦ by
      have hym := mem_rodInterval_iff.mp hy
      dsimp only [ul]; rw [intervalIntegral.integral_const_mul]
      linarith [potential_sub_of_isFixedPt bc f g hτ hsmall hK hinit hz hp_m.1 le_rfl hym.1 hym.2]
    exact ((intervalIntegral.integral_hasDerivAt_right (hψ_c.intervalIntegrable 0 p.2)
      (hψ_c.stronglyMeasurableAtFilter _ _) hψ_c.continuousAt).const_add
      (stripExt hτ.le (z 0) (p.1, 0))).hasDerivWithinAt.congr hu_eq (hu_eq p.2 hp_m.2)

/-! ### 3. `C^1` Regularity, Characteristic Wave, Initial & Boundary Identities -/

/-- The first component `stripExt hτ.le (z 0)` of any fixed point `z` of `charOp` is `C^1` on
`compactStrip τ₀ τ₁`. -/
theorem contDiffOn_one_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    ContDiffOn ℝ 1 (stripExt hτ.le (z 0)) (compactStrip τ₀ τ₁) :=
  (regularity_tuple_of_isFixedPt bc f g hτ hsmall hK hinit hz).1

/-- Time derivative identity `∂_τ u = (1/2) (v + w)` on `compactStrip τ₀ τ₁` for a fixed point. -/
theorem partialTauOn_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {p : ℝ × ℝ} (hp : p ∈ compactStrip τ₀ τ₁) :
    partialTauOn (Set.Icc τ₀ τ₁) (stripExt hτ.le (z 0)) p =
      (1 / 2) * (stripExt hτ.le (z 1) p + stripExt hτ.le (z 2) p) :=
  (regularity_tuple_of_isFixedPt bc f g hτ hsmall hK hinit hz).2.1 p hp

/-- Spatial derivative identity `∂_λ u = (1/2) (v - w)` on `compactStrip τ₀ τ₁`. -/
theorem partialLambda_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {p : ℝ × ℝ} (hp : p ∈ compactStrip τ₀ τ₁) :
    partialLambda (stripExt hτ.le (z 0)) p =
      (1 / 2) * (stripExt hτ.le (z 1) p - stripExt hτ.le (z 2) p) :=
  (regularity_tuple_of_isFixedPt bc f g hτ hsmall hK hinit hz).2.2 p hp

/-- Rightward null derivative identity `L⁺ u = v` on `compactStrip τ₀ τ₁`. -/
theorem nullPlusOn_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {p : ℝ × ℝ} (hp : p ∈ compactStrip τ₀ τ₁) :
    nullPlusOn (Set.Icc τ₀ τ₁) (stripExt hτ.le (z 0)) p = stripExt hτ.le (z 1) p := by
  rw [nullPlusOn_def, partialTauOn_of_isFixedPt bc f g hτ hsmall hK hinit hz hp,
    partialLambda_of_isFixedPt bc f g hτ hsmall hK hinit hz hp]; ring

/-- Leftward null derivative identity `L⁻ u = w` on `compactStrip τ₀ τ₁`. -/
theorem nullMinusOn_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {p : ℝ × ℝ} (hp : p ∈ compactStrip τ₀ τ₁) :
    nullMinusOn (Set.Icc τ₀ τ₁) (stripExt hτ.le (z 0)) p = stripExt hτ.le (z 2) p := by
  rw [nullMinusOn_def, partialTauOn_of_isFixedPt bc f g hτ hsmall hK hinit hz hp,
    partialLambda_of_isFixedPt bc f g hτ hsmall hK hinit hz hp]; ring

/-- The first component `stripExt hτ.le (z 0)` of a fixed point satisfies the characteristic
wave equation on `Set.Icc τ₀ τ₁`. -/
theorem characteristicWave_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z) :
    SatisfiesCharacteristicWaveOn (Set.Icc τ₀ τ₁) K (stripExt hτ.le (z 0)) where
  nullPlus_along_minus := fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ by
    have hnp (p : ℝ × ℝ) (hp : p ∈ compactStrip τ₀ τ₁) :=
      nullPlusOn_of_isFixedPt bc f g hτ hsmall hK hinit hz hp
    rw [hnp (s₂, ξ - s₂) (mem_compactStrip_iff.mpr ⟨hs₂, hy₂⟩),
      hnp (s₁, ξ - s₁) (mem_compactStrip_iff.mpr ⟨hs₁, hy₁⟩)]
    exact v_along_minus_of_isFixedPt bc f g hτ hsmall hK hinit hz hs hs₁ hs₂ hy₁ hy₂
  nullMinus_along_plus := fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ by
    have hnm (p : ℝ × ℝ) (hp : p ∈ compactStrip τ₀ τ₁) :=
      nullMinusOn_of_isFixedPt bc f g hτ hsmall hK hinit hz hp
    rw [hnm (s₂, η + s₂) (mem_compactStrip_iff.mpr ⟨hs₂, hy₂⟩),
      hnm (s₁, η + s₁) (mem_compactStrip_iff.mpr ⟨hs₁, hy₁⟩)]
    exact w_along_plus_of_isFixedPt bc f g hτ hsmall hK hinit hz hs hs₁ hs₂ hy₁ hy₂

/-- Initial conditions `u(τ₀, y) = f y` and `u̇(τ₀, y) = g y` for any fixed point of `charOp`. -/
theorem init_of_isFixedPt (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData bc f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp bc f g hτ.le hsmall hK hinit) z)
    {y : ℝ} (hy : y ∈ rodInterval) :
    stripExt hτ.le (z 0) (τ₀, y) = f y ∧
      partialTauOn (Set.Icc τ₀ τ₁) (stripExt hτ.le (z 0)) (τ₀, y) = g y := by
  have hp₀ : (τ₀, y) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ.le⟩, hy⟩
  have hvw := vw_sub_init_of_isFixedPt bc f g hτ hsmall hK hinit hz hy
  refine ⟨?_, ?_⟩
  · rw [stripExt_eq_apply hτ.le _ hp₀, congrArg (fun ψ ↦ ψ 0 ⟨(τ₀, y), hp₀⟩) hz.eq.symm,
      charOp_apply_u]; simp
  · rw [partialTauOn_of_isFixedPt bc f g hτ hsmall hK hinit hz hp₀, hvw.1, hvw.2]; ring

/-- Dirichlet boundary conditions `u(τ, 0) = u(τ, 1) = 0` for fixed points with `.dirichlet`. -/
theorem bdry_dirichlet_of_isFixedPt (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData .dirichlet f g)
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOp .dirichlet f g hτ.le hsmall hK hinit) z)
    {τ : ℝ} (hτmem : τ ∈ Set.Icc τ₀ τ₁) :
    stripExt hτ.le (z 0) (τ, 0) = 0 ∧ stripExt hτ.le (z 0) (τ, 1) = 0 := by
  rw [charOp_def] at hz
  have htr := (compatibleInitTriple_slice_of_isFixedPt .dirichlet hinit.compatibleInitTriple hτ.le
    hsmall hK hz hτmem.1 hτmem.2).bdry
  simp only [sliceFn_def] at htr; exact ⟨htr.1, htr.2.1⟩

/-- Nonlinear Robin boundary conditions for fixed points with `.robin σ`. -/
theorem bdry_robin_of_isFixedPt (σ : ℝ) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) (hinit : CompatibleInitData (.robin σ) f g)
    {z : LocalCharSpace τ₀ τ₁}
    (hz : IsFixedPt (charOp (.robin σ) f g hτ.le hsmall hK hinit) z)
    {τ : ℝ} (hτmem : τ ∈ Set.Icc τ₀ τ₁) :
    partialLambda (stripExt hτ.le (z 0)) (τ, 0) =
        σ * Real.sinh (stripExt hτ.le (z 0) (τ, 0)) ∧
      partialLambda (stripExt hτ.le (z 0)) (τ, 1) =
        -σ * Real.sinh (stripExt hτ.le (z 0) (τ, 1)) := by
  have hz' := hz; rw [charOp_def] at hz'
  have htr := (compatibleInitTriple_slice_of_isFixedPt (.robin σ) hinit.compatibleInitTriple
    hτ.le hsmall hK hz' hτmem.1 hτmem.2).bdry
  simp only [sliceFn_def] at htr
  have hpl (p : ℝ × ℝ) (hp : p ∈ compactStrip τ₀ τ₁) :=
    partialLambda_of_isFixedPt (.robin σ) f g hτ hsmall hK hinit hz hp
  rw [hpl _ (mem_compactStrip_const_zero hτmem), hpl _ (mem_compactStrip_const_one hτmem)]
  exact ⟨by linarith [htr.1], by linarith [htr.2]⟩

/-! ### 4. Converse Fixed-Point Representation -/

/-- Continuity of `nullPlusOn (Set.Icc τ₀ τ₁) u` on `compactStrip τ₀ τ₁` when `u` is `C^1`. -/
theorem continuousOn_nullPlusOn_compactStrip {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (compactStrip τ₀ τ₁)) :
    ContinuousOn (nullPlusOn (Set.Icc τ₀ τ₁) u) (compactStrip τ₀ τ₁) := by
  rw [compactStrip_def] at hu ⊢; exact continuousOn_nullPlusOn (uniqueDiffOn_Icc hτ) hu

/-- Continuity of `nullMinusOn (Set.Icc τ₀ τ₁) u` on `compactStrip τ₀ τ₁` when `u` is `C^1`. -/
theorem continuousOn_nullMinusOn_compactStrip {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (compactStrip τ₀ τ₁)) :
    ContinuousOn (nullMinusOn (Set.Icc τ₀ τ₁) u) (compactStrip τ₀ τ₁) := by
  rw [compactStrip_def] at hu ⊢; exact continuousOn_nullMinusOn (uniqueDiffOn_Icc hτ) hu

private theorem time_integral_of_contDiffOn {τ₀ τ₁ τ y : ℝ} (hτ : τ₀ < τ₁) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (compactStrip τ₀ τ₁)) (hτm : τ ∈ Set.Icc τ₀ τ₁)
    (hy : y ∈ rodInterval) :
    u (τ₀, y) + (1 / 2) * ∫ s in τ₀..τ,
        (nullPlusOn (Set.Icc τ₀ τ₁) u (s, y) + nullMinusOn (Set.Icc τ₀ τ₁) u (s, y)) =
      u (τ, y) := by
  have hu_prod : ContDiffOn ℝ 1 u (Set.Icc τ₀ τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hJ := uniqueDiffOn_Icc hτ
  have hut_c : ContinuousOn (partialTauOn (Set.Icc τ₀ τ₁) u) (compactStrip τ₀ τ₁) := by
    rw [compactStrip_def]; exact continuousOn_partialTauOn hJ hu_prod
  have hcongr : ∫ s in τ₀..τ,
        (nullPlusOn (Set.Icc τ₀ τ₁) u (s, y) + nullMinusOn (Set.Icc τ₀ τ₁) u (s, y)) =
      2 * ∫ s in τ₀..τ, partialTauOn (Set.Icc τ₀ τ₁) u (s, y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ add_nullPlusOn_nullMinusOn _ u (s, y)
  have hftc : ∫ s in τ₀..τ, partialTauOn (Set.Icc τ₀ τ₁) u (s, y) = u (τ, y) - u (τ₀, y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτm.1
      (hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ mem_compactStrip_iff.mpr ⟨⟨hs.1, hs.2.trans hτm.2⟩, hy⟩)
      (fun s hs ↦ (hasDerivWithinAt_partialTauOn hJ hu_prod (p := (s, y))
        ⟨⟨hs.1.le, hs.2.le.trans hτm.2⟩, hy⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hτm.2)))
      (ii_Icc hτm.1 (hut_c.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ mem_compactStrip_iff.mpr ⟨⟨hs.1, hs.2.trans hτm.2⟩, hy⟩))
  rw [hcongr, hftc]; ring

private theorem partialTauOn_boundary_zero {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) {u : ℝ × ℝ → ℝ}
    {y τ : ℝ} (hτm : τ ∈ Set.Icc τ₀ τ₁) (h0 : ∀ r ∈ Set.Icc τ₀ τ₁, u (r, y) = 0) :
    partialTauOn (Set.Icc τ₀ τ₁) u (τ, y) = 0 := by
  rw [partialTauOn_def]
  exact ((hasDerivWithinAt_const τ (Set.Icc τ₀ τ₁) (0 : ℝ)).congr
    (fun r hr ↦ h0 r hr) (h0 τ hτm)).derivWithin (uniqueDiffOn_Icc hτ τ hτm)

/-- Any `C^1` characteristic wave solution on `compactStrip τ₀ τ₁` with Dirichlet or Robin
boundary conditions gives a fixed point of `charOpRaw` for any matching `CompatibleInitTriple`. -/
theorem isFixedPt_charOpRaw_of_characteristicWave (bc : BdryCondition) {u₀ v₀ w₀ : ℝ → ℝ}
    {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (compactStrip τ₀ τ₁))
    (hw : SatisfiesCharacteristicWaveOn (Set.Icc τ₀ τ₁) K u)
    (hbdry : match bc with
      | .dirichlet => ∀ τ ∈ Set.Icc τ₀ τ₁, u (τ, 0) = 0 ∧ u (τ, 1) = 0
      | .robin σ => ∀ τ ∈ Set.Icc τ₀ τ₁, partialLambda u (τ, 0) = σ * Real.sinh (u (τ, 0)) ∧
          partialLambda u (τ, 1) = -σ * Real.sinh (u (τ, 1)))
    (htriple : CompatibleInitTriple bc u₀ v₀ w₀)
    (hu0 : ∀ y ∈ rodInterval, u (τ₀, y) = u₀ y)
    (hv0 : ∀ y ∈ rodInterval, nullPlusOn (Set.Icc τ₀ τ₁) u (τ₀, y) = v₀ y)
    (hw0 : ∀ y ∈ rodInterval, nullMinusOn (Set.Icc τ₀ τ₁) u (τ₀, y) = w₀ y) :
    IsFixedPt (charOpRaw bc htriple hτ.le hsmall hK)
      (mkCharTuple ⟨fun p ↦ u p.1, hu.continuousOn.domRestrict⟩
        ⟨fun p ↦ nullPlusOn (Set.Icc τ₀ τ₁) u p.1,
          (continuousOn_nullPlusOn_compactStrip hτ hu).domRestrict⟩
        ⟨fun p ↦ nullMinusOn (Set.Icc τ₀ τ₁) u p.1,
          (continuousOn_nullMinusOn_compactStrip hτ hu).domRestrict⟩) := by
  let uC : C(compactStrip τ₀ τ₁, ℝ) := ⟨fun p ↦ u p.1, hu.continuousOn.domRestrict⟩
  let vC : C(compactStrip τ₀ τ₁, ℝ) := ⟨fun p ↦ nullPlusOn (Set.Icc τ₀ τ₁) u p.1,
    (continuousOn_nullPlusOn_compactStrip hτ hu).domRestrict⟩
  let wC : C(compactStrip τ₀ τ₁, ℝ) := ⟨fun p ↦ nullMinusOn (Set.Icc τ₀ τ₁) u p.1,
    (continuousOn_nullMinusOn_compactStrip hτ hu).domRestrict⟩
  let z := mkCharTuple uC vC wC
  have htime : ∀ {τ y : ℝ}, τ ∈ Set.Icc τ₀ τ₁ → y ∈ rodInterval →
      u₀ y + (1 / 2) * ∫ s in τ₀..τ, (stripExt hτ.le vC (s, y) + stripExt hτ.le wC (s, y)) =
        u (τ, y) := fun {τ y} hτm hy ↦ by
    rw [← hu0 _ hy, show ∫ s in τ₀..τ, (stripExt hτ.le vC (s, y) + stripExt hτ.le wC (s, y)) =
        ∫ s in τ₀..τ, (nullPlusOn (Set.Icc τ₀ τ₁) u (s, y) +
          nullMinusOn (Set.Icc τ₀ τ₁) u (s, y)) from intervalIntegral.integral_congr fun s hsm ↦ by
      have hs := Set.uIcc_of_le hτm.1 ▸ hsm
      have hm := (mem_compactStrip_iff (p := (s, y))).mpr ⟨⟨hs.1, hs.2.trans hτm.2⟩, hy⟩
      rw [stripExt_eq_apply hτ.le _ hm, stripExt_eq_apply hτ.le _ hm]; rfl]
    exact time_integral_of_contDiffOn hτ hu hτm hy
  have hkern : ∀ {a b : ℝ} {γ : ℝ → ℝ}, a ≤ b →
      (∀ s ∈ Set.Icc a b, (s, γ s) ∈ compactStrip τ₀ τ₁) →
      ∫ s in a..b, K (stripClamp τ₀ τ₁ hτ.le (s, γ s)).1 *
          Real.exp (-2 * stripExt hτ.le uC (s, γ s)) =
        ∫ s in a..b, K (s, γ s) * Real.exp (-2 * u (s, γ s)) := fun hab hmem ↦ by
    simpa only [← kernExt_def] using (kern_integral_eq_strip hτ.le uC hab hmem).trans
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [stripExt_eq_apply hτ.le _ (hmem s (Set.uIcc_of_le hab ▸ hs))]; rfl)
  have h0 (p : compactStrip τ₀ τ₁) : charOpRaw bc htriple hτ.le hsmall hK z 0 p = z 0 p := by
    rw [charOpRaw_apply_u, mkCharTuple_zero, mkCharTuple_one, mkCharTuple_two]
    exact htime (mem_compactStrip_iff.mp p.2).1 (mem_compactStrip_iff.mp p.2).2
  have h1 (p : compactStrip τ₀ τ₁) : charOpRaw bc htriple hτ.le hsmall hK z 1 p = z 1 p := by
      have hp := mem_compactStrip_iff.mp p.2; rw [mkCharTuple_one]
      by_cases hle : p.1.1 + p.1.2 ≤ 1 + τ₀
      · rw [charOpRaw_apply_v_le bc htriple hτ.le hsmall hK z hle, mkCharTuple_zero,
          hkern hp.1.1 (fun s hs ↦ mem_compactStrip_plus_init p.2 hle hs),
          ← hv0 _ (mem_rodInterval_plus_init p.2 hle)]
        have hwave := hw.nullPlus_along_minus (ξ := p.1.2 + p.1.1) hp.1.1 ⟨le_rfl, hτ.le⟩ hp.1
          (mem_rodInterval_plus_init p.2 hle) (by rw [add_sub_cancel_right]; exact hp.2)
        rw [add_sub_cancel_right] at hwave; change _ = nullPlusOn (Set.Icc τ₀ τ₁) u p.1; linarith
      · have hge : 1 + τ₀ ≤ p.1.1 + p.1.2 := le_of_not_ge hle
        have hp2 := (mem_rodInterval_iff.mp hp.2).2
        rw [charOpRaw_apply_v_ge bc htriple hτ.le hsmall hK z hge,
          mkCharTuple_zero, mkCharTuple_one, mkCharTuple_two]
        let τb := p.1.1 + p.1.2 - 1
        have hτb_m : τb ∈ Set.Icc τ₀ τ₁ := ⟨by linarith, by linarith [hp.1.2]⟩
        have heq1 : 2 - p.1.1 - p.1.2 + τb = 1 := by dsimp [τb]; ring
        have heq2 : p.1.2 + p.1.1 - τb = 1 := by dsimp [τb]; ring
        have huR : uRight u₀ hτ.le vC wC p = u (τb, 1) := by
          rw [uRight_eq_of_ge u₀ hτ.le vC wC hge]; exact htime hτb_m one_mem_rodInterval
        have hwR : wRight w₀ K hτ.le uC p = nullMinusOn (Set.Icc τ₀ τ₁) u (τb, 1) := by
          rw [wRight_eq_of_ge w₀ K hτ.le hsmall uC hge,
            hkern (by linarith : τ₀ ≤ τb) (fun s hs ↦ mem_compactStrip_wRight p.2 hge hsmall hs),
            ← hw0 _ (mem_rodInterval_wRight p.2 hge hsmall)]
          have hwave := hw.nullMinus_along_plus (η := 2 - p.1.1 - p.1.2) (by linarith : τ₀ ≤ τb)
            ⟨le_rfl, hτ.le⟩ hτb_m (mem_rodInterval_wRight p.2 hge hsmall)
            (heq1 ▸ one_mem_rodInterval)
          rw [heq1] at hwave; linarith
        have href : bdryTerm bc (u (τb, 1)) (nullMinusOn (Set.Icc τ₀ τ₁) u (τb, 1)) =
            nullPlusOn (Set.Icc τ₀ τ₁) u (τb, 1) := by
          cases bc with
          | dirichlet =>
            rw [bdryTerm_dirichlet, nullPlusOn_def, nullMinusOn_def,
              partialTauOn_boundary_zero hτ hτb_m fun r hr ↦ (hbdry r hr).2]; ring
          | robin σ =>
            rw [bdryTerm_robin, nullPlusOn_def, nullMinusOn_def, (hbdry τb hτb_m).2]; ring
        rw [huR, hwR, href, hkern (by linarith : τb ≤ p.1.1)
          (fun s hs ↦ mem_compactStrip_plus_bdry p.2 hge hs)]
        have hwave := hw.nullPlus_along_minus (ξ := p.1.2 + p.1.1) (by linarith : τb ≤ p.1.1)
          hτb_m hp.1 (heq2 ▸ one_mem_rodInterval) (by rw [add_sub_cancel_right]; exact hp.2)
        rw [heq2, add_sub_cancel_right] at hwave
        change _ = nullPlusOn (Set.Icc τ₀ τ₁) u p.1; linarith
  have h2 (p : compactStrip τ₀ τ₁) : charOpRaw bc htriple hτ.le hsmall hK z 2 p = z 2 p := by
      have hp := mem_compactStrip_iff.mp p.2; rw [mkCharTuple_two]
      by_cases hle : p.1.1 - p.1.2 ≤ τ₀
      · rw [charOpRaw_apply_w_le bc htriple hτ.le hsmall hK z hle, mkCharTuple_zero,
          hkern hp.1.1 (fun s hs ↦ mem_compactStrip_minus_init p.2 hle hs),
          ← hw0 _ (mem_rodInterval_minus_init p.2 hle)]
        have hwave := hw.nullMinus_along_plus (η := p.1.2 - p.1.1) hp.1.1 ⟨le_rfl, hτ.le⟩ hp.1
          (mem_rodInterval_minus_init p.2 hle) (by rw [sub_add_cancel]; exact hp.2)
        rw [sub_add_cancel] at hwave; change _ = nullMinusOn (Set.Icc τ₀ τ₁) u p.1; linarith
      · have hge : τ₀ ≤ p.1.1 - p.1.2 := le_of_not_ge hle
        have hp1 := (mem_rodInterval_iff.mp hp.2).1
        rw [charOpRaw_apply_w_ge bc htriple hτ.le hsmall hK z hge,
          mkCharTuple_zero, mkCharTuple_one, mkCharTuple_two]
        let τb := p.1.1 - p.1.2
        have hτb_m : τb ∈ Set.Icc τ₀ τ₁ := ⟨hge, by linarith [hp.1.2]⟩
        have heq3 : p.1.2 - p.1.1 + τb = 0 := by dsimp [τb]; ring
        have huL : uLeft u₀ hτ.le vC wC p = u (τb, 0) := by
          rw [uLeft_eq_of_ge u₀ hτ.le vC wC hge]; exact htime hτb_m zero_mem_rodInterval
        have hvL : vLeft v₀ K hτ.le uC p = nullPlusOn (Set.Icc τ₀ τ₁) u (τb, 0) := by
          rw [vLeft_eq_of_ge v₀ K hτ.le hsmall uC hge,
            hkern hge (fun s hs ↦ mem_compactStrip_vLeft p.2 hge hsmall hs),
            ← hv0 _ (mem_rodInterval_vLeft p.2 hge hsmall)]
          have hwave := hw.nullPlus_along_minus (ξ := τb) hge ⟨le_rfl, hτ.le⟩ hτb_m
            (mem_rodInterval_vLeft p.2 hge hsmall) (by rw [sub_self]; exact zero_mem_rodInterval)
          rw [sub_self] at hwave; linarith
        have href : bdryTerm bc (u (τb, 0)) (nullPlusOn (Set.Icc τ₀ τ₁) u (τb, 0)) =
            nullMinusOn (Set.Icc τ₀ τ₁) u (τb, 0) := by
          cases bc with
          | dirichlet =>
            rw [bdryTerm_dirichlet, nullPlusOn_def, nullMinusOn_def,
              partialTauOn_boundary_zero hτ hτb_m fun r hr ↦ (hbdry r hr).1]; ring
          | robin σ =>
            rw [bdryTerm_robin, nullPlusOn_def, nullMinusOn_def, (hbdry τb hτb_m).1]; ring
        rw [huL, hvL, href, hkern (by linarith : τb ≤ p.1.1)
          (fun s hs ↦ mem_compactStrip_minus_bdry p.2 hge hs)]
        have hwave := hw.nullMinus_along_plus (η := p.1.2 - p.1.1) (by linarith : τb ≤ p.1.1)
          hτb_m hp.1 (heq3 ▸ zero_mem_rodInterval) (by rw [sub_add_cancel]; exact hp.2)
        rw [heq3, sub_add_cancel] at hwave; change _ = nullMinusOn (Set.Icc τ₀ τ₁) u p.1; linarith
  change charOpRaw bc htriple hτ.le hsmall hK z = z
  ext i p; fin_cases i <;> [exact h0 p; exact h1 p; exact h2 p]

/-- Any `C^1` characteristic wave solution on `compactStrip τ₀ τ₁` with Dirichlet or Robin
boundary conditions and initial data `(f, g)` matching `(u(τ₀, ·), u̇(τ₀, ·))` is a fixed point
of `charOp`. -/
theorem isFixedPt_of_characteristicWave (bc : BdryCondition) (f g : ℝ → ℝ) {K : ℝ × ℝ → ℝ}
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁)) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (compactStrip τ₀ τ₁))
    (hw : SatisfiesCharacteristicWaveOn (Set.Icc τ₀ τ₁) K u)
    (hbdry : match bc with
      | .dirichlet => ∀ τ ∈ Set.Icc τ₀ τ₁, u (τ, 0) = 0 ∧ u (τ, 1) = 0
      | .robin σ => ∀ τ ∈ Set.Icc τ₀ τ₁, partialLambda u (τ, 0) = σ * Real.sinh (u (τ, 0)) ∧
          partialLambda u (τ, 1) = -σ * Real.sinh (u (τ, 1)))
    (hinit : CompatibleInitData bc f g)
    (hinit_u : ∀ y ∈ rodInterval, u (τ₀, y) = f y)
    (hinit_ut : ∀ y ∈ rodInterval, partialTauOn (Set.Icc τ₀ τ₁) u (τ₀, y) = g y) :
    IsFixedPt (charOp bc f g hτ.le hsmall hK hinit)
      (mkCharTuple ⟨fun p ↦ u p.1, hu.continuousOn.domRestrict⟩
        ⟨fun p ↦ nullPlusOn (Set.Icc τ₀ τ₁) u p.1,
          (continuousOn_nullPlusOn_compactStrip hτ hu).domRestrict⟩
        ⟨fun p ↦ nullMinusOn (Set.Icc τ₀ τ₁) u p.1,
          (continuousOn_nullMinusOn_compactStrip hτ hu).domRestrict⟩) := by
  have hu_prod : ContDiffOn ℝ 1 u (Set.Icc τ₀ τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hdf : ∀ y ∈ rodInterval, derivWithin f rodInterval y = partialLambda u (τ₀, y) := fun y hy ↦
    ((hasDerivWithinAt_partialLambda hu_prod (p := (τ₀, y))
      ⟨⟨le_rfl, hτ.le⟩, hy⟩).congr (fun z hz ↦ (hinit_u z hz).symm)
      (hinit_u y hy).symm).derivWithin (uniqueDiffOn_rodInterval y hy)
  rw [charOp_def]
  exact isFixedPt_charOpRaw_of_characteristicWave bc hτ hsmall hK hu hw hbdry
    hinit.compatibleInitTriple hinit_u
    (fun y hy ↦ by rw [nullPlusOn_def, hinit_ut y hy, hdf y hy])
    (fun y hy ↦ by rw [nullMinusOn_def, hinit_ut y hy, hdf y hy])

end Papers.arxiv_2507_21227
