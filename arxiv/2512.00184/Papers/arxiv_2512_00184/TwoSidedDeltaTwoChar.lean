module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00184.TwoSidedDeltaTwo

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Radial Two-Sided $\Delta_2$ Examples and Derivative/Subgradient Characterizations

This module formalizes Examples 6.5–6.7 (Section 6) and Proposition 7.1 (Section 7) of Sergey G.
Bobkov and Friedrich Götze, *On Subgradients of Convex Functions and Orlicz Pseudo-Norms for
Vector-Valued Functions* (`arXiv:2512.00184v3`).

## Main declarations

- `Papers.arxiv_2512_00184.isRadialConvexCost_comp_norm`,
  `Papers.arxiv_2512_00184.youngRatio_comp_norm`,
  `Papers.arxiv_2512_00184.lowerYoungRatio_comp_norm`: radial Young functions $L(x) = V(\|x\|)$
  and reduction of $\Phi_L, \Psi_L$ to one-dimensional suprema/infima (lines 854–862).
- `Papers.arxiv_2512_00184.example_6_5`, `Papers.arxiv_2512_00184.example_6_6`,
  `Papers.arxiv_2512_00184.example_6_7`: Examples 6.5–6.7 (eqs. (6.8)–(6.9)).
- `Papers.arxiv_2512_00184.sSup_dirDeriv_div_eq_sSup_subdiff_ne_zero`,
  `Papers.arxiv_2512_00184.sSup_dirDeriv_div_le_rightDirDeriv_youngRatio`,
  `Papers.arxiv_2512_00184.prop_7_1_iff`,
  `Papers.arxiv_2512_00184.prop_7_1_subdiff_iff`,
  `Papers.arxiv_2512_00184.prop_7_1_differentiable_iff`,
  `Papers.arxiv_2512_00184.prop_7_1_legendre_iff`: Proposition 7.1 (eqs. (7.1)–(7.2) and
  lines 967–971).

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 6 (lines 854–928):
  - Radial Young functions (lines 854–862): `isRadialConvexCost_comp_norm`,
    `youngRatio_comp_norm`, `lowerYoungRatio_comp_norm`.
  - Example 6.5: `example_6_5`.
  - Example 6.6 (eq. (6.8)): `example_6_6`.
  - Example 6.7 (eq. (6.9)): `example_6_7`.
- `Orlicz-norms6-Revision2.tex`, Section 7 (lines 937–973):
  - Proposition 7.1 (eqs. (7.1)–(7.2), lines 967–971):
    `sSup_dirDeriv_div_eq_sSup_subdiff_ne_zero`,
    `sSup_dirDeriv_div_le_rightDirDeriv_youngRatio`, `prop_7_1_iff`,
    `prop_7_1_subdiff_iff`, `prop_7_1_differentiable_iff`,
    `prop_7_1_legendre_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_00184

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Radial Young Functions and Examples 6.5–6.7 -/

section RadialExamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_unit_vector [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']

private lemma young_mono_Ici {V : ℝ → ℝ} (hV_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) V)
    (hV_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ V r) (hV0 : V 0 = 0) :
    MonotoneOn V (Set.Ici (0 : ℝ)) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hb_pos : 0 < b := lt_of_le_of_lt ha hlt
    have hcomb : (1 - a / b) * (0 : ℝ) + (a / b) * b = a := by
      rw [mul_zero, zero_add, div_mul_cancel₀ a hb_pos.ne']
    have hconv := hV_conv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hb)
      (sub_nonneg.mpr ((div_le_one hb_pos).mpr hab)) (div_nonneg ha hb_pos.le)
      (sub_add_cancel 1 (a / b))
    rw [smul_eq_mul, smul_eq_mul, hcomb, hV0, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hconv
    exact hconv.trans (mul_le_of_le_one_left (hV_nonneg b hb) ((div_le_one hb_pos).mpr hab))

/-- If $V : [0, \infty) \to [0, \infty)$ is convex with $V(0) = 0$ and $V(r) > 0$ for $r > 0$,
then $L(x) = V(\|x\|)$ satisfies `IsRadialConvexCost L` (lines 854–859). -/
theorem isRadialConvexCost_comp_norm {V : ℝ → ℝ} (hV_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) V)
    (hV_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ V r) (hV0 : V 0 = 0)
    (hV_pos : ∀ r : ℝ, 0 < r → 0 < V r) :
    IsRadialConvexCost (fun x : E ↦ V ‖x‖) := by
  have hmono := young_mono_Ici hV_conv hV_nonneg hV0
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun x ↦ hV_nonneg ‖x‖ (norm_nonneg x), by simp [hV0],
    fun x hx ↦ hV_pos ‖x‖ (norm_pos_iff.mpr hx)⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 : V ‖a • x + b • y‖ ≤ V (a * ‖x‖ + b * ‖y‖) :=
    hmono (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (by positivity)) hnorm
  have h2 := hV_conv.2 (mem_Ici.mpr (norm_nonneg x)) (mem_Ici.mpr (norm_nonneg y)) ha hb hab
  simp only [smul_eq_mul] at h2 ⊢
  exact h1.trans h2

/-- Reduction of $\Phi_L(r)$ to $\Phi_V(r) = \sup_{s > 0} V(rs) / V(s)$ for $L(x) = V(\|x\|)$
(lines 860–862). -/
theorem youngRatio_comp_norm [Nontrivial E] (V : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    youngRatio (fun x : E ↦ V ‖x‖) r =
      sSup ((fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ)) := by
  simp only [youngRatio_def, hr, ↓reduceIte]
  congr 1
  ext y
  simp only [mem_image, mem_ofPred_eq, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨‖x‖, norm_pos_iff.mpr hx, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hr]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := exists_unit_vector (E := E)
    have hsu_ne : s • u ≠ 0 := smul_ne_zero hs.ne' (by intro h; simp [h] at hu)
    refine ⟨s • u, hsu_ne, ?_⟩
    have hnorm_su : ‖s • u‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, hu, mul_one]
    rw [hnorm_su, norm_smul, Real.norm_of_nonneg hr, hnorm_su]

/-- Reduction of $\Psi_L(r)$ to $\Psi_V(r) = \inf_{s > 0} V(rs) / V(s)$ for $L(x) = V(\|x\|)$. -/
theorem lowerYoungRatio_comp_norm [Nontrivial E] (V : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    lowerYoungRatio (fun x : E ↦ V ‖x‖) r =
      sInf ((fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ)) := by
  simp only [lowerYoungRatio_def, hr, ↓reduceIte]
  congr 1
  ext y
  simp only [mem_image, mem_ofPred_eq, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨‖x‖, norm_pos_iff.mpr hx, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hr]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := exists_unit_vector (E := E)
    have hsu_ne : s • u ≠ 0 := smul_ne_zero hs.ne' (by intro h; simp [h] at hu)
    refine ⟨s • u, hsu_ne, ?_⟩
    have hnorm_su : ‖s • u‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, hu, mul_one]
    rw [hnorm_su, norm_smul, Real.norm_of_nonneg hr, hnorm_su]

private lemma ex65_V_convexOn {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ p * max r 1) := by
  have heq : Set.EqOn (fun r : ℝ ↦ max (r ^ (p + 1)) (r ^ p))
      (fun r : ℝ ↦ r ^ p * max r 1) (Set.Ici (0 : ℝ)) := by
    intro r (hr : 0 ≤ r)
    dsimp only
    rcases le_total r 1 with hr1 | hr1
    · rw [max_eq_right hr1, mul_one, max_eq_right]
      exact Real.rpow_le_rpow_of_exponent_ge' hr hr1 (by linarith) (by linarith)
    · rw [max_eq_left hr1, max_eq_left]
      · rw [Real.rpow_add_one (zero_lt_one.trans_le hr1).ne']
      · exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  exact ((convexOn_rpow (by linarith)).sup (convexOn_rpow hp)).congr heq

private lemma ex65_V_submul {p : ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (r * s) ^ p * max (r * s) 1 ≤ (r ^ p * max r 1) * (s ^ p * max s 1) := by
  have hmax : max (r * s) 1 ≤ max r 1 * max s 1 := by
    refine max_le ?_ ?_
    · exact mul_le_mul (le_max_left r 1) (le_max_left s 1) hs (by positivity)
    · exact one_le_mul_of_one_le_of_one_le (le_max_right r 1) (le_max_right s 1)
  calc (r * s) ^ p * max (r * s) 1
      = (r ^ p * s ^ p) * max (r * s) 1 := by rw [Real.mul_rpow hr hs]
    _ ≤ (r ^ p * s ^ p) * (max r 1 * max s 1) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = (r ^ p * max r 1) * (s ^ p * max s 1) := by ring

/-- **Example 6.5** (lines 866–880): for $p \ge 1$ and $V(r) = r^p \max(r, 1)$, $V$ is convex
and sub-multiplicative on $[0, \infty)$; for $L(x) = V(\|x\|)$, $\Phi_L(r) = V(r)$ ($r \ge 0$),
$p_- = p$, $p_+ = p + 1$, and $\Psi_L(r) = r^p \min(r, 1)$ ($r \ge 0$) is not convex on
$[0, \infty)$. -/
theorem example_6_5 [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) :
    let V : ℝ → ℝ := fun r ↦ r ^ p * max r 1
    let L : E → ℝ := fun x ↦ V ‖x‖
    ConvexOn ℝ (Set.Ici (0 : ℝ)) V ∧
      (∀ r s : ℝ, 0 ≤ r → 0 ≤ s → V (r * s) ≤ V r * V s) ∧
      IsRadialConvexCost L ∧
      HasTwoSidedDelta2 L ∧
      (∀ r : ℝ, 0 ≤ r → youngRatio L r = V r) ∧
      leftDirDeriv (youngRatio L) 1 1 = p ∧
      dirDeriv (youngRatio L) 1 1 = p + 1 ∧
      (∀ r : ℝ, 0 ≤ r → lowerYoungRatio L r = r ^ p * min r 1) ∧
      ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) (lowerYoungRatio L) := by
  intro V L
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hV_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) V := ex65_V_convexOn hp
  have hV_sub : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → V (r * s) ≤ V r * V s := fun r s ↦ @ex65_V_submul p r s
  have hV_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ V r := fun r hr ↦ by dsimp [V]; positivity
  have hV0 : V 0 = 0 := by simp [V, Real.zero_rpow hp_pos.ne']
  have hV_pos : ∀ r : ℝ, 0 < r → 0 < V r := fun r hr ↦ by dsimp [V]; positivity
  have hL_cost : IsRadialConvexCost L :=
    isRadialConvexCost_comp_norm hV_conv hV_nonneg hV0 hV_pos
  have hΦ_eq : ∀ r : ℝ, 0 ≤ r → youngRatio L r = V r := by
    intro r hr
    rw [youngRatio_comp_norm V hr]
    apply le_antisymm
    · refine csSup_le ⟨V (r * 1) / V 1, ⟨1, zero_lt_one, rfl⟩⟩ ?_
      rintro _ ⟨s, hs : 0 < s, rfl⟩
      dsimp only
      rw [div_le_iff₀ (hV_pos s hs)]
      exact hV_sub r s hr hs.le
    · have hmem : V (r * 1) / V 1 ∈ (fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ) :=
        ⟨1, zero_lt_one, rfl⟩
      have hV1 : V 1 = 1 := by simp [V]
      have hbdd : BddAbove ((fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ)) := by
        refine ⟨V r, ?_⟩
        rintro _ ⟨s, hs : 0 < s, rfl⟩
        rw [div_le_iff₀ (hV_pos s hs)]
        exact hV_sub r s hr hs.le
      calc V r = V (r * 1) / V 1 := by rw [mul_one, hV1, div_one]
        _ ≤ sSup ((fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ)) := le_csSup hbdd hmem
  have hΔ : HasTwoSidedDelta2 L := by
    refine ⟨V 2, hV_pos 2 zero_lt_two, fun x ↦ ?_⟩
    dsimp [L]
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact hV_sub 2 ‖x‖ zero_le_two (norm_nonneg x)
  have hleft : leftDirDeriv (youngRatio L) 1 1 = p := by
    rw [leftDirDeriv_def, TauCeti.leftDirDeriv_def]
    simp only [smul_eq_mul, mul_one]
    have hΦ1 : youngRatio L 1 = 1 := youngRatio_one hL_cost
    have hub : ∀ y ∈ (fun t : ℝ ↦ (youngRatio L 1 - youngRatio L (1 - t)) / t) ''
        Ioi (0 : ℝ), y ≤ p := by
      rintro _ ⟨t, ht : 0 < t, rfl⟩
      dsimp only
      rw [hΦ1]
      by_cases ht1 : 1 ≤ t
      · have h0 : youngRatio L (1 - t) = 0 := by
          rcases (sub_nonpos.mpr ht1).eq_or_lt with h_eq | h_lt
          · rw [h_eq]; exact youngRatio_zero hL_cost
          · simp [youngRatio_def, not_le.mpr h_lt]
        rw [h0, sub_zero, div_le_iff₀ ht]
        calc (1 : ℝ) ≤ t := ht1
          _ = 1 * t := (one_mul t).symm
          _ ≤ p * t := mul_le_mul_of_nonneg_right hp ht.le
      · push Not at ht1
        have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
        have h1t_le1 : 1 - t ≤ 1 := by linarith
        rw [hΦ_eq (1 - t) h1t_nonneg]
        dsimp [V]
        rw [max_eq_right h1t_le1, mul_one]
        have hconv_rpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ p) := convexOn_rpow hp
        have hder : HasDerivAt (fun u : ℝ ↦ u ^ p) p 1 := by
          simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
        have hline : HasLineDerivAt ℝ (fun u : ℝ ↦ u ^ p) p 1 1 := by
          simpa using (hder.hasFDerivAt.hasLineDerivAt 1)
        have hdir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
          (S := Set.Ici (0 : ℝ)) hconv_rpow (by rw [interior_Ici]; exact zero_lt_one) hline
        have hsec := TauCeti.secant_le_leftDirDerivOn hconv_rpow (x := (1 : ℝ)) (u := (1 : ℝ))
          ⟨1, zero_lt_one, by norm_num⟩ ht
          (by rw [smul_eq_mul, mul_one]; exact mem_Ici.mpr h1t_nonneg)
        simpa [smul_eq_mul, mul_one, hdir.1] using hsec
    have hbdd : BddAbove ((fun t : ℝ ↦ (youngRatio L 1 - youngRatio L (1 - t)) / t) ''
        Ioi (0 : ℝ)) := ⟨p, hub⟩
    apply le_antisymm
    · refine csSup_le ?_ hub
      exact ⟨(youngRatio L 1 - youngRatio L (1 - 1)) / 1, ⟨1, zero_lt_one, rfl⟩⟩
    · have hder : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (-p) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
        have h2 : HasDerivAt (fun u : ℝ ↦ u ^ p) p (1 - 0) := by
          simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
        simpa [Function.comp_def] using h2.comp 0 h1
      have hsl := hasDerivAt_iff_tendsto_slope.mp hder
      have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
      have htend : Tendsto (fun t : ℝ ↦ (youngRatio L 1 - youngRatio L (1 - t)) / t)
          (𝓝[>] 0) (𝓝 p) := by
        have hneg : Tendsto (fun t : ℝ ↦ -slope (fun s : ℝ ↦ (1 - s) ^ p) 0 t) (𝓝[>] 0) (𝓝 p) := by
          simpa using (hsl.mono_left hle_nhds).neg
        refine hneg.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
        rw [hΦ1, hΦ_eq (1 - t) (sub_nonneg.mpr ht1.le)]
        dsimp [V, slope]
        rw [max_eq_right (by linarith : 1 - t ≤ 1), mul_one]
        simp only [sub_zero, Real.one_rpow, div_eq_inv_mul]
        field_simp [ht0.ne']
        ring
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact le_csSup hbdd ⟨t, ht, rfl⟩
  have hright : dirDeriv (youngRatio L) 1 1 = p + 1 := by
    rw [dirDeriv_def, TauCeti.rightDirDeriv_def]
    simp only [smul_eq_mul, mul_one]
    have hΦ1 : youngRatio L 1 = 1 := youngRatio_one hL_cost
    have hlb : ∀ y ∈ (fun t : ℝ ↦ (youngRatio L (1 + t) - youngRatio L 1) / t) ''
        Ioi (0 : ℝ), p + 1 ≤ y := by
      rintro _ ⟨t, ht : 0 < t, rfl⟩
      dsimp only
      rw [hΦ1, hΦ_eq (1 + t) (by linarith)]
      dsimp [V]
      rw [max_eq_left (by linarith : 1 ≤ 1 + t), ← Real.rpow_add_one (by linarith : 1 + t ≠ 0)]
      have hconv_rpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ (p + 1)) :=
        convexOn_rpow (by linarith)
      have hder : HasDerivAt (fun u : ℝ ↦ u ^ (p + 1)) (p + 1) 1 := by
        simpa using Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
      have hline : HasLineDerivAt ℝ (fun u : ℝ ↦ u ^ (p + 1)) (p + 1) 1 1 := by
        simpa using (hder.hasFDerivAt.hasLineDerivAt 1)
      have hdir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
        (S := Set.Ici (0 : ℝ)) hconv_rpow (by rw [interior_Ici]; exact zero_lt_one) hline
      have hsec := TauCeti.rightDirDerivOn_le_secant hconv_rpow (x := (1 : ℝ)) (u := (1 : ℝ))
        ⟨1, zero_lt_one, by norm_num⟩ ht
        (by rw [smul_eq_mul, mul_one]; exact mem_Ici.mpr (by linarith))
      simpa [smul_eq_mul, mul_one, hdir.2] using hsec
    have hbdd : BddBelow ((fun t : ℝ ↦ (youngRatio L (1 + t) - youngRatio L 1) / t) ''
        Ioi (0 : ℝ)) := ⟨p + 1, hlb⟩
    apply le_antisymm
    · have hder : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (p + 1)) (p + 1) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (p + 1)) (p + 1) (1 + 0) := by
          simpa using Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
        simpa [Function.comp_def] using h2.comp 0 h1
      have hsl := hasDerivAt_iff_tendsto_slope.mp hder
      have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
      have htend : Tendsto (fun t : ℝ ↦ (youngRatio L (1 + t) - youngRatio L 1) / t)
          (𝓝[>] 0) (𝓝 (p + 1)) := by
        refine (hsl.mono_left hle_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [hΦ1, hΦ_eq (1 + t) (by linarith)]
        dsimp [V, slope]
        rw [max_eq_left (by linarith : 1 ≤ 1 + t), ← Real.rpow_add_one (by linarith : 1 + t ≠ 0)]
        simp only [add_zero, sub_zero, Real.one_rpow, div_eq_inv_mul]
      refine ge_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact csInf_le hbdd ⟨t, ht, rfl⟩
    · refine le_csInf ?_ hlb
      exact ⟨(youngRatio L (1 + 1) - youngRatio L 1) / 1, ⟨1, zero_lt_one, rfl⟩⟩
  have hΨ_eq : ∀ r : ℝ, 0 ≤ r → lowerYoungRatio L r = r ^ p * min r 1 := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp [lowerYoungRatio_zero hL_cost, Real.zero_rpow hp_pos.ne']
    · rw [lowerYoungRatio_eq_inv_youngRatio hL_cost hΔ hr_pos,
        hΦ_eq r⁻¹ (inv_nonneg.mpr hr_pos.le)]
      dsimp [V]
      rw [mul_inv, Real.inv_rpow hr_pos.le, inv_inv]
      congr 1
      rcases le_total r 1 with hr1 | hr1
      · have hinv_ge : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr1
        rw [max_eq_left hinv_ge, inv_inv, min_eq_left hr1]
      · have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
        rw [max_eq_right hinv_le, inv_one, min_eq_right hr1]
  have hnot_conv : ¬ ConvexOn ℝ (Set.Ici (0 : ℝ)) (lowerYoungRatio L) := by
    intro hconv
    have hle := TauCeti.leftDirDerivOn_le_rightDirDerivOn hconv (x := (1 : ℝ)) (u := (1 : ℝ))
      ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1, zero_lt_one, by norm_num⟩
    have hright_Ψ : TauCeti.rightDirDerivOn (lowerYoungRatio L) (Set.Ici (0 : ℝ)) 1 1 = p := by
      have h1 : TauCeti.rightDirDerivOn (lowerYoungRatio L) (Set.Ici (0 : ℝ)) 1 1 =
          dirDeriv (lowerYoungRatio L) 1 1 := by
        rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ, TauCeti.rightDirDerivOn_def,
          TauCeti.rightDirDerivOn_def]
        congr 1; ext y
        simp only [mem_image, mem_ofPred_eq, mem_univ, and_true, mem_Ici, smul_eq_mul, mul_one]
        exact ⟨fun ⟨t, ⟨ht, _⟩, hy⟩ ↦ ⟨t, ht, hy⟩, fun ⟨t, ht, hy⟩ ↦ ⟨t, ⟨ht, by linarith⟩, hy⟩⟩
      rw [h1, rightDirDeriv_lowerYoungRatio_eq hL_cost hΔ, hleft]
    have hbdd : BddAbove ((fun t : ℝ ↦ (lowerYoungRatio L (1 : ℝ) -
        lowerYoungRatio L ((1 : ℝ) - t • (1 : ℝ))) / t) ''
        {t : ℝ | 0 < t ∧ (1 : ℝ) - t • (1 : ℝ) ∈ Set.Ici (0 : ℝ)}) :=
      TauCeti.bddAbove_backward_secants hconv ⟨1, zero_lt_one, by norm_num⟩
    have hder : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (p + 1)) (-(p + 1)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (p + 1)) (p + 1) (1 - 0) := by
        simpa using Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
      simpa [Function.comp_def] using h2.comp 0 h1
    have hsl := hasDerivAt_iff_tendsto_slope.mp hder
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
    have htend : Tendsto (fun t : ℝ ↦ (lowerYoungRatio L (1 : ℝ) -
        lowerYoungRatio L ((1 : ℝ) - t • (1 : ℝ))) / t) (𝓝[>] 0) (𝓝 (p + 1)) := by
      have hneg : Tendsto (fun t : ℝ ↦ -slope (fun s : ℝ ↦ (1 - s) ^ (p + 1)) 0 t)
          (𝓝[>] 0) (𝓝 (p + 1)) := by
        simpa using (hsl.mono_left hle_nhds).neg
      refine hneg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      rw [lowerYoungRatio_one hL_cost, hΨ_eq (1 - t • (1 : ℝ)) (by simp; linarith)]
      simp only [smul_eq_mul, mul_one, min_eq_left (by linarith : 1 - t ≤ 1),
        Real.rpow_add_one (sub_ne_zero.mpr (by linarith : (1 : ℝ) ≠ t)), slope, vsub_eq_sub,
        sub_zero, Real.one_rpow, div_eq_inv_mul]
      field_simp [ht0.ne']
      ring
    have hleft_ge : p + 1 ≤ TauCeti.leftDirDerivOn (lowerYoungRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      rw [TauCeti.leftDirDerivOn_def]
      exact le_csSup hbdd ⟨t, ⟨ht0, by simp; linarith⟩, rfl⟩
    linarith
  exact ⟨hV_conv, hV_sub, hL_cost, hΔ, hΦ_eq, hleft, hright, hΨ_eq, hnot_conv⟩

private lemma convexOn_rpow_mul_log_add {p c : ℝ} (hp : 1 ≤ p) (hc : 1 ≤ c) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ p * Real.log (c + r)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set V : ℝ → ℝ := fun r ↦ r ^ p * Real.log (c + r)
  set V' : ℝ → ℝ := fun r ↦
    p * r ^ (p - 1) * Real.log (c + r) + r ^ (p - 1) * (r / (c + r))
  have hderiv : ∀ r : ℝ, 0 < r → HasDerivAt V (V' r) r := by
    intro r hr
    have hcr : 0 < c + r := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (c + x)) ((c + r)⁻¹) r := by
      have ha : HasDerivAt (fun x : ℝ ↦ c + x) 1 r := (hasDerivAt_id r).const_add c
      simpa [Function.comp_def] using (Real.hasDerivAt_log hcr.ne').comp r ha
    have hmul := h1.mul h2
    have hval : p * r ^ (p - 1) * Real.log (c + r) + r ^ p * (c + r)⁻¹ = V' r := by
      dsimp [V']
      congr 1
      have hrp : r ^ p = r ^ (p - 1) * r := by
        simpa [sub_add_cancel] using Real.rpow_add_one hr.ne' (p - 1)
      rw [hrp, mul_assoc, div_eq_mul_inv]
    rwa [hval] at hmul
  have hmono : MonotoneOn V' (Ioi (0 : ℝ)) := by
    have hm1 : MonotoneOn (fun r : ℝ ↦ p * r ^ (p - 1)) (Ioi (0 : ℝ)) := by
      intro a (ha : 0 < a) b (hb : 0 < b) hab
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha.le hab (sub_nonneg.mpr hp)) hp_pos.le
    have hm2 : MonotoneOn (fun r : ℝ ↦ Real.log (c + r)) (Ioi (0 : ℝ)) := by
      intro a (ha : 0 < a) b (hb : 0 < b) hab
      exact Real.log_le_log (by linarith) (by linarith)
    have hm3 : MonotoneOn (fun r : ℝ ↦ r ^ (p - 1)) (Ioi (0 : ℝ)) :=
      (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (sub_nonneg.mpr hp)).mono Ioi_subset_Ici_self
    have hm4 : MonotoneOn (fun r : ℝ ↦ r / (c + r)) (Ioi (0 : ℝ)) := by
      intro a (ha : 0 < a) b (hb : 0 < b) hab
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h12 : MonotoneOn (fun r : ℝ ↦ p * r ^ (p - 1) * Real.log (c + r)) (Ioi (0 : ℝ)) :=
      hm1.mul hm2 (fun r (hr : 0 < r) ↦ by positivity)
        (fun r (hr : 0 < r) ↦ Real.log_nonneg (by linarith))
    have h34 : MonotoneOn (fun r : ℝ ↦ r ^ (p - 1) * (r / (c + r))) (Ioi (0 : ℝ)) :=
      hm3.mul hm4 (fun r (hr : 0 < r) ↦ by positivity) (fun r (hr : 0 < r) ↦ by positivity)
    exact h12.add h34
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) ?_ ?_ ?_
  · refine (Real.continuous_rpow_const hp_pos.le).continuousOn.mul
      (ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun r hr ↦ ?_)
    rw [mem_Ici] at hr
    dsimp
    linarith
  · intro r hr
    rw [interior_Ici, mem_Ioi] at hr
    exact (hderiv r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    refine hmono.congr fun r (hr : 0 < r) ↦ ?_
    exact (hderiv r hr).deriv.symm

/-- **Example 6.6** (lines 884–910, eq. (6.8)): for $p \ge 1$, $V(r) = r^p \log(1 + r)$, and
$L(x) = V(\|x\|)$, we have $\Phi_L(r) = r^p \max(r, 1)$ for all $r \ge 0$. -/
theorem example_6_6 [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) :
    let V : ℝ → ℝ := fun r ↦ r ^ p * Real.log (1 + r)
    let L : E → ℝ := fun x ↦ V ‖x‖
    IsRadialConvexCost L ∧ HasTwoSidedDelta2 L ∧
      ∀ r : ℝ, 0 ≤ r → youngRatio L r = r ^ p * max r 1 := by
  intro V L
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hV_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) V := convexOn_rpow_mul_log_add hp le_rfl
  have hV_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ V r := fun r hr ↦
    mul_nonneg (Real.rpow_nonneg hr p) (Real.log_nonneg (by linarith))
  have hV0 : V 0 = 0 := by simp [V, Real.zero_rpow hp_pos.ne']
  have hV_pos : ∀ r : ℝ, 0 < r → 0 < V r := fun r hr ↦
    mul_pos (Real.rpow_pos_of_pos hr p) (Real.log_pos (by linarith))
  have hL_cost : IsRadialConvexCost L :=
    isRadialConvexCost_comp_norm hV_conv hV_nonneg hV0 hV_pos
  have hΦ : ∀ r : ℝ, 0 ≤ r → youngRatio L r = r ^ p * max r 1 := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp [youngRatio_zero hL_cost, Real.zero_rpow hp_pos.ne']
    · rw [youngRatio_comp_norm V hr]
      have hrew : ((fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ)) =
          ((fun s : ℝ ↦ r ^ p * (Real.log (1 + r * s) / Real.log (1 + s))) '' Ioi (0 : ℝ)) := by
        ext y
        simp only [mem_image, mem_Ioi]
        refine ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, ?_⟩⟩
        · dsimp [V] at hy
          rw [Real.mul_rpow hr_pos.le hs.le] at hy
          have hsp : s ^ p ≠ 0 := (Real.rpow_pos_of_pos hs p).ne'
          calc r ^ p * (Real.log (1 + r * s) / Real.log (1 + s))
              = (r ^ p * s ^ p * Real.log (1 + r * s)) / (s ^ p * Real.log (1 + s)) := by
                field_simp [hsp]
            _ = y := hy
        · dsimp [V]
          rw [Real.mul_rpow hr_pos.le hs.le]
          have hsp : s ^ p ≠ 0 := (Real.rpow_pos_of_pos hs p).ne'
          calc (r ^ p * s ^ p * Real.log (1 + r * s)) / (s ^ p * Real.log (1 + s))
              = r ^ p * (Real.log (1 + r * s) / Real.log (1 + s)) := by field_simp [hsp]
            _ = y := hy
      rw [hrew]
      rcases le_total 1 r with hr1 | hr1
      · rw [max_eq_left hr1]
        have hub : ∀ y ∈ ((fun s : ℝ ↦ r ^ p * (Real.log (1 + r * s) / Real.log (1 + s))) ''
            Ioi (0 : ℝ)), y ≤ r ^ p * r := by
          rintro _ ⟨s, hs : 0 < s, rfl⟩
          dsimp only
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le p)
          rw [div_le_iff₀ (Real.log_pos (by linarith))]
          let U : ℝ → ℝ := fun t ↦ Real.log (1 + r * t) - r * Real.log (1 + t)
          have hU_deriv : ∀ t : ℝ, 0 < t →
              HasDerivAt U (r / (1 + r * t) - r / (1 + t)) t := by
            intro t ht
            have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + r * x)) (r / (1 + r * t)) t := by
              have ha : HasDerivAt (fun x : ℝ ↦ 1 + r * x) r t := by
                simpa using ((hasDerivAt_id t).const_mul r).const_add 1
              simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
                (Real.hasDerivAt_log (by positivity)).comp t ha
            have h2 : HasDerivAt (fun x : ℝ ↦ r * Real.log (1 + x)) (r / (1 + t)) t := by
              have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
              simpa [Function.comp_def, div_eq_mul_inv] using
                ((Real.hasDerivAt_log (by linarith)).comp t ha).const_mul r
            exact h1.sub h2
          have hU_anti : AntitoneOn U (Set.Ici (0 : ℝ)) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
            · refine (ContinuousOn.log ?_ fun t ht ↦ ?_).sub
                (continuousOn_const.mul (ContinuousOn.log ?_ fun t ht ↦ ?_))
              · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
              · rw [mem_Ici] at ht; dsimp; positivity
              · exact (continuous_const.add continuous_id).continuousOn
              · rw [mem_Ici] at ht; dsimp; linarith
            · intro t ht
              rw [interior_Ici, mem_Ioi] at ht
              exact (hU_deriv t ht).differentiableAt.differentiableWithinAt
            · intro t ht
              rw [interior_Ici, mem_Ioi] at ht
              rw [(hU_deriv t ht).deriv]
              have hdiff : r / (1 + r * t) - r / (1 + t) =
                  r * (1 - r) * t / ((1 + r * t) * (1 + t)) := by
                field_simp [show (1 + r * t) ≠ 0 by positivity, show (1 + t) ≠ 0 by linarith]
                ring
              rw [hdiff]
              exact div_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonneg_of_nonpos hr_pos.le (by linarith)) ht.le)
                (by positivity)
          have hle0 := hU_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs.le
          dsimp [U] at hle0
          simp only [mul_zero, add_zero, Real.log_one, sub_self] at hle0
          linarith
        have hbdd : BddAbove ((fun s : ℝ ↦ r ^ p * (Real.log (1 + r * s) / Real.log (1 + s))) ''
            Ioi (0 : ℝ)) := ⟨r ^ p * r, hub⟩
        apply le_antisymm
        · refine csSup_le ?_ hub
          exact ⟨r ^ p * (Real.log (1 + r * 1) / Real.log (1 + 1)), ⟨1, zero_lt_one, rfl⟩⟩
        · have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + r * s)) r 0 := by
            have ha : HasDerivAt (fun s : ℝ ↦ 1 + r * s) r 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_add 1
            simpa [Function.comp_def] using
              (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + r * 0 ≠ 0)).comp 0 ha
          have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) 1 0 := by
            have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
            simpa [Function.comp_def] using
              (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp 0 ha
          have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
          have ht1 : Tendsto (fun s : ℝ ↦ Real.log (1 + r * s) / s) (𝓝[>] 0) (𝓝 r) := by
            refine ((hasDerivAt_iff_tendsto_slope.mp hd1).mono_left hle_nhds).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s _
            simp [slope, div_eq_inv_mul]
          have ht2 : Tendsto (fun s : ℝ ↦ Real.log (1 + s) / s) (𝓝[>] 0) (𝓝 1) := by
            refine ((hasDerivAt_iff_tendsto_slope.mp hd2).mono_left hle_nhds).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s _
            simp [slope, div_eq_inv_mul]
          have htend : Tendsto (fun s : ℝ ↦ r ^ p * (Real.log (1 + r * s) / Real.log (1 + s)))
              (𝓝[>] 0) (𝓝 (r ^ p * r)) := by
            have hq := (ht1.div ht2 one_ne_zero).const_mul (r ^ p)
            rw [div_one] at hq
            refine hq.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
            simp only [Pi.div_apply]
            rw [div_div_div_cancel_right₀ hs.ne']
          refine le_of_tendsto htend ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact le_csSup hbdd ⟨s, hs, rfl⟩
      · rw [max_eq_right hr1]
        have hub : ∀ y ∈ ((fun s : ℝ ↦ r ^ p * (Real.log (1 + r * s) / Real.log (1 + s))) ''
            Ioi (0 : ℝ)), y ≤ r ^ p * 1 := by
          rintro _ ⟨s, hs : 0 < s, rfl⟩
          dsimp only
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le p)
          rw [div_le_one (Real.log_pos (by linarith))]
          exact Real.log_le_log (by positivity) (by nlinarith)
        have hbdd : BddAbove ((fun s : ℝ ↦ r ^ p * (Real.log (1 + r * s) / Real.log (1 + s))) ''
            Ioi (0 : ℝ)) := ⟨r ^ p * 1, hub⟩
        apply le_antisymm
        · refine csSup_le ?_ hub
          exact ⟨r ^ p * (Real.log (1 + r * 1) / Real.log (1 + 1)), ⟨1, zero_lt_one, rfl⟩⟩
        · have hlim_inv : Tendsto (fun s : ℝ ↦ s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
          have hnum_term : Tendsto (fun s : ℝ ↦ Real.log (s⁻¹ + r) / Real.log s) atTop (𝓝 0) := by
            have hc : Tendsto (fun s : ℝ ↦ Real.log (s⁻¹ + r)) atTop (𝓝 (Real.log (0 + r))) :=
              (Real.continuousAt_log (by linarith)).tendsto.comp (hlim_inv.add tendsto_const_nhds)
            exact hc.div_atTop Real.tendsto_log_atTop
          have hden_term : Tendsto (fun s : ℝ ↦ Real.log (s⁻¹ + 1) / Real.log s) atTop (𝓝 0) := by
            have hc : Tendsto (fun s : ℝ ↦ Real.log (s⁻¹ + 1)) atTop (𝓝 (Real.log (0 + 1))) :=
              (Real.continuousAt_log (by norm_num)).tendsto.comp (hlim_inv.add tendsto_const_nhds)
            exact hc.div_atTop Real.tendsto_log_atTop
          have htend : Tendsto (fun s : ℝ ↦ r ^ p * (Real.log (1 + r * s) / Real.log (1 + s)))
              atTop (𝓝 (r ^ p * 1)) := by
            have hq := (((tendsto_const_nhds (x := (1 : ℝ))).add hnum_term).div
              ((tendsto_const_nhds (x := (1 : ℝ))).add hden_term)
                (by norm_num : (1 : ℝ) + 0 ≠ 0)).const_mul (r ^ p)
            norm_num at hq
            rw [mul_one]
            refine hq.congr' ?_
            filter_upwards [eventually_gt_atTop (1 : ℝ)] with s (hs : 1 < s)
            have hs_pos : 0 < s := zero_lt_one.trans hs
            have hlogs_ne : Real.log s ≠ 0 := (Real.log_pos hs).ne'
            have h1 : 1 + r * s = s * (s⁻¹ + r) := by field_simp [hs_pos.ne']
            have h2 : 1 + s = s * (s⁻¹ + 1) := by field_simp [hs_pos.ne']
            rw [h1, h2, Real.log_mul hs_pos.ne' (by positivity),
              Real.log_mul hs_pos.ne' (by positivity)]
            field_simp [hlogs_ne]
          refine le_of_tendsto htend ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with s (hs : 0 < s)
          exact le_csSup hbdd ⟨s, hs, rfl⟩
  have hΔ : HasTwoSidedDelta2 L := by
    refine ⟨(2 : ℝ) ^ p * 2, by positivity, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hL_cost.2.2.1]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp [L, V]
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, Real.mul_rpow zero_le_two hxn.le]
      have hlog2 : Real.log (1 + 2 * ‖x‖) ≤ 2 * Real.log (1 + ‖x‖) := by
        have hsq : 1 + 2 * ‖x‖ ≤ (1 + ‖x‖) ^ (2 : ℕ) := by nlinarith
        calc Real.log (1 + 2 * ‖x‖) ≤ Real.log ((1 + ‖x‖) ^ (2 : ℕ)) :=
              Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log (1 + ‖x‖) := by simp [Real.log_pow]
      calc (2 : ℝ) ^ p * ‖x‖ ^ p * Real.log (1 + 2 * ‖x‖)
          ≤ (2 : ℝ) ^ p * ‖x‖ ^ p * (2 * Real.log (1 + ‖x‖)) :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = (2 : ℝ) ^ p * 2 * (‖x‖ ^ p * Real.log (1 + ‖x‖)) := by ring
  exact ⟨hL_cost, hΔ, hΦ⟩

/-- **Example 6.7** (lines 913–927, eq. (6.9)): for $p \ge 1$, $V(r) = r^p \log(2 + r)$, and
$L(x) = V(\|x\|)$, we have $(\log 3)^{-1} V(r) \le \Phi_L(r) \le (1 + (\log 2)^{-1}) V(r)$ for
all $r \ge 0$. -/
theorem example_6_7 [Nontrivial E] {p : ℝ} (hp : 1 ≤ p) :
    let V : ℝ → ℝ := fun r ↦ r ^ p * Real.log (2 + r)
    let L : E → ℝ := fun x ↦ V ‖x‖
    IsRadialConvexCost L ∧ HasTwoSidedDelta2 L ∧
      ∀ r : ℝ, 0 ≤ r →
        (Real.log 3)⁻¹ * V r ≤ youngRatio L r ∧
          youngRatio L r ≤ (1 + (Real.log 2)⁻¹) * V r := by
  intro V L
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hV_conv : ConvexOn ℝ (Set.Ici (0 : ℝ)) V := convexOn_rpow_mul_log_add hp one_le_two
  have hV_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ V r := fun r hr ↦
    mul_nonneg (Real.rpow_nonneg hr p) (Real.log_nonneg (by linarith))
  have hV0 : V 0 = 0 := by simp [V, Real.zero_rpow hp_pos.ne']
  have hV_pos : ∀ r : ℝ, 0 < r → 0 < V r := fun r hr ↦
    mul_pos (Real.rpow_pos_of_pos hr p) (Real.log_pos (by linarith))
  have hL_cost : IsRadialConvexCost L :=
    isRadialConvexCost_comp_norm hV_conv hV_nonneg hV0 hV_pos
  have hΔ : HasTwoSidedDelta2 L := by
    refine ⟨(2 : ℝ) ^ p * 2, by positivity, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hL_cost.2.2.1]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp [L, V]
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, Real.mul_rpow zero_le_two hxn.le]
      have hlog2 : Real.log (2 + 2 * ‖x‖) ≤ 2 * Real.log (2 + ‖x‖) := by
        have hsq : 2 + 2 * ‖x‖ ≤ (2 + ‖x‖) ^ (2 : ℕ) := by nlinarith
        calc Real.log (2 + 2 * ‖x‖) ≤ Real.log ((2 + ‖x‖) ^ (2 : ℕ)) :=
              Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log (2 + ‖x‖) := by simp [Real.log_pow]
      calc (2 : ℝ) ^ p * ‖x‖ ^ p * Real.log (2 + 2 * ‖x‖)
          ≤ (2 : ℝ) ^ p * ‖x‖ ^ p * (2 * Real.log (2 + ‖x‖)) :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = (2 : ℝ) ^ p * 2 * (‖x‖ ^ p * Real.log (2 + ‖x‖)) := by ring
  have hbounds : ∀ r : ℝ, 0 ≤ r →
      (Real.log 3)⁻¹ * V r ≤ youngRatio L r ∧
        youngRatio L r ≤ (1 + (Real.log 2)⁻¹) * V r := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp [youngRatio_zero hL_cost, hV0]
    · rw [youngRatio_comp_norm V hr]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hub : ∀ y ∈ ((fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ)),
          y ≤ (1 + (Real.log 2)⁻¹) * V r := by
        rintro _ ⟨s, hs : 0 < s, rfl⟩
        dsimp [V]
        rw [Real.mul_rpow hr_pos.le hs.le]
        have hsp_pos : 0 < s ^ p := Real.rpow_pos_of_pos hs p
        have hlogs_ge : Real.log 2 ≤ Real.log (2 + s) := Real.log_le_log zero_lt_two (by linarith)
        have hlogs_pos : 0 < Real.log (2 + s) := hlog2_pos.trans_le hlogs_ge
        have hquot : Real.log (2 + r * s) / Real.log (2 + s) ≤
            (1 + (Real.log 2)⁻¹) * Real.log (2 + r) := by
          rcases le_total r 1 with hr1 | hr1
          · have hle1 : Real.log (2 + r * s) / Real.log (2 + s) ≤ 1 := by
              rw [div_le_one hlogs_pos]
              exact Real.log_le_log (by positivity) (by nlinarith)
            have h1_le : 1 ≤ (1 + (Real.log 2)⁻¹) * Real.log 2 := by
              rw [add_mul, one_mul, inv_mul_cancel₀ hlog2_pos.ne']
              linarith
            have hlog2_le : Real.log 2 ≤ Real.log (2 + r) :=
              Real.log_le_log zero_lt_two (by linarith)
            exact hle1.trans (h1_le.trans (mul_le_mul_of_nonneg_left hlog2_le (by positivity)))
          · have hprod_le : 2 + r * s ≤ (2 + r) * (2 + s) := by nlinarith
            have hlog_sub : Real.log (2 + r * s) ≤ Real.log (2 + r) + Real.log (2 + s) := by
              rw [← Real.log_mul (by linarith) (by linarith)]
              exact Real.log_le_log (by positivity) hprod_le
            have h1_le_log : 1 ≤ Real.log (2 + r) := by
              have hexp3 : Real.exp 1 ≤ 2 + r := by linarith [Real.exp_one_lt_three]
              exact (Real.le_log_iff_exp_le (by linarith)).mpr hexp3
            have hdiv1 : Real.log (2 + r * s) / Real.log (2 + s) ≤
                1 + Real.log (2 + r) / Real.log (2 + s) := by
              rw [div_le_iff₀ hlogs_pos, add_mul, one_mul, div_mul_cancel₀ _ hlogs_pos.ne']
              linarith
            have hdiv2 : Real.log (2 + r) / Real.log (2 + s) ≤
                Real.log (2 + r) / Real.log 2 :=
              div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hlog2_pos hlogs_ge
            calc Real.log (2 + r * s) / Real.log (2 + s)
                ≤ 1 + Real.log (2 + r) / Real.log 2 := by linarith
              _ ≤ Real.log (2 + r) + Real.log (2 + r) * (Real.log 2)⁻¹ := by
                  rw [div_eq_mul_inv]; linarith
              _ = (1 + (Real.log 2)⁻¹) * Real.log (2 + r) := by ring
        calc (r ^ p * s ^ p * Real.log (2 + r * s)) / (s ^ p * Real.log (2 + s))
            = r ^ p * (Real.log (2 + r * s) / Real.log (2 + s)) := by field_simp [hsp_pos.ne']
          _ ≤ r ^ p * ((1 + (Real.log 2)⁻¹) * Real.log (2 + r)) :=
              mul_le_mul_of_nonneg_left hquot (Real.rpow_nonneg hr_pos.le p)
          _ = (1 + (Real.log 2)⁻¹) * (r ^ p * Real.log (2 + r)) := by ring
      have hbdd : BddAbove ((fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ)) :=
        ⟨(1 + (Real.log 2)⁻¹) * V r, hub⟩
      refine ⟨?_, csSup_le ⟨V (r * 1) / V 1, ⟨1, zero_lt_one, rfl⟩⟩ hub⟩
      have hmem : V (r * 1) / V 1 ∈ (fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ) :=
        ⟨1, zero_lt_one, rfl⟩
      have hV1 : V 1 = Real.log 3 := by
        dsimp [V]; rw [Real.one_rpow, one_mul]; norm_num
      calc (Real.log 3)⁻¹ * V r = V (r * 1) / V 1 := by
            rw [mul_one, hV1, div_eq_inv_mul]
        _ ≤ sSup ((fun s : ℝ ↦ V (r * s) / V s) '' Ioi (0 : ℝ)) := le_csSup hbdd hmem
  exact ⟨hL_cost, hΔ, hbounds⟩

end RadialExamples

/-! ### 2. Proposition 7.1: Directional Derivative, Subgradient, and Conjugate Criteria -/

section Proposition71

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma tendsto_slope_nhdsGT_zero {f : ℝ → ℝ} {f' : ℝ} (hder : HasDerivAt f f' 0) :
    Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 f') := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hder
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
  refine (hslope.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope, sub_zero, div_eq_inv_mul]

private lemma dirDeriv_self_div_eq_sSup_subdiff_ne_zero {L : E → ℝ} (hL : IsRadialConvexCost L)
    {x : E} (hx : x ≠ 0) :
    dirDeriv L x x / L x = sSup ((fun y : E ↦ ⟪x, y⟫ / L x) '' subdiff L x) := by
  have hLx : 0 < L x := hL.2.2.2 x hx
  have hg := isGreatest_inner_subdiff_eq_dirDeriv hL.1 x x
  have hg_div : IsGreatest ((fun y : E ↦ ⟪x, y⟫ / L x) '' subdiff L x) (dirDeriv L x x / L x) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hg.1
      dsimp only at hyx
      exact ⟨y, hy, by dsimp only; rw [real_inner_comm, hyx]⟩
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [real_inner_comm]
      exact div_le_div_of_nonneg_right (hg.2 ⟨y, hy, rfl⟩) hLx.le
  exact hg_div.csSup_eq.symm

/-- Identity in Proposition 7.1 (7.1):
$\sup_{x \neq 0} \frac{L'(x, x)}{L(x)} =
\sup_{x \neq 0} \sup_{y \in \partial L(x)} \frac{\langle x, y \rangle}{L(x)}$. -/
theorem sSup_dirDeriv_div_eq_sSup_subdiff_ne_zero {L : E → ℝ} (hL : IsRadialConvexCost L) :
    sSup (Set.range fun x : {x : E // x ≠ 0} ↦ dirDeriv L x.1 x.1 / L x.1) =
      sSup (Set.range fun x : {x : E // x ≠ 0} ↦
        sSup ((fun y : E ↦ ⟪x.1, y⟫ / L x.1) '' subdiff L x.1)) := by
  congr 1
  ext r
  simp only [Set.mem_range]
  exact ⟨fun ⟨x, hr⟩ ↦ ⟨x, dirDeriv_self_div_eq_sSup_subdiff_ne_zero hL x.2 ▸ hr⟩,
    fun ⟨x, hr⟩ ↦ ⟨x, (dirDeriv_self_div_eq_sSup_subdiff_ne_zero hL x.2).symm ▸ hr⟩⟩

omit [FiniteDimensional ℝ E] in
private lemma dirDeriv_div_le_rightDirDeriv_youngRatio_of_hasTwoSidedDelta2 [Nontrivial E]
    {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L) {x : E} (hx : x ≠ 0) :
    dirDeriv L x x / L x ≤ dirDeriv (youngRatio L) 1 1 := by
  set p : ℝ := dirDeriv (youngRatio L) 1 1
  have hLx : 0 < L x := hL.2.2.2 x hx
  have htend_L : Tendsto (fun t : ℝ ↦ (L (x + t • x) - L x) / t) (𝓝[>] 0) (𝓝 (dirDeriv L x x)) := by
    rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
    exact TauCeti.tendsto_rightDirDerivOn hL.1 (mem_univ x) (u := x)
      ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  have hder : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p * L x) (p * L x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) p 0 := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := p)
        (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).comp 0 h1
      rw [add_zero, Real.one_rpow, mul_one, mul_one] at hcomp
      exact hcomp
    simpa using h2.mul_const (L x)
  have htend_R : Tendsto (fun t : ℝ ↦ ((1 + t) ^ p * L x - L x) / t) (𝓝[>] 0) (𝓝 (p * L x)) := by
    simpa using tendsto_slope_nhdsGT_zero hder
  have hle : dirDeriv L x x ≤ p * L x := by
    refine le_of_tendsto_of_tendsto htend_L htend_R ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1t : 1 ≤ 1 + t := by linarith
    have hbdd := (hasTwoSidedDelta2_iff_bddAbove_youngRatio hL).mp hΔ (1 + t) (by linarith)
    have hr_le : L ((1 + t) • x) / L x ≤ (1 + t) ^ p := by
      have h1 : L ((1 + t) • x) / L x ≤ youngRatio L (1 + t) := by
        simp only [youngRatio_def, (by linarith : (0 : ℝ) ≤ 1 + t), ↓reduceIte]
        exact le_csSup hbdd ⟨x, hx, rfl⟩
      exact h1.trans (youngRatio_le_rpow_of_one_le hL hΔ h1t)
    have hnum : L (x + t • x) ≤ (1 + t) ^ p * L x := by
      have hxt : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
      rw [hxt]
      exact (div_le_iff₀ hLx).mp hr_le
    exact div_le_div_of_nonneg_right (sub_le_sub_right hnum _) ht.le
  exact (div_le_iff₀ hLx).mpr hle

omit [FiniteDimensional ℝ E] in
/-- Proposition 7.1 (upper bound in (7.1)): under `HasTwoSidedDelta2 L`,
$\sup_{x \neq 0} \frac{L'(x, x)}{L(x)} \le p_+ = \Phi_L'(1+)$. -/
theorem sSup_dirDeriv_div_le_rightDirDeriv_youngRatio [Nontrivial E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) (hΔ : HasTwoSidedDelta2 L) :
    sSup (Set.range fun x : {x : E // x ≠ 0} ↦ dirDeriv L x.1 x.1 / L x.1) ≤
      dirDeriv (youngRatio L) 1 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hne : (Set.range fun x : {x : E // x ≠ 0} ↦ dirDeriv L x.1 x.1 / L x.1).Nonempty :=
    ⟨dirDeriv L x₀ x₀ / L x₀, ⟨x₀, hx₀⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact dirDeriv_div_le_rightDirDeriv_youngRatio_of_hasTwoSidedDelta2 hL hΔ hx

/-- **Proposition 7.1** (eq. (7.1)): $L$ satisfies the two-sided $\Delta_2$-condition if and only
if $\sup_{x \neq 0} \frac{L'(x, x)}{L(x)} < \infty$. -/
theorem prop_7_1_iff [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasTwoSidedDelta2 L ↔
      BddAbove (Set.range fun x : {x : E // x ≠ 0} ↦ dirDeriv L x.1 x.1 / L x.1) := by
  refine ⟨fun hΔ ↦ ⟨dirDeriv (youngRatio L) 1 1, ?_⟩, ?_⟩
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact dirDeriv_div_le_rightDirDeriv_youngRatio_of_hasTwoSidedDelta2 hL hΔ hx
  · intro hbdd
    set c : ℝ := max (sSup (Set.range fun x : {x : E // x ≠ 0} ↦ dirDeriv L x.1 x.1 / L x.1)) 0
    have hc_nonneg : 0 ≤ c := le_max_right _ _
    have hc_bound : ∀ z : E, z ≠ 0 → dirDeriv L z z ≤ c * L z := by
      intro z hz
      have hle : dirDeriv L z z / L z ≤ c :=
        (le_csSup hbdd ⟨⟨z, hz⟩, rfl⟩).trans (le_max_left _ _)
      exact (div_le_iff₀ (hL.2.2.2 z hz)).mp hle
    refine ⟨(2 : ℝ) ^ c, by positivity, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hL.2.2.1]
    · have hcont_L : Continuous L := continuous_of_convexOn_univ hL.1
      have hlog2 : ∀ ε : ℝ, 0 < ε →
          Real.log (L ((2 : ℝ) • x)) - (c + ε) * Real.log 2 ≤ Real.log (L x) := by
        intro ε hε
        let g : ℝ → ℝ := fun r ↦ Real.log (L (r • x)) - (c + ε) * Real.log r
        have hg_cont : ContinuousOn g (Set.Icc (1 : ℝ) 2) := by
          refine (ContinuousOn.log ?_ ?_).sub
            (continuousOn_const.mul (ContinuousOn.log continuousOn_id ?_))
          · exact (hcont_L.comp (continuous_id.smul continuous_const)).continuousOn
          · intro r hr
            have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
            exact (hL.2.2.2 (r • x) (smul_ne_zero hr_pos.ne' hx)).ne'
          · intro r hr; linarith [hr.1]
        let s : Set ℝ := {r : ℝ | g r ≤ g 1}
        have hs_closed : IsClosed (s ∩ Set.Icc (1 : ℝ) 2) := by
          have heq : s ∩ Set.Icc (1 : ℝ) 2 = Set.Icc (1 : ℝ) 2 ∩ g ⁻¹' Set.Iic (g 1) := by
            ext r; simp [s, and_comm]
          rw [heq]
          exact hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hsub : Set.Icc (1 : ℝ) 2 ⊆ s := by
          refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hs_closed (le_rfl : g 1 ≤ g 1)
            fun r hr ↦ ?_
          have hr_g : g r ≤ g 1 := hr.1
          have hr_pos : 0 < r := zero_lt_one.trans_le hr.2.1
          have hrx_ne : r • x ≠ 0 := smul_ne_zero hr_pos.ne' hx
          have hLrx_pos : 0 < L (r • x) := hL.2.2.2 (r • x) hrx_ne
          have hdir_le : dirDeriv L (r • x) x ≤ (c / r) * L (r • x) := by
            have hhom : dirDeriv L (r • x) (r • x) = r * dirDeriv L (r • x) x := by
              rw [dirDeriv_def, dirDeriv_def, ← TauCeti.rightDirDerivOn_univ,
                ← TauCeti.rightDirDerivOn_univ]
              exact TauCeti.rightDirDerivOn_smul_of_pos L univ (r • x) x hr_pos
            have h1 : r * dirDeriv L (r • x) x ≤ c * L (r • x) := hhom ▸ hc_bound (r • x) hrx_ne
            rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
            linarith
          have htend_L : Tendsto (fun t : ℝ ↦ (L ((r + t) • x) - L (r • x)) / t) (𝓝[>] 0)
              (𝓝 (dirDeriv L (r • x) x)) := by
            rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
            have h := TauCeti.tendsto_rightDirDerivOn hL.1 (mem_univ (r • x)) (u := x)
              ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
            refine h.congr' (Eventually.of_forall fun t ↦ ?_)
            dsimp only
            rw [add_smul]
          have htend_logL :
              Tendsto (fun t : ℝ ↦ (Real.log (L ((r + t) • x)) - Real.log (L (r • x))) / t)
                (𝓝[>] 0) (𝓝 ((L (r • x))⁻¹ * dirDeriv L (r • x) x)) := by
            have hlim : Tendsto (fun t : ℝ ↦ L ((r + t) • x)) (𝓝[>] 0) (𝓝 (L (r • x))) := by
              have hcont : Continuous fun t : ℝ ↦ L ((r + t) • x) :=
                hcont_L.comp ((continuous_const.add continuous_id).smul continuous_const)
              have h0 : Tendsto (fun t : ℝ ↦ L ((r + t) • x)) (𝓝[>] 0) (𝓝 (L ((r + 0) • x))) :=
                (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
              simpa using h0
            have hlog_slope :
                Tendsto (fun u : ℝ ↦ (Real.log u - Real.log (L (r • x))) / (u - L (r • x)))
                  (𝓝[≠] (L (r • x))) (𝓝 (L (r • x))⁻¹) := by
              have hder := Real.hasDerivAt_log hLrx_pos.ne'
              have hslope := hasDerivAt_iff_tendsto_slope.mp hder
              refine hslope.congr' (Eventually.of_forall fun u ↦ ?_)
              simp [slope, div_eq_inv_mul]
            have hlim_ne : Tendsto (fun t : ℝ ↦ L ((r + t) • x)) (𝓝[>] 0) (𝓝[≠] (L (r • x))) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨hlim, ?_⟩
              filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
              have hdir_pos : 0 < dirDeriv L (r • x) x := by
                have hsub : 0 < L (r • x) - L (r • x - (r / 2) • x) := by
                  have heq : r • x - (r / 2) • x = (r / 2) • x := by
                    rw [← sub_smul]; congr 1; ring
                  rw [heq]
                  have hlt : L ((r / 2) • x) < L (r • x) := by
                    have hcomb : (1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • (r • x) = (r / 2) • x := by
                      rw [smul_zero, zero_add, smul_smul]; congr 1; ring
                    have hconv := hL.1.2 (mem_univ (0 : E)) (mem_univ (r • x))
                      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
                      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
                    rw [hcomb, hL.2.2.1, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
                    linarith
                  linarith
                have hpos_back : 0 < (L (r • x) - L (r • x - (r / 2) • x)) / (r / 2) :=
                  div_pos hsub (half_pos hr_pos)
                rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
                exact hpos_back.trans_le ((TauCeti.leftDirDerivOn_le_rightDirDerivOn hL.1
                  ⟨r / 2, half_pos hr_pos, mem_univ _⟩ ⟨1, zero_lt_one, mem_univ _⟩).trans'
                  (TauCeti.secant_le_leftDirDerivOn hL.1 ⟨1, zero_lt_one, mem_univ _⟩
                    (half_pos hr_pos) (mem_univ _)))
              have hsec : TauCeti.rightDirDerivOn L univ (r • x) x ≤
                  (L (r • x + t • x) - L (r • x)) / t :=
                TauCeti.rightDirDerivOn_le_secant hL.1 (x := r • x) (u := x)
                  ⟨1, zero_lt_one, mem_univ _⟩ ht (mem_univ _)
              rw [← add_smul] at hsec
              have hdir' : 0 < TauCeti.rightDirDerivOn L univ (r • x) x := by
                simpa [dirDeriv_def] using hdir_pos
              have hgt : L (r • x) < L ((r + t) • x) := by
                have := (div_pos_iff_of_pos_right ht).mp (hdir'.trans_le hsec)
                linarith
              exact hgt.ne'
            have hprod := (hlog_slope.comp hlim_ne).mul htend_L
            refine hprod.congr' ?_
            filter_upwards [(tendsto_nhdsWithin_iff.mp hlim_ne).2] with t hne
            dsimp only [Function.comp_apply]
            rw [div_mul_div_cancel₀ (sub_ne_zero.mpr hne)]
          have htend_logr : Tendsto (fun t : ℝ ↦ (Real.log (r + t) - Real.log r) / t) (𝓝[>] 0)
              (𝓝 r⁻¹) := by
            have hder : HasDerivAt (fun t : ℝ ↦ Real.log (r + t)) r⁻¹ 0 := by
              have h1 : HasDerivAt (fun t : ℝ ↦ r + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add r
              have hlogr : HasDerivAt Real.log r⁻¹ (r + 0) := by
                simpa using Real.hasDerivAt_log hr_pos.ne'
              have hcomp := hlogr.comp 0 h1
              rw [mul_one] at hcomp
              exact hcomp
            simpa using tendsto_slope_nhdsGT_zero hder
          have htend_g : Tendsto (fun t : ℝ ↦ (g (r + t) - g r) / t) (𝓝[>] 0)
              (𝓝 ((L (r • x))⁻¹ * dirDeriv L (r • x) x - (c + ε) * r⁻¹)) := by
            have hsub := htend_logL.sub (htend_logr.const_mul (c + ε))
            refine hsub.congr' (Eventually.of_forall fun t ↦ ?_)
            dsimp only [g]
            ring
          have hlim_neg : (L (r • x))⁻¹ * dirDeriv L (r • x) x - (c + ε) * r⁻¹ < 0 := by
            have h1 : (L (r • x))⁻¹ * dirDeriv L (r • x) x ≤ c * r⁻¹ := by
              rw [inv_mul_eq_div, div_le_iff₀ hLrx_pos]
              calc dirDeriv L (r • x) x ≤ (c / r) * L (r • x) := hdir_le
                _ = c * r⁻¹ * L (r • x) := by ring
            have h2 : c * r⁻¹ < (c + ε) * r⁻¹ :=
              mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hr_pos)
            linarith
          have hneg_t : ∀ᶠ t : ℝ in 𝓝[>] 0, g (r + t) ≤ g r := by
            filter_upwards [htend_g.eventually (gt_mem_nhds hlim_neg), self_mem_nhdsWithin] with
              t ht (hpos : 0 < t)
            have := (div_neg_iff.mp ht).resolve_left (fun ⟨_, h⟩ ↦ by linarith)
            linarith [this.1]
          have hmap : Tendsto (fun y : ℝ ↦ y - r) (𝓝[>] r) (𝓝[>] 0) := by
            rw [tendsto_nhdsWithin_iff]
            have hcont_sub : Continuous fun y : ℝ ↦ y - r := continuous_id.sub continuous_const
            have h0 : Tendsto (fun y : ℝ ↦ y - r) (𝓝[>] r) (𝓝 (r - r)) :=
              (hcont_sub.continuousAt (x := r)).tendsto.mono_left nhdsWithin_le_nhds
            refine ⟨by simpa using h0, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with y (hy : r < y)
            exact sub_pos.mpr hy
          filter_upwards [hmap.eventually hneg_t] with y hy
          have hyr : g y ≤ g r := by simpa [add_sub_cancel] using hy
          exact hyr.trans hr_g
        have h21 : g 2 ≤ g 1 := hsub ⟨by norm_num, le_rfl⟩
        simpa [g, Real.log_one, one_smul] using h21
      have hlog_le : Real.log (L ((2 : ℝ) • x)) - c * Real.log 2 ≤ Real.log (L x) := by
        have hlim : Tendsto (fun ε : ℝ ↦ Real.log (L ((2 : ℝ) • x)) - (c + ε) * Real.log 2)
            (𝓝[>] 0) (𝓝 (Real.log (L ((2 : ℝ) • x)) - c * Real.log 2)) := by
          have h : Tendsto (fun ε : ℝ ↦ Real.log (L ((2 : ℝ) • x)) - (c + ε) * Real.log 2)
              (𝓝[>] 0) (𝓝 (Real.log (L ((2 : ℝ) • x)) - (c + 0) * Real.log 2)) :=
            (by fun_prop : Continuous fun ε : ℝ ↦
                Real.log (L ((2 : ℝ) • x)) - (c + ε) * Real.log 2).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          simpa using h
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ hlog2 ε hε)
      have h2x_pos : 0 < L ((2 : ℝ) • x) := hL.2.2.2 _ (smul_ne_zero two_ne_zero hx)
      have hLx_pos : 0 < L x := hL.2.2.2 x hx
      rw [← Real.log_le_log_iff h2x_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two c) hLx_pos),
        Real.log_mul (Real.rpow_pos_of_pos zero_lt_two c).ne' hLx_pos.ne',
        Real.log_rpow zero_lt_two]
      linarith

/-- **Proposition 7.1** (eq. (7.1)): $L$ satisfies the two-sided $\Delta_2$-condition if and
only if $\sup_{x \neq 0} \sup_{y \in \partial L(x)} \frac{\langle x, y \rangle}{L(x)}
< \infty$. -/
theorem prop_7_1_subdiff_iff [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasTwoSidedDelta2 L ↔
      BddAbove (Set.range fun x : {x : E // x ≠ 0} ↦
        sSup ((fun y : E ↦ ⟪x.1, y⟫ / L x.1) '' subdiff L x.1)) := by
  have hrng : (Set.range fun x : {x : E // x ≠ 0} ↦ dirDeriv L x.1 x.1 / L x.1) =
      Set.range fun x : {x : E // x ≠ 0} ↦
        sSup ((fun y : E ↦ ⟪x.1, y⟫ / L x.1) '' subdiff L x.1) := by
    ext r
    simp only [Set.mem_range]
    exact ⟨fun ⟨x, hr⟩ ↦ ⟨x, dirDeriv_self_div_eq_sSup_subdiff_ne_zero hL x.2 ▸ hr⟩,
      fun ⟨x, hr⟩ ↦ ⟨x, (dirDeriv_self_div_eq_sSup_subdiff_ne_zero hL x.2).symm ▸ hr⟩⟩
  rw [prop_7_1_iff hL, hrng]

/-- **Proposition 7.1** (eq. (7.2)): when $L$ is differentiable, $L$ satisfies the two-sided
$\Delta_2$-condition if and only if
$\sup_{x \neq 0} \frac{\langle \nabla L(x), x \rangle}{L(x)} < \infty$. -/
theorem prop_7_1_differentiable_iff [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hdiff : Differentiable ℝ L) :
    HasTwoSidedDelta2 L ↔
      BddAbove (Set.range fun x : {x : E // x ≠ 0} ↦ ⟪gradient L x.1, x.1⟫ / L x.1) := by
  have heq : ∀ x : E, dirDeriv L x x = ⟪gradient L x, x⟫ := fun x ↦ by
    have hline : HasLineDerivAt ℝ L ⟪gradient L x, x⟫ x x := by
      simpa using ((hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt).hasLineDerivAt x)
    rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
    exact (TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt (S := univ) hL.1
      (by simp) hline).2
  rw [prop_7_1_iff hL]
  simp only [heq]

/-- **Proposition 7.1** (lines 967–971): equivalent Legendre–Fenchel conjugate characterization
$\sup_{x \neq 0} \sup_{y \in \partial L(x)} \frac{L^*(y)}{L(x)} < \infty$. -/
theorem prop_7_1_legendre_iff [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasTwoSidedDelta2 L ↔
      BddAbove (Set.range fun x : {x : E // x ≠ 0} ↦
        sSup ((fun y : E ↦ (legendre L y).toReal / L x.1) '' subdiff L x.1)) := by
  have hpoint : ∀ x : E, x ≠ 0 →
      sSup ((fun y : E ↦ (legendre L y).toReal / L x) '' subdiff L x) =
        dirDeriv L x x / L x - 1 := by
    intro x hx
    have hLx : 0 < L x := hL.2.2.2 x hx
    have hg := isGreatest_inner_subdiff_eq_dirDeriv hL.1 x x
    have hg_leg : IsGreatest ((fun y : E ↦ (legendre L y).toReal / L x) '' subdiff L x)
        (dirDeriv L x x / L x - 1) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy, hyx⟩ := hg.1
        dsimp only at hyx
        refine ⟨y, hy, ?_⟩
        dsimp only
        have heq := prop_2_1_toReal_add_eq hy
        rw [real_inner_comm, hyx] at heq
        rw [show (legendre L y).toReal = dirDeriv L x x - L x by linarith, sub_div,
          div_self hLx.ne']
      · rintro _ ⟨y, hy, rfl⟩
        dsimp only
        have heq := prop_2_1_toReal_add_eq hy
        rw [real_inner_comm] at heq
        have hle : (legendre L y).toReal ≤ dirDeriv L x x - L x := by
          linarith [hg.2 ⟨y, hy, rfl⟩]
        calc (legendre L y).toReal / L x
            ≤ (dirDeriv L x x - L x) / L x := div_le_div_of_nonneg_right hle hLx.le
          _ = dirDeriv L x x / L x - 1 := by rw [sub_div, div_self hLx.ne']
    exact hg_leg.csSup_eq
  rw [prop_7_1_iff hL]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M - 1, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M + 1, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [hpoint x.1 x.2]
    linarith [hM ⟨x, rfl⟩]
  · rintro _ ⟨x, rfl⟩
    have h1 := hM ⟨x, rfl⟩
    dsimp only at h1 ⊢
    rw [hpoint x.1 x.2] at h1
    linarith

end Proposition71

end Papers.arxiv_2512_00184
