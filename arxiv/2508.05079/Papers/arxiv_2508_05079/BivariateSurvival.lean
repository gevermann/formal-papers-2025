module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabrina Mulinacci, Massimo Ricci, "Kaminsky
   Type Functional Equations and Bivariate Residual Lifetimes Distributions", arXiv:2508.05079,
   https://arxiv.org/abs/2508.05079. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_05079.SurvivalSetup

import Mathlib.Analysis.Convex.Function
import TauCeti.Analysis.Convex.Midpoint

/-!
# Strict Bivariate Survival Functions, Survival Copulas, and Convexity Criteria

This module develops strict bivariate survival functions on `[0, ∞)²`, their associated canonical
survival copulas `IsStrictBivariateSurvival.survivalCopula`, and convexity criteria for additive
and pseudo-product bivariate survival models (`arXiv:2508.05079`, Section 2 and Section 3.2):

* `Papers.arxiv_2508_05079.IsStrictBivariateSurvival`: continuous, strictly coordinatewise
  decreasing, 2-increasing bivariate survival functions `F : ℝ → ℝ → ℝ` on `[0, ∞)²` with
  `F(0, 0) = 1` and vanishing marginals at `+∞`.
* `Papers.arxiv_2508_05079.IsStrictBivariateSurvival.survivalCopulaFun`,
  `Papers.arxiv_2508_05079.IsStrictBivariateSurvival.survivalCopula`: the canonical `Copula`
  extracting `F(F₁⁻¹(u), F₂⁻¹(v))` on `(0, 1]²` and `0` on the zero axes.
* `Papers.arxiv_2508_05079.isStrictBivariateSurvival_of_convex_comp_add`: any convex strictly
  decreasing univariate survival function `H` yields a strict bivariate survival function
  `(x, y) ↦ H(x + a y)` for `a > 0`.
* `Papers.arxiv_2508_05079.isStrictBivariateSurvival_strongPseudo_iff`: `h(exp(-(λ₁ x + λ₂ y)))`
  is a strict bivariate survival function if and only if `x ↦ h(exp(-x))` is convex on `[0, ∞)`
  (Section 2, Eq. `(\ref{PBLMP_eq})`).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_05079

/-! ### 1. Strictly Decreasing Bivariate Survival Functions -/

/-- A continuous, strictly coordinatewise decreasing, two-increasing bivariate survival function
`F : ℝ → ℝ → ℝ` on `[0, ∞)²` with `F(0, 0) = 1` and vanishing marginals at `+∞`. -/
structure IsStrictBivariateSurvival (F : ℝ → ℝ → ℝ) : Prop where
  /-- Joint continuity on `[0, ∞)²`. -/
  continuousOn : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)
  /-- Normalization `F(0, 0) = 1`. -/
  zero_zero : F 0 0 = 1
  /-- Strict positivity on `[0, ∞)²`. -/
  pos : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < F x y
  /-- Strict antitonicity in the first argument on `[0, ∞)`. -/
  strictAnti_left : ∀ ⦃y : ℝ⦄, 0 ≤ y → StrictAntiOn (fun x ↦ F x y) (Set.Ici 0)
  /-- Strict antitonicity in the second argument on `[0, ∞)`. -/
  strictAnti_right : ∀ ⦃x : ℝ⦄, 0 ≤ x → StrictAntiOn (fun y ↦ F x y) (Set.Ici 0)
  /-- Vanishing as `x → +∞`. -/
  tendsto_left : ∀ ⦃y : ℝ⦄, 0 ≤ y → Tendsto (fun x ↦ F x y) atTop (𝓝 0)
  /-- Vanishing as `y → +∞`. -/
  tendsto_right : ∀ ⦃x : ℝ⦄, 0 ≤ x → Tendsto (fun y ↦ F x y) atTop (𝓝 0)
  /-- Two-increasing (rectangle-volume nonnegativity) property on `[0, ∞)²`. -/
  rectVol_nonneg : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ →
    0 ≤ F x₂ y₂ - F x₂ y₁ - F x₁ y₂ + F x₁ y₁

namespace IsStrictBivariateSurvival

/-- Upper bound `F x y ≤ 1` for `x, y ≥ 0`. -/
theorem le_one_of_nonneg {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : F x y ≤ 1 := by
  have h1 : F x y ≤ F x 0 :=
    (hF.strictAnti_right hx).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have h2 : F x 0 ≤ F 0 0 :=
    (hF.strictAnti_left le_rfl).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  linarith [hF.zero_zero]

/-- The first marginal `x ↦ F x 0` satisfies `IsStrictPositiveSurvival`. -/
theorem fst_survival {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F) :
    IsStrictPositiveSurvival (fun x ↦ F x 0) where
  continuousOn :=
    hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, Set.mem_Ici.mpr le_rfl⟩
  zero_eq := hF.zero_zero
  strictAntiOn := hF.strictAnti_left le_rfl
  tendsto_atTop := hF.tendsto_left le_rfl

/-- The second marginal `y ↦ F 0 y` satisfies `IsStrictPositiveSurvival`. -/
theorem snd_survival {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F) :
    IsStrictPositiveSurvival (fun y ↦ F 0 y) where
  continuousOn :=
    hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hy ↦ ⟨Set.mem_Ici.mpr le_rfl, hy⟩
  zero_eq := hF.zero_zero
  strictAntiOn := hF.strictAnti_right le_rfl
  tendsto_atTop := hF.tendsto_right le_rfl

/-- The diagonal `x ↦ F x x` satisfies `IsStrictPositiveSurvival`. -/
theorem diag_survival {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F) :
    IsStrictPositiveSurvival (fun x ↦ F x x) where
  continuousOn :=
    hF.continuousOn.comp (continuous_id.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨hx, hx⟩
  zero_eq := hF.zero_zero
  strictAntiOn := by
    intro x hx y hy hxy
    have h1 : F y y < F y x :=
      hF.strictAnti_right (Set.mem_Ici.mp hy) (Set.mem_Ici.mp hx) (Set.mem_Ici.mp hy) hxy
    have h2 : F y x < F x x :=
      hF.strictAnti_left (Set.mem_Ici.mp hx) (Set.mem_Ici.mp hx) (Set.mem_Ici.mp hy) hxy
    exact h1.trans h2
  tendsto_atTop := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hF.tendsto_left le_rfl) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (hF.pos hx hx).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (hF.strictAnti_right hx).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

/-! ### 2. Canonical Survival Copula of a Strict Bivariate Survival Function -/

/-- The survival copula function `C(u, v) = F(F₁⁻¹(u), F₂⁻¹(v))` for `0 < u, v` and `0` on the
zero axes. -/
def survivalCopulaFun {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    (u v : unitInterval) : ℝ :=
  if 0 < u ∧ 0 < v then
    F (survivalInv _ hF.fst_survival u) (survivalInv _ hF.snd_survival v)
  else 0

/-- Definitional unfolding of `survivalCopulaFun`. -/
theorem survivalCopulaFun_def {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    (u v : unitInterval) :
    hF.survivalCopulaFun u v =
      if 0 < u ∧ 0 < v then
        F (survivalInv _ hF.fst_survival u) (survivalInv _ hF.snd_survival v)
      else 0 := (rfl)

/-- Groundedness of `survivalCopulaFun` along `u = 0`. -/
@[simp, grind =]
theorem survivalCopulaFun_zero_left {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    (v : unitInterval) :
    hF.survivalCopulaFun 0 v = 0 := by
  simp [survivalCopulaFun_def]

/-- Groundedness of `survivalCopulaFun` along `v = 0`. -/
@[simp, grind =]
theorem survivalCopulaFun_zero_right {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    (u : unitInterval) :
    hF.survivalCopulaFun u 0 = 0 := by
  simp [survivalCopulaFun_def]

/-- Uniform first marginal of `survivalCopulaFun` along `v = 1`. -/
@[simp, grind =]
theorem survivalCopulaFun_one_right {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    (u : unitInterval) :
    hF.survivalCopulaFun u 1 = u := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu0 | hu
  · rw [← hu0]; simp
  · rw [survivalCopulaFun_def, ite_eq_left ⟨hu, zero_lt_one⟩, survivalInv_one]
    exact apply_survivalInv _ hF.fst_survival hu

/-- Uniform second marginal of `survivalCopulaFun` along `u = 1`. -/
@[simp, grind =]
theorem survivalCopulaFun_one_left {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    (v : unitInterval) :
    hF.survivalCopulaFun 1 v = v := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := v)) with hv0 | hv
  · rw [← hv0]; simp
  · rw [survivalCopulaFun_def, ite_eq_left ⟨zero_lt_one, hv⟩, survivalInv_one]
    exact apply_survivalInv _ hF.snd_survival hv

private lemma survivalCopulaFun_rectVol_nonneg_of_pos {F : ℝ → ℝ → ℝ}
    (hF : IsStrictBivariateSurvival F) {u₁ u₂ v₁ v₂ : unitInterval}
    (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂) :
    0 ≤ hF.survivalCopulaFun u₂ v₂ - hF.survivalCopulaFun u₂ v₁ -
      hF.survivalCopulaFun u₁ v₂ + hF.survivalCopulaFun u₁ v₁ := by
  have hu₂ : 0 < u₂ := hu₁.trans_le hu
  have hv₂ : 0 < v₂ := hv₁.trans_le hv
  rw [survivalCopulaFun_def, ite_eq_left ⟨hu₂, hv₂⟩,
    survivalCopulaFun_def, ite_eq_left ⟨hu₂, hv₁⟩,
    survivalCopulaFun_def, ite_eq_left ⟨hu₁, hv₂⟩,
    survivalCopulaFun_def, ite_eq_left ⟨hu₁, hv₁⟩]
  have hx₁ : 0 ≤ survivalInv _ hF.fst_survival u₂ := survivalInv_nonneg _ hF.fst_survival u₂
  have hy₁ : 0 ≤ survivalInv _ hF.snd_survival v₂ := survivalInv_nonneg _ hF.snd_survival v₂
  have hx₁₂ : survivalInv _ hF.fst_survival u₂ ≤ survivalInv _ hF.fst_survival u₁ :=
    (survivalInv_strictAntiOn _ hF.fst_survival).antitoneOn
      (Set.mem_Ioi.mpr hu₁) (Set.mem_Ioi.mpr hu₂) hu
  have hy₁₂ : survivalInv _ hF.snd_survival v₂ ≤ survivalInv _ hF.snd_survival v₁ :=
    (survivalInv_strictAntiOn _ hF.snd_survival).antitoneOn
      (Set.mem_Ioi.mpr hv₁) (Set.mem_Ioi.mpr hv₂) hv
  have hrect := hF.rectVol_nonneg hx₁ hx₁₂ hy₁ hy₁₂
  linarith

/-- `hF.survivalCopulaFun` satisfies `ProbabilityTheory.IsCopula`. -/
theorem isCopula_survivalCopulaFun {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F) :
    IsCopula hF.survivalCopulaFun := by
  rw [isCopula_iff]
  refine ⟨hF.survivalCopulaFun_zero_right, hF.survivalCopulaFun_zero_left,
    hF.survivalCopulaFun_one_right, hF.survivalCopulaFun_one_left, ?_⟩
  intro u₁ u₂ v₁ v₂ hu hv
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · linarith
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · linarith
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u₁)) with hu₁_eq | hu₁_pos
  · rw [← hu₁_eq, survivalCopulaFun_zero_left, survivalCopulaFun_zero_left]
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := v₁)) with hv₁_eq | hv₁_pos
    · rw [← hv₁_eq, survivalCopulaFun_zero_right, survivalCopulaFun_def,
        ite_eq_left ⟨(unitInterval.nonneg' (t := u₁)).trans_lt hu_lt,
          (unitInterval.nonneg' (t := v₁)).trans_lt hv_lt⟩]
      linarith [hF.pos (survivalInv_nonneg _ hF.fst_survival u₂)
        (survivalInv_nonneg _ hF.snd_survival v₂)]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hu₂_pos : (0 : ℝ) < (u₂ : ℝ) :=
        unitInterval.coe_pos.mpr ((unitInterval.nonneg' (t := u₁)).trans_lt hu_lt)
      let r : ℝ := min ((u₂ : ℝ) / 2) (ε / 2)
      have hr_pos : 0 < r := lt_min (half_pos hu₂_pos) (half_pos hε)
      have hr_lt_u₂ : r < (u₂ : ℝ) := (min_le_left _ _).trans_lt (half_lt_self hu₂_pos)
      let u₁' : unitInterval := ⟨r, hr_pos.le, hr_lt_u₂.le.trans u₂.2.2⟩
      have hu₁'_pos : 0 < u₁' := unitInterval.coe_pos.mp hr_pos
      have hu₁'_lt : u₁' < u₂ := Subtype.coe_lt_coe.mp hr_lt_u₂
      have hrect := hF.survivalCopulaFun_rectVol_nonneg_of_pos hu₁'_pos hu₁'_lt.le hv₁_pos hv_lt.le
      have hx₁'_nn := survivalInv_nonneg _ hF.fst_survival u₁'
      have hv₁_nn := survivalInv_nonneg _ hF.snd_survival v₁
      have hle_u₁' : hF.survivalCopulaFun u₁' v₁ ≤ (u₁' : ℝ) := by
        rw [survivalCopulaFun_def, ite_eq_left ⟨hu₁'_pos, hv₁_pos⟩]
        calc F (survivalInv _ hF.fst_survival u₁') (survivalInv _ hF.snd_survival v₁)
            ≤ F (survivalInv _ hF.fst_survival u₁') 0 :=
              (hF.strictAnti_right hx₁'_nn).antitoneOn
                (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv₁_nn) hv₁_nn
          _ = (u₁' : ℝ) := apply_survivalInv _ hF.fst_survival hu₁'_pos
      have hnn : 0 ≤ hF.survivalCopulaFun u₁' v₂ := by
        rw [survivalCopulaFun_def, ite_eq_left ⟨hu₁'_pos, hv₁_pos.trans hv_lt⟩]
        exact (hF.pos hx₁'_nn (survivalInv_nonneg _ hF.snd_survival v₂)).le
      have hu₁'_lt_ε : (u₁' : ℝ) < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      linarith
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := v₁)) with hv₁_eq | hv₁_pos
    · rw [← hv₁_eq, survivalCopulaFun_zero_right, survivalCopulaFun_zero_right]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) :=
        unitInterval.coe_pos.mpr ((unitInterval.nonneg' (t := v₁)).trans_lt hv_lt)
      let r : ℝ := min ((v₂ : ℝ) / 2) (ε / 2)
      have hr_pos : 0 < r := lt_min (half_pos hv₂_pos) (half_pos hε)
      have hr_lt_v₂ : r < (v₂ : ℝ) := (min_le_left _ _).trans_lt (half_lt_self hv₂_pos)
      let v₁' : unitInterval := ⟨r, hr_pos.le, hr_lt_v₂.le.trans v₂.2.2⟩
      have hv₁'_pos : 0 < v₁' := unitInterval.coe_pos.mp hr_pos
      have hv₁'_lt : v₁' < v₂ := Subtype.coe_lt_coe.mp hr_lt_v₂
      have hrect := hF.survivalCopulaFun_rectVol_nonneg_of_pos hu₁_pos hu_lt.le hv₁'_pos hv₁'_lt.le
      have hu₁_nn := survivalInv_nonneg _ hF.fst_survival u₁
      have hy₁'_nn := survivalInv_nonneg _ hF.snd_survival v₁'
      have hle_v₁' : hF.survivalCopulaFun u₁ v₁' ≤ (v₁' : ℝ) := by
        rw [survivalCopulaFun_def, ite_eq_left ⟨hu₁_pos, hv₁'_pos⟩]
        calc F (survivalInv _ hF.fst_survival u₁) (survivalInv _ hF.snd_survival v₁')
            ≤ F 0 (survivalInv _ hF.snd_survival v₁') :=
              (hF.strictAnti_left hy₁'_nn).antitoneOn
                (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu₁_nn) hu₁_nn
          _ = (v₁' : ℝ) := apply_survivalInv _ hF.snd_survival hv₁'_pos
      have hnn : 0 ≤ hF.survivalCopulaFun u₂ v₁' := by
        rw [survivalCopulaFun_def, ite_eq_left ⟨hu₁_pos.trans hu_lt, hv₁'_pos⟩]
        exact (hF.pos (survivalInv_nonneg _ hF.fst_survival u₂) hy₁'_nn).le
      have hv₁'_lt_ε : (v₁' : ℝ) < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
      linarith
    · exact hF.survivalCopulaFun_rectVol_nonneg_of_pos hu₁_pos hu_lt.le hv₁_pos hv_lt.le

/-- The bundled survival `ProbabilityTheory.Copula` of a strict bivariate survival function `F`. -/
def survivalCopula {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F) : Copula :=
  Copula.ofIsCopula hF.survivalCopulaFun hF.isCopula_survivalCopulaFun

/-- Pointwise evaluation of `survivalCopula` on `(0, 1]²`. -/
@[simp]
theorem coe_survivalCopula_of_pos {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    {u v : unitInterval} (hu : 0 < u) (hv : 0 < v) :
    hF.survivalCopula u v =
      F (survivalInv _ hF.fst_survival u) (survivalInv _ hF.snd_survival v) := by
  rw [survivalCopula, Copula.ofIsCopula_apply, survivalCopulaFun_def, ite_eq_left ⟨hu, hv⟩]

/-- Evaluation of `survivalCopula` at marginal survival values `(F₁(x), F₂(y))` recovers `F(x, y)`
for all `x, y ≥ 0`. -/
@[simp]
theorem coe_survivalCopula_unitOf {F : ℝ → ℝ → ℝ} (hF : IsStrictBivariateSurvival F)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    hF.survivalCopula (IsStrictPositiveSurvival.unitOf hF.fst_survival x hx)
      (IsStrictPositiveSurvival.unitOf hF.snd_survival y hy) = F x y := by
  rw [coe_survivalCopula_of_pos hF (IsStrictPositiveSurvival.zero_lt_unitOf _ hx)
      (IsStrictPositiveSurvival.zero_lt_unitOf _ hy),
    survivalInv_unitOf, survivalInv_unitOf]

end IsStrictBivariateSurvival

/-! ### 3. Convexity Criteria for Additive and Strong Pseudo-Product Models -/

/-- Any convex strictly decreasing univariate survival function `H` yields a strict bivariate
survival function `(x, y) ↦ H(x + a y)` for `a > 0`. -/
theorem isStrictBivariateSurvival_of_convex_comp_add {H : ℝ → ℝ}
    (hH : IsStrictPositiveSurvival H) (hconv : ConvexOn ℝ (Set.Ici 0) H)
    {a : ℝ} (ha : 0 < a) :
    IsStrictBivariateSurvival (fun x y ↦ H (x + a * y)) where
  continuousOn :=
    hH.continuousOn.comp
      (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn
      fun _ hp ↦ Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp hp.1)
        (mul_nonneg ha.le (Set.mem_Ici.mp hp.2)))
  zero_zero := by simp [hH.zero_eq]
  pos := fun _ _ hx hy ↦ hH.pos_of_nonneg (add_nonneg hx (mul_nonneg ha.le hy))
  strictAnti_left := fun _ hy _ hx₁ _ hx₂ _ ↦
    hH.strictAntiOn (Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp hx₁) (mul_nonneg ha.le hy)))
      (Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp hx₂) (mul_nonneg ha.le hy))) (by linarith)
  strictAnti_right := fun _ hx _ hy₁ _ hy₂ _ ↦
    hH.strictAntiOn (Set.mem_Ici.mpr (add_nonneg hx (mul_nonneg ha.le (Set.mem_Ici.mp hy₁))))
      (Set.mem_Ici.mpr (add_nonneg hx (mul_nonneg ha.le (Set.mem_Ici.mp hy₂)))) (by nlinarith)
  tendsto_left := fun _ _ ↦ hH.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  tendsto_right := fun _ _ ↦
    hH.tendsto_atTop.comp (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop ha))
  rectVol_nonneg := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₁₂ hy₁ hy₁₂
    let z₁₁ : ℝ := x₁ + a * y₁; let z₁₂ : ℝ := x₁ + a * y₂
    let z₂₁ : ℝ := x₂ + a * y₁; let z₂₂ : ℝ := x₂ + a * y₂
    have hz₁₁ : z₁₁ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (add_nonneg hx₁ (mul_nonneg ha.le hy₁))
    have hz₂₂ : z₂₂ ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.mpr (add_nonneg (hx₁.trans hx₁₂) (mul_nonneg ha.le (hy₁.trans hy₁₂)))
    have hz_le : z₁₁ ≤ z₂₂ := by dsimp only [z₁₁, z₂₂]; nlinarith
    rcases eq_or_lt_of_le hz_le with h_eq | h_lt
    · have hx_eq : x₁ = x₂ := by nlinarith
      have hy_eq : y₁ = y₂ := by nlinarith
      subst hx_eq; subst hy_eq; linarith
    · let t : ℝ := (z₁₂ - z₁₁) / (z₂₂ - z₁₁)
      have hden_pos : 0 < z₂₂ - z₁₁ := sub_pos.mpr h_lt
      have ht0 : 0 ≤ t := div_nonneg (by dsimp only [z₁₁, z₁₂]; nlinarith) hden_pos.le
      have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by dsimp only [z₁₂, z₂₂]; nlinarith)
      have hsum1 : (1 - t) • z₁₁ + t • z₂₂ = z₁₂ := by
        dsimp only [t, smul_eq_mul]; field_simp [hden_pos.ne']; ring
      have hsum2 : t • z₁₁ + (1 - t) • z₂₂ = z₂₁ := by
        have hdiag : z₁₁ + z₂₂ = z₁₂ + z₂₁ := by dsimp only [z₁₁, z₁₂, z₂₁, z₂₂]; ring
        rw [smul_eq_mul, smul_eq_mul] at hsum1 ⊢; linarith
      have hc1 := hconv.2 hz₁₁ hz₂₂ (sub_nonneg.mpr ht1) ht0 (by ring)
      have hc2 := hconv.2 hz₁₁ hz₂₂ ht0 (sub_nonneg.mpr ht1) (by ring)
      rw [hsum1, smul_eq_mul, smul_eq_mul] at hc1
      rw [hsum2, smul_eq_mul, smul_eq_mul] at hc2
      change 0 ≤ H z₂₂ - H z₂₁ - H z₁₂ + H z₁₁
      linarith

private lemma expNegUnit_eq_projUnit {x : ℝ} (hx : 0 ≤ x) :
    expNegUnit x = projUnit (Real.exp (-x)) := by
  ext
  rw [coe_expNegUnit hx, coe_projUnit_of_mem (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith))]

private lemma strictPositiveSurvival_comp_orderIso_expNegUnit
    (h : unitInterval ≃o unitInterval) :
    IsStrictPositiveSurvival (fun x ↦ (h (expNegUnit x) : ℝ)) where
  continuousOn := by
    have hcont : Continuous (fun x : ℝ ↦ (h (projUnit (Real.exp (-x))) : ℝ)) :=
      continuous_subtype_val.comp
        ((unitInterval.continuous_orderIso h).comp
          (continuous_projUnit.comp (Real.continuous_exp.comp continuous_neg)))
    exact hcont.continuousOn.congr fun _ hx ↦ by rw [expNegUnit_eq_projUnit (Set.mem_Ici.mp hx)]
  zero_eq := by simp [unitInterval.orderIso_map_one]
  strictAntiOn := by
    intro x₁ hx₁ x₂ hx₂ hlt
    change (h (expNegUnit x₂) : ℝ) < (h (expNegUnit x₁) : ℝ)
    rw [Subtype.coe_lt_coe, h.lt_iff_lt, ← Subtype.coe_lt_coe,
      coe_expNegUnit (Set.mem_Ici.mp hx₂), coe_expNegUnit (Set.mem_Ici.mp hx₁)]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  tendsto_atTop := by
    have hcont : Continuous (fun u : ℝ ↦ (h (projUnit u) : ℝ)) :=
      continuous_subtype_val.comp ((unitInterval.continuous_orderIso h).comp continuous_projUnit)
    have h0 : (h (projUnit 0) : ℝ) = 0 := by
      rw [projUnit_zero, unitInterval.orderIso_map_zero]; rfl
    have htend : Tendsto (fun x : ℝ ↦ (h (projUnit (Real.exp (-x))) : ℝ)) atTop (𝓝 0) := by
      simpa only [h0, Function.comp_def] using
        (hcont.tendsto 0).comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [expNegUnit_eq_projUnit hx]

/-- A strong pseudo-product function `F(x, y) = h(exp(-(λ₁ x + λ₂ y)))` (with `λ₁, λ₂ > 0`) is a
strict bivariate survival function if and only if `x ↦ h(exp(-x))` is convex on `[0, ∞)`. -/
theorem isStrictBivariateSurvival_strongPseudo_iff (h : unitInterval ≃o unitInterval)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    IsStrictBivariateSurvival (fun x y ↦ (h (expNegUnit (lam₁ * x + lam₂ * y)) : ℝ)) ↔
      ConvexOn ℝ (Set.Ici 0) (fun x ↦ (h (expNegUnit x) : ℝ)) := by
  let H : ℝ → ℝ := fun x ↦ (h (expNegUnit x) : ℝ)
  have hH : IsStrictPositiveSurvival H := strictPositiveSurvival_comp_orderIso_expNegUnit h
  constructor
  · intro hF
    refine TauCeti.convexOn_of_midpoint (convex_Ici 0) hH.continuousOn.upperSemicontinuousOn ?_
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · simpa only [midpoint_comm, add_comm] using this y hy x hx (le_of_not_ge hxy)
    let δ : ℝ := (y - x) / 2
    have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hxy) zero_le_two
    have hrect := hF.rectVol_nonneg (div_nonneg (Set.mem_Ici.mp hx) hlam₁.le)
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hδ) hlam₁.le) le_rfl
      (div_nonneg hδ hlam₂.le)
    have e22 : lam₁ * ((x + δ) / lam₁) + lam₂ * (δ / lam₂) = x + 2 * δ := by
      rw [mul_div_cancel₀ _ hlam₁.ne', mul_div_cancel₀ _ hlam₂.ne']; ring
    have e21 : lam₁ * ((x + δ) / lam₁) + lam₂ * 0 = x + δ := by
      rw [mul_div_cancel₀ _ hlam₁.ne', mul_zero, add_zero]
    have e12 : lam₁ * (x / lam₁) + lam₂ * (δ / lam₂) = x + δ := by
      rw [mul_div_cancel₀ _ hlam₁.ne', mul_div_cancel₀ _ hlam₂.ne']
    have e11 : lam₁ * (x / lam₁) + lam₂ * 0 = x := by
      rw [mul_div_cancel₀ _ hlam₁.ne', mul_zero, add_zero]
    simp only [e22, e21, e12, e11] at hrect
    have hmid : midpoint ℝ x y = x + δ := by
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]; dsimp only [δ]; ring
    have hy_eq : y = x + 2 * δ := by dsimp only [δ]; ring
    rw [hmid, hy_eq]
    change H (x + δ) ≤ (H x + H (x + 2 * δ)) / 2
    change 0 ≤ H (x + 2 * δ) - H (x + δ) - H (x + δ) + H x at hrect
    linarith
  · intro hconv
    let H₁ : ℝ → ℝ := fun x ↦ H (lam₁ * x)
    have hH₁ : IsStrictPositiveSurvival H₁ :=
      { continuousOn :=
          hH.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
            fun _ hx ↦ Set.mem_Ici.mpr (mul_nonneg hlam₁.le (Set.mem_Ici.mp hx))
        zero_eq := by simp [H₁, hH.zero_eq]
        strictAntiOn := fun _ hx₁ _ hx₂ hlt ↦
          hH.strictAntiOn (Set.mem_Ici.mpr (mul_nonneg hlam₁.le (Set.mem_Ici.mp hx₁)))
            (Set.mem_Ici.mpr (mul_nonneg hlam₁.le (Set.mem_Ici.mp hx₂)))
            (mul_lt_mul_of_pos_left hlt hlam₁)
        tendsto_atTop := hH.tendsto_atTop.comp (tendsto_id.const_mul_atTop hlam₁) }
    have hconv₁ : ConvexOn ℝ (Set.Ici 0) H₁ := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      dsimp only [H₁]
      have harg : lam₁ * (a • x + b • y) = a • (lam₁ * x) + b • (lam₁ * y) := by
        simp only [smul_eq_mul]; ring
      rw [harg]
      exact hconv.2 (Set.mem_Ici.mpr (mul_nonneg hlam₁.le (Set.mem_Ici.mp hx)))
        (Set.mem_Ici.mpr (mul_nonneg hlam₁.le (Set.mem_Ici.mp hy))) ha hb hab
    have hres := isStrictBivariateSurvival_of_convex_comp_add hH₁ hconv₁ (div_pos hlam₂ hlam₁)
    have hfun : (fun x y ↦ H₁ (x + (lam₂ / lam₁) * y)) =
        (fun x y ↦ (h (expNegUnit (lam₁ * x + lam₂ * y)) : ℝ)) := by
      ext x y; dsimp only [H₁, H]; congr 2; field_simp [hlam₁.ne']
    rwa [hfun] at hres

end Papers.arxiv_2508_05079
