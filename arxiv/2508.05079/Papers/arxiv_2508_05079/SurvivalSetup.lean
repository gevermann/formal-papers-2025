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

public import PaperLib.Probability.Copula.Distortion
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.MonotoneHazard

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Survival Function Setup, Inverse Quantiles, Residual Lifetimes, and Time-Dependent Distortions

This module establishes the foundational definitions and order-isomorphism correspondences used
throughout the formalization of Mulinacci and Ricci (2025), *Kaminsky Type Functional Equations
and Bivariate Residual Lifetimes Distributions* (`arXiv:2508.05079`, Sections 1–3):

* `Papers.«arxiv-2508.05079».IsStrictPositiveSurvival`: strictly decreasing continuous survival
  functions `S : ℝ → ℝ` on `[0, ∞)` with `S 0 = 1` and `lim_{x → ∞} S(x) = 0`, together with the
  inverse survival function `survivalInv` and the canonical generator order automorphism
  `survivalOrderIso S hS : unitInterval ≃o unitInterval` given by `h(u) = S(-log u)` on `(0, 1]`.
* `Papers.«arxiv-2508.05079».univariateResidualSurvival`,
  `Papers.«arxiv-2508.05079».strongBivariateResidualSurvival`,
  `Papers.«arxiv-2508.05079».weakBivariateResidualSurvival`: residual lifetime survival functions
  conditioned on survival beyond `(t)`, `(s, t)`, and `(t, t)` (`\label{survival_one}`,
  `\label{survival_two_strong}`, `\label{survival_two_weak}`).
* `Papers.«arxiv-2508.05079».timeDistortion`: the time-dependent generator distortion
  `h_t(x) = h(e^{-t} x) / h(e^{-t})` on `unitInterval` (`\label{t_dep_dist}`).
* `Papers.«arxiv-2508.05079».weakLmpSurvival` and `Papers.«arxiv-2508.05079».SatisfiesWeakLmp`: the
  classical bivariate weak lack-of-memory property (`\label{weak standard equation}`) and its
  Marshall–Olkin piecewise representation (`\label{PWBLMP_eq}`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2508_05079

/-! ### 1. Unit-Interval Projection and Strictly Decreasing Survival Functions -/

/-- Projection of a real number onto `unitInterval` (`[0, 1]`). -/
def projUnit (x : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one x

/-- Definitional unfolding of `projUnit`. -/
theorem projUnit_def (x : ℝ) : projUnit x = Set.projIcc 0 1 zero_le_one x := (rfl)

/-- Coercion of `projUnit x` when `x ∈ [0, 1]`. -/
@[simp]
theorem coe_projUnit_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (projUnit x : ℝ) = x := by
  rw [projUnit_def, Set.projIcc_of_mem zero_le_one ⟨hx0, hx1⟩]

/-- `projUnit 0 = 0`. -/
@[simp]
theorem projUnit_zero : projUnit 0 = 0 := by
  ext; simp

/-- `projUnit 1 = 1`. -/
@[simp]
theorem projUnit_one : projUnit 1 = 1 := by
  ext; simp

/-- Continuity of `projUnit`. -/
theorem continuous_projUnit : Continuous projUnit :=
  continuous_projIcc (h := zero_le_one)

/-- Helper clamping `exp (-t)` into `unitInterval` (exact for `0 ≤ t`). -/
def expNegUnit (t : ℝ) : unitInterval :=
  projUnit (Real.exp (-t))

/-- Coercion of `expNegUnit t` when `0 ≤ t`. -/
@[simp]
theorem coe_expNegUnit {t : ℝ} (ht : 0 ≤ t) :
    (expNegUnit t : ℝ) = Real.exp (-t) :=
  coe_projUnit_of_mem (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))

/-- `expNegUnit 0 = 1`. -/
@[simp]
theorem expNegUnit_zero : expNegUnit 0 = 1 := by
  ext; simp

/-- Positivity of `expNegUnit t` for every real `t`. -/
theorem expNegUnit_pos (t : ℝ) : 0 < expNegUnit t := by
  rw [← unitInterval.coe_pos, expNegUnit, projUnit_def]
  rcases le_or_gt (Real.exp (-t)) 1 with hle | hgt
  · rw [Set.projIcc_of_mem zero_le_one ⟨(Real.exp_pos _).le, hle⟩]
    exact Real.exp_pos _
  · rw [Set.projIcc_of_right_le zero_le_one hgt.le]
    exact zero_lt_one

/-- A continuous, strictly decreasing survival function `S : ℝ → ℝ` on `[0, ∞)` with `S 0 = 1`
and `lim_{x → ∞} S(x) = 0`, matching the standing survival-function regularity of Section 2. -/
structure IsStrictPositiveSurvival (S : ℝ → ℝ) : Prop where
  /-- Continuity on `[0, ∞)`. -/
  continuousOn : ContinuousOn S (Set.Ici 0)
  /-- Normalization `S(0) = 1` at the origin. -/
  zero_eq : S 0 = 1
  /-- Strict antitonicity on `[0, ∞)`. -/
  strictAntiOn : StrictAntiOn S (Set.Ici 0)
  /-- Vanishing at `+∞`. -/
  tendsto_atTop : Tendsto S atTop (𝓝 0)

namespace IsStrictPositiveSurvival

/-- Strict positivity `0 < S x` for every `x ≥ 0`. -/
theorem pos_of_nonneg {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 ≤ x) :
    0 < S x := by
  by_contra! hle
  have h1 : S (x + 1) < S x :=
    hS.strictAntiOn (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hneg : S (x + 1) < 0 := h1.trans_le hle
  have hev : ∀ᶠ z in atTop, S z ≤ S (x + 1) := by
    filter_upwards [eventually_ge_atTop (x + 1)] with z hz
    exact hS.strictAntiOn.antitoneOn (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith)) hz
  have hlim_le : (0 : ℝ) ≤ S (x + 1) := le_of_tendsto hS.tendsto_atTop hev
  linarith

/-- Upper bound `S x ≤ 1` for every `x ≥ 0`. -/
theorem le_one_of_nonneg {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 ≤ x) :
    S x ≤ 1 := by
  rw [← hS.zero_eq]
  exact hS.strictAntiOn.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

/-- Strict upper bound `S x < 1` for every `x > 0`. -/
theorem lt_one_of_pos {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 < x) :
    S x < 1 := by
  rw [← hS.zero_eq]
  exact hS.strictAntiOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx

/-- `S x ∈ (0, 1]` for every `x ≥ 0`. -/
theorem mem_Ioc_of_nonneg {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 ≤ x) :
    S x ∈ Set.Ioc 0 1 :=
  ⟨pos_of_nonneg hS hx, le_one_of_nonneg hS hx⟩

/-- `S x ∈ (0, 1)` for every `x > 0`. -/
theorem mem_Ioo_of_pos {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 < x) :
    S x ∈ Set.Ioo 0 1 :=
  ⟨pos_of_nonneg hS hx.le, lt_one_of_pos hS hx⟩

/-- Package `S x` into `unitInterval` for `x ≥ 0`. -/
def unitOf {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) (x : ℝ) (hx : 0 ≤ x) : unitInterval :=
  ⟨S x, (pos_of_nonneg hS hx).le, le_one_of_nonneg hS hx⟩

/-- Real coercion of `unitOf hS x hx`. -/
@[simp]
theorem coe_unitOf {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 ≤ x) :
    (unitOf hS x hx : ℝ) = S x := (rfl)

/-- `unitOf hS 0 le_rfl = 1`. -/
@[simp]
theorem unitOf_zero {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) :
    unitOf hS 0 le_rfl = 1 := by
  ext; simp [hS.zero_eq]

/-- `0 < unitOf hS x hx` for all `x ≥ 0`. -/
theorem zero_lt_unitOf {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 ≤ x) :
    0 < unitOf hS x hx :=
  unitInterval.coe_pos.mp (pos_of_nonneg hS hx)

/-- `unitOf hS x hx < 1` for all `x > 0`. -/
theorem unitOf_lt_one {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 < x) :
    unitOf hS x hx.le < 1 :=
  unitInterval.coe_lt_one.mp (lt_one_of_pos hS hx)

/-- `projUnit (S x) = unitOf hS x hx` for `x ≥ 0`. -/
@[simp]
theorem projUnit_eq_unitOf {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {x : ℝ} (hx : 0 ≤ x) :
    projUnit (S x) = unitOf hS x hx := by
  ext; simp [coe_projUnit_of_mem (pos_of_nonneg hS hx).le (le_one_of_nonneg hS hx)]

/-- Existence and uniqueness of `x ≥ 0` with `S x = u` for every `u ∈ (0, 1]`. -/
theorem existsUnique_nonneg_eq {S : ℝ → ℝ} (hS : IsStrictPositiveSurvival S) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∃! x : ℝ, 0 ≤ x ∧ S x = u := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hS.tendsto_atTop.eventually (Iio_mem_nhds hu0))
  let R : ℝ := max M 0
  have hR0 : 0 ≤ R := le_max_right M 0
  have hSR : S R < u := hM R (le_max_left M 0)
  have hu_mem : u ∈ Set.Icc (S R) (S 0) := ⟨hSR.le, by rwa [hS.zero_eq]⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hR0
    (hS.continuousOn.mono Set.Icc_subset_Ici_self) hu_mem
  refine ⟨x, ⟨hx_mem.1, hx_eq⟩, fun y hy ↦ ?_⟩
  exact hS.strictAntiOn.injOn (Set.mem_Ici.mpr hy.1) (Set.mem_Ici.mpr hx_mem.1)
    (hy.2.trans hx_eq.symm)

/-- A probability measure `μ` on `ℝ` with `μ (-∞, 0] = 0` whose survival function is continuous
and strictly decreasing on `[0, ∞)` satisfies `IsStrictPositiveSurvival`. -/
theorem of_measure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : ContinuousOn (survivalFun μ) (Set.Ici 0))
    (h0 : μ (Set.Iic 0) = 0)
    (hanti : StrictAntiOn (survivalFun μ) (Set.Ici 0)) :
    IsStrictPositiveSurvival (survivalFun μ) where
  continuousOn := hcont
  zero_eq := survivalFun_eq_one_of_measure_Iic_eq_zero h0
  strictAntiOn := hanti
  tendsto_atTop := tendsto_survivalFun_atTop μ

end IsStrictPositiveSurvival

/-- The inverse survival function `S⁻¹ : unitInterval → ℝ`, mapping `u ∈ (0, 1]` to the unique
`x ≥ 0` with `S x = u` (and totalized to `0` at `u = 0`). -/
def survivalInv (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S) (u : unitInterval) : ℝ :=
  if hu : 0 < u then
    Classical.choose
      (IsStrictPositiveSurvival.existsUnique_nonneg_eq hS (unitInterval.coe_pos.mpr hu) u.2.2)
  else 0

/-- `survivalInv S hS 0 = 0`. -/
@[simp]
theorem survivalInv_zero (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S) :
    survivalInv S hS 0 = 0 := by
  simp [survivalInv]

/-- `survivalInv S hS u ≥ 0` for all `u : unitInterval`. -/
theorem survivalInv_nonneg (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S) (u : unitInterval) :
    0 ≤ survivalInv S hS u := by
  rw [survivalInv]
  split_ifs with hu
  · exact (Classical.choose_spec
      (IsStrictPositiveSurvival.existsUnique_nonneg_eq hS
        (unitInterval.coe_pos.mpr hu) u.2.2)).1.1
  · exact le_rfl

/-- `S (survivalInv S hS u) = u` for every `0 < u`. -/
theorem apply_survivalInv (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S)
    {u : unitInterval} (hu : 0 < u) :
    S (survivalInv S hS u) = u := by
  rw [survivalInv, dite_eq_left hu]
  exact (Classical.choose_spec
    (IsStrictPositiveSurvival.existsUnique_nonneg_eq hS
      (unitInterval.coe_pos.mpr hu) u.2.2)).1.2

/-- `survivalInv S hS (IsStrictPositiveSurvival.unitOf hS x hx) = x` for every `0 ≤ x`. -/
@[simp]
theorem survivalInv_unitOf (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S)
    {x : ℝ} (hx : 0 ≤ x) :
    survivalInv S hS (IsStrictPositiveSurvival.unitOf hS x hx) = x := by
  have hu : 0 < IsStrictPositiveSurvival.unitOf hS x hx :=
    IsStrictPositiveSurvival.zero_lt_unitOf hS hx
  exact hS.strictAntiOn.injOn (Set.mem_Ici.mpr (survivalInv_nonneg S hS _))
    (Set.mem_Ici.mpr hx) (apply_survivalInv S hS hu)

/-- `survivalInv S hS (projUnit (S x)) = x` for every `0 ≤ x`. -/
theorem survivalInv_projUnit (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S)
    {x : ℝ} (hx : 0 ≤ x) :
    survivalInv S hS (projUnit (S x)) = x := by
  rw [IsStrictPositiveSurvival.projUnit_eq_unitOf hS hx, survivalInv_unitOf]

/-- `survivalInv S hS 1 = 0`. -/
@[simp]
theorem survivalInv_one (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S) :
    survivalInv S hS 1 = 0 := by
  rw [← IsStrictPositiveSurvival.unitOf_zero hS, survivalInv_unitOf]

/-- Strict antitonicity of `survivalInv S hS` on `(0, 1]`. -/
theorem survivalInv_strictAntiOn (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S) :
    StrictAntiOn (survivalInv S hS) (Set.Ioi (0 : unitInterval)) := by
  intro u hu v hv huv
  by_contra! hle
  have hanti := hS.strictAntiOn.antitoneOn
    (Set.mem_Ici.mpr (survivalInv_nonneg S hS u))
    (Set.mem_Ici.mpr (survivalInv_nonneg S hS v)) hle
  rw [apply_survivalInv S hS hu, apply_survivalInv S hS hv] at hanti
  exact huv.not_ge (Subtype.coe_le_coe.mp hanti)

/-! ### 2. Canonical Generator Order Automorphism `h(u) = S(-log u)` -/

private lemma neg_log_nonneg_of_unitInterval (u : unitInterval) :
    0 ≤ -Real.log (u : ℝ) :=
  Left.nonneg_neg_iff.mpr (Real.log_nonpos u.2.1 u.2.2)

/-- The canonical order automorphism `h : unitInterval ≃o unitInterval` associated to a strictly
decreasing survival function `S`, defined by `h(u) = S(-log u)` for `u ∈ (0, 1]` and `h(0) = 0`,
with inverse `h⁻¹(v) = exp(-S⁻¹(v))` (`\label{re-Univ}`). -/
def survivalOrderIso (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S) :
    unitInterval ≃o unitInterval where
  toFun u := if hu : 0 < u then
    IsStrictPositiveSurvival.unitOf hS (-Real.log (u : ℝ)) (neg_log_nonneg_of_unitInterval u)
    else 0
  invFun v := if hv : 0 < v then
    ⟨Real.exp (-survivalInv S hS v), Set.mem_Icc.mpr ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (Left.neg_nonpos_iff.mpr (survivalInv_nonneg S hS v))⟩⟩
    else 0
  left_inv u := by
    by_cases hu : 0 < u
    · dsimp only
      rw [dite_eq_left hu]
      have hpos : 0 < IsStrictPositiveSurvival.unitOf hS (-Real.log (u : ℝ))
          (neg_log_nonneg_of_unitInterval u) :=
        IsStrictPositiveSurvival.zero_lt_unitOf hS _
      rw [dite_eq_left hpos]
      ext
      simp only [survivalInv_unitOf, neg_neg, Real.exp_log (unitInterval.coe_pos.mpr hu)]
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hu) unitInterval.nonneg'
      subst hu0; simp
  right_inv v := by
    by_cases hv : 0 < v
    · dsimp only
      rw [dite_eq_left hv]
      have hexp_pos : (0 : unitInterval) <
          ⟨Real.exp (-survivalInv S hS v), Set.mem_Icc.mpr ⟨(Real.exp_pos _).le,
            Real.exp_le_one_iff.mpr (Left.neg_nonpos_iff.mpr (survivalInv_nonneg S hS v))⟩⟩ :=
        unitInterval.coe_pos.mp (Real.exp_pos _)
      rw [dite_eq_left hexp_pos]
      ext
      simp only [IsStrictPositiveSurvival.coe_unitOf, Real.log_exp, neg_neg,
        apply_survivalInv S hS hv]
    · have hv0 : v = 0 := le_antisymm (not_lt.mp hv) unitInterval.nonneg'
      subst hv0; simp
  map_rel_iff' {u v} := by
    change (if hu : 0 < u then
        IsStrictPositiveSurvival.unitOf hS (-Real.log (u : ℝ)) (neg_log_nonneg_of_unitInterval u)
        else 0) ≤
      (if hv : 0 < v then
        IsStrictPositiveSurvival.unitOf hS (-Real.log (v : ℝ)) (neg_log_nonneg_of_unitInterval v)
        else 0) ↔ u ≤ v
    by_cases hu : 0 < u <;> by_cases hv : 0 < v
    · rw [dite_eq_left hu, dite_eq_left hv]
      change S (-Real.log (u : ℝ)) ≤ S (-Real.log (v : ℝ)) ↔ (u : ℝ) ≤ (v : ℝ)
      rw [hS.strictAntiOn.le_iff_ge
        (Set.mem_Ici.mpr (neg_log_nonneg_of_unitInterval u))
        (Set.mem_Ici.mpr (neg_log_nonneg_of_unitInterval v))]
      simp only [neg_le_neg_iff]
      exact Real.log_le_log_iff (unitInterval.coe_pos.mpr hu) (unitInterval.coe_pos.mpr hv)
    · have hv0 : v = 0 := le_antisymm (not_lt.mp hv) unitInterval.nonneg'
      subst hv0
      rw [dite_eq_left hu, dite_eq_right (lt_irrefl _)]
      exact ⟨fun h ↦ False.elim ((IsStrictPositiveSurvival.zero_lt_unitOf hS _).not_ge h),
        fun h ↦ False.elim (hu.not_ge h)⟩
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hu) unitInterval.nonneg'
      subst hu0
      rw [dite_eq_right (lt_irrefl _), dite_eq_left hv]
      exact ⟨fun _ ↦ unitInterval.nonneg', fun _ ↦ unitInterval.nonneg'⟩
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hu) unitInterval.nonneg'
      have hv0 : v = 0 := le_antisymm (not_lt.mp hv) unitInterval.nonneg'
      subst hu0; subst hv0; simp

/-- `survivalOrderIso S hS 0 = 0`. -/
theorem survivalOrderIso_zero (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S) :
    survivalOrderIso S hS 0 = 0 :=
  unitInterval.orderIso_map_zero _

/-- `survivalOrderIso S hS 1 = 1`. -/
theorem survivalOrderIso_one (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S) :
    survivalOrderIso S hS 1 = 1 :=
  unitInterval.orderIso_map_one _

/-- Pointwise coercion `(survivalOrderIso S hS u : ℝ) = S (-Real.log u)` for `0 < u`. -/
@[simp]
theorem coe_survivalOrderIso_of_pos (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S)
    {u : unitInterval} (hu : 0 < u) :
    (survivalOrderIso S hS u : ℝ) = S (-Real.log (u : ℝ)) := by
  have h1 : survivalOrderIso S hS u =
      IsStrictPositiveSurvival.unitOf hS (-Real.log (u : ℝ))
        (neg_log_nonneg_of_unitInterval u) := dite_eq_left hu
  exact congrArg Subtype.val h1

/-- Evaluation of `survivalOrderIso S hS` at `expNegUnit x` for `0 ≤ x`. -/
@[simp]
theorem coe_survivalOrderIso_expNegUnit (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S)
    {x : ℝ} (hx : 0 ≤ x) :
    (survivalOrderIso S hS (expNegUnit x) : ℝ) = S x := by
  rw [coe_survivalOrderIso_of_pos S hS (expNegUnit_pos x), coe_expNegUnit hx,
    Real.log_exp, neg_neg]

/-- Pointwise coercion of `(survivalOrderIso S hS).symm v` for `0 < v`. -/
@[simp]
theorem coe_survivalOrderIso_symm_of_pos (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S)
    {v : unitInterval} (hv : 0 < v) :
    ((survivalOrderIso S hS).symm v : ℝ) = Real.exp (-survivalInv S hS v) := by
  have h1 : (survivalOrderIso S hS).symm v =
      ⟨Real.exp (-survivalInv S hS v), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (Left.neg_nonpos_iff.mpr (survivalInv_nonneg S hS v))⟩ :=
    dite_eq_left hv
  exact congrArg Subtype.val h1

/-- Identity `-Real.log ((survivalOrderIso S hS).symm v) = survivalInv S hS v` for `0 < v`. -/
theorem neg_log_coe_survivalOrderIso_symm (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S)
    {v : unitInterval} (hv : 0 < v) :
    -Real.log (((survivalOrderIso S hS).symm v : ℝ)) = survivalInv S hS v := by
  rw [coe_survivalOrderIso_symm_of_pos S hS hv, Real.log_exp, neg_neg]

/-! ### 3. Residual Lifetime Survival Functions and Time-Dependent Distortions -/

/-- Univariate residual lifetime survival function `\bar F_{X_t}(x) = \bar F(x + t) / \bar F(t)`
(`\label{survival_one}`, `\label{Kaminsky_one}`). -/
def univariateResidualSurvival (S : ℝ → ℝ) (t x : ℝ) : ℝ :=
  S (x + t) / S t

/-- Definitional unfolding of `univariateResidualSurvival`. -/
theorem univariateResidualSurvival_def (S : ℝ → ℝ) (t x : ℝ) :
    univariateResidualSurvival S t x = S (x + t) / S t := (rfl)

/-- Measure-level bridge: for a probability measure `μ` on `ℝ` with `0 < survivalFun μ t` and
`0 ≤ x`, the conditioned measure `μ[|Set.Ioi t]` satisfies
`survivalFun (μ[|Set.Ioi t]) (x + t) = univariateResidualSurvival (survivalFun μ) t x`. -/
theorem survivalFun_cond_Ioi_eq_univariateResidualSurvival (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {t x : ℝ} (ht : 0 < survivalFun μ t) (hx : 0 ≤ x) :
    survivalFun (μ[|Set.Ioi t]) (x + t) = univariateResidualSurvival (survivalFun μ) t x := by
  have hmeas : MeasurableSet (Set.Ioi t) := measurableSet_Ioi
  have hμt : μ (Set.Ioi t) ≠ 0 := by
    intro h0
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, h0, ENNReal.toReal_zero] at ht
    exact lt_irrefl 0 ht
  have : IsProbabilityMeasure (μ[|Set.Ioi t]) := cond_isProbabilityMeasure hμt
  rw [survivalFun_eq_measureReal_Ioi, univariateResidualSurvival_def,
    survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi,
    measureReal_def, cond_apply hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hinter : Set.Ioi t ∩ Set.Ioi (x + t) = Set.Ioi (x + t) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Ioi, and_iff_right_iff_imp]; intro hz; linarith
  rw [hinter, mul_comm, div_eq_mul_inv, measureReal_def, measureReal_def]

/-- Strong bivariate residual lifetime survival function
`\bar F_{s,t}(x, y) = \bar F(x + s, y + t) / \bar F(s, t)` (`\label{survival_two_strong}`,
`\label{MO_strong}`). -/
def strongBivariateResidualSurvival (S : ℝ → ℝ → ℝ) (s t x y : ℝ) : ℝ :=
  S (x + s) (y + t) / S s t

/-- Definitional unfolding of `strongBivariateResidualSurvival`. -/
theorem strongBivariateResidualSurvival_def (S : ℝ → ℝ → ℝ) (s t x y : ℝ) :
    strongBivariateResidualSurvival S s t x y = S (x + s) (y + t) / S s t := (rfl)

/-- Weak bivariate residual lifetime survival function
`\bar F_t(x, y) = \bar F(x + t, y + t) / \bar F(t, t)` (`\label{survival_two_weak}`,
`\label{MO_weak}`). -/
def weakBivariateResidualSurvival (S : ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  S (x + t) (y + t) / S t t

/-- Definitional unfolding of `weakBivariateResidualSurvival`. -/
theorem weakBivariateResidualSurvival_def (S : ℝ → ℝ → ℝ) (t x y : ℝ) :
    weakBivariateResidualSurvival S t x y = S (x + t) (y + t) / S t t := (rfl)

/-- The **time-dependent distortion** `h_t(x) = h(e^{-t} x) / h(e^{-t})` on `unitInterval`
(`Remark \ref{conditional_PLMP}`, `\label{t_dep_dist}`), defined for any generator order
automorphism `h : unitInterval ≃o unitInterval` and time `t : ℝ`. -/
def timeDistortion (h : unitInterval ≃o unitInterval) (t : ℝ) : unitInterval ≃o unitInterval where
  toFun u :=
    let ct := expNegUnit t
    let num : unitInterval := ⟨(ct : ℝ) * (u : ℝ), unitInterval.mul_mem ct.2 u.2⟩
    let hct_pos : 0 < (h ct : ℝ) :=
      unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t))
    have hnum_le : (h num : ℝ) ≤ (h ct : ℝ) := by
      refine Subtype.coe_le_coe.mpr (h.monotone ?_)
      change (ct : ℝ) * (u : ℝ) ≤ (ct : ℝ)
      exact mul_le_of_le_one_right ct.2.1 u.2.2
    ⟨(h num : ℝ) / (h ct : ℝ), div_nonneg (h num).2.1 hct_pos.le,
      (div_le_one hct_pos).mpr hnum_le⟩
  invFun v :=
    let ct := expNegUnit t
    let prod : unitInterval := ⟨(h ct : ℝ) * (v : ℝ), unitInterval.mul_mem (h ct).2 v.2⟩
    have hct_pos : 0 < (ct : ℝ) := unitInterval.coe_pos.mpr (expNegUnit_pos t)
    have hsymm_le : (h.symm prod : ℝ) ≤ (ct : ℝ) := by
      have hle : prod ≤ h ct := by
        change (h ct : ℝ) * (v : ℝ) ≤ (h ct : ℝ)
        exact mul_le_of_le_one_right (h ct).2.1 v.2.2
      have := h.symm.monotone hle
      rwa [h.symm_apply_apply] at this
    ⟨(h.symm prod : ℝ) / (ct : ℝ), div_nonneg (h.symm prod).2.1 hct_pos.le,
      (div_le_one hct_pos).mpr hsymm_le⟩
  left_inv u := by
    have hct_ne : (expNegUnit t : ℝ) ≠ 0 :=
      (unitInterval.coe_pos.mpr (expNegUnit_pos t)).ne'
    have hhct_ne : (h (expNegUnit t) : ℝ) ≠ 0 :=
      (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t))).ne'
    ext
    have harg : (⟨(h (expNegUnit t) : ℝ) *
        ((h ⟨(expNegUnit t : ℝ) * (u : ℝ),
          unitInterval.mul_mem (expNegUnit t).2 u.2⟩ : ℝ) / (h (expNegUnit t) : ℝ)),
        unitInterval.mul_mem (h (expNegUnit t)).2
          ⟨div_nonneg (h _).2.1 (h (expNegUnit t)).2.1,
            (div_le_one (unitInterval.coe_pos.mpr
              ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t)))).mpr
              (Subtype.coe_le_coe.mpr (h.monotone
                (Subtype.coe_le_coe.mp
                  (mul_le_of_le_one_right (expNegUnit t).2.1 u.2.2))))⟩⟩ : unitInterval) =
        h ⟨(expNegUnit t : ℝ) * (u : ℝ), unitInterval.mul_mem (expNegUnit t).2 u.2⟩ := by
      ext; exact mul_div_cancel₀ _ hhct_ne
    change (h.symm _ : ℝ) / (expNegUnit t : ℝ) = (u : ℝ)
    rw [harg, h.symm_apply_apply]
    exact mul_div_cancel_left₀ _ hct_ne
  right_inv v := by
    have hct_ne : (expNegUnit t : ℝ) ≠ 0 :=
      (unitInterval.coe_pos.mpr (expNegUnit_pos t)).ne'
    have hhct_ne : (h (expNegUnit t) : ℝ) ≠ 0 :=
      (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t))).ne'
    ext
    have harg : (⟨(expNegUnit t : ℝ) *
        ((h.symm ⟨(h (expNegUnit t) : ℝ) * (v : ℝ),
          unitInterval.mul_mem (h (expNegUnit t)).2 v.2⟩ : ℝ) / (expNegUnit t : ℝ)),
        unitInterval.mul_mem (expNegUnit t).2
          ⟨div_nonneg (h.symm _).2.1 (expNegUnit t).2.1,
            (div_le_one (unitInterval.coe_pos.mpr (expNegUnit_pos t))).mpr
              (by
                have hle : (⟨(h (expNegUnit t) : ℝ) * (v : ℝ),
                    unitInterval.mul_mem (h (expNegUnit t)).2 v.2⟩ : unitInterval) ≤
                    h (expNegUnit t) :=
                  Subtype.coe_le_coe.mp
                    (mul_le_of_le_one_right (h (expNegUnit t)).2.1 v.2.2)
                have hm := h.symm.monotone hle
                rwa [h.symm_apply_apply] at hm)⟩⟩ : unitInterval) =
        h.symm ⟨(h (expNegUnit t) : ℝ) * (v : ℝ),
          unitInterval.mul_mem (h (expNegUnit t)).2 v.2⟩ := by
      ext; exact mul_div_cancel₀ _ hct_ne
    change (h _ : ℝ) / (h (expNegUnit t) : ℝ) = (v : ℝ)
    rw [harg, h.apply_symm_apply]
    exact mul_div_cancel_left₀ _ hhct_ne
  map_rel_iff' {u₁ u₂} := by
    let ct := expNegUnit t
    have hct_pos : 0 < (ct : ℝ) := unitInterval.coe_pos.mpr (expNegUnit_pos t)
    have hhct_pos : 0 < (h ct : ℝ) :=
      unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h).mpr (expNegUnit_pos t))
    change (h ⟨(ct : ℝ) * (u₁ : ℝ), _⟩ : ℝ) / (h ct : ℝ) ≤
        (h ⟨(ct : ℝ) * (u₂ : ℝ), _⟩ : ℝ) / (h ct : ℝ) ↔
      (u₁ : ℝ) ≤ (u₂ : ℝ)
    rw [div_le_div_iff_of_pos_right hhct_pos, Subtype.coe_le_coe, h.le_iff_le]
    change (ct : ℝ) * (u₁ : ℝ) ≤ (ct : ℝ) * (u₂ : ℝ) ↔ (u₁ : ℝ) ≤ (u₂ : ℝ)
    exact mul_le_mul_iff_right₀ hct_pos

/-- Pointwise coercion of `timeDistortion h t u`. -/
@[simp]
theorem coe_timeDistortion (h : unitInterval ≃o unitInterval) (t : ℝ) (u : unitInterval) :
    (timeDistortion h t u : ℝ) =
      (h (expNegUnit t * u) : ℝ) / (h (expNegUnit t) : ℝ) := (rfl)

/-- At `t = 0`, `timeDistortion h 0 = h`. -/
@[simp]
theorem timeDistortion_zero (h : unitInterval ≃o unitInterval) :
    timeDistortion h 0 = h := by
  ext u
  rw [coe_timeDistortion h 0 u, expNegUnit_zero, one_mul,
    unitInterval.orderIso_map_one, Set.Icc.coe_one, div_one]

/-- Pointwise coercion of `(timeDistortion h t).symm v` for `0 ≤ t`. -/
@[simp]
theorem coe_timeDistortion_symm (h : unitInterval ≃o unitInterval) {t : ℝ} (ht : 0 ≤ t)
    (v : unitInterval) :
    ((timeDistortion h t).symm v : ℝ) =
      ((h.symm (h (expNegUnit t) * v) : ℝ)) / Real.exp (-t) := by
  change ((h.symm (h (expNegUnit t) * v) : ℝ)) / (expNegUnit t : ℝ) = _
  rw [coe_expNegUnit ht]

/-- For `h = survivalOrderIso S hS` and `0 ≤ t`, `d_t(u) = h_t(h⁻¹(u))` coincides with
`u ↦ S(t + S⁻¹(u)) / S(t)` (`Remark \ref{re-Univ}`, `\label{d}`). -/
theorem timeDistortion_survivalOrderIso_symm (S : ℝ → ℝ) (hS : IsStrictPositiveSurvival S)
    {t : ℝ} (ht : 0 ≤ t) (u : unitInterval) :
    (timeDistortion (survivalOrderIso S hS) t ((survivalOrderIso S hS).symm u) : ℝ) =
      if 0 < u then S (t + survivalInv S hS u) / S t else 0 := by
  rw [coe_timeDistortion (survivalOrderIso S hS) t,
    coe_survivalOrderIso_expNegUnit S hS ht]
  by_cases hu : 0 < u
  · rw [ite_eq_left hu]
    have hsymm_pos : 0 < (survivalOrderIso S hS).symm u :=
      (unitInterval.orderIso_pos_iff (survivalOrderIso S hS).symm).mpr hu
    have hprod_pos : 0 < expNegUnit t * (survivalOrderIso S hS).symm u :=
      unitInterval.coe_pos.mp (mul_pos (unitInterval.coe_pos.mpr (expNegUnit_pos t))
        (unitInterval.coe_pos.mpr hsymm_pos))
    rw [coe_survivalOrderIso_of_pos S hS hprod_pos]
    congr 1
    have hcoe : ((expNegUnit t * (survivalOrderIso S hS).symm u : unitInterval) : ℝ) =
        Real.exp (-t) * ((survivalOrderIso S hS).symm u : ℝ) := by
      simp [coe_expNegUnit ht]
    rw [hcoe, Real.log_mul (Real.exp_pos _).ne' (unitInterval.coe_pos.mpr hsymm_pos).ne',
      Real.log_exp]
    have hinv : -Real.log (((survivalOrderIso S hS).symm u : ℝ)) = survivalInv S hS u :=
      neg_log_coe_survivalOrderIso_symm S hS hu
    congr 1
    linarith
  · have hu0 : u = 0 := le_antisymm (not_lt.mp hu) unitInterval.nonneg'
    subst hu0
    simp

/-! ### 4. Classical Weak Marshall–Olkin Survival Family and Cauchy Additive Lemma -/

/-- Classical bivariate weak lack-of-memory property (`\label{weak standard equation}`):
`G(x + t, y + t) = G(x, y) * G(t, t)` for all `x, y, t ≥ 0`. -/
def SatisfiesWeakLmp (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x y t : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ t → G (x + t) (y + t) = G x y * G t t

/-- Unfolding characterization of `SatisfiesWeakLmp`. -/
theorem satisfiesWeakLmp_iff (G : ℝ → ℝ → ℝ) :
    SatisfiesWeakLmp G ↔
      ∀ ⦃x y t : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ t → G (x + t) (y + t) = G x y * G t t :=
  Iff.rfl

/-- Marshall–Olkin piecewise weak lack-of-memory survival function (`\label{PWBLMP_eq}`):
`exp(-λ y) * G₁(x - y)` for `x ≥ y ≥ 0` and `exp(-λ x) * G₂(y - x)` for `0 ≤ x < y`. -/
def weakLmpSurvival (lam : ℝ) (G₁ G₂ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y ≤ x then Real.exp (-lam * y) * G₁ (x - y)
  else Real.exp (-lam * x) * G₂ (y - x)

/-- `weakLmpSurvival lam G₁ G₂` satisfies `SatisfiesWeakLmp` whenever `G₁ 0 = 1`. -/
theorem satisfiesWeakLmp_weakLmpSurvival {lam : ℝ} {G₁ G₂ : ℝ → ℝ}
    (hG₁ : G₁ 0 = 1) :
    SatisfiesWeakLmp (weakLmpSurvival lam G₁ G₂) := by
  intro x y t hx hy ht
  have hdiag : weakLmpSurvival lam G₁ G₂ t t = Real.exp (-lam * t) := by
    simp [weakLmpSurvival, hG₁]
  rw [hdiag]
  by_cases hyx : y ≤ x
  · have hyxt : y + t ≤ x + t := add_le_add_left hyx t
    simp only [weakLmpSurvival, hyx, hyxt, ↓reduceIte, add_sub_add_right_eq_sub]
    have hexp : Real.exp (-lam * (y + t)) = Real.exp (-lam * y) * Real.exp (-lam * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  · have hyxt : ¬(y + t ≤ x + t) := fun h ↦ hyx (le_of_add_le_add_right h)
    simp only [weakLmpSurvival, hyx, hyxt, ↓reduceIte, add_sub_add_right_eq_sub]
    have hexp : Real.exp (-lam * (x + t)) = Real.exp (-lam * x) * Real.exp (-lam * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring

/-- Cauchy's additive functional equation on `[0, ∞)` for monotone functions: any monotone
function `f : ℝ → ℝ` on `[0, ∞)` satisfying `f(x + y) = f(x) + f(y)` for all `x, y ≥ 0`
is linear `f(z) = f(1) * z` on `[0, ∞)`. -/
theorem cauchy_add_on_Ici_of_monotone {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Ici 0))
    (hadd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) :
    ∀ ⦃z : ℝ⦄, 0 ≤ z → f z = f 1 * z := by
  have hf0 : f 0 = 0 := by
    have h0 := hadd le_rfl le_rfl
    rw [add_zero] at h0
    linarith
  have hfnat : ∀ (n : ℕ) {z : ℝ}, 0 ≤ z → f (n * z) = n * f z := by
    intro n
    induction n with
    | zero => intro z _; simp [hf0]
    | succ n ih =>
      intro z hz
      have h1 : ((n + 1 : ℕ) : ℝ) * z = (n : ℝ) * z + z := by push_cast; ring
      rw [h1, hadd (mul_nonneg (Nat.cast_nonneg n) hz) hz, ih hz]
      push_cast; ring
  have hfrat : ∀ (p q : ℕ), 0 < q → f ((p : ℝ) / q) = f 1 * ((p : ℝ) / q) := by
    intro p q hq
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hnonneg : 0 ≤ (p : ℝ) / q := div_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)
    have h1 := hfnat q hnonneg
    have h2 : (q : ℝ) * ((p : ℝ) / q) = (p : ℝ) * 1 := by field_simp [hq_ne]
    rw [h2, hfnat p zero_le_one] at h1
    have h3 : (q : ℝ) * f ((p : ℝ) / q) = (q : ℝ) * (f 1 * ((p : ℝ) / q)) := by
      calc (q : ℝ) * f ((p : ℝ) / q) = (p : ℝ) * f 1 := h1.symm
        _ = (q : ℝ) * (f 1 * ((p : ℝ) / q)) := by field_simp [hq_ne]
    exact mul_left_cancel₀ hq_ne h3
  have hf1_nn : 0 ≤ f 1 := by
    rw [← hf0]
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  intro z hz
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / ε)
    have hn_pos : 0 < n := by
      by_contra! h0
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
      subst hn0; simp only [Nat.cast_zero] at hn
      linarith [div_nonneg hf1_nn hε.le]
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let k : ℕ := Nat.floor (z * n)
    have hk_le : (k : ℝ) ≤ z * n := Nat.floor_le (mul_nonneg hz hn_real.le)
    have hlt_k : z * n < ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add_one]
      exact Nat.lt_floor_add_one (z * n)
    have hz_le : z ≤ ((k + 1 : ℕ) : ℝ) / n := (le_div_iff₀ hn_real).mpr hlt_k.le
    have hk_le' : (k : ℝ) / n ≤ z := (div_le_iff₀ hn_real).mpr hk_le
    have hmono_z := hmono (Set.mem_Ici.mpr hz)
      (Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg _) hn_real.le)) hz_le
    rw [hfrat (k + 1) n hn_pos] at hmono_z
    have hstep : f 1 * (((k + 1 : ℕ) : ℝ) / n) = f 1 * ((k : ℝ) / n) + f 1 / n := by
      push_cast; field_simp [hn_real.ne']
    have hdiff_lt : f 1 / n < ε := by
      rw [div_lt_iff₀ hn_real]
      have h1 : f 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
      linarith
    calc f z ≤ f 1 * ((k : ℝ) / n) + f 1 / n := by linarith
      _ ≤ f 1 * z + ε := add_le_add (mul_le_mul_of_nonneg_left hk_le' hf1_nn) hdiff_lt.le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / ε)
    have hn_pos : 0 < n := by
      by_contra! h0
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
      subst hn0; simp only [Nat.cast_zero] at hn
      linarith [div_nonneg hf1_nn hε.le]
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let k : ℕ := Nat.floor (z * n)
    have hk_le : (k : ℝ) ≤ z * n := Nat.floor_le (mul_nonneg hz hn_real.le)
    have hlt_k : z * n < ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add_one]
      exact Nat.lt_floor_add_one (z * n)
    have hz_le : z ≤ ((k + 1 : ℕ) : ℝ) / n := (le_div_iff₀ hn_real).mpr hlt_k.le
    have hk_le' : (k : ℝ) / n ≤ z := (div_le_iff₀ hn_real).mpr hk_le
    have hmono_z := hmono (Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg _) hn_real.le))
      (Set.mem_Ici.mpr hz) hk_le'
    rw [hfrat k n hn_pos] at hmono_z
    have hstep : f 1 * (((k + 1 : ℕ) : ℝ) / n) = f 1 * ((k : ℝ) / n) + f 1 / n := by
      push_cast; field_simp [hn_real.ne']
    have hdiff_lt : f 1 / n < ε := by
      rw [div_lt_iff₀ hn_real]
      have h1 : f 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
      linarith
    calc f 1 * z ≤ f 1 * (((k + 1 : ℕ) : ℝ) / n) :=
          mul_le_mul_of_nonneg_left hz_le hf1_nn
      _ = f 1 * ((k : ℝ) / n) + f 1 / n := hstep
      _ ≤ f z + ε := add_le_add hmono_z hdiff_lt.le

/-- Continuity extends the 2-increasing (rectangle-volume nonnegativity) property from strictly
positive open-interior rectangles to all rectangles in `unitInterval × unitInterval`. -/
theorem rectVol_nonneg_of_continuous_of_pos (f : unitInterval → unitInterval → ℝ)
    (hcont : Continuous (Function.uncurry f))
    (hpos : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, 0 < u₁ → u₁ < u₂ → 0 < v₁ → v₁ < v₂ →
      0 ≤ f u₂ v₂ - f u₂ v₁ - f u₁ v₂ + f u₁ v₁)
    ⦃u₁ u₂ v₁ v₂ : unitInterval⦄ (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ f u₂ v₂ - f u₂ v₁ - f u₁ v₂ + f u₁ v₁ := by
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · linarith
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · linarith
  have ht_pos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := fun n ↦ inv_pos.mpr (by positivity)
  have ht_lt : ∀ n : ℕ, ((n : ℝ) + 2)⁻¹ < 1 := fun n ↦ inv_lt_one_of_one_lt₀ (by linarith)
  let a : ℕ → unitInterval := fun n ↦
    ⟨(1 - ((n : ℝ) + 2)⁻¹) * (u₁ : ℝ) + ((n : ℝ) + 2)⁻¹ * (u₂ : ℝ),
      ⟨by nlinarith [u₁.2.1, u₂.2.1, ht_pos n, ht_lt n],
       by nlinarith [u₁.2.2, u₂.2.2, ht_pos n, ht_lt n]⟩⟩
  let b : ℕ → unitInterval := fun n ↦
    ⟨(1 - ((n : ℝ) + 2)⁻¹) * (v₁ : ℝ) + ((n : ℝ) + 2)⁻¹ * (v₂ : ℝ),
      ⟨by nlinarith [v₁.2.1, v₂.2.1, ht_pos n, ht_lt n],
       by nlinarith [v₁.2.2, v₂.2.2, ht_pos n, ht_lt n]⟩⟩
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    rw [← unitInterval.coe_pos]
    have hu2 : (0 : ℝ) < (u₂ : ℝ) := lt_of_le_of_lt u₁.2.1 (Subtype.coe_lt_coe.mpr hu_lt)
    nlinarith [u₁.2.1, ht_pos n, ht_lt n]
  have ha_lt : ∀ n : ℕ, a n < u₂ := fun n ↦ by
    rw [← Subtype.coe_lt_coe]
    have hlt : (u₁ : ℝ) < (u₂ : ℝ) := Subtype.coe_lt_coe.mpr hu_lt
    nlinarith [ht_pos n, ht_lt n]
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ by
    rw [← unitInterval.coe_pos]
    have hv2 : (0 : ℝ) < (v₂ : ℝ) := lt_of_le_of_lt v₁.2.1 (Subtype.coe_lt_coe.mpr hv_lt)
    nlinarith [v₁.2.1, ht_pos n, ht_lt n]
  have hb_lt : ∀ n : ℕ, b n < v₂ := fun n ↦ by
    rw [← Subtype.coe_lt_coe]
    have hlt : (v₁ : ℝ) < (v₂ : ℝ) := Subtype.coe_lt_coe.mpr hv_lt
    nlinarith [ht_pos n, ht_lt n]
  have ht_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_tend : Tendsto a atTop (𝓝 u₁) := by
    rw [tendsto_subtype_rng]
    have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub ht_tend).mul
      (tendsto_const_nhds (x := (u₁ : ℝ)))).add
      (ht_tend.mul (tendsto_const_nhds (x := (u₂ : ℝ))))
    simpa using h
  have hb_tend : Tendsto b atTop (𝓝 v₁) := by
    rw [tendsto_subtype_rng]
    have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub ht_tend).mul
      (tendsto_const_nhds (x := (v₁ : ℝ)))).add
      (ht_tend.mul (tendsto_const_nhds (x := (v₂ : ℝ))))
    simpa using h
  have hf_tend : Tendsto
      (fun n ↦ f u₂ v₂ - f u₂ (b n) - f (a n) v₂ + f (a n) (b n))
      atTop (𝓝 (f u₂ v₂ - f u₂ v₁ - f u₁ v₂ + f u₁ v₁)) := by
    have h1 : Tendsto (fun n ↦ f u₂ (b n)) atTop (𝓝 (f u₂ v₁)) :=
      (hcont.tendsto (u₂, v₁)).comp (tendsto_const_nhds.prodMk_nhds hb_tend)
    have h2 : Tendsto (fun n ↦ f (a n) v₂) atTop (𝓝 (f u₁ v₂)) :=
      (hcont.tendsto (u₁, v₂)).comp (ha_tend.prodMk_nhds tendsto_const_nhds)
    have h3 : Tendsto (fun n ↦ f (a n) (b n)) atTop (𝓝 (f u₁ v₁)) :=
      (hcont.tendsto (u₁, v₁)).comp (ha_tend.prodMk_nhds hb_tend)
    exact ((tendsto_const_nhds.sub h1).sub h2).add h3
  exact ge_of_tendsto' hf_tend fun n ↦ hpos (ha_pos n) (ha_lt n) (hb_pos n) (hb_lt n)

end Papers.arxiv_2508_05079
