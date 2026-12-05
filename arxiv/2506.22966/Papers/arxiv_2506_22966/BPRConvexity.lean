module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jamróz and Rafał Kucharski,
   "Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet
   assignment theory", arXiv:2506.22966 (v1), https://arxiv.org/abs/2506.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_22966.Convexity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# BPR Link Delays, Second-Derivative Formulas, and Fleet Convexity Regimes

This module derives first- and second-derivative formulas for the single-link myopic fleet
objective and characterizes global, feasible-line, and local convexity and concavity regimes for
affine, quadratic, and general Bureau of Public Roads (BPR) link delay functions.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».hasDerivAt_singleLinkObj`, `hasDerivAt_deriv_singleLinkObj`,
  `deriv_deriv_singleLinkObj`: first and second derivatives of `singleLinkObj`.
* `Papers.«arxiv-2506.22966».affineBPR`, `deriv_deriv_singleLinkObj_affineBPR`,
  `strictConvexOn_singleLinkObj_affineBPR`, `strictConvexOn_fleetObj_affineBPR`: affine BPR delay
  and global strict convexity for `0 < lamCRV`.
* `Papers.«arxiv-2506.22966».quadBPR`, `deriv_deriv_singleLinkObj_quadBPR`,
  `convexOn_singleLinkObj_quadBPR_iff`, `convexOn_singleLinkObj_quadBPR_disruptive`,
  `not_convexOn_singleLinkObj_quadBPR_quarter`, `not_concaveOn_singleLinkObj_quadBPR_quarter`,
  `deriv_deriv_fleetObj_quadBPR_line`, `convexOn_fleetObj_quadBPR_line`: quadratic BPR delay,
  exact global convexity threshold, disruptive neither-convex-nor-concave regime, and two-route
  feasible-line convexity.
* `Papers.«arxiv-2506.22966».bprDelay`, `deriv_deriv_singleLinkObj_bprDelay`,
  `strictConvexOn_singleLinkObj_bprDelay`, `strictConvexOn_fleetObj_bprDelay`,
  `strictConvexOn_fleetObj_bprDelay_quartic`, `deriv_deriv_singleLinkObj_bprDelay_pos_iff`,
  `bprDelay_local_bound_nonpos`, `bprDelay_quartic_half_threshold_counterexample`,
  `bprDelay_unnegated_local_convexity_counterexample`: general power-law BPR delay, global and
  local convexity regimes, and counterexamples to the unadjusted quartic and local thresholds.

## Source correspondence

Formalizes Proposition 11(iii) (`\label{Prop_foil}`), Remark `\label{Rem_mismatch}`(iv), and
Appendix B (`\label{Sec_convconc}`, `\label{eq_convlambda}`) of `arXiv:2506.22966v1` under standard
Lean axioms:

* Proposition 11(iii) and Appendix B (`\label{Sec_convconc}`, `\label{eq_convlambda}`):
  `deriv_deriv_singleLinkObj`, `deriv_deriv_singleLinkObj_affineBPR`,
  `strictConvexOn_fleetObj_affineBPR`, `deriv_deriv_singleLinkObj_quadBPR`,
  `convexOn_singleLinkObj_quadBPR_iff`, `deriv_deriv_fleetObj_quadBPR_line`,
  `convexOn_fleetObj_quadBPR_line`, `deriv_deriv_singleLinkObj_bprDelay`,
  `strictConvexOn_fleetObj_bprDelay`, `strictConvexOn_fleetObj_bprDelay_quartic`,
  `deriv_deriv_singleLinkObj_bprDelay_pos_iff`, `bprDelay_local_bound_nonpos`.
* Remark `\label{Rem_mismatch}`(iv): `not_convexOn_singleLinkObj_quadBPR_quarter`,
  `not_concaveOn_singleLinkObj_quadBPR_quarter`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology

/-! ### 1. Second derivatives of the single-link fleet objective -/

section SingleLinkDerivatives

/-- First derivative of `φ ↦ singleLinkObj lamHDV lamCRV τ η φ` at `φ` when `τ` has derivative
`τ'` at `η + φ`. -/
theorem hasDerivAt_singleLinkObj (lamHDV lamCRV : ℝ) {τ : ℝ → ℝ} {η φ τ' : ℝ}
    (hτ : HasDerivAt τ τ' (η + φ)) :
    HasDerivAt (singleLinkObj lamHDV lamCRV τ η)
      (lamCRV * τ (η + φ) + (lamHDV * η + lamCRV * φ) * τ') φ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ lamHDV * η + lamCRV * x) lamCRV φ := by
    simpa using ((hasDerivAt_id φ).const_mul lamCRV).const_add (lamHDV * η)
  have hshift : HasDerivAt (fun x : ℝ ↦ τ (η + x)) τ' φ := by
    have hs : HasDerivAt (fun x : ℝ ↦ η + x) 1 φ := by simpa using (hasDerivAt_id φ).const_add η
    simpa [Function.comp_def, mul_one] using hτ.comp φ hs
  exact hlin.mul hshift

/-- Second derivative of `φ ↦ singleLinkObj lamHDV lamCRV τ η φ` at `φ` when `τ` is differentiable
on a neighborhood of `η + φ` and `deriv τ` is differentiable at `η + φ`. -/
theorem hasDerivAt_deriv_singleLinkObj (lamHDV lamCRV : ℝ) {τ : ℝ → ℝ} {η φ : ℝ}
    (hτ₁ : ∀ᶠ y in 𝓝 (η + φ), DifferentiableAt ℝ τ y)
    (hτ₂ : DifferentiableAt ℝ (deriv τ) (η + φ)) :
    HasDerivAt (deriv (singleLinkObj lamHDV lamCRV τ η))
      (2 * lamCRV * deriv τ (η + φ) + (lamHDV * η + lamCRV * φ) * deriv (deriv τ) (η + φ)) φ := by
  have hτ_near := (continuousAt_const.add continuousAt_id).eventually hτ₁
  have heq : deriv (singleLinkObj lamHDV lamCRV τ η) =ᶠ[𝓝 φ]
      fun x ↦ lamCRV * τ (η + x) + (lamHDV * η + lamCRV * x) * deriv τ (η + x) := by
    filter_upwards [hτ_near] with x hx
    exact (hasDerivAt_singleLinkObj lamHDV lamCRV hx.hasDerivAt).deriv
  have hs : HasDerivAt (fun x : ℝ ↦ η + x) 1 φ := by simpa using (hasDerivAt_id φ).const_add η
  have hd_τ : HasDerivAt (fun x : ℝ ↦ τ (η + x)) (deriv τ (η + φ)) φ := by
    simpa [Function.comp_def, mul_one] using hτ₁.self_of_nhds.hasDerivAt.comp φ hs
  have hd_τ' : HasDerivAt (fun x : ℝ ↦ deriv τ (η + x)) (deriv (deriv τ) (η + φ)) φ := by
    simpa [Function.comp_def, mul_one] using hτ₂.hasDerivAt.comp φ hs
  have hd_lin : HasDerivAt (fun x : ℝ ↦ lamHDV * η + lamCRV * x) lamCRV φ := by
    simpa using ((hasDerivAt_id φ).const_mul lamCRV).const_add (lamHDV * η)
  have hd_all : HasDerivAt
      (fun x ↦ lamCRV * τ (η + x) + (lamHDV * η + lamCRV * x) * deriv τ (η + x))
      (2 * lamCRV * deriv τ (η + φ) + (lamHDV * η + lamCRV * φ) * deriv (deriv τ) (η + φ)) φ := by
    convert (hd_τ.const_mul lamCRV).add (hd_lin.mul hd_τ') using 1; ring
  exact hd_all.congr_of_eventuallyEq heq

/-- Closed-form second derivative of `singleLinkObj lamHDV lamCRV τ η` at `φ`. -/
theorem deriv_deriv_singleLinkObj (lamHDV lamCRV : ℝ) {τ : ℝ → ℝ} {η φ : ℝ}
    (hτ₁ : ∀ᶠ y in 𝓝 (η + φ), DifferentiableAt ℝ τ y)
    (hτ₂ : DifferentiableAt ℝ (deriv τ) (η + φ)) :
    deriv (deriv (singleLinkObj lamHDV lamCRV τ η)) φ =
      2 * lamCRV * deriv τ (η + φ) + (lamHDV * η + lamCRV * φ) * deriv (deriv τ) (η + φ) :=
  (hasDerivAt_deriv_singleLinkObj lamHDV lamCRV hτ₁ hτ₂).deriv

end SingleLinkDerivatives

/-! ### 2. Affine and quadratic BPR convexity and concavity regimes -/

section AffineAndQuadraticBPR

/-- Affine link delay function `affineBPR x = 1 + x`. -/
def affineBPR (x : ℝ) : ℝ := 1 + x

/-- Unapplied defining equation for `affineBPR`. -/
theorem affineBPR_def : affineBPR = fun x : ℝ ↦ 1 + x := rfl

/-- Evaluation formula for `affineBPR`. -/
@[simp, grind =] theorem affineBPR_apply (x : ℝ) : affineBPR x = 1 + x := rfl

/-- Exact second derivative of `singleLinkObj lamHDV lamCRV affineBPR η` is `2 * lamCRV`. -/
theorem deriv_deriv_singleLinkObj_affineBPR (lamHDV lamCRV η φ : ℝ) :
    deriv (deriv (singleLinkObj lamHDV lamCRV affineBPR η)) φ = 2 * lamCRV := by
  have h1 : ∀ y : ℝ, HasDerivAt affineBPR 1 y := fun y ↦ by
    change HasDerivAt (fun x : ℝ ↦ 1 + x) 1 y; simpa using (hasDerivAt_id y).const_add 1
  have h2 : HasDerivAt (deriv affineBPR) 0 (η + φ) := by
    rw [show deriv affineBPR = fun _ ↦ (1 : ℝ) from funext fun y ↦ (h1 y).deriv]
    exact hasDerivAt_const (η + φ) 1
  rw [deriv_deriv_singleLinkObj lamHDV lamCRV
    (Filter.Eventually.of_forall fun y ↦ (h1 y).differentiableAt) h2.differentiableAt,
    (h1 (η + φ)).deriv, h2.deriv]; ring

/-- For `0 < lamCRV`, `singleLinkObj lamHDV lamCRV affineBPR η` is strictly convex on
`Set.Ici 0`. -/
theorem strictConvexOn_singleLinkObj_affineBPR {lamHDV lamCRV : ℝ} (hCRV : 0 < lamCRV) (η : ℝ) :
    StrictConvexOn ℝ (Set.Ici 0) (singleLinkObj lamHDV lamCRV affineBPR η) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ici 0) ?_ fun φ _ ↦ ?_
  · exact ((continuous_const.add (continuous_const.mul continuous_id)).mul
      (continuous_const.add (continuous_const.add continuous_id))).continuousOn
  · change 0 < deriv (deriv (singleLinkObj lamHDV lamCRV affineBPR η)) φ
    rw [deriv_deriv_singleLinkObj_affineBPR]; linarith

/-- For `0 < lamCRV`, the affine link-space fleet objective is strictly convex on
`{φ | IsNonnegFlow φ}` for every `η` and `lamHDV`. -/
theorem strictConvexOn_fleetObj_affineBPR {A : Type*} [Fintype A]
    {lamHDV lamCRV : ℝ} (hCRV : 0 < lamCRV) (η : EuclideanSpace ℝ A) :
    StrictConvexOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV (indepLinkDelayVec fun _ ↦ affineBPR) η) :=
  strictConvexOn_fleetObj_indepLinkDelayVec_of_single lamHDV lamCRV (fun _ ↦ affineBPR) η
    fun α ↦ strictConvexOn_singleLinkObj_affineBPR hCRV (η.ofLp α)

/-- Quadratic BPR delay function `quadBPR x = 1 + x ^ 2`. -/
def quadBPR (x : ℝ) : ℝ := 1 + x ^ 2

/-- Unapplied defining equation for `quadBPR`. -/
theorem quadBPR_def : quadBPR = fun x : ℝ ↦ 1 + x ^ 2 := rfl

/-- Evaluation formula for `quadBPR`. -/
@[simp, grind =] theorem quadBPR_apply (x : ℝ) : quadBPR x = 1 + x ^ 2 := rfl

private lemma hasDerivAt_quadBPR (y : ℝ) : HasDerivAt quadBPR (2 * y) y := by
  change HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * y) y
  simpa [pow_one] using (hasDerivAt_pow 2 y).const_add 1

/-- Exact second derivative of `singleLinkObj lamHDV lamCRV quadBPR η` at `φ`. -/
theorem deriv_deriv_singleLinkObj_quadBPR (lamHDV lamCRV η φ : ℝ) :
    deriv (deriv (singleLinkObj lamHDV lamCRV quadBPR η)) φ =
      (4 * lamCRV + 2 * lamHDV) * η + 6 * lamCRV * φ := by
  have hd : deriv quadBPR = fun y ↦ 2 * y := funext fun y ↦ (hasDerivAt_quadBPR y).deriv
  have h2 : HasDerivAt (deriv quadBPR) 2 (η + φ) := by
    rw [hd]; simpa using (hasDerivAt_id (η + φ)).const_mul 2
  rw [deriv_deriv_singleLinkObj lamHDV lamCRV
    (Filter.Eventually.of_forall fun y ↦ (hasDerivAt_quadBPR y).differentiableAt)
    h2.differentiableAt]
  rw [(hasDerivAt_quadBPR (η + φ)).deriv, h2.deriv]
  ring

/-- Nonnegativity of the quadratic single-link second derivative over `η ≥ 0, φ ≥ 0` is equivalent
to `0 ≤ lamCRV ∧ -2 * lamCRV ≤ lamHDV`. -/
theorem quadBPR_deriv2_nonneg_iff {lamHDV lamCRV : ℝ} :
    (∀ η ≥ 0, ∀ φ ≥ 0, 0 ≤ (4 * lamCRV + 2 * lamHDV) * η + 6 * lamCRV * φ) ↔
      0 ≤ lamCRV ∧ -2 * lamCRV ≤ lamHDV := by
  constructor
  · intro h
    have h1 := h 0 le_rfl 1 (by norm_num)
    have h2 := h 1 (by norm_num) 0 le_rfl
    constructor <;> linarith
  · rintro ⟨hCRV, hHDV⟩ η hη φ hφ
    have hlin : 0 ≤ 4 * lamCRV + 2 * lamHDV := by linarith
    positivity

private lemma quadBPR_second_diff (lamHDV lamCRV η m δ : ℝ) :
    singleLinkObj lamHDV lamCRV quadBPR η (m + δ) +
        singleLinkObj lamHDV lamCRV quadBPR η (m - δ) -
        2 * singleLinkObj lamHDV lamCRV quadBPR η m =
      δ ^ 2 * ((4 * lamCRV + 2 * lamHDV) * η + 6 * lamCRV * m) := by
  simp only [singleLinkObj_def, quadBPR_apply]; ring

/-- Global convexity of `singleLinkObj lamHDV lamCRV quadBPR η` on `Set.Ici 0` for all `η ≥ 0`
holds if and only if `0 ≤ lamCRV` and `-2 * lamCRV ≤ lamHDV`. -/
theorem convexOn_singleLinkObj_quadBPR_iff {lamHDV lamCRV : ℝ} :
    (∀ η ≥ 0, ConvexOn ℝ (Set.Ici 0) (singleLinkObj lamHDV lamCRV quadBPR η)) ↔
      0 ≤ lamCRV ∧ -2 * lamCRV ≤ lamHDV := by
  constructor
  · intro hconv
    have hmid : ∀ η ≥ 0, ∀ m δ : ℝ, 0 ≤ m - δ → 0 ≤ m + δ →
        0 ≤ δ ^ 2 * ((4 * lamCRV + 2 * lamHDV) * η + 6 * lamCRV * m) := by
      intro η hη m δ hlo hhi
      have hc := (hconv η hη).2 hlo hhi (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at hc
      have hm : (1 / 2 : ℝ) * (m - δ) + (1 / 2 : ℝ) * (m + δ) = m := by ring
      rw [hm] at hc
      rw [← quadBPR_second_diff]
      linarith
    have hCRV : 0 ≤ lamCRV := by have h0 := hmid 0 le_rfl 1 1 (by norm_num) (by norm_num); linarith
    have hHDV : -2 * lamCRV ≤ lamHDV := by
      by_contra hneg
      have hbad : 4 * lamCRV + 2 * lamHDV < 0 := by linarith
      rcases eq_or_lt_of_le hCRV with rfl | hpos
      · have h0 := hmid 1 (by norm_num) 1 1 (by norm_num) (by norm_num); linarith
      · set δ : ℝ := -(4 * lamCRV + 2 * lamHDV) / (12 * lamCRV)
        have hδ : 0 < δ := div_pos (neg_pos.mpr hbad) (by positivity)
        have h0 := hmid 1 (by norm_num) δ δ (by linarith) (by linarith)
        have hval : (4 * lamCRV + 2 * lamHDV) * 1 + 6 * lamCRV * δ =
            (4 * lamCRV + 2 * lamHDV) / 2 := by dsimp [δ]; field_simp; ring
        rw [hval] at h0
        have hneg_prod : δ ^ 2 * ((4 * lamCRV + 2 * lamHDV) / 2) < 0 :=
          mul_neg_of_pos_of_neg (sq_pos_of_pos hδ) (by linarith)
        linarith
    exact ⟨hCRV, hHDV⟩
  · rintro hcond η hη
    have hcont : Continuous (singleLinkObj lamHDV lamCRV quadBPR η) :=
      (continuous_const.add (continuous_const.mul continuous_id)).mul
        (continuous_const.add ((continuous_const.add continuous_id).pow 2))
    have hd1 : Differentiable ℝ (singleLinkObj lamHDV lamCRV quadBPR η) := fun φ ↦
      (hasDerivAt_singleLinkObj lamHDV lamCRV (hasDerivAt_quadBPR (η + φ))).differentiableAt
    have hd2 : Differentiable ℝ (deriv (singleLinkObj lamHDV lamCRV quadBPR η)) := by
      have hderiv_eq : deriv (singleLinkObj lamHDV lamCRV quadBPR η) = fun φ ↦
          lamCRV * (1 + (η + φ) ^ 2) + (lamHDV * η + lamCRV * φ) * (2 * (η + φ)) := funext fun φ ↦
        (hasDerivAt_singleLinkObj lamHDV lamCRV (hasDerivAt_quadBPR (η + φ))).deriv
      rw [hderiv_eq]
      exact (differentiable_const _ |>.mul ((differentiable_const _).add
        (((differentiable_const _).add differentiable_id).pow 2))).add
        (((differentiable_const _).add ((differentiable_const _).mul differentiable_id)).mul
          ((differentiable_const _).mul ((differentiable_const _).add differentiable_id)))
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont.continuousOn
      hd1.differentiableOn hd2.differentiableOn fun φ hφ ↦ ?_
    change 0 ≤ deriv (deriv (singleLinkObj lamHDV lamCRV quadBPR η)) φ
    rw [deriv_deriv_singleLinkObj_quadBPR]
    exact quadBPR_deriv2_nonneg_iff.mpr hcond η hη φ (interior_subset hφ)

/-- For `(lamHDV, lamCRV) = (-1, 1)`, the quadratic single-link objective is convex on
`Set.Ici 0` for every `η ≥ 0`. -/
theorem convexOn_singleLinkObj_quadBPR_disruptive {η : ℝ} (hη : 0 ≤ η) :
    ConvexOn ℝ (Set.Ici 0) (singleLinkObj (-1) 1 quadBPR η) :=
  convexOn_singleLinkObj_quadBPR_iff.mpr ⟨by norm_num, by norm_num⟩ η hη

/-- For `(lamHDV, lamCRV) = (-1, 1 / 4)`, the quadratic single-link objective is not convex on
`Set.Ici 0` at `η = 1`. -/
theorem not_convexOn_singleLinkObj_quadBPR_quarter :
    ¬ ConvexOn ℝ (Set.Ici 0) (singleLinkObj (-1) (1 / 4) quadBPR 1) := by
  intro hconv
  have hmid := hconv.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 / 2 : ℝ) ∈ Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h1 : singleLinkObj (-1) (1 / 4) quadBPR 1 ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (1 / 2)) =
      -(615 / 256) := by
    simp [singleLinkObj_def, quadBPR_apply]; norm_num
  have h2 : (1 / 2 : ℝ) * singleLinkObj (-1) (1 / 4) quadBPR 1 0 +
      (1 / 2 : ℝ) * singleLinkObj (-1) (1 / 4) quadBPR 1 (1 / 2) = -(155 / 64) := by
    simp [singleLinkObj_def, quadBPR_apply]; norm_num
  simp only [smul_eq_mul] at hmid
  linarith [hmid, h1, h2]

/-- For `(lamHDV, lamCRV) = (-1, 1 / 4)`, the quadratic single-link objective is not concave on
`Set.Ici 0` at `η = 1`, so together with `not_convexOn_singleLinkObj_quadBPR_quarter` this
disruptive objective is neither convex nor concave on `Set.Ici 0`. -/
theorem not_concaveOn_singleLinkObj_quadBPR_quarter :
    ¬ ConcaveOn ℝ (Set.Ici 0) (singleLinkObj (-1) (1 / 4) quadBPR 1) := by
  intro hconc
  have hmid := hconc.2 (show (1 : ℝ) ∈ Ici 0 by norm_num) (show (3 : ℝ) ∈ Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have h1 : singleLinkObj (-1) (1 / 4) quadBPR 1 ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3) = -5 := by
    simp [singleLinkObj_def, quadBPR_apply]; norm_num
  have h2 : (1 / 2 : ℝ) * singleLinkObj (-1) (1 / 4) quadBPR 1 1 +
      (1 / 2 : ℝ) * singleLinkObj (-1) (1 / 4) quadBPR 1 3 = -4 := by
    simp [singleLinkObj_def, quadBPR_apply]; norm_num
  simp only [smul_eq_mul] at hmid
  linarith [hmid, h1, h2]

private lemma quadBPR_line_eq (lamHDV lamCRV qCRV : ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    (fun x : ℝ ↦
        fleetObj lamHDV lamCRV (indepLinkDelayVec fun _ ↦ quadBPR) h (vec2 x (qCRV - x))) =
      fun x : ℝ ↦
        (lamHDV * h.ofLp 0 + lamCRV * x) * (1 + (h.ofLp 0 + x) ^ 2) +
          (lamHDV * h.ofLp 1 + lamCRV * (qCRV - x)) * (1 + (h.ofLp 1 + (qCRV - x)) ^ 2) := by
  ext x; simp [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def]

private lemma hasDerivAt_quad_sub_add (a b x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ 1 + (a + (b - w)) ^ 2) (-2 * (a + (b - x))) x := by
  have hs : HasDerivAt (fun w : ℝ ↦ a + (b - w)) (-1) x := by
    simpa using ((hasDerivAt_id x).const_sub b).const_add a
  have hp := (hasDerivAt_pow 2 (a + (b - x))).comp x hs
  have hp' : HasDerivAt (fun w : ℝ ↦ 1 + (a + (b - w)) ^ 2)
      (2 * (a + (b - x)) ^ 1 * (-1)) x := by
    simpa [Function.comp_def] using hp.const_add 1
  convert hp' using 1
  ring

private lemma hasDerivAt_quad_add (a x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ 1 + (a + w) ^ 2) (2 * (a + x)) x := by
  have hs : HasDerivAt (fun w : ℝ ↦ a + w) 1 x := by simpa using (hasDerivAt_id x).const_add a
  have hp := (hasDerivAt_pow 2 (a + x)).comp x hs
  simpa [Function.comp_def, pow_one, mul_one] using hp.const_add 1

private lemma hasDerivAt_quadBPR_line (lamHDV lamCRV qCRV : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    HasDerivAt (fun w : ℝ ↦
        fleetObj lamHDV lamCRV (indepLinkDelayVec fun _ ↦ quadBPR) h (vec2 w (qCRV - w)))
      (lamCRV * (1 + (h.ofLp 0 + x) ^ 2) +
          (lamHDV * h.ofLp 0 + lamCRV * x) * (2 * (h.ofLp 0 + x)) +
        ((-lamCRV) * (1 + (h.ofLp 1 + (qCRV - x)) ^ 2) +
          (lamHDV * h.ofLp 1 + lamCRV * (qCRV - x)) * (-2 * (h.ofLp 1 + (qCRV - x))))) x := by
  rw [quadBPR_line_eq]
  have h0a : HasDerivAt (fun w : ℝ ↦ lamHDV * h.ofLp 0 + lamCRV * w) lamCRV x := by
    simpa using ((hasDerivAt_id x).const_mul lamCRV).const_add (lamHDV * h.ofLp 0)
  have h1a : HasDerivAt (fun w : ℝ ↦ lamHDV * h.ofLp 1 + lamCRV * (qCRV - w)) (-lamCRV) x := by
    have hsub : HasDerivAt (fun w : ℝ ↦ qCRV - w) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub qCRV
    simpa [mul_neg, mul_one] using (hsub.const_mul lamCRV).const_add (lamHDV * h.ofLp 1)
  exact (h0a.mul (hasDerivAt_quad_add (h.ofLp 0) x)).add
    (h1a.mul (hasDerivAt_quad_sub_add (h.ofLp 1) qCRV x))

private lemma hasDerivAt_deriv_quadBPR_line (lamHDV lamCRV qCRV : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (f₁ : ℝ) :
    HasDerivAt (deriv fun x : ℝ ↦
        fleetObj lamHDV lamCRV (indepLinkDelayVec fun _ ↦ quadBPR) h (vec2 x (qCRV - x)))
      ((4 * lamCRV + 2 * lamHDV) * flowSum h + 6 * lamCRV * qCRV) f₁ := by
  have hderiv_fun : (deriv fun x : ℝ ↦
        fleetObj lamHDV lamCRV (indepLinkDelayVec fun _ ↦ quadBPR) h (vec2 x (qCRV - x))) =
      fun x : ℝ ↦
        lamCRV * (1 + (h.ofLp 0 + x) ^ 2) +
            (lamHDV * h.ofLp 0 + lamCRV * x) * (2 * (h.ofLp 0 + x)) +
          ((-lamCRV) * (1 + (h.ofLp 1 + (qCRV - x)) ^ 2) +
            (lamHDV * h.ofLp 1 + lamCRV * (qCRV - x)) * (-2 * (h.ofLp 1 + (qCRV - x)))) :=
    funext fun x ↦ (hasDerivAt_quadBPR_line lamHDV lamCRV qCRV h x).deriv
  rw [hderiv_fun]
  have h0c := (hasDerivAt_quad_add (h.ofLp 0) f₁).const_mul lamCRV
  have h0d : HasDerivAt (fun w : ℝ ↦ (lamHDV * h.ofLp 0 + lamCRV * w) * (2 * (h.ofLp 0 + w)))
      (lamCRV * (2 * (h.ofLp 0 + f₁)) + (lamHDV * h.ofLp 0 + lamCRV * f₁) * 2) f₁ := by
    have ha : HasDerivAt (fun w : ℝ ↦ lamHDV * h.ofLp 0 + lamCRV * w) lamCRV f₁ := by
      simpa using ((hasDerivAt_id f₁).const_mul lamCRV).const_add (lamHDV * h.ofLp 0)
    have hb : HasDerivAt (fun w : ℝ ↦ 2 * (h.ofLp 0 + w)) 2 f₁ := by
      simpa using ((hasDerivAt_id f₁).const_add (h.ofLp 0)).const_mul 2
    exact ha.mul hb
  have h1c := (hasDerivAt_quad_sub_add (h.ofLp 1) qCRV f₁).const_mul (-lamCRV)
  have h1d : HasDerivAt
      (fun w : ℝ ↦ (lamHDV * h.ofLp 1 + lamCRV * (qCRV - w)) * (-2 * (h.ofLp 1 + (qCRV - w))))
      ((-lamCRV) * (-2 * (h.ofLp 1 + (qCRV - f₁))) +
        (lamHDV * h.ofLp 1 + lamCRV * (qCRV - f₁)) * 2) f₁ := by
    have ha : HasDerivAt (fun w : ℝ ↦ lamHDV * h.ofLp 1 + lamCRV * (qCRV - w)) (-lamCRV) f₁ := by
      simpa [mul_neg, mul_one] using
        (((hasDerivAt_id f₁).const_sub qCRV).const_mul lamCRV).const_add (lamHDV * h.ofLp 1)
    have hb : HasDerivAt (fun w : ℝ ↦ -2 * (h.ofLp 1 + (qCRV - w))) 2 f₁ := by
      simpa using (((hasDerivAt_id f₁).const_sub qCRV).const_add (h.ofLp 1)).const_mul (-2)
    exact ha.mul hb
  convert (h0c.add h0d).add (h1c.add h1d) using 1
  rw [flowSum_def, Fin.sum_univ_two]; ring

/-- Exact second derivative of the two-route quadratic feasible-line restriction. -/
theorem deriv_deriv_fleetObj_quadBPR_line (lamHDV lamCRV qCRV : ℝ)
    (h : EuclideanSpace ℝ (Fin 2)) (f₁ : ℝ) :
    deriv (deriv (fun x : ℝ ↦
        fleetObj lamHDV lamCRV (indepLinkDelayVec fun _ ↦ quadBPR) h (vec2 x (qCRV - x)))) f₁ =
      (4 * lamCRV + 2 * lamHDV) * flowSum h + 6 * lamCRV * qCRV :=
  (hasDerivAt_deriv_quadBPR_line lamHDV lamCRV qCRV h f₁).deriv

/-- The two-route quadratic feasible-line restriction is convex on `Set.Icc 0 qCRV` whenever
`-(2 * lamCRV + lamHDV) * flowSum h ≤ 3 * lamCRV * qCRV`. -/
theorem convexOn_fleetObj_quadBPR_line {lamHDV lamCRV qCRV : ℝ}
    (h : EuclideanSpace ℝ (Fin 2))
    (hineq : -(2 * lamCRV + lamHDV) * flowSum h ≤ 3 * lamCRV * qCRV) :
    ConvexOn ℝ (Set.Icc 0 qCRV) (fun f₁ : ℝ ↦
      fleetObj lamHDV lamCRV (indepLinkDelayVec fun _ ↦ quadBPR) h (vec2 f₁ (qCRV - f₁))) := by
  let g : ℝ → ℝ := fun f₁ ↦
    fleetObj lamHDV lamCRV (indepLinkDelayVec fun _ ↦ quadBPR) h (vec2 f₁ (qCRV - f₁))
  have hd1 : Differentiable ℝ g := fun x ↦
    (hasDerivAt_quadBPR_line lamHDV lamCRV qCRV h x).differentiableAt
  have hd2 : Differentiable ℝ (deriv g) := fun x ↦
    (hasDerivAt_deriv_quadBPR_line lamHDV lamCRV qCRV h x).differentiableAt
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 qCRV) hd1.continuous.continuousOn
    hd1.differentiableOn hd2.differentiableOn fun x _ ↦ ?_
  change 0 ≤ deriv (deriv g) x
  rw [deriv_deriv_fleetObj_quadBPR_line]; linarith

end AffineAndQuadraticBPR

/-! ### 3. General power-law BPR global and local convexity regimes -/

section GeneralBPR

/-- General BPR link delay function `bprDelay τ₀ d Q γ x = τ₀ * (1 + d * (x / Q) ^ γ)`. -/
noncomputable def bprDelay (τ₀ d Q γ x : ℝ) : ℝ := τ₀ * (1 + d * (x / Q) ^ γ)

/-- Unapplied defining equation for `bprDelay`. -/
theorem bprDelay_def (τ₀ d Q γ : ℝ) : bprDelay τ₀ d Q γ = fun x : ℝ ↦ τ₀ * (1 + d * (x / Q) ^ γ) :=
  rfl

/-- Evaluation formula for `bprDelay`. -/
@[simp, grind =]
theorem bprDelay_apply (τ₀ d Q γ x : ℝ) : bprDelay τ₀ d Q γ x = τ₀ * (1 + d * (x / Q) ^ γ) := rfl

private lemma bprDelay_eq_on_nonneg {τ₀ d Q γ : ℝ} (hQ : 0 < Q) :
    Set.EqOn (bprDelay τ₀ d Q γ) (fun x ↦ τ₀ + (τ₀ * d / Q ^ γ) * x ^ γ) (Set.Ici 0) := by
  intro x hx; simp only [bprDelay_apply]; rw [Real.div_rpow hx hQ.le]; ring

/-- Continuity of `bprDelay τ₀ d Q γ` on `Set.Ici 0` when `0 < Q` and `0 ≤ γ`. -/
theorem continuousOn_bprDelay {τ₀ d Q γ : ℝ} (hQ : 0 < Q) (hγ : 0 ≤ γ) :
    ContinuousOn (bprDelay τ₀ d Q γ) (Set.Ici 0) :=
  ((continuous_const.add (continuous_const.mul
    (continuous_id.rpow_const fun _ ↦ Or.inr hγ))).continuousOn).congr
    (bprDelay_eq_on_nonneg hQ)

private lemma hasDerivAt_bprDelay_of_pos {τ₀ d Q γ x : ℝ} (hQ : 0 < Q) (hx : 0 < x) :
    HasDerivAt (bprDelay τ₀ d Q γ) ((τ₀ * d / Q ^ γ) * γ * x ^ (γ - 1)) x := by
  have hnear : bprDelay τ₀ d Q γ =ᶠ[𝓝 x] fun y ↦ τ₀ + (τ₀ * d / Q ^ γ) * y ^ γ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy; exact bprDelay_eq_on_nonneg hQ hy.le
  have hrpow : HasDerivAt (fun y : ℝ ↦ τ₀ + (τ₀ * d / Q ^ γ) * y ^ γ)
      ((τ₀ * d / Q ^ γ) * γ * x ^ (γ - 1)) x := by
    convert ((Real.hasDerivAt_rpow_const (x := x) (p := γ) (Or.inl hx.ne')).const_mul
      (τ₀ * d / Q ^ γ)).const_add τ₀ using 1; ring
  exact hrpow.congr_of_eventuallyEq hnear

/-- Exact first derivative of `bprDelay τ₀ d Q γ` at `x > 0` when `0 < Q`. -/
theorem deriv_bprDelay_of_pos {τ₀ d Q γ x : ℝ} (hQ : 0 < Q) (hx : 0 < x) :
    deriv (bprDelay τ₀ d Q γ) x = (τ₀ * d / Q ^ γ) * γ * x ^ (γ - 1) :=
  (hasDerivAt_bprDelay_of_pos hQ hx).deriv

/-- Exact first derivative of `singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η` at `φ`
when `0 < Q` and `0 < η + φ`. -/
theorem deriv_singleLinkObj_bprDelay {τ₀ d Q γ lamHDV lamCRV η φ : ℝ}
    (hQ : 0 < Q) (hsum : 0 < η + φ) :
    deriv (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η) φ =
      lamCRV * bprDelay τ₀ d Q γ (η + φ) +
        (lamHDV * η + lamCRV * φ) * ((τ₀ * d / Q ^ γ) * γ * (η + φ) ^ (γ - 1)) :=
  (hasDerivAt_singleLinkObj lamHDV lamCRV (hasDerivAt_bprDelay_of_pos hQ hsum)).deriv

/-- Exact second derivative of `singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η` at `φ`
when `0 < Q` and `0 < η + φ`. -/
theorem deriv_deriv_singleLinkObj_bprDelay {τ₀ d Q γ lamHDV lamCRV η φ : ℝ}
    (hQ : 0 < Q) (hsum : 0 < η + φ) :
    deriv (deriv (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η)) φ =
      (τ₀ * d / Q ^ γ) * γ * (η + φ) ^ (γ - 2) *
        ((2 * lamCRV + (γ - 1) * lamHDV) * η + lamCRV * (1 + γ) * φ) := by
  have hτ₁ : ∀ᶠ y in 𝓝 (η + φ), DifferentiableAt ℝ (bprDelay τ₀ d Q γ) y := by
    filter_upwards [Ioi_mem_nhds hsum] with y hy
    exact (hasDerivAt_bprDelay_of_pos hQ hy).differentiableAt
  have hderiv_near : deriv (bprDelay τ₀ d Q γ) =ᶠ[𝓝 (η + φ)]
      fun y ↦ (τ₀ * d / Q ^ γ) * γ * y ^ (γ - 1) := by
    filter_upwards [Ioi_mem_nhds hsum] with y hy; exact deriv_bprDelay_of_pos hQ hy
  have hτ₂_raw : HasDerivAt (fun y : ℝ ↦ (τ₀ * d / Q ^ γ) * γ * y ^ (γ - 1))
      ((τ₀ * d / Q ^ γ) * γ * ((γ - 1) * (η + φ) ^ (γ - 2))) (η + φ) := by
    have hpow := Real.hasDerivAt_rpow_const (x := η + φ) (p := γ - 1) (Or.inl hsum.ne')
    rw [show γ - 1 - 1 = γ - 2 by ring] at hpow
    exact hpow.const_mul ((τ₀ * d / Q ^ γ) * γ)
  have hτ₂ := hτ₂_raw.congr_of_eventuallyEq hderiv_near
  rw [deriv_deriv_singleLinkObj lamHDV lamCRV hτ₁ hτ₂.differentiableAt,
    deriv_bprDelay_of_pos hQ hsum, hτ₂.deriv,
    show (η + φ) ^ (γ - 1) = (η + φ) ^ (γ - 2) * (η + φ) by
      rw [show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add hsum, Real.rpow_one]]
  ring

/-- Global strict convexity on `Set.Ici 0` of `singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η`
when `0 < τ₀`, `0 < d`, `0 < Q`, `1 < γ`, `0 < lamCRV`, `((1 - γ) / 2) * lamHDV ≤ lamCRV`, and
`0 ≤ η`. -/
theorem strictConvexOn_singleLinkObj_bprDelay {τ₀ d Q γ lamHDV lamCRV η : ℝ}
    (hτ₀ : 0 < τ₀) (hd : 0 < d) (hQ : 0 < Q) (hγ : 1 < γ)
    (hCRV : 0 < lamCRV) (hlam : ((1 - γ) / 2) * lamHDV ≤ lamCRV) (hη : 0 ≤ η) :
    StrictConvexOn ℝ (Set.Ici 0) (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η) := by
  have hcont : ContinuousOn (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η) (Set.Ici 0) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_bprDelay hQ (by linarith)).comp
        (continuous_const.add continuous_id).continuousOn fun φ hφ ↦ mem_Ici.mpr (add_nonneg hη hφ))
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) hcont fun φ hφ ↦ ?_
  rw [interior_Ici] at hφ
  have hsum_pos : 0 < η + φ := add_pos_of_nonneg_of_pos hη (mem_Ioi.mp hφ)
  change 0 < deriv (deriv (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η)) φ
  rw [deriv_deriv_singleLinkObj_bprDelay hQ hsum_pos]
  have hQpow : 0 < Q ^ γ := Real.rpow_pos_of_pos hQ γ
  have hspow : 0 < (η + φ) ^ (γ - 2) := Real.rpow_pos_of_pos hsum_pos (γ - 2)
  have hcoeff : 0 < (τ₀ * d / Q ^ γ) * γ * (η + φ) ^ (γ - 2) := by positivity
  have h1 : 0 ≤ (2 * lamCRV + (γ - 1) * lamHDV) * η := mul_nonneg (by linarith) hη
  have h2 : 0 < lamCRV * (1 + γ) * φ := mul_pos (by positivity) (mem_Ioi.mp hφ)
  exact mul_pos hcoeff (by linarith)

/-- Global strict convexity on `{φ | IsNonnegFlow φ}` of the separable BPR link-space fleet
objective whenever `0 < lamCRV` and `((1 - γ α) / 2) * lamHDV ≤ lamCRV` for every link `α`. -/
theorem strictConvexOn_fleetObj_bprDelay {A : Type*} [Fintype A]
    {τ₀ d Q γ : A → ℝ} (hτ₀ : ∀ α, 0 < τ₀ α) (hd : ∀ α, 0 < d α) (hQ : ∀ α, 0 < Q α)
    (hγ : ∀ α, 1 < γ α) {lamHDV lamCRV : ℝ} (hCRV : 0 < lamCRV)
    (hlam : ∀ α, ((1 - γ α) / 2) * lamHDV ≤ lamCRV)
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    StrictConvexOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV
        (indepLinkDelayVec fun α ↦ bprDelay (τ₀ α) (d α) (Q α) (γ α)) η) :=
  strictConvexOn_fleetObj_indepLinkDelayVec_of_single lamHDV lamCRV
    (fun α ↦ bprDelay (τ₀ α) (d α) (Q α) (γ α)) η fun α ↦
      strictConvexOn_singleLinkObj_bprDelay (hτ₀ α) (hd α) (hQ α) (hγ α) hCRV (hlam α) (hη α)

/-- Global convexity on `{φ | IsNonnegFlow φ}` of the separable BPR link-space fleet objective
whenever `0 < lamCRV` and `((1 - γ α) / 2) * lamHDV ≤ lamCRV` for every link `α`. -/
theorem convexOn_fleetObj_bprDelay {A : Type*} [Fintype A]
    {τ₀ d Q γ : A → ℝ} (hτ₀ : ∀ α, 0 < τ₀ α) (hd : ∀ α, 0 < d α) (hQ : ∀ α, 0 < Q α)
    (hγ : ∀ α, 1 < γ α) {lamHDV lamCRV : ℝ} (hCRV : 0 < lamCRV)
    (hlam : ∀ α, ((1 - γ α) / 2) * lamHDV ≤ lamCRV)
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    ConvexOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV
        (indepLinkDelayVec fun α ↦ bprDelay (τ₀ α) (d α) (Q α) (γ α)) η) :=
  (strictConvexOn_fleetObj_bprDelay hτ₀ hd hQ hγ hCRV hlam hη).convexOn

/-- Specialization of global BPR strict convexity to `γ = 4`, requiring `0 < lamCRV` and
`-(3 / 2) * lamHDV ≤ lamCRV`. -/
theorem strictConvexOn_fleetObj_bprDelay_quartic {A : Type*} [Fintype A]
    {τ₀ d Q : A → ℝ} (hτ₀ : ∀ α, 0 < τ₀ α) (hd : ∀ α, 0 < d α) (hQ : ∀ α, 0 < Q α)
    {lamHDV lamCRV : ℝ} (hCRV : 0 < lamCRV) (hlam : -(3 / 2 : ℝ) * lamHDV ≤ lamCRV)
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    StrictConvexOn ℝ {φ : EuclideanSpace ℝ A | IsNonnegFlow φ}
      (fleetObj lamHDV lamCRV
        (indepLinkDelayVec fun α ↦ bprDelay (τ₀ α) (d α) (Q α) 4) η) :=
  strictConvexOn_fleetObj_bprDelay hτ₀ hd hQ (fun _ ↦ by norm_num) hCRV
    (fun _ ↦ by linarith) hη

/-- Counterexample showing that for `γ = 4` and `lamHDV < 0`, `-0.75 * lamHDV < lamCRV` does not
ensure convexity on `Set.Ici 0`. -/
theorem bprDelay_quartic_half_threshold_counterexample :
    let lamHDV : ℝ := -1
    let lamCRV : ℝ := 1
    let η : ℝ := 1
    (0 : ℝ) < lamCRV ∧ -(3 / 4 : ℝ) * lamHDV < lamCRV ∧
      ¬ ConvexOn ℝ (Set.Ici 0) (singleLinkObj lamHDV lamCRV (bprDelay 1 1 1 4) η) := by
  intro lamHDV lamCRV η
  refine ⟨by norm_num, by norm_num, fun hconv ↦ ?_⟩
  have hmid := hconv.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 / 5 : ℝ) ∈ Ici 0 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, singleLinkObj_def, bprDelay_apply, lamHDV, lamCRV, η] at hmid
  have hp1 :
      ((1 : ℝ) + ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (1 / 5))) ^ (4 : ℝ) = (11 / 10 : ℝ) ^ 4 := by
    rw [show (1 : ℝ) + ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (1 / 5)) = 11 / 10 by norm_num,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp0 : ((1 : ℝ) + 0) ^ (4 : ℝ) = 1 := by norm_num
  have hp2 : ((1 : ℝ) + 1 / 5 : ℝ) ^ (4 : ℝ) = (6 / 5 : ℝ) ^ 4 := by
    rw [show (1 : ℝ) + 1 / 5 = (6 / 5 : ℝ) by norm_num,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [div_one] at hmid
  rw [hp1, hp0, hp2] at hmid
  norm_num at hmid

/-- Repaired local convexity condition for `singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η`:
when `0 < τ₀`, `0 < d`, `0 < Q`, `1 < γ`, `0 < lamCRV`, and `0 < η + φ`, the second derivative
at `φ` is positive iff `-((2 * lamCRV + (γ - 1) * lamHDV) / (lamCRV * (1 + γ))) * η < φ`. -/
theorem deriv_deriv_singleLinkObj_bprDelay_pos_iff {τ₀ d Q γ lamHDV lamCRV η φ : ℝ}
    (hτ₀ : 0 < τ₀) (hd : 0 < d) (hQ : 0 < Q) (hγ : 1 < γ) (hCRV : 0 < lamCRV)
    (hsum : 0 < η + φ) :
    0 < deriv (deriv (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η)) φ ↔
      -((2 * lamCRV + (γ - 1) * lamHDV) / (lamCRV * (1 + γ))) * η < φ := by
  rw [deriv_deriv_singleLinkObj_bprDelay hQ hsum]
  have hQpow : 0 < Q ^ γ := Real.rpow_pos_of_pos hQ γ
  have hspow : 0 < (η + φ) ^ (γ - 2) := Real.rpow_pos_of_pos hsum (γ - 2)
  have hcoeff : 0 < (τ₀ * d / Q ^ γ) * γ * (η + φ) ^ (γ - 2) := by positivity
  have hden : 0 < lamCRV * (1 + γ) := by positivity
  have heq : -((2 * lamCRV + (γ - 1) * lamHDV) / (lamCRV * (1 + γ))) * η =
      -((2 * lamCRV + (γ - 1) * lamHDV) * η) / (lamCRV * (1 + γ)) := by ring
  rw [mul_pos_iff_of_pos_left hcoeff, heq, div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Under `1 < γ`, `0 < lamCRV`, and `((1 - γ) / 2) * lamHDV ≤ lamCRV`, the local convexity
threshold `-((2 * lamCRV + (γ - 1) * lamHDV) / (lamCRV * (1 + γ))) * η` is nonpositive for
every `η ≥ 0`. -/
theorem bprDelay_local_bound_nonpos {γ lamHDV lamCRV η : ℝ} (hγ : 1 < γ) (hCRV : 0 < lamCRV)
    (hlam : ((1 - γ) / 2) * lamHDV ≤ lamCRV) (hη : 0 ≤ η) :
    -((2 * lamCRV + (γ - 1) * lamHDV) / (lamCRV * (1 + γ))) * η ≤ 0 := by
  have hnum : 0 ≤ 2 * lamCRV + (γ - 1) * lamHDV := by linarith
  have hden : 0 < lamCRV * (1 + γ) := by positivity
  nlinarith [div_nonneg hnum hden.le]

/-- Counterexample showing that without the leading minus sign in the local BPR convexity bound,
the unnegated inequality holds at `γ = 2, τ₀ = 1, d = 1, Q = 1, lamHDV = -1, lamCRV = 1 / 4,
η = 3, φ = 1`, while the second derivative at `φ = 1` is `-3 / 2` and the objective is strictly
concave on `[1 / 2, 3 / 2]`. -/
theorem bprDelay_unnegated_local_convexity_counterexample :
    let τ₀ : ℝ := 1
    let d : ℝ := 1
    let Q : ℝ := 1
    let γ : ℝ := 2
    let lamHDV : ℝ := -1
    let lamCRV : ℝ := 1 / 4
    let η : ℝ := 3
    let φ : ℝ := 1
    lamHDV < 0 ∧ 0 < lamCRV ∧ 1 < γ ∧ 0 < η ∧ 0 < φ ∧
      ((2 * lamCRV + (γ - 1) * lamHDV) / (lamCRV * (1 + γ))) * η < φ ∧
      deriv (deriv (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η)) φ = -(3 / 2) ∧
      Set.Icc (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 φ ∧
      StrictConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) (3 / 2))
        (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η) := by
  intro τ₀ d Q γ lamHDV lamCRV η φ
  have hderiv2 : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      deriv (deriv (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η)) x =
        -(3 / 2) + (3 / 2) * (x - 1) := by
    intro x hx
    rw [deriv_deriv_singleLinkObj_bprDelay (by norm_num) (by linarith [hx.1]),
      show γ - 2 = 0 by norm_num [γ], Real.rpow_zero,
      show (τ₀ * d / Q ^ γ) * γ * 1 = 2 by norm_num [τ₀, d, Q, γ],
      show 2 * lamCRV + (γ - 1) * lamHDV = -(1 / 2) by norm_num [lamHDV, lamCRV, γ],
      show lamCRV * (1 + γ) = 3 / 4 by norm_num [lamCRV, γ], show η = 3 from rfl]
    ring
  have hcont : ContinuousOn (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η)
      (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_bprDelay (by norm_num) (by norm_num)).comp
        (continuous_const.add continuous_id).continuousOn fun x hx ↦
          mem_Ici.mpr (by linarith [hx.1]))
  have hconc : StrictConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) (3 / 2))
      (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η) := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) hcont fun x hx ↦ ?_
    change deriv (deriv (singleLinkObj lamHDV lamCRV (bprDelay τ₀ d Q γ) η)) x < 0
    rw [hderiv2 x hx]; linarith [hx.2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [lamHDV, lamCRV, γ, η, φ],
    by simpa [φ] using hderiv2 φ ⟨by norm_num, by norm_num⟩,
    Icc_mem_nhds (by norm_num) (by norm_num), hconc⟩

end GeneralBPR

end Papers.arxiv_2506_22966
