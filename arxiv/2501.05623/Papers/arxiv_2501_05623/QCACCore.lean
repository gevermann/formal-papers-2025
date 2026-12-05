module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo E. Constante-Flores, Can Li, "A
   Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow",
   arXiv:2501.05623, https://arxiv.org/abs/2501.05623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05623.PowerFlow
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul

/-!
# Difference-of-Convex Reformulation and QCAC Constraints for AC-OPF

This module develops the foundational calculus, exact difference-of-convex (DC) reformulation, and
quadratically-constrained convex (QCAC) slack and constraint definitions for Sections II.B of
Constante-Flores and Li (2026) under standard Lean axioms:

1. **Bilinear polarization and differentiable CCP calculus**: the polarization identity
   `x * y = (1 / 4) * (x + y)^2 - (1 / 4) * (x - y)^2`, convexity of both quadratic terms on
   `ℝ × ℝ`, the scalar square tangent minorant `sqTangentMinorant u₀ u = 2 * u₀ * u - u₀^2`, and
   the general Fréchet-differentiable concave-convex procedure (CCP) inner-approximation theorem
   over real normed vector spaces.
2. **Exact difference-of-convex AC-OPF reformulation**: the six inequality constraints `(3a)`–`(3f)`
   (`IsDCVoltageDiagLower`, `IsDCVoltageDiagUpper`, `IsDCCosLower`, `IsDCCosUpper`, `IsDCSinUpper`,
   `IsDCSinLower`), proving exact feasibility and optimal-solution equivalence with `IsACFeasible`
   and `IsACOptimal`.
3. **QCAC convexification and slack variables**: the slack space `QCACSlack N E` with its real
   topological vector space structure, `totalSlack`, penalized objective `qcacObjective`, the
   convexified voltage approximation `IsQCACVoltageApprox`, `qcacFeasibleSet`, `IsQCACOptimal`, and
   the zero-slack restriction `IsZeroSlackQCACFeasible` / `zeroSlackQCACFeasibleSet`.

## Main declarations

- `Papers.«arxiv-2501.05623».bilinearPolarization`, `Papers.«arxiv-2501.05623».sqTangentMinorant`,
  `Papers.«arxiv-2501.05623».sq_add_deriv_sub_eq_sqTangentMinorant`,
  `Papers.«arxiv-2501.05623».ccpMinorantSet`, `Papers.«arxiv-2501.05623».convex_ccpMinorantSet`,
  `Papers.«arxiv-2501.05623».ccpMinorantSet_subset_dcSublevelSet`.
- `Papers.«arxiv-2501.05623».IsDCVoltageReformulation`,
  `Papers.«arxiv-2501.05623».IsDCFeasible`, `Papers.«arxiv-2501.05623».dcFeasibleSet`,
  `Papers.«arxiv-2501.05623».dcFeasibleSet_eq_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».isDCOptimal_iff_isACOptimal`.
- `Papers.«arxiv-2501.05623».QCACSlack`, `Papers.«arxiv-2501.05623».totalSlack`,
  `Papers.«arxiv-2501.05623».qcacObjective`, `Papers.«arxiv-2501.05623».IsQCACVoltageApprox`,
  `Papers.«arxiv-2501.05623».qcacVoltageApproxSet`, `Papers.«arxiv-2501.05623».IsQCACFeasible`,
  `Papers.«arxiv-2501.05623».qcacFeasibleSet`, `Papers.«arxiv-2501.05623».IsQCACOptimal`,
  `Papers.«arxiv-2501.05623».IsZeroSlackQCACFeasible`,
  `Papers.«arxiv-2501.05623».zeroSlackQCACFeasibleSet`.

## Source correspondence

Formalizes the definitions and exact reformulation in Section II.B (`\label{eq:identity}`,
`\label{eq:3}`, `\label{eq:ccp_a}`–`\label{eq:ccp_f}`, `\label{eq:qcac}`,
`\label{eq:qcac_a}`–`\label{eq:qcac_j}`, lines 186–252) of
`main.tex`.

-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### 1. Polarization and Differentiable Concave-Convex Procedure (CCP) Calculus -/

section PolarizationAndCCP

/-- **Bilinear polarization identity**: expresses `x * y` as a difference of two squared linear
forms `(1 / 4) * (x + y)^2 - (1 / 4) * (x - y)^2`. -/
theorem bilinearPolarization (x y : ℝ) :
    x * y = (1 / 4 : ℝ) * (x + y) ^ 2 - (1 / 4 : ℝ) * (x - y) ^ 2 := by ring

private theorem convexOn_univ_sq : ConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) :=
  even_two.convexOn_pow

/-- The positive polarization quadratic `(1 / 4) * (x + y)^2` is convex on `ℝ × ℝ`. -/
theorem convexOn_quarter_add_sq :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ (1 / 4 : ℝ) * (p.1 + p.2) ^ 2) := by
  let L : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have hcomp : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) :=
    convexOn_univ_sq.comp_affineMap L
  simpa [L, smul_eq_mul] using hcomp.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)

/-- The negative polarization quadratic `(1 / 4) * (x - y)^2` is convex on `ℝ × ℝ`. -/
theorem convexOn_quarter_sub_sq :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ (1 / 4 : ℝ) * (p.1 - p.2) ^ 2) := by
  let L : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have hcomp : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) :=
    convexOn_univ_sq.comp_affineMap L
  simpa [L, smul_eq_mul] using hcomp.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)

/-- First-order Taylor tangent minorant `2 * u₀ * u - u₀ ^ 2` of `u ↦ u ^ 2` at `u₀`. -/
def sqTangentMinorant (u₀ u : ℝ) : ℝ := 2 * u₀ * u - u₀ ^ 2

lemma sqTangentMinorant_def (u₀ u : ℝ) :
    sqTangentMinorant u₀ u = 2 * u₀ * u - u₀ ^ 2 := rfl

@[simp, grind =] lemma sqTangentMinorant_apply (u₀ u : ℝ) :
    sqTangentMinorant u₀ u = 2 * u₀ * u - u₀ ^ 2 := rfl

/-- Exact quadratic remainder `u ^ 2 - sqTangentMinorant u₀ u = (u - u₀) ^ 2`. -/
theorem sq_sub_sqTangentMinorant (u₀ u : ℝ) :
    u ^ 2 - sqTangentMinorant u₀ u = (u - u₀) ^ 2 := by
  rw [sqTangentMinorant_apply]; ring

/-- Every first-order tangent minorant of `u ↦ u ^ 2` globally underestimates `u ^ 2`. -/
theorem sqTangentMinorant_le_sq (u₀ u : ℝ) : sqTangentMinorant u₀ u ≤ u ^ 2 := by
  have h := sq_nonneg (u - u₀)
  linarith [sq_sub_sqTangentMinorant u₀ u]

/-- Equality `sqTangentMinorant u₀ u = u ^ 2` holds if and only if `u = u₀`. -/
theorem sqTangentMinorant_eq_sq_iff {u₀ u : ℝ} :
    sqTangentMinorant u₀ u = u ^ 2 ↔ u = u₀ := by
  constructor
  · intro h
    have hsq : (u - u₀) ^ 2 = 0 := by linarith [sq_sub_sqTangentMinorant u₀ u]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl; simp [sqTangentMinorant_apply]; ring

/-- First-order Taylor expansion `u₀ ^ 2 + (2 * u₀) * (u - u₀) = sqTangentMinorant u₀ u`. -/
theorem sq_add_mul_sub_eq_sqTangentMinorant (u₀ u : ℝ) :
    u₀ ^ 2 + (2 * u₀) * (u - u₀) = sqTangentMinorant u₀ u := by
  rw [sqTangentMinorant_apply]; ring

/-- First-order Taylor expansion using `deriv (fun t : ℝ ↦ t ^ 2) u₀`. -/
theorem sq_add_deriv_sub_eq_sqTangentMinorant (u₀ u : ℝ) :
    u₀ ^ 2 + deriv (fun t : ℝ ↦ t ^ 2) u₀ * (u - u₀) = sqTangentMinorant u₀ u := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u₀) u₀ := by
    simpa using _root_.hasDerivAt_pow 2 u₀
  rw [hd.deriv, sqTangentMinorant_apply]
  ring

/-- Difference-of-convex sublevel set `{x ∈ D | f x - g x ≤ 0}`. -/
def dcSublevelSet {E : Type*} (D : Set E) (f g : E → ℝ) : Set E :=
  {x ∈ D | f x - g x ≤ 0}

lemma dcSublevelSet_def {E : Type*} (D : Set E) (f g : E → ℝ) :
    dcSublevelSet D f g = {x ∈ D | f x - g x ≤ 0} := rfl

@[simp, grind =] lemma mem_dcSublevelSet_iff {E : Type*} (D : Set E) (f g : E → ℝ) (x : E) :
    x ∈ dcSublevelSet D f g ↔ x ∈ D ∧ f x - g x ≤ 0 := Iff.rfl

section GeneralCCP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexified CCP inner-approximation set `{x ∈ D | f x - (g x₀ + g' (x - x₀)) ≤ 0}`. -/
def ccpMinorantSet (D : Set E) (f g : E → ℝ) (g' : E →L[ℝ] ℝ) (x₀ : E) : Set E :=
  {x ∈ D | f x - (g x₀ + g' (x - x₀)) ≤ 0}

lemma ccpMinorantSet_def (D : Set E) (f g : E → ℝ) (g' : E →L[ℝ] ℝ) (x₀ : E) :
    ccpMinorantSet D f g g' x₀ = {x ∈ D | f x - (g x₀ + g' (x - x₀)) ≤ 0} := rfl

@[simp, grind =] lemma mem_ccpMinorantSet_iff
    (D : Set E) (f g : E → ℝ) (g' : E →L[ℝ] ℝ) (x₀ x : E) :
    x ∈ ccpMinorantSet D f g g' x₀ ↔ x ∈ D ∧ f x - (g x₀ + g' (x - x₀)) ≤ 0 := Iff.rfl

/-- Supporting hyperplane inequality for a convex function with a Fréchet derivative within `D`:
if `g` is convex on `D` and `HasFDerivWithinAt g g' D x₀` at `x₀ ∈ D`, then
`g x₀ + g' (x - x₀) ≤ g x` for all `x ∈ D`. -/
theorem add_apply_sub_le_of_hasFDerivWithinAt {D : Set E} {g : E → ℝ}
    {g' : E →L[ℝ] ℝ} {x₀ : E} (hg : ConvexOn ℝ D g) (hx₀ : x₀ ∈ D)
    (hg' : HasFDerivWithinAt g g' D x₀) :
    ∀ x ∈ D, g x₀ + g' (x - x₀) ≤ g x := by
  intro x hx
  let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x₀ x
  have hmaps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) D := by
    intro t ht
    exact hg.1.segment_subset hx₀ hx ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t,
      by simp [γ, AffineMap.lineMap_apply_module]⟩
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (g ∘ γ) :=
    (hg.comp_affineMap γ).subset hmaps (convex_Icc 0 1)
  have hγ : HasDerivWithinAt γ (x - x₀) (Set.Icc (0 : ℝ) 1) 0 := by
    simpa [vsub_eq_sub] using AffineMap.hasDerivWithinAt_lineMap
  have hcomp_icc : HasDerivWithinAt (g ∘ γ) (g' (x - x₀)) (Set.Icc (0 : ℝ) 1) 0 := by
    refine hg'.comp_hasDerivWithinAt_of_eq 0 hγ hmaps ?_
    simp [γ]
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self
  have hcomp_ioi : HasDerivWithinAt (g ∘ γ) (g' (x - x₀)) (Set.Ioi 0) 0 :=
    hcomp_icc.mono_of_mem_nhdsWithin hnhds
  have hslope := hconv.le_slope_of_hasDerivWithinAt_Ioi (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hcomp_ioi
  rw [slope_def_field, sub_zero, div_one] at hslope
  have h0 : (g ∘ γ) 0 = g x₀ := by simp [γ]
  have h1 : (g ∘ γ) 1 = g x := by simp [γ]
  linarith

/-- Convexity of the CCP inner-approximation sublevel set `{x ∈ D | f x - (g x₀ + g' (x - x₀)) ≤ 0}`
whenever `f` is convex on `D`. -/
theorem convex_ccpMinorantSet {D : Set E} {f g : E → ℝ} {g' : E →L[ℝ] ℝ} {x₀ : E}
    (hf : ConvexOn ℝ D f) : Convex ℝ (ccpMinorantSet D f g g' x₀) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, ?_⟩
  have hfx := hx.2
  have hfy := hy.2
  have hconv := hf.2 hx.1 hy.1 ha hb hab
  have hlin : g' (a • x + b • y - x₀) = a * g' (x - x₀) + b * g' (y - x₀) := by
    have hsub : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc a • x + b • y - x₀
          = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin]
  have hconst : g x₀ = a * g x₀ + b * g x₀ := by
    calc g x₀ = (a + b) * g x₀ := by rw [hab, one_mul]
      _ = a * g x₀ + b * g x₀ := add_mul a b _
  have hle : a * f x + b * f y ≤ a * (g x₀ + g' (x - x₀)) + b * (g x₀ + g' (y - x₀)) := by
    have ha' : a * f x ≤ a * (g x₀ + g' (x - x₀)) := mul_le_mul_of_nonneg_left (by linarith) ha
    have hb' : b * f y ≤ b * (g x₀ + g' (y - x₀)) := mul_le_mul_of_nonneg_left (by linarith) hb
    exact add_le_add ha' hb'
  have hf_smul : f (a • x + b • y) ≤ a * f x + b * f y := by
    simpa [smul_eq_mul] using hconv
  linarith

/-- Any affine tangent minorant `∀ x ∈ D, g x₀ + g' (x - x₀) ≤ g x` makes the CCP set an inner
approximation of the difference-of-convex sublevel set. -/
theorem ccpMinorantSet_subset_dcSublevelSet {D : Set E} {f g : E → ℝ} {g' : E →L[ℝ] ℝ} {x₀ : E}
    (hg_minor : ∀ x ∈ D, g x₀ + g' (x - x₀) ≤ g x) :
    ccpMinorantSet D f g g' x₀ ⊆ dcSublevelSet D f g := by
  intro x hx
  exact ⟨hx.1, by linarith [hx.2, hg_minor x hx.1]⟩

/-- Base-point exactness: `x₀` belongs to the CCP minorant set if and only if
`f x₀ - g x₀ ≤ 0`. -/
theorem mem_ccpMinorantSet_self_iff {D : Set E} {f g : E → ℝ} {g' : E →L[ℝ] ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ D) :
    x₀ ∈ ccpMinorantSet D f g g' x₀ ↔ f x₀ - g x₀ ≤ 0 := by
  simp [hx₀]

/-- **Differentiable CCP inner-approximation theorem (within-set derivative version)**: when `f`
and `g` are convex on `D` and `g` has Fréchet derivative `g'` within `D` at `x₀ ∈ D`, the
convexified set is convex, contained in `{x ∈ D | f x - g x ≤ 0}`, and exact at `x₀`. -/
theorem ccp_inner_approx_of_hasFDerivWithinAt {D : Set E} {f g : E → ℝ}
    {g' : E →L[ℝ] ℝ} {x₀ : E} (hf : ConvexOn ℝ D f) (hg : ConvexOn ℝ D g)
    (hx₀ : x₀ ∈ D) (hg' : HasFDerivWithinAt g g' D x₀) :
    Convex ℝ (ccpMinorantSet D f g g' x₀) ∧
      ccpMinorantSet D f g g' x₀ ⊆ dcSublevelSet D f g ∧
      (x₀ ∈ ccpMinorantSet D f g g' x₀ ↔ f x₀ - g x₀ ≤ 0) :=
  ⟨convex_ccpMinorantSet hf,
   ccpMinorantSet_subset_dcSublevelSet (add_apply_sub_le_of_hasFDerivWithinAt hg hx₀ hg'),
   mem_ccpMinorantSet_self_iff hx₀⟩

/-- **Differentiable CCP inner-approximation theorem (global Fréchet derivative version)**. -/
theorem ccp_inner_approx_of_hasFDerivAt {D : Set E} {f g : E → ℝ}
    {g' : E →L[ℝ] ℝ} {x₀ : E} (hf : ConvexOn ℝ D f) (hg : ConvexOn ℝ D g)
    (hx₀ : x₀ ∈ D) (hg' : HasFDerivAt g g' x₀) :
    Convex ℝ (ccpMinorantSet D f g g' x₀) ∧
      ccpMinorantSet D f g g' x₀ ⊆ dcSublevelSet D f g ∧
      (x₀ ∈ ccpMinorantSet D f g g' x₀ ↔ f x₀ - g x₀ ≤ 0) :=
  ccp_inner_approx_of_hasFDerivWithinAt hf hg hx₀ hg'.hasFDerivWithinAt

end GeneralCCP

end PolarizationAndCCP

/-! ### 2. Exact Difference-of-Convex Reformulation of AC-OPF -/

section DCReformulation

variable {N G E : Type*}

/-- Difference-of-convex diagonal lower inequality `(3a)`:
`c_{ii} ≥ (v_i^re)^2 + (v_i^im)^2` for every bus `i`. -/
def IsDCVoltageDiagLower (x : ACState N G E) : Prop :=
  ∀ i : N, x.vRe i ^ 2 + x.vIm i ^ 2 ≤ x.cDiag i

lemma isDCVoltageDiagLower_def :
    IsDCVoltageDiagLower (N := N) (G := G) (E := E) =
      fun x ↦ ∀ i : N, x.vRe i ^ 2 + x.vIm i ^ 2 ≤ x.cDiag i := rfl

@[simp, grind =] lemma isDCVoltageDiagLower_iff (x : ACState N G E) :
    IsDCVoltageDiagLower x ↔ ∀ i : N, x.vRe i ^ 2 + x.vIm i ^ 2 ≤ x.cDiag i := Iff.rfl

/-- Difference-of-convex diagonal upper inequality `(3b)`:
`c_{ii} ≤ (v_i^re)^2 + (v_i^im)^2` for every bus `i`. -/
def IsDCVoltageDiagUpper (x : ACState N G E) : Prop :=
  ∀ i : N, x.cDiag i ≤ x.vRe i ^ 2 + x.vIm i ^ 2

lemma isDCVoltageDiagUpper_def :
    IsDCVoltageDiagUpper (N := N) (G := G) (E := E) =
      fun x ↦ ∀ i : N, x.cDiag i ≤ x.vRe i ^ 2 + x.vIm i ^ 2 := rfl

@[simp, grind =] lemma isDCVoltageDiagUpper_iff (x : ACState N G E) :
    IsDCVoltageDiagUpper x ↔ ∀ i : N, x.cDiag i ≤ x.vRe i ^ 2 + x.vIm i ^ 2 := Iff.rfl

/-- Difference-of-convex cosine lower inequality `(3c)`. -/
def IsDCCosLower (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E,
    (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
      (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e ≤
    (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
      (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2

lemma isDCCosLower_def (grid : PowerGrid N G E) :
    IsDCCosLower grid = fun x ↦ ∀ e : E,
      (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
        (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e ≤
      (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
        (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 := rfl

@[simp, grind =] lemma isDCCosLower_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsDCCosLower grid x ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e ≤
        (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 := Iff.rfl

/-- Difference-of-convex cosine upper inequality `(3d)`. -/
def IsDCCosUpper (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E,
    (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
      (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e ≤
    (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
      (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2

lemma isDCCosUpper_def (grid : PowerGrid N G E) :
    IsDCCosUpper grid = fun x ↦ ∀ e : E,
      (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
        (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e ≤
      (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
        (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 := rfl

@[simp, grind =] lemma isDCCosUpper_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsDCCosUpper grid x ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e ≤
        (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 := Iff.rfl

/-- Difference-of-convex sine upper inequality `(3e)`. -/
def IsDCSinUpper (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E,
    (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
      (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e ≤
    (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
      (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2

lemma isDCSinUpper_def (grid : PowerGrid N G E) :
    IsDCSinUpper grid = fun x ↦ ∀ e : E,
      (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
        (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e ≤
      (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
        (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 := rfl

@[simp, grind =] lemma isDCSinUpper_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsDCSinUpper grid x ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e ≤
        (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 := Iff.rfl

/-- Difference-of-convex sine lower inequality `(3f)`. -/
def IsDCSinLower (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  ∀ e : E,
    (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
      (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e ≤
    (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
      (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2

lemma isDCSinLower_def (grid : PowerGrid N G E) :
    IsDCSinLower grid = fun x ↦ ∀ e : E,
      (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
        (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e ≤
      (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
        (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 := rfl

@[simp, grind =] lemma isDCSinLower_iff (grid : PowerGrid N G E) (x : ACState N G E) :
    IsDCSinLower grid x ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e ≤
        (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 := Iff.rfl

/-- Conjunction of all six difference-of-convex voltage constraints `(3a)`–`(3f)`. -/
def IsDCVoltageReformulation (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsDCVoltageDiagLower x ∧ IsDCVoltageDiagUpper x ∧ IsDCCosLower grid x ∧
    IsDCCosUpper grid x ∧ IsDCSinUpper grid x ∧ IsDCSinLower grid x

lemma isDCVoltageReformulation_def (grid : PowerGrid N G E) :
    IsDCVoltageReformulation grid = fun x ↦
      IsDCVoltageDiagLower x ∧ IsDCVoltageDiagUpper x ∧ IsDCCosLower grid x ∧
        IsDCCosUpper grid x ∧ IsDCSinUpper grid x ∧ IsDCSinLower grid x := rfl

@[simp, grind =] lemma isDCVoltageReformulation_iff
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsDCVoltageReformulation grid x ↔
      IsDCVoltageDiagLower x ∧ IsDCVoltageDiagUpper x ∧ IsDCCosLower grid x ∧
        IsDCCosUpper grid x ∧ IsDCSinUpper grid x ∧ IsDCSinLower grid x := Iff.rfl

/-- Feasibility predicate for the exact difference-of-convex AC-OPF reformulation. -/
def IsDCFeasible [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) : Prop :=
  IsLinearConicCore grid x ∧ IsDCVoltageReformulation grid x

lemma isDCFeasible_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsDCFeasible grid = fun x ↦ IsLinearConicCore grid x ∧ IsDCVoltageReformulation grid x := rfl

@[simp, grind =] lemma isDCFeasible_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsDCFeasible grid x ↔ IsLinearConicCore grid x ∧ IsDCVoltageReformulation grid x := Iff.rfl

/-- Feasible region of the exact difference-of-convex AC-OPF reformulation. -/
def dcFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) : Set (ACState N G E) :=
  {x | IsDCFeasible grid x}

lemma dcFeasibleSet_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    dcFeasibleSet grid = {x | IsDCFeasible grid x} := rfl

@[simp, grind =] lemma mem_dcFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    x ∈ dcFeasibleSet grid ↔ IsDCFeasible grid x := Iff.rfl

/-- Global optimality predicate for the difference-of-convex AC-OPF reformulation. -/
def IsDCOptimal [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xStar : ACState N G E) : Prop :=
  xStar ∈ dcFeasibleSet grid ∧ ∀ x ∈ dcFeasibleSet grid, acObjective grid xStar ≤ acObjective grid x

lemma isDCOptimal_def [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsDCOptimal grid = fun xStar ↦
      xStar ∈ dcFeasibleSet grid ∧
        ∀ x ∈ dcFeasibleSet grid, acObjective grid xStar ≤ acObjective grid x := rfl

@[simp, grind =] lemma isDCOptimal_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xStar : ACState N G E) :
    IsDCOptimal grid xStar ↔
      xStar ∈ dcFeasibleSet grid ∧
        ∀ x ∈ dcFeasibleSet grid, acObjective grid xStar ≤ acObjective grid x := Iff.rfl

/-- Equivalence of diagonal DC inequalities `(3a)`–`(3b)` with `IsDiagVoltageLift`. -/
theorem isDCVoltageDiag_iff_isDiagVoltageLift (x : ACState N G E) :
    (IsDCVoltageDiagLower x ∧ IsDCVoltageDiagUpper x) ↔ IsDiagVoltageLift x := by
  rw [isDCVoltageDiagLower_iff, isDCVoltageDiagUpper_iff, isDiagVoltageLift_iff, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · intro h; exact ⟨h.ge, h.le⟩

/-- Equivalence of cosine DC inequalities `(3c)`–`(3d)` with `IsCosVoltageLift`. -/
theorem isDCCos_iff_isCosVoltageLift (grid : PowerGrid N G E) (x : ACState N G E) :
    (IsDCCosLower grid x ∧ IsDCCosUpper grid x) ↔ IsCosVoltageLift grid x := by
  rw [isDCCosLower_iff, isDCCosUpper_iff, isCosVoltageLift_iff, ← forall_and]
  refine forall_congr' fun e ↦ ?_
  constructor
  · rintro ⟨hlo, hhi⟩; linarith
  · intro h; rw [h]; constructor <;> linarith

/-- Equivalence of sine DC inequalities `(3e)`–`(3f)` with `IsSinVoltageLift`. -/
theorem isDCSin_iff_isSinVoltageLift (grid : PowerGrid N G E) (x : ACState N G E) :
    (IsDCSinUpper grid x ∧ IsDCSinLower grid x) ↔ IsSinVoltageLift grid x := by
  rw [isDCSinUpper_iff, isDCSinLower_iff, isSinVoltageLift_iff, ← forall_and]
  refine forall_congr' fun e ↦ ?_
  constructor
  · rintro ⟨hhi, hlo⟩; linarith
  · intro h; rw [h]; constructor <;> linarith

/-- **Exact voltage-lift equivalence**: `(3a)`–`(3f)` hold iff `IsExactVoltageLift` holds. -/
theorem isDCVoltageReformulation_iff_isExactVoltageLift
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsDCVoltageReformulation grid x ↔ IsExactVoltageLift grid x := by
  rw [isDCVoltageReformulation_iff, isExactVoltageLift_iff]
  have h1 := isDCVoltageDiag_iff_isDiagVoltageLift x
  have h2 := isDCCos_iff_isCosVoltageLift grid x
  have h3 := isDCSin_iff_isSinVoltageLift grid x
  tauto

/-- Feasibility equivalence between the difference-of-convex reformulation and AC-OPF. -/
theorem isDCFeasible_iff_isACFeasible [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsDCFeasible grid x ↔ IsACFeasible grid x := by
  rw [isDCFeasible_iff, isACFeasible_iff, isDCVoltageReformulation_iff_isExactVoltageLift]

/-- Exact equality of feasible sets `dcFeasibleSet grid = acFeasibleSet grid`. -/
theorem dcFeasibleSet_eq_acFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    dcFeasibleSet grid = acFeasibleSet grid := by
  ext x
  exact isDCFeasible_iff_isACFeasible grid x

/-- Global optimal-solution equivalence between `IsDCOptimal` and `IsACOptimal`. -/
theorem isDCOptimal_iff_isACOptimal [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (xStar : ACState N G E) :
    IsDCOptimal grid xStar ↔ IsACOptimal grid xStar := by
  rw [isDCOptimal_iff, isACOptimal_iff, dcFeasibleSet_eq_acFeasibleSet]

end DCReformulation

/-! ### 3. QCAC Convexification, Slack Variables, and Penalized Objective -/

section QCACDefinitions

/-- Nonnegative relaxation slack vector `(ξ_i^c, ξ_{ij}^c, ξ_{ij}^s)` for the QCAC
approximation. -/
@[ext] structure QCACSlack (N E : Type*) where
  /-- Diagonal voltage-lifting slack variable `ξ_i^c` at bus `i`. -/
  xiCDiag : N → ℝ
  /-- Cosine branch-lifting slack variable `ξ_{ij}^c` on branch `e`. -/
  xiCBranch : E → ℝ
  /-- Sine branch-lifting slack variable `ξ_{ij}^s` on branch `e`. -/
  xiSBranch : E → ℝ

/-- Ambient three-fold product of real function spaces canonically isomorphic to
`QCACSlack N E`. -/
abbrev QCACSlackCoord (N E : Type*) : Type _ :=
  (N → ℝ) × (E → ℝ) × (E → ℝ)

namespace QCACSlack

section AlgebraAndTopology

variable {N E : Type*}

/-- Canonical bijection between `QCACSlack N E` and `QCACSlackCoord N E`. -/
def coordEquiv (N E : Type*) : QCACSlack N E ≃ QCACSlackCoord N E where
  toFun xi := (xi.xiCDiag, xi.xiCBranch, xi.xiSBranch)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma coordEquiv_apply (xi : QCACSlack N E) :
    coordEquiv N E xi = (xi.xiCDiag, xi.xiCBranch, xi.xiSBranch) := rfl
@[simp, grind =] lemma coordEquiv_symm_apply (y : QCACSlackCoord N E) :
    (coordEquiv N E).symm y = ⟨y.1, y.2.1, y.2.2⟩ := rfl

/-- Zero slack vector. -/
instance : Zero (QCACSlack N E) where zero := ⟨0, 0, 0⟩
/-- Default inhabited slack vector. -/
instance : Inhabited (QCACSlack N E) := ⟨0⟩
/-- Coordinatewise addition on `QCACSlack N E`. -/
instance : Add (QCACSlack N E) where
  add a b := ⟨a.xiCDiag + b.xiCDiag, a.xiCBranch + b.xiCBranch, a.xiSBranch + b.xiSBranch⟩
/-- Coordinatewise negation on `QCACSlack N E`. -/
instance : Neg (QCACSlack N E) where
  neg a := ⟨-a.xiCDiag, -a.xiCBranch, -a.xiSBranch⟩
/-- Coordinatewise subtraction on `QCACSlack N E`. -/
instance : Sub (QCACSlack N E) where
  sub a b := ⟨a.xiCDiag - b.xiCDiag, a.xiCBranch - b.xiCBranch, a.xiSBranch - b.xiSBranch⟩
/-- Coordinatewise scalar multiplication on `QCACSlack N E`. -/
instance {M : Type*} [SMul M ℝ] : SMul M (QCACSlack N E) where
  smul c a := ⟨c • a.xiCDiag, c • a.xiCBranch, c • a.xiSBranch⟩

@[simp, grind =] lemma zero_xiCDiag : (0 : QCACSlack N E).xiCDiag = 0 := rfl
@[simp, grind =] lemma zero_xiCBranch : (0 : QCACSlack N E).xiCBranch = 0 := rfl
@[simp, grind =] lemma zero_xiSBranch : (0 : QCACSlack N E).xiSBranch = 0 := rfl
@[simp, grind =] lemma add_xiCDiag (a b : QCACSlack N E) :
    (a + b).xiCDiag = a.xiCDiag + b.xiCDiag := rfl
@[simp, grind =] lemma add_xiCBranch (a b : QCACSlack N E) :
    (a + b).xiCBranch = a.xiCBranch + b.xiCBranch := rfl
@[simp, grind =] lemma add_xiSBranch (a b : QCACSlack N E) :
    (a + b).xiSBranch = a.xiSBranch + b.xiSBranch := rfl
@[simp, grind =] lemma neg_xiCDiag (a : QCACSlack N E) : (-a).xiCDiag = -a.xiCDiag := rfl
@[simp, grind =] lemma neg_xiCBranch (a : QCACSlack N E) : (-a).xiCBranch = -a.xiCBranch := rfl
@[simp, grind =] lemma neg_xiSBranch (a : QCACSlack N E) : (-a).xiSBranch = -a.xiSBranch := rfl
@[simp, grind =] lemma sub_xiCDiag (a b : QCACSlack N E) :
    (a - b).xiCDiag = a.xiCDiag - b.xiCDiag := rfl
@[simp, grind =] lemma sub_xiCBranch (a b : QCACSlack N E) :
    (a - b).xiCBranch = a.xiCBranch - b.xiCBranch := rfl
@[simp, grind =] lemma sub_xiSBranch (a b : QCACSlack N E) :
    (a - b).xiSBranch = a.xiSBranch - b.xiSBranch := rfl
@[simp, grind =] lemma smul_xiCDiag {M : Type*} [SMul M ℝ] (c : M) (a : QCACSlack N E) :
    (c • a).xiCDiag = c • a.xiCDiag := rfl
@[simp, grind =] lemma smul_xiCBranch {M : Type*} [SMul M ℝ] (c : M) (a : QCACSlack N E) :
    (c • a).xiCBranch = c • a.xiCBranch := rfl
@[simp, grind =] lemma smul_xiSBranch {M : Type*} [SMul M ℝ] (c : M) (a : QCACSlack N E) :
    (c • a).xiSBranch = c • a.xiSBranch := rfl

/-- Additive commutative group structure on `QCACSlack N E`. -/
instance : AddCommGroup (QCACSlack N E) :=
  (coordEquiv N E).injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive group isomorphism between `QCACSlack N E` and `QCACSlackCoord N E`. -/
def addEquiv (N E : Type*) : QCACSlack N E ≃+ QCACSlackCoord N E :=
  { coordEquiv N E with map_add' := fun _ _ ↦ rfl }

/-- Real vector space structure on `QCACSlack N E`. -/
instance : Module ℝ (QCACSlack N E) :=
  (coordEquiv N E).injective.module ℝ (addEquiv N E).toAddMonoidHom (fun _ _ ↦ rfl)

/-- Canonical real linear isomorphism between `QCACSlack N E` and `QCACSlackCoord N E`. -/
def linearEquiv (N E : Type*) : QCACSlack N E ≃ₗ[ℝ] QCACSlackCoord N E :=
  { coordEquiv N E with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma linearEquiv_apply (xi : QCACSlack N E) :
    linearEquiv N E xi = coordEquiv N E xi := rfl
@[simp, grind =] lemma linearEquiv_symm_apply (y : QCACSlackCoord N E) :
    (linearEquiv N E).symm y = (coordEquiv N E).symm y := rfl

/-- Product topology on `QCACSlack N E` induced from `QCACSlackCoord N E`. -/
instance : TopologicalSpace (QCACSlack N E) :=
  TopologicalSpace.induced (coordEquiv N E) inferInstance

/-- `QCACSlack.coordEquiv` is topologically inducing by definition of the induced topology. -/
theorem isInducing_coordEquiv : Topology.IsInducing (coordEquiv N E) := ⟨rfl⟩

/-- Canonical homeomorphism between `QCACSlack N E` and `QCACSlackCoord N E`. -/
def homeomorph (N E : Type*) : QCACSlack N E ≃ₜ QCACSlackCoord N E where
  toEquiv := coordEquiv N E
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] lemma homeomorph_apply (xi : QCACSlack N E) :
    homeomorph N E xi = coordEquiv N E xi := rfl
@[simp, grind =] lemma homeomorph_symm_apply (y : QCACSlackCoord N E) :
    (homeomorph N E).symm y = (coordEquiv N E).symm y := rfl

/-- Hausdorff separation on `QCACSlack N E`. -/
instance : T2Space (QCACSlack N E) := (homeomorph N E).isEmbedding.t2Space
/-- Topological additive group structure on `QCACSlack N E`. -/
instance : IsTopologicalAddGroup (QCACSlack N E) :=
  Topology.IsInducing.isTopologicalAddGroup (addEquiv N E).toAddMonoidHom isInducing_coordEquiv
/-- Continuous scalar multiplication on `QCACSlack N E`. -/
instance : ContinuousSMul ℝ (QCACSlack N E) :=
  Topology.IsInducing.continuousSMul isInducing_coordEquiv continuous_id fun {_ _} ↦ rfl

/-- Continuity criterion for maps into `QCACSlack N E` via coordinatewise continuity. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X]
    {xiCDiag : X → N → ℝ} {xiCBranch xiSBranch : X → E → ℝ}
    (hDiag : Continuous xiCDiag) (hC : Continuous xiCBranch) (hS : Continuous xiSBranch) :
    Continuous (fun a ↦ QCACSlack.mk (xiCDiag a) (xiCBranch a) (xiSBranch a)) := by
  rw [continuous_induced_rng]
  exact hDiag.prodMk (hC.prodMk hS)

private theorem continuous_coordEquiv : Continuous (coordEquiv N E) :=
  (homeomorph N E).continuous

/-- Continuity of the diagonal slack projection `QCACSlack.xiCDiag`. -/
@[fun_prop] theorem continuous_xiCDiag : Continuous (QCACSlack.xiCDiag (N := N) (E := E)) :=
  continuous_fst.comp continuous_coordEquiv
/-- Continuity of the cosine branch slack projection `QCACSlack.xiCBranch`. -/
@[fun_prop] theorem continuous_xiCBranch : Continuous (QCACSlack.xiCBranch (N := N) (E := E)) :=
  (continuous_fst.comp continuous_snd).comp continuous_coordEquiv
/-- Continuity of the sine branch slack projection `QCACSlack.xiSBranch`. -/
@[fun_prop] theorem continuous_xiSBranch : Continuous (QCACSlack.xiSBranch (N := N) (E := E)) :=
  (continuous_snd.comp continuous_snd).comp continuous_coordEquiv

/-- Continuity of `xi ↦ xi.xiCDiag i` for each bus `i`. -/
@[fun_prop] theorem continuous_xiCDiag_apply (i : N) :
    Continuous (fun xi : QCACSlack N E ↦ xi.xiCDiag i) :=
  (continuous_apply i).comp continuous_xiCDiag
/-- Continuity of `xi ↦ xi.xiCBranch e` for each branch `e`. -/
@[fun_prop] theorem continuous_xiCBranch_apply (e : E) :
    Continuous (fun xi : QCACSlack N E ↦ xi.xiCBranch e) :=
  (continuous_apply e).comp continuous_xiCBranch
/-- Continuity of `xi ↦ xi.xiSBranch e` for each branch `e`. -/
@[fun_prop] theorem continuous_xiSBranch_apply (e : E) :
    Continuous (fun xi : QCACSlack N E ↦ xi.xiSBranch e) :=
  (continuous_apply e).comp continuous_xiSBranch

/-- Linear coordinate projection onto `xiCDiag`. -/
def xiCDiagLM : QCACSlack N E →ₗ[ℝ] (N → ℝ) := ⟨⟨QCACSlack.xiCDiag, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `xiCBranch`. -/
def xiCBranchLM : QCACSlack N E →ₗ[ℝ] (E → ℝ) :=
  ⟨⟨QCACSlack.xiCBranch, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear coordinate projection onto `xiSBranch`. -/
def xiSBranchLM : QCACSlack N E →ₗ[ℝ] (E → ℝ) :=
  ⟨⟨QCACSlack.xiSBranch, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma xiCDiagLM_apply (xi : QCACSlack N E) : xiCDiagLM xi = xi.xiCDiag := rfl
@[simp, grind =] lemma xiCBranchLM_apply (xi : QCACSlack N E) : xiCBranchLM xi = xi.xiCBranch := rfl
@[simp, grind =] lemma xiSBranchLM_apply (xi : QCACSlack N E) : xiSBranchLM xi = xi.xiSBranch := rfl

end AlgebraAndTopology

end QCACSlack

section SlackAndConstraints

variable {N G E : Type*}

/-- Total slack penalty sum `∑_{i ∈ 𝒩} ξ_i^c + ∑_{(i,j) ∈ ℰ} (ξ_{ij}^c + ξ_{ij}^s)`. -/
def totalSlack [Fintype N] [Fintype E] (xi : QCACSlack N E) : ℝ :=
  (∑ i : N, xi.xiCDiag i) + ∑ e : E, (xi.xiCBranch e + xi.xiSBranch e)

lemma totalSlack_def [Fintype N] [Fintype E] :
    totalSlack (N := N) (E := E) =
      fun xi ↦ (∑ i : N, xi.xiCDiag i) + ∑ e : E, (xi.xiCBranch e + xi.xiSBranch e) := rfl

lemma totalSlack_apply [Fintype N] [Fintype E] (xi : QCACSlack N E) :
    totalSlack xi = (∑ i : N, xi.xiCDiag i) + ∑ e : E, (xi.xiCBranch e + xi.xiSBranch e) := rfl

@[simp, grind =] theorem totalSlack_zero [Fintype N] [Fintype E] :
    totalSlack (0 : QCACSlack N E) = 0 := by simp [totalSlack_apply]

@[simp, grind =] theorem totalSlack_add [Fintype N] [Fintype E] (a b : QCACSlack N E) :
    totalSlack (a + b) = totalSlack a + totalSlack b := by
  simp only [totalSlack_apply, QCACSlack.add_xiCDiag, QCACSlack.add_xiCBranch,
    QCACSlack.add_xiSBranch, Pi.add_apply, Finset.sum_add_distrib]
  ring

@[simp, grind =] theorem totalSlack_neg [Fintype N] [Fintype E] (a : QCACSlack N E) :
    totalSlack (-a) = -totalSlack a := by
  simp only [totalSlack_apply, QCACSlack.neg_xiCDiag, QCACSlack.neg_xiCBranch,
    QCACSlack.neg_xiSBranch, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

@[simp, grind =] theorem totalSlack_sub [Fintype N] [Fintype E] (a b : QCACSlack N E) :
    totalSlack (a - b) = totalSlack a - totalSlack b := by
  rw [sub_eq_add_neg, totalSlack_add, totalSlack_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem totalSlack_smul [Fintype N] [Fintype E] (c : ℝ) (a : QCACSlack N E) :
    totalSlack (c • a) = c * totalSlack a := by
  simp only [totalSlack_apply, QCACSlack.smul_xiCDiag, QCACSlack.smul_xiCBranch,
    QCACSlack.smul_xiSBranch, Pi.smul_apply, smul_eq_mul, ← mul_add, ← Finset.mul_sum]

/-- Real linear functional evaluating `totalSlack`. -/
def totalSlackLM [Fintype N] [Fintype E] : QCACSlack N E →ₗ[ℝ] ℝ where
  toFun := totalSlack
  map_add' := totalSlack_add
  map_smul' := totalSlack_smul

@[simp, grind =] lemma totalSlackLM_apply [Fintype N] [Fintype E] (xi : QCACSlack N E) :
    totalSlackLM xi = totalSlack xi := rfl

/-- Continuity of `totalSlack` on `QCACSlack N E`. -/
@[fun_prop] theorem continuous_totalSlack [Fintype N] [Fintype E] :
    Continuous (totalSlack (N := N) (E := E)) := by
  rw [totalSlack_def]
  exact (continuous_finsetSum _ fun i _ ↦ QCACSlack.continuous_xiCDiag_apply i).add
    (continuous_finsetSum _ fun e _ ↦
      (QCACSlack.continuous_xiCBranch_apply e).add (QCACSlack.continuous_xiSBranch_apply e))

/-- Penalized QCAC objective `(4a)`: `acObjective grid x + rho * totalSlack xi`. -/
def qcacObjective [Fintype N] [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (rho : ℝ) (x : ACState N G E) (xi : QCACSlack N E) : ℝ :=
  acObjective grid x + rho * totalSlack xi

lemma qcacObjective_def [Fintype N] [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (rho : ℝ) :
    qcacObjective grid rho = fun x xi ↦ acObjective grid x + rho * totalSlack xi := rfl

@[simp, grind =] lemma qcacObjective_apply [Fintype N] [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (rho : ℝ) (x : ACState N G E) (xi : QCACSlack N E) :
    qcacObjective grid rho x xi = acObjective grid x + rho * totalSlack xi := rfl

/-- QCAC diagonal lower inequality `(4b)`: `(v_i^re)^2 + (v_i^im)^2 ≤ c_{ii}` for every `i`. -/
def IsQCACDiagLower (x : ACState N G E) : Prop :=
  ∀ i : N, x.vRe i ^ 2 + x.vIm i ^ 2 ≤ x.cDiag i

lemma isQCACDiagLower_def :
    IsQCACDiagLower (N := N) (G := G) (E := E) =
      fun x ↦ ∀ i : N, x.vRe i ^ 2 + x.vIm i ^ 2 ≤ x.cDiag i := rfl

@[simp, grind =] lemma isQCACDiagLower_iff (x : ACState N G E) :
    IsQCACDiagLower x ↔ ∀ i : N, x.vRe i ^ 2 + x.vIm i ^ 2 ≤ x.cDiag i := Iff.rfl

/-- QCAC diagonal upper inequality `(4c)` linearized around `(vBaseRe, vBaseIm)`. -/
def IsQCACDiagUpper (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) : Prop :=
  ∀ i : N,
    x.cDiag i ≤
      2 * (vBaseRe i * x.vRe i + vBaseIm i * x.vIm i) -
        (vBaseRe i ^ 2 + vBaseIm i ^ 2) + xi.xiCDiag i

lemma isQCACDiagUpper_def (vBaseRe vBaseIm : N → ℝ) :
    IsQCACDiagUpper (N := N) (G := G) (E := E) vBaseRe vBaseIm =
      fun x xi ↦ ∀ i : N,
        x.cDiag i ≤
          2 * (vBaseRe i * x.vRe i + vBaseIm i * x.vIm i) -
            (vBaseRe i ^ 2 + vBaseIm i ^ 2) + xi.xiCDiag i := rfl

@[simp, grind =] lemma isQCACDiagUpper_iff (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACDiagUpper vBaseRe vBaseIm x xi ↔
      ∀ i : N,
        x.cDiag i ≤
          2 * (vBaseRe i * x.vRe i + vBaseIm i * x.vIm i) -
            (vBaseRe i ^ 2 + vBaseIm i ^ 2) + xi.xiCDiag i := Iff.rfl

/-- QCAC cosine lower inequality `(4d)` linearized around `(vBaseRe, vBaseIm)`. -/
def IsQCACCosLower (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) : Prop :=
  ∀ e : E,
    (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
      (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e ≤
    xi.xiCBranch e +
      2 * (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) *
          (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) +
      2 * (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) *
          (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) -
      ((vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
        (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2)

lemma isQCACCosLower_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsQCACCosLower grid vBaseRe vBaseIm = fun x xi ↦ ∀ e : E,
      (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
        (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e ≤
      xi.xiCBranch e +
        2 * (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) *
            (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) +
        2 * (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) *
            (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) -
        ((vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
          (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2) := rfl

@[simp, grind =] lemma isQCACCosLower_iff (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACCosLower grid vBaseRe vBaseIm x xi ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 - 4 * x.cBranch e ≤
        xi.xiCBranch e +
          2 * (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) *
              (vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) +
          2 * (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) *
              (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) -
          ((vBaseRe (grid.busFrom e) - vBaseRe (grid.busTo e)) ^ 2 +
            (vBaseIm (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2) := Iff.rfl

/-- QCAC cosine upper inequality `(4e)` linearized around `(vBaseRe, vBaseIm)`. -/
def IsQCACCosUpper (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) : Prop :=
  ∀ e : E,
    (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
      (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e ≤
    xi.xiCBranch e +
      2 * (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) *
          (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) +
      2 * (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) *
          (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) -
      ((vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
        (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2)

lemma isQCACCosUpper_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsQCACCosUpper grid vBaseRe vBaseIm = fun x xi ↦ ∀ e : E,
      (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
        (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e ≤
      xi.xiCBranch e +
        2 * (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) *
            (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) +
        2 * (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) *
            (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) -
        ((vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
          (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2) := rfl

@[simp, grind =] lemma isQCACCosUpper_iff (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACCosUpper grid vBaseRe vBaseIm x xi ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) - x.vRe (grid.busTo e)) ^ 2 +
          (x.vIm (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 + 4 * x.cBranch e ≤
        xi.xiCBranch e +
          2 * (x.vRe (grid.busFrom e) + x.vRe (grid.busTo e)) *
              (vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) +
          2 * (x.vIm (grid.busFrom e) + x.vIm (grid.busTo e)) *
              (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) -
          ((vBaseRe (grid.busFrom e) + vBaseRe (grid.busTo e)) ^ 2 +
            (vBaseIm (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2) := Iff.rfl

/-- QCAC sine upper inequality `(4f)` linearized around `(vBaseRe, vBaseIm)`. -/
def IsQCACSinUpper (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) : Prop :=
  ∀ e : E,
    (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
      (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e ≤
    xi.xiSBranch e +
      2 * (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) *
          (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) +
      2 * (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) *
          (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) -
      ((vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
        (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2)

lemma isQCACSinUpper_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsQCACSinUpper grid vBaseRe vBaseIm = fun x xi ↦ ∀ e : E,
      (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
        (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e ≤
      xi.xiSBranch e +
        2 * (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) *
            (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) +
        2 * (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) *
            (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) -
        ((vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
          (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2) := rfl

@[simp, grind =] lemma isQCACSinUpper_iff (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACSinUpper grid vBaseRe vBaseIm x xi ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) ^ 2 + 4 * x.sBranch e ≤
        xi.xiSBranch e +
          2 * (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) *
              (vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) +
          2 * (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) *
              (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) -
          ((vBaseRe (grid.busFrom e) + vBaseIm (grid.busTo e)) ^ 2 +
            (vBaseRe (grid.busTo e) - vBaseIm (grid.busFrom e)) ^ 2) := Iff.rfl

/-- QCAC sine lower inequality `(4g)` linearized around `(vBaseRe, vBaseIm)`. -/
def IsQCACSinLower (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) : Prop :=
  ∀ e : E,
    (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
      (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e ≤
    xi.xiSBranch e +
      2 * (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) *
          (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) +
      2 * (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) *
          (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) -
      ((vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
        (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2)

lemma isQCACSinLower_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsQCACSinLower grid vBaseRe vBaseIm = fun x xi ↦ ∀ e : E,
      (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
        (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e ≤
      xi.xiSBranch e +
        2 * (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) *
            (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) +
        2 * (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) *
            (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) -
        ((vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
          (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2) := rfl

@[simp, grind =] lemma isQCACSinLower_iff (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACSinLower grid vBaseRe vBaseIm x xi ↔
      ∀ e : E,
        (x.vRe (grid.busFrom e) + x.vIm (grid.busTo e)) ^ 2 +
          (x.vRe (grid.busTo e) - x.vIm (grid.busFrom e)) ^ 2 - 4 * x.sBranch e ≤
        xi.xiSBranch e +
          2 * (x.vRe (grid.busFrom e) - x.vIm (grid.busTo e)) *
              (vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) +
          2 * (x.vRe (grid.busTo e) + x.vIm (grid.busFrom e)) *
              (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) -
          ((vBaseRe (grid.busFrom e) - vBaseIm (grid.busTo e)) ^ 2 +
            (vBaseRe (grid.busTo e) + vBaseIm (grid.busFrom e)) ^ 2) := Iff.rfl

/-- Nonnegativity constraints `(4h)`–`(4j)` on all QCAC slack variables. -/
def IsQCACSlackNonneg (xi : QCACSlack N E) : Prop :=
  (∀ i : N, 0 ≤ xi.xiCDiag i) ∧ (∀ e : E, 0 ≤ xi.xiCBranch e) ∧ (∀ e : E, 0 ≤ xi.xiSBranch e)

lemma isQCACSlackNonneg_def :
    IsQCACSlackNonneg (N := N) (E := E) = fun xi ↦
      (∀ i : N, 0 ≤ xi.xiCDiag i) ∧ (∀ e : E, 0 ≤ xi.xiCBranch e) ∧
        (∀ e : E, 0 ≤ xi.xiSBranch e) := rfl

@[simp, grind =] lemma isQCACSlackNonneg_iff (xi : QCACSlack N E) :
    IsQCACSlackNonneg xi ↔
      (∀ i : N, 0 ≤ xi.xiCDiag i) ∧ (∀ e : E, 0 ≤ xi.xiCBranch e) ∧
        (∀ e : E, 0 ≤ xi.xiSBranch e) := Iff.rfl

/-- Zero slack satisfies `IsQCACSlackNonneg`. -/
theorem isQCACSlackNonneg_zero : IsQCACSlackNonneg (0 : QCACSlack N E) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Nonnegativity of `totalSlack` for any nonnegative slack vector. -/
theorem totalSlack_nonneg [Fintype N] [Fintype E] {xi : QCACSlack N E}
    (hxi : IsQCACSlackNonneg xi) : 0 ≤ totalSlack xi := by
  rw [totalSlack_apply]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hxi.1 i)
    (Finset.sum_nonneg fun e _ ↦ add_nonneg (hxi.2.1 e) (hxi.2.2 e))

/-- Under `IsQCACSlackNonneg`, `totalSlack xi = 0` holds if and only if `xi = 0`. -/
theorem totalSlack_eq_zero_iff [Fintype N] [Fintype E] {xi : QCACSlack N E}
    (hxi : IsQCACSlackNonneg xi) : totalSlack xi = 0 ↔ xi = 0 := by
  constructor
  · intro htot
    rw [totalSlack_apply] at htot
    have hsum1 : 0 ≤ ∑ i : N, xi.xiCDiag i := Finset.sum_nonneg fun i _ ↦ hxi.1 i
    have hsum2 : 0 ≤ ∑ e : E, (xi.xiCBranch e + xi.xiSBranch e) :=
      Finset.sum_nonneg fun e _ ↦ add_nonneg (hxi.2.1 e) (hxi.2.2 e)
    have h1 : ∑ i : N, xi.xiCDiag i = 0 := by linarith
    have h2 : ∑ e : E, (xi.xiCBranch e + xi.xiSBranch e) = 0 := by linarith
    have hdiag : ∀ i : N, xi.xiCDiag i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hxi.1 j).mp h1 i (Finset.mem_univ i)
    have hbr : ∀ e : E, xi.xiCBranch e + xi.xiSBranch e = 0 := fun e ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ add_nonneg (hxi.2.1 f) (hxi.2.2 f)).mp h2 e
        (Finset.mem_univ e)
    ext x
    · exact hdiag x
    · simp only [QCACSlack.zero_xiCBranch, Pi.zero_apply]
      linarith [hbr x, hxi.2.1 x, hxi.2.2 x]
    · simp only [QCACSlack.zero_xiSBranch, Pi.zero_apply]
      linarith [hbr x, hxi.2.1 x, hxi.2.2 x]
  · rintro rfl; exact totalSlack_zero

/-- Complete QCAC voltage convexification bundle `(4b)`–`(4j)` around `(vBaseRe, vBaseIm)`. -/
def IsQCACVoltageApprox (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) : Prop :=
  IsQCACDiagLower x ∧ IsQCACDiagUpper vBaseRe vBaseIm x xi ∧
    IsQCACCosLower grid vBaseRe vBaseIm x xi ∧ IsQCACCosUpper grid vBaseRe vBaseIm x xi ∧
    IsQCACSinUpper grid vBaseRe vBaseIm x xi ∧ IsQCACSinLower grid vBaseRe vBaseIm x xi ∧
    IsQCACSlackNonneg xi

lemma isQCACVoltageApprox_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsQCACVoltageApprox grid vBaseRe vBaseIm = fun x xi ↦
      IsQCACDiagLower x ∧ IsQCACDiagUpper vBaseRe vBaseIm x xi ∧
        IsQCACCosLower grid vBaseRe vBaseIm x xi ∧ IsQCACCosUpper grid vBaseRe vBaseIm x xi ∧
        IsQCACSinUpper grid vBaseRe vBaseIm x xi ∧ IsQCACSinLower grid vBaseRe vBaseIm x xi ∧
        IsQCACSlackNonneg xi := rfl

@[simp, grind =] lemma isQCACVoltageApprox_iff
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACVoltageApprox grid vBaseRe vBaseIm x xi ↔
      IsQCACDiagLower x ∧ IsQCACDiagUpper vBaseRe vBaseIm x xi ∧
        IsQCACCosLower grid vBaseRe vBaseIm x xi ∧ IsQCACCosUpper grid vBaseRe vBaseIm x xi ∧
        IsQCACSinUpper grid vBaseRe vBaseIm x xi ∧ IsQCACSinLower grid vBaseRe vBaseIm x xi ∧
        IsQCACSlackNonneg xi := Iff.rfl

/-- Joint `(ACState, QCACSlack)` set satisfying `IsQCACVoltageApprox`. -/
def qcacVoltageApproxSet (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Set (ACState N G E × QCACSlack N E) :=
  {p | IsQCACVoltageApprox grid vBaseRe vBaseIm p.1 p.2}

lemma qcacVoltageApproxSet_def (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    qcacVoltageApproxSet grid vBaseRe vBaseIm =
      {p | IsQCACVoltageApprox grid vBaseRe vBaseIm p.1 p.2} := rfl

@[simp, grind =] lemma mem_qcacVoltageApproxSet_iff
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (p : ACState N G E × QCACSlack N E) :
    p ∈ qcacVoltageApproxSet grid vBaseRe vBaseIm ↔
      IsQCACVoltageApprox grid vBaseRe vBaseIm p.1 p.2 := Iff.rfl

/-- Feasibility predicate for the full penalized QCAC problem `(4b)`–`(4j)` with
`IsLinearConicCore`. -/
def IsQCACFeasible [Fintype G] [Fintype E] (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) (xi : QCACSlack N E) : Prop :=
  IsLinearConicCore grid x ∧ IsQCACVoltageApprox grid vBaseRe vBaseIm x xi

lemma isQCACFeasible_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsQCACFeasible grid vBaseRe vBaseIm = fun x xi ↦
      IsLinearConicCore grid x ∧ IsQCACVoltageApprox grid vBaseRe vBaseIm x xi := rfl

@[simp, grind =] lemma isQCACFeasible_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ)
    (x : ACState N G E) (xi : QCACSlack N E) :
    IsQCACFeasible grid vBaseRe vBaseIm x xi ↔
      IsLinearConicCore grid x ∧ IsQCACVoltageApprox grid vBaseRe vBaseIm x xi := Iff.rfl

/-- Joint feasible region of the penalized QCAC problem. -/
def qcacFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    Set (ACState N G E × QCACSlack N E) :=
  {p | IsQCACFeasible grid vBaseRe vBaseIm p.1 p.2}

lemma qcacFeasibleSet_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    qcacFeasibleSet grid vBaseRe vBaseIm =
      {p | IsQCACFeasible grid vBaseRe vBaseIm p.1 p.2} := rfl

@[simp, grind =] lemma mem_qcacFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (p : ACState N G E × QCACSlack N E) :
    p ∈ qcacFeasibleSet grid vBaseRe vBaseIm ↔
      IsQCACFeasible grid vBaseRe vBaseIm p.1 p.2 := Iff.rfl

/-- Global optimality predicate for the penalized QCAC problem. -/
def IsQCACOptimal [Fintype N] [Fintype G] [Fintype E] (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (rho : ℝ) (xStar : ACState N G E) (xiStar : QCACSlack N E) :
    Prop :=
  (xStar, xiStar) ∈ qcacFeasibleSet grid vBaseRe vBaseIm ∧
    ∀ p ∈ qcacFeasibleSet grid vBaseRe vBaseIm,
      qcacObjective grid rho xStar xiStar ≤ qcacObjective grid rho p.1 p.2

lemma isQCACOptimal_def [Fintype N] [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (rho : ℝ) :
    IsQCACOptimal grid vBaseRe vBaseIm rho = fun xStar xiStar ↦
      (xStar, xiStar) ∈ qcacFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ p ∈ qcacFeasibleSet grid vBaseRe vBaseIm,
          qcacObjective grid rho xStar xiStar ≤ qcacObjective grid rho p.1 p.2 := rfl

@[simp, grind =] lemma isQCACOptimal_iff [Fintype N] [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (rho : ℝ)
    (xStar : ACState N G E) (xiStar : QCACSlack N E) :
    IsQCACOptimal grid vBaseRe vBaseIm rho xStar xiStar ↔
      (xStar, xiStar) ∈ qcacFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ p ∈ qcacFeasibleSet grid vBaseRe vBaseIm,
          qcacObjective grid rho xStar xiStar ≤ qcacObjective grid rho p.1 p.2 := Iff.rfl

/-- Feasibility predicate for the zero-slack restriction `ξ = 0` of QCAC. -/
def IsZeroSlackQCACFeasible [Fintype G] [Fintype E] (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) : Prop :=
  IsQCACFeasible grid vBaseRe vBaseIm x 0

lemma isZeroSlackQCACFeasible_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsZeroSlackQCACFeasible grid vBaseRe vBaseIm =
      fun x ↦ IsQCACFeasible grid vBaseRe vBaseIm x 0 := rfl

@[simp, grind =] lemma isZeroSlackQCACFeasible_iff_zero [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    IsZeroSlackQCACFeasible grid vBaseRe vBaseIm x ↔
      IsQCACFeasible grid vBaseRe vBaseIm x 0 := Iff.rfl

/-- Feasible region of the zero-slack restriction of QCAC. -/
def zeroSlackQCACFeasibleSet [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) : Set (ACState N G E) :=
  {x | IsZeroSlackQCACFeasible grid vBaseRe vBaseIm x}

lemma zeroSlackQCACFeasibleSet_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm =
      {x | IsZeroSlackQCACFeasible grid vBaseRe vBaseIm x} := rfl

@[simp, grind =] lemma mem_zeroSlackQCACFeasibleSet_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (x : ACState N G E) :
    x ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm ↔
      IsZeroSlackQCACFeasible grid vBaseRe vBaseIm x := Iff.rfl

/-- Global optimality predicate for the zero-slack restriction of QCAC. -/
def IsZeroSlackQCACOptimal [Fintype G] [Fintype E] (grid : PowerGrid N G E)
    (vBaseRe vBaseIm : N → ℝ) (xStar : ACState N G E) : Prop :=
  xStar ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm ∧
    ∀ x ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm,
      acObjective grid xStar ≤ acObjective grid x

lemma isZeroSlackQCACOptimal_def [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) :
    IsZeroSlackQCACOptimal grid vBaseRe vBaseIm = fun xStar ↦
      xStar ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ x ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm,
          acObjective grid xStar ≤ acObjective grid x := rfl

@[simp, grind =] lemma isZeroSlackQCACOptimal_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (vBaseRe vBaseIm : N → ℝ) (xStar : ACState N G E) :
    IsZeroSlackQCACOptimal grid vBaseRe vBaseIm xStar ↔
      xStar ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm ∧
        ∀ x ∈ zeroSlackQCACFeasibleSet grid vBaseRe vBaseIm,
          acObjective grid xStar ≤ acObjective grid x := Iff.rfl

end SlackAndConstraints

end QCACDefinitions

end Papers.arxiv_2501_05623
