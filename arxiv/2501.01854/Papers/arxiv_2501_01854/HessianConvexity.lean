module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan, "On extending the class of
   convex functions", arXiv:2501.01854v1, https://arxiv.org/abs/2501.01854v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GeometricProgramming.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Second-Derivative Hessian Convexity Criteria and Matrix Quadratic-Form Identities

This module provides the multivariable second-derivative convexity criteria, diagonal Sylvester
congruence lemmas, Hadamard quadratic-form identities, affine composition rules, and the
bivariate quartic monomial non-convexity example used throughout the formalization of
`arXiv:2501.01854`.

## Main declarations

* `Papers.«arxiv-2501.01854».convexOn_of_line_deriv2_nonneg` and
  `Papers.«arxiv-2501.01854».convexOn_univ_of_line_deriv2_nonneg`: convexity of a function on a
  convex domain (or all of `ι → ℝ`) from nonnegativity of directional second derivatives.
* `Papers.«arxiv-2501.01854».not_convexOn_of_line_deriv2_neg`: disproof of convexity from a
  strictly negative directional second derivative at an interior point.
* `Papers.«arxiv-2501.01854».convexOn_of_hessianQuadForm_nonneg` and
  `Papers.«arxiv-2501.01854».not_convexOn_of_hessianQuadForm_neg`: convexity and non-convexity
  criteria in terms of a matrix-valued Hessian `H p`.
* `Papers.«arxiv-2501.01854».posSemidef_diagonal_mul_mul_diagonal_iff`: Sylvester congruence
  invariance of positive semidefiniteness under strictly positive diagonal scaling.
* `Papers.«arxiv-2501.01854».dotProduct_mulVec_diagonal` and
  `Papers.«arxiv-2501.01854».dotProduct_mulVec_hadamard_vecMulVec`: quadratic-form identities for
  diagonal matrices and Hadamard products with rank-one outer products.
* `Papers.«arxiv-2501.01854».convexOn_comp_mulVec_of_mapsTo` and
  `Papers.«arxiv-2501.01854».convexOn_comp_affine_of_mapsTo`: preservation of convexity
  under linear and affine maps.
* `Papers.«arxiv-2501.01854».bivariateQuadQuartic`,
  `Papers.«arxiv-2501.01854».bivariateQuadQuarticHessian`,
  `Papers.«arxiv-2501.01854».det_bivariateQuadQuarticHessian`, and
  `Papers.«arxiv-2501.01854».not_convexOn_bivariateQuadQuartic_positiveOrthant`: the bivariate
  posynomial `f(x, y) = x^2 y^2` whose Hessian determinant `-12 x^2 y^2` is strictly negative on
  the positive orthant.

## Source correspondence

Corresponds to `conference_101719.tex`, Section 2 (Preliminaries,
lines 48–89) and Section 3 (`f(x, y) = x^2 y^2` example, lines 167–177, and affine composition
remark, line 202).
-/

public section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2501_01854

/-! ### 1. Directional Second-Derivative Convexity and Non-Convexity Criteria -/

section LineConvexity

variable {ι : Type*}

/-- If `D : Set (ι → ℝ)` is convex and `f : (ι → ℝ) → ℝ` is continuous on `D` with nonnegative
directional second derivatives along every line segment inside `D`, then `f` is convex on `D`. -/
theorem convexOn_of_line_deriv2_nonneg {D : Set (ι → ℝ)} (hD : Convex ℝ D)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f D)
    (hderiv : ∀ x ∈ D, ∀ y ∈ D, ∃ (g' g'' : ℝ → ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ f (x + s • (y - x))) (g' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ g'' t)) :
    ConvexOn ℝ D f := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → ι → ℝ := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D := by
    intro t ht
    have heq : γ t = (1 - t) • x + t • y := by
      ext i
      simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hD hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hg_cont : ContinuousOn (fun t ↦ f (γ t)) (Icc (0 : ℝ) 1) :=
    hf.comp hγ_cont.continuousOn hγ_mem
  obtain ⟨g', g'', hg', hg'', hg''_nonneg⟩ := hderiv x hx y hy
  have hinter : interior (Icc (0 : ℝ) (1 : ℝ)) = Ioo (0 : ℝ) (1 : ℝ) :=
    interior_Icc (a := (0 : ℝ)) (b := (1 : ℝ))
  have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ f (γ t)) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1) hg_cont
      (fun t ht ↦ (hg' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hg'' t (hinter ▸ ht)).hasDerivWithinAt)
      (fun t ht ↦ hg''_nonneg t (hinter ▸ ht))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hstep := hg_conv.2 h0 h1 ha hb hab
  have hγ0 : γ 0 = x := by ext i; simp [γ]
  have hγ1 : γ 1 = y := by ext i; simp [γ]
  have hγb : γ (a * 0 + b * 1) = a • x + b • y := by
    ext i
    have hi : a = 1 - b := eq_sub_of_add_eq hab
    simp only [γ, mul_zero, zero_add, mul_one, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, hi]
    ring
  simpa only [hγ0, hγ1, hγb, smul_eq_mul] using hstep

/-- Specialization of `convexOn_of_line_deriv2_nonneg` to `D = Set.univ`. -/
theorem convexOn_univ_of_line_deriv2_nonneg {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hderiv : ∀ p v : ι → ℝ, ∃ (g' g'' : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt (fun s ↦ f (p + s • v)) (g' t) t) ∧
      (∀ t : ℝ, HasDerivAt g' (g'' t) t) ∧
      (∀ t : ℝ, 0 ≤ g'' t)) :
    ConvexOn ℝ Set.univ f := by
  refine convexOn_of_line_deriv2_nonneg convex_univ hf.continuousOn fun x _ y _ ↦ ?_
  obtain ⟨g', g'', hg', hg'', hg''_nonneg⟩ := hderiv x (y - x)
  exact ⟨g', g'', fun t _ ↦ hg' t, fun t _ ↦ hg'' t, fun t _ ↦ hg''_nonneg t⟩

/-- If `D : Set (ι → ℝ)` is open, `p ∈ D`, `v : ι → ℝ`, and `t ↦ f (p + t • v)` has a strictly
negative second derivative at `t = 0`, then `f` is not convex on `D`. -/
theorem not_convexOn_of_line_deriv2_neg {D : Set (ι → ℝ)} (hD : IsOpen D)
    {f : (ι → ℝ) → ℝ} {p : ι → ℝ} (hp : p ∈ D) (v : ι → ℝ) {g' : ℝ → ℝ} {c : ℝ}
    (hg' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ f (p + s • v)) (g' t) t)
    (hg'' : HasDerivAt g' c 0) (hc : c < 0) :
    ¬ ConvexOn ℝ D f := by
  intro hf
  have hline_open : IsOpen {t : ℝ | p + t • v ∈ D} :=
    hD.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | p + t • v ∈ D} := by simpa using hp
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hline_open 0 h0_mem
  have hIoo_sub : Ioo (-δ) δ ⊆ {t : ℝ | p + t • v ∈ D} := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hline_conv : ConvexOn ℝ (Ioo (-δ) δ) (fun t ↦ f (p + t • v)) := by
    refine ⟨convex_Ioo (-δ) δ, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hcomb : p + (a • t₁ + b • t₂) • v = a • (p + t₁ • v) + b • (p + t₂ • v) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc p i + (a * t₁ + b * t₂) * v i
          = (a + b) * p i + (a * t₁ + b * t₂) * v i := by rw [hab, one_mul]
        _ = a * (p i + t₁ * v i) + b * (p i + t₂ * v i) := by ring
    rw [hcomb]
    exact hf.2 (hIoo_sub ht₁) (hIoo_sub ht₂) ha hb hab
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope g' 0 t := by
    have hlt_δ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ :=
      nhdsWithin_le_nhds (eventually_lt_nhds hδ_pos)
    have hgt_0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := eventually_mem_nhdsWithin
    have hg'_nhds : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt (fun s ↦ f (p + s • v)) (g' t) t :=
      nhdsWithin_le_nhds hg'
    filter_upwards [hlt_δ, hgt_0, hg'_nhds] with t htδ ht0 hgt
    have ht_Ioo : t ∈ Ioo (-δ) δ := ⟨by linarith, htδ⟩
    have hleft := hline_conv.le_slope_of_hasDerivAt h0_Ioo ht_Ioo ht0 hg'.self_of_nhds
    have hright := hline_conv.slope_le_of_hasDerivAt h0_Ioo ht_Ioo ht0 hgt
    have hg'_le : g' 0 ≤ g' t := hleft.trans hright
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hg'_le) ht0.le
  have htend := (hasDerivAt_iff_tendsto_slope.mp hg'').mono_left
    (nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
  have hc_nonneg : 0 ≤ c := ge_of_tendsto htend hslope_le
  linarith

end LineConvexity

/-! ### 2. Matrix-Valued Hessian Criteria -/

section HessianMatrixCriteria

variable {ι : Type*} [Fintype ι]

/-- If `D : Set (ι → ℝ)` is convex, `f : (ι → ℝ) → ℝ` is continuous on `D`, and along every line
segment in `D` the second derivative is given by the quadratic form `v ⬝ᵥ (H (p + t • v) *ᵥ v)`
for positive semidefinite matrices `H q`, then `f` is convex on `D`. -/
theorem convexOn_of_hessianQuadForm_nonneg {D : Set (ι → ℝ)} (hD : Convex ℝ D)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f D) (H : (ι → ℝ) → Matrix ι ι ℝ)
    (hderiv : ∀ p ∈ D, ∀ v : ι → ℝ, ∃ g' : ℝ → ℝ,
      (∀ t : ℝ, p + t • v ∈ D → HasDerivAt (fun s ↦ f (p + s • v)) (g' t) t) ∧
      (∀ t : ℝ, p + t • v ∈ D → HasDerivAt g' (v ⬝ᵥ (H (p + t • v) *ᵥ v)) t))
    (hH : ∀ p ∈ D, (H p).PosSemidef) :
    ConvexOn ℝ D f := by
  refine convexOn_of_line_deriv2_nonneg hD hf fun x hx y hy ↦ ?_
  obtain ⟨g', hg', hg''⟩ := hderiv x hx (y - x)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ D := by
    intro t ht
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hD hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hinter : interior (Icc (0 : ℝ) 1) = Ioo (0 : ℝ) 1 := interior_Icc
  refine ⟨g', fun t ↦ (y - x) ⬝ᵥ (H (x + t • (y - x)) *ᵥ (y - x)),
    fun t ht ↦ hg' t (hseg t ht),
    fun t ht ↦ hg'' t (hseg t (Ioo_subset_Icc_self ht)),
    fun t ht ↦ ?_⟩
  simpa using (hH (x + t • (y - x)) (hseg t (Ioo_subset_Icc_self ht))).dotProduct_mulVec_nonneg
    (y - x)

/-- If `D : Set (ι → ℝ)` is open, `p ∈ D`, and `v ⬝ᵥ (H p *ᵥ v) < 0` where `v ⬝ᵥ (H p *ᵥ v)` is
the directional second derivative of `f` along `v` at `p`, then `f` is not convex on `D`. -/
theorem not_convexOn_of_hessianQuadForm_neg {D : Set (ι → ℝ)} (hD : IsOpen D)
    {f : (ι → ℝ) → ℝ} (H : (ι → ℝ) → Matrix ι ι ℝ) {p : ι → ℝ} (hp : p ∈ D) (v : ι → ℝ)
    {g' : ℝ → ℝ}
    (hg' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s ↦ f (p + s • v)) (g' t) t)
    (hg'' : HasDerivAt g' (v ⬝ᵥ (H p *ᵥ v)) 0)
    (hneg : v ⬝ᵥ (H p *ᵥ v) < 0) :
    ¬ ConvexOn ℝ D f :=
  not_convexOn_of_line_deriv2_neg hD hp v hg' hg'' hneg

end HessianMatrixCriteria

/-! ### 3. Diagonal Sylvester Congruence and Quadratic-Form Identities -/

section MatrixAlgebra

variable {ι : Type*} [Fintype ι]

/-- Sylvester congruence invariance of positive semidefiniteness under scaling by a diagonal
matrix with strictly positive entries (`d i > 0`). -/
theorem posSemidef_diagonal_mul_mul_diagonal_iff [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {M : Matrix ι ι ℝ} :
    (diagonal d * M * diagonal d).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro hDMD
    have hinv_eq :
        diagonal (fun i ↦ (d i)⁻¹) * (diagonal d * M * diagonal d) *
          diagonal (fun i ↦ (d i)⁻¹) = M := by
      ext i j
      simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      calc (d i)⁻¹ * (d i * M i j * d j) * (d j)⁻¹
          = ((d i)⁻¹ * d i) * M i j * (d j * (d j)⁻¹) := by ring
        _ = 1 * M i j * 1 := by
          rw [inv_mul_cancel₀ (hd i).ne', mul_inv_cancel₀ (hd j).ne']
        _ = M i j := by ring
    rw [← hinv_eq]
    have hconj : (diagonal (fun i ↦ (d i)⁻¹))ᴴ = diagonal (fun i ↦ (d i)⁻¹) := by simp
    simpa only [hconj] using
      hDMD.conjTranspose_mul_mul_same (diagonal (fun i ↦ (d i)⁻¹))
  · intro hM
    have hconj : (diagonal d)ᴴ = diagonal d := by simp
    simpa only [hconj] using hM.conjTranspose_mul_mul_same (diagonal d)

/-- Expansion of the quadratic form `x ⬝ᵥ (diagonal d *ᵥ x)`. -/
@[simp]
theorem dotProduct_mulVec_diagonal [DecidableEq ι] (d x : ι → ℝ) :
    x ⬝ᵥ (diagonal d *ᵥ x) = ∑ i : ι, d i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic-form identity for the Hadamard product with a rank-one outer product `p ⊗ p`:
`y ⬝ᵥ ((A ⊙ vecMulVec p p) *ᵥ y) = (p * y) ⬝ᵥ (A *ᵥ (p * y))`. -/
theorem dotProduct_mulVec_hadamard_vecMulVec (A : Matrix ι ι ℝ) (p y : ι → ℝ) :
    y ⬝ᵥ ((A ⊙ Matrix.vecMulVec p p) *ᵥ y) = (p * y) ⬝ᵥ (A *ᵥ (p * y)) := by
  simp only [dotProduct, mulVec, hadamard_apply, Matrix.vecMulVec_apply, Pi.mul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Explicit entrywise formula for the quadratic form `x ⬝ᵥ (M *ᵥ x)`. -/
theorem dotProduct_mulVec_eq_sum (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i : ι, ∑ j : ι, M i j * x i * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end MatrixAlgebra

/-! ### 4. Linear and Affine Composition of Convex Functions -/

section Composition

variable {ι κ : Type*} [Fintype κ]

/-- Precomposing a convex function `f` on `D` with a matrix multiplication `x ↦ W *ᵥ x` that
maps `S` into `D` yields a convex function on `S`. -/
theorem convexOn_comp_mulVec_of_mapsTo {S : Set (κ → ℝ)} {D : Set (ι → ℝ)}
    (hS : Convex ℝ S) {W : Matrix ι κ ℝ} (hmap : MapsTo (fun x ↦ W *ᵥ x) S D)
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ D f) :
    ConvexOn ℝ S (fun x ↦ f (W *ᵥ x)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  have hlin : W *ᵥ (a • x + b • y) = a • (W *ᵥ x) + b • (W *ᵥ y) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
  rw [hlin]
  exact hf.2 (hmap hx) (hmap hy) ha hb hab

/-- Precomposing a convex function `f` on `D` with an affine map `x ↦ A *ᵥ x + b` that maps `S`
into `D` yields a convex function on `S`. -/
theorem convexOn_comp_affine_of_mapsTo {S : Set (κ → ℝ)} {D : Set (ι → ℝ)}
    (hS : Convex ℝ S) {A : Matrix ι κ ℝ} {c : ι → ℝ}
    (hmap : MapsTo (fun x ↦ A *ᵥ x + c) S D)
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ D f) :
    ConvexOn ℝ S (fun x ↦ f (A *ᵥ x + c)) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  have haff : A *ᵥ (a • x + b • y) + c = a • (A *ᵥ x + c) + b • (A *ᵥ y + c) := by
    ext i
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (A.mulVec x i) + b * (A.mulVec y i) + c i
        = a * (A.mulVec x i) + b * (A.mulVec y i) + (a + b) * c i := by rw [hab]; ring
      _ = a * (A.mulVec x i + c i) + b * (A.mulVec y i + c i) := by ring
  rw [haff]
  exact hf.2 (hmap hx) (hmap hy) ha hb hab

end Composition

end Papers.arxiv_2501_01854

/-! ### 5. Bivariate Quartic Monomial Example `f(x, y) = x^2 y^2` -/

@[expose] public section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2501_01854

section BivariateExample

/-- The bivariate posynomial `f(x, y) = x^2 y^2` examined in Section 3 of `arXiv:2501.01854` as
an example of a posynomial that is non-convex in its original variables. -/
def bivariateQuadQuartic (p : Fin 2 → ℝ) : ℝ :=
  p 0 ^ 2 * p 1 ^ 2

/-- Definitional expansion of `bivariateQuadQuartic`. -/
theorem bivariateQuadQuartic_def (p : Fin 2 → ℝ) :
    bivariateQuadQuartic p = p 0 ^ 2 * p 1 ^ 2 := rfl

/-- Evaluation lemma for `bivariateQuadQuartic`. -/
@[simp, grind =]
theorem bivariateQuadQuartic_apply (p : Fin 2 → ℝ) :
    bivariateQuadQuartic p = p 0 ^ 2 * p 1 ^ 2 := rfl

/-- The `2 × 2` Hessian matrix `[[2 y^2, 4 x y], [4 x y, 2 x^2]]` of `f(x, y) = x^2 y^2`. -/
def bivariateQuadQuarticHessian (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * p 1 ^ 2, 4 * p 0 * p 1], ![4 * p 0 * p 1, 2 * p 0 ^ 2]]

/-- Definitional expansion of `bivariateQuadQuarticHessian`. -/
theorem bivariateQuadQuarticHessian_def (p : Fin 2 → ℝ) :
    bivariateQuadQuarticHessian p =
      Matrix.of ![![2 * p 1 ^ 2, 4 * p 0 * p 1], ![4 * p 0 * p 1, 2 * p 0 ^ 2]] := rfl

/-- Determinant formula `det(H_f(x, y)) = -12 x^2 y^2` for `f(x, y) = x^2 y^2`. -/
theorem det_bivariateQuadQuarticHessian (p : Fin 2 → ℝ) :
    (bivariateQuadQuarticHessian p).det = -12 * p 0 ^ 2 * p 1 ^ 2 := by
  rw [bivariateQuadQuarticHessian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The bivariate posynomial `f(x, y) = x^2 y^2` is not convex on
`Optimization.positiveOrthant (Fin 2)`, witnessed by the saddle direction `v = (1, -1)` at
`p = (1, 1)` where `vᵀ H_f(1, 1) v = -4 < 0`. -/
theorem not_convexOn_bivariateQuadQuartic_positiveOrthant :
    ¬ ConvexOn ℝ (Optimization.positiveOrthant (Fin 2)) bivariateQuadQuartic := by
  have hopen : IsOpen (Optimization.positiveOrthant (Fin 2)) := by
    have heq : Optimization.positiveOrthant (Fin 2) =
        Set.pi Set.univ fun _ : Fin 2 ↦ Ioi (0 : ℝ) := by
      ext x; simp [Optimization.positiveOrthant_def]
    rw [heq]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  let p : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![1, -1]
  have hp : p ∈ Optimization.positiveOrthant (Fin 2) := by
    intro i
    fin_cases i <;> simp [p]
  let g' : ℝ → ℝ := fun t ↦ 4 * t * (t ^ 2 - 1)
  have hline_eq : (fun s ↦ bivariateQuadQuartic (p + s • v)) = fun s ↦ (s ^ 2 - 1) ^ 2 := by
    ext s
    simp only [bivariateQuadQuartic_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, v]
    norm_num
    ring
  have hg' : ∀ t : ℝ, HasDerivAt (fun s ↦ bivariateQuadQuartic (p + s • v)) (g' t) t := by
    intro t
    rw [hline_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
    exact ((hasDerivAt_pow 2 (t ^ 2 - 1)).comp t h1).congr_deriv
      (show (2 : ℝ) * (t ^ 2 - 1) ^ (2 - 1) * (2 * t) = g' t by dsimp only [g']; ring)
  have hg'' : HasDerivAt g' (-4 : ℝ) 0 := by
    have heq : g' = fun t : ℝ ↦ 4 * t ^ 3 - 4 * t := by ext t; dsimp only [g']; ring
    rw [heq]
    have h3 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (4 * (3 * (0 : ℝ) ^ 2)) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).const_mul 4
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 0 :=
      by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 4
    convert h3.sub h1 using 1
    norm_num
  exact not_convexOn_of_line_deriv2_neg hopen hp v (Eventually.of_forall hg') hg'' (by norm_num)

/-- The bivariate posynomial `f(x, y) = x^2 y^2` is not convex on `Set.univ`. -/
theorem not_convexOn_bivariateQuadQuartic_univ :
    ¬ ConvexOn ℝ Set.univ bivariateQuadQuartic := by
  intro h
  have hconv : Convex ℝ (Optimization.positiveOrthant (Fin 2)) := by
    have heq : Optimization.positiveOrthant (Fin 2) =
        Set.pi Set.univ fun _ : Fin 2 ↦ Ioi (0 : ℝ) := by
      ext x; simp [Optimization.positiveOrthant_def]
    rw [heq]
    exact convex_pi fun _ _ ↦ convex_Ioi (0 : ℝ)
  exact not_convexOn_bivariateQuadQuartic_positiveOrthant (h.subset (subset_univ _) hconv)

end BivariateExample

end Papers.arxiv_2501_01854
