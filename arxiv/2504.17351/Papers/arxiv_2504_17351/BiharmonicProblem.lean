module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Gryshchuk, S. A. Plaksa, "A
   hypercomplex method for solving piecewise continuous biharmonic problem in domains with
   corner points", arXiv:2504.17351, https://arxiv.org/abs/2504.17351. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BiharmonicAlgebra.Biharmonic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Biharmonic Boundary Value Problem and Monogenic `(1-3)`-Problem

This module formalizes Sections 1 and 2 of S. V. Gryshchuk and S. A. Plaksa, "A hypercomplex
method for solving piecewise continuous biharmonic problem in domains with corner points"
(`arXiv:2504.17351`), connecting the planar biharmonic boundary value problem with corner
singularities to the `(1-3)`-problem for monogenic functions in Sobrero's commutative biharmonic
algebra `Complex.BiharmonicAlgebra`.

It defines the planar biharmonic problem `IsBiharmonicBVP`, proves that corner growth bounds on
the boundary data follow from interior gradient bounds via limits along `𝓝[D] z₀`, defines the
monogenic `(1-3)`-problem `IsOneThreeProblem` together with the topological neighborhood
equivalence along `ofPlane : ℂ →ₗᵢ[ℝ] BiharmonicAlgebra`, establishes the bidirectional
equivalence between the two problems on biholomorphic images `σ '' Metric.ball 0 1` alongside
contour-integral recovery of the monogenic primitive, and defines the biharmonic Cauchy-type
integral `biharmonicCauchyIntegral` and proves its interior monogenicity.

## Main declarations

* `ofPlane_eq_add_smul_ρ`, `I_smul_ρ`, `ofPlane_sub_inv_mul_ofPlane`, `norm_ofPlane_sub`: algebraic
  identities in `BiharmonicAlgebra` for planar embeddings and Cauchy kernels.
* `IsBiharmonicBVP`, `IsBoundaryCornerBound`, `isBoundaryCornerBound_of_isBiharmonicBVP`:
  planar biharmonic boundary value problem and induced boundary corner estimates.
* `map_nhdsWithin_ofPlane`, `tendsto_comp_ofPlane_iff`, `IsOneThreeProblem`,
  `isOneThreeProblem_iff_plane`: monogenic `(1-3)`-problem and biharmonic-plane limit transfer.
* `fderiv_comp1_ofPlane_one`, `fderiv_comp1_ofPlane_I`,
  `isOneThreeProblem_biharmonicDeriv_of_isBiharmonicBVP`,
  `exists_isOneThreeProblem_of_isBiharmonicBVP`,
  `isBiharmonicBVP_comp1_of_hasBiharmonicDerivAt`,
  `exists_isBiharmonicBVP_of_isOneThreeProblem`, `primitive_eq_lineIntegral_add_const`,
  `lineIntegral_eq_of_same_endpoints`, `lineIntegral_eq_zero_of_closed`,
  `exists_smooth_path_biholomorph_ball`: bidirectional Section 2 equivalence and path-integral
  representation on `σ '' Metric.ball 0 1`.
* `biharmonicBoundaryDensity`, `biharmonicCauchyIntegral`,
  `biharmonicCauchyIntegral_isMonogenicOn`: biharmonic Cauchy-type integral representation and
  interior monogenicity.
* `normSq_benchmark`: non-harmonic biharmonic benchmark (`u z = ‖z‖ ^ 2`, `Φ ζ = (2 : ℝ) • ζ`)
  inhabiting `IsOneThreeProblem`, `IsBiharmonicBVP`, and `biharmonicCauchyIntegral_isMonogenicOn`.

## Source correspondence

Formalizes Sections 1 and 2 of `main.tex` (`arXiv:2504.17351`):
* `\label{big-eq}`, `\label{ux-nearCornPoints}`:
  `IsBiharmonicBVP`.
* `\label{u_j-oz-nearCornPoints}`: `IsBoundaryCornerBound`,
  `isBoundaryCornerBound_of_isBiharmonicBVP`.
* `\label{Pr13week}`, `\label{Ul-toCornPoin}`: `IsOneThreeProblem`,
  `isOneThreeProblem_iff_plane`, `exists_isOneThreeProblem_of_isBiharmonicBVP`,
  `exists_isBiharmonicBVP_of_isOneThreeProblem`, `primitive_eq_lineIntegral_add_const`,
  `lineIntegral_eq_of_same_endpoints`, `lineIntegral_eq_zero_of_closed`.
* `\label{cl-sol-cone}`, `\label{varphi13}`: `biharmonicBoundaryDensity`,
  `biharmonicCauchyIntegral`, `biharmonicCauchyIntegral_isMonogenicOn`.
-/

@[expose] public section

namespace Papers.arxiv_2504_17351

open Complex Complex.BiharmonicAlgebra Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### Algebraic Helpers in `BiharmonicAlgebra` -/

section AlgebraicHelpers

/-- Decomposition of a planar element `ofPlane v` in the dual basis `(e₁, ρ)`. -/
theorem ofPlane_eq_add_smul_ρ (v : ℂ) :
    ofPlane v = v • e₁ - ((Complex.I / 2) * (v.im : ℂ)) • ρ := by
  apply ext_dual
  · simp
  · simp [sub_eq_add_neg]

/-- Expansion of `Complex.I • ρ` in the biharmonic basis `(e₁, e₂)`. -/
theorem I_smul_ρ : Complex.I • ρ = (2 * Complex.I) • e₁ - (2 : ℂ) • e₂ := by
  ext
  · simp [sub_eq_add_neg]; ring
  · simp only [im_smul, im_ρ, im_sub, im_e₁, mul_zero, im_e₂, mul_one, zero_sub]
    calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
      _ = -2 := by rw [Complex.I_mul_I]; ring

/-- Coordinate representation of `z₁ • e₁ + z₂ • e₂` as `mk z₁ z₂`. -/
theorem smul_e₁_add_smul_e₂_eq_mk (z₁ z₂ : ℂ) :
    z₁ • e₁ + z₂ • e₂ = mk z₁ z₂ := by
  ext <;> simp

@[simp]
theorem comp1_smul_e₁_add_smul_e₂ (z₁ z₂ : ℂ) :
    comp1 (z₁ • e₁ + z₂ • e₂) = z₁.re := by
  rw [smul_e₁_add_smul_e₂_eq_mk, comp1_def, re_mk]

@[simp]
theorem comp2_smul_e₁_add_smul_e₂ (z₁ z₂ : ℂ) :
    comp2 (z₁ • e₁ + z₂ • e₂) = z₁.im := by
  rw [smul_e₁_add_smul_e₂_eq_mk, comp2_def, re_mk]

@[simp]
theorem comp3_smul_e₁_add_smul_e₂ (z₁ z₂ : ℂ) :
    comp3 (z₁ • e₁ + z₂ • e₂) = z₂.re := by
  rw [smul_e₁_add_smul_e₂_eq_mk, comp3_def, im_mk]

@[simp]
theorem comp4_smul_e₁_add_smul_e₂ (z₁ z₂ : ℂ) :
    comp4 (z₁ • e₁ + z₂ • e₂) = z₂.im := by
  rw [smul_e₁_add_smul_e₂_eq_mk, comp4_def, im_mk]

/-- Multiplication in `BiharmonicAlgebra` expressed in the dual basis `(e₁, ρ)`. -/
theorem mul_eq_dual_basis (a b : BiharmonicAlgebra) :
    a * b = (dualFst a * dualFst b) • e₁ +
      (dualFst a * dualSnd b + dualSnd a * dualFst b) • ρ := by
  apply ext_dual <;> simp

/-- Explicit dual-basis decomposition of `(ofPlane w - ofPlane z)⁻¹ * ofPlane v`, valid for all
`w, z, v : ℂ` (including totalized zero when `w = z`). -/
theorem ofPlane_sub_inv_mul_ofPlane (w z v : ℂ) :
    (ofPlane w - ofPlane z)⁻¹ * ofPlane v =
      (v / (w - z)) • e₁ +
        ((Complex.I / 2) * (v * ((w.im - z.im : ℝ) : ℂ) / (w - z) ^ 2 -
          (v.im : ℂ) / (w - z))) • ρ := by
  apply ext_dual
  · simp only [dualFst_mul, dualFst_inv, dualFst_sub, dualFst_ofPlane, dualFst_add, dualFst_smul,
      dualFst_e₁, mul_one, dualFst_ρ, mul_zero, add_zero]
    rw [div_eq_inv_mul]
  · simp only [dualSnd_mul, dualFst_inv, dualFst_sub, dualFst_ofPlane, dualSnd_ofPlane,
      dualSnd_inv, dualSnd_sub, dualSnd_add, dualSnd_smul, dualSnd_e₁, mul_zero, dualSnd_ρ,
      mul_one, zero_add]
    rw [Complex.ofReal_sub]
    ring

/-- The norm of a planar difference `ofPlane z - ofPlane w` equals `‖z - w‖`. -/
theorem norm_ofPlane_sub (z w : ℂ) : ‖ofPlane z - ofPlane w‖ = ‖z - w‖ := by
  rw [← map_sub, norm_ofPlane]

end AlgebraicHelpers

/-! ### Planar Biharmonic Boundary Value Problem (Section 1) -/

section BiharmonicBVP

/-- The piecewise continuous planar biharmonic boundary value problem on `D ⊆ ℂ` with corner
points `zCorner : Fin m → ℂ`, boundary gradient data `u₁, u₃ : ℂ → ℝ`, and corner growth
exponents `α : Fin m → ℝ`:
* `u` is biharmonic on `D` (`Δ² u = 0`);
* `∂_x u → u₁` and `∂_y u → u₃` along `𝓝[D] z₀` for every `z₀ ∈ frontier D \ Set.range zCorner`;
* for each corner `j`, `|∂_x u| + |∂_y u| ≤ C * ‖z - zCorner j‖ ^ (-(α j))` on a punctured
  neighborhood of `zCorner j` in `D \ Set.range zCorner`. -/
def IsBiharmonicBVP {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (u₁ u₃ : ℂ → ℝ)
    (α : Fin m → ℝ) (u : ℂ → ℝ) : Prop :=
  IsBiharmonicOn u D ∧
    (∀ z₀ ∈ frontier D \ Set.range zCorner,
      Tendsto (fun z ↦ fderiv ℝ u z 1) (𝓝[D] z₀) (𝓝 (u₁ z₀)) ∧
      Tendsto (fun z ↦ fderiv ℝ u z Complex.I) (𝓝[D] z₀) (𝓝 (u₃ z₀))) ∧
    (∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
      ‖z - zCorner j‖ < δ →
        |fderiv ℝ u z 1| + |fderiv ℝ u z Complex.I| ≤ C * ‖z - zCorner j‖ ^ (-(α j)))

/-- Definitional unfolding of `IsBiharmonicBVP`. -/
theorem isBiharmonicBVP_def {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (u₁ u₃ : ℂ → ℝ)
    (α : Fin m → ℝ) (u : ℂ → ℝ) :
    IsBiharmonicBVP D zCorner u₁ u₃ α u ↔
      IsBiharmonicOn u D ∧
        (∀ z₀ ∈ frontier D \ Set.range zCorner,
          Tendsto (fun z ↦ fderiv ℝ u z 1) (𝓝[D] z₀) (𝓝 (u₁ z₀)) ∧
          Tendsto (fun z ↦ fderiv ℝ u z Complex.I) (𝓝[D] z₀) (𝓝 (u₃ z₀))) ∧
        (∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
          ‖z - zCorner j‖ < δ →
            |fderiv ℝ u z 1| + |fderiv ℝ u z Complex.I| ≤ C * ‖z - zCorner j‖ ^ (-(α j))) :=
  Iff.rfl

@[simp, grind =]
theorem isBiharmonicBVP_iff {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (u₁ u₃ : ℂ → ℝ)
    (α : Fin m → ℝ) (u : ℂ → ℝ) :
    IsBiharmonicBVP D zCorner u₁ u₃ α u ↔
      IsBiharmonicOn u D ∧
        (∀ z₀ ∈ frontier D \ Set.range zCorner,
          Tendsto (fun z ↦ fderiv ℝ u z 1) (𝓝[D] z₀) (𝓝 (u₁ z₀)) ∧
          Tendsto (fun z ↦ fderiv ℝ u z Complex.I) (𝓝[D] z₀) (𝓝 (u₃ z₀))) ∧
        (∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
          ‖z - zCorner j‖ < δ →
            |fderiv ℝ u z 1| + |fderiv ℝ u z Complex.I| ≤ C * ‖z - zCorner j‖ ^ (-(α j))) :=
  Iff.rfl

/-- Boundary regularity and corner growth condition for boundary data `f : ℂ → ℝ` on
`frontier D \ Set.range zCorner`. -/
def IsBoundaryCornerBound {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (α : Fin m → ℝ)
    (f : ℂ → ℝ) : Prop :=
  ContinuousOn f (frontier D \ Set.range zCorner) ∧
    ∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ frontier D \ Set.range zCorner,
      ‖z - zCorner j‖ < δ → |f z| ≤ C * ‖z - zCorner j‖ ^ (-(α j))

/-- Definitional unfolding of `IsBoundaryCornerBound`. -/
theorem isBoundaryCornerBound_def {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (α : Fin m → ℝ)
    (f : ℂ → ℝ) :
    IsBoundaryCornerBound D zCorner α f ↔
      ContinuousOn f (frontier D \ Set.range zCorner) ∧
        ∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ frontier D \ Set.range zCorner,
          ‖z - zCorner j‖ < δ → |f z| ≤ C * ‖z - zCorner j‖ ^ (-(α j)) :=
  Iff.rfl

@[simp, grind =]
theorem isBoundaryCornerBound_iff {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (α : Fin m → ℝ)
    (f : ℂ → ℝ) :
    IsBoundaryCornerBound D zCorner α f ↔
      ContinuousOn f (frontier D \ Set.range zCorner) ∧
        ∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ frontier D \ Set.range zCorner,
          ‖z - zCorner j‖ < δ → |f z| ≤ C * ‖z - zCorner j‖ ^ (-(α j)) :=
  Iff.rfl

private lemma boundaryCornerBound_of_tendsto {m : ℕ} {D : Set ℂ} {zCorner : Fin m → ℂ}
    {α : Fin m → ℝ} {g f : ℂ → ℝ}
    (hf_lim : ∀ z₀ ∈ frontier D \ Set.range zCorner, Tendsto g (𝓝[D] z₀) (𝓝 (f z₀)))
    (hg_bound : ∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
      ‖z - zCorner j‖ < δ → |g z| ≤ C * ‖z - zCorner j‖ ^ (-(α j))) :
    ∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z₀ ∈ frontier D \ Set.range zCorner,
      ‖z₀ - zCorner j‖ < δ → |f z₀| ≤ C * ‖z₀ - zCorner j‖ ^ (-(α j)) := by
  intro j
  obtain ⟨C, hC, δ, hδ, hbd⟩ := hg_bound j
  refine ⟨C, hC, δ, hδ, fun z₀ hz₀ hlt ↦ ?_⟩
  have hneBot : (𝓝[D] z₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hz₀.1)
  have hclosed : IsClosed (Set.range zCorner) := (Set.finite_range zCorner).isClosed
  have hmem_compl : (Set.range zCorner)ᶜ ∈ 𝓝 z₀ := hclosed.isOpen_compl.mem_nhds hz₀.2
  have hmem_ball : Metric.ball (zCorner j) δ ∈ 𝓝 z₀ :=
    Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_eq_norm] using hlt)
  have hev : ∀ᶠ z in 𝓝[D] z₀, |g z| ≤ C * ‖z - zCorner j‖ ^ (-(α j)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem_compl,
      nhdsWithin_le_nhds hmem_ball] with z hzD hzc hzb
    exact hbd z ⟨hzD, hzc⟩ (by simpa only [Metric.mem_ball, dist_eq_norm] using hzb)
  have hlhs : Tendsto (fun z ↦ |g z|) (𝓝[D] z₀) (𝓝 |f z₀|) :=
    continuous_abs.continuousAt.tendsto.comp (hf_lim z₀ hz₀)
  have hz₀_ne : z₀ - zCorner j ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hz₀.2 ⟨j, heq.symm⟩
  have hrpow : ContinuousAt (fun z : ℂ ↦ C * ‖z - zCorner j‖ ^ (-(α j))) z₀ := by
    have hnorm : ContinuousAt (fun z : ℂ ↦ ‖z - zCorner j‖) z₀ :=
      (continuousAt_id.sub continuousAt_const).norm
    exact continuousAt_const.mul
      (hnorm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz₀_ne)))
  have hrhs : Tendsto (fun z : ℂ ↦ C * ‖z - zCorner j‖ ^ (-(α j))) (𝓝[D] z₀)
      (𝓝 (C * ‖z₀ - zCorner j‖ ^ (-(α j)))) :=
    hrpow.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

/-- If `u` solves `IsBiharmonicBVP D zCorner u₁ u₃ α u` and the prescribed boundary data `u₁, u₃`
are continuous on `frontier D \ Set.range zCorner`, then both `u₁` and `u₃` inherit the corner
growth estimate `IsBoundaryCornerBound D zCorner α` by passing to the boundary limit along
`𝓝[D] z₀`. Holds for any planar set `D : Set ℂ` (in particular any open domain). -/
theorem isBoundaryCornerBound_of_isBiharmonicBVP {m : ℕ} {D : Set ℂ}
    {zCorner : Fin m → ℂ} {u₁ u₃ : ℂ → ℝ} {α : Fin m → ℝ} {u : ℂ → ℝ}
    (hu : IsBiharmonicBVP D zCorner u₁ u₃ α u)
    (hu₁ : ContinuousOn u₁ (frontier D \ Set.range zCorner))
    (hu₃ : ContinuousOn u₃ (frontier D \ Set.range zCorner)) :
    IsBoundaryCornerBound D zCorner α u₁ ∧ IsBoundaryCornerBound D zCorner α u₃ := by
  have h1 : ∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
      ‖z - zCorner j‖ < δ → |fderiv ℝ u z 1| ≤ C * ‖z - zCorner j‖ ^ (-(α j)) := by
    intro j
    obtain ⟨C, hC, δ, hδ, hbd⟩ := hu.2.2 j
    refine ⟨C, hC, δ, hδ, fun z hz hlt ↦ ?_⟩
    have hsum := hbd z hz hlt
    linarith [abs_nonneg (fderiv ℝ u z Complex.I)]
  have h3 : ∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
      ‖z - zCorner j‖ < δ → |fderiv ℝ u z Complex.I| ≤ C * ‖z - zCorner j‖ ^ (-(α j)) := by
    intro j
    obtain ⟨C, hC, δ, hδ, hbd⟩ := hu.2.2 j
    refine ⟨C, hC, δ, hδ, fun z hz hlt ↦ ?_⟩
    have hsum := hbd z hz hlt
    linarith [abs_nonneg (fderiv ℝ u z 1)]
  refine ⟨⟨hu₁, boundaryCornerBound_of_tendsto (fun z₀ hz₀ ↦ (hu.2.1 z₀ hz₀).1) h1⟩,
    ⟨hu₃, boundaryCornerBound_of_tendsto (fun z₀ hz₀ ↦ (hu.2.1 z₀ hz₀).2) h3⟩⟩

end BiharmonicBVP

/-! ### Monogenic `(1-3)`-Problem and Bidirectional Equivalence (Section 2) -/

section OneThreeProblem

/-- Because `ofPlane : ℂ →ₗᵢ[ℝ] BiharmonicAlgebra` is an isometric embedding, pushing forward the
planar within-neighborhood filter `𝓝[D] z₀` yields the biharmonic-plane within-neighborhood filter
`𝓝[ofPlane '' D] (ofPlane z₀)`. -/
theorem map_nhdsWithin_ofPlane (D : Set ℂ) (z₀ : ℂ) :
    Filter.map ofPlane (𝓝[D] z₀) = 𝓝[ofPlane '' D] (ofPlane z₀) := by
  refine le_antisymm ?_ ?_
  · exact ofPlane.continuous.continuousWithinAt.tendsto_nhdsWithin_image
  · intro V hV
    rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
    obtain ⟨U, hU, hUV⟩ := hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.ball (ofPlane z₀) ε, Metric.ball_mem_nhds _ hε, ?_⟩
    rintro _ ⟨hζW, z, hzD, rfl⟩
    rw [Metric.mem_ball, ofPlane.dist_map] at hζW
    exact hUV ⟨hball hζW, hzD⟩

/-- Equivalence of within-neighborhood limits along `𝓝[D] z₀` and `𝓝[ofPlane '' D] (ofPlane z₀)`
for functions on `BiharmonicAlgebra`. -/
theorem tendsto_comp_ofPlane_iff {Y : Type*}
    {g : BiharmonicAlgebra → Y} {D : Set ℂ} {z₀ : ℂ} {l : Filter Y} :
    Tendsto (fun z ↦ g (ofPlane z)) (𝓝[D] z₀) l ↔
      Tendsto g (𝓝[ofPlane '' D] (ofPlane z₀)) l := by
  change Tendsto (g ∘ ofPlane) (𝓝[D] z₀) l ↔ Tendsto g (𝓝[ofPlane '' D] (ofPlane z₀)) l
  rw [← Filter.tendsto_map'_iff, map_nhdsWithin_ofPlane]

/-- The piecewise continuous monogenic `(1-3)`-problem (biharmonic Schwarz problem) on
`ofPlane '' D`:
* `Φ` is monogenic on `ofPlane '' D`;
* `comp1 (Φ (ofPlane z)) → u₁ z₀` and `comp3 (Φ (ofPlane z)) → u₃ z₀` as `z → z₀` in `D` for all
  `z₀ ∈ frontier D \ Set.range zCorner`;
* `|comp1 (Φ (ofPlane z))|` and `|comp3 (Φ (ofPlane z))|` satisfy the corner bound
  `C * ‖z - zCorner j‖ ^ (-(α j))` near each corner `zCorner j`. -/
def IsOneThreeProblem {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (u₁ u₃ : ℂ → ℝ)
    (α : Fin m → ℝ) (Φ : BiharmonicAlgebra → BiharmonicAlgebra) : Prop :=
  IsMonogenicOn Φ (ofPlane '' D) ∧
    (∀ z₀ ∈ frontier D \ Set.range zCorner,
      Tendsto (fun z ↦ comp1 (Φ (ofPlane z))) (𝓝[D] z₀) (𝓝 (u₁ z₀)) ∧
      Tendsto (fun z ↦ comp3 (Φ (ofPlane z))) (𝓝[D] z₀) (𝓝 (u₃ z₀))) ∧
    (∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
      ‖z - zCorner j‖ < δ →
        |comp1 (Φ (ofPlane z))| ≤ C * ‖z - zCorner j‖ ^ (-(α j)) ∧
        |comp3 (Φ (ofPlane z))| ≤ C * ‖z - zCorner j‖ ^ (-(α j)))

/-- Definitional unfolding of `IsOneThreeProblem`. -/
theorem isOneThreeProblem_def {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (u₁ u₃ : ℂ → ℝ)
    (α : Fin m → ℝ) (Φ : BiharmonicAlgebra → BiharmonicAlgebra) :
    IsOneThreeProblem D zCorner u₁ u₃ α Φ ↔
      IsMonogenicOn Φ (ofPlane '' D) ∧
        (∀ z₀ ∈ frontier D \ Set.range zCorner,
          Tendsto (fun z ↦ comp1 (Φ (ofPlane z))) (𝓝[D] z₀) (𝓝 (u₁ z₀)) ∧
          Tendsto (fun z ↦ comp3 (Φ (ofPlane z))) (𝓝[D] z₀) (𝓝 (u₃ z₀))) ∧
        (∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
          ‖z - zCorner j‖ < δ →
            |comp1 (Φ (ofPlane z))| ≤ C * ‖z - zCorner j‖ ^ (-(α j)) ∧
            |comp3 (Φ (ofPlane z))| ≤ C * ‖z - zCorner j‖ ^ (-(α j))) :=
  Iff.rfl

@[simp, grind =]
theorem isOneThreeProblem_iff {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (u₁ u₃ : ℂ → ℝ)
    (α : Fin m → ℝ) (Φ : BiharmonicAlgebra → BiharmonicAlgebra) :
    IsOneThreeProblem D zCorner u₁ u₃ α Φ ↔
      IsMonogenicOn Φ (ofPlane '' D) ∧
        (∀ z₀ ∈ frontier D \ Set.range zCorner,
          Tendsto (fun z ↦ comp1 (Φ (ofPlane z))) (𝓝[D] z₀) (𝓝 (u₁ z₀)) ∧
          Tendsto (fun z ↦ comp3 (Φ (ofPlane z))) (𝓝[D] z₀) (𝓝 (u₃ z₀))) ∧
        (∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ z ∈ D \ Set.range zCorner,
          ‖z - zCorner j‖ < δ →
            |comp1 (Φ (ofPlane z))| ≤ C * ‖z - zCorner j‖ ^ (-(α j)) ∧
            |comp3 (Φ (ofPlane z))| ≤ C * ‖z - zCorner j‖ ^ (-(α j))) :=
  Iff.rfl

/-- Intrinsic biharmonic-plane characterization of `IsOneThreeProblem` using limits along
`𝓝[ofPlane '' D] (ofPlane z₀)` and distances `‖ζ - ofPlane (zCorner j)‖` in
`BiharmonicAlgebra`. -/
theorem isOneThreeProblem_iff_plane {m : ℕ} (D : Set ℂ) (zCorner : Fin m → ℂ) (u₁ u₃ : ℂ → ℝ)
    (α : Fin m → ℝ) (Φ : BiharmonicAlgebra → BiharmonicAlgebra) :
    IsOneThreeProblem D zCorner u₁ u₃ α Φ ↔
      IsMonogenicOn Φ (ofPlane '' D) ∧
        (∀ z₀ ∈ frontier D \ Set.range zCorner,
          Tendsto (fun ζ ↦ comp1 (Φ ζ)) (𝓝[ofPlane '' D] (ofPlane z₀)) (𝓝 (u₁ z₀)) ∧
          Tendsto (fun ζ ↦ comp3 (Φ ζ)) (𝓝[ofPlane '' D] (ofPlane z₀)) (𝓝 (u₃ z₀))) ∧
        (∀ j : Fin m, ∃ C ≥ 0, ∃ δ > 0, ∀ ζ ∈ ofPlane '' (D \ Set.range zCorner),
          ‖ζ - ofPlane (zCorner j)‖ < δ →
            |comp1 (Φ ζ)| ≤ C * ‖ζ - ofPlane (zCorner j)‖ ^ (-(α j)) ∧
            |comp3 (Φ ζ)| ≤ C * ‖ζ - ofPlane (zCorner j)‖ ^ (-(α j))) := by
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun z₀ _ ↦ ?_
    exact and_congr (tendsto_comp_ofPlane_iff (g := fun ζ ↦ comp1 (Φ ζ)))
      (tendsto_comp_ofPlane_iff (g := fun ζ ↦ comp3 (Φ ζ)))
  · refine forall_congr' fun j ↦ exists_congr fun C ↦ and_congr_right fun _ ↦
      exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro h ζ ⟨z, hz, rfl⟩ hlt
      rw [norm_ofPlane_sub] at hlt ⊢
      exact h z hz hlt
    · intro h z hz hlt
      have hlt' : ‖ofPlane z - ofPlane (zCorner j)‖ < δ := by rwa [norm_ofPlane_sub]
      simpa only [norm_ofPlane_sub] using h (ofPlane z) (mem_image_of_mem ofPlane hz) hlt'

/-- For a monogenic function `Φ₁` on an open planar domain `ofPlane '' D`, the `x`-partial
derivative of `comp1 ∘ Φ₁ ∘ ofPlane` equals `comp1 ∘ biharmonicDeriv Φ₁ ∘ ofPlane`. -/
theorem fderiv_comp1_ofPlane_one {Φ₁ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set ℂ} (hD : IsOpen D) (hΦ₁ : IsMonogenicOn Φ₁ (ofPlane '' D))
    {z : ℂ} (hz : z ∈ D) :
    fderiv ℝ (fun w ↦ comp1 (Φ₁ (ofPlane w))) z 1 =
      comp1 (biharmonicDeriv Φ₁ (ofPlane z)) := by
  have hdiff : DifferentiableAt ℝ (Φ₁ ∘ ofPlane) z :=
    (hΦ₁.differentiableOn_real_comp_ofPlane hD).differentiableAt (hD.mem_nhds hz)
  have hcomp : HasFDerivAt (comp1CLM ∘ (Φ₁ ∘ ofPlane))
      (comp1CLM.comp (fderiv ℝ (Φ₁ ∘ ofPlane) z)) z :=
    comp1CLM.hasFDerivAt.comp z hdiff.hasFDerivAt
  change fderiv ℝ (comp1CLM ∘ (Φ₁ ∘ ofPlane)) z 1 = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, comp1CLM_apply,
    hΦ₁.fderiv_comp_ofPlane hD hz 1, ofPlane_one, e₁_def, mul_one]

/-- For a monogenic function `Φ₁` on an open planar domain `ofPlane '' D`, the `y`-partial
derivative of `comp1 ∘ Φ₁ ∘ ofPlane` equals `comp3 ∘ biharmonicDeriv Φ₁ ∘ ofPlane`. -/
theorem fderiv_comp1_ofPlane_I {Φ₁ : BiharmonicAlgebra → BiharmonicAlgebra}
    {D : Set ℂ} (hD : IsOpen D) (hΦ₁ : IsMonogenicOn Φ₁ (ofPlane '' D))
    {z : ℂ} (hz : z ∈ D) :
    fderiv ℝ (fun w ↦ comp1 (Φ₁ (ofPlane w))) z Complex.I =
      comp3 (biharmonicDeriv Φ₁ (ofPlane z)) := by
  have hdiff : DifferentiableAt ℝ (Φ₁ ∘ ofPlane) z :=
    (hΦ₁.differentiableOn_real_comp_ofPlane hD).differentiableAt (hD.mem_nhds hz)
  have hcomp : HasFDerivAt (comp1CLM ∘ (Φ₁ ∘ ofPlane))
      (comp1CLM.comp (fderiv ℝ (Φ₁ ∘ ofPlane) z)) z :=
    comp1CLM.hasFDerivAt.comp z hdiff.hasFDerivAt
  change fderiv ℝ (comp1CLM ∘ (Φ₁ ∘ ofPlane)) z Complex.I = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, comp1CLM_apply,
    hΦ₁.cauchyRiemann hD hz, hΦ₁.fderiv_comp_ofPlane hD hz 1, ofPlane_one, e₁_def, mul_one,
    comp1_mul_e₂]

/-- If `Φ₁` is monogenic on an open planar domain `ofPlane '' D` and its first component agrees
with a solution `u` of `IsBiharmonicBVP`, then `biharmonicDeriv Φ₁` solves `IsOneThreeProblem`. -/
theorem isOneThreeProblem_biharmonicDeriv_of_isBiharmonicBVP {m : ℕ} {D : Set ℂ}
    {zCorner : Fin m → ℂ} {u₁ u₃ : ℂ → ℝ} {α : Fin m → ℝ} {u : ℂ → ℝ}
    {Φ₁ : BiharmonicAlgebra → BiharmonicAlgebra}
    (hD : IsOpen D) (hu : IsBiharmonicBVP D zCorner u₁ u₃ α u)
    (hΦ₁ : IsMonogenicOn Φ₁ (ofPlane '' D))
    (hcomp1 : ∀ z ∈ D, comp1 (Φ₁ (ofPlane z)) = u z) :
    IsOneThreeProblem D zCorner u₁ u₃ α (biharmonicDeriv Φ₁) := by
  have heq_fd : ∀ z ∈ D,
      comp1 (biharmonicDeriv Φ₁ (ofPlane z)) = fderiv ℝ u z 1 ∧
      comp3 (biharmonicDeriv Φ₁ (ofPlane z)) = fderiv ℝ u z Complex.I := by
    intro z hz
    have hev : (fun w ↦ comp1 (Φ₁ (ofPlane w))) =ᶠ[𝓝 z] u := by
      filter_upwards [hD.mem_nhds hz] with w hw
      exact hcomp1 w hw
    have hfd : fderiv ℝ (fun w ↦ comp1 (Φ₁ (ofPlane w))) z = fderiv ℝ u z :=
      hev.fderiv_eq
    refine ⟨?_, ?_⟩
    · rw [← fderiv_comp1_ofPlane_one hD hΦ₁ hz, hfd]
    · rw [← fderiv_comp1_ofPlane_I hD hΦ₁ hz, hfd]
  refine ⟨hΦ₁.isMonogenicOn_biharmonicDeriv hD, ?_, ?_⟩
  · intro z₀ hz₀
    have hlim := hu.2.1 z₀ hz₀
    refine ⟨hlim.1.congr' ?_, hlim.2.congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z hzD
      exact (heq_fd z hzD).1.symm
    · filter_upwards [self_mem_nhdsWithin] with z hzD
      exact (heq_fd z hzD).2.symm
  · intro j
    obtain ⟨C, hC, δ, hδ, hbd⟩ := hu.2.2 j
    refine ⟨C, hC, δ, hδ, fun z hz hlt ↦ ?_⟩
    have hsum := hbd z hz hlt
    rw [← (heq_fd z hz.1).1, ← (heq_fd z hz.1).2] at hsum
    refine ⟨?_, ?_⟩
    · linarith [abs_nonneg (comp3 (biharmonicDeriv Φ₁ (ofPlane z)))]
    · linarith [abs_nonneg (comp1 (biharmonicDeriv Φ₁ (ofPlane z)))]

/-- Section 2 reduction (BVP to `(1-3)`-problem): if `u` solves `IsBiharmonicBVP` on a
biholomorphic image `σ '' Metric.ball 0 1`, then there exists a monogenic function `Φ` on
`ofPlane '' (σ '' Metric.ball 0 1)` solving `IsOneThreeProblem`. -/
theorem exists_isOneThreeProblem_of_isBiharmonicBVP {m : ℕ} {σ : ℂ → ℂ}
    {zCorner : Fin m → ℂ} {u₁ u₃ : ℂ → ℝ} {α : Fin m → ℝ} {u : ℂ → ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (Metric.ball 0 1))
    (hσ_inj : Set.InjOn σ (Metric.ball 0 1))
    (hu : IsBiharmonicBVP (σ '' Metric.ball 0 1) zCorner u₁ u₃ α u) :
    ∃ Φ : BiharmonicAlgebra → BiharmonicAlgebra,
      IsOneThreeProblem (σ '' Metric.ball 0 1) zCorner u₁ u₃ α Φ := by
  have hD : IsOpen (σ '' Metric.ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hσ_diff hσ_inj
  obtain ⟨Φ₁, hΦ₁, hcomp1⟩ :=
    hu.1.exists_monogenic_comp1_eq_of_biholomorph_ball hσ_diff hσ_inj
  exact ⟨biharmonicDeriv Φ₁,
    isOneThreeProblem_biharmonicDeriv_of_isBiharmonicBVP hD hu hΦ₁ hcomp1⟩

/-- If `Φ` solves `IsOneThreeProblem` on an open planar domain `ofPlane '' D` and `Φ₁` is a
monogenic primitive of `Φ` on `ofPlane '' D`, then `z ↦ comp1 (Φ₁ (ofPlane z))` solves
`IsBiharmonicBVP D zCorner u₁ u₃ α`. -/
theorem isBiharmonicBVP_comp1_of_hasBiharmonicDerivAt {m : ℕ} {D : Set ℂ}
    {zCorner : Fin m → ℂ} {u₁ u₃ : ℂ → ℝ} {α : Fin m → ℝ}
    {Φ Φ₁ : BiharmonicAlgebra → BiharmonicAlgebra}
    (hD : IsOpen D) (hΦ : IsOneThreeProblem D zCorner u₁ u₃ α Φ)
    (hΦ₁ : ∀ ζ ∈ ofPlane '' D, HasBiharmonicDerivAt Φ₁ (Φ ζ) ζ) :
    IsBiharmonicBVP D zCorner u₁ u₃ α (fun z ↦ comp1 (Φ₁ (ofPlane z))) := by
  have hΦ₁m : IsMonogenicOn Φ₁ (ofPlane '' D) :=
    (isMonogenicOn_iff _ _).mpr fun ζ hζ ↦ ⟨Φ ζ, hΦ₁ ζ hζ⟩
  have heq_fd : ∀ z ∈ D,
      fderiv ℝ (fun w ↦ comp1 (Φ₁ (ofPlane w))) z 1 = comp1 (Φ (ofPlane z)) ∧
      fderiv ℝ (fun w ↦ comp1 (Φ₁ (ofPlane w))) z Complex.I = comp3 (Φ (ofPlane z)) := by
    intro z hz
    have hbd : biharmonicDeriv Φ₁ (ofPlane z) = Φ (ofPlane z) :=
      (hΦ₁ (ofPlane z) (mem_image_of_mem ofPlane hz)).biharmonicDeriv_eq
    refine ⟨?_, ?_⟩
    · rw [fderiv_comp1_ofPlane_one hD hΦ₁m hz, hbd]
    · rw [fderiv_comp1_ofPlane_I hD hΦ₁m hz, hbd]
  refine ⟨hΦ₁m.isBiharmonicOn_comp1 hD, ?_, ?_⟩
  · intro z₀ hz₀
    have hlim := hΦ.2.1 z₀ hz₀
    refine ⟨hlim.1.congr' ?_, hlim.2.congr' ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with z hzD
      exact (heq_fd z hzD).1.symm
    · filter_upwards [self_mem_nhdsWithin] with z hzD
      exact (heq_fd z hzD).2.symm
  · intro j
    obtain ⟨C, hC, δ, hδ, hbd⟩ := hΦ.2.2 j
    refine ⟨2 * C, by linarith, δ, hδ, fun z hz hlt ↦ ?_⟩
    have h13 := hbd z hz hlt
    rw [(heq_fd z hz.1).1, (heq_fd z hz.1).2]
    linarith

/-- Section 2 equivalence (`(1-3)`-problem to BVP): if `Φ` solves `IsOneThreeProblem` on a
biholomorphic image `σ '' Metric.ball 0 1`, then `Φ` has a monogenic primitive `Φ₁` whose first
real component `z ↦ comp1 (Φ₁ (ofPlane z))` solves `IsBiharmonicBVP`. -/
theorem exists_isBiharmonicBVP_of_isOneThreeProblem {m : ℕ} {σ : ℂ → ℂ}
    {zCorner : Fin m → ℂ} {u₁ u₃ : ℂ → ℝ} {α : Fin m → ℝ}
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    (hσ_diff : DifferentiableOn ℂ σ (Metric.ball 0 1))
    (hσ_inj : Set.InjOn σ (Metric.ball 0 1))
    (hΦ : IsOneThreeProblem (σ '' Metric.ball 0 1) zCorner u₁ u₃ α Φ) :
    ∃ u : ℂ → ℝ, IsBiharmonicBVP (σ '' Metric.ball 0 1) zCorner u₁ u₃ α u := by
  have hD : IsOpen (σ '' Metric.ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hσ_diff hσ_inj
  obtain ⟨Φ₁, _, hΦ₁⟩ := exists_monogenic_primitive_of_biholomorph_ball hσ_diff hσ_inj hΦ.1
  exact ⟨fun z ↦ comp1 (Φ₁ (ofPlane z)),
    isBiharmonicBVP_comp1_of_hasBiharmonicDerivAt hD hΦ hΦ₁⟩

/-- Contour-integral recovery of a monogenic primitive: if `Φ₁` has biharmonic derivative `Φ` on
`ofPlane '' (σ '' Metric.ball 0 1)` and `γ : ℝ → ℂ` is a `C¹` path in `σ '' Metric.ball 0 1` on
`[[a, b]]`, then `Φ₁ (ofPlane (γ b)) = (∫ t in a..b, Φ (ofPlane (γ t)) * ofPlane (γ' t)) +
Φ₁ (ofPlane (γ a))`. -/
theorem primitive_eq_lineIntegral_add_const {σ : ℂ → ℂ}
    {Φ₁ Φ : BiharmonicAlgebra → BiharmonicAlgebra} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (Metric.ball 0 1))
    (hσ_inj : Set.InjOn σ (Metric.ball 0 1))
    (hΦ₁ : ∀ ζ ∈ ofPlane '' (σ '' Metric.ball 0 1), HasBiharmonicDerivAt Φ₁ (Φ ζ) ζ)
    (hγ_mem : ∀ t ∈ [[a, b]], γ t ∈ σ '' Metric.ball 0 1)
    (hγ_deriv : ∀ t ∈ [[a, b]], HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' [[a, b]]) :
    Φ₁ (ofPlane (γ b)) =
      (∫ t in a..b, Φ (ofPlane (γ t)) * ofPlane (γ' t)) + Φ₁ (ofPlane (γ a)) := by
  have hD : IsOpen (σ '' Metric.ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hσ_diff hσ_inj
  have hsub := intervalIntegral_mul_ofPlane_deriv_eq_sub hD hΦ₁ hγ_mem hγ_deriv hγ'_cont
  rw [hsub, sub_add_cancel]

/-- Path independence of monogenic line integrals on a biholomorphic image `σ '' Metric.ball 0 1`:
two `C¹` paths in `σ '' Metric.ball 0 1` sharing start and end points yield equal integrals. -/
theorem lineIntegral_eq_of_same_endpoints {σ : ℂ → ℂ}
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra}
    {γ₁ γ₁' γ₂ γ₂' : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (Metric.ball 0 1))
    (hσ_inj : Set.InjOn σ (Metric.ball 0 1))
    (hΦ : IsMonogenicOn Φ (ofPlane '' (σ '' Metric.ball 0 1)))
    (hγ₁_mem : ∀ t ∈ [[a₁, b₁]], γ₁ t ∈ σ '' Metric.ball 0 1)
    (hγ₁_deriv : ∀ t ∈ [[a₁, b₁]], HasDerivAt γ₁ (γ₁' t) t)
    (hγ₁'_cont : ContinuousOn γ₁' [[a₁, b₁]])
    (hγ₂_mem : ∀ t ∈ [[a₂, b₂]], γ₂ t ∈ σ '' Metric.ball 0 1)
    (hγ₂_deriv : ∀ t ∈ [[a₂, b₂]], HasDerivAt γ₂ (γ₂' t) t)
    (hγ₂'_cont : ContinuousOn γ₂' [[a₂, b₂]])
    (ha : γ₁ a₁ = γ₂ a₂) (hb : γ₁ b₁ = γ₂ b₂) :
    ∫ t in a₁..b₁, Φ (ofPlane (γ₁ t)) * ofPlane (γ₁' t) =
      ∫ t in a₂..b₂, Φ (ofPlane (γ₂ t)) * ofPlane (γ₂' t) := by
  have hD : IsOpen (σ '' Metric.ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hσ_diff hσ_inj
  obtain ⟨Φ₁, _, hΦ₁⟩ := exists_monogenic_primitive_of_biholomorph_ball hσ_diff hσ_inj hΦ
  rw [intervalIntegral_mul_ofPlane_deriv_eq_sub hD hΦ₁ hγ₁_mem hγ₁_deriv hγ₁'_cont,
    intervalIntegral_mul_ofPlane_deriv_eq_sub hD hΦ₁ hγ₂_mem hγ₂_deriv hγ₂'_cont, ha, hb]

/-- Cauchy integral vanishing along any closed `C¹` loop inside `σ '' Metric.ball 0 1`. -/
theorem lineIntegral_eq_zero_of_closed {σ : ℂ → ℂ}
    {Φ : BiharmonicAlgebra → BiharmonicAlgebra} {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hσ_diff : DifferentiableOn ℂ σ (Metric.ball 0 1))
    (hσ_inj : Set.InjOn σ (Metric.ball 0 1))
    (hΦ : IsMonogenicOn Φ (ofPlane '' (σ '' Metric.ball 0 1)))
    (hγ_mem : ∀ t ∈ [[a, b]], γ t ∈ σ '' Metric.ball 0 1)
    (hγ_deriv : ∀ t ∈ [[a, b]], HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' [[a, b]])
    (hclosed : γ a = γ b) :
    ∫ t in a..b, Φ (ofPlane (γ t)) * ofPlane (γ' t) = 0 :=
  intervalIntegral_mul_ofPlane_deriv_eq_zero_of_biholomorph_ball hσ_diff hσ_inj hΦ
    hγ_mem hγ_deriv hγ'_cont hclosed

/-- Any two points `z₁, z₂ ∈ σ '' Metric.ball 0 1` can be joined by a `C¹` path in
`σ '' Metric.ball 0 1` (the conformal image of the affine segment in `Metric.ball 0 1`). -/
theorem exists_smooth_path_biholomorph_ball {σ : ℂ → ℂ}
    (hσ_diff : DifferentiableOn ℂ σ (Metric.ball 0 1))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ σ '' Metric.ball 0 1) (hz₂ : z₂ ∈ σ '' Metric.ball 0 1) :
    ∃ γ γ' : ℝ → ℂ, γ 0 = z₁ ∧ γ 1 = z₂ ∧
      (∀ t ∈ [[(0 : ℝ), 1]], γ t ∈ σ '' Metric.ball 0 1) ∧
      (∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt γ (γ' t) t) ∧
      ContinuousOn γ' [[(0 : ℝ), 1]] := by
  obtain ⟨w₁, hw₁, rfl⟩ := hz₁
  obtain ⟨w₂, hw₂, rfl⟩ := hz₂
  let seg : ℝ → ℂ := fun t ↦ (1 - t : ℝ) • w₁ + (t : ℝ) • w₂
  have hseg_ball : ∀ t ∈ [[(0 : ℝ), 1]], seg t ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [Metric.mem_ball, dist_zero_right] at hw₁ hw₂ ⊢
    calc ‖seg t‖ = ‖(1 - t : ℝ) • w₁ + (t : ℝ) • w₂‖ := rfl
      _ ≤ ‖(1 - t : ℝ) • w₁‖ + ‖(t : ℝ) • w₂‖ := norm_add_le _ _
      _ = (1 - t) * ‖w₁‖ + t * ‖w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
      _ < (1 - t) * 1 + t * 1 := by
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · simp [hw₁]
          · have h2 : t * ‖w₂‖ < t * 1 := mul_lt_mul_of_pos_left hw₂ ht_pos
            have h1 : (1 - t) * ‖w₁‖ ≤ (1 - t) * 1 :=
              mul_le_mul_of_nonneg_left hw₁.le h1t
            linarith
      _ = 1 := by ring
  have hseg_deriv : ∀ t : ℝ, HasDerivAt seg (w₂ - w₁) t := by
    intro t
    have hid : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s : ℝ) • w₁) ((-1 : ℝ) • w₁) t :=
      hid.smul_const w₁
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℝ) • w₂) ((1 : ℝ) • w₂) t :=
      (hasDerivAt_id t).smul_const w₂
    convert h1.add h2 using 1
    simp only [neg_smul, one_smul]
    abel
  refine ⟨fun t ↦ σ (seg t), fun t ↦ deriv σ (seg t) * (w₂ - w₁), ?_, ?_, ?_, ?_, ?_⟩
  · simp [seg]
  · simp [seg]
  · exact fun t ht ↦ mem_image_of_mem σ (hseg_ball t ht)
  · intro t ht
    have hσ_at : DifferentiableAt ℂ σ (seg t) :=
      hσ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hseg_ball t ht))
    have hc := hσ_at.hasDerivAt.scomp t (hseg_deriv t)
    change HasDerivAt (fun x ↦ σ (seg x)) ((w₂ - w₁) • deriv σ (seg t)) t at hc
    rwa [smul_eq_mul, mul_comm] at hc
  · have hσ'_cont : ContinuousOn (deriv σ) (Metric.ball 0 1) :=
      (hσ_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn.continuousOn
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (hσ'_cont.comp hseg_cont.continuousOn hseg_ball).mul continuousOn_const

end OneThreeProblem

/-! ### Biharmonic Cauchy-Type Integral (Section 2) -/

section BiharmonicCauchyIntegral

/-- The biharmonic boundary density `φ₁ z • e₁ + φ₃ z • e₂` associated with real boundary
densities `φ₁, φ₃ : ℂ → ℝ`. -/
noncomputable def biharmonicBoundaryDensity (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) : BiharmonicAlgebra :=
  φ₁ z • e₁ + φ₃ z • e₂

/-- Definitional unfolding of `biharmonicBoundaryDensity`. -/
theorem biharmonicBoundaryDensity_def (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) :
    biharmonicBoundaryDensity φ₁ φ₃ z = φ₁ z • e₁ + φ₃ z • e₂ := rfl

/-- Realization of `biharmonicBoundaryDensity φ₁ φ₃ z` as `ofPlane ((φ₁ z : ℂ) + φ₃ z * I)`. -/
theorem biharmonicBoundaryDensity_eq_ofPlane (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) :
    biharmonicBoundaryDensity φ₁ φ₃ z =
      ofPlane ((φ₁ z : ℂ) + (φ₃ z : ℂ) * Complex.I) := by
  ext <;> simp [biharmonicBoundaryDensity_def]

@[simp]
theorem comp1_biharmonicBoundaryDensity (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) :
    comp1 (biharmonicBoundaryDensity φ₁ φ₃ z) = φ₁ z := by
  rw [biharmonicBoundaryDensity_eq_ofPlane, comp1_ofPlane]; simp

@[simp]
theorem comp2_biharmonicBoundaryDensity (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) :
    comp2 (biharmonicBoundaryDensity φ₁ φ₃ z) = 0 := by
  rw [biharmonicBoundaryDensity_eq_ofPlane, comp2_ofPlane]

@[simp]
theorem comp3_biharmonicBoundaryDensity (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) :
    comp3 (biharmonicBoundaryDensity φ₁ φ₃ z) = φ₃ z := by
  rw [biharmonicBoundaryDensity_eq_ofPlane, comp3_ofPlane]; simp

@[simp]
theorem comp4_biharmonicBoundaryDensity (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) :
    comp4 (biharmonicBoundaryDensity φ₁ φ₃ z) = 0 := by
  rw [biharmonicBoundaryDensity_eq_ofPlane, comp4_ofPlane]

@[simp]
theorem dualFst_biharmonicBoundaryDensity (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) :
    dualFst (biharmonicBoundaryDensity φ₁ φ₃ z) = (φ₁ z : ℂ) + Complex.I * (φ₃ z : ℂ) := by
  rw [biharmonicBoundaryDensity_eq_ofPlane, dualFst_ofPlane]; ring

@[simp]
theorem dualSnd_biharmonicBoundaryDensity (φ₁ φ₃ : ℂ → ℝ) (z : ℂ) :
    dualSnd (biharmonicBoundaryDensity φ₁ φ₃ z) = -(Complex.I / 2) * (φ₃ z : ℂ) := by
  rw [biharmonicBoundaryDensity_eq_ofPlane, dualSnd_ofPlane]; simp

/-- The biharmonic Cauchy-type integral over the boundary parametrization `θ ↦ σ (circleMap 0 1 θ)`
with contour derivative `σ'Γ` and real boundary densities `φ₁, φ₃ : ℂ → ℝ`. -/
noncomputable def biharmonicCauchyIntegral (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ)
    (ζ : BiharmonicAlgebra) : BiharmonicAlgebra :=
  (2 * Real.pi * Complex.I)⁻¹ •
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      (φ₁ (σ (circleMap 0 1 θ)) • e₁ + φ₃ (σ (circleMap 0 1 θ)) • e₂) *
        (ofPlane (σ (circleMap 0 1 θ)) - ζ)⁻¹ *
        ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I))

/-- Definitional unfolding of `biharmonicCauchyIntegral`. -/
theorem biharmonicCauchyIntegral_def (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ)
    (ζ : BiharmonicAlgebra) :
    biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ ζ =
      (2 * Real.pi * Complex.I)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (φ₁ (σ (circleMap 0 1 θ)) • e₁ + φ₃ (σ (circleMap 0 1 θ)) • e₂) *
            (ofPlane (σ (circleMap 0 1 θ)) - ζ)⁻¹ *
            ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I)) :=
  rfl

/-- Factoring the density and differential factor ahead of the Cauchy kernel in
`biharmonicCauchyIntegral`. -/
theorem biharmonicCauchyIntegral_eq_density (φ₁ φ₃ : ℂ → ℝ) (σ σ'Γ : ℂ → ℂ)
    (ζ : BiharmonicAlgebra) :
    biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ ζ =
      (2 * Real.pi * Complex.I)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (biharmonicBoundaryDensity φ₁ φ₃ (σ (circleMap 0 1 θ)) *
            ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I))) *
            (ofPlane (σ (circleMap 0 1 θ)) - ζ)⁻¹ := by
  rw [biharmonicCauchyIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  exact mul_right_comm _ _ _

/-- **Interior monogenicity of the biharmonic Cauchy-type integral**: if `σ` is continuous on
`Metric.closedBall 0 1`, holomorphic on `Metric.ball 0 1`, injective on `Metric.closedBall 0 1`,
and the boundary density differential is interval integrable on `[0, 2π]`, then
`biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ` is monogenic on `ofPlane '' (σ '' Metric.ball 0 1)`. -/
theorem biharmonicCauchyIntegral_isMonogenicOn {φ₁ φ₃ : ℂ → ℝ} {σ σ'Γ : ℂ → ℂ}
    (hσ_cont : ContinuousOn σ (Metric.closedBall 0 1))
    (hσ_diff : DifferentiableOn ℂ σ (Metric.ball 0 1))
    (hσ_inj : Set.InjOn σ (Metric.closedBall 0 1))
    (hInt : IntervalIntegrable
      (fun θ ↦ biharmonicBoundaryDensity φ₁ φ₃ (σ (circleMap 0 1 θ)) *
        ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I)))
      volume 0 (2 * Real.pi)) :
    IsMonogenicOn (biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ)
      (ofPlane '' (σ '' Metric.ball 0 1)) := by
  have hγ_cont : ContinuousOn (fun θ ↦ σ (circleMap 0 1 θ)) [[(0 : ℝ), 2 * Real.pi]] :=
    hσ_cont.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦
      Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)
  have hD : IsOpen (σ '' Metric.ball 0 1) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hσ_diff
      (hσ_inj.mono Metric.ball_subset_closedBall)
  have hdisj : ∀ θ ∈ [[(0 : ℝ), 2 * Real.pi]],
      σ (circleMap 0 1 θ) ∉ σ '' Metric.ball 0 1 := by
    rintro θ _ ⟨w, hw, heq⟩
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
    have hc_cb : circleMap 0 1 θ ∈ Metric.closedBall (0 : ℂ) 1 :=
      Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)
    have hweq : w = circleMap 0 1 θ := hσ_inj hw_cb hc_cb heq
    rw [hweq, Metric.mem_ball] at hw
    have hs : dist (circleMap 0 1 θ) 0 = 1 := by
      simpa only [Metric.mem_sphere] using circleMap_mem_sphere 0 zero_le_one θ
    linarith
  have hmono := (isMonogenicOn_intervalIntegral_cauchyKernel hγ_cont hInt hD hdisj).smul
    ((2 * Real.pi * Complex.I)⁻¹)
  have hfun : (fun ζ ↦ (2 * Real.pi * Complex.I)⁻¹ •
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (biharmonicBoundaryDensity φ₁ φ₃ (σ (circleMap 0 1 θ)) *
          ofPlane (σ'Γ (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I))) *
          (ofPlane (σ (circleMap 0 1 θ)) - ζ)⁻¹) =
      biharmonicCauchyIntegral φ₁ φ₃ σ σ'Γ := by
    funext ζ
    exact (biharmonicCauchyIntegral_eq_density φ₁ φ₃ σ σ'Γ ζ).symm
  rwa [hfun] at hmono

end BiharmonicCauchyIntegral

/-! ### Non-Harmonic Biharmonic Benchmark -/

section Benchmark

/-- On the unit disc `Metric.ball 0 1` with boundary point `zCorner 0 = 1` and exponent
`α 0 = 1 / 2`, the non-harmonic biharmonic function `z ↦ ‖z‖ ^ 2` (`Δ u = 4`) and its
monogenic derivative `ζ ↦ (2 : ℝ) • ζ` inhabit `IsOneThreeProblem`, `IsBiharmonicBVP`, and the
Cauchy integral hypothesis `biharmonicCauchyIntegral_isMonogenicOn`. -/
theorem normSq_benchmark :
    IsOneThreeProblem (Metric.ball 0 1) (fun _ : Fin 1 ↦ 1) (fun z ↦ 2 * z.re)
        (fun z ↦ 2 * z.im) (fun _ : Fin 1 ↦ 1 / 2) (fun ζ ↦ (2 : ℝ) • ζ) ∧
      IsBiharmonicBVP (Metric.ball 0 1) (fun _ : Fin 1 ↦ 1) (fun z ↦ 2 * z.re)
        (fun z ↦ 2 * z.im) (fun _ : Fin 1 ↦ 1 / 2) (fun z ↦ ‖z‖ ^ 2) ∧
      IsMonogenicOn
        (biharmonicCauchyIntegral (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.im) id fun _ ↦ 1)
        (ofPlane '' Metric.ball 0 1) := by
  have hid_diff : DifferentiableOn ℂ (id : ℂ → ℂ) (Metric.ball 0 1) :=
    differentiable_id.differentiableOn
  have hid_inj : Set.InjOn (id : ℂ → ℂ) (Metric.ball 0 1) := fun _ _ _ _ h ↦ h
  have h13 : IsOneThreeProblem (Metric.ball (0 : ℂ) 1) (fun _ : Fin 1 ↦ 1)
      (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.im) (fun _ : Fin 1 ↦ 1 / 2)
      (fun ζ ↦ (2 : ℝ) • ζ) := by
    refine ⟨(isMonogenicOn_id _).real_smul 2, ?_, ?_⟩
    · intro z₀ _
      have hre : ∀ z : ℂ, comp1 ((2 : ℝ) • ofPlane z) = 2 * z.re := fun z ↦ by
        simp [comp1_def]
      have him : ∀ z : ℂ, comp3 ((2 : ℝ) • ofPlane z) = 2 * z.im := fun z ↦ by
        simp [comp3_def]
      simp_rw [hre, him]
      exact ⟨(continuous_const.mul Complex.continuous_re).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds,
        (continuous_const.mul Complex.continuous_im).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds⟩
    · intro j
      refine ⟨2, by norm_num, 1, one_pos, fun z hz hlt ↦ ?_⟩
      have hzb : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
      have hpos : 0 < ‖z - 1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz.2 ⟨j, h.symm⟩)
      have hle1 : ‖z - 1‖ ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one hpos.le hlt.le (by norm_num)
      have hrpow_pos : 0 < ‖z - 1‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
      have hrpow : 1 ≤ ‖z - 1‖ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hpos.le, one_le_inv₀ hrpow_pos]
        exact hle1
      have hre_bd : |comp1 ((2 : ℝ) • ofPlane z)| ≤ 2 * ‖z - 1‖ ^ (-(1 / 2 : ℝ)) := by
        have hre : comp1 ((2 : ℝ) • ofPlane z) = 2 * z.re := by simp [comp1_def]
        rw [hre, abs_mul, abs_of_pos two_pos]
        have habs : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hzb.le
        nlinarith
      have him_bd : |comp3 ((2 : ℝ) • ofPlane z)| ≤ 2 * ‖z - 1‖ ^ (-(1 / 2 : ℝ)) := by
        have him : comp3 ((2 : ℝ) • ofPlane z) = 2 * z.im := by simp [comp3_def]
        rw [him, abs_mul, abs_of_pos two_pos]
        have habs : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hzb.le
        nlinarith
      exact ⟨hre_bd, him_bd⟩
  have hderiv : ∀ ζ ∈ ofPlane '' Metric.ball (0 : ℂ) 1,
      HasBiharmonicDerivAt (fun x : BiharmonicAlgebra ↦ x ^ 2) ((2 : ℝ) • ζ) ζ := by
    intro ζ _
    have hp := (hasBiharmonicDerivAt_id ζ).pow 2
    have heq : ((2 : ℕ) : BiharmonicAlgebra) * id ζ ^ (2 - 1) * (1 : BiharmonicAlgebra) =
        (2 : ℝ) • ζ := by
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, mul_one, Nat.cast_ofNat]
      change (2 : BiharmonicAlgebra) * ζ = (2 : ℝ) • ζ
      rw [two_mul, two_smul]
    rwa [heq] at hp
  have hbvp : IsBiharmonicBVP (Metric.ball (0 : ℂ) 1) (fun _ : Fin 1 ↦ 1)
      (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.im) (fun _ : Fin 1 ↦ 1 / 2)
      (fun z ↦ ‖z‖ ^ 2) := by
    have hb := isBiharmonicBVP_comp1_of_hasBiharmonicDerivAt Metric.isOpen_ball h13 hderiv
    have hfun : (fun z : ℂ ↦ comp1 (ofPlane z ^ 2)) = fun z ↦ ‖z‖ ^ 2 :=
      funext comp1_ofPlane_sq
    rwa [hfun] at hb
  have hcont : Continuous fun θ : ℝ ↦
      biharmonicBoundaryDensity (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.im) (id (circleMap 0 1 θ)) *
        ofPlane ((fun _ : ℂ ↦ (1 : ℂ)) (circleMap 0 1 θ) * (circleMap 0 1 θ * Complex.I)) := by
    have hdens : Continuous fun z : ℂ ↦
        biharmonicBoundaryDensity (fun w ↦ 2 * w.re) (fun w ↦ 2 * w.im) z := by
      simp_rw [biharmonicBoundaryDensity_eq_ofPlane]
      exact ofPlane.continuous.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_re)).add
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul Complex.continuous_im)).mul continuous_const))
    exact (hdens.comp (continuous_circleMap 0 1)).mul
      (ofPlane.continuous.comp (continuous_const.mul
        ((continuous_circleMap 0 1).mul continuous_const)))
  have hcauchy : IsMonogenicOn
      (biharmonicCauchyIntegral (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.im) id fun _ ↦ 1)
      (ofPlane '' Metric.ball 0 1) := by
    have hm := biharmonicCauchyIntegral_isMonogenicOn
      (φ₁ := fun z ↦ 2 * z.re) (φ₃ := fun z ↦ 2 * z.im) (σ := id) (σ'Γ := fun _ ↦ 1)
      continuousOn_id hid_diff (Set.injOn_id _) (hcont.intervalIntegrable 0 (2 * Real.pi))
    rwa [Set.image_id] at hm
  exact ⟨h13, hbvp, hcauchy⟩

end Benchmark

end Papers.arxiv_2504_17351
