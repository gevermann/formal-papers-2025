/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Mishra, Smriti, Ganapathy
   Krishnamurthi, Balaji Srinivasan, Sundararajan Natarajan, "Eig-PIELM: A Mesh-Free Approach
   for Efficient Eigen-Analysis with Physics-Informed Extreme Learning Machines",
   arXiv:2508.15343 (v1), https://arxiv.org/abs/2508.15343, DOI:
   https://doi.org/10.1016/j.cma.2025.118674. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15343.BeamBenchmarks
public import Papers.arxiv_2508_15343.ClampedCantileverBeams
public import Papers.arxiv_2508_15343.HelmholtzCavity
public import Papers.arxiv_2508_15343.PIELMFramework

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# End-to-End Eig-PIELM Benchmark Pencils for Beams and Acoustic Cavities

This module synthesizes the Eig-PIELM collocation theory of Section 3.2 with the 1D and 2D scaled
Bernstein polynomial bases and analytical benchmarks of Sections 4.1 and 4.2 of `arXiv:2508.15343v1`
(*Eig-PIELM: A Mesh-Free Approach for Efficient Eigen-Analysis with Physics-Informed Extreme
Learning Machines*). For simply supported, fixed–fixed, and cantilever Euler–Bernoulli beams on
`[0, L]` and the 2D rigid-walled rectangular acoustic cavity on `[0, L] × [0, H]`, we establish
positive definiteness of `eigReducedG`, `eigReducedG`-orthonormal generalized eigenbases of the
symmetrized reduced pencil, global `C^∞` regularity, exact boundary satisfaction, and interior
nontriviality of every reconstructed mode, continuous `L²` stiffness symmetry and definiteness,
uniform-grid asymptotic symmetrization, and concrete experimental instantiations.

## Main declarations

- **1D Bernstein features & mass-normalized Euler–Bernoulli operator**:
  `Papers.arxiv_2508_15343.bernsteinFeature1D`,
  `Papers.arxiv_2508_15343.contDiff_bernsteinFeature1D`,
  `Papers.arxiv_2508_15343.collocationEvalMatrix_bernsteinFeature1D_eq`,
  `Papers.arxiv_2508_15343.exists_mem_Ioo_pielmAnsatz_bernsteinFeature1D_ne_zero`,
  `Papers.arxiv_2508_15343.isFixedFixedBC_clampedBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.uniformBeamOp`,
  `Papers.arxiv_2508_15343.uniformBeamOp_eq_iteratedDeriv_four`,
  `Papers.arxiv_2508_15343.eulerBernoulliPDE_timeHarmonicBeam_iff_uniformBeamOp`,
  `Papers.arxiv_2508_15343.uniformBeamOp_simplySupportedMode`,
  `Papers.arxiv_2508_15343.uniformBeamOp_clampedMode`,
  `Papers.arxiv_2508_15343.uniformBeamOp_cantileverMode`.
- **Section 4.1 Euler–Bernoulli beam benchmark pencils & asymptotic symmetrization**:
  `Papers.arxiv_2508_15343.simplySupportedBeam_benchmarkPencil`,
  `Papers.arxiv_2508_15343.simplySupportedBeam_uniformGrid_benchmarkPencil`,
  `Papers.arxiv_2508_15343.clampedBeam_benchmarkPencil`,
  `Papers.arxiv_2508_15343.clampedBeam_uniformGrid_benchmarkPencil`,
  `Papers.arxiv_2508_15343.cantileverBeam_benchmarkPencil`,
  `Papers.arxiv_2508_15343.cantileverBeam_uniformGrid_benchmarkPencil`,
  `Papers.arxiv_2508_15343.beamBenchmarks_section41_instantiation`.
- **Section 4.2 2D rectangular acoustic cavity benchmark pencil**:
  `Papers.arxiv_2508_15343.collocationEvalMatrix_rectBernsteinBasis_eq`,
  `Papers.arxiv_2508_15343.exists_mem_openBox_pielmAnsatz_rectBernsteinBasis_ne_zero`,
  `Papers.arxiv_2508_15343.rectHelmholtzContStiffness`,
  `Papers.arxiv_2508_15343.isSymm_rectHelmholtzContStiffness`,
  `Papers.arxiv_2508_15343.posSemidef_rectHelmholtzContStiffness`,
  `Papers.arxiv_2508_15343.rectHelmholtzContStiffness_neumannBernstein_properties`,
  `Papers.arxiv_2508_15343.rectCavity_benchmarkPencil`,
  `Papers.arxiv_2508_15343.rectCavity_uniformGrid_benchmarkPencil`,
  `Papers.arxiv_2508_15343.rectCavity_section42_instantiation`.

## Source correspondence

- `\label{sec:eig-pielm}`, `\label{eq:final-gep}`
  (Section 3.2, lines 729–786): boundary-admissible nullspace reparameterization `β = Tb *ᵥ y`,
  reduced matrices `eigReducedG`, `eigReducedS`, `eigReducedP`, generalized eigenbases, mode
  reconstruction `pielmAnsatz ϕ (Tb *ᵥ y)`, and asymptotic vanishing of `(L / (Nx + 1)) • (S - Sᵀ)`.
- `\label{sec:fixed_fixed_transverse}`,
  `\label{tab:1d_transverse_cantilever}` (Section 4.1, lines 995–1219): simply supported,
  fixed–fixed, and cantilever beam Eig-PIELM pencils at `n = 23` and `Nx = 50000`.
- `\label{eqn:helm_freq}`, `\label{tab:2d_helmhotz}` (Section 4.2, lines 1226–1288):
  2D rectangular Neumann Helmholtz Eig-PIELM pencil at `nx = ny = 13`, `Mx = 500`, `My = 3000`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_15343

open Filter Laplacian MeasureTheory Polynomial Set
open scoped InnerProductSpace Matrix Polynomial Real Topology

private lemma matrix_col_eq_mulVec_single {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (q : β) : (fun i ↦ M i q) = M *ᵥ Pi.single q 1 := by
  ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q
    (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ q) h), Pi.single_eq_same, mul_one]

private lemma intervalIntegral_sum_of_continuous {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hk_c := hf k (Finset.mem_insert_self k s)
    have hs_c : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
      have := fun i (hi : i ∈ s) ↦ hf i (Finset.mem_insert_of_mem hi); fun_prop
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add (hk_c.intervalIntegrable a b) (hs_c.intervalIntegrable a b),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Concrete 1D Scaled-Bernstein Feature Map and Uniform Euler–Bernoulli Operator -/

section BernsteinFeatureAndBeamOp

/-- Scaled 1D degree-`n` Bernstein polynomial feature map on `[0, L]`, sending `k : Fin (n + 1)`
and `x : ℝ` to `(scaledBernsteinPoly L n k).eval x`. -/
def bernsteinFeature1D (L : ℝ) (n : ℕ) (k : Fin (n + 1)) (x : ℝ) : ℝ :=
  (scaledBernsteinPoly L n k).eval x
/-- Definitional expansion of `Papers.arxiv_2508_15343.bernsteinFeature1D`. -/
theorem bernsteinFeature1D_def (L : ℝ) (n : ℕ) (k : Fin (n + 1)) (x : ℝ) :
    bernsteinFeature1D L n k x = (scaledBernsteinPoly L n k).eval x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.bernsteinFeature1D`. -/
@[simp, grind =] theorem bernsteinFeature1D_apply (L : ℝ) (n : ℕ) (k : Fin (n + 1)) (x : ℝ) :
    bernsteinFeature1D L n k x = (scaledBernsteinPoly L n k).eval x := by rfl

private lemma pielmAnsatz_bernsteinFeature1D_eq (L : ℝ) (n : ℕ) (β : Fin (n + 1) → ℝ) :
    pielmAnsatz (bernsteinFeature1D L n) β =
      fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x := by
  ext x; rw [pielmAnsatz_apply]; rfl

private lemma contDiff_eval_poly_aux (p : ℝ[X]) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun u : ℝ ↦ p.eval u) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    exact (show (fun u : ℝ ↦ (f + g).eval u) = fun u ↦ f.eval u + g.eval u from
      funext fun _ ↦ eval_add) ▸ hf.add hg
  | monomial k a =>
    exact (show (fun u : ℝ ↦ (monomial k a).eval u) = fun u ↦ a * u ^ k from
      funext fun _ ↦ eval_monomial) ▸ contDiff_const.mul (contDiff_id.pow k)

/-- Every scaled 1D Bernstein feature `bernsteinFeature1D L n k` is `C^m`-smooth on `ℝ`. -/
theorem contDiff_bernsteinFeature1D (L : ℝ) (n : ℕ) (k : Fin (n + 1)) (m : WithTop ℕ∞) :
    ContDiff ℝ m (bernsteinFeature1D L n k) :=
  contDiff_eval_poly_aux (scaledBernsteinPoly L n k) m

/-- Every 1D Bernstein PIELM expansion `pielmAnsatz (bernsteinFeature1D L n) β` is `C^m`-smooth. -/
theorem contDiff_pielmAnsatz_bernsteinFeature1D (L : ℝ) (n : ℕ) (β : Fin (n + 1) → ℝ)
    (m : WithTop ℕ∞) : ContDiff ℝ m (pielmAnsatz (bernsteinFeature1D L n) β) :=
  contDiff_pielmAnsatz (fun k ↦ contDiff_bernsteinFeature1D L n k m) β

/-- Bridge identifying `collocationEvalMatrix (bernsteinFeature1D L n) xInt` with
`bernsteinCollocationMatrix L n xInt`. -/
@[simp]
theorem collocationEvalMatrix_bernsteinFeature1D_eq (L : ℝ) (n : ℕ) {Nx : ℕ}
    (xInt : Fin Nx → ℝ) :
    collocationEvalMatrix (bernsteinFeature1D L n) xInt = bernsteinCollocationMatrix L n xInt := by
  have hϕ : bernsteinFeature1D L n = fun (k : Fin (n + 1)) x ↦ (scaledBernsteinPoly L n k).eval x :=
    rfl
  rw [hϕ]; exact collocationEvalMatrix_scaledBernsteinPoly L n xInt

/-- **Interior nontriviality of 1D Bernstein PIELM expansions on `(0, L)`.** For `0 < L` and any
nonzero `β : Fin (n + 1) → ℝ`, `pielmAnsatz (bernsteinFeature1D L n) β` is nonzero on `Ioo 0 L`. -/
theorem exists_mem_Ioo_pielmAnsatz_bernsteinFeature1D_ne_zero {L : ℝ} (hL : 0 < L) {n : ℕ}
    {β : Fin (n + 1) → ℝ} (hβ : β ≠ 0) :
    ∃ x ∈ Set.Ioo 0 L, pielmAnsatz (bernsteinFeature1D L n) β x ≠ 0 := by
  by_contra hall; push Not at hall
  let xGrid : Fin (n + 1) → ℝ := uniformInteriorGrid L (n + 1)
  have hmul : bernsteinCollocationMatrix L n xGrid *ᵥ β = 0 := by
    rw [← collocationEvalMatrix_bernsteinFeature1D_eq]; ext i
    rw [collocationEvalMatrix_mulVec_apply, Pi.zero_apply]
    exact hall (xGrid i) (uniformInteriorGrid_mem_Ioo hL (n + 1) i)
  exact hβ (injective_bernsteinCollocationMatrix_mulVec hL.ne' (Nat.lt_succ_self n)
    (injective_uniformInteriorGrid hL (n + 1)) (by rwa [Matrix.mulVec_zero]))

/-- Exact homogeneous clamped (`IsFixedFixedBC`) satisfaction for every mode parameterized by
`clampedBernsteinNullMatrix n` (`4 ≤ n`, `L ≠ 0`). -/
theorem isFixedFixedBC_clampedBernsteinNullMatrix {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 4 ≤ n)
    (y : Fin (n - 3) → ℝ) :
    IsFixedFixedBC L
      (pielmAnsatz (bernsteinFeature1D L n) (clampedBernsteinNullMatrix n *ᵥ y)) := by
  rw [pielmAnsatz_bernsteinFeature1D_eq, isFixedFixedBC_iff]
  exact clampedBernsteinNullMatrix_endpoints hL hn y

/-- Mass-normalized spatial differential operator `(ρ * A)⁻¹ * (d²/dx²)(E * I * w''(x))` of a
uniform isotropic Euler–Bernoulli beam. -/
def uniformBeamOp (E I ρ A : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ρ * A)⁻¹ * eulerBernoulliSpatialOp (fun _ ↦ E * I) w x
/-- Definitional expansion of `Papers.arxiv_2508_15343.uniformBeamOp`. -/
theorem uniformBeamOp_def (E I ρ A : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    uniformBeamOp E I ρ A w x = (ρ * A)⁻¹ * eulerBernoulliSpatialOp (fun _ ↦ E * I) w x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.uniformBeamOp`. -/
@[simp, grind =] theorem uniformBeamOp_apply (E I ρ A : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    uniformBeamOp E I ρ A w x = (ρ * A)⁻¹ * eulerBernoulliSpatialOp (fun _ ↦ E * I) w x := by rfl

/-- Fourth-derivative form `uniformBeamOp E I ρ A w x = (E * I / (ρ * A)) * iteratedDeriv 4 w x`. -/
theorem uniformBeamOp_eq_iteratedDeriv_four (E I ρ A : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    uniformBeamOp E I ρ A w x = (E * I / (ρ * A)) * iteratedDeriv 4 w x := by
  rw [uniformBeamOp_def, eulerBernoulliSpatialOp_const, smul_eq_mul, div_eq_mul_inv]; ring

/-- Time-harmonic equivalence: for `0 < ρ` and `0 < A`, `timeHarmonicBeam w ω` solves
`eulerBernoulliPDE` at `x` for all `t` iff `uniformBeamOp E I ρ A w x = ω ^ 2 * w x`. -/
theorem eulerBernoulliPDE_timeHarmonicBeam_iff_uniformBeamOp {E I ρ A : ℝ} (hρ : 0 < ρ)
    (hA : 0 < A) {w : ℝ → ℝ} {ω x : ℝ} :
    (∀ t : ℝ, eulerBernoulliPDE (fun _ ↦ E * I) (fun _ ↦ ρ * A)
        (timeHarmonicBeam (fun y ↦ (w y : ℂ)) ω) x t) ↔
      uniformBeamOp E I ρ A w x = ω ^ 2 * w x := by
  have hρA : ρ * A ≠ 0 := (mul_pos hρ hA).ne'
  rw [eulerBernoulliPDE_timeHarmonicBeam_ofReal_iff, uniformBeamOp_def, sub_eq_zero]
  exact ⟨fun h ↦ by rw [h]; field_simp [hρA],
    fun h ↦ by have := congrArg ((ρ * A) * ·) h; field_simp [hρA] at this; linarith⟩

/-- Action of `uniformBeamOp` on `simplySupportedMode L m` with eigenvalue
`(simplySupportedFreq E I ρ A L m) ^ 2`. -/
theorem uniformBeamOp_simplySupportedMode {E I ρ A L : ℝ} (hEI : 0 ≤ E * I) (hρ : 0 < ρ)
    (hA : 0 < A) (m : ℕ) (x : ℝ) : uniformBeamOp E I ρ A (simplySupportedMode L m) x =
      (simplySupportedFreq E I ρ A L m) ^ 2 * simplySupportedMode L m x := by
  rw [uniformBeamOp_def, eulerBernoulliSpatialOp_simplySupportedMode hEI hρ hA m x]
  field_simp [(mul_pos hρ hA).ne']

/-- Action of `uniformBeamOp` on `clampedMode L (clampedWavenumber m)` with eigenvalue
`(clampedFreq E I ρ A L m) ^ 2`. -/
theorem uniformBeamOp_clampedMode {E I ρ A L : ℝ} (hEI : 0 ≤ E * I) (hρ : 0 < ρ) (hA : 0 < A)
    (m : ℕ) (x : ℝ) : uniformBeamOp E I ρ A (clampedMode L (clampedWavenumber m)) x =
      (clampedFreq E I ρ A L m) ^ 2 * clampedMode L (clampedWavenumber m) x := by
  rw [uniformBeamOp_def, eulerBernoulliSpatialOp_clampedMode hEI hρ hA x, clampedFreq_def]
  field_simp [(mul_pos hρ hA).ne']

/-- Action of `uniformBeamOp` on `cantileverMode L (cantileverWavenumber m)` with eigenvalue
`(cantileverFreq E I ρ A L m) ^ 2`. -/
theorem uniformBeamOp_cantileverMode {E I ρ A L : ℝ} (hEI : 0 ≤ E * I) (hρ : 0 < ρ) (hA : 0 < A)
    (m : ℕ) (x : ℝ) : uniformBeamOp E I ρ A (cantileverMode L (cantileverWavenumber m)) x =
      (cantileverFreq E I ρ A L m) ^ 2 * cantileverMode L (cantileverWavenumber m) x := by
  rw [uniformBeamOp_def, eulerBernoulliSpatialOp_cantileverMode hEI hρ hA x, cantileverFreq_def]
  field_simp [(mul_pos hρ hA).ne']

end BernsteinFeatureAndBeamOp

/-! ### 2. End-to-End Beam Benchmark Pencils and Uniform-Grid Asymptotic Symmetrization -/
section BeamBenchmarkPencils

private lemma contDiff_iteratedDeriv_aux {m k : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hmk : (m + k : WithTop ℕ∞) ≤ n) : ContDiff ℝ m (iteratedDeriv k f) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ by
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.contDiff.contDiffAt).comp x
      (hf.contDiffAt.iteratedFDeriv_right hmk)

private lemma uniformBeamOp_pielmAnsatz_eq {κ : Type*} [Fintype κ] {E I ρ A : ℝ}
    {ϕ : κ → ℝ → ℝ} (hϕ : ∀ k : κ, ContDiff ℝ 4 (ϕ k)) (β : κ → ℝ) (x : ℝ) :
    uniformBeamOp E I ρ A (pielmAnsatz ϕ β) x = ∑ k : κ, β k * uniformBeamOp E I ρ A (ϕ k) x := by
  have hlin := eulerBernoulliSpatialOp_pielmAnsatz_eq_mulVec (EI := fun _ ↦ E * I) contDiff_const
    hϕ id β x
  simp only [id_eq, Matrix.mulVec, dotProduct, operatorCollocationMatrix_apply] at hlin
  rw [uniformBeamOp_def, hlin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [uniformBeamOp_def]; ring

private lemma exists_iteratedDeriv_two_ne_zero_of_bc {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0) (hbdry : deriv u 0 = 0 ∨ u L = 0)
    (hnz : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0) : ∃ x ∈ Set.Icc 0 L, iteratedDeriv 2 u x ≠ 0 := by
  by_contra hall; push Not at hall
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu1 : Differentiable ℝ (deriv u) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_iteratedDeriv_aux (m := 1) (k := 1) hu (by norm_num)).differentiable one_ne_zero
  have hdu_const : ∀ x ∈ Set.Icc 0 L, deriv u x = deriv u 0 := fun x hx ↦
    constant_of_has_deriv_right_zero hdu1.continuous.continuousOn (fun y hy ↦ by
      have hd2 : deriv (deriv u) y = 0 := by
        rw [show deriv (deriv u) y = iteratedDeriv 2 u y by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
        exact hall y (Ico_subset_Icc_self hy)
      rw [← hd2]; exact (hdu1 y).hasDerivAt.hasDerivWithinAt) x hx
  have hu_lin : ∀ x ∈ Set.Icc 0 L, u x = deriv u 0 * x := fun x hx ↦ by
    let g : ℝ → ℝ := fun t ↦ u t - deriv u 0 * t
    have hg0 : g x = g 0 := constant_of_has_deriv_right_zero
      (hu1.continuous.sub (continuous_const.mul continuous_id)).continuousOn (fun y hy ↦ by
        have hd : HasDerivAt g (deriv u y - deriv u 0 * 1) y :=
          (hu1 y).hasDerivAt.sub ((hasDerivAt_id y).const_mul (deriv u 0))
        rw [hdu_const y (Ico_subset_Icc_self hy), mul_one, sub_self] at hd
        exact hd.hasDerivWithinAt) x hx
    dsimp only [g] at hg0; rw [hu0, mul_zero, sub_zero] at hg0; exact sub_eq_zero.mp hg0
  have hd0 : deriv u 0 = 0 := by
    rcases hbdry with hd0 | huL
    · exact hd0
    · have hL_eq := hu_lin L ⟨hL.le, le_rfl⟩; rw [huL] at hL_eq
      exact (mul_eq_zero.mp hL_eq.symm).resolve_right hL.ne'
  obtain ⟨x₀, hx₀, hux₀⟩ := hnz
  exact hux₀ (by rw [hu_lin x₀ (Ioo_subset_Icc_self hx₀), hd0, zero_mul])

private lemma beamBenchmarkPencil_core {L E I ρ A : ℝ} {n Nx r : ℕ} {BC : (ℝ → ℝ) → Prop}
    (hL : 0 < L) (hE : 0 < E) (hI : 0 < I) (hρ : 0 < ρ) (hA : 0 < A) (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) {Tb : Matrix (Fin (n + 1)) (Fin r) ℝ}
    (hTb : Function.Injective Tb.mulVec)
    (hBC : ∀ y : Fin r → ℝ, BC (pielmAnsatz (bernsteinFeature1D L n) (Tb *ᵥ y)))
    (hBC_ends : ∀ u : ℝ → ℝ, BC u → u 0 = 0 ∧ (deriv u 0 = 0 ∨ u L = 0))
    (hWeak : ∀ u v : ℝ → ℝ, ContDiff ℝ 4 u → ContDiff ℝ 4 v → BC u → BC v →
      ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp (fun _ ↦ E * I) u x * v x =
        ∫ x in (0 : ℝ)..L, (E * I) * iteratedDeriv 2 u x * iteratedDeriv 2 v x) :
    let ϕ := bernsteinFeature1D L n; let L_op := uniformBeamOp E I ρ A
    let Ψ := operatorCollocationMatrix L_op ϕ xInt; let Φ := collocationEvalMatrix ϕ xInt
    let ϕ_red : Fin r → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb k p * ϕ k x
    let L_red : Fin r → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb k p * L_op (ϕ k) x
    let S_grid : ℕ → Matrix (Fin r) (Fin r) ℝ := fun M ↦
      eigReducedS (operatorCollocationMatrix L_op ϕ (uniformInteriorGrid L M))
        (collocationEvalMatrix ϕ (uniformInteriorGrid L M)) Tb
    (eigReducedG Φ Tb).PosDef ∧
      (∃ (V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb)
          (eigReducedG Φ Tb) V d ∧
          IsUnit V ∧ ∀ j : Fin r,
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb)
                (eigReducedG Φ Tb) (d j)
                (fun i ↦ V i j) ∧ ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb *ᵥ fun i ↦ V i j)) ∧
              BC (pielmAnsatz ϕ (Tb *ᵥ fun i ↦ V i j)) ∧
              ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (eigContStiffness L L_red ϕ_red).IsSymm ∧ (eigContStiffness L L_red ϕ_red).PosDef ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • S_grid M) Filter.atTop
        (𝓝 (eigContStiffness L L_red ϕ_red)) ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • (S_grid M - (S_grid M)ᵀ)) Filter.atTop
        (𝓝 (0 : Matrix (Fin r) (Fin r) ℝ)) := by
  intro ϕ L_op Ψ Φ ϕ_red L_red S_grid
  have hG_pos : (eigReducedG Φ Tb).PosDef := by
    rw [eigReducedG_def, eigDesignG_def, show Φ = bernsteinCollocationMatrix L n xInt from
      collocationEvalMatrix_bernsteinFeature1D_eq L n xInt, ← Matrix.mul_assoc]
    exact posDef_bernsteinReducedGram hL.ne' hNx hx hTb
  obtain ⟨V, d, hVd, hV⟩ :=
    exists_isPencilEigenbasis_half_eigReducedP Ψ ((posDef_eigReducedG_iff_injective Φ Tb).mp hG_pos)
  have hmodes : ∀ j : Fin r,
      PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb) (eigReducedG Φ Tb) (d j)
          (fun i ↦ V i j) ∧ ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb *ᵥ fun i ↦ V i j)) ∧
        BC (pielmAnsatz ϕ (Tb *ᵥ fun i ↦ V i j)) ∧
        ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb *ᵥ fun i ↦ V i j) x ≠ 0 := fun j ↦
    ⟨hVd.isPencilEigenpair j, contDiff_pielmAnsatz_bernsteinFeature1D L n _ ⊤,
      hBC (fun i ↦ V i j), exists_mem_Ioo_pielmAnsatz_bernsteinFeature1D_ne_zero hL
        ((mulVec_ne_zero_iff_of_injective hTb).mpr (hVd.col_ne_zero j))⟩
  have hcol_eq := matrix_col_eq_mulVec_single Tb
  have hϕ_red_eq : ∀ p : Fin r, ϕ_red p = pielmAnsatz ϕ (Tb *ᵥ Pi.single p 1) := fun p ↦ by
    ext x; rw [pielmAnsatz_apply, ← hcol_eq p]
  have hϕ4 : ∀ k : Fin (n + 1), ContDiff ℝ 4 (ϕ k) := fun k ↦ contDiff_bernsteinFeature1D L n k 4
  have hL_red_eq : ∀ p : Fin r, L_red p = L_op (ϕ_red p) := fun p ↦ by
    ext x; change (∑ k : Fin (n + 1), Tb k p * uniformBeamOp E I ρ A (ϕ k) x) =
      uniformBeamOp E I ρ A (ϕ_red p) x
    rw [hϕ_red_eq p, uniformBeamOp_pielmAnsatz_eq hϕ4, ← hcol_eq p]
  have hϕ_red_c4 : ∀ p : Fin r, ContDiff ℝ 4 (ϕ_red p) := fun p ↦ by
    rw [hϕ_red_eq p]; exact contDiff_pielmAnsatz_bernsteinFeature1D L n _ 4
  have hϕ_red_bc : ∀ p : Fin r, BC (ϕ_red p) := fun p ↦ by rw [hϕ_red_eq p]; exact hBC _
  have hentry_weak : ∀ p q : Fin r, eigContStiffness L L_red ϕ_red p q =
      ((ρ * A)⁻¹ * (E * I)) *
        ∫ x in (0 : ℝ)..L, iteratedDeriv 2 (ϕ_red p) x * iteratedDeriv 2 (ϕ_red q) x := fun p q ↦ by
    rw [eigContStiffness_apply, hL_red_eq p]
    have hpull : (fun x ↦ L_op (ϕ_red p) x * ϕ_red q x) =
        fun x ↦ (ρ * A)⁻¹ * (eulerBernoulliSpatialOp (fun _ ↦ E * I) (ϕ_red p) x * ϕ_red q x) :=
      funext fun x ↦ by
        change uniformBeamOp E I ρ A (ϕ_red p) x * _ = _; rw [uniformBeamOp_def, mul_assoc]
    rw [hpull, intervalIntegral.integral_const_mul,
      hWeak (ϕ_red p) (ϕ_red q) (hϕ_red_c4 p) (hϕ_red_c4 q) (hϕ_red_bc p) (hϕ_red_bc q)]
    simp_rw [mul_assoc (E * I), intervalIntegral.integral_const_mul, mul_assoc]
  have hK_symm : (eigContStiffness L L_red ϕ_red).IsSymm := by
    ext p q; rw [Matrix.transpose_apply, hentry_weak q p, hentry_weak p q]; congr 1
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hK_pos : (eigContStiffness L L_red ϕ_red).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]) fun y hy ↦ ?_
    let u : ℝ → ℝ := pielmAnsatz ϕ (Tb *ᵥ y)
    have hu_c4 : ContDiff ℝ 4 u := contDiff_pielmAnsatz_bernsteinFeature1D L n _ 4
    have hu_bc : BC u := hBC y
    have hu_exp : ∀ x, u x = ∑ p : Fin r, y p * ϕ_red p x := fun x ↦ by
      rw [show u x = ∑ k : Fin (n + 1), (Tb *ᵥ y) k * ϕ k x from pielmAnsatz_apply ϕ _ x]
      simp only [Matrix.mulVec, dotProduct, ϕ_red, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hquad_eq : star y ⬝ᵥ (eigContStiffness L L_red ϕ_red *ᵥ y) =
        ((ρ * A)⁻¹ * (E * I)) * ∫ x in (0 : ℝ)..L, iteratedDeriv 2 u x ^ 2 := by
      have hu_sum_op : ∀ x, L_op u x = ∑ p : Fin r, y p * L_red p x := fun x ↦ by
        change uniformBeamOp E I ρ A (pielmAnsatz ϕ (Tb *ᵥ y)) x =
          ∑ p : Fin r, y p * ∑ k : Fin (n + 1), Tb k p * uniformBeamOp E I ρ A (ϕ k) x
        rw [uniformBeamOp_pielmAnsatz_eq hϕ4]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hterm_cont : ∀ p q : Fin r, Continuous (fun x ↦ L_red p x * ϕ_red q x) := fun p q ↦ by
        rw [hL_red_eq p]; dsimp only [L_op]; simp_rw [uniformBeamOp_eq_iteratedDeriv_four]
        exact (continuous_const.mul ((contDiff_iteratedDeriv_aux (m := 0) (k := 4)
          (hϕ_red_c4 p) (by norm_num)).continuous)).mul (hϕ_red_c4 q).continuous
      have hint_sum : ∫ x in (0 : ℝ)..L, L_op u x * u x =
          star y ⬝ᵥ (eigContStiffness L L_red ϕ_red *ᵥ y) := by
        have hexp : (fun x ↦ L_op u x * u x) =
            fun x ↦ ∑ p : Fin r, ∑ q : Fin r, (y p * y q) * (L_red p x * ϕ_red q x) := by
          ext x; rw [hu_sum_op x, hu_exp x, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hrow_cont : ∀ p : Fin r,
            Continuous (fun x ↦ ∑ q : Fin r, (y p * y q) * (L_red p x * ϕ_red q x)) := fun p ↦ by
          have := fun q ↦ hterm_cont p q; fun_prop
        rw [hexp, intervalIntegral_sum_of_continuous Finset.univ 0 L fun p _ ↦ hrow_cont p,
          star_trivial]
        simp only [dotProduct, Matrix.mulVec, eigContStiffness_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [intervalIntegral_sum_of_continuous Finset.univ 0 L
          (f := fun q x ↦ (y p * y q) * (L_red p x * ϕ_red q x))
          (fun q _ ↦ continuous_const.mul (hterm_cont p q)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
      rw [← hint_sum]
      have hpull : (fun x ↦ L_op u x * u x) =
          fun x ↦ (ρ * A)⁻¹ * (eulerBernoulliSpatialOp (fun _ ↦ E * I) u x * u x) :=
        funext fun x ↦ by
          change uniformBeamOp E I ρ A u x * _ = _; rw [uniformBeamOp_def, mul_assoc]
      rw [hpull, intervalIntegral.integral_const_mul, hWeak u u hu_c4 hu_c4 hu_bc hu_bc]
      simp_rw [mul_assoc (E * I), intervalIntegral.integral_const_mul, sq, mul_assoc]
    have hnz_u := exists_mem_Ioo_pielmAnsatz_bernsteinFeature1D_ne_zero hL
      ((mulVec_ne_zero_iff_of_injective hTb).mpr hy)
    obtain ⟨c, hc, huc⟩ := exists_iteratedDeriv_two_ne_zero_of_bc hL (hu_c4.of_le (by norm_num))
      (hBC_ends u hu_bc).1 (hBC_ends u hu_bc).2 hnz_u
    have hd2_cont := (contDiff_iteratedDeriv_aux (m := 0) (k := 2) hu_c4 (by norm_num)).continuous
    have hint_pos : 0 < ∫ x in (0 : ℝ)..L, iteratedDeriv 2 u x ^ 2 :=
      lt_of_eq_of_lt (intervalIntegral.integral_zero (a := 0) (b := L) (μ := volume)).symm
        (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
          continuousOn_const (by fun_prop : Continuous fun x ↦ iteratedDeriv 2 u x ^ 2).continuousOn
          (fun _ _ ↦ sq_nonneg _) ⟨c, hc, sq_pos_of_ne_zero huc⟩)
    rw [hquad_eq]; exact mul_pos (mul_pos (inv_pos.mpr (mul_pos hρ hA)) (mul_pos hE hI)) hint_pos
  have hLop_cont : ∀ k : Fin (n + 1), ContinuousOn (L_op (ϕ k)) (Set.Icc 0 L) := fun k ↦ by
    have hd4 : Continuous (iteratedDeriv 4 (ϕ k)) :=
      (contDiff_iteratedDeriv_aux (m := 0) (k := 4) (hϕ4 k) (by norm_num)).continuous
    have hop_eq : L_op (ϕ k) = fun x ↦ (E * I / (ρ * A)) * iteratedDeriv 4 (ϕ k) x :=
      funext (uniformBeamOp_eq_iteratedDeriv_four E I ρ A (ϕ k))
    rw [hop_eq]; exact (continuous_const.mul hd4).continuousOn
  have htend := tendsto_smul_eigReducedS_sub_transpose_atTop hL Tb
    (fun k ↦ (hϕ4 k).continuous.continuousOn) hLop_cont
  exact ⟨hG_pos, ⟨V, d, hVd, hV, hmodes⟩, hK_symm, hK_pos, htend.1, htend.2 hK_symm⟩

/-- **End-to-end Eig-PIELM reduced pencil and asymptotic symmetrization for the simply supported
Euler–Bernoulli beam.** -/
theorem simplySupportedBeam_benchmarkPencil {L E I ρ A : ℝ} (hL : 0 < L) (hE : 0 < E)
    (hI : 0 < I) (hρ : 0 < ρ) (hA : 0 < A) {n Nx : ℕ} (hn : 4 ≤ n) (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    let ϕ := bernsteinFeature1D L n; let L_op := uniformBeamOp E I ρ A
    let Tb_ss := simplySupportedBernsteinNullMatrix n
    let Ψ := operatorCollocationMatrix L_op ϕ xInt; let Φ := collocationEvalMatrix ϕ xInt
    let ϕ_ss : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_ss k p * ϕ k x
    let L_ss : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_ss k p * L_op (ϕ k) x
    let S_ss : ℕ → Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ := fun M ↦
      eigReducedS (operatorCollocationMatrix L_op ϕ (uniformInteriorGrid L M))
        (collocationEvalMatrix ϕ (uniformInteriorGrid L M)) Tb_ss
    (eigReducedG Φ Tb_ss).PosDef ∧
      (∃ (V : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) (d : Fin (n - 3) → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_ss)
          (eigReducedG Φ Tb_ss) V d ∧
          IsUnit V ∧ ∀ j : Fin (n - 3),
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_ss)
                (eigReducedG Φ Tb_ss)
                (d j) (fun i ↦ V i j) ∧ ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j)) ∧
              IsSimplySupportedBC L (pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j)) ∧
              ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (eigContStiffness L L_ss ϕ_ss).IsSymm ∧ (eigContStiffness L L_ss ϕ_ss).PosDef ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • S_ss M) Filter.atTop
        (𝓝 (eigContStiffness L L_ss ϕ_ss)) ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • (S_ss M - (S_ss M)ᵀ)) Filter.atTop
        (𝓝 (0 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ)) :=
  beamBenchmarkPencil_core hL hE hI hρ hA hNx hx
    (injective_simplySupportedBernsteinNullMatrix_mulVec hn)
    (fun y ↦ by rw [pielmAnsatz_bernsteinFeature1D_eq]
                exact isSimplySupportedBC_simplySupportedBernsteinNullMatrix hL.ne' hn y)
    (fun u hu ↦ by rw [isSimplySupportedBC_iff] at hu; exact ⟨hu.1, Or.inr hu.2.2.1⟩)
    (fun u v hu hv hubc hvbc ↦
      eulerBernoulliSpatialOp_weakForm_of_simplySupported contDiff_const hu hv hubc hvbc)

/-- Uniform interior grid specialization of
`Papers.arxiv_2508_15343.simplySupportedBeam_benchmarkPencil`. -/
theorem simplySupportedBeam_uniformGrid_benchmarkPencil {L E I ρ A : ℝ} (hL : 0 < L) (hE : 0 < E)
    (hI : 0 < I) (hρ : 0 < ρ) (hA : 0 < A) {n Nx : ℕ} (hn : 4 ≤ n) (hNx : n < Nx) :
    let ϕ := bernsteinFeature1D L n; let L_op := uniformBeamOp E I ρ A
    let Tb_ss := simplySupportedBernsteinNullMatrix n; let xGrid := uniformInteriorGrid L Nx
    let Ψ_u := operatorCollocationMatrix L_op ϕ xGrid; let Φ_u := collocationEvalMatrix ϕ xGrid
    let ϕ_ss : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_ss k p * ϕ k x
    let L_ss : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_ss k p * L_op (ϕ k) x
    let S_ss_u : ℕ → Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ := fun M ↦
      eigReducedS (operatorCollocationMatrix L_op ϕ (uniformInteriorGrid L M))
        (collocationEvalMatrix ϕ (uniformInteriorGrid L M)) Tb_ss
    (eigReducedG Φ_u Tb_ss).PosDef ∧
      (∃ (V : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) (d : Fin (n - 3) → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ_u Φ_u Tb_ss)
          (eigReducedG Φ_u Tb_ss) V d ∧ IsUnit V ∧ ∀ j : Fin (n - 3),
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ_u Φ_u Tb_ss)
                (eigReducedG Φ_u Tb_ss) (d j) (fun i ↦ V i j) ∧
              ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j)) ∧
              IsSimplySupportedBC L (pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j)) ∧
              ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (eigContStiffness L L_ss ϕ_ss).IsSymm ∧ (eigContStiffness L L_ss ϕ_ss).PosDef ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • S_ss_u M) Filter.atTop
        (𝓝 (eigContStiffness L L_ss ϕ_ss)) ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • (S_ss_u M - (S_ss_u M)ᵀ)) Filter.atTop
        (𝓝 (0 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ)) :=
  simplySupportedBeam_benchmarkPencil hL hE hI hρ hA hn hNx (injective_uniformInteriorGrid hL Nx)

/-- **End-to-end Eig-PIELM reduced pencil and asymptotic symmetrization for the fixed–fixed
(clamped) Euler–Bernoulli beam.** -/
theorem clampedBeam_benchmarkPencil {L E I ρ A : ℝ} (hL : 0 < L) (hE : 0 < E) (hI : 0 < I)
    (hρ : 0 < ρ) (hA : 0 < A) {n Nx : ℕ} (hn : 4 ≤ n) (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    let ϕ := bernsteinFeature1D L n; let L_op := uniformBeamOp E I ρ A
    let Tb_cl := clampedBernsteinNullMatrix n
    let Ψ := operatorCollocationMatrix L_op ϕ xInt; let Φ := collocationEvalMatrix ϕ xInt
    let ϕ_cl : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_cl k p * ϕ k x
    let L_cl : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_cl k p * L_op (ϕ k) x
    let S_cl : ℕ → Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ := fun M ↦
      eigReducedS (operatorCollocationMatrix L_op ϕ (uniformInteriorGrid L M))
        (collocationEvalMatrix ϕ (uniformInteriorGrid L M)) Tb_cl
    (eigReducedG Φ Tb_cl).PosDef ∧
      (∃ (V : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) (d : Fin (n - 3) → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_cl)
          (eigReducedG Φ Tb_cl) V d ∧
          IsUnit V ∧ ∀ j : Fin (n - 3),
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_cl)
                (eigReducedG Φ Tb_cl)
                (d j) (fun i ↦ V i j) ∧ ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j)) ∧
              IsFixedFixedBC L (pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j)) ∧
              ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (eigContStiffness L L_cl ϕ_cl).IsSymm ∧ (eigContStiffness L L_cl ϕ_cl).PosDef ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • S_cl M) Filter.atTop
        (𝓝 (eigContStiffness L L_cl ϕ_cl)) ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • (S_cl M - (S_cl M)ᵀ)) Filter.atTop
        (𝓝 (0 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ)) :=
  beamBenchmarkPencil_core hL hE hI hρ hA hNx hx (injective_clampedBernsteinNullMatrix_mulVec n)
    (isFixedFixedBC_clampedBernsteinNullMatrix hL.ne' hn)
    (fun u hu ↦ by rw [isFixedFixedBC_iff] at hu; exact ⟨hu.1, Or.inl hu.2.1⟩)
    (fun u v hu hv _ hvbc ↦
      eulerBernoulliSpatialOp_weakForm_of_fixedFixed contDiff_const hu hv hvbc)

/-- Uniform interior grid specialization of
`Papers.arxiv_2508_15343.clampedBeam_benchmarkPencil`. -/
theorem clampedBeam_uniformGrid_benchmarkPencil {L E I ρ A : ℝ} (hL : 0 < L) (hE : 0 < E)
    (hI : 0 < I) (hρ : 0 < ρ) (hA : 0 < A) {n Nx : ℕ} (hn : 4 ≤ n) (hNx : n < Nx) :
    let ϕ := bernsteinFeature1D L n; let L_op := uniformBeamOp E I ρ A
    let Tb_cl := clampedBernsteinNullMatrix n; let xGrid := uniformInteriorGrid L Nx
    let Ψ_u := operatorCollocationMatrix L_op ϕ xGrid; let Φ_u := collocationEvalMatrix ϕ xGrid
    let ϕ_cl : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_cl k p * ϕ k x
    let L_cl : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_cl k p * L_op (ϕ k) x
    let S_cl_u : ℕ → Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ := fun M ↦
      eigReducedS (operatorCollocationMatrix L_op ϕ (uniformInteriorGrid L M))
        (collocationEvalMatrix ϕ (uniformInteriorGrid L M)) Tb_cl
    (eigReducedG Φ_u Tb_cl).PosDef ∧
      (∃ (V : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) (d : Fin (n - 3) → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ_u Φ_u Tb_cl)
          (eigReducedG Φ_u Tb_cl) V d ∧ IsUnit V ∧ ∀ j : Fin (n - 3),
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ_u Φ_u Tb_cl)
                (eigReducedG Φ_u Tb_cl) (d j) (fun i ↦ V i j) ∧
              ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j)) ∧
              IsFixedFixedBC L (pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j)) ∧
              ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (eigContStiffness L L_cl ϕ_cl).IsSymm ∧ (eigContStiffness L L_cl ϕ_cl).PosDef ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • S_cl_u M) Filter.atTop
        (𝓝 (eigContStiffness L L_cl ϕ_cl)) ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • (S_cl_u M - (S_cl_u M)ᵀ)) Filter.atTop
        (𝓝 (0 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ)) :=
  clampedBeam_benchmarkPencil hL hE hI hρ hA hn hNx (injective_uniformInteriorGrid hL Nx)

/-- **End-to-end Eig-PIELM reduced pencil and asymptotic symmetrization for the cantilever
Euler–Bernoulli beam.** -/
theorem cantileverBeam_benchmarkPencil {L E I ρ A : ℝ} (hL : 0 < L) (hE : 0 < E) (hI : 0 < I)
    (hρ : 0 < ρ) (hA : 0 < A) {n Nx : ℕ} (hn : 4 ≤ n) (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    let ϕ := bernsteinFeature1D L n; let L_op := uniformBeamOp E I ρ A
    let Tb_ca := cantileverBernsteinNullMatrix n
    let Ψ := operatorCollocationMatrix L_op ϕ xInt; let Φ := collocationEvalMatrix ϕ xInt
    let ϕ_ca : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_ca k p * ϕ k x
    let L_ca : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_ca k p * L_op (ϕ k) x
    let S_ca : ℕ → Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ := fun M ↦
      eigReducedS (operatorCollocationMatrix L_op ϕ (uniformInteriorGrid L M))
        (collocationEvalMatrix ϕ (uniformInteriorGrid L M)) Tb_ca
    (eigReducedG Φ Tb_ca).PosDef ∧
      (∃ (V : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) (d : Fin (n - 3) → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_ca)
          (eigReducedG Φ Tb_ca) V d ∧
          IsUnit V ∧ ∀ j : Fin (n - 3),
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_ca)
                (eigReducedG Φ Tb_ca)
                (d j) (fun i ↦ V i j) ∧ ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j)) ∧
              IsFixedFreeBC L (pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j)) ∧
              ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (eigContStiffness L L_ca ϕ_ca).IsSymm ∧ (eigContStiffness L L_ca ϕ_ca).PosDef ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • S_ca M) Filter.atTop
        (𝓝 (eigContStiffness L L_ca ϕ_ca)) ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • (S_ca M - (S_ca M)ᵀ)) Filter.atTop
        (𝓝 (0 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ)) :=
  beamBenchmarkPencil_core hL hE hI hρ hA hNx hx
    (injective_cantileverBernsteinNullMatrix_mulVec hn)
    (fun y ↦ by rw [pielmAnsatz_bernsteinFeature1D_eq]
                exact isFixedFreeBC_cantileverBernsteinNullMatrix hL.ne' hn y)
    (fun u hu ↦ by rw [isFixedFreeBC_iff] at hu; exact ⟨hu.1, Or.inl hu.2.1⟩)
    (fun u v hu hv hubc hvbc ↦
      eulerBernoulliSpatialOp_weakForm_of_fixedFreeGraded contDiff_const hu hv
        ((isFixedFreeGradedBC_const_iff (mul_pos hE hI).ne'
          (hu.of_le (by norm_num)).contDiffAt).mpr hubc)
        ((isFixedFreeGradedBC_const_iff (mul_pos hE hI).ne'
          (hv.of_le (by norm_num)).contDiffAt).mpr hvbc))

/-- Uniform interior grid specialization of
`Papers.arxiv_2508_15343.cantileverBeam_benchmarkPencil`. -/
theorem cantileverBeam_uniformGrid_benchmarkPencil {L E I ρ A : ℝ} (hL : 0 < L) (hE : 0 < E)
    (hI : 0 < I) (hρ : 0 < ρ) (hA : 0 < A) {n Nx : ℕ} (hn : 4 ≤ n) (hNx : n < Nx) :
    let ϕ := bernsteinFeature1D L n; let L_op := uniformBeamOp E I ρ A
    let Tb_ca := cantileverBernsteinNullMatrix n; let xGrid := uniformInteriorGrid L Nx
    let Ψ_u := operatorCollocationMatrix L_op ϕ xGrid; let Φ_u := collocationEvalMatrix ϕ xGrid
    let ϕ_ca : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_ca k p * ϕ k x
    let L_ca : Fin (n - 3) → ℝ → ℝ := fun p x ↦ ∑ k : Fin (n + 1), Tb_ca k p * L_op (ϕ k) x
    let S_ca_u : ℕ → Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ := fun M ↦
      eigReducedS (operatorCollocationMatrix L_op ϕ (uniformInteriorGrid L M))
        (collocationEvalMatrix ϕ (uniformInteriorGrid L M)) Tb_ca
    (eigReducedG Φ_u Tb_ca).PosDef ∧
      (∃ (V : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ) (d : Fin (n - 3) → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ_u Φ_u Tb_ca)
          (eigReducedG Φ_u Tb_ca) V d ∧ IsUnit V ∧ ∀ j : Fin (n - 3),
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ_u Φ_u Tb_ca)
                (eigReducedG Φ_u Tb_ca) (d j) (fun i ↦ V i j) ∧
              ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j)) ∧
              IsFixedFreeBC L (pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j)) ∧
              ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (eigContStiffness L L_ca ϕ_ca).IsSymm ∧ (eigContStiffness L L_ca ϕ_ca).PosDef ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • S_ca_u M) Filter.atTop
        (𝓝 (eigContStiffness L L_ca ϕ_ca)) ∧
      Tendsto (fun M : ℕ ↦ (L / ((M : ℝ) + 1)) • (S_ca_u M - (S_ca_u M)ᵀ)) Filter.atTop
        (𝓝 (0 : Matrix (Fin (n - 3)) (Fin (n - 3)) ℝ)) :=
  cantileverBeam_benchmarkPencil hL hE hI hρ hA hn hNx (injective_uniformInteriorGrid hL Nx)

/-- **Concrete Euler–Bernoulli beam benchmark parameter instantiation.** Jointly instantiates all
three beam benchmarks at `L = 0.12`, `b = 0.003`, `h = 0.002`, `I = rectBeamInertia b h`,
`A = rectBeamArea b h`, `E = 210 × 10⁹`, `ρ = 7800`, `n = 23` (`24` neurons → `20` reduced modes),
and `Nx = 50000` uniform interior nodes. -/
theorem beamBenchmarks_section41_instantiation :
    let L : ℝ := 12 / 100; let b : ℝ := 3 / 1000; let h : ℝ := 2 / 1000
    let I : ℝ := rectBeamInertia b h; let A : ℝ := rectBeamArea b h
    let E : ℝ := 210 * 10 ^ 9; let ρ : ℝ := 7800
    let ϕ := bernsteinFeature1D L 23; let L_op := uniformBeamOp E I ρ A
    let xInt := uniformInteriorGrid L 50000
    let Ψ := operatorCollocationMatrix L_op ϕ xInt; let Φ := collocationEvalMatrix ϕ xInt
    let Tb_ss := simplySupportedBernsteinNullMatrix 23
    let Tb_cl := clampedBernsteinNullMatrix 23; let Tb_ca := cantileverBernsteinNullMatrix 23
    Fintype.card (Fin (23 + 1)) = 24 ∧ Fintype.card (Fin (23 - 3)) = 20 ∧
      (eigReducedG Φ Tb_ss).PosDef ∧ (eigReducedG Φ Tb_cl).PosDef ∧ (eigReducedG Φ Tb_ca).PosDef ∧
      (∃ (V : Matrix (Fin 20) (Fin 20) ℝ) (d : Fin 20 → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_ss)
          (eigReducedG Φ Tb_ss) V d ∧
          IsUnit V ∧ ∀ j : Fin 20, ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j)) ∧
            IsSimplySupportedBC L (pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j)) ∧
            ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_ss *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (∃ (V : Matrix (Fin 20) (Fin 20) ℝ) (d : Fin 20 → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_cl)
          (eigReducedG Φ Tb_cl) V d ∧
          IsUnit V ∧ ∀ j : Fin 20, ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j)) ∧
            IsFixedFixedBC L (pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j)) ∧
            ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_cl *ᵥ fun i ↦ V i j) x ≠ 0) ∧
      (∃ (V : Matrix (Fin 20) (Fin 20) ℝ) (d : Fin 20 → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb_ca)
          (eigReducedG Φ Tb_ca) V d ∧
          IsUnit V ∧ ∀ j : Fin 20, ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j)) ∧
            IsFixedFreeBC L (pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j)) ∧
            ∃ x ∈ Set.Ioo 0 L, pielmAnsatz ϕ (Tb_ca *ᵥ fun i ↦ V i j) x ≠ 0) := by
  intro L b h I A E ρ ϕ L_op xInt Ψ Φ Tb_ss Tb_cl Tb_ca
  have hL : 0 < L := by dsimp [L]; norm_num
  have hb : 0 < b := by dsimp [b]; norm_num
  have hh : 0 < h := by dsimp [h]; norm_num
  have hI : 0 < I := rectBeamInertia_pos hb hh; have hA : 0 < A := rectBeamArea_pos hb hh
  have hE : 0 < E := by dsimp [E]; norm_num
  have hρ : 0 < ρ := by dsimp [ρ]; norm_num
  have hn : 4 ≤ 23 := by omega
  have hNx : 23 < 50000 := by omega
  obtain ⟨hG_ss, ⟨V_ss, d_ss, hVd_ss, hV_ss, hm_ss⟩, -⟩ :=
    simplySupportedBeam_uniformGrid_benchmarkPencil hL hE hI hρ hA hn hNx
  obtain ⟨hG_cl, ⟨V_cl, d_cl, hVd_cl, hV_cl, hm_cl⟩, -⟩ :=
    clampedBeam_uniformGrid_benchmarkPencil hL hE hI hρ hA hn hNx
  obtain ⟨hG_ca, ⟨V_ca, d_ca, hVd_ca, hV_ca, hm_ca⟩, -⟩ :=
    cantileverBeam_uniformGrid_benchmarkPencil hL hE hI hρ hA hn hNx
  exact ⟨by simp, by simp, hG_ss, hG_cl, hG_ca,
    ⟨V_ss, d_ss, hVd_ss, hV_ss, fun j ↦ (hm_ss j).2⟩,
    ⟨V_cl, d_cl, hVd_cl, hV_cl, fun j ↦ (hm_cl j).2⟩,
    ⟨V_ca, d_ca, hVd_ca, hV_ca, fun j ↦ (hm_ca j).2⟩⟩

end BeamBenchmarkPencils

/-! ### 3. End-to-End 2D Rectangular Acoustic Cavity Eig-PIELM Pencil -/

section RectCavityPencil

/-- Bridge identifying `collocationEvalMatrix (rectBernsteinBasis L H nx ny)` on a Cartesian
grid `(i, j) ↦ (xGrid i, yGrid j)` with `rectBernsteinCollocationMatrix L H nx ny xGrid yGrid`. -/
@[simp]
theorem collocationEvalMatrix_rectBernsteinBasis_eq (L H : ℝ) (nx ny : ℕ) {Mx My : ℕ}
    (xGrid : Fin Mx → ℝ) (yGrid : Fin My → ℝ) :
    collocationEvalMatrix (rectBernsteinBasis L H nx ny)
        (fun p : Fin Mx × Fin My ↦ WithLp.toLp 2 ![xGrid p.1, yGrid p.2]) =
      rectBernsteinCollocationMatrix L H nx ny xGrid yGrid := by
  ext p idx
  simp [collocationEvalMatrix_apply, rectBernsteinBasis_def, rectBernsteinCollocationMatrix_apply]

/-- **Interior nontriviality of 2D Bernstein PIELM expansions on `(0, L) × (0, H)`.** For `0 < L`,
`0 < H`, and nonzero `c : Fin (nx + 1) × Fin (ny + 1) → ℝ`,
`pielmAnsatz (rectBernsteinBasis L H nx ny) c` is nonzero on `openBox ![0, 0] ![L, H]`. -/
theorem exists_mem_openBox_pielmAnsatz_rectBernsteinBasis_ne_zero {L H : ℝ} (hL : 0 < L)
    (hH : 0 < H) {nx ny : ℕ} {c : Fin (nx + 1) × Fin (ny + 1) → ℝ} (hc : c ≠ 0) :
    ∃ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
      pielmAnsatz (rectBernsteinBasis L H nx ny) c x ≠ 0 := by
  by_contra hall; push Not at hall
  let xGrid : Fin (nx + 1) → ℝ := uniformInteriorGrid L (nx + 1)
  let yGrid : Fin (ny + 1) → ℝ := uniformInteriorGrid H (ny + 1)
  have hmul : rectBernsteinCollocationMatrix L H nx ny xGrid yGrid *ᵥ c = 0 := by
    rw [← collocationEvalMatrix_rectBernsteinBasis_eq]; ext p
    rw [collocationEvalMatrix_mulVec_apply, Pi.zero_apply]; refine hall _ ?_
    rw [TauCeti.PDE.coe_openBox, Set.mem_ofPred_eq]; intro i; fin_cases i
    · exact uniformInteriorGrid_mem_Ioo hL (nx + 1) p.1
    · exact uniformInteriorGrid_mem_Ioo hH (ny + 1) p.2
  exact hc (injective_rectBernsteinCollocationMatrix_mulVec hL.ne' hH.ne'
    (Nat.lt_succ_self nx) (Nat.lt_succ_self ny) (injective_uniformInteriorGrid hL (nx + 1))
    (injective_uniformInteriorGrid hH (ny + 1)) (by rwa [Matrix.mulVec_zero]))

/-- Continuous `L²((0, L) × (0, H))` Helmholtz stiffness matrix on a mode family
`ϕ_red : ρ → EuclideanSpace ℝ (Fin 2) → ℝ` with entries `∫ (-Δ (ϕ_red p) x) * ϕ_red q x`. -/
def rectHelmholtzContStiffness {ρ : Type*} (L H : ℝ)
    (ϕ_red : ρ → EuclideanSpace ℝ (Fin 2) → ℝ) : Matrix ρ ρ ℝ :=
  Matrix.of fun p q ↦
    ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
      (-Δ (ϕ_red p) x) * ϕ_red q x
/-- Definitional expansion of `Papers.arxiv_2508_15343.rectHelmholtzContStiffness`. -/
theorem rectHelmholtzContStiffness_def {ρ : Type*} (L H : ℝ)
    (ϕ_red : ρ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    rectHelmholtzContStiffness L H ϕ_red = Matrix.of fun p q ↦
      ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
        (-Δ (ϕ_red p) x) * ϕ_red q x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.rectHelmholtzContStiffness`. -/
@[simp, grind =] theorem rectHelmholtzContStiffness_apply {ρ : Type*} (L H : ℝ)
    (ϕ_red : ρ → EuclideanSpace ℝ (Fin 2) → ℝ) (p q : ρ) :
    rectHelmholtzContStiffness L H ϕ_red p q =
      ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
        (-Δ (ϕ_red p) x) * ϕ_red q x := by rfl

/-- **Exact symmetry of `rectHelmholtzContStiffness`** for `C²` rigid-wall Neumann modes on
`[0, L] × [0, H]` (`0 < L`, `0 < H`). -/
theorem isSymm_rectHelmholtzContStiffness {ρ : Type*} {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {ϕ_red : ρ → EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ : ∀ p : ρ, ContDiff ℝ 2 (ϕ_red p))
    (hbc : ∀ p : ρ, IsRectRigidWallNeumannBC L H (ϕ_red p)) :
    (rectHelmholtzContStiffness L H ϕ_red).IsSymm := by
  ext p q
  rw [Matrix.transpose_apply, rectHelmholtzContStiffness_apply, rectHelmholtzContStiffness_apply,
    rectNeumann_laplacian_symm hL hH (hϕ q) (hϕ p) (hbc q) (hbc p)]
  exact setIntegral_congr_fun (TauCeti.PDE.openBox ![0, 0] ![L, H]).isOpen.measurableSet
    fun _ _ ↦ mul_comm _ _

private lemma integrableOn_openBox_of_continuous_aux {L H : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : Continuous F) :
    IntegrableOn F
      (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  have hbdd : Bornology.IsBounded
      (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨|L| + |H|, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [TauCeti.PDE.coe_openBox, Set.mem_ofPred_eq] at hx
    have h0 := hx 0; have h1 := hx 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hx0 : |x 0| ≤ |L| := by rw [abs_of_pos h0.1]; exact h0.2.le.trans (le_abs_self L)
    have hx1 : |x 1| ≤ |H| := by rw [abs_of_pos h1.1]; exact h1.2.le.trans (le_abs_self H)
    have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1)]
  exact (hF.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private lemma setIntegral_openBox_sum_of_continuous {ι : Type*} (s : Finset ι) {L H : ℝ}
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
      (∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
        f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hk_c := hf k (Finset.mem_insert_self k s)
    have hs_c : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
      have := fun i (hi : i ∈ s) ↦ hf i (Finset.mem_insert_of_mem hi); fun_prop
    simp_rw [Finset.sum_insert hk]
    rw [integral_add (integrableOn_openBox_of_continuous_aux hk_c)
      (integrableOn_openBox_of_continuous_aux hs_c),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma laplacian_pielmAnsatz_eq {κ : Type*} [Fintype κ]
    {ϕ : κ → EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ : ∀ k : κ, ContDiff ℝ 2 (ϕ k)) (c : κ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (pielmAnsatz ϕ c) x = ∑ k : κ, c k * Δ (ϕ k) x := by
  classical
  rw [pielmAnsatz_eq_sum_smul]
  have hsum : ∀ s : Finset κ, ContDiff ℝ 2 (∑ k ∈ s, c k • ϕ k) ∧
      Δ (∑ k ∈ s, c k • ϕ k) x = ∑ k ∈ s, c k * Δ (ϕ k) x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact ⟨contDiff_const, by simp [show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ 0 from rfl]⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha2 : ContDiff ℝ 2 (c a • ϕ a) := (contDiff_const (c := c a)).smul (hϕ a)
      refine ⟨ha2.add ih.1, ?_⟩
      rw [ha2.contDiffAt.laplacian_add ih.1.contDiffAt,
        InnerProductSpace.laplacian_smul (c a) (hϕ a).contDiffAt, smul_eq_mul, ih.2]
  exact (hsum Finset.univ).2

private lemma isRectRigidWallNeumannBC_pielmAnsatz {κ : Type*} [Fintype κ] {L H : ℝ}
    {ϕ : κ → EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ : ∀ k : κ, Differentiable ℝ (ϕ k))
    (hbc : ∀ k : κ, IsRectRigidWallNeumannBC L H (ϕ k)) (c : κ → ℝ) :
    IsRectRigidWallNeumannBC L H (pielmAnsatz ϕ c) := by
  have hfderiv : ∀ (x e : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (pielmAnsatz ϕ c) x e = ∑ k : κ, c k * fderiv ℝ (ϕ k) x e := fun x e ↦ by
    rw [pielmAnsatz_eq_sum_smul, show (∑ k : κ, c k • ϕ k) = fun y ↦ ∑ k : κ, (c k • ϕ k) y by
      ext y; simp, fderiv_fun_sum fun k _ ↦ (hϕ k x).const_smul (c k), _root_.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_smul (hϕ k x), _root_.smul_apply, smul_eq_mul]
  rw [isRectRigidWallNeumannBC_iff_fderiv]; refine ⟨fun x hx ↦ ?_, fun x hy ↦ ?_⟩
  · rw [hfderiv]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [(isRectRigidWallNeumannBC_iff_fderiv.mp (hbc k)).1 x hx, mul_zero]
  · rw [hfderiv]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [(isRectRigidWallNeumannBC_iff_fderiv.mp (hbc k)).2 x hy, mul_zero]

/-- **Positive semidefiniteness of `rectHelmholtzContStiffness`** for finite families of `C²`
rigid-wall Neumann modes on `[0, L] × [0, H]` (`0 < L`, `0 < H`). -/
theorem posSemidef_rectHelmholtzContStiffness {ρ : Type*} [Finite ρ] {L H : ℝ} (hL : 0 < L)
    (hH : 0 < H) {ϕ_red : ρ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hϕ : ∀ p : ρ, ContDiff ℝ 2 (ϕ_red p))
    (hbc : ∀ p : ρ, IsRectRigidWallNeumannBC L H (ϕ_red p)) :
    (rectHelmholtzContStiffness L H ϕ_red).PosSemidef := by
  cases nonempty_fintype ρ
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.PDE.openBox ![0, 0] ![L, H]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (isSymm_rectHelmholtzContStiffness hL hH hϕ hbc).eq) fun y ↦ ?_
  let u := pielmAnsatz ϕ_red y
  have hu_c2 : ContDiff ℝ 2 u := contDiff_pielmAnsatz hϕ y
  have hu_bc : IsRectRigidWallNeumannBC L H u :=
    isRectRigidWallNeumannBC_pielmAnsatz (fun p ↦ (hϕ p).differentiable (by norm_num)) hbc y
  have hterm_cont : ∀ p q : ρ, Continuous (fun x ↦ (-Δ (ϕ_red p) x) * ϕ_red q x) := fun p q ↦
    ((hϕ p).continuous_laplacian.neg).mul (hϕ q).continuous
  have hquad_eq : star y ⬝ᵥ (rectHelmholtzContStiffness L H ϕ_red *ᵥ y) =
      ∫ x in Ω, (-Δ u x) * u x := by
    have hexp : (fun x ↦ (-Δ u x) * u x) =
        fun x ↦ ∑ p : ρ, ∑ q : ρ, (y p * y q) * ((-Δ (ϕ_red p) x) * ϕ_red q x) := by
      ext x; dsimp only [u]
      rw [laplacian_pielmAnsatz_eq hϕ y x, pielmAnsatz_apply, ← Finset.sum_neg_distrib,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrow_cont : ∀ p : ρ,
        Continuous (fun x ↦ ∑ q : ρ, (y p * y q) * ((-Δ (ϕ_red p) x) * ϕ_red q x)) := fun p ↦ by
      have := fun q ↦ hterm_cont p q; fun_prop
    symm
    rw [hexp, setIntegral_openBox_sum_of_continuous Finset.univ fun p _ ↦ hrow_cont p, star_trivial]
    simp only [dotProduct, Matrix.mulVec, rectHelmholtzContStiffness_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [setIntegral_openBox_sum_of_continuous Finset.univ
      (f := fun q x ↦ (y p * y q) * ((-Δ (ϕ_red p) x) * ϕ_red q x))
      (fun q _ ↦ continuous_const.mul (hterm_cont p q)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [integral_const_mul]; ring
  rw [hquad_eq, rectNeumann_green_first hL hH hu_c2 hu_c2 hu_bc]
  exact integral_nonneg fun _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- **Symmetry, positive semidefiniteness, and exact constant zero-mode of the 2D continuous
Neumann-reduced Bernstein Helmholtz stiffness matrix** (`0 < L`, `0 < H`, `2 ≤ nx`, `2 ≤ ny`). -/
theorem rectHelmholtzContStiffness_neumannBernstein_properties {L H : ℝ} (hL : 0 < L)
    (hH : 0 < H) {nx ny : ℕ} (hnx : 2 ≤ nx) (hny : 2 ≤ ny) :
    let Tb := neumannRectBernsteinNullMatrix nx ny
    let ϕ_red : Fin (nx - 1) × Fin (ny - 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun q x ↦ ∑ idx : Fin (nx + 1) × Fin (ny + 1), Tb idx q * rectBernsteinBasis L H nx ny idx x
    let K := rectHelmholtzContStiffness L H ϕ_red
    K.IsSymm ∧ K.PosSemidef ∧
      (∃ y₀ : Fin (nx - 1) × Fin (ny - 1) → ℝ,
        y₀ ≠ 0 ∧ pielmAnsatz (rectBernsteinBasis L H nx ny) (Tb *ᵥ y₀) = (fun _ ↦ 1) ∧
          K *ᵥ y₀ = 0) ∧ ¬ K.PosDef := by
  intro Tb ϕ_red K
  have hcol := matrix_col_eq_mulVec_single Tb
  have hϕ_eq : ∀ q, ϕ_red q = pielmAnsatz (rectBernsteinBasis L H nx ny) (Tb *ᵥ Pi.single q 1) :=
    fun q ↦ by ext x; rw [pielmAnsatz_apply, ← hcol q]
  have hϕ_c2 : ∀ q, ContDiff ℝ 2 (ϕ_red q) := fun q ↦ by
    rw [hϕ_eq q]; exact (contDiff_pielmAnsatz
      (fun idx ↦ contDiff_rectBernsteinBasis L H nx ny idx) _).of_le le_top
  have hϕ_bc : ∀ q, IsRectRigidWallNeumannBC L H (ϕ_red q) := fun q ↦ by
    have hrew : ϕ_red q = fun x ↦ ∑ idx : Fin (nx + 1) × Fin (ny + 1),
        (Tb *ᵥ Pi.single q 1) idx * rectBernsteinBasis L H nx ny idx x :=
      funext fun x ↦ by rw [hϕ_eq q, pielmAnsatz_apply]
    rw [hrew]; exact isRectRigidWallNeumannBC_neumannRectBernsteinNullMatrix hL.ne' hH.ne' hnx hny _
  have hsymm : K.IsSymm := isSymm_rectHelmholtzContStiffness hL hH hϕ_c2 hϕ_bc
  have hpsd : K.PosSemidef := posSemidef_rectHelmholtzContStiffness hL hH hϕ_c2 hϕ_bc
  obtain ⟨yX, hyX⟩ := (exists_neumannBernsteinNullMatrix_mulVec_iff hL.ne' hnx (fun _ ↦ 1)).mpr
    (by simp_rw [one_mul, sum_eval_scaledBernsteinPoly]; simp)
  obtain ⟨yY, hyY⟩ := (exists_neumannBernsteinNullMatrix_mulVec_iff hH.ne' hny (fun _ ↦ 1)).mpr
    (by simp_rw [one_mul, sum_eval_scaledBernsteinPoly]; simp)
  let y₀ : Fin (nx - 1) × Fin (ny - 1) → ℝ := fun q ↦ yX q.1 * yY q.2
  have hTby₀ : Tb *ᵥ y₀ = fun _ ↦ 1 := by
    ext ⟨px, py⟩; have hx1 := congrFun hyX px; have hy1 := congrFun hyY py
    simp only [Matrix.mulVec, dotProduct] at hx1 hy1 ⊢
    change (∑ q : Fin (nx - 1) × Fin (ny - 1),
      neumannRectBernsteinNullMatrix nx ny (px, py) q * (yX q.1 * yY q.2)) = 1
    simp_rw [neumannRectBernsteinNullMatrix_apply]; rw [Fintype.sum_prod_type]
    have hfac : (∑ qx : Fin (nx - 1), ∑ qy : Fin (ny - 1),
        neumannBernsteinNullMatrix nx px qx * neumannBernsteinNullMatrix ny py qy *
          (yX qx * yY qy)) =
        (∑ qx : Fin (nx - 1), neumannBernsteinNullMatrix nx px qx * yX qx) *
          (∑ qy : Fin (ny - 1), neumannBernsteinNullMatrix ny py qy * yY qy) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun qx _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, hx1, hy1, one_mul]
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by
    have hmul0 : Tb *ᵥ y₀ = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [hTby₀] at hmul0; exact one_ne_zero (congrFun hmul0 (0, 0))
  have hansatz_one : pielmAnsatz (rectBernsteinBasis L H nx ny) (Tb *ᵥ y₀) = fun _ ↦ 1 := by
    rw [hTby₀]; ext x; simp [sum_rectBernsteinBasis]
  have hKy₀ : K *ᵥ y₀ = 0 := by
    ext p
    have hsum_one : ∀ x, (∑ q : Fin (nx - 1) × Fin (ny - 1), y₀ q * ϕ_red q x) = 1 := fun x ↦ by
      have hx := congrFun hansatz_one x; rw [pielmAnsatz_apply] at hx; rw [← hx]
      simp only [ϕ_red, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hcont : ∀ q, Continuous (fun x ↦ (-Δ (ϕ_red p) x) * ϕ_red q x * y₀ q) := fun q ↦
      (((hϕ_c2 p).continuous_laplacian.neg).mul (hϕ_c2 q).continuous).mul continuous_const
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    change (∑ q : Fin (nx - 1) × Fin (ny - 1),
      rectHelmholtzContStiffness L H ϕ_red p q * y₀ q) = 0
    simp_rw [rectHelmholtzContStiffness_apply, ← integral_mul_const]
    rw [← setIntegral_openBox_sum_of_continuous Finset.univ
      (f := fun q x ↦ (-Δ (ϕ_red p) x) * ϕ_red q x * y₀ q) fun q _ ↦ hcont q]
    have hrew : (fun x ↦ ∑ q, (-Δ (ϕ_red p) x) * ϕ_red q x * y₀ q) =
        fun x ↦ -Δ (ϕ_red p) x * 1 := by
      ext x; rw [← hsum_one x, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, rectNeumann_green_first hL hH (hϕ_c2 p) contDiff_const (hϕ_bc p)]; simp
  have hnot_pd : ¬ K.PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos hy₀_ne
    rw [hKy₀, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨hsymm, hpsd, ⟨y₀, hy₀_ne, hansatz_one, hKy₀⟩, hnot_pd⟩

/-- **End-to-end Eig-PIELM reduced pencil and mode reconstruction for the 2D rigid-walled
rectangular acoustic cavity.** -/
theorem rectCavity_benchmarkPencil {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {nx ny Mx My : ℕ}
    (hnx : 2 ≤ nx) (hny : 2 ≤ ny) (hMx : nx < Mx) (hMy : ny < My)
    {xGrid : Fin Mx → ℝ} {yGrid : Fin My → ℝ}
    (hx : Function.Injective xGrid) (hy : Function.Injective yGrid) :
    let ϕ := rectBernsteinBasis L H nx ny
    let L_helm : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) := fun P x ↦ -Δ P x
    let pts : Fin Mx × Fin My → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ![xGrid p.1, yGrid p.2]
    let Ψ := operatorCollocationMatrix L_helm ϕ pts; let Φ := collocationEvalMatrix ϕ pts
    let Tb := neumannRectBernsteinNullMatrix nx ny
    (eigReducedG Φ Tb).PosDef ∧
      ∃ (V : Matrix (Fin (nx - 1) × Fin (ny - 1)) (Fin (nx - 1) × Fin (ny - 1)) ℝ)
        (d : Fin (nx - 1) × Fin (ny - 1) → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb)
          (eigReducedG Φ Tb) V d ∧
          IsUnit V ∧ ∀ q : Fin (nx - 1) × Fin (ny - 1),
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb)
                (eigReducedG Φ Tb) (d q)
                (fun p ↦ V p q) ∧ ContDiff ℝ ⊤ (pielmAnsatz ϕ (Tb *ᵥ fun p ↦ V p q)) ∧
              IsRectRigidWallNeumannBC L H (pielmAnsatz ϕ (Tb *ᵥ fun p ↦ V p q)) ∧
              ∃ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
                pielmAnsatz ϕ (Tb *ᵥ fun p ↦ V p q) x ≠ 0 := by
  intro ϕ L_helm pts Ψ Φ Tb
  have hG_pos : (eigReducedG Φ Tb).PosDef := by
    rw [eigReducedG_def, eigDesignG_def,
      show Φ = rectBernsteinCollocationMatrix L H nx ny xGrid yGrid from
        collocationEvalMatrix_rectBernsteinBasis_eq L H nx ny xGrid yGrid, ← Matrix.mul_assoc]
    exact posDef_neumannRectBernsteinReducedGram hL.ne' hH.ne' hMx hMy hx hy
  obtain ⟨V, d, hVd, hV⟩ :=
    exists_isPencilEigenbasis_half_eigReducedP Ψ ((posDef_eigReducedG_iff_injective Φ Tb).mp hG_pos)
  refine ⟨hG_pos, V, d, hVd, hV, fun q ↦ ⟨hVd.isPencilEigenpair q,
    contDiff_pielmAnsatz (fun idx ↦ contDiff_rectBernsteinBasis L H nx ny idx) _, ?_, ?_⟩⟩
  · rw [show pielmAnsatz ϕ (Tb *ᵥ fun p ↦ V p q) =
        fun x ↦ ∑ idx : Fin (nx + 1) × Fin (ny + 1),
          (Tb *ᵥ fun p ↦ V p q) idx * rectBernsteinBasis L H nx ny idx x from
      funext (pielmAnsatz_apply ϕ _)]
    exact isRectRigidWallNeumannBC_neumannRectBernsteinNullMatrix hL.ne' hH.ne' hnx hny _
  · exact exists_mem_openBox_pielmAnsatz_rectBernsteinBasis_ne_zero hL hH
      ((mulVec_ne_zero_iff_of_injective
        (injective_neumannRectBernsteinNullMatrix_mulVec nx ny)).mpr (hVd.col_ne_zero q))

/-- Uniform Cartesian grid specialization of
`Papers.arxiv_2508_15343.rectCavity_benchmarkPencil`. -/
theorem rectCavity_uniformGrid_benchmarkPencil {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    {nx ny Mx My : ℕ} (hnx : 2 ≤ nx) (hny : 2 ≤ ny) (hMx : nx < Mx) (hMy : ny < My) :
    let ϕ_u := rectBernsteinBasis L H nx ny
    let L_helm : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) := fun P x ↦ -Δ P x
    let pts_u : Fin Mx × Fin My → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ![uniformInteriorGrid L Mx p.1, uniformInteriorGrid H My p.2]
    let Ψ_u := operatorCollocationMatrix L_helm ϕ_u pts_u
    let Φ_u := collocationEvalMatrix ϕ_u pts_u; let Tb_u := neumannRectBernsteinNullMatrix nx ny
    (eigReducedG Φ_u Tb_u).PosDef ∧
      ∃ (V : Matrix (Fin (nx - 1) × Fin (ny - 1)) (Fin (nx - 1) × Fin (ny - 1)) ℝ)
        (d : Fin (nx - 1) × Fin (ny - 1) → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ_u Φ_u Tb_u)
          (eigReducedG Φ_u Tb_u) V d ∧ IsUnit V ∧ ∀ q : Fin (nx - 1) × Fin (ny - 1),
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ_u Φ_u Tb_u)
                (eigReducedG Φ_u Tb_u) (d q) (fun p ↦ V p q) ∧
              ContDiff ℝ ⊤ (pielmAnsatz ϕ_u (Tb_u *ᵥ fun p ↦ V p q)) ∧
              IsRectRigidWallNeumannBC L H (pielmAnsatz ϕ_u (Tb_u *ᵥ fun p ↦ V p q)) ∧
              ∃ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
                pielmAnsatz ϕ_u (Tb_u *ᵥ fun p ↦ V p q) x ≠ 0 :=
  rectCavity_benchmarkPencil hL hH hnx hny hMx hMy
    (injective_uniformInteriorGrid hL Mx) (injective_uniformInteriorGrid hH My)

/-- **Concrete 2D rectangular acoustic cavity parameter instantiation.** Instantiates the 2D
rigid-walled rectangular acoustic cavity Eig-PIELM pencil at `nx = 13`, `ny = 13` (`196`
neurons → `144` reduced modes) and `Mx = 500`, `My = 3000` uniform grid nodes (`0 < L`, `0 < H`). -/
theorem rectCavity_section42_instantiation {L H : ℝ} (hL : 0 < L) (hH : 0 < H) :
    let ϕ_13 := rectBernsteinBasis L H 13 13
    let L_helm : (EuclideanSpace ℝ (Fin 2) → ℝ) → (EuclideanSpace ℝ (Fin 2) → ℝ) := fun P x ↦ -Δ P x
    let pts_13 : Fin 500 × Fin 3000 → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ![uniformInteriorGrid L 500 p.1, uniformInteriorGrid H 3000 p.2]
    let Ψ_13 := operatorCollocationMatrix L_helm ϕ_13 pts_13
    let Φ_13 := collocationEvalMatrix ϕ_13 pts_13
    let Tb_13 := neumannRectBernsteinNullMatrix 13 13
    Fintype.card (Fin (13 + 1) × Fin (13 + 1)) = 196 ∧
      Fintype.card (Fin (13 - 1) × Fin (13 - 1)) = 144 ∧ (eigReducedG Φ_13 Tb_13).PosDef ∧
      ∃ (V : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℝ) (d : Fin 12 × Fin 12 → ℝ),
        PaperLib.Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ_13 Φ_13 Tb_13)
          (eigReducedG Φ_13 Tb_13) V d ∧ IsUnit V ∧ ∀ q : Fin 12 × Fin 12,
            PaperLib.Matrix.IsPencilEigenpair ((1 / 2 : ℝ) • eigReducedP Ψ_13 Φ_13 Tb_13)
                (eigReducedG Φ_13 Tb_13) (d q) (fun p ↦ V p q) ∧
              ContDiff ℝ ⊤ (pielmAnsatz ϕ_13 (Tb_13 *ᵥ fun p ↦ V p q)) ∧
              IsRectRigidWallNeumannBC L H (pielmAnsatz ϕ_13 (Tb_13 *ᵥ fun p ↦ V p q)) ∧
              ∃ x ∈ (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2))),
                pielmAnsatz ϕ_13 (Tb_13 *ᵥ fun p ↦ V p q) x ≠ 0 := by
  obtain ⟨hG, V, d, hVd, hV, hm⟩ := rectCavity_uniformGrid_benchmarkPencil hL hH
    (nx := 13) (ny := 13) (Mx := 500) (My := 3000) (by omega) (by omega) (by omega) (by omega)
  exact ⟨rectBernstein_card_thirteen, neumannRectBernstein_card_thirteen, hG, V, d, hVd, hV, hm⟩

end RectCavityPencil
end Papers.arxiv_2508_15343
