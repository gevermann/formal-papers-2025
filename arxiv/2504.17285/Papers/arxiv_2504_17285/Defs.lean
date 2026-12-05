module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions for the 3D Steady Tropical Climate Model

This module defines the 3D steady tropical climate PDE system using upstream divergence
`TauCeti.PDE.divVec` and directional convection `TauCeti.PDE.directionalConvection`, together with
the annular domains and weighted annular `L^p` quantities studied in Dong–Zhang
(`arXiv:2504.17285v1`).

## Main declarations

### Differential operators and the PDE system
* `Papers.«arxiv-2504.17285».divOuterSelf`,
  `Papers.«arxiv-2504.17285».divOuterSelf_eq_directionalConvection_add_divVec_smul`: divergence
  `div(v ⊗ v)` of the outer product and its product-rule identity.
* `Papers.«arxiv-2504.17285».IsSteadyTropicalClimateSolution`: smooth solution predicate on
  `EuclideanSpace ℝ (Fin 3)` for the 3D steady tropical climate system, with temperature-shift
  invariance `IsSteadyTropicalClimateSolution.sub_const`, constant equilibria
  `isSteadyTropicalClimateSolution_const`, a coupled non-constant benchmark
  `exists_nontrivial_isSteadyTropicalClimateSolution`, and a negative benchmark
  `not_isSteadyTropicalClimateSolution_id`.

### Annular domains and weighted norms
* `Papers.«arxiv-2504.17285».annulusSet`,
  `Papers.«arxiv-2504.17285».annulusSet_ae_eq_ball_diff_closedBall`,
  `Papers.«arxiv-2504.17285».volume_real_annulusSet_le`: annular domain `B(0, r₂) \ B(0, r₁)` and
  basic measure-theoretic properties.
* `Papers.«arxiv-2504.17285».thetaMean`: spatial mean `⨍ x in B(0, 2R) \ B(0, R), θ x`.
* `Papers.«arxiv-2504.17285».annularX`, `Papers.«arxiv-2504.17285».annularY`,
  `Papers.«arxiv-2504.17285».annularZ`, `Papers.«arxiv-2504.17285».annularZBar`,
  `Papers.«arxiv-2504.17285».annularZPrime`: weighted annular `L^p` norms `X_{α, p, R}`,
  `Y_{β, q, R}`, `Z_{γ, r, R}`, `\overline{Z}_{γ, r, R}`, `Z'_{γ, λ, R}`, along with nonnegativity,
  constant-annihilation, and global `MemLp` decay at infinity.

## Source correspondence

* Section 1, equation `\eqref{equ1.1}`, and lines 174–180 of
  `main.tex` (`arXiv:2504.17285v1`).
* Section 3, temperature-shift invariance (line 559).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2504_17285

open TauCeti.PDE

/-! ## Differential operators and the 3D steady tropical climate system -/

/-- Divergence `div(v ⊗ v)` of the self outer product of `v : ℝ³ → ℝ³`, whose `i`-th component is
`div (v_i v)`. -/
def divOuterSelf (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ divVec (fun y ↦ v y i • v y) x

/-- Definition unfolding lemma for `divOuterSelf`. -/
theorem divOuterSelf_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    divOuterSelf v x = WithLp.toLp 2 fun i : Fin 3 ↦ divVec (fun y ↦ v y i • v y) x :=
  rfl

/-- Coordinate evaluation of `divOuterSelf`. -/
@[simp, grind =]
theorem divOuterSelf_apply (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    divOuterSelf v x i = divVec (fun y ↦ v y i • v y) x :=
  rfl

/-- Product rule for `div(v ⊗ v)`: at a differentiability point `x` of `v`,
`div(v ⊗ v)(x) = (v · ∇) v(x) + (div v(x)) v(x)`. -/
theorem divOuterSelf_eq_directionalConvection_add_divVec_smul
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hv : DifferentiableAt ℝ v x) :
    divOuterSelf v x = directionalConvection v v x + divVec v x • v x := by
  ext i
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (v x) i).comp x hv.hasFDerivAt).differentiableAt
  have htr :
      divVec (fun y ↦ v y i • v y) x =
        v x i * divVec v x + fderiv ℝ (fun y ↦ v y i) x (v x) := by
    rw [divVec_smul_fun hvi hv, gradient, InnerProductSpace.toDual_symm_apply]
    ring
  have hconv : directionalConvection v v x i = fderiv ℝ (fun y ↦ v y i) x (v x) := by
    have hcomp : fderiv ℝ (fun y ↦ v y i) x =
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ v x) :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (v x) i).comp x hv.hasFDerivAt).fderiv
    simp [directionalConvection_apply, hcomp]
  rw [divOuterSelf_apply, htr]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hconv]
  ring

/-- Smooth solution predicate `(u, π, v, θ)` on `ℝ³` for the 3D steady tropical climate system:
`-Δu + (u · ∇)u + ∇π + div(v ⊗ v) = 0`, `-Δv + (u · ∇)v + ∇θ + (v · ∇)u = 0`,
`-Δθ + ⟨u, ∇θ⟩ + div v = 0`, and `div u = 0`. -/
def IsSteadyTropicalClimateSolution
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (π : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ π ∧ ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ θ ∧
    (∀ x, -Laplacian.laplacian u x + directionalConvection u u x +
      gradient π x + divOuterSelf v x = 0) ∧
    (∀ x, -Laplacian.laplacian v x + directionalConvection u v x +
      gradient θ x + directionalConvection v u x = 0) ∧
    (∀ x, -Laplacian.laplacian θ x + ⟪u x, gradient θ x⟫_ℝ + divVec v x = 0) ∧
    (∀ x, divVec u x = 0)

/-- Definition unfolding lemma for `IsSteadyTropicalClimateSolution`. -/
theorem isSteadyTropicalClimateSolution_def
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (π : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsSteadyTropicalClimateSolution u π v θ ↔
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ π ∧ ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ θ ∧
        (∀ x, -Laplacian.laplacian u x + directionalConvection u u x +
          gradient π x + divOuterSelf v x = 0) ∧
        (∀ x, -Laplacian.laplacian v x + directionalConvection u v x +
          gradient θ x + directionalConvection v u x = 0) ∧
        (∀ x, -Laplacian.laplacian θ x + ⟪u x, gradient θ x⟫_ℝ + divVec v x = 0) ∧
        (∀ x, divVec u x = 0) :=
  Iff.rfl

/-- Characterization of `IsSteadyTropicalClimateSolution`. -/
@[simp, grind =]
theorem isSteadyTropicalClimateSolution_iff
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (π : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsSteadyTropicalClimateSolution u π v θ ↔
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ π ∧ ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ θ ∧
        (∀ x, -Laplacian.laplacian u x + directionalConvection u u x +
          gradient π x + divOuterSelf v x = 0) ∧
        (∀ x, -Laplacian.laplacian v x + directionalConvection u v x +
          gradient θ x + directionalConvection v u x = 0) ∧
        (∀ x, -Laplacian.laplacian θ x + ⟪u x, gradient θ x⟫_ℝ + divVec v x = 0) ∧
        (∀ x, divVec u x = 0) :=
  Iff.rfl

private lemma gradient_sub_const (θ : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ) :
    gradient (fun x ↦ θ x - c) = gradient θ := by
  ext x
  by_cases hθ : DifferentiableAt ℝ θ x
  · have hsub : HasGradientAt (fun y ↦ θ y - c) (gradient θ x) x := by
      have hf : HasFDerivAt (fun y ↦ θ y - c) (fderiv ℝ θ x) x := by
        convert hθ.hasFDerivAt.sub (hasFDerivAt_const c x) using 1
        simp
      rw [hasGradientAt_iff_hasFDerivAt, toDual_gradient]
      exact hf
    rw [hsub.gradient]
  · have hnsub : ¬ DifferentiableAt ℝ (fun y ↦ θ y - c) x := by
      intro hd
      have hadd := hd.add (differentiableAt_const c)
      apply hθ
      convert hadd using 1
      ext y
      exact (sub_add_cancel (θ y) c).symm
    rw [gradient_eq_zero_of_not_differentiableAt hnsub,
      gradient_eq_zero_of_not_differentiableAt hθ]

private lemma laplacian_sub_const {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (c : ℝ) :
    Laplacian.laplacian (fun x ↦ θ x - c) = Laplacian.laplacian θ := by
  ext x
  have hθ2 : ContDiffAt ℝ 2 θ x := hθ.contDiffAt.of_le (by simp)
  have hc2 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) x := contDiffAt_const
  rw [show (fun x ↦ θ x - c) = θ - fun _ ↦ c by rfl]
  rw [hθ2.laplacian_sub hc2]
  simp

/-- Temperature-shift invariance: subtracting a constant `c` from `θ` preserves solutions of the
3D steady tropical climate model. -/
theorem IsSteadyTropicalClimateSolution.sub_const
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {π : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : IsSteadyTropicalClimateSolution u π v θ) (c : ℝ) :
    IsSteadyTropicalClimateSolution u π v (fun x ↦ θ x - c) := by
  rcases h with ⟨hu, hπ, hv, hθ, h1, h2, h3, h4⟩
  refine ⟨hu, hπ, hv, hθ.sub contDiff_const, h1, ?_, ?_, h4⟩
  · intro x
    simpa [gradient_sub_const θ c] using h2 x
  · intro x
    simpa [gradient_sub_const θ c, laplacian_sub_const hθ c] using h3 x

/-- Equivalence for temperature-shift invariance of steady tropical climate solutions. -/
theorem isSteadyTropicalClimateSolution_sub_const_iff
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {π : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (c : ℝ) :
    IsSteadyTropicalClimateSolution u π v (fun x ↦ θ x - c) ↔
      IsSteadyTropicalClimateSolution u π v θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.sub_const c⟩
  simpa using h.sub_const (-c)

/-- Constant equilibrium solution `(0, π₀, 0, c)` of the 3D steady tropical climate system. -/
theorem isSteadyTropicalClimateSolution_const (π₀ c : ℝ) :
    IsSteadyTropicalClimateSolution (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Function.const _ π₀) 0 (Function.const _ c) := by
  have hconv0 : ∀ x,
      directionalConvection (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) 0 x = 0 :=
    fun x ↦ directionalConvection_zero_left 0 x
  have hdiv0 : ∀ x, divVec (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
    intro x
    change divVec (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3))) x = 0
    rw [divVec_eq_sum_single (differentiableAt_const _)]
    simp
  have hdivOuter0 : ∀ x,
      divOuterSelf (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
    intro x
    ext i
    rw [divOuterSelf_apply]
    have hf0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ((0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) y i) •
          (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) y) = 0 := by
      ext y j
      simp
    rw [hf0]
    exact hdiv0 x
  refine ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, ?_, ?_, ?_, hdiv0⟩
  · intro x
    have hlap0 : Laplacian.laplacian
        (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
      change Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3)))
        x = 0
      simp [InnerProductSpace.laplacian_const]
    rw [hlap0, hconv0 x, gradient_const', hdivOuter0 x]
    simp
  · intro x
    have hlap0 : Laplacian.laplacian
        (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
      change Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3)))
        x = 0
      simp [InnerProductSpace.laplacian_const]
    rw [hlap0, hconv0 x, gradient_const']
    simp
  · intro x
    have hlapc : Laplacian.laplacian (Function.const (EuclideanSpace ℝ (Fin 3)) c) x = 0 := by
      change Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) x = 0
      simp [InnerProductSpace.laplacian_const]
    rw [hlapc, gradient_const', hdiv0 x]
    simp

private lemma hasGradientAt_coord (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) (EuclideanSpace.single i 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) x i
  convert hL using 1
  ext v
  simp [EuclideanSpace.inner_single_left]

private lemma laplacian_coord_smul_single {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ f) (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (fun y ↦ f y • EuclideanSpace.single k (1 : ℝ)) x =
      Laplacian.laplacian f x • EuclideanSpace.single k (1 : ℝ) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single k 1)
  have hcomp : (fun y ↦ f y • EuclideanSpace.single k (1 : ℝ)) = L ∘ f := by
    ext y i
    simp [L]
  rw [hcomp]
  have hf2 : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  exact hf2.laplacian_CLM_comp_left

private lemma laplacian_coord_sq (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y j) ^ 2) x = 2 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  let p_j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) j
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z j) ^ 2) y = (2 * y j) • p_j := by
    intro y
    have hpy : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j) p_j y :=
      PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) y j
    have hp := HasFDerivAt.pow hpy 2
    simpa [pow_one, mul_comm, p_j] using hp.fderiv
  have h2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z j) ^ 2) y) x =
      ((2 : ℝ) • p_j).smulRight p_j := by
    have hf1 : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z j) ^ 2) y) =
        fun y ↦ (2 * y j) • p_j := funext h1
    rw [hf1]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * y j) ((2 : ℝ) • p_j) x :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) x j).const_mul 2
    exact (hd.smul_const p_j).fderiv
  have heval : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
      iteratedFDeriv ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ (z j) ^ 2) x
        ![(stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) i,
          (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) i] =
      2 * ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) i j) ^ 2 := fun i ↦ by
    rw [iteratedFDeriv_two_apply, h2]; simp [p_j, sq]; ring
  simp_rw [heval]
  rw [← Finset.mul_sum]
  let ej : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j 1
  have hnorm : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
      ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) i j) ^ 2 = 1 := by
    have horth := (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))).sum_inner_mul_inner ej ej
    have hej : ⟪ej, ej⟫_ℝ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [ej]
    rw [hej] at horth
    have hterm : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        ⟪ej, (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) i⟫_ℝ *
          ⟪(stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) i, ej⟫_ℝ =
        ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) i j) ^ 2 := fun i ↦ by
      rw [real_inner_comm ej ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))) i)]
      dsimp [ej]; rw [EuclideanSpace.inner_single_left]; simp [sq]
    simp_rw [hterm] at horth
    exact horth
  rw [hnorm, mul_one]

private lemma laplacian_coord_eq_zero (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j) x = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hf1 : ∀ y : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j) y =
        PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) j := fun y ↦
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) y j).fderiv
  have hf2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j) y) x = 0 := by
    rw [show (fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j) y) =
      fun _ ↦ PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) j from funext hf1]
    simp
  simp [iteratedFDeriv_two_apply, hf2]

/-- Existence of a genuinely coupled non-constant smooth solution of the 3D steady tropical
climate model with `u ≠ 0`, `v ≠ 0`, and `∇θ ≠ 0`:
`u(x) = x₁ e₂`, `v(x) = (1 / 2) x₁² e₀`, `θ(x) = x₀`, `π = 0`. -/
theorem exists_nontrivial_isSteadyTropicalClimateSolution :
    ∃ u π v θ, IsSteadyTropicalClimateSolution u π v θ ∧
      u ≠ 0 ∧ v ≠ 0 ∧ gradient θ ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ x 1 • EuclideanSpace.single 2 1
  let π : EuclideanSpace ℝ (Fin 3) → ℝ := 0
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ ((1 / 2 : ℝ) * (x 1) ^ 2) • EuclideanSpace.single 0 1
  let θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0
  have hcoord (j : Fin 3) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x j) :=
    contDiff_piLp_apply (𝕜 := ℝ) (p := (2 : ENNReal)) (n := ∞)
  have hu_cd : ContDiff ℝ ∞ u := (hcoord 1).smul contDiff_const
  have hπ_cd : ContDiff ℝ ∞ π := contDiff_const
  have hv_cd : ContDiff ℝ ∞ v := (contDiff_const.mul ((hcoord 1).pow 2)).smul contDiff_const
  have hθ_cd : ContDiff ℝ ∞ θ := hcoord 0
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by simp)
  have hv_diff : Differentiable ℝ v := hv_cd.differentiable (by simp)
  have hgradθ : ∀ x, gradient θ x = EuclideanSpace.single 0 1 :=
    fun x ↦ (hasGradientAt_coord 0 x).gradient
  have hlap_u : ∀ x, Laplacian.laplacian u x = 0 := by
    intro x
    rw [laplacian_coord_smul_single (hcoord 1) 2 x, laplacian_coord_eq_zero 1 x, zero_smul]
  have hlap_v : ∀ x, Laplacian.laplacian v x = EuclideanSpace.single 0 1 := by
    intro x
    have hsm : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((1 / 2 : ℝ) * (y 1) ^ 2)) =
        (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1) ^ 2 := rfl
    rw [laplacian_coord_smul_single (contDiff_const.mul ((hcoord 1).pow 2)) 0 x]
    have hsq2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1) ^ 2) x :=
      ((hcoord 1).pow 2).contDiffAt.of_le (by simp)
    rw [hsm, InnerProductSpace.laplacian_smul (1 / 2 : ℝ) hsq2, laplacian_coord_sq 1 x]
    norm_num
  have hlap_θ : ∀ x, Laplacian.laplacian θ x = 0 :=
    fun x ↦ laplacian_coord_eq_zero 0 x
  have hu_comp (j : Fin 3) : (fun y : EuclideanSpace ℝ (Fin 3) ↦ u y j) =
      if j = 2 then (fun y ↦ y 1) else (fun _ ↦ 0) := by
    ext y
    fin_cases j <;> simp [u, EuclideanSpace.single]
  have hv_comp (j : Fin 3) : (fun y : EuclideanSpace ℝ (Fin 3) ↦ v y j) =
      if j = 0 then (fun y ↦ (1 / 2 : ℝ) * (y 1) ^ 2) else (fun _ ↦ 0) := by
    ext y
    fin_cases j <;> simp [v, EuclideanSpace.single]
  have hf_u (x : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) x =
        PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) 1 :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) x 1).fderiv
  have hf_v (x : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (y 1) ^ 2) x =
        (x 1) • (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) 1) := by
    have hp := HasFDerivAt.pow (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) x 1) 2
    have hmul := hp.const_mul (1 / 2 : ℝ)
    convert hmul.fderiv using 1
    ext w
    simp
    ring
  have hdiv_u : ∀ x, divVec u x = 0 := by
    intro x
    rw [divVec_eq_sum_single (hu_diff x), Fin.sum_univ_three]
    simp only [hu_comp, Fin.isValue]
    simp [hf_u x, EuclideanSpace.single]
  have hdiv_v : ∀ x, divVec v x = 0 := fun x ↦ by
    rw [divVec_eq_sum_single (hv_diff x), Fin.sum_univ_three]
    simp only [hv_comp, Fin.isValue]
    have hne1 : (1 : Fin 3) ≠ 0 := by decide
    have hne2 : (2 : Fin 3) ≠ 0 := by decide
    simp only [hne1, hne2, ite_true]
    rw [hf_v x]
    simp [EuclideanSpace.single]
  have hconv_coord {u₀ w₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : _}
      (hw₀ : DifferentiableAt ℝ w₀ x) (i : Fin 3) :
      directionalConvection u₀ w₀ x i = fderiv ℝ (fun y ↦ w₀ y i) x (u₀ x) := by
    have hcomp : fderiv ℝ (fun y ↦ w₀ y i) x =
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) i).comp (fderiv ℝ w₀ x) :=
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) (w₀ x) i).comp x hw₀.hasFDerivAt).fderiv
    simp [directionalConvection_apply, hcomp]
  have hconv_u (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hw1 : ∀ x, w x 1 = 0) (x : EuclideanSpace ℝ (Fin 3)) :
      directionalConvection w u x = 0 := by
    ext i; rw [hconv_coord (hu_diff x) i, hu_comp i]
    split_ifs
    · simp [hf_u x, hw1 x]
    · simp
  have hconv_v (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hw1 : ∀ x, w x 1 = 0) (x : EuclideanSpace ℝ (Fin 3)) :
      directionalConvection w v x = 0 := by
    ext i; rw [hconv_coord (hv_diff x) i, hv_comp i]
    split_ifs
    · rw [hf_v x]; simp [hw1 x]
    · simp
  have hu1 (x : EuclideanSpace ℝ (Fin 3)) : u x 1 = 0 := by simp [u, EuclideanSpace.single]
  have hv1 (x : EuclideanSpace ℝ (Fin 3)) : v x 1 = 0 := by simp [v, EuclideanSpace.single]
  have hconv_uu : ∀ x, directionalConvection u u x = 0 := hconv_u u hu1
  have hconv_uv : ∀ x, directionalConvection u v x = 0 := hconv_v u hu1
  have hconv_vu : ∀ x, directionalConvection v u x = 0 := hconv_u v hv1
  have hconv_vv : ∀ x, directionalConvection v v x = 0 := hconv_v v hv1
  have hdiv_vv : ∀ x, divOuterSelf v x = 0 := fun x ↦ by
    rw [divOuterSelf_eq_directionalConvection_add_divVec_smul (hv_diff x),
      hconv_vv x, hdiv_v x, zero_smul, add_zero]
  have hsol : IsSteadyTropicalClimateSolution u π v θ := by
    refine ⟨hu_cd, hπ_cd, hv_cd, hθ_cd, ?_, ?_, ?_, hdiv_u⟩
    · intro x
      have hgradπ : gradient π x = 0 := by
        change gradient (fun _ ↦ (0 : ℝ)) x = 0; simp
      rw [hlap_u x, hconv_uu x, hgradπ, hdiv_vv x]; simp
    · intro x
      rw [hlap_v x, hconv_uv x, hgradθ x, hconv_vu x]; simp
    · intro x
      rw [hlap_θ x, hgradθ x, hdiv_v x]; simp [u, EuclideanSpace.inner_single_right]
  refine ⟨u, π, v, θ, hsol, ?_, ?_, ?_⟩
  · intro hu0
    have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ↦
      f (EuclideanSpace.single 1 1) 2) hu0
    simp [u, EuclideanSpace.single] at hval
  · intro hv0
    have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ↦
      f (EuclideanSpace.single 1 1) 0) hv0
    simp [v, EuclideanSpace.single] at hval
  · intro hg0
    have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) ↦
      f 0 0) hg0
    rw [hgradθ 0] at hval
    simp [EuclideanSpace.single] at hval

/-- Negative benchmark: the identity vector field `u = id` cannot belong to any steady tropical
climate solution since `div id = 3 ≠ 0`. -/
theorem not_isSteadyTropicalClimateSolution_id
    (π : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ¬ IsSteadyTropicalClimateSolution id π v θ := by
  intro h
  have hdiv := h.2.2.2.2.2.2.2 0
  rw [divVec_eq_sum_single differentiableAt_id, Fin.sum_univ_three] at hdiv
  have heach (j : Fin 3) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (id y) j) 0
        (EuclideanSpace.single j (1 : ℝ)) = 1 := by
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j) 0
      (EuclideanSpace.single j (1 : ℝ)) = 1
    rw [(PiLp.hasFDerivAt_apply (𝕜 := ℝ) (2 : ENNReal) 0 j).fderiv]
    simp [EuclideanSpace.single]
  rw [heach 0, heach 1, heach 2] at hdiv
  norm_num at hdiv

/-! ## Annular domains and weighted annular `L^p` norms -/

/-- The annular domain `B(0, r₂) \ B(0, r₁)` in `ℝ³`. -/
def annulusSet (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball 0 r₂ \ Metric.ball 0 r₁

/-- Definition unfolding lemma for `annulusSet`. -/
theorem annulusSet_def (r₁ r₂ : ℝ) :
    annulusSet r₁ r₂ = Metric.ball 0 r₂ \ Metric.ball 0 r₁ :=
  rfl

/-- `annulusSet r₁ r₂` is Borel measurable. -/
theorem measurableSet_annulusSet (r₁ r₂ : ℝ) : MeasurableSet (annulusSet r₁ r₂) :=
  (Metric.isOpen_ball.measurableSet).diff Metric.isOpen_ball.measurableSet

/-- `annulusSet r₁ r₂` agrees almost everywhere with `B(0, r₂) \ \overline{B}(0, r₁)` since
spheres have Lebesgue measure zero. -/
theorem annulusSet_ae_eq_ball_diff_closedBall (r₁ r₂ : ℝ) :
    annulusSet r₁ r₂ =ᵐ[volume] Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ := by
  have hcb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r₁ =
      Metric.ball 0 r₁ ∪ Metric.sphere 0 r₁ := by
    rcases le_or_gt 0 r₁ with hr | hr
    · exact Metric.ball_union_sphere.symm
    · ext x
      simp only [Metric.closedBall_eq_empty.2 hr, Metric.ball_eq_empty.2 hr.le,
        Set.mem_empty_iff_false, Set.mem_union, false_or, Metric.mem_sphere, dist_zero_right,
        false_iff]
      exact (lt_of_lt_of_le hr (norm_nonneg x)).ne'
  rw [annulusSet_def, hcb]
  have hs : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r₁)ᶜ =ᵐ[volume] (Set.univ : Set _) := by
    rw [ae_eq_univ]
    simpa using Measure.addHaar_sphere (μ := volume) (0 : EuclideanSpace ℝ (Fin 3)) r₁
  filter_upwards [hs] with x hx
  have hxc : x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r₁ := by
    simpa using hx
  exact ⟨fun h ↦ ⟨h.1, fun hor ↦ Or.elim hor h.2 hxc⟩,
    fun h ↦ ⟨h.1, fun hb ↦ h.2 (Or.inl hb)⟩⟩

/-- Finite-volume bound for `annulusSet r₁ r₂`: for `0 ≤ r₂`,
`volume.real (annulusSet r₁ r₂) ≤ volume.real (ball 0 1) * r₂ ^ 3`. -/
theorem volume_real_annulusSet_le {r₁ r₂ : ℝ} (hr₂ : 0 ≤ r₂) :
    volume.real (annulusSet r₁ r₂) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * r₂ ^ 3 := by
  have hsub : annulusSet r₁ r₂ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₂ :=
    Set.sdiff_subset
  have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₂) ≠ ⊤ :=
    measure_ball_lt_top.ne
  calc
    volume.real (annulusSet r₁ r₂)
        ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r₂) :=
          measureReal_mono hsub hfin
    _ = r₂ ^ 3 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
          rw [Measure.real, Measure.addHaar_ball (μ := volume) (0 : EuclideanSpace ℝ (Fin 3)) hr₂]
          rw [ENNReal.toReal_mul, finrank_euclideanSpace_fin,
            ENNReal.toReal_ofReal (pow_nonneg hr₂ 3)]
          rfl
    _ = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) * r₂ ^ 3 := mul_comm _ _

/-- Mean value `\overline{θ}_R = ⨍ x in B(0, 2R) \ B(0, R), θ x`. -/
def thetaMean (R : ℝ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ⨍ x in annulusSet R (2 * R), θ x

/-- Definition unfolding lemma for `thetaMean`. -/
theorem thetaMean_def (R : ℝ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    thetaMean R θ = ⨍ x in annulusSet R (2 * R), θ x :=
  rfl

/-- Weighted annular `L^p` norm `X_{α, p, R} = R^{-α} ‖u‖_{L^p(B(0, 2R) \ B(0, R))}`. -/
def annularX (α p R : ℝ) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  R ^ (-α) * MeasureTheory.lpNorm u (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R)))

/-- Weighted annular `L^q` norm `Y_{β, q, R} = R^{-β} ‖v‖_{L^q(B(0, 2R) \ B(0, R))}`. -/
def annularY (β q R : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  R ^ (-β) * MeasureTheory.lpNorm v (ENNReal.ofReal q) (volume.restrict (annulusSet R (2 * R)))

/-- Weighted annular `L^r` norm `Z_{γ, r, R} = R^{-γ} ‖θ‖_{L^r(B(0, 2R) \ B(0, R))}`. -/
def annularZ (γ r R : ℝ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  R ^ (-γ) * MeasureTheory.lpNorm θ (ENNReal.ofReal r) (volume.restrict (annulusSet R (2 * R)))

/-- Weighted mean-subtracted annular `L^r` norm
`\overline{Z}_{γ, r, R} = R^{-γ} ‖θ - \overline{θ}_R‖_{L^r(B(0, 2R) \ B(0, R))}`. -/
def annularZBar (γ r R : ℝ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  R ^ (-γ) *
    MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
      (volume.restrict (annulusSet R (2 * R)))

/-- Weighted annular gradient `L^λ` norm
`Z'_{γ, λ, R} = R^{-γ} ‖∇θ‖_{L^λ(B(0, 2R) \ B(0, R))}`. -/
def annularZPrime (γ lam R : ℝ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  R ^ (-γ) *
    MeasureTheory.lpNorm (gradient θ) (ENNReal.ofReal lam) (volume.restrict (annulusSet R (2 * R)))

/-- Definition unfolding lemma for `annularX`. -/
theorem annularX_def (α p R : ℝ) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    annularX α p R u =
      R ^ (-α) * MeasureTheory.lpNorm u (ENNReal.ofReal p)
        (volume.restrict (annulusSet R (2 * R))) := rfl

/-- Definition unfolding lemma for `annularY`. -/
theorem annularY_def (β q R : ℝ) (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    annularY β q R v =
      R ^ (-β) * MeasureTheory.lpNorm v (ENNReal.ofReal q)
        (volume.restrict (annulusSet R (2 * R))) := rfl

/-- Definition unfolding lemma for `annularZ`. -/
theorem annularZ_def (γ r R : ℝ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    annularZ γ r R θ =
      R ^ (-γ) * MeasureTheory.lpNorm θ (ENNReal.ofReal r)
        (volume.restrict (annulusSet R (2 * R))) := rfl

/-- Definition unfolding lemma for `annularZBar`. -/
theorem annularZBar_def (γ r R : ℝ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    annularZBar γ r R θ =
      R ^ (-γ) *
        MeasureTheory.lpNorm (fun x ↦ θ x - thetaMean R θ) (ENNReal.ofReal r)
          (volume.restrict (annulusSet R (2 * R))) := rfl

/-- Definition unfolding lemma for `annularZPrime`. -/
theorem annularZPrime_def (γ lam R : ℝ) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    annularZPrime γ lam R θ =
      R ^ (-γ) *
        MeasureTheory.lpNorm (gradient θ) (ENNReal.ofReal lam)
          (volume.restrict (annulusSet R (2 * R))) := rfl

/-- Nonnegativity of `annularX` when `0 ≤ R`. -/
theorem annularX_nonneg {α p R : ℝ} (hR : 0 ≤ R)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : 0 ≤ annularX α p R u :=
  mul_nonneg (Real.rpow_nonneg hR _) MeasureTheory.lpNorm_nonneg

/-- Nonnegativity of `annularY` when `0 ≤ R`. -/
theorem annularY_nonneg {β q R : ℝ} (hR : 0 ≤ R)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : 0 ≤ annularY β q R v :=
  mul_nonneg (Real.rpow_nonneg hR _) MeasureTheory.lpNorm_nonneg

/-- Nonnegativity of `annularZ` when `0 ≤ R`. -/
theorem annularZ_nonneg {γ r R : ℝ} (hR : 0 ≤ R) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ annularZ γ r R θ :=
  mul_nonneg (Real.rpow_nonneg hR _) MeasureTheory.lpNorm_nonneg

/-- Nonnegativity of `annularZBar` when `0 ≤ R`. -/
theorem annularZBar_nonneg {γ r R : ℝ} (hR : 0 ≤ R) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ annularZBar γ r R θ :=
  mul_nonneg (Real.rpow_nonneg hR _) MeasureTheory.lpNorm_nonneg

/-- Nonnegativity of `annularZPrime` when `0 ≤ R`. -/
theorem annularZPrime_nonneg {γ lam R : ℝ} (hR : 0 ≤ R) (θ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ annularZPrime γ lam R θ :=
  mul_nonneg (Real.rpow_nonneg hR _) MeasureTheory.lpNorm_nonneg

/-- The weighted mean-subtracted annular norm vanishes for a constant temperature field. -/
@[simp]
theorem annularZBar_const (γ r R c : ℝ) :
    annularZBar γ r R (fun _ ↦ c) = 0 := by
  by_cases hR : R ≤ 0
  · have h2R : 2 * R ≤ 0 := by linarith
    have hemp : annulusSet R (2 * R) = ∅ := by
      rw [annulusSet_def, Metric.ball_eq_empty.2 h2R, Set.empty_sdiff]
    simp [annularZBar_def, hemp]
  · have hRpos : 0 < R := lt_of_not_ge hR
    have hvol_lt : volume (annulusSet R (2 * R)) < (⊤ : ENNReal) :=
      (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
    have hvol_ne_zero : volume (annulusSet R (2 * R)) ≠ 0 := by
      have hsub : Metric.ball (EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R)) (R / 4) ⊆
          annulusSet R (2 * R) := by
        intro x hx
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hcenter : ‖EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R)‖ = (3 / 2 : ℝ) * R := by
          rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
        have hle : ‖x‖ < 2 * R := by
          have htri : ‖x‖ ≤ ‖x - EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R)‖ +
              ‖EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R)‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub x
              (EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R)) 0
          linarith
        have hge : R ≤ ‖x‖ := by
          have htri : ‖EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R)‖ ≤
              ‖EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R) - x‖ + ‖x‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub
              (EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R)) x 0
          rw [norm_sub_rev] at htri
          linarith
        exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hle,
          by simpa [Metric.mem_ball, dist_zero_right] using hge⟩
      intro h0
      have hb0 : volume (Metric.ball (EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R))
          (R / 4)) = 0 :=
        le_antisymm ((measure_mono hsub).trans h0.le) bot_le
      have hpos : 0 < volume (Metric.ball (EuclideanSpace.single (0 : Fin 3) ((3 / 2 : ℝ) * R))
          (R / 4)) := Metric.measure_ball_pos volume _ (by positivity)
      exact hpos.ne' hb0
    have hmean : thetaMean R (fun _ ↦ c) = c := by
      rw [thetaMean_def]
      exact setAverage_const hvol_ne_zero hvol_lt.ne c
    simp [annularZBar_def, hmean, MeasureTheory.lpNorm_fun_zero]

/-- For any global `L^p` function on `ℝ³` (`1 ≤ p`), the annular `L^p` norm on `B(0, 2R) \ B(0, R)`
tends to `0` as `R → +∞`. -/
theorem tendsto_lpNorm_annulusSet_atTop {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin 3) → F} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    Filter.Tendsto
      (fun R : ℝ ↦ MeasureTheory.lpNorm f (ENNReal.ofReal p)
        (volume.restrict (annulusSet R (2 * R))))
      Filter.atTop (nhds 0) := by
  have hp_pos : 0 < p := by linarith
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  have hp_ne_top : ENNReal.ofReal p ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖f x‖ ^ p) volume := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using hf.integrable_norm_rpow hp_ne_zero hp_ne_top
  let F_int : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun R x ↦ Set.indicator (annulusSet R (2 * R)) (fun y ↦ ‖f y‖ ^ p) x
  have hF_meas : ∀ᶠ R in Filter.atTop, AEStronglyMeasurable (F_int R) volume := by
    refine Filter.Eventually.of_forall fun R ↦ ?_
    exact hint.aestronglyMeasurable.indicator (measurableSet_annulusSet R (2 * R))
  have h_bound : ∀ᶠ R in Filter.atTop, ∀ᵐ x ∂volume, ‖F_int R x‖ ≤ ‖f x‖ ^ p := by
    refine Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ annulusSet R (2 * R)
    · rw [show F_int R x = ‖f x‖ ^ p by simp [F_int, hx]]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · rw [show F_int R x = 0 by simp [F_int, hx], norm_zero]
      exact Real.rpow_nonneg (norm_nonneg _) _
  have h_lim : ∀ᵐ x ∂volume, Filter.Tendsto (fun R ↦ F_int R x) Filter.atTop (nhds 0) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ‖x‖] with R hR
    have hx_not : x ∉ annulusSet R (2 * R) := by
      intro hx
      have hmem : ‖x‖ < R := hR
      have hnot : ¬ ‖x‖ < R := by
        simpa [annulusSet_def, Metric.mem_ball, dist_zero_right] using hx.2
      exact hnot hmem
    simp [F_int, Set.indicator_of_notMem hx_not]
  have h_tendsto_int :
      Filter.Tendsto (fun R ↦ ∫ x, F_int R x ∂volume) Filter.atTop (nhds (∫ x, (0 : ℝ) ∂volume)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖f x‖ ^ p) hF_meas h_bound hint h_lim
  simp only [integral_zero] at h_tendsto_int
  have h_eq : (fun R : ℝ ↦
      MeasureTheory.lpNorm f (ENNReal.ofReal p) (volume.restrict (annulusSet R (2 * R)))) =
        fun R ↦ (∫ x, F_int R x ∂volume) ^ (p⁻¹) := by
    ext R
    have hf_meas : AEStronglyMeasurable f (volume.restrict (annulusSet R (2 * R))) :=
      hf.aestronglyMeasurable.restrict
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal hp_ne_zero hp_ne_top hf_meas]
    rw [ENNReal.toReal_ofReal hp_pos.le]
    have hs_eq : (∫ x in annulusSet R (2 * R), ‖f x‖ ^ p) = ∫ x, F_int R x ∂volume := by
      rw [MeasureTheory.integral_indicator (measurableSet_annulusSet R (2 * R))]
    rw [hs_eq]
  rw [h_eq]
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (p⁻¹)) 0 :=
    Real.continuousAt_rpow_const 0 (p⁻¹) (Or.inr (by positivity))
  have hcomp := hcont.tendsto.comp h_tendsto_int
  simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp_pos.ne')] using hcomp

end Papers.arxiv_2504_17285
