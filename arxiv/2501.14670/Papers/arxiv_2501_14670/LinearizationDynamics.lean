module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Buerger, Mark Cannon, "Safe
   adaptive NMPC using ellipsoidal tubes", arXiv:2501.14670, https://arxiv.org/abs/2501.14670.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Linearization Dynamics and Convex Polytopic Error Bounds

This module formalizes the affine parametric nonlinear dynamics, prestabilized closed-loop
dynamics, nominal trajectory rollouts, zero-order and first-order linearization error terms,
perturbation decomposition into nominal and uncertain components, and convex polytopic
bounding inclusions (via affine image preservation and a vector-valued mean-value inclusion
into polytopes) from Sections II, III, and VI of Johannes Buerger and Mark Cannon,
*Safe adaptive NMPC using ellipsoidal tubes* (`arXiv:2501.14670`).

All theorems in this file are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_14670

open scoped BigOperators Matrix

/-! ## Affine Parametric and Prestabilized Dynamics -/

/-- Nonlinear dynamics with affine parameter dependence
`f(x, u, θ) = f₀(x, u) + ∑ i, θ_i f_i(x, u)`. -/
@[expose] def affineParamDynamics {nx nu np : Type*} [Fintype np]
    (f0 : (nx → ℝ) → (nu → ℝ) → (nx → ℝ))
    (fi : np → (nx → ℝ) → (nu → ℝ) → (nx → ℝ))
    (x : nx → ℝ) (u : nu → ℝ) (θ : np → ℝ) : nx → ℝ :=
  f0 x u + ∑ i, θ i • fi i x u

/-- Unfolding identity for `affineParamDynamics`. -/
theorem affineParamDynamics_def {nx nu np : Type*} [Fintype np]
    (f0 : (nx → ℝ) → (nu → ℝ) → (nx → ℝ))
    (fi : np → (nx → ℝ) → (nu → ℝ) → (nx → ℝ))
    (x : nx → ℝ) (u : nu → ℝ) (θ : np → ℝ) :
    affineParamDynamics f0 fi x u θ = f0 x u + ∑ i, θ i • fi i x u :=
  rfl

/-- Coordinatewise evaluation of `affineParamDynamics`. -/
@[simp]
theorem affineParamDynamics_apply {nx nu np : Type*} [Fintype np]
    (f0 : (nx → ℝ) → (nu → ℝ) → (nx → ℝ))
    (fi : np → (nx → ℝ) → (nu → ℝ) → (nx → ℝ))
    (x : nx → ℝ) (u : nu → ℝ) (θ : np → ℝ) (j : nx) :
    affineParamDynamics f0 fi x u θ j = f0 x u j + ∑ i, θ i * fi i x u j := by
  simp [affineParamDynamics_def, Finset.sum_apply]

/-- Prestabilized dynamics `f_K(x, v, θ) = f(x, K x + v, θ)` under state feedback `K`. -/
@[expose] def prestabilizedDynamics {nx nu np : Type*} [Fintype nx]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (x : nx → ℝ) (v : nu → ℝ) (θ : np → ℝ) : nx → ℝ :=
  f x (K *ᵥ x + v) θ

/-- Unfolding identity for `prestabilizedDynamics`. -/
theorem prestabilizedDynamics_def {nx nu np : Type*} [Fintype nx]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (x : nx → ℝ) (v : nu → ℝ) (θ : np → ℝ) :
    prestabilizedDynamics f K x v θ = f x (K *ᵥ x + v) θ :=
  rfl

/-- Nominal trajectory `x⁰_k` generated recursively from `x0` under input sequence `v0` and
nominal parameter `θ0` via `x⁰_{k+1} = f_K(x⁰_k, v⁰_k, θ0)`. -/
@[expose] def nominalRollout {nx nu np : Type*} [Fintype nx]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (θ0 : np → ℝ) (x0 : nx → ℝ) (v0 : ℕ → nu → ℝ) :
    ℕ → nx → ℝ
  | 0 => x0
  | k + 1 => prestabilizedDynamics f K (nominalRollout f K θ0 x0 v0 k) (v0 k) θ0

/-- Initial state of `nominalRollout`. -/
@[simp]
theorem nominalRollout_zero {nx nu np : Type*} [Fintype nx]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (θ0 : np → ℝ) (x0 : nx → ℝ) (v0 : ℕ → nu → ℝ) :
    nominalRollout f K θ0 x0 v0 0 = x0 :=
  rfl

/-- Recursive step of `nominalRollout`. -/
@[simp]
theorem nominalRollout_succ {nx nu np : Type*} [Fintype nx]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (θ0 : np → ℝ) (x0 : nx → ℝ) (v0 : ℕ → nu → ℝ) (k : ℕ) :
    nominalRollout f K θ0 x0 v0 (k + 1) =
      prestabilizedDynamics f K (nominalRollout f K θ0 x0 v0 k) (v0 k) θ0 :=
  rfl

/-- Difference of affine parametric dynamics across parameter values `θ` and `θ0`. -/
theorem affineParamDynamics_sub_eq {nx nu np : Type*} [Fintype np]
    {f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ)}
    {f0 : (nx → ℝ) → (nu → ℝ) → (nx → ℝ)}
    {fi : np → (nx → ℝ) → (nu → ℝ) → (nx → ℝ)}
    (hf : f = affineParamDynamics f0 fi)
    (x : nx → ℝ) (u : nu → ℝ) (θ θ0 : np → ℝ) :
    f x u θ - f x u θ0 = ∑ i, (θ i - θ0 i) • fi i x u := by
  subst hf
  simp only [affineParamDynamics_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    sub_smul]

/-! ## Linearization Errors and Perturbation Decomposition -/

/-- Zero-order parameter estimation error `δ⁰ = f_K(x⁰, v⁰, θ) - f_K(x⁰, v⁰, θ⁰)`. -/
@[expose] def zeroOrderError {nx nu np : Type*} [Fintype nx]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (x0 : nx → ℝ) (v0 : nu → ℝ) (θ0 θ : np → ℝ) : nx → ℝ :=
  prestabilizedDynamics f K x0 v0 θ - prestabilizedDynamics f K x0 v0 θ0

/-- Unfolding identity for `zeroOrderError`. -/
theorem zeroOrderError_def {nx nu np : Type*} [Fintype nx]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (x0 : nx → ℝ) (v0 : nu → ℝ) (θ0 θ : np → ℝ) :
    zeroOrderError f K x0 v0 θ0 θ =
      prestabilizedDynamics f K x0 v0 θ - prestabilizedDynamics f K x0 v0 θ0 :=
  rfl

/-- First-order Taylor linearization error
`δ¹ = f_K(x⁰ + s, v⁰ + v, θ) - f_K(x⁰, v⁰, θ) - Φ s - B v`. -/
@[expose] def firstOrderError {nx nu np : Type*} [Fintype nx] [Fintype nu]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (θ : np → ℝ) (s : nx → ℝ) (v : nu → ℝ) : nx → ℝ :=
  prestabilizedDynamics f K (x0 + s) (v0 + v) θ - prestabilizedDynamics f K x0 v0 θ -
    Φ *ᵥ s - B *ᵥ v

/-- Unfolding identity for `firstOrderError`. -/
theorem firstOrderError_def {nx nu np : Type*} [Fintype nx] [Fintype nu]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (θ : np → ℝ) (s : nx → ℝ) (v : nu → ℝ) :
    firstOrderError f K Φ B x0 v0 θ s v =
      prestabilizedDynamics f K (x0 + s) (v0 + v) θ - prestabilizedDynamics f K x0 v0 θ -
        Φ *ᵥ s - B *ᵥ v :=
  rfl

/-- Exact Taylor-error expansion of the perturbed closed-loop dynamics around `(x0, v0, θ0)`. -/
theorem taylor_expansion_eq {nx nu np : Type*} [Fintype nx] [Fintype nu]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (θ0 θ : np → ℝ)
    (s : nx → ℝ) (v : nu → ℝ) (w : nx → ℝ) :
    prestabilizedDynamics f K (x0 + s) (v0 + v) θ + w =
      prestabilizedDynamics f K x0 v0 θ0 + zeroOrderError f K x0 v0 θ0 θ +
        Φ *ᵥ s + B *ᵥ v + firstOrderError f K Φ B x0 v0 θ s v + w := by
  rw [zeroOrderError_def, firstOrderError_def]
  abel

/-- One-step invariance of the perturbation split `s = z + e` into nominal component `z`
and uncertain tube component `e`. -/
theorem perturbation_decomp_step {nx nu np : Type*} [Fintype nx] [Fintype nu]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (θ0 θ : np → ℝ)
    (s z e s' z' e' x0' w : nx → ℝ) (v : nu → ℝ)
    (hs : s = z + e)
    (hz' : z' = Φ *ᵥ z + B *ᵥ v)
    (he' : e' = Φ *ᵥ e + w + zeroOrderError f K x0 v0 θ0 θ +
      firstOrderError f K Φ B x0 v0 θ s v)
    (hx0' : x0' = prestabilizedDynamics f K x0 v0 θ0)
    (hs' : x0' + s' = prestabilizedDynamics f K (x0 + s) (v0 + v) θ + w) :
    z' + e' = s' := by
  have hstep : x0' + s' = x0' + (z' + e') := by
    rw [hs', taylor_expansion_eq f K Φ B x0 v0 θ0 θ s v w, ← hx0', hz', he', hs,
      Matrix.mulVec_add]
    abel
  exact (add_left_cancel hstep).symm

/-! ## Polytopic Error Bounds and Convex Mean-Value Inclusions -/

private noncomputable def parameterErrorLinearMap {nx nu np : Type*} [Fintype np]
    (fi : np → (nx → ℝ) → (nu → ℝ) → (nx → ℝ))
    (x0 : nx → ℝ) (u0 : nu → ℝ) : (np → ℝ) →ₗ[ℝ] (nx → ℝ) where
  toFun η := ∑ i, η i • fi i x0 u0
  map_add' η₁ η₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c η := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- Zero-order error `δ⁰` lies in the convex hull of vertex zero-order errors whenever `θ`
lies in the convex hull of parameter vertices `θVerts`. -/
theorem zeroOrderError_mem_convexHull {nx nu np ι : Type*} [Fintype nx] [Fintype np]
    {f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ)}
    {f0 : (nx → ℝ) → (nu → ℝ) → (nx → ℝ)}
    {fi : np → (nx → ℝ) → (nu → ℝ) → (nx → ℝ)}
    (hf : f = affineParamDynamics f0 fi)
    (K : Matrix nu nx ℝ) (x0 : nx → ℝ) (v0 : nu → ℝ) (θ0 θ : np → ℝ)
    (θVerts : ι → np → ℝ)
    (hθ : θ ∈ convexHull ℝ (Set.range θVerts)) :
    zeroOrderError f K x0 v0 θ0 θ ∈
      convexHull ℝ (Set.range fun q ↦ zeroOrderError f K x0 v0 θ0 (θVerts q)) := by
  let L : (np → ℝ) →ₗ[ℝ] (nx → ℝ) := parameterErrorLinearMap fi x0 (K *ᵥ x0 + v0)
  let φ : (np → ℝ) →ᵃ[ℝ] (nx → ℝ) := L.toAffineMap + AffineMap.const ℝ (np → ℝ) (-L θ0)
  have hφ_eq : ∀ η : np → ℝ, φ η = zeroOrderError f K x0 v0 θ0 η := by
    intro η
    rw [zeroOrderError_def, prestabilizedDynamics_def, prestabilizedDynamics_def,
      affineParamDynamics_sub_eq hf]
    change L η + -L θ0 = ∑ i, (η i - θ0 i) • fi i x0 (K *ᵥ x0 + v0)
    simp only [L, parameterErrorLinearMap, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg,
      add_smul, Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib]
  have hmem : φ θ ∈ φ '' convexHull ℝ (Set.range θVerts) := ⟨θ, hθ, rfl⟩
  rw [AffineMap.image_convexHull, ← Set.range_comp] at hmem
  have hrange : (φ ∘ θVerts) = fun q ↦ zeroOrderError f K x0 v0 θ0 (θVerts q) :=
    funext fun q ↦ hφ_eq (θVerts q)
  rw [hφ_eq θ, hrange] at hmem
  exact hmem

/-- Vector-valued segment mean-value inclusion into a polytope: if `g` has Fréchet derivative
`D t` along `x + t • s` for `t ∈ [0, 1]` and each `D t` lies in the convex hull of finitely
many continuous linear operators `L j`, then `g (x + s) - g x` lies in the convex hull of
the images `L j s`. -/
theorem segment_sub_mem_polytope_of_hasFDerivAt
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
    {g : E → F} {D : ℝ → E →L[ℝ] F} {x s : E} {L : ι → E →L[ℝ] F}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt g (D t) (x + t • s))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, D t ∈ convexHull ℝ (Set.range L)) :
    g (x + s) - g x ∈ convexHull ℝ (Set.range fun j ↦ L j s) := by
  let K : Set F := convexHull ℝ (Set.range fun j ↦ L j s)
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hK_comp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range _)
  have hK_closed : IsClosed K := hK_comp.isClosed
  by_contra hy
  obtain ⟨φ, u, hφK, hφy⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hy
  let γ : ℝ → E := fun t ↦ x + t • s
  let h : ℝ → ℝ := fun t ↦ φ (g (γ t))
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (φ (D t s)) t := by
    intro t ht
    have hγ : HasDerivAt γ s t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const s).const_add x
    have hgγ : HasFDerivAt (fun z ↦ φ (g z)) (φ.comp (D t)) (γ t) :=
      φ.hasFDerivAt.comp (γ t) (hdiff t ht)
    simpa [h, Function.comp_def] using hgγ.comp_hasDerivAt t hγ
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h (fun t ↦ φ (D t s)) zero_lt_one
    hh_cont (fun t ht ↦ hh_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc_icc : c ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hc_mem
  have hDc_mem : D c s ∈ K := by
    let ev : (E →L[ℝ] F) →ₗ[ℝ] F := ContinuousLinearMap.apply ℝ F s
    have h1 : ev (D c) ∈ ev '' convexHull ℝ (Set.range L) := ⟨D c, hderiv c hc_icc, rfl⟩
    rw [LinearMap.image_convexHull, ← Set.range_comp] at h1
    exact h1
  have hlt : φ (D c s) < u := hφK (D c s) hDc_mem
  have hslope : φ (D c s) = φ (g (x + s) - g x) := by
    have h1 : h 1 = φ (g (x + s)) := by simp [h, γ]
    have h0 : h 0 = φ (g x) := by simp [h, γ]
    rw [hc_eq, h1, h0, sub_zero, div_one, map_sub]
  linarith

/-- Fréchet-derivative (`fderiv`) variant of `segment_sub_mem_polytope_of_hasFDerivAt`. -/
theorem segment_sub_mem_polytope_of_hasFDeriv
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
    {g : E → F} {x s : E} {L : ι → E →L[ℝ] F}
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g (x + t • s))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderiv ℝ g (x + t • s) ∈ convexHull ℝ (Set.range L)) :
    g (x + s) - g x ∈ convexHull ℝ (Set.range fun j ↦ L j s) :=
  segment_sub_mem_polytope_of_hasFDerivAt
    (fun t ht ↦ (hdiff t ht).hasFDerivAt) hderiv

/-- Block continuous linear operator `(dx, du) ↦ A *ᵥ dx + B *ᵥ du` representing `[A  B]`. -/
@[expose] noncomputable def blockMulVecCLM {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) :
    (nx → ℝ) × (nu → ℝ) →L[ℝ] (nx → ℝ) :=
  A.mulVecLin.toContinuousLinearMap.coprod B.mulVecLin.toContinuousLinearMap

/-- Unfolding identity for `blockMulVecCLM`. -/
theorem blockMulVecCLM_def {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) :
    blockMulVecCLM A B =
      A.mulVecLin.toContinuousLinearMap.coprod B.mulVecLin.toContinuousLinearMap :=
  rfl

/-- Application of `blockMulVecCLM` to a state-input pair `(dx, du)`. -/
@[simp]
theorem blockMulVecCLM_apply {nx nu : Type*} [Fintype nx] [Fintype nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (p : (nx → ℝ) × (nu → ℝ)) :
    blockMulVecCLM A B p = A *ᵥ p.1 + B *ᵥ p.2 :=
  rfl

private noncomputable def blockMulVecLinearMap {nx nu : Type*} [Fintype nx] [Fintype nu] :
    (Matrix nx nx ℝ × Matrix nx nu ℝ) →ₗ[ℝ] ((nx → ℝ) × (nu → ℝ) →L[ℝ] (nx → ℝ)) where
  toFun p := blockMulVecCLM p.1 p.2
  map_add' p q := by
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    simp [Matrix.add_mulVec]
    abel
  map_smul' c p := by
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    simp [Matrix.smul_mulVec]

/-- Polytopic bound on the first-order Taylor error `δ¹`: if the Jacobian of
`(ds, dv) ↦ f_K(x0 + ds, v0 + dv, θ)` along the segment from `(0, 0)` to `(s, v)` lies in
`(Φ, B) + co{(C j, D j)}`, then `δ¹ ∈ co{C j s + D j v}`. -/
theorem firstOrderError_mem_convexHull
    {nx nu np ι : Type*} [Fintype nx] [Fintype nu] [Finite ι]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (K : Matrix nu nx ℝ) (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (x0 : nx → ℝ) (v0 : nu → ℝ) (θ : np → ℝ) (s : nx → ℝ) (v : nu → ℝ)
    (C : ι → Matrix nx nx ℝ) (D : ι → Matrix nx nu ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (CM : Matrix nx nx ℝ) (DM : Matrix nx nu ℝ),
      HasFDerivAt
        (fun p : (nx → ℝ) × (nu → ℝ) ↦ prestabilizedDynamics f K (x0 + p.1) (v0 + p.2) θ)
        (blockMulVecCLM (Φ + CM) (B + DM)) (t • s, t • v) ∧
      (CM, DM) ∈ convexHull ℝ (Set.range fun j ↦ (C j, D j))) :
    firstOrderError f K Φ B x0 v0 θ s v ∈
      convexHull ℝ (Set.range fun j ↦ C j *ᵥ s + D j *ᵥ v) := by
  classical
  let g : (nx → ℝ) × (nu → ℝ) → (nx → ℝ) :=
    fun p ↦ prestabilizedDynamics f K (x0 + p.1) (v0 + p.2) θ
  let CM : ℝ → Matrix nx nx ℝ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hderiv t ht).choose else 0
  let DM : ℝ → Matrix nx nu ℝ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hderiv t ht).choose_spec.choose else 0
  have hCM : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), CM t = (hderiv t ht).choose := by
    intro t ht
    dsimp only [CM]
    split_ifs
    rfl
  have hDM : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), DM t = (hderiv t ht).choose_spec.choose := by
    intro t ht
    dsimp only [DM]
    split_ifs
    rfl
  let Ψ : (Matrix nx nx ℝ × Matrix nx nu ℝ) →ᵃ[ℝ]
      ((nx → ℝ) × (nu → ℝ) →L[ℝ] (nx → ℝ)) :=
    blockMulVecLinearMap.toAffineMap +
      AffineMap.const ℝ (Matrix nx nx ℝ × Matrix nx nu ℝ) (blockMulVecCLM Φ B)
  have hΨ_eq : ∀ (A : Matrix nx nx ℝ) (M : Matrix nx nu ℝ),
      Ψ (A, M) = blockMulVecCLM (Φ + A) (B + M) := by
    intro A M
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    simp [Ψ, blockMulVecLinearMap, Matrix.add_mulVec]
    abel
  have hsub : g ((0, 0) + (s, v)) - g (0, 0) ∈
      convexHull ℝ (Set.range fun j ↦ blockMulVecCLM (Φ + C j) (B + D j) (s, v)) := by
    refine segment_sub_mem_polytope_of_hasFDerivAt
      (D := fun t ↦ blockMulVecCLM (Φ + CM t) (B + DM t))
      (L := fun j ↦ blockMulVecCLM (Φ + C j) (B + D j)) ?_ ?_
    · intro t ht
      have hpt : ((0 : nx → ℝ), (0 : nu → ℝ)) + t • (s, v) = (t • s, t • v) :=
        Prod.ext (zero_add _) (zero_add _)
      rw [hCM t ht, hDM t ht, hpt]
      exact (hderiv t ht).choose_spec.choose_spec.1
    · intro t ht
      have hmem0 : (CM t, DM t) ∈ convexHull ℝ (Set.range fun j ↦ (C j, D j)) := by
        rw [hCM t ht, hDM t ht]
        exact (hderiv t ht).choose_spec.choose_spec.2
      have hmem1 : Ψ (CM t, DM t) ∈ Ψ '' convexHull ℝ (Set.range fun j ↦ (C j, D j)) :=
        ⟨(CM t, DM t), hmem0, rfl⟩
      rw [AffineMap.image_convexHull, ← Set.range_comp] at hmem1
      have hrange : (Ψ ∘ fun j ↦ (C j, D j)) =
          fun j ↦ blockMulVecCLM (Φ + C j) (B + D j) :=
        funext fun j ↦ hΨ_eq (C j) (D j)
      rw [hΨ_eq (CM t) (DM t), hrange] at hmem1
      exact hmem1
  let tr : (nx → ℝ) →ᵃ[ℝ] (nx → ℝ) :=
    (LinearMap.id : (nx → ℝ) →ₗ[ℝ] (nx → ℝ)).toAffineMap +
      AffineMap.const ℝ (nx → ℝ) (-(Φ *ᵥ s + B *ᵥ v))
  have htr_mem : tr (g ((0, 0) + (s, v)) - g (0, 0)) ∈
      tr '' convexHull ℝ (Set.range fun j ↦ blockMulVecCLM (Φ + C j) (B + D j) (s, v)) :=
    ⟨g ((0, 0) + (s, v)) - g (0, 0), hsub, rfl⟩
  rw [AffineMap.image_convexHull, ← Set.range_comp] at htr_mem
  have hleft : tr (g ((0, 0) + (s, v)) - g (0, 0)) =
      firstOrderError f K Φ B x0 v0 θ s v := by
    have h00 : ((0 : nx → ℝ), (0 : nu → ℝ)) + (s, v) = (s, v) :=
      Prod.ext (zero_add s) (zero_add v)
    rw [h00]
    simp only [tr, g, firstOrderError_def, add_zero, FunLike.coe_add,
      LinearMap.coe_toAffineMap, LinearMap.id_coe, id_eq, AffineMap.const_apply, Pi.add_apply]
    abel
  have hright : (tr ∘ fun j ↦ blockMulVecCLM (Φ + C j) (B + D j) (s, v)) =
      fun j ↦ C j *ᵥ s + D j *ᵥ v := by
    funext j
    simp only [Function.comp_apply, tr, blockMulVecCLM_apply, FunLike.coe_add,
      LinearMap.coe_toAffineMap, LinearMap.id_coe, id_eq, AffineMap.const_apply, Pi.add_apply,
      Matrix.add_mulVec]
    abel
  rw [hleft, hright] at htr_mem
  exact htr_mem

/-- Linear difference inclusion (LDI) bound: if `f 0 0 θ = 0` and the Jacobian
`[∇_x f, ∇_u f]` along the segment from `(0, 0)` to `(x, u)` lies in
`co{[Â^(j), B̂^(j)]}`, then `f(x, u, θ) ∈ co{Â^(j) x + B̂^(j) u}`. -/
theorem dynamics_mem_convexHull_ldi
    {nx nu np ι : Type*} [Fintype nx] [Fintype nu] [Finite ι]
    (f : (nx → ℝ) → (nu → ℝ) → (np → ℝ) → (nx → ℝ))
    (θ : np → ℝ) (x : nx → ℝ) (u : nu → ℝ)
    (Ahat : ι → Matrix nx nx ℝ) (Bhat : ι → Matrix nx nu ℝ)
    (hzero : f 0 0 θ = 0)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (AM : Matrix nx nx ℝ) (BM : Matrix nx nu ℝ),
      HasFDerivAt (fun p : (nx → ℝ) × (nu → ℝ) ↦ f p.1 p.2 θ)
        (blockMulVecCLM AM BM) (t • x, t • u) ∧
      (AM, BM) ∈ convexHull ℝ (Set.range fun j ↦ (Ahat j, Bhat j))) :
    f x u θ ∈ convexHull ℝ (Set.range fun j ↦ Ahat j *ᵥ x + Bhat j *ᵥ u) := by
  classical
  let g : (nx → ℝ) × (nu → ℝ) → (nx → ℝ) := fun p ↦ f p.1 p.2 θ
  let AM : ℝ → Matrix nx nx ℝ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hderiv t ht).choose else 0
  let BM : ℝ → Matrix nx nu ℝ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hderiv t ht).choose_spec.choose else 0
  have hAM : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), AM t = (hderiv t ht).choose := by
    intro t ht
    dsimp only [AM]
    split_ifs
    rfl
  have hBM : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), BM t = (hderiv t ht).choose_spec.choose := by
    intro t ht
    dsimp only [BM]
    split_ifs
    rfl
  have hsub : g ((0, 0) + (x, u)) - g (0, 0) ∈
      convexHull ℝ (Set.range fun j ↦ blockMulVecCLM (Ahat j) (Bhat j) (x, u)) := by
    refine segment_sub_mem_polytope_of_hasFDerivAt
      (D := fun t ↦ blockMulVecCLM (AM t) (BM t))
      (L := fun j ↦ blockMulVecCLM (Ahat j) (Bhat j)) ?_ ?_
    · intro t ht
      have hpt : ((0 : nx → ℝ), (0 : nu → ℝ)) + t • (x, u) = (t • x, t • u) :=
        Prod.ext (zero_add _) (zero_add _)
      rw [hAM t ht, hBM t ht, hpt]
      exact (hderiv t ht).choose_spec.choose_spec.1
    · intro t ht
      have hmem0 : (AM t, BM t) ∈ convexHull ℝ (Set.range fun j ↦ (Ahat j, Bhat j)) := by
        rw [hAM t ht, hBM t ht]
        exact (hderiv t ht).choose_spec.choose_spec.2
      have hmem1 : blockMulVecLinearMap (AM t, BM t) ∈
          blockMulVecLinearMap '' convexHull ℝ (Set.range fun j ↦ (Ahat j, Bhat j)) :=
        ⟨(AM t, BM t), hmem0, rfl⟩
      rw [LinearMap.image_convexHull, ← Set.range_comp] at hmem1
      exact hmem1
  have hleft : g ((0, 0) + (x, u)) - g (0, 0) = f x u θ := by
    simp [g, hzero]
  rw [hleft] at hsub
  simpa [blockMulVecCLM_apply] using hsub

end Papers.arxiv_2501_14670

end
