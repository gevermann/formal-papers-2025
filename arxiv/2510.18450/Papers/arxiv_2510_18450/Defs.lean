module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Core Definitions for the Momentum Light Ray Transform

This module defines the ambient spacetime `EuclideanSpace ℝ (Fin (n + 1))`, the symmetric
`m`-tensor space `SymmetricTensorSpace E m` inside `E [×m]→L[ℝ] ℂ`, the Minkowski metric tensor
`minkowskiTensor`, symmetric product `symProd` ($i_v$), metric contraction `contractPair` ($j_v$),
light-ray directions `lightDir`, the Momentum Light Ray Transform `mlrt` ($L^{m,k}$) and its
spherical restriction `mlrtSphere` ($\tilde{L}^{m,k}$), the spherical neighborhood `sphereBall`,
the spacelike hyperplane-cone `spacelikeSliceCone` ($H_n$), and the hyperplane Fourier transform
`hyperplaneFourier`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace

section Geometry

/-- Spacetime dimension `1 + n` encoded as `EuclideanSpace ℝ (Fin (n + 1))`, where index `0` is
the time coordinate `t = x₀` and `Fin.succ i` are the spatial coordinates `x₁, ..., xₙ`. -/
abbrev Spacetime (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- Spatial space `ℝ^n` encoded as `EuclideanSpace ℝ (Fin n)`. -/
abbrev SpaceVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Spatial projection $(t, x) \mapsto x$ from `Spacetime n` to `SpaceVec n`. -/
def spatialPart {n : ℕ} (ζ : Spacetime n) : SpaceVec n :=
  WithLp.toLp 2 (fun i : Fin n ↦ ζ (Fin.succ i))

/-- Function-level unfolding of `spatialPart`. -/
lemma spatialPart_def {n : ℕ} :
    (spatialPart (n := n)) = fun ζ ↦ WithLp.toLp 2 (fun i : Fin n ↦ ζ (Fin.succ i)) := by rfl

@[simp]
theorem spatialPart_apply {n : ℕ} (ζ : Spacetime n) (i : Fin n) :
    spatialPart ζ i = ζ (Fin.succ i) := by rfl

/-- Construct a spacetime vector `(c, ω)` from temporal component `c : ℝ` and spatial vector
`ω : SpaceVec n`. -/
def lightDir {n : ℕ} (c : ℝ) (ω : SpaceVec n) : Spacetime n :=
  WithLp.toLp 2 (Fin.cons c ω.ofLp)

/-- Function-level unfolding of `lightDir`. -/
lemma lightDir_def {n : ℕ} (c : ℝ) :
    lightDir (n := n) c = fun ω ↦ WithLp.toLp 2 (Fin.cons c ω.ofLp) := by rfl

@[simp]
theorem lightDir_apply_zero {n : ℕ} (c : ℝ) (ω : SpaceVec n) :
    lightDir c ω 0 = c := by rfl

@[simp]
theorem lightDir_apply_succ {n : ℕ} (c : ℝ) (ω : SpaceVec n) (i : Fin n) :
    lightDir c ω (Fin.succ i) = ω i := by rfl

@[simp]
theorem spatialPart_lightDir {n : ℕ} (c : ℝ) (ω : SpaceVec n) :
    spatialPart (lightDir c ω) = ω := by
  ext i; rfl

theorem norm_sq_spacetime {n : ℕ} (ζ : Spacetime n) :
    ‖ζ‖ ^ 2 = (ζ 0) ^ 2 + ‖spatialPart ζ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sq_lightDir {n : ℕ} (c : ℝ) (ω : SpaceVec n) :
    ‖lightDir c ω‖ ^ 2 = c ^ 2 + ‖ω‖ ^ 2 := by
  rw [norm_sq_spacetime, lightDir_apply_zero, spatialPart_lightDir]

theorem norm_lightDir_of_mem_sphere {n : ℕ} (c : ℝ) {ω : SpaceVec n}
    (hω : ω ∈ Metric.sphere (0 : SpaceVec n) 1) :
    ‖lightDir c ω‖ = Real.sqrt (c ^ 2 + 1) := by
  have hω1 : ‖ω‖ = 1 := by simpa using hω
  have hsq : ‖lightDir c ω‖ ^ 2 = c ^ 2 + 1 := by
    rw [norm_sq_lightDir, hω1, one_pow]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

theorem lightDir_ne_zero {n : ℕ} {c : ℝ} (hc : 0 < c) (ω : SpaceVec n) :
    lightDir c ω ≠ 0 := by
  intro h
  have h0 : lightDir c ω 0 = 0 := by rw [h]; rfl
  simp [hc.ne'] at h0

theorem inner_lightDir {n : ℕ} (c : ℝ) (ω : SpaceVec n) (ζ : Spacetime n) :
    ⟪lightDir c ω, ζ⟫_ℝ = c * ζ 0 + ∑ i : Fin n, ω i * ζ (Fin.succ i) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_lightDir_eq_spatial {n : ℕ} (c : ℝ) (ω : SpaceVec n) (ζ : Spacetime n) :
    ⟪lightDir c ω, ζ⟫_ℝ = c * ζ 0 + ⟪ω, spatialPart ζ⟫_ℝ := by
  rw [inner_lightDir, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Open neighborhood
$B_n(\omega_0, \delta) = \{\omega \in \mathbb{S}^{n-1} : |\omega - \omega_0| < \delta\}$. -/
def sphereBall {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) : Set (SpaceVec n) :=
  { ω ∈ Metric.sphere (0 : SpaceVec n) 1 | ‖ω - ω₀‖ < δ }

/-- Function-level unfolding of `sphereBall`. -/
lemma sphereBall_def {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) :
    sphereBall ω₀ δ = { ω ∈ Metric.sphere (0 : SpaceVec n) 1 | ‖ω - ω₀‖ < δ } := by rfl

@[simp]
theorem mem_sphereBall_iff {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) (ω : SpaceVec n) :
    ω ∈ sphereBall ω₀ δ ↔ ‖ω‖ = 1 ∧ ‖ω - ω₀‖ < δ := by
  simp [sphereBall]

/-- The open spacelike reconstruction set
$H_n := \{\zeta = (\zeta_0, \zeta') \in \mathbb{R}^{1+n} : |\zeta_0| < |\zeta'|,
\ \zeta \perp (1, \omega)\ \text{for some } \omega \in B_n(\omega_0, \delta)\}$. -/
def spacelikeSliceCone {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) : Set (Spacetime n) :=
  { ζ | |ζ 0| < ‖spatialPart ζ‖ ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ζ, lightDir 1 ω⟫_ℝ = 0 }

/-- Function-level unfolding of `spacelikeSliceCone`. -/
lemma spacelikeSliceCone_def {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) :
    spacelikeSliceCone ω₀ δ =
      { ζ | |ζ 0| < ‖spatialPart ζ‖ ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ζ, lightDir 1 ω⟫_ℝ = 0 } := by rfl

@[simp]
theorem mem_spacelikeSliceCone_iff {n : ℕ} (ω₀ : SpaceVec n) (δ : ℝ) (ζ : Spacetime n) :
    ζ ∈ spacelikeSliceCone ω₀ δ ↔
      |ζ 0| < ‖spatialPart ζ‖ ∧ ∃ ω ∈ sphereBall ω₀ δ, ⟪ζ, lightDir 1 ω⟫_ℝ = 0 := by rfl

theorem spacetime_eq_lightDir {n : ℕ} (ζ : Spacetime n) :
    ζ = lightDir (ζ 0) (spatialPart ζ) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

/-- `spatialPart` as a continuous linear map `Spacetime n →L[ℝ] SpaceVec n`. -/
def spatialPartCLM (n : ℕ) : Spacetime n →L[ℝ] SpaceVec n where
  toFun := spatialPart
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact (PiLp.continuous_apply 2 _ (Fin.succ i)).comp continuous_id

@[simp]
theorem spatialPartCLM_apply {n : ℕ} (ζ : Spacetime n) :
    spatialPartCLM n ζ = spatialPart ζ := by rfl

theorem contDiff_spatialPart {n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (spatialPart (n := n)) :=
  (spatialPartCLM n).contDiff

/-- Spatial embedding `ω ↦ (0, ω)` as a continuous linear map `SpaceVec n →L[ℝ] Spacetime n`. -/
def lightDirLinearCLM (n : ℕ) : SpaceVec n →L[ℝ] Spacetime n where
  toFun := lightDir 0
  map_add' x y := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' r x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.cases ?_ ?_ i
    · simpa using continuous_const
    · intro j
      exact (PiLp.continuous_apply 2 _ j).comp continuous_id

@[simp]
theorem lightDirLinearCLM_apply {n : ℕ} (ω : SpaceVec n) :
    lightDirLinearCLM n ω = lightDir 0 ω := by rfl

theorem lightDir_eq_const_add {n : ℕ} (c : ℝ) (ω : SpaceVec n) :
    lightDir c ω = lightDir c 0 + lightDirLinearCLM n ω := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

theorem contDiff_lightDir {n : ℕ} (c : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (lightDir (n := n) c) := by
  have hfun : (lightDir (n := n) c) = fun ω ↦ lightDir c 0 + lightDirLinearCLM n ω :=
    funext (lightDir_eq_const_add c)
  rw [hfun]
  exact ContDiff.add contDiff_const (lightDirLinearCLM n).contDiff

end Geometry

section SymmetricTensors

/-- The complex vector space $S^m$ of complex-valued symmetric $m$-multilinear forms on a real
normed space `E`. -/
def SymmetricTensorSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :
    Submodule ℂ (E [×m]→L[ℝ] ℂ) where
  carrier := { T | ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), T (v ∘ σ) = T v }
  add_mem' {a b} ha hb σ v := by simp [ha σ v, hb σ v]
  zero_mem' σ v := rfl
  smul_mem' c {a} ha σ v := by simp [ha σ v]

@[simp]
theorem mem_symmetricTensorSpace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {T : E [×m]→L[ℝ] ℂ} :
    T ∈ SymmetricTensorSpace E m ↔
      ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E), T (v ∘ σ) = T v := by rfl

/-- Standard basis evaluation component $T_{i_1 \dots i_m} = T(e_{i_1}, \dots, e_{i_m})$
on `EuclideanSpace ℝ (Fin d)`. -/
def tensorComp {d m : ℕ} (T : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) (idx : Fin m → Fin d) :
    ℂ :=
  T (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))

/-- Function-level unfolding of `tensorComp`. -/
lemma tensorComp_def {d m : ℕ} (T : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorComp T = fun idx ↦ T (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) := by rfl

@[simp]
theorem tensorComp_apply {d m : ℕ} (T : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ)
    (idx : Fin m → Fin d) :
    tensorComp T idx = T (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) := by rfl

/-- Contraction of the last slot of an `(m + 1)`-tensor with a vector `w`, giving the tensor slice
$(f^{(m+1)})_p$ when `w = e_p`. -/
def contractLast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (T : E [×(m + 1)]→L[ℝ] ℂ) (w : E) : E [×m]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.curryMid (Fin.last m) T w

/-- Function-level unfolding of `contractLast`. -/
lemma contractLast_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (T : E [×(m + 1)]→L[ℝ] ℂ) (w : E) :
    contractLast T w = ContinuousMultilinearMap.curryMid (Fin.last m) T w := by rfl

@[simp]
theorem contractLast_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (T : E [×(m + 1)]→L[ℝ] ℂ) (w : E) (v : Fin m → E) :
    contractLast T w v = T (Fin.snoc v w) := by
  simp [contractLast, ContinuousMultilinearMap.curryMid_apply, Fin.insertNth_last']

/-- The $p$-th slice $(f^{(m)})_p$ of an `(m + 1)`-tensor on `EuclideanSpace ℝ (Fin d)`. -/
def tensorSlice {d m : ℕ} (T : (EuclideanSpace ℝ (Fin d)) [×(m + 1)]→L[ℝ] ℂ) (p : Fin d) :
    (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ :=
  contractLast T (EuclideanSpace.single p (1 : ℝ))

/-- Function-level unfolding of `tensorSlice`. -/
lemma tensorSlice_def {d m : ℕ} (T : (EuclideanSpace ℝ (Fin d)) [×(m + 1)]→L[ℝ] ℂ) (p : Fin d) :
    tensorSlice T p = contractLast T (EuclideanSpace.single p (1 : ℝ)) := by rfl

@[simp]
theorem tensorSlice_apply {d m : ℕ} (T : (EuclideanSpace ℝ (Fin d)) [×(m + 1)]→L[ℝ] ℂ)
    (p : Fin d) (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    tensorSlice T p v = T (Fin.snoc v (EuclideanSpace.single p (1 : ℝ))) :=
  contractLast_apply T (EuclideanSpace.single p (1 : ℝ)) v

/-- Helper constructing a `ContinuousMultilinearMap` of rank 2 from a continuous bilinear form. -/
private noncomputable def mkBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℂ) : E [×2]→L[ℝ] ℂ :=
  (TauCeti.continuousMultilinearCurryFin2 ℝ E ℂ).symm B

private lemma mkBilin_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℂ) (v : Fin 2 → E) :
    mkBilin B v = B (v 0) (v 1) :=
  TauCeti.continuousMultilinearCurryFin2_symm_apply ℝ E ℂ B v

/-- The Minkowski metric tensor $g_c = \mathrm{diag}(-c^2, 1, \dots, 1)$ on `Spacetime n`. -/
noncomputable def minkowskiTensor (n : ℕ) (c : ℝ) : (Spacetime n) [×2]→L[ℝ] ℂ :=
  let φ : Spacetime n →L[ℝ] Spacetime n →L[ℝ] ℂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            -((c : ℂ) ^ 2) * (u 0 : ℂ) * (v 0 : ℂ) +
              ∑ i : Fin n, (u (Fin.succ i) : ℂ) * (v (Fin.succ i) : ℂ)
          map_add' := fun v w ↦ by
            simp only [PiLp.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
            ring
          map_smul' := fun r v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
              Complex.real_smul]
            simp only [mul_left_comm, mul_assoc, ← Finset.mul_sum]
            ring
          cont := by fun_prop }
      map_add' := fun u w ↦ by
        ext v
        simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.add_apply, Complex.ofReal_add, add_apply]
        simp only [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_apply,
          Complex.real_smul, RingHom.id_apply]
        simp only [mul_assoc, mul_left_comm, ← Finset.mul_sum]
        ring
      cont := by
        apply continuous_clm_apply.mpr
        intro v
        dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        fun_prop }
  mkBilin φ

@[simp]
theorem minkowskiTensor_apply {n : ℕ} (c : ℝ) (v : Fin 2 → Spacetime n) :
    minkowskiTensor n c v =
      -((c : ℂ) ^ 2) * (v 0 0 : ℂ) * (v 1 0 : ℂ) +
        ∑ i : Fin n, (v 0 (Fin.succ i) : ℂ) * (v 1 (Fin.succ i) : ℂ) := by
  rw [minkowskiTensor, mkBilin_apply]
  rfl

/-- Function-level unfolding of `minkowskiTensor`. -/
lemma minkowskiTensor_def (n : ℕ) (c : ℝ) :
    (minkowskiTensor n c : (Fin 2 → Spacetime n) → ℂ) = fun v ↦
      -((c : ℂ) ^ 2) * (v 0 0 : ℂ) * (v 1 0 : ℂ) +
        ∑ i : Fin n, (v 0 (Fin.succ i) : ℂ) * (v 1 (Fin.succ i) : ℂ) :=
  funext (minkowskiTensor_apply c)

/-- The Euclidean delta tensor $\delta_{ij}$ on `SpaceVec n`. -/
noncomputable def euclideanDelta (n : ℕ) : (SpaceVec n) [×2]→L[ℝ] ℂ :=
  let φ : SpaceVec n →L[ℝ] SpaceVec n →L[ℝ] ℂ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∑ i : Fin n, (u i : ℂ) * (v i : ℂ)
          map_add' := fun v w ↦ by
            simp [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            simp [PiLp.smul_apply, Complex.real_smul, mul_left_comm, ← Finset.mul_sum]
          cont := by fun_prop }
      map_add' := fun u w ↦ by
        ext v
        simp [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        ext v
        simp [PiLp.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum]
      cont := by
        apply continuous_clm_apply.mpr
        intro v
        dsimp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        fun_prop }
  mkBilin φ

@[simp]
theorem euclideanDelta_apply {n : ℕ} (v : Fin 2 → SpaceVec n) :
    euclideanDelta n v = ∑ i : Fin n, (v 0 i : ℂ) * (v 1 i : ℂ) := by
  rw [euclideanDelta, mkBilin_apply]
  rfl

/-- Function-level unfolding of `euclideanDelta`. -/
lemma euclideanDelta_def (n : ℕ) :
    (euclideanDelta n : (Fin 2 → SpaceVec n) → ℂ) = fun v ↦
      ∑ i : Fin n, (v 0 i : ℂ) * (v 1 i : ℂ) :=
  funext (euclideanDelta_apply)

/-- Single permutation summand in `symProd`. -/
private noncomputable def symProdPerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : E [×2]→L[ℝ] ℂ) (u : E [×m]→L[ℝ] ℂ) (π : Equiv.Perm (Fin (m + 2))) :
    E [×(m + 2)]→L[ℝ] ℂ where
  toFun x := u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j)))
  map_update_add' x i y z := by
    classical
    set k := π⁻¹ i
    have hπ : π k = i := Equiv.apply_symm_apply π i
    have hk_split : (∃ j : Fin m, Fin.castAdd 2 j = k) ∨
        (∃ j : Fin 2, Fin.natAdd m j = k) := by
      by_cases hlt : k.1 < m
      · exact Or.inl ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
      · have hle : m ≤ k.1 := Nat.le_of_not_lt hlt
        exact Or.inr ⟨⟨k.1 - m, by omega⟩, Fin.ext (by simp; omega)⟩
    rcases hk_split with ⟨j₀, hj₀⟩ | ⟨j₀, hj₀⟩
    · have hleft : ∀ w, (fun j ↦ Function.update x i w (π (Fin.castAdd 2 j))) =
          Function.update (fun j ↦ x (π (Fin.castAdd 2 j))) j₀ w := by
        intro w; ext j
        by_cases hj : j = j₀
        · subst hj; simp [hπ, hj₀]
        · have hne : π (Fin.castAdd 2 j) ≠ i := by
            intro heq
            apply hj
            have : Fin.castAdd 2 j = k := π.injective (heq.trans hπ.symm)
            exact Fin.ext (by simpa [← hj₀] using congrArg Fin.val this)
          simp [Function.update_of_ne hne, hj]
      have hright : ∀ w, (fun j : Fin 2 ↦ Function.update x i w (π (Fin.natAdd m j))) =
          fun j ↦ x (π (Fin.natAdd m j)) := by
        intro w; ext j
        have hne : π (Fin.natAdd m j) ≠ i := by
          intro heq
          have := π.injective (heq.trans hπ.symm)
          have hval : (Fin.natAdd m j : ℕ) = (Fin.castAdd 2 j₀ : ℕ) := by rw [this, ← hj₀]
          simp at hval; omega
        simp [Function.update_of_ne hne]
      simp only [hleft, hright, u.map_update_add, add_mul]
    · have hright : ∀ w, (fun j : Fin 2 ↦ Function.update x i w (π (Fin.natAdd m j))) =
          Function.update (fun j ↦ x (π (Fin.natAdd m j))) j₀ w := by
        intro w; ext j
        by_cases hj : j = j₀
        · subst hj; simp [hπ, hj₀]
        · have hne : π (Fin.natAdd m j) ≠ i := by
            intro heq
            apply hj
            have : Fin.natAdd m j = k := π.injective (heq.trans hπ.symm)
            exact Fin.ext (by simpa [← hj₀] using congrArg Fin.val this)
          simp [Function.update_of_ne hne, hj]
      have hleft : ∀ w, (fun j : Fin m ↦ Function.update x i w (π (Fin.castAdd 2 j))) =
          fun j ↦ x (π (Fin.castAdd 2 j)) := by
        intro w; ext j
        have hne : π (Fin.castAdd 2 j) ≠ i := by
          intro heq
          have := π.injective (heq.trans hπ.symm)
          have hval : (Fin.castAdd 2 j : ℕ) = (Fin.natAdd m j₀ : ℕ) := by rw [this, ← hj₀]
          simp at hval; omega
        simp [Function.update_of_ne hne]
      simp only [hleft, hright, v.map_update_add, mul_add]
  map_update_smul' x i c y := by
    classical
    set k := π⁻¹ i
    have hπ : π k = i := Equiv.apply_symm_apply π i
    have hk_split : (∃ j : Fin m, Fin.castAdd 2 j = k) ∨
        (∃ j : Fin 2, Fin.natAdd m j = k) := by
      by_cases hlt : k.1 < m
      · exact Or.inl ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
      · have hle : m ≤ k.1 := Nat.le_of_not_lt hlt
        exact Or.inr ⟨⟨k.1 - m, by omega⟩, Fin.ext (by simp; omega)⟩
    rcases hk_split with ⟨j₀, hj₀⟩ | ⟨j₀, hj₀⟩
    · have hleft : ∀ w, (fun j ↦ Function.update x i w (π (Fin.castAdd 2 j))) =
          Function.update (fun j ↦ x (π (Fin.castAdd 2 j))) j₀ w := by
        intro w; ext j
        by_cases hj : j = j₀
        · subst hj; simp [hπ, hj₀]
        · have hne : π (Fin.castAdd 2 j) ≠ i := by
            intro heq
            apply hj
            have : Fin.castAdd 2 j = k := π.injective (heq.trans hπ.symm)
            exact Fin.ext (by simpa [← hj₀] using congrArg Fin.val this)
          simp [Function.update_of_ne hne, hj]
      have hright : ∀ w, (fun j : Fin 2 ↦ Function.update x i w (π (Fin.natAdd m j))) =
          fun j ↦ x (π (Fin.natAdd m j)) := by
        intro w; ext j
        have hne : π (Fin.natAdd m j) ≠ i := by
          intro heq
          have := π.injective (heq.trans hπ.symm)
          have hval : (Fin.natAdd m j : ℕ) = (Fin.castAdd 2 j₀ : ℕ) := by rw [this, ← hj₀]
          simp at hval; omega
        simp [Function.update_of_ne hne]
      simp only [hleft, hright, u.map_update_smul, Complex.real_smul, RingHom.id_apply, mul_assoc]
    · have hright : ∀ w, (fun j : Fin 2 ↦ Function.update x i w (π (Fin.natAdd m j))) =
          Function.update (fun j ↦ x (π (Fin.natAdd m j))) j₀ w := by
        intro w; ext j
        by_cases hj : j = j₀
        · subst hj; simp [hπ, hj₀]
        · have hne : π (Fin.natAdd m j) ≠ i := by
            intro heq
            apply hj
            have : Fin.natAdd m j = k := π.injective (heq.trans hπ.symm)
            exact Fin.ext (by simpa [← hj₀] using congrArg Fin.val this)
          simp [Function.update_of_ne hne, hj]
      have hleft : ∀ w, (fun j : Fin m ↦ Function.update x i w (π (Fin.castAdd 2 j))) =
          fun j ↦ x (π (Fin.castAdd 2 j)) := by
        intro w; ext j
        have hne : π (Fin.castAdd 2 j) ≠ i := by
          intro heq
          have := π.injective (heq.trans hπ.symm)
          have hval : (Fin.castAdd 2 j : ℕ) = (Fin.natAdd m j₀ : ℕ) := by rw [this, ← hj₀]
          simp at hval; omega
        simp [Function.update_of_ne hne]
      simp only [hleft, hright, v.map_update_smul, Complex.real_smul, RingHom.id_apply]
      ring
  cont := by
    refine Continuous.mul ?_ ?_
    · exact u.cont.comp (continuous_pi fun j ↦ continuous_apply (π (Fin.castAdd 2 j)))
    · exact v.cont.comp (continuous_pi fun j ↦ continuous_apply (π (Fin.natAdd m j)))

private lemma symProdPerm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : E [×2]→L[ℝ] ℂ) (u : E [×m]→L[ℝ] ℂ) (π : Equiv.Perm (Fin (m + 2)))
    (x : Fin (m + 2) → E) :
    symProdPerm v u π x =
      u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j))) := rfl

/-- Symmetric tensor product $i_v u = v \odot u$ sending `u : E [×m]→L[ℝ] ℂ` and
`v : E [×2]→L[ℝ] ℂ` to `E [×(m+2)]→L[ℝ] ℂ` by averaging over all permutations of `Fin (m+2)`. -/
noncomputable def symProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : E [×2]→L[ℝ] ℂ) (u : E [×m]→L[ℝ] ℂ) : E [×(m + 2)]→L[ℝ] ℂ :=
  ((Nat.factorial (m + 2) : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin (m + 2)), symProdPerm v u π

@[simp]
theorem symProd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : E [×2]→L[ℝ] ℂ) (u : E [×m]→L[ℝ] ℂ) (x : Fin (m + 2) → E) :
    symProd v u x = ((Nat.factorial (m + 2) : ℂ)⁻¹) *
      ∑ π : Equiv.Perm (Fin (m + 2)),
        u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j))) := by
  simp [symProd, smul_eq_mul, symProdPerm_apply]

/-- Function-level unfolding of `symProd`. -/
lemma symProd_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : E [×2]→L[ℝ] ℂ) (u : E [×m]→L[ℝ] ℂ) :
    (symProd v u : (Fin (m + 2) → E) → ℂ) = fun x ↦
      ((Nat.factorial (m + 2) : ℂ)⁻¹) * ∑ π : Equiv.Perm (Fin (m + 2)),
        u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j))) :=
  funext (symProd_apply v u)

/-- Cast `symProd` to rank `m` when `2 ≤ m`, matching $i_v : S^{m-2} \to S^m$. -/
noncomputable def symProdSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (hm : 2 ≤ m) (v : E [×2]→L[ℝ] ℂ) (u : E [×(m - 2)]→L[ℝ] ℂ) : E [×m]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.domDomCongr (finCongr (by omega : m - 2 + 2 = m)) (symProd v u)

/-- Function-level unfolding of `symProdSub`. -/
lemma symProdSub_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (hm : 2 ≤ m)
    (v : E [×2]→L[ℝ] ℂ) (u : E [×(m - 2)]→L[ℝ] ℂ) :
    symProdSub hm v u =
      ContinuousMultilinearMap.domDomCongr (finCongr (by omega : m - 2 + 2 = m)) (symProd v u) :=
  by rfl

@[simp]
theorem symProdSub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (hm : 2 ≤ m) (v : E [×2]→L[ℝ] ℂ) (u : E [×(m - 2)]→L[ℝ] ℂ) (x : Fin m → E) :
    symProdSub hm v u x = symProd v u (x ∘ (finCongr (by omega : m - 2 + 2 = m))) := by rfl

/-- Contraction operator $j_v : S^{m+2} \to S^m$ on `EuclideanSpace ℝ (Fin d)` defined by
$(j_v u)_{i_1\dots i_m} = \sum_{a,b=0}^{d-1} u_{i_1\dots i_m a b} v_{ab}$. -/
noncomputable def contractPair {d m : ℕ} (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ)
    (u : (EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ) :
    (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ :=
  ∑ a : Fin d, ∑ b : Fin d,
    v ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] •
      contractLast (contractLast u (EuclideanSpace.single b (1 : ℝ)))
        (EuclideanSpace.single a (1 : ℝ))

/-- Function-level unfolding of `contractPair`. -/
lemma contractPair_def {d m : ℕ} (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ)
    (u : (EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ) :
    contractPair v u = ∑ a : Fin d, ∑ b : Fin d,
      v ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] •
        contractLast (contractLast u (EuclideanSpace.single b (1 : ℝ)))
          (EuclideanSpace.single a (1 : ℝ)) := by rfl

@[simp]
theorem contractPair_apply {d m : ℕ} (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ)
    (u : (EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    contractPair v u x = ∑ a : Fin d, ∑ b : Fin d,
      v ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] *
        u (Fin.snoc (Fin.snoc x (EuclideanSpace.single a (1 : ℝ)))
          (EuclideanSpace.single b (1 : ℝ))) := by
  simp [contractPair, smul_eq_mul]

/-- The operator $J : S^{m+2} \to S^m$ on `Spacetime n`, defined by contraction with $g_c$. -/
noncomputable def JOp (n : ℕ) (c : ℝ) (m : ℕ) (u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ) :
    (Spacetime n) [×m]→L[ℝ] ℂ :=
  contractPair (minkowskiTensor n c) u

/-- Function-level unfolding of `JOp`. -/
lemma JOp_def (n : ℕ) (c : ℝ) (m : ℕ) (u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ) :
    JOp n c m u = contractPair (minkowskiTensor n c) u := by rfl

@[simp]
theorem JOp_apply (n : ℕ) (c : ℝ) (m : ℕ) (u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ)
    (x : Fin m → Spacetime n) :
    JOp n c m u x = contractPair (minkowskiTensor n c) u x := by rfl

/-- Spatial trace contraction $j_\delta : S^{m+2}(\mathbb{R}^n) \to S^m(\mathbb{R}^n)$. -/
noncomputable def contractDelta {n m : ℕ} (u : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ) :
    (SpaceVec n) [×m]→L[ℝ] ℂ :=
  contractPair (euclideanDelta n) u

/-- Function-level unfolding of `contractDelta`. -/
lemma contractDelta_def {n m : ℕ} (u : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ) :
    contractDelta u = contractPair (euclideanDelta n) u := by rfl

@[simp]
theorem contractDelta_apply {n m : ℕ} (u : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ)
    (x : Fin m → SpaceVec n) :
    contractDelta u x = contractPair (euclideanDelta n) u x := by rfl

/-- Spatial symmetric product $i_\delta : S^m(\mathbb{R}^n) \to S^{m+2}(\mathbb{R}^n)$. -/
noncomputable def symProdDelta {n m : ℕ} (u : (SpaceVec n) [×m]→L[ℝ] ℂ) :
    (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ :=
  symProd (euclideanDelta n) u

/-- Function-level unfolding of `symProdDelta`. -/
lemma symProdDelta_def {n m : ℕ} (u : (SpaceVec n) [×m]→L[ℝ] ℂ) :
    symProdDelta u = symProd (euclideanDelta n) u := by rfl

@[simp]
theorem symProdDelta_apply {n m : ℕ} (u : (SpaceVec n) [×m]→L[ℝ] ℂ)
    (x : Fin (m + 2) → SpaceVec n) :
    symProdDelta u x = symProd (euclideanDelta n) u x := by rfl

end SymmetricTensors

section Transforms

/-- Smooth compactly supported symmetric $m$-tensor field
$f^{(m)} \in C_c^\infty(\mathbb{R}^{1+n}; S^m)$. -/
structure IsSmoothCompactSymTensor (n m : ℕ)
    (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) f
  hasCompactSupport : HasCompactSupport f
  sym : ∀ tx, f tx ∈ SymmetricTensorSpace (Spacetime n) m

/-- Smooth compactly supported symmetric $m$-tensor field on spatial `SpaceVec n`. -/
structure IsSmoothCompactSpatialTensor (n m : ℕ)
    (f : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) f
  hasCompactSupport : HasCompactSupport f
  sym : ∀ x, f x ∈ SymmetricTensorSpace (SpaceVec n) m

/-- The $k$-th Momentum Light Ray Transform $L^{m,k} f^{(m)}((t,x), \omega)$
with parameter $c > 0$. -/
noncomputable def mlrt {n : ℕ} (c : ℝ) (m k : ℕ)
    (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) (tx : Spacetime n) (ω : SpaceVec n) : ℂ :=
  ∫ s : ℝ, (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω)

/-- Function-level unfolding of `mlrt`. -/
lemma mlrt_def {n : ℕ} (c : ℝ) (m k : ℕ) (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) :
    mlrt c m k f = fun tx ω ↦
      ∫ s : ℝ, (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω) := by rfl

@[simp]
theorem mlrt_apply {n : ℕ} (c : ℝ) (m k : ℕ) (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) :
    mlrt c m k f tx ω =
      ∫ s : ℝ, (s : ℂ) ^ k * f (tx + s • lightDir c ω) (fun _ ↦ lightDir c ω) := by rfl

/-- The Light Ray Transform $L^m f^{(m)}((t,x), \omega)$ (for $c = 1, k = 0$). -/
noncomputable def lrt {n : ℕ} (m : ℕ) (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) : ℂ :=
  mlrt 1 m 0 f tx ω

/-- Function-level unfolding of `lrt`. -/
lemma lrt_def {n : ℕ} (m : ℕ) (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) :
    lrt m f = mlrt 1 m 0 f := by rfl

@[simp]
theorem lrt_apply {n : ℕ} (m : ℕ) (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ)
    (tx : Spacetime n) (ω : SpaceVec n) :
    lrt m f tx ω = mlrt 1 m 0 f tx ω := by rfl

/-- The spherical restriction $\tilde{L}^{m,k} f^{(m)}((t,x), \omega)$ to
$\omega \in \mathbb{S}^{n-1}$. -/
noncomputable def mlrtSphere {n : ℕ} (c : ℝ) (m k : ℕ)
    (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ)
    (tx : Spacetime n) (ω : Metric.sphere (0 : SpaceVec n) 1) : ℂ :=
  mlrt c m k f tx ω.1

/-- Function-level unfolding of `mlrtSphere`. -/
lemma mlrtSphere_def {n : ℕ} (c : ℝ) (m k : ℕ) (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) :
    mlrtSphere c m k f = fun tx ω ↦ mlrt c m k f tx ω.1 := by rfl

@[simp]
theorem mlrtSphere_apply {n : ℕ} (c : ℝ) (m k : ℕ)
    (f : Spacetime n → (Spacetime n) [×m]→L[ℝ] ℂ) (tx : Spacetime n)
    (ω : Metric.sphere (0 : SpaceVec n) 1) :
    mlrtSphere c m k f tx ω = mlrt c m k f tx ω.1 := by rfl

/-- Spatial Momentum Ray Transform
$I^{m,k} g(x, \omega) = \int_{\mathbb{R}} s^k g(x + s\omega)(\omega,\dots,\omega)\,ds$ on `ℝ^n`. -/
noncomputable def spatialMRT {n : ℕ} (m k : ℕ) (g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ)
    (x ω : SpaceVec n) : ℂ :=
  ∫ s : ℝ, (s : ℂ) ^ k * g (x + s • ω) (fun _ ↦ ω)

/-- Function-level unfolding of `spatialMRT`. -/
lemma spatialMRT_def {n : ℕ} (m k : ℕ) (g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ) :
    spatialMRT m k g = fun x ω ↦ ∫ s : ℝ, (s : ℂ) ^ k * g (x + s • ω) (fun _ ↦ ω) := by rfl

@[simp]
theorem spatialMRT_apply {n : ℕ} (m k : ℕ) (g : SpaceVec n → (SpaceVec n) [×m]→L[ℝ] ℂ)
    (x ω : SpaceVec n) :
    spatialMRT m k g x ω = ∫ s : ℝ, (s : ℂ) ^ k * g (x + s • ω) (fun _ ↦ ω) := by rfl

/-- Unnormalized Fourier transform
$\hat{f}(\zeta) = \int_E e^{-i \langle x, \zeta \rangle} f(x)\,dx$. -/
noncomputable def unnormFourier {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (ζ : E) : F :=
  ∫ x : E, Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • f x

/-- Function-level unfolding of `unnormFourier`. -/
lemma unnormFourier_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) :
    unnormFourier f = fun ζ ↦ ∫ x : E, Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • f x := by rfl

@[simp]
theorem unnormFourier_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (ζ : E) :
    unnormFourier f ζ = ∫ x : E, Complex.exp (-Complex.I * (⟪x, ζ⟫_ℝ : ℂ)) • f x := by rfl

/-- Partial hyperplane Fourier transform $\mathcal{F}_{(c,\omega)^\perp} g(\zeta)$ on the
hyperplane `MeasureTheory.orthogonalHyperplane (lightDir c ω)`. -/
noncomputable def hyperplaneFourier {n : ℕ} (c : ℝ) (ω : SpaceVec n) (g : Spacetime n → ℂ)
    (ζ : Spacetime n) : ℂ :=
  ∫ l : ↥(orthogonalHyperplane (lightDir c ω)),
    g l.1 * Complex.exp (-Complex.I * (⟪(l : Spacetime n), ζ⟫_ℝ : ℂ))

/-- Function-level unfolding of `hyperplaneFourier`. -/
lemma hyperplaneFourier_def {n : ℕ} (c : ℝ) (ω : SpaceVec n) (g : Spacetime n → ℂ) :
    hyperplaneFourier c ω g = fun ζ ↦
      ∫ l : ↥(orthogonalHyperplane (lightDir c ω)),
        g l.1 * Complex.exp (-Complex.I * (⟪(l : Spacetime n), ζ⟫_ℝ : ℂ)) := by rfl

@[simp]
theorem hyperplaneFourier_apply {n : ℕ} (c : ℝ) (ω : SpaceVec n) (g : Spacetime n → ℂ)
    (ζ : Spacetime n) :
    hyperplaneFourier c ω g ζ =
      ∫ l : ↥(orthogonalHyperplane (lightDir c ω)),
        g l.1 * Complex.exp (-Complex.I * (⟪(l : Spacetime n), ζ⟫_ℝ : ℂ)) := by rfl

end Transforms

end Papers.arxiv_2510_18450
