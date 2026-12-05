module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2502_10199.Projectors

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Hessian Bilinear Form and Differential of the Normal Projector

Formalization of Section 3.1 (`\label{subsec:differential-projector}`) and Footnote 2 of Andrieu and
Sanz-Serna ("On the unconventional Hug integrator", `arXiv:2502.10199`): for a smooth constraint map
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` on the open locus
`{x | HasFullRowRankAt f x}`, we define and study:

- `hessianBilin`: the second Fréchet derivative `H(x) = fderiv ℝ (fderiv ℝ f) x` as a continuous
  bilinear map (`\eqref{eq:H}`), its symmetry (`hessianBilin_symm`), operator-norm bound
  (`norm_hessianBilin_apply_le`), and componentwise coordinate formulas (`hessianBilin_apply_coord`,
  `hessianBilin_apply_coord_sum`);
- `normalProjDerivPerp`: the normal-codomain component `N'_⊥(x)[w] = J(x)⁺ H(x)[w, ·] T(x)`
  (`\eqref{eq:nprimeone}`);
- `normalProjDerivPar`: the tangential-codomain component `N'_∥(x)[w] = (N'_⊥(x)[w])†`
  (`\eqref{eq:nprimetwo}`);
- `normalProjDeriv`: the Golub–Pereyra differential `N'(x)[w] = N'_⊥(x)[w] + N'_∥(x)[w]`
  (`\eqref{eq:Nprime}`);
- Subspace mapping properties (`range_normalProjDerivPerp_le`,
  `normalSubspace_le_ker_normalProjDerivPerp`, `range_normalProjDerivPar_le`,
  `tangentSubspace_le_ker_normalProjDerivPar`), nilpotency (`normalProjDerivPerp_comp_self`,
  `normalProjDerivPar_comp_self`), and vanishing trace (`trace_normalProjDerivPerp`,
  `trace_normalProjDerivPar`);
- Regularity `ContDiffOn ℝ k (normalProj f) {x | HasFullRowRankAt f x}` (`contDiffOn_normalProj`)
  via Cramer's rule and the Golub–Pereyra Fréchet derivative theorem (`hasFDerivAt_normalProj`,
  `hasFDerivAt_tangentProj`);
- Explicit rank-one specialization for the bivariate Gaussian
  (`normalProjDerivPerp_gaussianLogDensity`, `normalProjDerivPar_gaussianLogDensity`).
-/

@[expose] public section

noncomputable section

open Filter Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2502_10199

section HessianAndProjectorDerivDefs

variable {m n : ℕ}

/-- The second Fréchet derivative `H(x) = fderiv ℝ (fderiv ℝ f) x` viewed as a continuous bilinear
map `ℝⁿ →L[ℝ] ℝⁿ →L[ℝ] ℝᵐ` (`§2.3`, `\eqref{eq:H}`). -/
def hessianBilin (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  fderiv ℝ (fderiv ℝ f) x

/-- Definitional unfolding for `hessianBilin`. -/
theorem hessianBilin_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianBilin f x = fderiv ℝ (fderiv ℝ f) x := rfl

/-- Symmetry `H(x)[u, v] = H(x)[v, u]` of the Hessian bilinear form when `f` is `C²` at `x`
(Schwarz's theorem). -/
theorem hessianBilin_symm {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x)
    (u v : EuclideanSpace ℝ (Fin n)) :
    hessianBilin f x u v = hessianBilin f x v u :=
  (hf.isSymmSndFDerivAt (by simp)).eq u v

/-- Operator-norm bound `‖H(x)[u, v]‖ ≤ ‖H(x)‖ * ‖u‖ * ‖v‖`, where `‖hessianBilin f x‖` is the
bilinear operator norm `sup {‖H(x)[w₁, w₂]‖ : ‖w₁‖ ≤ 1, ‖w₂‖ ≤ 1}` (`§2.3`). -/
theorem norm_hessianBilin_apply_le (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x u v : EuclideanSpace ℝ (Fin n)) :
    ‖hessianBilin f x u v‖ ≤ ‖hessianBilin f x‖ * ‖u‖ * ‖v‖ :=
  ContinuousLinearMap.le_opNorm₂ (hessianBilin f x) u v

/-- Componentwise Hessian identity `[H(x)[u, v]]ᵢ = D²fᵢ(x)(u, v)` (`\eqref{eq:H}`). -/
theorem hessianBilin_apply_coord {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x)
    (u v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (hessianBilin f x u v) i = fderiv ℝ (fderiv ℝ fun y ↦ f y i) x u v := by
  let pi : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap
  have hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun y ↦ f y i) =ᶠ[𝓝 x] fun y ↦ pi.comp (fderiv ℝ f y) := by
    refine hf1.mono fun y hy ↦ ?_
    change fderiv ℝ (fun z ↦ pi (f z)) y = pi.comp (fderiv ℝ f y)
    exact (pi.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hcomp : HasFDerivAt (fun y ↦ pi.comp (fderiv ℝ f y))
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m)) ℝ pi).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    simpa using (HasFDerivAt.clm_comp (hasFDerivAt_const pi x) hd2.hasFDerivAt)
  rw [hessianBilin_def, h1.fderiv_eq, hcomp.fderiv]
  rfl

/-- Coordinate expansion `[H(x)[u, v]]ᵢ = ∑ j, ∑ k, uⱼ vₖ D²fᵢ(x)(eⱼ, eₖ)` (`\eqref{eq:H}`). -/
theorem hessianBilin_apply_coord_sum {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x)
    (u v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (hessianBilin f x u v) i =
      ∑ j : Fin n, ∑ k : Fin n,
        u j * v k *
          fderiv ℝ (fderiv ℝ fun y ↦ f y i) x
            (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
  rw [hessianBilin_apply_coord hf u v i]
  let Hᵢ := fderiv ℝ (fderiv ℝ fun y ↦ f y i) x
  have hu : u = ∑ j : Fin n, u j • EuclideanSpace.single j 1 := by
    ext r
    simp [EuclideanSpace.single, Pi.single_apply]
  have hv : v = ∑ k : Fin n, v k • EuclideanSpace.single k 1 := by
    ext r
    simp [EuclideanSpace.single, Pi.single_apply]
  calc Hᵢ u v = Hᵢ (∑ j : Fin n, u j • EuclideanSpace.single j 1)
        (∑ k : Fin n, v k • EuclideanSpace.single k 1) := by rw [← hu, ← hv]
    _ = ∑ j : Fin n, ∑ k : Fin n,
          u j * v k * Hᵢ (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
        simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
        exact Finset.sum_comm

/-- The normal-codomain part `N'_⊥(x)[w] = J(x)⁺ H(x)[w, ·] T(x)` of the differential of `N(x)`
(`\eqref{eq:nprimeone}`). -/
def normalProjDerivPerp (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((jacobianPinv f x).toEuclideanLin.toContinuousLinearMap).comp
    ((hessianBilin f x w).comp (tangentProj f x))

/-- Definitional unfolding for `normalProjDerivPerp`. -/
theorem normalProjDerivPerp_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPerp f x w =
      ((jacobianPinv f x).toEuclideanLin.toContinuousLinearMap).comp
        ((hessianBilin f x w).comp (tangentProj f x)) :=
  rfl

/-- Evaluation of `N'_⊥(x)[w]` on `z`. -/
@[simp, grind =]
theorem normalProjDerivPerp_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w z : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPerp f x w z =
      (jacobianPinv f x).toEuclideanLin (hessianBilin f x w (tangentProj f x z)) := rfl

/-- The tangential-codomain part `N'_∥(x)[w] = (N'_⊥(x)[w])†` of the differential of `N(x)`
(`\eqref{eq:nprimetwo}`). -/
def normalProjDerivPar (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (normalProjDerivPerp f x w).adjoint

/-- Definitional unfolding for `normalProjDerivPar`. -/
theorem normalProjDerivPar_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPar f x w = (normalProjDerivPerp f x w).adjoint := rfl

/-- The adjoint of `N'_⊥(x)[w]` is `N'_∥(x)[w]` (`\eqref{eq:nprimetwo}`). -/
@[simp]
theorem adjoint_normalProjDerivPerp (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    (normalProjDerivPerp f x w).adjoint = normalProjDerivPar f x w := rfl

/-- The adjoint of `N'_∥(x)[w]` is `N'_⊥(x)[w]`. -/
@[simp]
theorem adjoint_normalProjDerivPar (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    (normalProjDerivPar f x w).adjoint = normalProjDerivPerp f x w := by
  rw [normalProjDerivPar_def, ContinuousLinearMap.adjoint_adjoint]

/-- Adjoint inner-product identity `⟪N'_∥(x)[w] u, v⟫ = ⟪u, N'_⊥(x)[w] v⟫`. -/
theorem inner_normalProjDerivPar_left (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w u v : EuclideanSpace ℝ (Fin n)) :
    ⟪normalProjDerivPar f x w u, v⟫_ℝ = ⟪u, normalProjDerivPerp f x w v⟫_ℝ := by
  rw [normalProjDerivPar_def, ContinuousLinearMap.adjoint_inner_left]

/-- Adjoint inner-product identity `⟪u, N'_∥(x)[w] v⟫ = ⟪N'_⊥(x)[w] u, v⟫`. -/
theorem inner_normalProjDerivPar_right (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, normalProjDerivPar f x w v⟫_ℝ = ⟪normalProjDerivPerp f x w u, v⟫_ℝ := by
  rw [normalProjDerivPar_def, ContinuousLinearMap.adjoint_inner_right]

private theorem adjoint_toEuclideanLin_clm (A : Matrix (Fin n) (Fin m) ℝ) :
    (A.toEuclideanLin.toContinuousLinearMap).adjoint =
      Aᵀ.toEuclideanLin.toContinuousLinearMap := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  exact Finset.sum_comm

/-- Factored adjoint decomposition `N'_∥(x)[w] = T(x) ∘L (H(x)[w, ·])† ∘L (J(x)⁺)ᵀ`
(`\eqref{eq:nprimetwo}`). -/
theorem normalProjDerivPar_eq_comp (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPar f x w =
      (tangentProj f x).comp
        (((hessianBilin f x w).adjoint).comp
          ((jacobianPinv f x)ᵀ.toEuclideanLin.toContinuousLinearMap)) := by
  rw [normalProjDerivPar_def, normalProjDerivPerp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_tangentProj, adjoint_toEuclideanLin_clm,
    ContinuousLinearMap.comp_assoc]

/-- Matrix transpose identity `\eqref{eq:nprimetwo}`: the matrix of `N'_∥(x)[w]` in the standard
orthonormal basis is the transpose of the matrix of `N'_⊥(x)[w]`. -/
theorem toMatrix_normalProjDerivPar (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (normalProjDerivPar f x w).toLinearMap =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (normalProjDerivPerp f x w).toLinearMap)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have hb : ∀ k : Fin n,
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis k = EuclideanSpace.single k 1 := by
    intro k
    ext r
    simp [EuclideanSpace.single]
  have hi : ∀ (k : Fin n) (u : EuclideanSpace ℝ (Fin n)),
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr u k =
        ⟪EuclideanSpace.single k 1, u⟫_ℝ := by
    intro k u
    simp [EuclideanSpace.basisFun_repr, PiLp.inner_apply, EuclideanSpace.single]
  rw [hb j, hb i, hi i, hi j, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    inner_normalProjDerivPar_right, real_inner_comm]

/-- The Golub–Pereyra differential `N'(x) : ℝⁿ →L[ℝ] (ℝⁿ →L[ℝ] ℝⁿ)` of the normal projector
`N(x)`, defined by `N'(x)[w] = N'_⊥(x)[w] + N'_∥(x)[w]` (`\eqref{eq:Nprime}`). -/
def normalProjDeriv (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  let perpL : EuclideanSpace ℝ (Fin n) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
        ((jacobianPinv f x).toEuclideanLin.toContinuousLinearMap)).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).flip
        (tangentProj f x))).comp
      (hessianBilin f x)
  let adjL : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap
  perpL + adjL.comp perpL

/-- Evaluation of `N'(x)` in direction `w`: `N'(x)[w] = N'_⊥(x)[w] + N'_∥(x)[w]`
(`\eqref{eq:Nprime}`). -/
@[simp, grind =]
theorem normalProjDeriv_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) :
    normalProjDeriv f x w = normalProjDerivPerp f x w + normalProjDerivPar f x w := rfl

end HessianAndProjectorDerivDefs

section SubspacePropertiesAndNilpotency

variable {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {x : EuclideanSpace ℝ (Fin n)}

/-- Item 1 of Lemma 2 (`\label{lemma:nprime}`): the range of `N'_⊥(x)[w]` is contained in
`𝒩(x)`. -/
theorem range_normalProjDerivPerp_le (hx : HasFullRowRankAt f x)
    (w : EuclideanSpace ℝ (Fin n)) :
    LinearMap.range
      (normalProjDerivPerp f x w : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤
      normalSubspace f x := by
  rintro _ ⟨z, rfl⟩
  rw [normalSubspace_eq_range_jacobianPinv hx]
  exact ⟨hessianBilin f x w (tangentProj f x z), rfl⟩

/-- Elementwise form of Item 1 of Lemma 2 (`\label{lemma:nprime}`): `N'_⊥(x)[w] z ∈ 𝒩(x)`. -/
theorem normalProjDerivPerp_apply_mem_normalSubspace (hx : HasFullRowRankAt f x)
    (w z : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPerp f x w z ∈ normalSubspace f x :=
  range_normalProjDerivPerp_le hx w (LinearMap.mem_range_self _ z)

/-- Item 2 of Lemma 2 (`\label{lemma:nprime}`): `𝒩(x) ⊆ ker(N'_⊥(x)[w])`. -/
theorem normalSubspace_le_ker_normalProjDerivPerp (w : EuclideanSpace ℝ (Fin n)) :
    normalSubspace f x ≤
      LinearMap.ker
        (normalProjDerivPerp f x w : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  intro z hz
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, normalProjDerivPerp_apply]
  have hnz : normalProj f x z = z := (mem_normalSubspace_iff_normalProj_eq_self f x z).mp hz
  have htz : tangentProj f x z = 0 := by
    rw [← hnz, tangentProj_apply_normalProj]
  rw [htz, map_zero, map_zero]

/-- If `z ∈ 𝒩(x)`, then `N'_⊥(x)[w] z = 0` (`\label{lemma:nprime}`). -/
theorem normalProjDerivPerp_apply_of_mem_normalSubspace {w z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ normalSubspace f x) :
    normalProjDerivPerp f x w z = 0 :=
  normalSubspace_le_ker_normalProjDerivPerp w hz

/-- Composition with `N(x)` on the right annihilates `N'_⊥(x)[w]`: `N'_⊥(x)[w] (N(x) z) = 0`. -/
theorem normalProjDerivPerp_apply_normalProj
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w z : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPerp f x w (normalProj f x z) = 0 :=
  normalProjDerivPerp_apply_of_mem_normalSubspace (normalProj_apply_mem_normalSubspace f x z)

/-- Item 3 of Lemma 2 (`\label{lemma:nprime}`): the range of `N'_∥(x)[w]` is contained in
`𝒯(x)`. -/
theorem range_normalProjDerivPar_le (w : EuclideanSpace ℝ (Fin n)) :
    LinearMap.range
      (normalProjDerivPar f x w : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≤
      tangentSubspace f x := by
  rintro _ ⟨z, rfl⟩
  rw [ContinuousLinearMap.coe_coe, normalProjDerivPar_eq_comp, ContinuousLinearMap.comp_apply]
  exact tangentProj_apply_mem_tangentSubspace f x _

/-- Elementwise form of Item 3 of Lemma 2 (`\label{lemma:nprime}`): `N'_∥(x)[w] z ∈ 𝒯(x)`. -/
theorem normalProjDerivPar_apply_mem_tangentSubspace (w z : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPar f x w z ∈ tangentSubspace f x :=
  range_normalProjDerivPar_le w (LinearMap.mem_range_self _ z)

/-- Item 4 of Lemma 2 (`\label{lemma:nprime}`): `𝒯(x) ⊆ ker(N'_∥(x)[w])`. -/
theorem tangentSubspace_le_ker_normalProjDerivPar (hx : HasFullRowRankAt f x)
    (w : EuclideanSpace ℝ (Fin n)) :
    tangentSubspace f x ≤
      LinearMap.ker
        (normalProjDerivPar f x w : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  intro z hz
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_normalProjDerivPar_right, inner_zero_right, real_inner_comm]
  exact (mem_normalSubspace_iff f x _).mp
    (normalProjDerivPerp_apply_mem_normalSubspace hx w u) z hz

/-- If `z ∈ 𝒯(x)`, then `N'_∥(x)[w] z = 0` (`\label{lemma:nprime}`). -/
theorem normalProjDerivPar_apply_of_mem_tangentSubspace (hx : HasFullRowRankAt f x)
    {w z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ tangentSubspace f x) :
    normalProjDerivPar f x w z = 0 :=
  tangentSubspace_le_ker_normalProjDerivPar hx w hz

/-- Composition with `T(x)` on the right annihilates `N'_∥(x)[w]`: `N'_∥(x)[w] (T(x) z) = 0`. -/
theorem normalProjDerivPar_apply_tangentProj (hx : HasFullRowRankAt f x)
    (w z : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPar f x w (tangentProj f x z) = 0 :=
  normalProjDerivPar_apply_of_mem_tangentSubspace hx (tangentProj_apply_mem_tangentSubspace f x z)

/-- `N(x)` fixes the output of `N'_⊥(x)[w]`. -/
theorem normalProj_apply_normalProjDerivPerp (hx : HasFullRowRankAt f x)
    (w z : EuclideanSpace ℝ (Fin n)) :
    normalProj f x (normalProjDerivPerp f x w z) = normalProjDerivPerp f x w z :=
  (mem_normalSubspace_iff_normalProj_eq_self f x _).mp
    (normalProjDerivPerp_apply_mem_normalSubspace hx w z)

/-- `T(x)` annihilates the output of `N'_⊥(x)[w]`. -/
theorem tangentProj_apply_normalProjDerivPerp (hx : HasFullRowRankAt f x)
    (w z : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x (normalProjDerivPerp f x w z) = 0 := by
  rw [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply,
    normalProj_apply_normalProjDerivPerp hx, sub_self]

/-- `T(x)` fixes the output of `N'_∥(x)[w]`. -/
@[simp]
theorem tangentProj_apply_normalProjDerivPar
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w z : EuclideanSpace ℝ (Fin n)) :
    tangentProj f x (normalProjDerivPar f x w z) = normalProjDerivPar f x w z :=
  (mem_tangentSubspace_iff_tangentProj_eq_self f x _).mp
    (normalProjDerivPar_apply_mem_tangentSubspace w z)

/-- `N(x)` annihilates the output of `N'_∥(x)[w]`. -/
@[simp]
theorem normalProj_apply_normalProjDerivPar
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w z : EuclideanSpace ℝ (Fin n)) :
    normalProj f x (normalProjDerivPar f x w z) = 0 :=
  (mem_tangentSubspace_iff_normalProj_eq_zero f x _).mp
    (normalProjDerivPar_apply_mem_tangentSubspace w z)

/-- Nilpotency `(N'_⊥(x)[w])² = 0` (`§5.2`, Footnote 2). -/
theorem normalProjDerivPerp_comp_self (hx : HasFullRowRankAt f x)
    (w : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPerp f x w ∘L normalProjDerivPerp f x w = 0 := by
  ext z : 1
  rw [ContinuousLinearMap.comp_apply, zero_apply]
  exact normalProjDerivPerp_apply_of_mem_normalSubspace
    (normalProjDerivPerp_apply_mem_normalSubspace hx w z)

/-- Nilpotency `(N'_∥(x)[w])² = 0` (`§5.2`, Footnote 2). -/
theorem normalProjDerivPar_comp_self (hx : HasFullRowRankAt f x)
    (w : EuclideanSpace ℝ (Fin n)) :
    normalProjDerivPar f x w ∘L normalProjDerivPar f x w = 0 := by
  ext z : 1
  rw [ContinuousLinearMap.comp_apply, zero_apply]
  exact normalProjDerivPar_apply_of_mem_tangentSubspace hx
    (normalProjDerivPar_apply_mem_tangentSubspace w z)

/-- Vanishing trace `tr(N'_⊥(x)[w]) = 0` (`§5.2`, Footnote 2). -/
theorem trace_normalProjDerivPerp (hx : HasFullRowRankAt f x)
    (w : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ _ (normalProjDerivPerp f x w).toLinearMap = 0 := by
  have h1 : (normalProj f x).toLinearMap * (normalProjDerivPerp f x w).toLinearMap =
      (normalProjDerivPerp f x w).toLinearMap := by
    ext z : 1
    exact normalProj_apply_normalProjDerivPerp hx w z
  have h2 : (normalProjDerivPerp f x w).toLinearMap * (normalProj f x).toLinearMap = 0 := by
    ext z : 1
    exact normalProjDerivPerp_apply_normalProj f x w z
  rw [← h1, LinearMap.trace_mul_comm, h2, map_zero]

/-- Vanishing trace `tr(N'_∥(x)[w]) = 0` (`§5.2`, Footnote 2). -/
theorem trace_normalProjDerivPar (hx : HasFullRowRankAt f x)
    (w : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ _ (normalProjDerivPar f x w).toLinearMap = 0 := by
  have h1 : (tangentProj f x).toLinearMap * (normalProjDerivPar f x w).toLinearMap =
      (normalProjDerivPar f x w).toLinearMap := by
    ext z : 1
    exact tangentProj_apply_normalProjDerivPar f x w z
  have h2 : (normalProjDerivPar f x w).toLinearMap * (tangentProj f x).toLinearMap = 0 := by
    ext z : 1
    exact normalProjDerivPar_apply_tangentProj hx w z
  rw [← h1, LinearMap.trace_mul_comm, h2, map_zero]

/-- Vanishing trace `tr(N'(x)[w]) = 0` (`§5.2`). -/
theorem trace_normalProjDeriv (hx : HasFullRowRankAt f x)
    (w : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ _ (normalProjDeriv f x w).toLinearMap = 0 := by
  have hsum : (normalProjDeriv f x w).toLinearMap =
      (normalProjDerivPerp f x w).toLinearMap + (normalProjDerivPar f x w).toLinearMap := by
    ext z : 1
    rfl
  rw [hsum, map_add, trace_normalProjDerivPerp hx w, trace_normalProjDerivPar hx w, add_zero]

end SubspacePropertiesAndNilpotency

section SmoothnessAndGolubPereyra

variable {m n : ℕ}

/-- Smoothness of `N(x)` on the full-row-rank locus `{x | HasFullRowRankAt f x}`: if `f` is
`C^{k+1}`, then `normalProj f` is `C^k` on `{x | HasFullRowRankAt f x}`, proved via Cramer's rule
`(J Jᵀ)⁻¹ = det(J Jᵀ)⁻¹ • adjugate(J Jᵀ)` (`§2.2`, `§3.1`). -/
theorem contDiffOn_normalProj {k : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ (k + 1) f) :
    ContDiffOn ℝ k (normalProj f) {x | HasFullRowRankAt f x} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | HasFullRowRankAt f x}
  have hdf : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hJ : ∀ i j, ContDiff ℝ k fun x ↦ jacobianMatrix f x i j := by
    intro i j
    let pi : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toContinuousLinearMap
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
        EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1)
    have hcomp : ContDiff ℝ k (pi ∘ (ev ∘ fderiv ℝ f)) :=
      pi.contDiff.comp (ev.contDiff.comp hdf)
    refine contDiffOn_univ.mp (hcomp.contDiffOn.congr fun x _ ↦ ?_)
    simp [pi, ev, jacobianMatrix_apply]
  have hG : ∀ r s, ContDiff ℝ k fun x ↦
      (jacobianMatrix f x * (jacobianMatrix f x)ᵀ) r s := by
    intro r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun l _ ↦ (hJ r l).mul (hJ s l)
  have hdet : ContDiff ℝ k fun x ↦
      (jacobianMatrix f x * (jacobianMatrix f x)ᵀ).det :=
    ContDiff.matrix_det hG
  have hadj : ∀ r s, ContDiff ℝ k fun x ↦
      (jacobianMatrix f x * (jacobianMatrix f x)ᵀ).adjugate r s := by
    intro r s
    simp only [Matrix.adjugate_apply]
    refine ContDiff.matrix_det fun p q ↦ ?_
    by_cases hp : p = s
    · subst hp
      have hrow : (fun x ↦ ((jacobianMatrix f x * (jacobianMatrix f x)ᵀ).updateRow p
          (Pi.single r (1 : ℝ))) p q) =
          fun _ ↦ (Pi.single (M := fun _ : Fin m ↦ ℝ) r (1 : ℝ)) q := by
        ext x
        simp [Matrix.updateRow_self]
      rw [hrow]
      exact contDiff_const
    · have hrow : (fun x ↦ ((jacobianMatrix f x * (jacobianMatrix f x)ᵀ).updateRow s
          (Pi.single r (1 : ℝ))) p q) =
          fun x ↦ (jacobianMatrix f x * (jacobianMatrix f x)ᵀ) p q :=
        funext fun x ↦ congrFun (Matrix.updateRow_ne hp) q
      rw [hrow]
      exact hG p q
  have hinv_on : ∀ r s, ContDiffOn ℝ k (fun x ↦
      (jacobianMatrix f x * (jacobianMatrix f x)ᵀ)⁻¹ r s) U := by
    intro r s
    have hdet_ne : ∀ x ∈ U, (jacobianMatrix f x * (jacobianMatrix f x)ᵀ).det ≠ 0 := by
      intro x hx
      exact isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_jacobianMatrix_mul_transpose hx))
    have hinv_det : ContDiffOn ℝ k (fun x ↦
        ((jacobianMatrix f x * (jacobianMatrix f x)ᵀ).det)⁻¹) U :=
      hdet.contDiffOn.inv hdet_ne
    refine (hinv_det.mul (hadj r s).contDiffOn).congr fun x hx ↦ ?_
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have hN_entry : ∀ i j, ContDiffOn ℝ k (fun x ↦ normalProjMatrix f x i j) U := by
    intro i j
    have hsum_on : ContDiffOn ℝ k
        (fun x ↦ ∑ r : Fin m, ∑ s : Fin m,
          jacobianMatrix f x r i * (jacobianMatrix f x * (jacobianMatrix f x)ᵀ)⁻¹ r s *
            jacobianMatrix f x s j) U :=
      ContDiffOn.sum fun r _ ↦ ContDiffOn.sum fun s _ ↦
        ((hJ r i).contDiffOn.mul (hinv_on r s)).mul (hJ s j).contDiffOn
    refine hsum_on.congr fun x hx ↦ ?_
    rw [normalProjMatrix_eq_transpose_mul_inv_mul hx, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hNmat : ContDiffOn ℝ k (normalProjMatrix f) U := by
    have hsum : (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        (normalProjMatrix f x i j) • Matrix.single i j (1 : ℝ)) = normalProjMatrix f := by
      ext x i j
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq', Finset.mem_univ]
    rw [← hsum]
    exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
      (hN_entry i j).smul contDiffOn_const
  let toCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.toEuclideanCLM (𝕜 := ℝ)
        map_add' := map_add _
        map_smul' := fun c A ↦ map_smul _ c A }
  have hfull : ContDiffOn ℝ k (fun x ↦ toCLM (normalProjMatrix f x)) U :=
    toCLM.contDiff.comp_contDiffOn hNmat
  have h_eq : (fun x ↦ toCLM (normalProjMatrix f x)) = normalProj f := by
    ext x : 1
    exact (normalProj_def f x).symm
  rwa [h_eq] at hfull

/-- Smoothness of `T(x) = I - N(x)` on `{x | HasFullRowRankAt f x}` when `f` is `C^{k+1}`. -/
theorem contDiffOn_tangentProj {k : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ (k + 1) f) :
    ContDiffOn ℝ k (tangentProj f) {x | HasFullRowRankAt f x} :=
  contDiffOn_const.sub (contDiffOn_normalProj hf)

/-- The Golub–Pereyra derivative theorem (`\eqref{eq:Nprime}`): when `f` is `C²` and `Df(x)` has
full row rank, `normalProj f` is Fréchet differentiable at `x` with derivative
`normalProjDeriv f x`. -/
theorem hasFDerivAt_normalProj {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f) (hx : HasFullRowRankAt f x) :
    HasFDerivAt (normalProj f) (normalProjDeriv f x) x := by
  have hopen : IsOpen {y | HasFullRowRankAt f y} :=
    isOpen_hasFullRowRankAt (hf.of_le (by norm_num))
  have hc1 : ContDiffOn ℝ 1 (normalProj f) {y | HasFullRowRankAt f y} :=
    contDiffOn_normalProj (k := 1) hf
  have hdiff : DifferentiableAt ℝ (normalProj f) x :=
    (hc1.contDiffAt (hopen.mem_nhds hx)).differentiableAt one_ne_zero
  have hD : HasFDerivAt (normalProj f) (fderiv ℝ (normalProj f) x) x := hdiff.hasFDerivAt
  generalize fderiv ℝ (normalProj f) x = D at hD
  -- Differentiate `N(y) ∘L N(y) = N(y)` at `x`: `D w ∘L N(x) + N(x) ∘L D w = D w`.
  have hcomp_eq : (fun y ↦ (normalProj f y).comp (normalProj f y)) = normalProj f := by
    ext y z : 2
    exact normalProj_apply_normalProj f y z
  have hcomp_deriv := hD.clm_comp hD
  rw [hcomp_eq] at hcomp_deriv
  have hidem : ∀ w z, D w (normalProj f x z) + normalProj f x (D w z) = D w z := by
    intro w z
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun (hcomp_deriv.unique hD) w) z
    simp only [add_apply, ContinuousLinearMap.comp_apply] at h1
    rwa [add_comm] at h1
  -- The `N → N` block vanishes: `N(x) (D w (N(x) z)) = 0`.
  have hNN : ∀ w z, normalProj f x (D w (normalProj f x z)) = 0 := by
    intro w z
    have h1 := congrArg (normalProj f x) (hidem w z)
    rw [map_add, normalProj_apply_normalProj] at h1
    exact add_right_cancel (h1.trans (zero_add _).symm)
  -- The `T → T` block vanishes: `T(x) (D w (T(x) z)) = 0`.
  have hTT : ∀ w z, tangentProj f x (D w (tangentProj f x z)) = 0 := by
    intro w z
    have h1 := hidem w (tangentProj f x z)
    rw [normalProj_apply_tangentProj, map_zero, zero_add] at h1
    have h2 := congrArg (tangentProj f x) h1
    rw [tangentProj_apply_normalProj] at h2
    exact h2.symm
  -- Differentiate `N(y)† = N(y)` at `x`: `(D w)† = D w`.
  let adjL : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n))
      (F := EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap
  have hadj_eq : (adjL ∘ normalProj f) = normalProj f := by
    ext y z : 2
    exact DFunLike.congr_fun (adjoint_normalProj f y) z
  have hadj_deriv := adjL.hasFDerivAt.comp x hD
  rw [hadj_eq] at hadj_deriv
  have hDsymm : ∀ w, (D w).adjoint = D w := by
    intro w
    exact DFunLike.congr_fun (hadj_deriv.unique hD) w
  -- Differentiate `Df(y) (T(y) z) = 0` at `x` to identify the `T → N` block with `N'_⊥(x)[w]`.
  have hTN : ∀ w z, normalProj f x (D w (tangentProj f x z)) = normalProjDerivPerp f x w z := by
    intro w z
    have hDf : HasFDerivAt (fderiv ℝ f) (hessianBilin f x) x :=
      hf.contDiffAt.hasFDerivAt_fderiv le_rfl
    have hTmap : HasFDerivAt (tangentProj f) (-D) x := by
      have hsub :=
        (hasFDerivAt_const (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x).sub hD
      rw [zero_sub] at hsub
      exact hsub
    have hzero : HasFDerivAt (fun y ↦ (fderiv ℝ f y).comp (tangentProj f y))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) x := by
      have h0 : (fun y ↦ (fderiv ℝ f y).comp (tangentProj f y)) = fun _ ↦ 0 :=
        funext fun y ↦ ContinuousLinearMap.ext fun u ↦ fderiv_tangentProj_apply f y u
      rw [h0]
      exact hasFDerivAt_const 0 x
    have hprod := hDf.clm_comp hTmap
    have hJ : ∀ u, fderiv ℝ f x (D w u) = hessianBilin f x w (tangentProj f x u) := by
      intro u
      have heval := DFunLike.congr_fun (DFunLike.congr_fun (hprod.unique hzero) w) u
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        neg_apply, ContinuousLinearMap.flip_apply,
        zero_apply, map_neg] at heval
      exact eq_of_neg_add_eq_zero heval
    have hJT : fderiv ℝ f x (D w (tangentProj f x z)) = hessianBilin f x w (tangentProj f x z) := by
      rw [hJ (tangentProj f x z), tangentProj_apply_tangentProj]
    have hpinv : (jacobianPinv f x).toEuclideanLin
        (fderiv ℝ f x (D w (tangentProj f x z))) =
        normalProj f x (D w (tangentProj f x z)) := by
      rw [← toEuclideanLin_jacobianMatrix_apply, ← LinearMap.comp_apply,
        ← Matrix.toLpLin_mul_same, ← normalProjMatrix_def, ← Matrix.toEuclideanCLM_apply,
        ← normalProj_def]
    rw [normalProjDerivPerp_apply, ← hJT, hpinv]
  -- Deduce the `N → T` block is `(N'_⊥(x)[w])† = N'_∥(x)[w]` by symmetry of `D w`.
  have hNT : ∀ w z, tangentProj f x (D w (normalProj f x z)) = normalProjDerivPar f x w z := by
    intro w z
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [inner_normalProjDerivPar_right, ← hTN w u]
    have hadj1 :=
      ContinuousLinearMap.adjoint_inner_right (tangentProj f x) u (D w (normalProj f x z))
    have hadj2 :=
      ContinuousLinearMap.adjoint_inner_left (D w) (tangentProj f x u) (normalProj f x z)
    have hadj3 :=
      ContinuousLinearMap.adjoint_inner_right (normalProj f x) (D w (tangentProj f x u)) z
    have hT_z : (tangentProj f x).adjoint (D w (normalProj f x z)) =
        tangentProj f x (D w (normalProj f x z)) :=
      DFunLike.congr_fun (adjoint_tangentProj f x) _
    have hD_N : (D w).adjoint (normalProj f x z) = D w (normalProj f x z) :=
      DFunLike.congr_fun (hDsymm w) (normalProj f x z)
    have hN_z : (normalProj f x).adjoint z = normalProj f x z :=
      DFunLike.congr_fun (adjoint_normalProj f x) z
    rw [hT_z] at hadj1
    rw [hD_N] at hadj2
    rw [hN_z] at hadj3
    exact hadj1.trans ((real_inner_comm _ _).trans
      (hadj2.trans ((real_inner_comm _ _).trans hadj3)))
  -- Assemble `D w z = N(x) (D w (T(x) z)) + T(x) (D w (N(x) z))`.
  suffices hDeq : D = normalProjDeriv f x by rwa [← hDeq]
  ext w z : 2
  rw [normalProjDeriv_apply, add_apply, ← hTN w z, ← hNT w z]
  have hz_split : z = tangentProj f x z + normalProj f x z :=
    (tangentProj_apply_add_normalProj_apply f x z).symm
  calc D w z = D w (tangentProj f x z + normalProj f x z) := by rw [← hz_split]
    _ = D w (tangentProj f x z) + D w (normalProj f x z) := map_add _ _ _
    _ = (normalProj f x (D w (tangentProj f x z)) + tangentProj f x (D w (tangentProj f x z))) +
          (normalProj f x (D w (normalProj f x z)) + tangentProj f x (D w (normalProj f x z))) := by
        rw [← add_comm (tangentProj f x _), tangentProj_apply_add_normalProj_apply,
          ← add_comm (tangentProj f x _), tangentProj_apply_add_normalProj_apply]
    _ = normalProj f x (D w (tangentProj f x z)) + tangentProj f x (D w (normalProj f x z)) := by
        rw [hTT w z, hNN w z, add_zero, zero_add]

/-- Fréchet differentiability of `T(x) = I - N(x)` at `x`: `T'(x) = -N'(x)` (`\eqref{eq:T}`,
`\eqref{eq:Nprime}`). -/
theorem hasFDerivAt_tangentProj {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f) (hx : HasFullRowRankAt f x) :
    HasFDerivAt (tangentProj f) (-normalProjDeriv f x) x := by
  have h1 := (hasFDerivAt_const (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x).sub
    (hasFDerivAt_normalProj hf hx)
  rw [zero_sub] at h1
  exact h1

end SmoothnessAndGolubPereyra

section BivariateGaussianExample

/-- Explicit rank-one formula for `N'_⊥(x)[w]` for the bivariate Gaussian log-density
`f(x) = -a x₁² - b x₂²` (`Example 2`, `\label{ex:gaussian}`):
`N'_⊥(x)[w] z = a b ((w₁ x₀ - w₀ x₁) / (a² x₀² + b² x₁²)²) (-b x₁ z₀ + a x₀ z₁) [a x₀, b x₁]ᵀ`. -/
theorem normalProjDerivPerp_gaussianLogDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (w z : EuclideanSpace ℝ (Fin 2)) :
    normalProjDerivPerp (gaussianLogDensity a b) x w z =
      (a * b * ((w 1 * x 0 - w 0 * x 1) / (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) ^ 2) *
        (-b * x 1 * z 0 + a * x 0 * z 1)) •
        WithLp.toLp 2 ![a * x 0, b * x 1] := by
  have hrank : HasFullRowRankAt (gaussianLogDensity a b) x :=
    hasFullRowRankAt_gaussianLogDensity ha hb hx
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hden : a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2 ≠ 0 := by
    rcases hne with hx0 | hx1
    · have : 0 < a ^ 2 * x 0 ^ 2 := by positivity
      have : 0 ≤ b ^ 2 * x 1 ^ 2 := by positivity
      linarith
    · have : 0 ≤ a ^ 2 * x 0 ^ 2 := by positivity
      have : 0 < b ^ 2 * x 1 ^ 2 := by positivity
      linarith
  have hden4 : 4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2 ≠ 0 := by
    have : 4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2 =
        4 * (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) hden
  -- Compute `J(x)` entries explicitly.
  have hJ0 : jacobianMatrix (gaussianLogDensity a b) x 0 0 = -2 * a * x 0 := by
    rw [jacobianMatrix_apply, fderiv_gaussianLogDensity_apply]
    simp [EuclideanSpace.single]
  have hJ1 : jacobianMatrix (gaussianLogDensity a b) x 0 1 = -2 * b * x 1 := by
    rw [jacobianMatrix_apply, fderiv_gaussianLogDensity_apply]
    simp [EuclideanSpace.single]
  -- Compute `(J(x) * J(x)ᵀ)⁻¹ 0 0`.
  have hJJT : (jacobianMatrix (gaussianLogDensity a b) x *
      (jacobianMatrix (gaussianLogDensity a b) x)ᵀ) 0 0 =
      4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
      hJ0, hJ1]
    ring
  have hJJT_inv : (jacobianMatrix (gaussianLogDensity a b) x *
      (jacobianMatrix (gaussianLogDensity a b) x)ᵀ)⁻¹ 0 0 =
      (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ := by
    have hmul := Matrix.mul_nonsing_inv
      (jacobianMatrix (gaussianLogDensity a b) x *
        (jacobianMatrix (gaussianLogDensity a b) x)ᵀ)
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_jacobianMatrix_mul_transpose hrank))
    have h00 := congrFun (congrFun hmul 0) 0
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hJJT,
      Matrix.one_apply_eq] at h00
    exact (inv_eq_of_mul_eq_one_right h00).symm
  -- Compute `J(x)⁺` entries.
  have hpinv0 : jacobianPinv (gaussianLogDensity a b) x 0 0 =
      (-2 * a * x 0) * (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ := by
    rw [jacobianPinv_eq_transpose_mul_inv hrank, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, Fin.default_eq_zero, Matrix.transpose_apply, hJ0, hJJT_inv]
  have hpinv1 : jacobianPinv (gaussianLogDensity a b) x 1 0 =
      (-2 * b * x 1) * (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ := by
    rw [jacobianPinv_eq_transpose_mul_inv hrank, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, Fin.default_eq_zero, Matrix.transpose_apply, hJ1, hJJT_inv]
  -- Compute `T(x) z` components.
  have hNz0 : normalProj (gaussianLogDensity a b) x z 0 =
      (a * x 0 * z 0 + b * x 1 * z 1) * a * x 0 / (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) := by
    rw [normalProj_def, Matrix.toEuclideanCLM_apply]
    change (normalProjMatrix (gaussianLogDensity a b) x *ᵥ z.ofLp) 0 = _
    rw [normalProjMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
      Fin.default_eq_zero, hpinv0, hJ0, hJ1]
    change ((-2 * a * x 0) * (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ * (-2 * a * x 0)) * z 0 +
      ((-2 * a * x 0) * (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ * (-2 * b * x 1)) * z 1 = _
    field_simp [hden, hden4]
    ring
  have hNz1 : normalProj (gaussianLogDensity a b) x z 1 =
      (a * x 0 * z 0 + b * x 1 * z 1) * b * x 1 / (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) := by
    rw [normalProj_def, Matrix.toEuclideanCLM_apply]
    change (normalProjMatrix (gaussianLogDensity a b) x *ᵥ z.ofLp) 1 = _
    rw [normalProjMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
      Fin.default_eq_zero, hpinv1, hJ0, hJ1]
    change ((-2 * b * x 1) * (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ * (-2 * a * x 0)) * z 0 +
      ((-2 * b * x 1) * (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ * (-2 * b * x 1)) * z 1 = _
    field_simp [hden, hden4]
    ring
  have hTz0 : tangentProj (gaussianLogDensity a b) x z 0 =
      b * x 1 * (b * x 1 * z 0 - a * x 0 * z 1) / (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) := by
    rw [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply, hNz0]
    field_simp [hden]
    ring
  have hTz1 : tangentProj (gaussianLogDensity a b) x z 1 =
      -(a * x 0 * (b * x 1 * z 0 - a * x 0 * z 1)) / (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) := by
    rw [tangentProj_def, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply, hNz1]
    field_simp [hden]
    ring
  -- Compute `H(x)[w, u] 0 = -2 * a * w 0 * u 0 - 2 * b * w 1 * u 1`.
  have hH : ∀ u : EuclideanSpace ℝ (Fin 2),
      hessianBilin (gaussianLogDensity a b) x w u 0 =
        -2 * a * w 0 * u 0 - 2 * b * w 1 * u 1 := by
    intro u
    have hfderiv_eq : fderiv ℝ (gaussianLogDensity a b) = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).comp
          ((-2 * a * y 0) • ContinuousLinearMap.proj (R := ℝ) 0 ∘L
              (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap +
           (-2 * b * y 1) • ContinuousLinearMap.proj (R := ℝ) 1 ∘L
              (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap) := by
      ext y : 1
      exact (hasFDerivAt_gaussianLogDensity a b y).fderiv
    have hpi0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).hasFDerivAt
    have hpi1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap).hasFDerivAt
    let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 ∘L
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap)
    let c1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 ∘L
          (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap)
    have hfderiv_eq' : fderiv ℝ (gaussianLogDensity a b) = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (-2 * a * y 0) • c0 + (-2 * b * y 1) • c1 := by
      rw [hfderiv_eq]
      ext y v i
      fin_cases i
      simp [c0, c1, mul_assoc]
    have hhess_der : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (-2 * a * y 0) • c0 + (-2 * b * y 1) • c1) _ x :=
      ((hpi0.const_mul (-2 * a)).smul_const c0).add
        ((hpi1.const_mul (-2 * b)).smul_const c1)
    rw [← hfderiv_eq'] at hhess_der
    rw [hessianBilin_def, hhess_der.fderiv]
    simp [c0, c1, sub_eq_add_neg, mul_assoc, mul_comm]
  -- Combine `J(x)⁺` and `H(x)[w, T(x) z]`.
  ext i
  fin_cases i
  · rw [normalProjDerivPerp_apply]
    change (jacobianPinv (gaussianLogDensity a b) x *ᵥ
      (hessianBilin (gaussianLogDensity a b) x w
        (tangentProj (gaussianLogDensity a b) x z)).ofLp) 0 = _
    rw [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Fin.default_eq_zero, hpinv0]
    change (-2 * a * x 0) * (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ *
      (hessianBilin (gaussianLogDensity a b) x w
        (tangentProj (gaussianLogDensity a b) x z)) 0 = _
    rw [hH, hTz0, hTz1]
    simp only [PiLp.smul_apply, Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul]
    field_simp [hden, hden4]
    ring
  · rw [normalProjDerivPerp_apply]
    change (jacobianPinv (gaussianLogDensity a b) x *ᵥ
      (hessianBilin (gaussianLogDensity a b) x w
        (tangentProj (gaussianLogDensity a b) x z)).ofLp) 1 = _
    rw [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
      Fin.default_eq_zero, hpinv1]
    change (-2 * b * x 1) * (4 * a ^ 2 * x 0 ^ 2 + 4 * b ^ 2 * x 1 ^ 2)⁻¹ *
      (hessianBilin (gaussianLogDensity a b) x w
        (tangentProj (gaussianLogDensity a b) x z)) 0 = _
    rw [hH, hTz0, hTz1]
    simp only [PiLp.smul_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
    field_simp [hden, hden4]
    ring

/-- Explicit rank-one transpose formula for `N'_∥(x)[w]` for the bivariate Gaussian log-density
`f(x) = -a x₁² - b x₂²` (`Example 2`, `\label{ex:gaussian}`):
`N'_∥(x)[w] z = a b ((w₁ x₀ - w₀ x₁) / (a² x₀² + b² x₁²)²) (a x₀ z₀ + b x₁ z₁) [-b x₁, a x₀]ᵀ`. -/
theorem normalProjDerivPar_gaussianLogDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (w z : EuclideanSpace ℝ (Fin 2)) :
    normalProjDerivPar (gaussianLogDensity a b) x w z =
      (a * b * ((w 1 * x 0 - w 0 * x 1) / (a ^ 2 * x 0 ^ 2 + b ^ 2 * x 1 ^ 2) ^ 2) *
        (a * x 0 * z 0 + b * x 1 * z 1)) •
        WithLp.toLp 2 ![-b * x 1, a * x 0] := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_normalProjDerivPar_right, normalProjDerivPerp_gaussianLogDensity ha hb hx w u]
  simp only [PiLp.inner_apply, PiLp.smul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

end BivariateGaussianExample

end Papers.arxiv_2502_10199
