module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Placidi, Anil Misra, Gabriele La
   Valle, Casey Rodriguez, "Revised identification of strain gradient elastic parameters",
   arXiv:2506.14932 (v1), https://arxiv.org/abs/2506.14932. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Granular Micromechanics Kinematics: Christoffel Identity and Projections

Formalization of Sections 2–3 of Placidi, Misra, La Valle, and Rodriguez,
*Revised identification of strain gradient elastic parameters* (`arXiv:2506.14932v1`), over
`EuclideanSpace ℝ ι` under standard Lean axioms.

## Main declarations

- Continuum second-gradient calculus at `X : EuclideanSpace ℝ ι` for `ContDiffAt ℝ 2 χ X`:
  `partialDeriv`, `deformationGradDeriv`, `greenStVenantDeriv`, `deformationGradDeriv_symm`,
  `greenStVenantDeriv_eq`, `greenStVenantDeriv_symm`, `placementGradProd`,
  `christoffelStrainGrad`, `placementGradProd_symm`, `placementGradProd_eq_christoffelStrainGrad`.
- Objective relative displacement and projections: `objRelDisp`, `normalDisp`, `tangentDisp`,
  `objRelDisp_eq_christoffel`, `normalDisp_objRelDisp_eq`, `normalDisp_objRelDisp_sq_eq`,
  `tangentDisp_eq_sub_two_normalDisp`, `tangentDisp_normSq_eq`, `objRelDisp_normSq_eq`,
  `tangentDisp_normSq_symmetrized`.
- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `samplePlacement`, `samplePoint`,
  `sampleDir`, `nonvacuity_witness_fin2`.

## Source correspondence

- `ZAMM_correction_paper_am.tex` lines 103–346 (Sections 2–3).
- In the $L^3$ term of `tangentDisp_normSq_symmetrized` (eq. (18), lines 319, 329, 340), the
  contracted orientation factor uses bound summation index `h` in place of the source typo `c`.
-/

public section

namespace Papers.arxiv_2506_14932

section ContinuumCalculus

variable {ι : Type*}

/-- Directional partial derivative of `f : EuclideanSpace ℝ ι → ℝ` along coordinate `h`. -/
noncomputable def partialDeriv [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (X : EuclideanSpace ℝ ι) (h : ι) : ℝ :=
  fderiv ℝ f X (EuclideanSpace.single h 1)

theorem partialDeriv_def [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (X : EuclideanSpace ℝ ι) :
    partialDeriv f X = fun h ↦ fderiv ℝ f X (EuclideanSpace.single h 1) := by rfl

@[simp, grind =]
theorem partialDeriv_apply [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    (X : EuclideanSpace ℝ ι) (h : ι) :
    partialDeriv f X h = fderiv ℝ f X (EuclideanSpace.single h 1) := by rfl

/-- Spatial partial derivative of `Matrix.deformationMatrix χ · a b` in direction `c`. -/
noncomputable def deformationGradDeriv [Fintype ι] [DecidableEq ι]
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) (a b c : ι) : ℝ :=
  partialDeriv (fun Y ↦ Matrix.deformationMatrix χ Y a b) X c

theorem deformationGradDeriv_def [Fintype ι] [DecidableEq ι]
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) :
    deformationGradDeriv χ X =
      fun a b c ↦ partialDeriv (fun Y ↦ Matrix.deformationMatrix χ Y a b) X c := by rfl

@[simp, grind =]
theorem deformationGradDeriv_apply [Fintype ι] [DecidableEq ι]
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) (a b c : ι) :
    deformationGradDeriv χ X a b c =
      fderiv ℝ (fun Y ↦ Matrix.deformationMatrix χ Y a b) X
        (EuclideanSpace.single c 1) := by rfl

/-- Spatial partial derivative of `Matrix.greenStVenant (Matrix.deformationMatrix χ ·) i j`
along coordinate `h`. -/
noncomputable def greenStVenantDeriv [Fintype ι] [DecidableEq ι]
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) (i j h : ι) : ℝ :=
  partialDeriv (fun Y ↦ Matrix.greenStVenant (Matrix.deformationMatrix χ Y) i j) X h

theorem greenStVenantDeriv_def [Fintype ι] [DecidableEq ι]
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) :
    greenStVenantDeriv χ X = fun i j h ↦
      partialDeriv (fun Y ↦ Matrix.greenStVenant (Matrix.deformationMatrix χ Y) i j) X h := by
  rfl

@[simp, grind =]
theorem greenStVenantDeriv_apply [Fintype ι] [DecidableEq ι]
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (X : EuclideanSpace ℝ ι) (i j h : ι) :
    greenStVenantDeriv χ X i j h =
      fderiv ℝ (fun Y ↦ (1 / 2 : ℝ) *
        ((∑ k : ι, Matrix.deformationMatrix χ Y k i * Matrix.deformationMatrix χ Y k j) -
          (1 : Matrix ι ι ℝ) i j)) X (EuclideanSpace.single h 1) := by
  simp only [greenStVenantDeriv_def, partialDeriv_apply, Matrix.greenStVenant_apply]

private lemma deformationMatrix_entry_eq [Fintype ι] [DecidableEq ι]
    (χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Y : EuclideanSpace ℝ ι) (a b : ι) :
    Matrix.deformationMatrix χ Y a b = (fderiv ℝ χ Y (EuclideanSpace.single b 1)) a := by
  have hmv := congrArg (fun v : EuclideanSpace ℝ ι ↦ v a)
    (Matrix.deformationMatrix_mulVec χ Y (EuclideanSpace.single b 1))
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, PiLp.ofLp_single] at hmv
  simp only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply] at hmv
  exact hmv

private lemma hasFDerivAt_deformationMatrix_entry [Fintype ι] [DecidableEq ι]
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : ContDiffAt ℝ 2 χ X) (a b : ι) :
    HasFDerivAt (fun Y ↦ Matrix.deformationMatrix χ Y a b)
      ((EuclideanSpace.proj (𝕜 := ℝ) a).comp
        ((fderiv ℝ (fderiv ℝ χ) X).flip (EuclideanSpace.single b 1))) X := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ χ) X :=
    (hχ.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have heval : HasFDerivAt (fun Y ↦ fderiv ℝ χ Y (EuclideanSpace.single b 1))
      ((fderiv ℝ (fderiv ℝ χ) X).flip (EuclideanSpace.single b 1)) X := by
    simpa only [fderiv_const, ContinuousLinearMap.comp_zero, zero_add] using
      hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single b (1 : ℝ)) X)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp X heval).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Y ↦ deformationMatrix_entry_eq χ Y a b)

private lemma deformationGradDeriv_eq_sndFDeriv [Fintype ι] [DecidableEq ι]
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : ContDiffAt ℝ 2 χ X) (a b c : ι) :
    deformationGradDeriv χ X a b c =
      (fderiv ℝ (fderiv ℝ χ) X (EuclideanSpace.single c 1) (EuclideanSpace.single b 1)) a := by
  rw [deformationGradDeriv_apply, (hasFDerivAt_deformationMatrix_entry hχ a b).fderiv]; rfl

/-- Symmetry of mixed second spatial partial derivatives of the deformation gradient for `C²`
placements. -/
theorem deformationGradDeriv_symm [Fintype ι] [DecidableEq ι]
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : ContDiffAt ℝ 2 χ X) (a b c : ι) :
    deformationGradDeriv χ X a b c = deformationGradDeriv χ X a c b := by
  rw [deformationGradDeriv_eq_sndFDeriv hχ a b c, deformationGradDeriv_eq_sndFDeriv hχ a c b]
  exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v a)
    ((hχ.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single c 1) (EuclideanSpace.single b 1))

/-- Product-rule formula for the partial derivatives of the Green–St. Venant strain tensor. -/
theorem greenStVenantDeriv_eq [Fintype ι] [DecidableEq ι]
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : ContDiffAt ℝ 2 χ X) (i j h : ι) :
    greenStVenantDeriv χ X i j h =
      (1 / 2 : ℝ) * ∑ k : ι,
        (deformationGradDeriv χ X k i h * Matrix.deformationMatrix χ X k j +
          Matrix.deformationMatrix χ X k i * deformationGradDeriv χ X k j h) := by
  have hterm : ∀ k ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun Y ↦ Matrix.deformationMatrix χ Y k i * Matrix.deformationMatrix χ Y k j)
        (Matrix.deformationMatrix χ X k i •
            fderiv ℝ (fun Y ↦ Matrix.deformationMatrix χ Y k j) X +
          Matrix.deformationMatrix χ X k j •
            fderiv ℝ (fun Y ↦ Matrix.deformationMatrix χ Y k i) X) X := fun k _ ↦
    (hasFDerivAt_deformationMatrix_entry hχ k i).differentiableAt.hasFDerivAt.fun_mul
      (hasFDerivAt_deformationMatrix_entry hχ k j).differentiableAt.hasFDerivAt
  have hmul : HasFDerivAt
      (fun Y ↦ (1 / 2 : ℝ) *
        ((∑ k : ι, Matrix.deformationMatrix χ Y k i * Matrix.deformationMatrix χ Y k j) -
          (1 : Matrix ι ι ℝ) i j))
      ((1 / 2 : ℝ) • ∑ k : ι,
        (Matrix.deformationMatrix χ X k i •
            fderiv ℝ (fun Y ↦ Matrix.deformationMatrix χ Y k j) X +
          Matrix.deformationMatrix χ X k j •
            fderiv ℝ (fun Y ↦ Matrix.deformationMatrix χ Y k i) X)) X :=
    ((HasFDerivAt.fun_sum hterm).sub_const ((1 : Matrix ι ι ℝ) i j)).const_mul (1 / 2 : ℝ)
  rw [greenStVenantDeriv_apply, hmul.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, deformationGradDeriv_apply]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Symmetry of the spatial derivatives of `Matrix.greenStVenant` in its tensor indices. -/
theorem greenStVenantDeriv_symm [Fintype ι] [DecidableEq ι]
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : ContDiffAt ℝ 2 χ X) (i j h : ι) :
    greenStVenantDeriv χ X i j h = greenStVenantDeriv χ X j i h := by
  rw [greenStVenantDeriv_eq hχ i j h, greenStVenantDeriv_eq hχ j i h]
  exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Third-order placement gradient contraction `H_{ibc} = ∑ a, F_{ai} dF_{abc}`. -/
def placementGradProd [Fintype ι] (F : Matrix ι ι ℝ) (dF : ι → ι → ι → ℝ) (i b c : ι) : ℝ :=
  ∑ a : ι, F a i * dF a b c

theorem placementGradProd_def [Fintype ι] (F : Matrix ι ι ℝ) (dF : ι → ι → ι → ℝ) :
    placementGradProd F dF = fun i b c ↦ ∑ a : ι, F a i * dF a b c := by rfl

@[simp, grind =]
theorem placementGradProd_apply [Fintype ι] (F : Matrix ι ι ℝ) (dF : ι → ι → ι → ℝ)
    (i b c : ι) :
    placementGradProd F dF i b c = ∑ a : ι, F a i * dF a b c := by rfl

/-- Christoffel-type strain gradient combination `G_{ib,c} + G_{ic,b} - G_{bc,i}`. -/
def christoffelStrainGrad (dG : ι → ι → ι → ℝ) (i b c : ι) : ℝ :=
  dG i b c + dG i c b - dG b c i

theorem christoffelStrainGrad_def (dG : ι → ι → ι → ℝ) :
    christoffelStrainGrad dG = fun i b c ↦ dG i b c + dG i c b - dG b c i := by rfl

@[simp, grind =]
theorem christoffelStrainGrad_apply (dG : ι → ι → ι → ℝ) (i b c : ι) :
    christoffelStrainGrad dG i b c = dG i b c + dG i c b - dG b c i := by rfl

/-- Symmetry of `placementGradProd` when `dF` is symmetric in its last two indices. -/
theorem placementGradProd_symm_of_symm [Fintype ι] (F : Matrix ι ι ℝ) {dF : ι → ι → ι → ℝ}
    {b c : ι} (hdF : ∀ a : ι, dF a b c = dF a c b) (i : ι) :
    placementGradProd F dF i b c = placementGradProd F dF i c b := by
  simp only [placementGradProd_apply]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hdF a]

/-- Symmetry of `placementGradProd` for a `C²` placement map. -/
theorem placementGradProd_symm [Fintype ι] [DecidableEq ι]
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : ContDiffAt ℝ 2 χ X) (i b c : ι) :
    placementGradProd (Matrix.deformationMatrix χ X) (deformationGradDeriv χ X) i b c =
      placementGradProd (Matrix.deformationMatrix χ X) (deformationGradDeriv χ X) i c b :=
  placementGradProd_symm_of_symm _ (fun a ↦ deformationGradDeriv_symm hχ a b c) i

/-- Christoffel identity expressing `Fᵀ (∇ F)` via derivatives of Green–St. Venant strain. -/
theorem placementGradProd_eq_christoffelStrainGrad [Fintype ι] [DecidableEq ι]
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : ContDiffAt ℝ 2 χ X) (i b c : ι) :
    placementGradProd (Matrix.deformationMatrix χ X) (deformationGradDeriv χ X) i b c =
      christoffelStrainGrad (greenStVenantDeriv χ X) i b c := by
  rw [christoffelStrainGrad_apply, greenStVenantDeriv_eq hχ i b c,
    greenStVenantDeriv_eq hχ i c b, greenStVenantDeriv_eq hχ b c i, placementGradProd_apply,
    ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deformationGradDeriv_symm hχ k c i, deformationGradDeriv_symm hχ k b i,
    deformationGradDeriv_symm hχ k c b]
  ring

end ContinuumCalculus

section ProjectionsAndExpansions

variable {ι : Type*}

/-- Grain-pair objective relative displacement `u^{np}_i` in orientation `c` and spacing `L`. -/
noncomputable def objRelDisp [Fintype ι] (G : Matrix ι ι ℝ) (H : ι → ι → ι → ℝ) (L : ℝ)
    (c : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  2 * (∑ j : ι, G i j * c j) * L + (L ^ 2 / 2) * ∑ b : ι, ∑ k : ι, H i b k * c k * c b

theorem objRelDisp_def [Fintype ι] (G : Matrix ι ι ℝ) (H : ι → ι → ι → ℝ) (L : ℝ)
    (c : EuclideanSpace ℝ ι) :
    objRelDisp G H L c = fun i ↦
      2 * (∑ j : ι, G i j * c j) * L +
        (L ^ 2 / 2) * ∑ b : ι, ∑ k : ι, H i b k * c k * c b := by rfl

@[simp, grind =]
theorem objRelDisp_apply [Fintype ι] (G : Matrix ι ι ℝ) (H : ι → ι → ι → ℝ) (L : ℝ)
    (c : EuclideanSpace ℝ ι) (i : ι) :
    objRelDisp G H L c i =
      2 * (∑ j : ι, G i j * c j) * L +
        (L ^ 2 / 2) * ∑ b : ι, ∑ k : ι, H i b k * c k * c b := by rfl

/-- Scalar normal displacement `u_η = (1 / 2) * ∑ i, u_i c_i`. -/
noncomputable def normalDisp [Fintype ι] (u : ι → ℝ) (c : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, u i * c i

theorem normalDisp_def [Fintype ι] (u : ι → ℝ) :
    normalDisp u = fun c ↦ (1 / 2 : ℝ) * ∑ i : ι, u i * c i := by rfl

@[simp, grind =]
theorem normalDisp_apply [Fintype ι] (u : ι → ℝ) (c : EuclideanSpace ℝ ι) :
    normalDisp u c = (1 / 2 : ℝ) * ∑ i : ι, u i * c i := by rfl

/-- Tangential displacement vector `u_{τ i} = u_i - (∑ j, u_j c_j) c_i`. -/
def tangentDisp [Fintype ι] (u : ι → ℝ) (c : EuclideanSpace ℝ ι) (i : ι) : ℝ :=
  u i - (∑ j : ι, u j * c j) * c i

theorem tangentDisp_def [Fintype ι] (u : ι → ℝ) (c : EuclideanSpace ℝ ι) :
    tangentDisp u c = fun i ↦ u i - (∑ j : ι, u j * c j) * c i := by rfl

@[simp, grind =]
theorem tangentDisp_apply [Fintype ι] (u : ι → ℝ) (c : EuclideanSpace ℝ ι) (i : ι) :
    tangentDisp u c i = u i - (∑ j : ι, u j * c j) * c i := by rfl

/-- Objective relative displacement expressed in terms of `G` and strain gradients `dG`. -/
theorem objRelDisp_eq_christoffel [Fintype ι] (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ) (L : ℝ)
    (c : EuclideanSpace ℝ ι) (i : ι) :
    objRelDisp G (christoffelStrainGrad dG) L c i =
      2 * (∑ j : ι, G i j * c j) * L +
        (L ^ 2 / 2) * ∑ b : ι, ∑ k : ι, (dG i b k + dG i k b - dG b k i) * c k * c b := by
  simp only [objRelDisp_apply, christoffelStrainGrad_apply]

/-- Objective relative displacement for a `C²` placement via the Christoffel identity. -/
theorem objRelDisp_contDiffAt_eq_christoffel [Fintype ι] [DecidableEq ι]
    {χ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {X : EuclideanSpace ℝ ι}
    (hχ : ContDiffAt ℝ 2 χ X) (L : ℝ) (c : EuclideanSpace ℝ ι) (i : ι) :
    objRelDisp (Matrix.greenStVenant (Matrix.deformationMatrix χ X))
        (placementGradProd (Matrix.deformationMatrix χ X) (deformationGradDeriv χ X)) L c i =
      objRelDisp (Matrix.greenStVenant (Matrix.deformationMatrix χ X))
        (christoffelStrainGrad (greenStVenantDeriv χ X)) L c i := by
  simp only [objRelDisp_apply, placementGradProd_eq_christoffelStrainGrad hχ]

/-- Expanded formula for the normal projection of the objective relative displacement. -/
theorem normalDisp_objRelDisp_eq [Fintype ι] (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ) (L : ℝ)
    (c : EuclideanSpace ℝ ι) :
    normalDisp (objRelDisp G (christoffelStrainGrad dG) L c) c =
      L * ∑ i : ι, ∑ j : ι, G i j * c i * c j +
        (L ^ 2 / 4) * ∑ i : ι, ∑ j : ι, ∑ h : ι, dG i j h * c i * c j * c h := by
  have h13 : ∑ i : ι, ∑ b : ι, ∑ k : ι, dG b k i * c k * c b * c i =
      ∑ i : ι, ∑ b : ι, ∑ k : ι, dG i b k * c k * c b * c i := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i : ι, ∑ b : ι, ∑ k : ι, dG i k b * c k * c b * c i =
      ∑ i : ι, ∑ j : ι, ∑ h : ι, dG i j h * c i * c j * c h := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin : ∑ i : ι, 2 * (∑ j : ι, G i j * c j) * L * c i =
      2 * L * ∑ i : ι, ∑ j : ι, G i j * c i * c j := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp : ∀ f : ι → ι → ι → ℝ,
      ∑ i : ι, (L ^ 2 / 2 * ∑ b : ι, ∑ k : ι, f i b k * c k * c b) * c i =
        (L ^ 2 / 2) * ∑ i : ι, ∑ b : ι, ∑ k : ι, f i b k * c k * c b * c i := fun f ↦ by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad : ∑ i : ι, (L ^ 2 / 2 * ∑ b : ι, ∑ k : ι,
        (dG i b k + dG i k b - dG b k i) * c k * c b) * c i =
      (L ^ 2 / 2) * ∑ i : ι, ∑ j : ι, ∑ h : ι, dG i j h * c i * c j * c h := by
    have hsplit : ∀ i : ι, (L ^ 2 / 2 * ∑ b : ι, ∑ k : ι,
          (dG i b k + dG i k b - dG b k i) * c k * c b) * c i =
        (L ^ 2 / 2 * ∑ b : ι, ∑ k : ι, dG i b k * c k * c b) * c i +
        (L ^ 2 / 2 * ∑ b : ι, ∑ k : ι, dG i k b * c k * c b) * c i -
        (L ^ 2 / 2 * ∑ b : ι, ∑ k : ι, dG b k i * c k * c b) * c i := fun i ↦ by
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hp dG, hp (fun i b k ↦ dG i k b), hp (fun i b k ↦ dG b k i), h13, h2]; ring
  simp only [normalDisp_apply, objRelDisp_apply, christoffelStrainGrad_apply, add_mul,
    Finset.sum_add_distrib]
  rw [hlin, hquad]; ring

/-- Expansion of the squared normal displacement `u_η²` in powers of `L`. -/
theorem normalDisp_objRelDisp_sq_eq [Fintype ι] (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ)
    (L : ℝ) (c : EuclideanSpace ℝ ι) :
    (normalDisp (objRelDisp G (christoffelStrainGrad dG) L c) c) ^ 2 =
      L ^ 2 * ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι,
        G i j * G a b * c i * c j * c a * c b +
      (L ^ 3 / 2) * ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι, ∑ k : ι,
        G i j * dG a b k * c i * c j * c a * c b * c k +
      (L ^ 4 / 16) * ∑ i : ι, ∑ j : ι, ∑ h : ι, ∑ a : ι, ∑ b : ι, ∑ k : ι,
        dG i j h * dG a b k * c i * c j * c h * c a * c b * c k := by
  rw [normalDisp_objRelDisp_eq]
  set s₁ := ∑ i : ι, ∑ j : ι, G i j * c i * c j
  set s₂ := ∑ i : ι, ∑ j : ι, ∑ h : ι, dG i j h * c i * c j * c h
  have h1 : s₁ * s₁ = ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι,
      G i j * G a b * c i * c j * c a * c b := by
    simp only [s₁]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : s₁ * s₂ = ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι, ∑ k : ι,
      G i j * dG a b k * c i * c j * c a * c b * c k := by
    simp only [s₁, s₂]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : s₂ * s₂ = ∑ i : ι, ∑ j : ι, ∑ h : ι, ∑ a : ι, ∑ b : ι, ∑ k : ι,
      dG i j h * dG a b k * c i * c j * c h * c a * c b * c k := by
    simp only [s₂]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have ha : (L * s₁ + L ^ 2 / 4 * s₂) ^ 2 =
      L ^ 2 * (s₁ * s₁) + (L ^ 3 / 2) * (s₁ * s₂) + (L ^ 4 / 16) * (s₂ * s₂) := by ring
  rw [ha, h1, h2, h3]

/-- Tangential displacement expressed via `u_η`: `u_{τ i} = u_i - 2 u_η c_i`. -/
theorem tangentDisp_eq_sub_two_normalDisp [Fintype ι] (u : ι → ℝ) (c : EuclideanSpace ℝ ι)
    (i : ι) :
    tangentDisp u c i = u i - 2 * normalDisp u c * c i := by
  simp only [tangentDisp_apply, normalDisp_apply]; ring

/-- Pythagorean identity for tangential and normal projections on unit orientations `‖c‖ = 1`. -/
theorem tangentDisp_normSq_eq [Fintype ι] {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) (u : ι → ℝ) :
    ∑ i : ι, (tangentDisp u c i) ^ 2 = ∑ i : ι, (u i) ^ 2 - 4 * (normalDisp u c) ^ 2 := by
  have hcnorm : ∑ i : ι, (c i) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hc, one_pow]
  have hsum : ∑ i : ι, u i * c i = 2 * normalDisp u c := by simp only [normalDisp_apply]; ring
  calc
    ∑ i : ι, (tangentDisp u c i) ^ 2
        = ∑ i : ι, ((u i) ^ 2 - 4 * normalDisp u c * (u i * c i) +
            4 * (normalDisp u c) ^ 2 * (c i) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [tangentDisp_eq_sub_two_normalDisp]; ring
    _ = ∑ i : ι, (u i) ^ 2 - 4 * normalDisp u c * ∑ i : ι, u i * c i +
          4 * (normalDisp u c) ^ 2 * ∑ i : ι, (c i) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = ∑ i : ι, (u i) ^ 2 - 4 * (normalDisp u c) ^ 2 := by rw [hsum, hcnorm]; ring

private lemma sum_delta_inner [Fintype ι] [DecidableEq ι] (a : ι) (g : ι → ℝ) :
    ∑ i : ι, (1 : Matrix ι ι ℝ) i a * g i = g a := by simp [Matrix.one_apply]

private lemma sum_delta3 [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ h : ι, (1 : Matrix ι ι ℝ) i a * f i j h = ∑ j : ι, ∑ h : ι, f a j h := by
  have hp : ∀ i : ι, ∑ j : ι, ∑ h : ι, (1 : Matrix ι ι ℝ) i a * f i j h =
      (1 : Matrix ι ι ℝ) i a * ∑ j : ι, ∑ h : ι, f i j h := fun _ ↦ by
    simp only [Finset.mul_sum]
  simp_rw [hp, sum_delta_inner]

private lemma objRelDisp_part_eq [Fintype ι] (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ) (L : ℝ)
    (c : EuclideanSpace ℝ ι) (i : ι) :
    objRelDisp G (christoffelStrainGrad dG) L c i =
      2 * L * (∑ b : ι, G i b * c b) +
        (L ^ 2 / 2) * ∑ b : ι, ∑ c' : ι, (2 * dG i b c' - dG b c' i) * c c' * c b := by
  have hswap : ∑ b : ι, ∑ k : ι, dG i k b * c k * c b =
      ∑ b : ι, ∑ k : ι, dG i b k * c k * c b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ b : ι, ∑ k : ι, (dG i b k + dG i k b - dG b k i) * c k * c b =
      ∑ b : ι, ∑ c' : ι, (2 * dG i b c' - dG b c' i) * c c' * c b := by
    have hsplit : ∑ b : ι, ∑ k : ι, (dG i b k + dG i k b - dG b k i) * c k * c b =
        ∑ b : ι, ∑ k : ι, dG i b k * c k * c b + ∑ b : ι, ∑ k : ι, dG i k b * c k * c b -
          ∑ b : ι, ∑ k : ι, dG b k i * c k * c b := by
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hdouble :
        ∑ b : ι, ∑ k : ι, dG i b k * c k * c b + ∑ b : ι, ∑ k : ι, dG i b k * c k * c b -
          ∑ b : ι, ∑ k : ι, dG b k i * c k * c b =
        ∑ b : ι, ∑ c' : ι, (2 * dG i b c' - dG b c' i) * c c' * c b := by
      symm; simp only [sub_mul, Finset.sum_sub_distrib]; refine congrArg (· - _) ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hswap, hdouble]
  rw [objRelDisp_eq_christoffel, h2]; ring

private lemma objRelDisp_L2_rhs [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) :
    ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι,
        G a b * G i j * ((1 : Matrix ι ι ℝ) i a * c b * c j) =
      ∑ i : ι, (∑ b : ι, G i b * c b) ^ 2 := by
  have hcol : ∀ a b : ι, ∑ i : ι, ∑ j : ι,
      G a b * G i j * ((1 : Matrix ι ι ℝ) i a * c b * c j) =
      ∑ j : ι, G a b * G a j * c b * c j := fun a b ↦ by
    have hp : ∀ i : ι, ∑ j : ι, G a b * G i j * ((1 : Matrix ι ι ℝ) i a * c b * c j) =
        (1 : Matrix ι ι ℝ) i a * ∑ j : ι, G a b * G i j * c b * c j := fun _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hp, sum_delta_inner]
  simp_rw [hcol]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma objRelDisp_L3_rhs [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (dG : ι → ι → ι → ℝ) (c : EuclideanSpace ℝ ι) :
    ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, G a b * dG i j h *
        (2 * (1 : Matrix ι ι ℝ) i a * c b * c h * c j -
          (1 : Matrix ι ι ℝ) h a * c b * c j * c i) =
      ∑ i : ι, (∑ b : ι, G i b * c b) *
        (∑ j : ι, ∑ h : ι, (2 * dG i j h - dG j h i) * c h * c j) := by
  have ht1 : ∀ a b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
      G a b * dG i j h * (2 * (1 : Matrix ι ι ℝ) i a * c b * c h * c j) =
      ∑ j : ι, ∑ h : ι, 2 * G a b * dG a j h * c b * c h * c j := fun a b ↦ by
    have hp : ∑ i : ι, ∑ j : ι, ∑ h : ι,
          G a b * dG i j h * (2 * (1 : Matrix ι ι ℝ) i a * c b * c h * c j) =
        ∑ i : ι, ∑ j : ι, ∑ h : ι,
          (1 : Matrix ι ι ℝ) i a * (2 * G a b * dG i j h * c b * c h * c j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hp, sum_delta3]
  have ht2 : ∀ a b i j : ι,
      ∑ h : ι, G a b * dG i j h * ((1 : Matrix ι ι ℝ) h a * c b * c j * c i) =
      G a b * dG i j a * c b * c j * c i := fun a b i j ↦ by
    have hp : ∀ h : ι, G a b * dG i j h * ((1 : Matrix ι ι ℝ) h a * c b * c j * c i) =
        (1 : Matrix ι ι ℝ) h a * (G a b * dG i j h * c b * c j * c i) := fun _ ↦ by ring
    simp_rw [hp, sum_delta_inner]
  simp only [mul_sub, Finset.sum_sub_distrib]; simp_rw [ht1, ht2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma objRelDisp_L4_rhs [Fintype ι] [DecidableEq ι] (dG : ι → ι → ι → ℝ)
    (c : EuclideanSpace ℝ ι) :
    ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, dG a b c' * dG i j h *
        (4 * (1 : Matrix ι ι ℝ) i a * c c' * c b * c h * c j -
          2 * (1 : Matrix ι ι ℝ) h a * c c' * c b * c j * c i -
          2 * (1 : Matrix ι ι ℝ) i c' * c b * c a * c h * c j +
          (1 : Matrix ι ι ℝ) h c' * c b * c a * c j * c i) =
      ∑ i : ι, (∑ b : ι, ∑ c' : ι, (2 * dG i b c' - dG b c' i) * c c' * c b) *
        (∑ j : ι, ∑ h : ι, (2 * dG i j h - dG j h i) * c h * c j) := by
  have ht1 : ∀ a b c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
      dG a b c' * dG i j h * (4 * (1 : Matrix ι ι ℝ) i a * c c' * c b * c h * c j) =
      ∑ j : ι, ∑ h : ι, 4 * dG a b c' * dG a j h * c c' * c b * c h * c j := fun a b c' ↦ by
    have h := sum_delta3 a (fun i j h ↦ 4 * dG a b c' * dG i j h * c c' * c b * c h * c j)
    convert h using 4; ring
  have hc2 : ∀ a b c' i j : ι, ∑ h : ι,
      dG a b c' * dG i j h * (2 * (1 : Matrix ι ι ℝ) h a * c c' * c b * c j * c i) =
      2 * dG a b c' * dG i j a * c c' * c b * c j * c i := fun a b c' i j ↦ by
    have hp : ∀ h : ι,
        dG a b c' * dG i j h * (2 * (1 : Matrix ι ι ℝ) h a * c c' * c b * c j * c i) =
        (1 : Matrix ι ι ℝ) h a * (2 * dG a b c' * dG i j h * c c' * c b * c j * c i) := fun _ ↦ by
      ring
    simp_rw [hp, sum_delta_inner]
  have ht3 : ∀ a b c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
      dG a b c' * dG i j h * (2 * (1 : Matrix ι ι ℝ) i c' * c b * c a * c h * c j) =
      ∑ j : ι, ∑ h : ι, 2 * dG a b c' * dG c' j h * c b * c a * c h * c j := fun a b c' ↦ by
    have h := sum_delta3 c' (fun i j h ↦ 2 * dG a b c' * dG i j h * c b * c a * c h * c j)
    convert h using 4; ring
  have ht4 : ∀ a b c' i j : ι, ∑ h : ι,
      dG a b c' * dG i j h * ((1 : Matrix ι ι ℝ) h c' * c b * c a * c j * c i) =
      dG a b c' * dG i j c' * c b * c a * c j * c i := fun a b c' i j ↦ by
    have hp : ∀ h : ι, dG a b c' * dG i j h * ((1 : Matrix ι ι ℝ) h c' * c b * c a * c j * c i) =
        (1 : Matrix ι ι ℝ) h c' * (dG a b c' * dG i j h * c b * c a * c j * c i) :=
      fun _ ↦ by ring
    simp_rw [hp, sum_delta_inner]
  have hm1 : ∀ f : ι → ι → ι → ι → ι → ℝ,
      (∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ j : ι, ∑ h : ι, f a b c' j h) =
        ∑ c' : ι, ∑ a : ι, ∑ b : ι, ∑ j : ι, ∑ h : ι, f a b c' j h := fun f ↦ by
    have hm : ∀ a : ι, ∑ b : ι, ∑ c' : ι, ∑ j : ι, ∑ h : ι, f a b c' j h =
        ∑ c' : ι, ∑ b : ι, ∑ j : ι, ∑ h : ι, f a b c' j h := fun a ↦ Finset.sum_comm
    simp_rw [hm]; exact Finset.sum_comm
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [ht1, hc2, ht3, ht4]
  rw [hm1 (fun a b c' j h ↦ 2 * dG a b c' * dG c' j h * c b * c a * c h * c j),
    hm1 (fun a b c' j h ↦ dG a b c' * dG j h c' * c b * c a * c h * c j)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact Kronecker-delta expansion of the squared norm `‖u^{np}‖²`. -/
theorem objRelDisp_normSq_eq [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (dG : ι → ι → ι → ℝ)
    (L : ℝ) (c : EuclideanSpace ℝ ι) :
    ∑ i : ι, (objRelDisp G (christoffelStrainGrad dG) L c i) ^ 2 =
      4 * L ^ 2 * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι,
        G a b * G i j * ((1 : Matrix ι ι ℝ) i a * c b * c j) +
      2 * L ^ 3 * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        G a b * dG i j h *
          (2 * (1 : Matrix ι ι ℝ) i a * c b * c h * c j -
            (1 : Matrix ι ι ℝ) h a * c b * c j * c i) +
      (L ^ 4 / 4) * ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        dG a b c' * dG i j h *
          (4 * (1 : Matrix ι ι ℝ) i a * c c' * c b * c h * c j -
            2 * (1 : Matrix ι ι ℝ) h a * c c' * c b * c j * c i -
            2 * (1 : Matrix ι ι ℝ) i c' * c b * c a * c h * c j +
            (1 : Matrix ι ι ℝ) h c' * c b * c a * c j * c i) := by
  rw [objRelDisp_L2_rhs, objRelDisp_L3_rhs, objRelDisp_L4_rhs]
  have hexp : ∀ i : ι, (objRelDisp G (christoffelStrainGrad dG) L c i) ^ 2 =
      4 * L ^ 2 * (∑ b : ι, G i b * c b) ^ 2 +
      2 * L ^ 3 * ((∑ b : ι, G i b * c b) *
        ∑ j : ι, ∑ h : ι, (2 * dG i j h - dG j h i) * c h * c j) +
      (L ^ 4 / 4) * ((∑ b : ι, ∑ c' : ι, (2 * dG i b c' - dG b c' i) * c c' * c b) *
        ∑ j : ι, ∑ h : ι, (2 * dG i j h - dG j h i) * c h * c j) := fun i ↦ by
    rw [objRelDisp_part_eq]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma symm_L2_helper [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ} (hG : G.IsSymm)
    (c : EuclideanSpace ℝ ι) :
    4 * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι,
        G a b * G i j * ((1 : Matrix ι ι ℝ) i a * c b * c j) =
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, G a b * G i j *
        ((1 : Matrix ι ι ℝ) i a * c b * c j + (1 : Matrix ι ι ℝ) j a * c b * c i +
          (1 : Matrix ι ι ℝ) i b * c a * c j + (1 : Matrix ι ι ℝ) j b * c a * c i) := by
  have hs_ab : ∀ f : ι → ι → ι → ι → ℝ,
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, G a b * G i j * f a b i j =
        ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, G a b * G i j * f b a i j := fun f ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hG.apply b a]
  have hs_ij : ∀ f : ι → ι → ι → ι → ℝ,
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, G a b * G i j * f a b i j =
        ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, G a b * G i j * f a b j i := fun f ↦ by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hG.apply j i]
  have h1 := hs_ij (fun a b i j ↦ (1 : Matrix ι ι ℝ) i a * c b * c j)
  have h2 := hs_ab (fun a b i j ↦ (1 : Matrix ι ι ℝ) i a * c b * c j)
  have h3 := hs_ij (fun a b i j ↦ (1 : Matrix ι ι ℝ) i b * c a * c j)
  simp only [mul_add, Finset.sum_add_distrib]; rw [← h3, ← h2, ← h1]; ring

private lemma symm_L3_helper [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    {dG : ι → ι → ι → ℝ} (hG : G.IsSymm) (hdG : ∀ i j h : ι, dG i j h = dG j i h)
    (c : EuclideanSpace ℝ ι) :
    4 * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        G a b * dG i j h *
          (2 * (1 : Matrix ι ι ℝ) i a * c b * c h * c j -
            (1 : Matrix ι ι ℝ) h a * c b * c j * c i) =
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        G a b * dG i j h *
          (2 * (1 : Matrix ι ι ℝ) i a * c b * c h * c j +
            2 * (1 : Matrix ι ι ℝ) j a * c b * c h * c i -
            2 * (1 : Matrix ι ι ℝ) h a * c b * c j * c i +
            2 * (1 : Matrix ι ι ℝ) i b * c a * c h * c j +
            2 * (1 : Matrix ι ι ℝ) j b * c a * c h * c i -
            2 * (1 : Matrix ι ι ℝ) h b * c a * c j * c i) := by
  have hs_ab : ∀ f : ι → ι → ι → ι → ι → ℝ,
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, G a b * dG i j h * f a b i j h =
        ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, G a b * dG i j h * f b a i j h :=
    fun f ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hG.apply b a]
  have hs_ij : ∀ f : ι → ι → ι → ι → ι → ℝ,
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, G a b * dG i j h * f a b i j h =
        ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, G a b * dG i j h * f a b j i h :=
    fun f ↦ by
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h _ ↦ by rw [hdG j i h]
  have hp1 := hs_ij (fun a b i j h ↦ (1 : Matrix ι ι ℝ) i a * c b * c h * c j)
  have hp2 := hs_ab (fun a b i j h ↦ (1 : Matrix ι ι ℝ) i a * c b * c h * c j)
  have hp3 := hs_ij (fun a b i j h ↦ (1 : Matrix ι ι ℝ) i b * c a * c h * c j)
  have hq := hs_ab (fun a b i j h ↦ (1 : Matrix ι ι ℝ) h a * c b * c j * c i)
  have h2 : ∀ f : ι → ι → ι → ι → ι → ℝ,
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, G a b * dG i j h * (2 * f a b i j h) =
        2 * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, G a b * dG i j h * f a b i j h :=
    fun f ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_assoc] at hp1 hp2 hp3 hq h2
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, h2]
  rw [← hp3, ← hp2, ← hp1, ← hq]; ring

private lemma symm_L4_helper [Fintype ι] [DecidableEq ι] {dG : ι → ι → ι → ℝ}
    (hdG : ∀ i j h : ι, dG i j h = dG j i h) (c : EuclideanSpace ℝ ι) :
    ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, dG a b c' * dG i j h *
        (4 * (1 : Matrix ι ι ℝ) i a * c c' * c b * c h * c j -
          2 * (1 : Matrix ι ι ℝ) h a * c c' * c b * c j * c i -
          2 * (1 : Matrix ι ι ℝ) i c' * c b * c a * c h * c j +
          (1 : Matrix ι ι ℝ) h c' * c b * c a * c j * c i) =
      ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, dG a b c' * dG i j h *
        (((1 : Matrix ι ι ℝ) i a * c c' * c b * c h * c j +
            (1 : Matrix ι ι ℝ) j a * c c' * c b * c h * c i -
            (1 : Matrix ι ι ℝ) h a * c c' * c b * c j * c i) +
          ((1 : Matrix ι ι ℝ) i b * c c' * c a * c h * c j +
            (1 : Matrix ι ι ℝ) j b * c c' * c a * c h * c i -
            (1 : Matrix ι ι ℝ) h b * c c' * c a * c j * c i) -
          ((1 : Matrix ι ι ℝ) i c' * c b * c a * c h * c j +
            (1 : Matrix ι ι ℝ) j c' * c b * c a * c h * c i -
            (1 : Matrix ι ι ℝ) h c' * c b * c a * c j * c i)) := by
  have hs_ab : ∀ f : ι → ι → ι → ι → ι → ι → ℝ,
      ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
          dG a b c' * dG i j h * f a b c' i j h =
        ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
          dG a b c' * dG i j h * f b a c' i j h := fun f ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c' _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by rw [hdG b a c']
  have hs_ij : ∀ f : ι → ι → ι → ι → ι → ι → ℝ,
      ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
          dG a b c' * dG i j h * f a b c' i j h =
        ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
          dG a b c' * dG i j h * f a b c' j i h := fun f ↦ by
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h _ ↦ by rw [hdG j i h]
  have hp1 := hs_ij (fun a b c' i j h ↦ (1 : Matrix ι ι ℝ) i a * c c' * c b * c h * c j)
  have hp2 := hs_ab (fun a b c' i j h ↦ (1 : Matrix ι ι ℝ) i a * c c' * c b * c h * c j)
  have hp3 := hs_ij (fun a b c' i j h ↦ (1 : Matrix ι ι ℝ) i b * c c' * c a * c h * c j)
  have hq := hs_ab (fun a b c' i j h ↦ (1 : Matrix ι ι ℝ) h a * c c' * c b * c j * c i)
  have hr := hs_ij (fun a b c' i j h ↦ (1 : Matrix ι ι ℝ) i c' * c b * c a * c h * c j)
  have hmul : ∀ (k : ℝ) (f : ι → ι → ι → ι → ι → ι → ℝ),
      ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
          dG a b c' * dG i j h * (k * f a b c' i j h) =
        k * ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
          dG a b c' * dG i j h * f a b c' i j h := fun k f ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_assoc] at hp1 hp2 hp3 hq hr hmul
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    hmul 4, hmul 2]
  rw [← hp3, ← hp2, ← hp1, ← hq, ← hr]; ring

private lemma sub_mul_sum4 [Fintype ι] (F : ι → ι → ι → ι → ℝ) (A B : ι → ι → ι → ι → ℝ) :
    ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, F a b i j * (A a b i j - 4 * B a b i j) =
      (∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, F a b i j * A a b i j) -
        4 * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, F a b i j * B a b i j := by
  simp only [mul_sub, Finset.sum_sub_distrib]; refine congrArg (_ - ·) ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sub_mul_sum5 [Fintype ι] (F A B : ι → ι → ι → ι → ι → ℝ) :
    ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        F a b i j h * (A a b i j h - 4 * B a b i j h) =
      (∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, F a b i j h * A a b i j h) -
        4 * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, F a b i j h * B a b i j h := by
  simp only [mul_sub, Finset.sum_sub_distrib]; refine congrArg (_ - ·) ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sub_mul_sum6 [Fintype ι] (F A B : ι → ι → ι → ι → ι → ι → ℝ) :
    ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        F a b c' i j h * (A a b c' i j h - B a b c' i j h) =
      (∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
          F a b c' i j h * A a b c' i j h) -
        ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
          F a b c' i j h * B a b c' i j h := by
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Symmetrized expansion of `u_τ²` on unit orientations `‖c‖ = 1` for symmetric `G`, `dG`. -/
theorem tangentDisp_normSq_symmetrized [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    {dG : ι → ι → ι → ℝ} (L : ℝ) {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) (hG : G.IsSymm)
    (hdG : ∀ i j h : ι, dG i j h = dG j i h) :
    ∑ i : ι, (tangentDisp (objRelDisp G (christoffelStrainGrad dG) L c) c i) ^ 2 =
      L ^ 2 * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, G a b * G i j *
        ((1 : Matrix ι ι ℝ) i a * c b * c j + (1 : Matrix ι ι ℝ) j a * c b * c i +
          (1 : Matrix ι ι ℝ) i b * c a * c j + (1 : Matrix ι ι ℝ) j b * c a * c i -
          4 * c i * c j * c a * c b) +
      (L ^ 3 / 2) * ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι, G a b * dG i j h *
        (2 * (1 : Matrix ι ι ℝ) i a * c b * c h * c j +
          2 * (1 : Matrix ι ι ℝ) j a * c b * c h * c i -
          2 * (1 : Matrix ι ι ℝ) h a * c b * c j * c i +
          2 * (1 : Matrix ι ι ℝ) i b * c a * c h * c j +
          2 * (1 : Matrix ι ι ℝ) j b * c a * c h * c i -
          2 * (1 : Matrix ι ι ℝ) h b * c a * c j * c i -
          4 * c i * c j * c a * c b * c h) +
      (L ^ 4 / 4) * ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        dG a b c' * dG i j h *
          (((1 : Matrix ι ι ℝ) i a * c c' * c b * c h * c j +
              (1 : Matrix ι ι ℝ) j a * c c' * c b * c h * c i -
              (1 : Matrix ι ι ℝ) h a * c c' * c b * c j * c i) +
            ((1 : Matrix ι ι ℝ) i b * c c' * c a * c h * c j +
              (1 : Matrix ι ι ℝ) j b * c c' * c a * c h * c i -
              (1 : Matrix ι ι ℝ) h b * c c' * c a * c j * c i) -
            ((1 : Matrix ι ι ℝ) i c' * c b * c a * c h * c j +
              (1 : Matrix ι ι ℝ) j c' * c b * c a * c h * c i -
              (1 : Matrix ι ι ℝ) h c' * c b * c a * c j * c i) -
            c i * c j * c h * c a * c b * c c') := by
  rw [tangentDisp_normSq_eq hc, objRelDisp_normSq_eq, normalDisp_objRelDisp_sq_eq]
  have ht2 : ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι, G i j * G a b * c i * c j * c a * c b =
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, G a b * G i j * (c i * c j * c a * c b) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht3 : ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι, ∑ k : ι,
      G i j * dG a b k * c i * c j * c a * c b * c k =
      ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        G a b * dG i j h * (c i * c j * c a * c b * c h) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht4 : ∑ i : ι, ∑ j : ι, ∑ h : ι, ∑ a : ι, ∑ b : ι, ∑ k : ι,
      dG i j h * dG a b k * c i * c j * c h * c a * c b * c k =
      ∑ a : ι, ∑ b : ι, ∑ c' : ι, ∑ i : ι, ∑ j : ι, ∑ h : ι,
        dG a b c' * dG i j h * (c i * c j * c h * c a * c b * c c') :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcombine : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃ : ℝ},
      (4 * A₁ = C₁) → (4 * A₂ = C₂) → (A₃ = C₃) →
      (4 * L ^ 2 * A₁ + 2 * L ^ 3 * A₂ + (L ^ 4 / 4) * A₃) -
          4 * (L ^ 2 * B₁ + (L ^ 3 / 2) * B₂ + (L ^ 4 / 16) * B₃) =
        L ^ 2 * (C₁ - 4 * B₁) + (L ^ 3 / 2) * (C₂ - 4 * B₂) + (L ^ 4 / 4) * (C₃ - B₃) :=
    fun {A₁ A₂ A₃ B₁ B₂ B₃ C₁ C₂ C₃} h1 h2 h3 ↦ by rw [← h1, ← h2, ← h3]; ring
  have hc5 : ∀ i j a b h : ι,
      4 * c i * c j * c a * c b * c h = 4 * (c i * c j * c a * c b * c h) :=
    fun _ _ _ _ _ ↦ by ring
  have hc4 : ∀ i j a b : ι,
      4 * c i * c j * c a * c b = 4 * (c i * c j * c a * c b) :=
    fun _ _ _ _ ↦ by ring
  rw [ht2, ht3, ht4]
  simp_rw [hc5, hc4]
  rw [sub_mul_sum4, sub_mul_sum5, sub_mul_sum6]
  exact hcombine (symm_L2_helper hG c) (symm_L3_helper hG hdG c) (symm_L4_helper hdG c)

end ProjectionsAndExpansions

section NonVacuityWitness

/-- Concrete non-affine `C²` placement `χ(x₀, x₁) = (x₀ + x₀², x₁ + x₀ x₁)` on `ℝ²`. -/
noncomputable def samplePlacement (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 + x 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (x 1 + x 0 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem samplePlacement_def :
    samplePlacement = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 + x 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x 1 + x 0 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

@[simp, grind =]
theorem samplePlacement_apply (x : EuclideanSpace ℝ (Fin 2)) :
    samplePlacement x =
      (x 0 + x 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x 1 + x 0 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Reference point `(1, 1)` in `ℝ²` for the non-vacuity witness. -/
noncomputable def samplePoint : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem samplePoint_def :
    samplePoint =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

@[simp, grind =]
theorem samplePoint_apply (i : Fin 2) : samplePoint i = 1 := by
  fin_cases i <;> simp [samplePoint_def, PiLp.add_apply]

/-- Non-axis unit orientation vector `(3/5, 4/5)` in `ℝ²`. -/
noncomputable def sampleDir : EuclideanSpace ℝ (Fin 2) :=
  (3 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (4 / 5 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem sampleDir_def :
    sampleDir =
      (3 / 5 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (4 / 5 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

@[simp, grind =]
theorem sampleDir_apply (i : Fin 2) :
    sampleDir i = if i = 0 then (3 / 5 : ℝ) else 4 / 5 := by
  fin_cases i <;> simp [sampleDir_def, PiLp.add_apply, PiLp.smul_apply]

/-- The witness orientation `sampleDir` is a unit vector. -/
theorem norm_sampleDir : ‖sampleDir‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [sampleDir_apply]; norm_num

/-- `samplePlacement` is `C²` everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_samplePlacement : ContDiff ℝ 2 samplePlacement := by
  have hp0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact ((hp0.add (hp0.pow 2)).smul_const _).add ((hp1.add (hp0.mul hp1)).smul_const _)

/-- Exact Fréchet derivative of `samplePlacement` at `Y : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_samplePlacement (Y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt samplePlacement
      (Matrix.toEuclideanCLM (𝕜 := ℝ) !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0]) Y := by
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) Y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) Y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2)
      (Y 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        Y 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) Y := by
    simpa only [sq] using hp0.fun_mul hp0
  have hcomb := ((hp0.fun_add hsq).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
    ((hp1.fun_add (hp0.fun_mul hp1)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hclm :
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (Y 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            Y 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
          (Y 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
            Y 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0] := by
    ext v i
    conv_rhs =>
      rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [← hclm]; exact hcomb

/-- Exact Jacobian matrix `Matrix.deformationMatrix samplePlacement Y`. -/
theorem deformationMatrix_samplePlacement (Y : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix samplePlacement Y = !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0] :=
  Matrix.deformationMatrix_eq_of_hasFDerivAt (hasFDerivAt_samplePlacement Y)

private lemma deformationGradDeriv_samplePlacement (a b c : Fin 2) :
    deformationGradDeriv samplePlacement samplePoint a b c =
      match a, b, c with
      | 0, 0, 0 => 2
      | 1, 0, 1 => 1
      | 1, 1, 0 => 1
      | _, _, _ => 0 := by
  have hp0 : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin 2) ↦ Y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) samplePoint :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin 2) ↦ Y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) samplePoint :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [deformationGradDeriv_apply]
  have hfun : (fun Y : EuclideanSpace ℝ (Fin 2) ↦ Matrix.deformationMatrix samplePlacement Y a b) =
      fun Y ↦ !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0] a b := by
    funext Y; rw [deformationMatrix_samplePlacement]
  rw [hfun]
  fin_cases a <;> fin_cases b
  · have h00 : (fun Y : EuclideanSpace ℝ (Fin 2) ↦
        !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0] 0 0) = fun Y ↦ 1 + 2 * Y 0 := by funext Y; rfl
    have hd : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin 2) ↦ 1 + 2 * Y 0)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) samplePoint := by
      simpa using (hasFDerivAt_const (1 : ℝ) samplePoint).fun_add (hp0.const_mul 2)
    rw [show (fun Y : EuclideanSpace ℝ (Fin 2) ↦ !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0]
      ((fun i ↦ i) ⟨0, by decide⟩) ((fun i ↦ i) ⟨0, by decide⟩)) =
      fun Y ↦ 1 + 2 * Y 0 from h00, hd.fderiv]; fin_cases c <;> simp
  · fin_cases c <;> simp
  · have h10 : (fun Y : EuclideanSpace ℝ (Fin 2) ↦
        !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0] 1 0) = fun Y ↦ Y 1 := by funext Y; rfl
    rw [show (fun Y : EuclideanSpace ℝ (Fin 2) ↦ !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0]
      ((fun i ↦ i) ⟨1, by decide⟩) ((fun i ↦ i) ⟨0, by decide⟩)) =
      fun Y ↦ Y 1 from h10, hp1.fderiv]; fin_cases c <;> simp
  · have h11 : (fun Y : EuclideanSpace ℝ (Fin 2) ↦
        !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0] 1 1) = fun Y ↦ 1 + Y 0 := by funext Y; rfl
    have hd : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin 2) ↦ 1 + Y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) samplePoint := by
      simpa using (hasFDerivAt_const (1 : ℝ) samplePoint).fun_add hp0
    rw [show (fun Y : EuclideanSpace ℝ (Fin 2) ↦ !![1 + 2 * Y 0, 0; Y 1, 1 + Y 0]
      ((fun i ↦ i) ⟨1, by decide⟩) ((fun i ↦ i) ⟨1, by decide⟩)) =
      fun Y ↦ 1 + Y 0 from h11, hd.fderiv]; fin_cases c <;> simp

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the non-affine `C²` placement
`samplePlacement` at `samplePoint = (1, 1)` and unit orientation `sampleDir = (3/5, 4/5)`. -/
theorem nonvacuity_witness_fin2 :
    ContDiff ℝ 2 samplePlacement ∧
    ‖sampleDir‖ = 1 ∧
    Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint) 0 0 = 9 / 2 ∧
    Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint) 0 1 = 1 ∧
    deformationGradDeriv samplePlacement samplePoint 1 0 1 = 1 ∧
    deformationGradDeriv samplePlacement samplePoint 1 1 0 = 1 ∧
    greenStVenantDeriv samplePlacement samplePoint 0 0 0 = 6 ∧
    greenStVenantDeriv samplePlacement samplePoint 0 1 0 = 1 / 2 ∧
    normalDisp (objRelDisp
      (Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint))
      (placementGradProd (Matrix.deformationMatrix samplePlacement samplePoint)
        (deformationGradDeriv samplePlacement samplePoint)) 1 sampleDir) sampleDir ≠ 0 ∧
    tangentDisp (objRelDisp
      (Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint))
      (placementGradProd (Matrix.deformationMatrix samplePlacement samplePoint)
        (deformationGradDeriv samplePlacement samplePoint)) 1 sampleDir)
      sampleDir 0 ≠ 0 := by
  have hC2 := contDiff_samplePlacement
  have hAt : ContDiffAt ℝ 2 samplePlacement samplePoint := hC2.contDiffAt
  have hG00 : Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint) 0 0 =
      9 / 2 := by
    simp [Matrix.greenStVenant_apply, deformationMatrix_samplePlacement, Fin.sum_univ_two]; norm_num
  have hG01 : Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint) 0 1 =
      1 := by
    simp [Matrix.greenStVenant_apply, deformationMatrix_samplePlacement, Fin.sum_univ_two]; norm_num
  have hdG000 : greenStVenantDeriv samplePlacement samplePoint 0 0 0 = 6 := by
    rw [greenStVenantDeriv_eq hAt, Fin.sum_univ_two]
    simp only [deformationMatrix_samplePlacement, deformationGradDeriv_samplePlacement,
      samplePoint_apply]; norm_num
  have hdG010 : greenStVenantDeriv samplePlacement samplePoint 0 1 0 = 1 / 2 := by
    rw [greenStVenantDeriv_eq hAt, Fin.sum_univ_two]
    simp only [deformationMatrix_samplePlacement, deformationGradDeriv_samplePlacement,
      samplePoint_apply]; norm_num
  have hnorm :
      normalDisp (objRelDisp
        (Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint))
        (placementGradProd (Matrix.deformationMatrix samplePlacement samplePoint)
          (deformationGradDeriv samplePlacement samplePoint)) 1 sampleDir) sampleDir =
        549 / 125 := by
    rw [normalDisp_apply]; simp_rw [objRelDisp_contDiffAt_eq_christoffel hAt]
    rw [← normalDisp_apply, normalDisp_objRelDisp_eq]
    simp only [Fin.sum_univ_two, Matrix.greenStVenant_apply, greenStVenantDeriv_eq hAt,
      deformationMatrix_samplePlacement, deformationGradDeriv_samplePlacement,
      samplePoint_apply, sampleDir_apply, Matrix.one_apply]; norm_num
  have htan :
      tangentDisp (objRelDisp
        (Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint))
        (placementGradProd (Matrix.deformationMatrix samplePlacement samplePoint)
          (deformationGradDeriv samplePlacement samplePoint)) 1 sampleDir) sampleDir 0 =
        2056 / 625 := by
    rw [tangentDisp_eq_sub_two_normalDisp, hnorm, objRelDisp_contDiffAt_eq_christoffel hAt]
    simp only [objRelDisp_eq_christoffel, Fin.sum_univ_two, Matrix.greenStVenant_apply,
      greenStVenantDeriv_eq hAt, deformationMatrix_samplePlacement,
      deformationGradDeriv_samplePlacement, samplePoint_apply, sampleDir_apply, Matrix.one_apply]
    norm_num
  refine ⟨hC2, norm_sampleDir, hG00, hG01, ?_, ?_, hdG000, hdG010, ?_, ?_⟩
  · rw [deformationGradDeriv_samplePlacement]; rfl
  · rw [deformationGradDeriv_samplePlacement]; rfl
  · rw [hnorm]; norm_num
  · rw [htan]; norm_num

end NonVacuityWitness

end Papers.arxiv_2506_14932
