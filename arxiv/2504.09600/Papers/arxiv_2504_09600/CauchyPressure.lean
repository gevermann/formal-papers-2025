module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Phoebus Rosakis,
"Uniqueness for Some Mixed Problems of Nonlinear Elastostatics", arXiv:2504.09600 (v1),
https://arxiv.org/abs/2504.09600. Original paper copyright (c) 2025 Phoebus Rosakis,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv-2504.09600/README.md.
-/

public import Papers.arxiv_2504_09600.PrincipalStretches

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2504_09600.ConformalRigidity
import Papers.arxiv_2504_09600.DeadLoadUniqueness
import Papers.arxiv_2504_09600.DilatationMinimization

/-!
# Cauchy Stress, Dilatation Hydrostatic Pressure, and Uniqueness for Problem B

This module defines the Cauchy stress tensor $T(F) = (\det F)^{-1} S(F) F^{\mathsf{T}}$, proves the
Piola--Cauchy cofactor relation $S(F) = T(F)\,\mathrm{Cof}(F)$ and the hydrostatic stress formulas
for uniform dilatations $F_0 = J_0^{1/N} I$ of isotropic stored-energy functions, verifies that the
uniform dilatation $y(x) = J_0^{1/N} x$ solves the mixed displacement/Cauchy-pressure live-load
problem (Problem B), and establishes global uniqueness for Problem B under isotropy, the origin
partition condition, strict rank-one convexity, and convexity of the dilatation energy $\varphi$ at
$J_0 > 0$.

## Main declarations

- `Papers.«arxiv-2504.09600».cauchyStress`,
`Papers.«arxiv-2504.09600».piolaStress_eq_cauchyStress_mul_cofactorMatrix`:
  the Cauchy stress tensor $T(F) = (\det F)^{-1} S(F) F^{\mathsf{T}}$ and the Piola--Cauchy stress
  relation $S(F) = T(F)\,\mathrm{Cof}(F)$ on $\mathrm{Lin}_+$.
- `Papers.«arxiv-2504.09600».cauchyStress_dilatation`,
`Papers.«arxiv-2504.09600».piolaStress_dilatation`: hydrostatic
  Cauchy stress $T(J_0^{1/N} I) = \varphi'(J_0) I$ and Piola stress
  $S(J_0^{1/N} I) = \varphi'(J_0)\,\mathrm{Cof}(J_0^{1/N} I)$ at uniform dilatations for $C^2$
  isotropic stored energies.
- `Papers.«arxiv-2504.09600».homogeneous_solvesProblemB`: every uniform dilatation $x \mapsto
J_0^{1/N} x$
  ($J_0 > 0$) solves the mixed displacement/Cauchy-pressure problem (Problem B).
- `Papers.«arxiv-2504.09600».uniqueness_problemB`: global uniqueness $y(x) = J_0^{1/N} x$ on
$\Omega$ for
  classical equilibrium solutions of Problem B under isotropy, the origin partition condition,
  strict rank-one convexity, and convexity of $\varphi$ at $J_0$.

## Source correspondence

Corresponds to `UniquenessMixed.tex`:
- Section 5 (`\label{s5}`), `\label{ph}`, `\label{bcup}`, `\label{bcsp}`, `\label{l9}`:
  `Papers.«arxiv-2504.09600».cauchyStress`,
  `Papers.«arxiv-2504.09600».piolaStress_eq_cauchyStress_mul_cofactorMatrix`,
  `Papers.«arxiv-2504.09600».cauchyStress_dilatation`,
  `Papers.«arxiv-2504.09600».piolaStress_dilatation`,
  `Papers.«arxiv-2504.09600».homogeneous_solvesProblemB`,
  `Papers.«arxiv-2504.09600».uniqueness_problemB`.
-/

public section

namespace Papers.arxiv_2504_09600

open Filter InnerProductSpace Metric Set
open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

/-! ### Cauchy Stress and Piola--Cauchy Cofactor Relation -/

/-- The Cauchy stress tensor $T(F) = (\det F)^{-1} S(F) F^{\mathsf{T}}$ associated with a
stored-energy function $W$ at a deformation gradient $F \in \mathbb{R}^{N \times N}$. -/
noncomputable def cauchyStress {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (F.det)⁻¹ • (piolaStress W F * Fᵀ)

theorem cauchyStress_def {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin N) ℝ) :
    cauchyStress W F = (F.det)⁻¹ • (piolaStress W F * Fᵀ) := by rfl

@[simp, grind =]
theorem cauchyStress_apply {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ → ℝ)
    (F : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    cauchyStress W F i j = (F.det)⁻¹ * (piolaStress W F * Fᵀ) i j := by rfl

/-- Piola--Cauchy stress relation $S(F) = T(F)\,\mathrm{Cof}(F)$ for every
$F \in \mathrm{Lin}_+$. -/
theorem piolaStress_eq_cauchyStress_mul_cofactorMatrix {N : ℕ}
    (W : Matrix (Fin N) (Fin N) ℝ → ℝ) {F : Matrix (Fin N) (Fin N) ℝ} (hF : F ∈ linPos N) :
    piolaStress W F = cauchyStress W F * cofactorMatrix F := by
  have hdet : F.det ≠ 0 := (mem_linPos_iff.mp hF).ne'
  have hadj : Fᵀ * cofactorMatrix F = F.det • 1 := by
    rw [cofactorMatrix_def, ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul,
      Matrix.transpose_one]
  rw [cauchyStress_def, Matrix.smul_mul, Matrix.mul_assoc, hadj, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-! ### Dilatation Hydrostatic Stress Identities and Homogeneous Solution of Problem B -/

private lemma det_rpow_smul_one {N : ℕ} (hN : 1 ≤ N) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    (((J₀ ^ (1 / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℝ)).det) = J₀ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
    ← Real.rpow_natCast, ← Real.rpow_mul hJ₀.le, one_div_mul_cancel hN_ne, Real.rpow_one]

private lemma rpow_smul_one_mem_linPos {N : ℕ} (hN : 1 ≤ N) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    (J₀ ^ (1 / (N : ℝ))) • (1 : Matrix (Fin N) (Fin N) ℝ) ∈ linPos N := by
  rw [mem_linPos_iff, det_rpow_smul_one hN hJ₀]
  exact hJ₀

private lemma smul_one_eq_diagonal_const {N : ℕ} (c : ℝ) :
    c • (1 : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
  ext i j
  rcases eq_or_ne i j with rfl | hne <;> simp [*]

private lemma stretchPartial_const_eq {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) {c : ℝ} (hc : 0 < c) (i j : Fin N) :
    stretchPartial (stretchRep W) (fun _ ↦ c) i =
      stretchPartial (stretchRep W) (fun _ ↦ c) j := by
  let Φ := stretchRep W
  let μ₀ : Fin N → ℝ := fun _ ↦ c
  have hμ₀ : μ₀ ∈ posOrthant N := mem_posOrthant_iff.mpr fun _ ↦ hc
  have hsymm : IsSymmetricStretchFn Φ := isSymmetricStretchFn_stretchRep hiso
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v ∘ σ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hL_μ₀ : L μ₀ = μ₀ := rfl
  have hΦ_diff : DifferentiableAt ℝ Φ μ₀ :=
    ((contDiffOn_stretchRep hW).contDiffAt
      ((isOpen_posOrthant N).mem_nhds hμ₀)).differentiableAt (by decide)
  have hf1 : HasFDerivAt (Φ ∘ L) ((fderiv ℝ Φ μ₀).comp L) μ₀ := by
    have hcomp := (show HasFDerivAt Φ (fderiv ℝ Φ (L μ₀)) (L μ₀) by
      rw [hL_μ₀]; exact hΦ_diff.hasFDerivAt).comp μ₀ L.hasFDerivAt
    rwa [hL_μ₀] at hcomp
  have h_ev : Φ ∘ L =ᶠ[𝓝 μ₀] Φ := by
    filter_upwards [(isOpen_posOrthant N).mem_nhds hμ₀] with μ hμ
    exact isSymmetricStretchFn_iff.mp hsymm μ hμ σ
  have hf2 : HasFDerivAt (Φ ∘ L) (fderiv ℝ Φ μ₀) μ₀ :=
    hΦ_diff.hasFDerivAt.congr_of_eventuallyEq h_ev
  have h_eq := ContinuousLinearMap.ext_iff.mp (hf1.unique hf2) (Pi.single i 1)
  have hL_single : L (Pi.single i (1 : ℝ)) = Pi.single j 1 := by
    ext k
    change (Pi.single i 1 : Fin N → ℝ) (Equiv.swap i j k) = (Pi.single j 1 : Fin N → ℝ) k
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · have hne : Equiv.swap i j k ≠ i := fun h ↦
        hkj (by simpa using congrArg (Equiv.swap i j) h)
      simp [hne, hkj]
  rw [ContinuousLinearMap.comp_apply, hL_single, ← stretchPartial_apply,
    ← stretchPartial_apply] at h_eq
  exact h_eq.symm

/-- Hydrostatic Cauchy stress of a uniform dilatation: for a $C^2$ isotropic stored-energy
function $W$ in dimension $N \ge 1$ and $J_0 > 0$, the Cauchy stress at $F_0 = J_0^{1/N} I$ is
$T(J_0^{1/N} I) = \varphi'(J_0) I$, where $\varphi(J) = W(J^{1/N} I)$. -/
theorem cauchyStress_dilatation {N : ℕ} (hN : 1 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {J₀ : ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) (hJ₀ : 0 < J₀) :
    cauchyStress W ((J₀ ^ (1 / (N : ℝ))) • 1) = deriv (dilatationEnergy W) J₀ • 1 := by
  let c : ℝ := J₀ ^ (1 / (N : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hJ₀ _
  let μ₀ : Fin N → ℝ := fun _ ↦ c
  have hμ₀ : μ₀ ∈ posOrthant N := mem_posOrthant_iff.mpr fun _ ↦ hc
  let i₀ : Fin N := ⟨0, hN⟩
  let s : ℝ := stretchPartial (stretchRep W) μ₀ i₀
  have hs_all : stretchPartial (stretchRep W) μ₀ = fun _ ↦ s := by
    ext i
    exact stretchPartial_const_eq hW hiso hc i i₀
  have hpiola : piolaStress W (c • 1) = s • 1 := by
    rw [smul_one_eq_diagonal_const c, piolaStress_diagonal_of_isIsotropicEnergy hW hiso hμ₀,
      hs_all, ← smul_one_eq_diagonal_const s]
  let γ : ℝ → Fin N → ℝ := fun J _ ↦ J ^ (1 / (N : ℝ))
  have hγ_J₀ : γ J₀ = μ₀ := rfl
  have hdil_eq : dilatationEnergy W = stretchRep W ∘ γ := by
    ext J
    rw [Function.comp_apply, dilatationEnergy_apply, stretchRep_apply,
      smul_one_eq_diagonal_const]
  have hγ_deriv : HasDerivAt γ (fun _ ↦ (1 / (N : ℝ)) * J₀ ^ (1 / (N : ℝ) - 1)) J₀ :=
    hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_rpow_const (Or.inl hJ₀.ne')
  have hΦ_diff : DifferentiableAt ℝ (stretchRep W) (γ J₀) := by
    rw [hγ_J₀]
    exact ((contDiffOn_stretchRep hW).contDiffAt
      ((isOpen_posOrthant N).mem_nhds hμ₀)).differentiableAt (by decide)
  have hcomp_deriv : HasDerivAt (dilatationEnergy W)
      (fderiv ℝ (stretchRep W) μ₀ (fun _ ↦ (1 / (N : ℝ)) * J₀ ^ (1 / (N : ℝ) - 1))) J₀ := by
    rw [hdil_eq]
    simpa [hγ_J₀] using hΦ_diff.hasFDerivAt.comp_hasDerivAt J₀ hγ_deriv
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv_val : deriv (dilatationEnergy W) J₀ = J₀⁻¹ * s * c := by
    rw [hcomp_deriv.deriv, fderiv_eq_sum_stretchPartial]
    simp_rw [congrFun hs_all]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.rpow_sub hJ₀, Real.rpow_one]
    have hc_def : J₀ ^ (1 / (N : ℝ)) = c := rfl
    rw [hc_def]
    field_simp [hN_ne, hJ₀.ne']
  change cauchyStress W (c • 1) = deriv (dilatationEnergy W) J₀ • 1
  rw [cauchyStress_def, det_rpow_smul_one hN hJ₀, hpiola, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    smul_smul, hderiv_val]

/-- Piola stress of a uniform dilatation: for a $C^2$ isotropic stored-energy function $W$ in
dimension $N \ge 1$ and $J_0 > 0$, the first Piola--Kirchhoff stress at $F_0 = J_0^{1/N} I$ is
$S(J_0^{1/N} I) = \varphi'(J_0)\,\mathrm{Cof}(J_0^{1/N} I)$, where $\varphi(J) = W(J^{1/N} I)$. -/
theorem piolaStress_dilatation {N : ℕ} (hN : 1 ≤ N)
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {J₀ : ℝ}
    (hW : IsStoredEnergy W) (hiso : IsIsotropicEnergy W) (hJ₀ : 0 < J₀) :
    piolaStress W ((J₀ ^ (1 / (N : ℝ))) • 1) =
      deriv (dilatationEnergy W) J₀ • cofactorMatrix ((J₀ ^ (1 / (N : ℝ))) • 1) := by
  rw [piolaStress_eq_cauchyStress_mul_cofactorMatrix W (rpow_smul_one_mem_linPos hN hJ₀),
    cauchyStress_dilatation hN hW hiso hJ₀, Matrix.smul_mul, Matrix.one_mul]

/-- For a $C^2$ isotropic stored-energy function $W$ on an admissible mixed boundary region $R$
and any $J_0 > 0$, the uniform dilatation $x \mapsto J_0^{1/N} x$ solves the mixed
displacement/Cauchy-pressure problem (Problem B). -/
theorem homogeneous_solvesProblemB {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {J₀ : ℝ}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hiso : IsIsotropicEnergy W) (hJ₀ : 0 < J₀) :
    SolvesProblemB W R J₀ (fun x ↦ (J₀ ^ (1 / (N : ℝ))) • x) := by
  let c : ℝ := J₀ ^ (1 / (N : ℝ))
  let F₀ : Matrix (Fin N) (Fin N) ℝ := c • 1
  have hF₀ : F₀ ∈ linPos N := rpow_smul_one_mem_linPos hR.one_le_dim hJ₀
  have hlin_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦ c • x) = fun x ↦ F₀.toEuclideanLin x := by
    ext x i
    simp [F₀]
  rw [solvesProblemB_iff]
  refine ⟨?_, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
  · change IsClassicalEquilibrium W R.region (fun x ↦ c • x)
    rw [hlin_eq]
    exact homogeneous_isClassicalEquilibrium hR.uniqueDiffOn_region hF₀
  · rw [deformationGradOn_smul_id c (hR.uniqueDiffOn_region x (hR.tractionPart_subset_region hx)),
      piolaStress_dilatation hR.one_le_dim hW hiso hJ₀, map_smul, LinearMap.smul_apply]

/-! ### Determinant Perturbation Helpers and Uniqueness for Problem B -/

private noncomputable def entryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma contDiff_det_matrix {N : ℕ} :
    ContDiff ℝ 2 (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ) := by
  have heq : (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, entryCLM (σ i) i A := by
    ext A
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [heq]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_prod fun i _ ↦ (entryCLM (σ i) i).contDiff)

private lemma contDiff_cofactorMatrix_apply {N : ℕ} (i j : Fin N) :
    ContDiff ℝ 2 (fun A : Matrix (Fin N) (Fin N) ℝ ↦ cofactorMatrix A i j) := by
  have heq : (fun A : Matrix (Fin N) (Fin N) ℝ ↦ cofactorMatrix A i j) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin N, (if σ k = i then Pi.single j (1 : ℝ) k else entryCLM (σ k) k A) := by
    ext A
    rw [cofactorMatrix_apply, Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    change (A.updateRow i (Pi.single j 1 : Fin N → ℝ)) (σ k) k =
      (if σ k = i then (Pi.single j 1 : Fin N → ℝ) k else entryCLM (σ k) k A)
    rcases eq_or_ne (σ k) i with hki | hki
    · rw [ite_eq_left hki, Matrix.updateRow_apply, ite_eq_left hki]
    · rw [ite_eq_right hki, Matrix.updateRow_apply, ite_eq_right hki]; rfl
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun k _ ↦ ?_)
  split_ifs
  · exact contDiff_const
  · exact (entryCLM (σ k) k).contDiff

private lemma det_sub_eq_frobInner_cofactorMatrix_of_vecMulVec {N : ℕ}
    {A F : Matrix (Fin N) (Fin N) ℝ} {a b : Fin N → ℝ}
    (hr1 : A - F = Matrix.vecMulVec a b) :
    A.det - F.det = Matrix.frobInner (cofactorMatrix F) (A - F) := by
  have hA : A = F + Matrix.vecMulVec a b := eq_add_of_sub_eq' hr1
  rw [hr1, hA, Matrix.det_add_vecMulVec, add_sub_cancel_left, Matrix.frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cofactorMatrix_apply, Matrix.vecMulVec_apply, mul_assoc]

private lemma pressureShifted_isStoredEnergy {N : ℕ} {W : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hW : IsStoredEnergy W) (p : ℝ) :
    IsStoredEnergy (fun F ↦ W F - p * F.det) :=
  isStoredEnergy_iff.mpr ((isStoredEnergy_iff.mp hW).sub
    (contDiffOn_const.mul contDiff_det_matrix.contDiffOn))

private lemma pressureShifted_isStrictRankOneConvexEnergy {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} (hW : IsStoredEnergy W)
    (hsroc : IsStrictRankOneConvexEnergy W) (p : ℝ) :
    IsStrictRankOneConvexEnergy (fun F ↦ W F - p * F.det) := by
  rw [isStrictRankOneConvexEnergy_iff]
  intro A hA F hF hne ⟨a, b, hr1⟩
  have hW_diff : DifferentiableAt ℝ W F := (hasFDerivAt_of_isStoredEnergy hW hF).differentiableAt
  have hps := piolaStress_sub_smul_det p hW_diff
  have hdet_r1 := det_sub_eq_frobInner_cofactorMatrix_of_vecMulVec hr1
  have hstrict := isStrictRankOneConvexEnergy_iff.mp hsroc A hA F hF hne ⟨a, b, hr1⟩
  rw [hps, Matrix.frobInner_sub_left, Matrix.frobInner_smul_left, ← hdet_r1]
  linarith

private lemma differentiableAt_deformationGradOn_of_mem_interior {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hy2 : ContDiffOn ℝ 2 y (interior Ω)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ interior Ω) :
    DifferentiableAt ℝ (deformationGradOn Ω y) x := by
  let symmCLM :
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
        Matrix (Fin N) (Fin N) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun L ↦ Matrix.toEuclideanLin.symm L.toLinearMap
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  have hy_fd : DifferentiableAt ℝ (fderiv ℝ y) x :=
    ((hy2.contDiffAt (isOpen_interior.mem_nhds hx)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hmat_eq : Matrix.deformationMatrix y = symmCLM ∘ fderiv ℝ y := by
    ext w i j
    rw [Matrix.deformationMatrix_def]
    rfl
  have hmat_diff : DifferentiableAt ℝ (Matrix.deformationMatrix y) x := by
    rw [hmat_eq]
    exact symmCLM.differentiableAt.comp x hy_fd
  have hev : deformationGradOn Ω y =ᶠ[𝓝 x] Matrix.deformationMatrix y := by
    filter_upwards [isOpen_interior.mem_nhds hx] with w hw
    exact deformationGradOn_eq_deformationMatrix_of_mem_interior hw
  exact hmat_diff.congr_of_eventuallyEq hev

private lemma solvesProblemA_pressureShifted {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {J₀ : ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hiso : IsIsotropicEnergy W) (hJ₀ : 0 < J₀)
    (hy : SolvesProblemB W R J₀ y) :
    let p := deriv (dilatationEnergy W) J₀
    let F₀ : Matrix (Fin N) (Fin N) ℝ := (J₀ ^ (1 / (N : ℝ))) • 1
    SolvesProblemA (fun F ↦ W F - p * F.det) R F₀ y := by
  intro p F₀
  obtain ⟨heq, hbcD, hbcS⟩ := solvesProblemB_iff.mp hy
  obtain ⟨hy2, hy1, hlin, hdiv⟩ := isClassicalEquilibrium_iff.mp heq
  let Wh : Matrix (Fin N) (Fin N) ℝ → ℝ := fun F ↦ W F - p * F.det
  have hF₀ : F₀ ∈ linPos N := rpow_smul_one_mem_linPos hR.one_le_dim hJ₀
  have hWh_F₀ : piolaStress Wh F₀ = 0 := by
    rw [piolaStress_sub_smul_det p (hasFDerivAt_of_isStoredEnergy hW hF₀).differentiableAt,
      piolaStress_dilatation hR.one_le_dim hW hiso hJ₀, sub_self]
  rw [solvesProblemA_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isClassicalEquilibrium_iff]
    refine ⟨hy2, hy1, hlin, fun x hx ↦ ?_⟩
    have hgrad_diff : DifferentiableAt ℝ (deformationGradOn R.region y) x :=
      differentiableAt_deformationGradOn_of_mem_interior hy2 hx
    have hps_diff : DifferentiableAt ℝ (piolaStress W) (deformationGradOn R.region y x) :=
      ((contDiffOn_piolaStress hW).contDiffAt
        ((isOpen_linPos N).mem_nhds (hlin x (interior_subset hx)))).differentiableAt one_ne_zero
    have hdiv_cof := matrixDiv_cofactorMatrix_deformationGradOn_eq_zero hy2 x hx
    ext i
    rw [matrixDiv_apply, PiLp.zero_apply]
    have hdiv_i := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) (hdiv x hx)
    have hcof_i := congrArg (fun u : EuclideanSpace ℝ (Fin N) ↦ u i) hdiv_cof
    rw [matrixDiv_apply, PiLp.zero_apply] at hdiv_i hcof_i
    have hterm : ∀ j : Fin N,
        fderiv ℝ (fun w ↦ piolaStress Wh (deformationGradOn R.region y w) i j) x
          (EuclideanSpace.single j 1) =
        fderiv ℝ (fun w ↦ piolaStress W (deformationGradOn R.region y w) i j) x
          (EuclideanSpace.single j 1) -
        p * fderiv ℝ (fun w ↦ cofactorMatrix (deformationGradOn R.region y w) i j) x
          (EuclideanSpace.single j 1) := by
      intro j
      have hev : (fun w ↦ piolaStress Wh (deformationGradOn R.region y w) i j) =ᶠ[𝓝 x]
          fun w ↦ piolaStress W (deformationGradOn R.region y w) i j -
            p * cofactorMatrix (deformationGradOn R.region y w) i j := by
        filter_upwards [isOpen_interior.mem_nhds hx] with w hw
        have hw_diff :=
          (hasFDerivAt_of_isStoredEnergy hW (hlin w (interior_subset hw))).differentiableAt
        rw [piolaStress_sub_smul_det p hw_diff, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hd1 : DifferentiableAt ℝ
          (fun w ↦ piolaStress W (deformationGradOn R.region y w) i j) x :=
        (entryCLM i j).differentiableAt.comp x (hps_diff.comp x hgrad_diff)
      have hd2 : DifferentiableAt ℝ
          (fun w ↦ cofactorMatrix (deformationGradOn R.region y w) i j) x :=
        ((contDiff_cofactorMatrix_apply i j).differentiable (by decide) _).comp x hgrad_diff
      rw [hev.fderiv_eq, fderiv_fun_sub hd1 (hd2.const_mul p), sub_apply,
        fderiv_const_mul hd2, smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv_i, hcof_i, mul_zero, sub_zero]
  · intro x hx
    rw [hbcD x hx]
    ext i
    simp [F₀]
  · intro x hx
    have hx_reg : x ∈ R.region := hR.tractionPart_subset_region hx
    have hx_diff := (hasFDerivAt_of_isStoredEnergy hW (hlin x hx_reg)).differentiableAt
    rw [piolaStress_sub_smul_det p hx_diff, hWh_F₀, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, hbcS x hx, sub_self, map_zero, LinearMap.zero_apply]

private lemma uniqueness_problemB_dim_one {R : MixedBoundaryRegion 1}
    {W : Matrix (Fin 1) (Fin 1) ℝ → ℝ} {c : ℝ}
    {y : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hsroc : IsStrictRankOneConvexEnergy W) (hc : 0 < c)
    (heq : IsClassicalEquilibrium W R.region y)
    (hbcD : ∀ x ∈ R.dirichletPart, y x = c • x)
    (hgradD : ∀ x ∈ R.dirichletPart, deformationGradOn R.region y x = c • 1) :
    ∀ x ∈ R.region, y x = c • x := by
  obtain ⟨hy2, hy1, hlin, hdiv⟩ := isClassicalEquilibrium_iff.mp heq
  let F₀ : Matrix (Fin 1) (Fin 1) ℝ := c • 1
  have hF₀ : F₀ ∈ linPos 1 := by
    rw [mem_linPos_iff, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, pow_one, mul_one]
    exact hc
  let g : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun w ↦ piolaStress W (deformationGradOn R.region y w) 0 0
  have hg_cont : ContinuousOn g R.region :=
    (entryCLM 0 0).continuous.comp_continuousOn
      ((contDiffOn_piolaStress hW).continuousOn.comp
        (continuousOn_deformationGradOn hR.uniqueDiffOn_region hy1) hlin)
  have hg_diff_int : DifferentiableOn ℝ g (interior R.region) := fun x hx ↦ by
    have hgrad_diff := differentiableAt_deformationGradOn_of_mem_interior hy2 hx
    have hps_diff : DifferentiableAt ℝ (piolaStress W) (deformationGradOn R.region y x) :=
      ((contDiffOn_piolaStress hW).contDiffAt
        ((isOpen_linPos 1).mem_nhds (hlin x (interior_subset hx)))).differentiableAt one_ne_zero
    exact ((entryCLM 0 0).differentiableAt.comp x
      (hps_diff.comp x hgrad_diff)).differentiableWithinAt
  have hg_fderiv_zero : (interior R.region).EqOn (fderiv ℝ g) 0 := fun x hx ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (hdiv x hx)
    rw [matrixDiv_apply, PiLp.zero_apply, Fin.sum_univ_one] at h0
    ext v
    have hv : v = v 0 • EuclideanSpace.single 0 1 := by
      ext i
      rw [Subsingleton.elim i 0]
      simp
    rw [hv, map_smul, smul_eq_mul, Pi.zero_apply, zero_apply]
    change v 0 * fderiv ℝ g x (EuclideanSpace.single 0 1) = 0
    rw [h0, mul_zero]
  obtain ⟨s₀, hs₀_int⟩ :=
    isOpen_interior.exists_is_const_of_fderiv_eq_zero hR.isConnected_interior.isPreconnected
      hg_diff_int hg_fderiv_zero
  have hs₀_reg : EqOn g (fun _ ↦ s₀) R.region :=
    EqOn.of_subset_closure hs₀_int hg_cont continuousOn_const interior_subset
      hR.closure_interior_eq.ge
  obtain ⟨x₀, hx₀D⟩ := hR.dirichletPart_nonempty
  have hs₀_eq : s₀ = piolaStress W F₀ 0 0 := by
    have hx₀_reg : x₀ ∈ R.region := hR.dirichletPart_subset_region hx₀D
    have hgx₀ : g x₀ = s₀ := hs₀_reg hx₀_reg
    dsimp only [g] at hgx₀
    rw [hgradD x₀ hx₀D] at hgx₀
    exact hgx₀.symm
  have hconst : ∀ x ∈ interior R.region, deformationGradOn R.region y x = F₀ := fun x hx ↦ by
    let Fx := deformationGradOn R.region y x
    have hFx : Fx ∈ linPos 1 := hlin x (interior_subset hx)
    have hps_eq : piolaStress W Fx = piolaStress W F₀ := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact (hs₀_int x hx).trans hs₀_eq
    by_contra hne
    have hr1_fwd : ∃ a b : Fin 1 → ℝ, Fx - F₀ = Matrix.vecMulVec a b :=
      ⟨fun _ ↦ (Fx - F₀) 0 0, fun _ ↦ 1, by
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.vecMulVec_apply, mul_one]⟩
    have hr1_bwd : ∃ a b : Fin 1 → ℝ, F₀ - Fx = Matrix.vecMulVec a b :=
      ⟨fun _ ↦ (F₀ - Fx) 0 0, fun _ ↦ 1, by
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.vecMulVec_apply, mul_one]⟩
    have hgt1 := isStrictRankOneConvexEnergy_iff.mp hsroc Fx hFx F₀ hF₀ hne hr1_fwd
    have hgt2 := isStrictRankOneConvexEnergy_iff.mp hsroc F₀ hF₀ Fx hFx (Ne.symm hne) hr1_bwd
    rw [hps_eq] at hgt2
    have hsum_zero :
        Matrix.frobInner (piolaStress W F₀) (Fx - F₀) +
          Matrix.frobInner (piolaStress W F₀) (F₀ - Fx) = 0 := by
      rw [← Matrix.frobInner_add_right, sub_add_sub_cancel, sub_self, Matrix.frobInner_zero_right]
    linarith
  have hlin_sol := eq_linear_of_deformationGradOn_const_of_eqOn_dirichlet hR hy1 hconst
    ⟨x₀, hx₀D, by rw [hbcD x₀ hx₀D]; ext i; simp [F₀]⟩
  intro x hx
  rw [hlin_sol x hx]
  ext i
  simp [F₀]

/-- Global uniqueness for the mixed displacement/Cauchy-pressure live-load problem (Problem B):
for a $C^2$ isotropic, strictly rank-one convex stored-energy function $W$ on an admissible mixed
region $R$ satisfying the origin partition condition, if $J_0 > 0$ is a point of convexity of the
dilatation energy $\varphi(J) = W(J^{1/N} I)$ on $(0, \infty)$, then the uniform dilatation
$y(x) = J_0^{1/N} x$ is the unique classical equilibrium solution of Problem B on $\Omega$. -/
theorem uniqueness_problemB {N : ℕ} {R : MixedBoundaryRegion N}
    {W : Matrix (Fin N) (Fin N) ℝ → ℝ} {J₀ : ℝ}
    {y : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hR : R.IsAdmissibleMixedRegion) (hW : IsStoredEnergy W)
    (hiso : IsIsotropicEnergy W) (hpart : R.IsOriginPartitioned)
    (hsroc : IsStrictRankOneConvexEnergy W) (hJ₀ : 0 < J₀)
    (hconv : ∀ J : ℝ, 0 < J →
      dilatationEnergy W J ≥
        dilatationEnergy W J₀ + deriv (dilatationEnergy W) J₀ * (J - J₀))
    (hy : SolvesProblemB W R J₀ y) :
    ∀ x ∈ R.region, y x = (J₀ ^ (1 / (N : ℝ))) • x := by
  let p : ℝ := deriv (dilatationEnergy W) J₀
  let c : ℝ := J₀ ^ (1 / (N : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hJ₀ _
  let F₀ : Matrix (Fin N) (Fin N) ℝ := c • 1
  have hF₀ : F₀ ∈ linPos N := rpow_smul_one_mem_linPos hR.one_le_dim hJ₀
  let Wh : Matrix (Fin N) (Fin N) ℝ → ℝ := fun F ↦ W F - p * F.det
  have hWh_stored : IsStoredEnergy Wh := pressureShifted_isStoredEnergy hW p
  have hWh_sroc : IsStrictRankOneConvexEnergy Wh :=
    pressureShifted_isStrictRankOneConvexEnergy hW hsroc p
  have hWh_F₀ : Wh F₀ = dilatationEnergy W J₀ - p * J₀ := by
    change W F₀ - p * F₀.det = dilatationEnergy W J₀ - p * J₀
    rw [det_rpow_smul_one hR.one_le_dim hJ₀, dilatationEnergy_apply]
  have hWh_min : ∀ F ∈ linPos N, Wh F ≥ Wh F₀ := fun F hF ↦ by
    have h1 := ge_dilatationEnergy_of_mem_linPos hW hiso hsroc hF
    have h2 := hconv F.det (mem_linPos_iff.mp hF)
    rw [hWh_F₀]
    dsimp only [Wh]
    linarith
  have hWh_sol : SolvesProblemA Wh R F₀ y :=
    solvesProblemA_pressureShifted hR hW hiso hJ₀ hy
  have henergy := energy_eq_of_solvesProblemA hR hWh_stored hF₀ hpart
    hWh_sroc.isRankOneConvexEnergy hWh_min hWh_sol
  have hgradD := deformationGradOn_eq_on_dirichlet_of_solvesProblemA hR hWh_stored hF₀ hpart
    hWh_sroc hWh_min hWh_sol
  obtain ⟨heq, hbcD, _⟩ := solvesProblemB_iff.mp hy
  obtain ⟨hy2, hy1, hlin, _⟩ := isClassicalEquilibrium_iff.mp heq
  rcases lt_or_ge N 2 with hN_lt2 | hN2
  · have hN1 : N = 1 := by
      have h1 := hR.one_le_dim
      omega
    subst hN1
    exact uniqueness_problemB_dim_one hR hW hsroc hc heq hbcD hgradD
  · have hconf : ∀ x ∈ interior R.region, deformationGradOn R.region y x ∈ conformalSet N := by
      intro x hx
      have hx_reg : x ∈ R.region := interior_subset hx
      let Fx := deformationGradOn R.region y x
      have hFx : Fx ∈ linPos N := hlin x hx_reg
      have h1 := ge_dilatationEnergy_of_mem_linPos hW hiso hsroc hFx
      have h2 := hconv Fx.det (mem_linPos_iff.mp hFx)
      have h3 : W Fx - p * Fx.det = dilatationEnergy W J₀ - p * J₀ :=
        (henergy x hx_reg).trans hWh_F₀
      have hW_eq : W Fx = dilatationEnergy W Fx.det := by linarith
      exact (eq_dilatationEnergy_iff_mem_conformalSet hW hiso hsroc hFx).mp hW_eq
    exact eq_smul_id_of_conformal_on_region hN2 hR hc hy1 hy2 hconf hbcD hgradD

end Papers.arxiv_2504_09600
