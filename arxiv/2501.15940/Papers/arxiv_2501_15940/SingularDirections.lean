module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.SingularValues

import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric

/-!
# Canonical Singular Directions, Spectral Projections, and Contraction Localization

This module develops the singular-direction geometry of Section 2 and Lemma `l:z_close_to_s` of
`main.tex` (`arXiv:2501.15940`):

1. **Non-degenerate locus `IsDegenerate`** ($\mathscr{D} = \{A : \sigma_1(A) = \sigma_2(A)\}$):
   openness of $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$ and stability under adjoint,
   inverse, unitary multiplication, and nonzero scaling.
2. **Canonical singular directions `sDir` and `uDir`**: most contracted direction $s(A)$ and
   most expanded image direction $u(A) = s(A^*)^\perp$, uniqueness off $\mathscr{D}$, SVD
   characterization, inverse identity $u(A) = s(A^{-1})$, rank-1 kernel/range characterization,
   unitary covariance, and scaling invariance.
3. **Explicit orthogonal projections `sProj` and `uProj`**: proves `sProj A` and `uProj A`
   match `lineProjection (sDir A)` and `lineProjection (uDir A)` off $\mathscr{D}$, yielding
   global continuity of $s, u : \mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D} \to \mathbb{CP}^1$.
4. **Contraction localization (`\label{l:z_close_to_s}`)**:
   if $A \neq 0$ and $\|A \vec{z}\| < \delta$, then
   $d(z, s(A)) \le 2(\delta + \sigma_2(A)) / \sigma_1(A)$.

## Main declarations

* `Papers.«arxiv-2501.15940».IsDegenerate`, `isOpen_not_isDegenerate`.
* `Papers.«arxiv-2501.15940».sDir`, `Papers.«arxiv-2501.15940».uDir`, `cp1Perp_uDir`,
  `sDir_eq_of_svd`, `uDir_eq_of_svd`, `uDir_eq_sDir_inv`, `sDir_eq_ker_of_det_eq_zero`,
  `uDir_eq_range_of_det_eq_zero`.
* `Papers.«arxiv-2501.15940».sProj`, `Papers.«arxiv-2501.15940».uProj`,
  `toEuclideanCLM_sProj`, `toEuclideanCLM_uProj`, `continuousOn_sDir`, `continuousOn_uDir`.
* `Papers.«arxiv-2501.15940».cp1Dist_sDir_le_of_norm_apply_le`,
  `Papers.«arxiv-2501.15940».cp1Dist_sDir_le_of_norm_apply_lt` (`\label{l:z_close_to_s}`).

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`):
* Section 2 (L367, L408–416): `IsDegenerate`, `sDir`, `uDir`, `cp1Perp_uDir`,
  `uDir_eq_sDir_inv`, `continuousOn_sDir`, `continuousOn_uDir`.
* `\label{l:z_close_to_s}` (L598–620): `cp1Dist_sDir_le_of_norm_apply_lt`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Non-degenerate locus and canonical singular directions -/

section SingularDirections

/-- Degenerate locus $\mathscr{D} = \{A \in \mathrm{M}(2, \mathbb{C}) :
\sigma_1(A) = \sigma_2(A)\}$. -/
def IsDegenerate (A : Mat2ℂ) : Prop := sigma1 A = sigma2 A

/-- Unfolding identity for `IsDegenerate`. -/
theorem isDegenerate_def (A : Mat2ℂ) : IsDegenerate A ↔ sigma1 A = sigma2 A := by exact Iff.rfl

/-- `¬ IsDegenerate A` iff $\sigma_2(A) < \sigma_1(A)$. -/
theorem not_isDegenerate_iff {A : Mat2ℂ} : ¬ IsDegenerate A ↔ sigma2 A < sigma1 A := by
  rw [isDegenerate_def, lt_iff_le_and_ne]
  exact ⟨fun h ↦ ⟨sigma2_le_sigma1 A, Ne.symm h⟩, fun ⟨_, h⟩ ↦ Ne.symm h⟩

/-- `¬ IsDegenerate A` implies `0 < sigma1 A`. -/
theorem sigma1_pos_of_not_isDegenerate {A : Mat2ℂ} (hA : ¬ IsDegenerate A) : 0 < sigma1 A :=
  lt_of_le_of_lt (sigma2_nonneg A) (not_isDegenerate_iff.1 hA)

/-- Every nonzero singular matrix lies outside $\mathscr{D}$. -/
theorem not_isDegenerate_of_ne_zero_of_det_eq_zero {A : Mat2ℂ} (hA : A ≠ 0) (hdet : A.det = 0) :
    ¬ IsDegenerate A := by
  rw [not_isDegenerate_iff, sigma2_eq_zero_iff.2 hdet]
  exact sigma1_pos_iff.2 hA

/-- $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$ is open. -/
theorem isOpen_not_isDegenerate : IsOpen {A : Mat2ℂ | ¬ IsDegenerate A} := by
  have heq : {A : Mat2ℂ | ¬ IsDegenerate A} = {A : Mat2ℂ | sigma2 A < sigma1 A} := by
    ext A; exact not_isDegenerate_iff
  rw [heq]
  exact isOpen_lt continuous_sigma2 continuous_sigma1

/-- Conjugate transpose preserves `¬ IsDegenerate`. -/
theorem not_isDegenerate_conjTranspose {A : Mat2ℂ} :
    ¬ IsDegenerate Aᴴ ↔ ¬ IsDegenerate A := by
  simp [isDegenerate_def]

/-- Matrix inverse preserves `¬ IsDegenerate` on $\mathrm{GL}(2, \mathbb{C})$. -/
theorem not_isDegenerate_inv {A : Mat2ℂ} (hdet : A.det ≠ 0) :
    ¬ IsDegenerate A⁻¹ ↔ ¬ IsDegenerate A := by
  rw [not_isDegenerate_iff, not_isDegenerate_iff, sigma1_inv hdet, sigma2_inv hdet]
  have hs1 : 0 < sigma1 A := sigma1_pos_iff.2 (fun h ↦ hdet (by simp [h]))
  have hs2 : 0 < sigma2 A := sigma2_pos_iff.2 hdet
  exact inv_lt_inv₀ hs1 hs2

/-- Unitary left multiplication preserves `¬ IsDegenerate`. -/
theorem not_isDegenerate_unitary_mul (U : unitaryGroup (Fin 2) ℂ) {A : Mat2ℂ} :
    ¬ IsDegenerate ((U : Mat2ℂ) * A) ↔ ¬ IsDegenerate A := by
  simp [isDegenerate_def]

/-- Unitary right multiplication preserves `¬ IsDegenerate`. -/
theorem not_isDegenerate_mul_unitary {A : Mat2ℂ} (V : unitaryGroup (Fin 2) ℂ) :
    ¬ IsDegenerate (A * (V : Mat2ℂ)) ↔ ¬ IsDegenerate A := by
  simp [isDegenerate_def]

/-- Nonzero scalar multiplication preserves `¬ IsDegenerate`. -/
theorem not_isDegenerate_smul {c : ℂ} (hc : c ≠ 0) {A : Mat2ℂ} :
    ¬ IsDegenerate (c • A) ↔ ¬ IsDegenerate A := by
  simp only [isDegenerate_def, sigma1_smul, sigma2_smul, mul_eq_mul_left_iff, norm_eq_zero,
    hc, or_false]

/-- Orthogonal complement of `cp1Infty` is `cp1Zero`. -/
@[simp, grind =]
theorem cp1Perp_cp1Infty : cp1Perp cp1Infty = cp1Zero := by
  rw [cp1Infty_eq_ofNeZero, cp1Perp_ofNeZero, cp1Zero_eq_cp1Affine, cp1Affine_eq_ofNeZero,
    ofNeZero_eq_ofNeZero_iff]
  refine ⟨-1, by norm_num, ?_⟩
  ext i
  fin_cases i <;> simp [vecPerp_zero, vecPerp_one]

/-- Orthogonal complement of `cp1Zero` is `cp1Infty`. -/
theorem cp1Perp_cp1Zero : cp1Perp cp1Zero = cp1Infty := by
  rw [← cp1Perp_cp1Infty, cp1Perp_cp1Perp]

/-- Unitary `matAct` commutes with `cp1Perp`. -/
theorem cp1Perp_unitary_matAct (U : unitaryGroup (Fin 2) ℂ) (p : CP1) :
    cp1Perp (matAct (U : Mat2ℂ) p) = matAct (U : Mat2ℂ) (cp1Perp p) := by
  have horth : IsOrthogonal (matAct (U : Mat2ℂ) p) (matAct (U : Mat2ℂ) (cp1Perp p)) := by
    rw [← cp1Dist_eq_two_iff, cp1Dist_unitary_matAct, cp1Dist_cp1Perp_self]
  exact (eq_cp1Perp_of_isOrthogonal horth).symm

/-- Most contracted projective direction $s(A) \in \mathbb{CP}^1$ of
$A \in \mathrm{M}(2, \mathbb{C})$, canonically determined off $\mathscr{D}$ as $V(A) \cdot \infty$.
-/
def sDir (A : Mat2ℂ) : CP1 :=
  matAct ((exists_svd A).choose_spec.choose : Mat2ℂ) cp1Infty

/-- Most expanded projective image direction $u(A) \in \mathbb{CP}^1$, defined via
$u(A) = s(A^*)^\perp$. -/
def uDir (A : Mat2ℂ) : CP1 :=
  cp1Perp (sDir Aᴴ)

/-- Unfolding identity for `uDir`. -/
theorem uDir_def (A : Mat2ℂ) : uDir A = cp1Perp (sDir Aᴴ) := by rfl

/-- Duality identity $u(A)^\perp = s(A^*)$ holds unconditionally for all $A$. -/
@[simp, grind =]
theorem cp1Perp_uDir (A : Mat2ℂ) : cp1Perp (uDir A) = sDir Aᴴ := by
  rw [uDir_def, cp1Perp_cp1Perp]

private theorem norm_unitary_single (V : unitaryGroup (Fin 2) ℂ) (k : Fin 2) :
    ‖(V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single k 1)‖ = 1 := by
  have hlin : (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single k 1) =
      UnitaryGroup.toLinearIsometryEquiv V (EuclideanSpace.single k 1) := by
    ext i; simp [toEuclideanLin, UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [hlin, LinearIsometryEquiv.norm_map]; simp

private theorem unitary_single_ne_zero (V : unitaryGroup (Fin 2) ℂ) (k : Fin 2) :
    (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single k 1) ≠ 0 := by
  intro h0
  have h := norm_unitary_single V k
  rw [h0, norm_zero] at h
  norm_num at h

private theorem det_unitary_ne_zero (U : unitaryGroup (Fin 2) ℂ) : (U : Mat2ℂ).det ≠ 0 := by
  intro h0
  have h := norm_det_unitary U
  rw [h0, norm_zero] at h
  norm_num at h

private theorem single_zero_mem_cp1Zero :
    EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ lineSubmodule cp1Zero := by
  rw [cp1Zero_eq_cp1Affine, cp1Affine_eq_ofNeZero, lineSubmodule_ofNeZero]
  have heq : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) =
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ (0 : ℂ))) := by
    ext i; fin_cases i <;> simp
  rw [heq]
  exact Submodule.mem_span_singleton_self _

private theorem single_one_mem_cp1Infty :
    EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ lineSubmodule cp1Infty := by
  rw [cp1Infty_eq_ofNeZero, lineSubmodule_ofNeZero]
  exact Submodule.mem_span_singleton_self _

private theorem conjTranspose_mul_self_of_svd {A : Mat2ℂ} {U V : unitaryGroup (Fin 2) ℂ}
    (hsvd : A = (U : Mat2ℂ) * Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)] * (V : Mat2ℂ)ᴴ) :
    Aᴴ * A = (V : Mat2ℂ) *
      Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] * (V : Mat2ℂ)ᴴ := by
  have hU : (U : Mat2ℂ)ᴴ * (U : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 U.property
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  have hD : Dᴴ = D := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hDD : D * D = Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp [sq]
  have hsvd' : A = (U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ := hsvd
  calc Aᴴ * A
      = ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ)ᴴ * ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ) :=
        congrArg (fun M ↦ Mᴴ * M) hsvd'
    _ = (V : Mat2ℂ) * D * ((U : Mat2ℂ)ᴴ * (U : Mat2ℂ)) * D * (V : Mat2ℂ)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hD]
        simp only [Matrix.mul_assoc]
    _ = (V : Mat2ℂ) * (D * D) * (V : Mat2ℂ)ᴴ := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hDD]

/-- For any SVD $A = U \mathrm{diag}(\sigma_1, \sigma_2) V^*$, unit vectors in
$V \cdot \infty$ achieve $\|A v\| = \sigma_2(A)$. -/
theorem norm_apply_eq_sigma2_of_svd {A : Mat2ℂ} {U V : unitaryGroup (Fin 2) ℂ}
    (hsvd : A = (U : Mat2ℂ) * Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)] * (V : Mat2ℂ)ᴴ)
    {v : EuclideanSpace ℂ (Fin 2)} (hv_norm : ‖v‖ = 1)
    (hv_mem : v ∈ lineSubmodule (matAct (V : Mat2ℂ) cp1Infty)) :
    ‖A.toEuclideanLin v‖ = sigma2 A := by
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  have hne := unitary_single_ne_zero V 1
  have hcol : (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1) ∈
      lineSubmodule (matAct (V : Mat2ℂ) cp1Infty) := by
    rw [ne_zero_mem_lineSubmodule_iff hne,
      ← matAct_eq_ofNeZero (by simp) single_one_mem_cp1Infty hne]
  have hspan : lineSubmodule (matAct (V : Mat2ℂ) cp1Infty) =
      ℂ ∙ (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1) := by
    rw [← (ne_zero_mem_lineSubmodule_iff hne _).1 hcol, lineSubmodule_ofNeZero hne]
  rw [hspan, Submodule.mem_span_singleton] at hv_mem
  rcases hv_mem with ⟨c, rfl⟩
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_smul, norm_unitary_single V 1, mul_one] at hv_norm
    exact hv_norm
  have hVhV : (V : Mat2ℂ)ᴴ * (V : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 V.property
  have h1 : A.toEuclideanLin ((V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1)) =
      UnitaryGroup.toLinearIsometryEquiv U (D.toEuclideanLin (EuclideanSpace.single 1 1)) := by
    have h0 : A.toEuclideanLin ((V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1)) =
        ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ).toEuclideanLin
          ((V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1)) :=
      congrArg (fun M : Mat2ℂ ↦ M.toEuclideanLin _) hsvd
    rw [h0]
    ext i
    simp only [toEuclideanLin, toLpLin_apply, UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc ((U : Mat2ℂ) * D), hVhV, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [map_smul, norm_smul, hc_norm, one_mul, h1, LinearIsometryEquiv.norm_map,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [D, toEuclideanLin, Real.norm_of_nonneg (sigma2_nonneg A), Real.sqrt_sq (sigma2_nonneg A)]

/-- For any SVD $A = U \mathrm{diag}(\sigma_1, \sigma_2) V^*$, unit vectors in $V \cdot 0$
achieve $\|A v\| = \sigma_1(A)$. -/
theorem norm_apply_eq_sigma1_of_svd {A : Mat2ℂ} {U V : unitaryGroup (Fin 2) ℂ}
    (hsvd : A = (U : Mat2ℂ) * Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)] * (V : Mat2ℂ)ᴴ)
    {v : EuclideanSpace ℂ (Fin 2)} (hv_norm : ‖v‖ = 1)
    (hv_mem : v ∈ lineSubmodule (matAct (V : Mat2ℂ) cp1Zero)) :
    ‖A.toEuclideanLin v‖ = sigma1 A := by
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  have hne := unitary_single_ne_zero V 0
  have hcol : (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 0 1) ∈
      lineSubmodule (matAct (V : Mat2ℂ) cp1Zero) := by
    rw [ne_zero_mem_lineSubmodule_iff hne,
      ← matAct_eq_ofNeZero (by simp) single_zero_mem_cp1Zero hne]
  have hspan : lineSubmodule (matAct (V : Mat2ℂ) cp1Zero) =
      ℂ ∙ (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 0 1) := by
    rw [← (ne_zero_mem_lineSubmodule_iff hne _).1 hcol, lineSubmodule_ofNeZero hne]
  rw [hspan, Submodule.mem_span_singleton] at hv_mem
  rcases hv_mem with ⟨c, rfl⟩
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_smul, norm_unitary_single V 0, mul_one] at hv_norm
    exact hv_norm
  have hVhV : (V : Mat2ℂ)ᴴ * (V : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 V.property
  have h1 : A.toEuclideanLin ((V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 0 1)) =
      UnitaryGroup.toLinearIsometryEquiv U (D.toEuclideanLin (EuclideanSpace.single 0 1)) := by
    have h0 : A.toEuclideanLin ((V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 0 1)) =
        ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ).toEuclideanLin
          ((V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 0 1)) :=
      congrArg (fun M : Mat2ℂ ↦ M.toEuclideanLin _) hsvd
    rw [h0]
    ext i
    simp only [toEuclideanLin, toLpLin_apply, UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc ((U : Mat2ℂ) * D), hVhV, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [map_smul, norm_smul, hc_norm, one_mul, h1, LinearIsometryEquiv.norm_map,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [D, toEuclideanLin, Real.norm_of_nonneg (sigma1_nonneg A), Real.sqrt_sq (sigma1_nonneg A)]

/-- Every unit vector in `lineSubmodule (sDir A)` satisfies $\|A v\| = \sigma_2(A)$. -/
theorem norm_apply_sDir (A : Mat2ℂ) {v : EuclideanSpace ℂ (Fin 2)}
    (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ lineSubmodule (sDir A)) :
    ‖A.toEuclideanLin v‖ = sigma2 A :=
  norm_apply_eq_sigma2_of_svd (exists_svd A).choose_spec.choose_spec hv_norm hv_mem

/-- Every unit vector in `lineSubmodule (cp1Perp (sDir A))` satisfies $\|A v\| = \sigma_1(A)$. -/
theorem norm_apply_cp1Perp_sDir (A : Mat2ℂ) {v : EuclideanSpace ℂ (Fin 2)}
    (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ lineSubmodule (cp1Perp (sDir A))) :
    ‖A.toEuclideanLin v‖ = sigma1 A := by
  have hperp : cp1Perp (sDir A) = matAct ((exists_svd A).choose_spec.choose : Mat2ℂ) cp1Zero := by
    rw [sDir, cp1Perp_unitary_matAct, cp1Perp_cp1Infty]
  rw [hperp] at hv_mem
  exact norm_apply_eq_sigma1_of_svd (exists_svd A).choose_spec.choose_spec hv_norm hv_mem

/-- Uniqueness characterization of `sDir A` off $\mathscr{D}$: if $A \notin \mathscr{D}$ and
unit vector $v \in L_p$ satisfies $\|A v\| = \sigma_2(A)$, then $p = s(A)$. -/
theorem eq_sDir_of_norm_apply_eq_sigma2 {A : Mat2ℂ} (hA : ¬ IsDegenerate A) {p : CP1}
    {v : EuclideanSpace ℂ (Fin 2)} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ lineSubmodule p)
    (hAv : ‖A.toEuclideanLin v‖ = sigma2 A) : p = sDir A := by
  obtain ⟨es, hes_norm, hes_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir A)
  obtain ⟨ep, c₁, c₂, hep_norm, hep_mem, horth_es_ep, hv_eq, hc_sq, hc₂_dist, _⟩ :=
    unit_decomp_of_unit_mem_lineSubmodule hes_norm hes_mem hv_norm
  have hAs : ‖A.toEuclideanLin es‖ = sigma2 A := norm_apply_sDir A hes_norm hes_mem
  have hAp : ‖A.toEuclideanLin ep‖ = sigma1 A := norm_apply_cp1Perp_sDir A hep_norm hep_mem
  have horth_img : inner ℂ (A.toEuclideanLin es) (A.toEuclideanLin ep) = 0 := by
    let V0 := (exists_svd A).choose_spec.choose
    have hAA : Aᴴ * A = (V0 : Mat2ℂ) *
        Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] * (V0 : Mat2ℂ)ᴴ :=
      conjTranspose_mul_self_of_svd (exists_svd A).choose_spec.choose_spec
    have hne := unitary_single_ne_zero V0 1
    have hmem1 : (V0 : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1) ∈
        lineSubmodule (matAct (V0 : Mat2ℂ) cp1Infty) := by
      rw [ne_zero_mem_lineSubmodule_iff hne,
        ← matAct_eq_ofNeZero (by simp) single_one_mem_cp1Infty hne]
    have hsp : lineSubmodule (sDir A) =
        ℂ ∙ (V0 : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1) := by
      rw [sDir, ← (ne_zero_mem_lineSubmodule_iff hne _).1 hmem1, lineSubmodule_ofNeZero hne]
    rw [hsp, Submodule.mem_span_singleton] at hes_mem
    rcases hes_mem with ⟨α, rfl⟩
    let w0 : EuclideanSpace ℂ (Fin 2) :=
      α • (V0 : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1)
    have hAAs : (Aᴴ * A).toEuclideanLin w0 = ((sigma2 A ^ 2 : ℝ) : ℂ) • w0 := by
      change (Aᴴ * A).toEuclideanLin (α • (V0 : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1)) =
        ((sigma2 A ^ 2 : ℝ) : ℂ) • (α • (V0 : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1))
      rw [map_smul, smul_comm]
      congr 1
      have hVhV : (V0 : Mat2ℂ)ᴴ * (V0 : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 V0.property
      ext i
      simp only [hAA, toEuclideanLin, toLpLin_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc ((V0 : Mat2ℂ) * _), hVhV, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
      have hvec : Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma2 A : ℂ) ^ 2] *ᵥ
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp =
          ((sigma2 A ^ 2 : ℝ) : ℂ) • (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp := by
        ext j; fin_cases j <;> simp [Matrix.mulVec_diagonal]
      rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hstep1 : inner ℂ (A.toEuclideanLin w0) (A.toEuclideanLin ep) =
        inner ℂ ((Aᴴ * A).toEuclideanLin w0) ep := by
      rw [← Matrix.toEuclideanCLM_apply A w0, ← Matrix.toEuclideanCLM_apply A ep,
        ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
        Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
      congr 1; ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
    calc inner ℂ (A.toEuclideanLin w0) (A.toEuclideanLin ep)
        = inner ℂ ((Aᴴ * A).toEuclideanLin w0) ep := hstep1
      _ = inner ℂ (((sigma2 A ^ 2 : ℝ) : ℂ) • w0) ep := by rw [hAAs]
      _ = 0 := by rw [inner_smul_left, horth_es_ep, mul_zero]
  have hnorm_sq : ‖A.toEuclideanLin v‖ ^ 2 =
      ‖c₁‖ ^ 2 * sigma2 A ^ 2 + ‖c₂‖ ^ 2 * sigma1 A ^ 2 := by
    have hmap : A.toEuclideanLin v = c₁ • A.toEuclideanLin es + c₂ • A.toEuclideanLin ep := by
      rw [hv_eq, map_add, map_smul, map_smul]
    have horth' : inner ℂ (c₁ • A.toEuclideanLin es) (c₂ • A.toEuclideanLin ep) = 0 := by
      rw [inner_smul_left, inner_smul_right, horth_img, mul_zero, mul_zero]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
    rw [← hmap, norm_smul, norm_smul, hAs, hAp] at hpy
    nlinarith
  have hlt : sigma2 A ^ 2 < sigma1 A ^ 2 := by
    have h1 := not_isDegenerate_iff.1 hA
    nlinarith [sigma2_nonneg A, sigma1_nonneg A]
  have hc₂_zero : ‖c₂‖ = 0 := by
    rw [hAv] at hnorm_sq
    have : ‖c₂‖ ^ 2 * (sigma1 A ^ 2 - sigma2 A ^ 2) = 0 := by nlinarith
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 this).resolve_right (by linarith))
  have hv_mk : mk 1 ⟨v, mem_sphere_zero_iff_norm.2 hv_norm⟩ = p :=
    (unit_mem_lineSubmodule_iff _ _).1 hv_mem
  rw [hv_mk, hc₂_zero, mul_zero] at hc₂_dist
  exact cp1Dist_eq_zero_iff.1 hc₂_dist.symm

/-- For $A \notin \mathscr{D}$ and any SVD $A = U \mathrm{diag}(\sigma_1, \sigma_2) V^*$,
$s(A) = V \cdot \infty$. -/
theorem sDir_eq_of_svd {A : Mat2ℂ} (hA : ¬ IsDegenerate A) {U V : unitaryGroup (Fin 2) ℂ}
    (hsvd : A = (U : Mat2ℂ) * Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)] * (V : Mat2ℂ)ᴴ) :
    sDir A = matAct (V : Mat2ℂ) cp1Infty := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule (matAct (V : Mat2ℂ) cp1Infty)
  exact (eq_sDir_of_norm_apply_eq_sigma2 hA hv_norm hv_mem
    (norm_apply_eq_sigma2_of_svd hsvd hv_norm hv_mem)).symm

/-- For $A \notin \mathscr{D}$ and any SVD $A = U \mathrm{diag}(\sigma_1, \sigma_2) V^*$,
$u(A) = U \cdot 0$. -/
theorem uDir_eq_of_svd {A : Mat2ℂ} (hA : ¬ IsDegenerate A) {U V : unitaryGroup (Fin 2) ℂ}
    (hsvd : A = (U : Mat2ℂ) * Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)] * (V : Mat2ℂ)ᴴ) :
    uDir A = matAct (U : Mat2ℂ) cp1Zero := by
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  have hD : Dᴴ = Matrix.diagonal ![(sigma1 Aᴴ : ℂ), (sigma2 Aᴴ : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hsvdH : Aᴴ = (V : Mat2ℂ) *
      Matrix.diagonal ![(sigma1 Aᴴ : ℂ), (sigma2 Aᴴ : ℂ)] * (U : Mat2ℂ)ᴴ := by
    calc Aᴴ
        = ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ)ᴴ := congrArg Matrix.conjTranspose hsvd
      _ = (V : Mat2ℂ) * Dᴴ * (U : Mat2ℂ)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [hD]
  have hsH : sDir Aᴴ = matAct (U : Mat2ℂ) cp1Infty :=
    sDir_eq_of_svd (not_isDegenerate_conjTranspose.2 hA) hsvdH
  rw [uDir_def, hsH, cp1Perp_unitary_matAct, cp1Perp_cp1Infty]

/-- Every unit vector in `lineSubmodule (uDir A)` satisfies $\|A^* w\| = \sigma_1(A)$. -/
theorem norm_conjTranspose_apply_uDir (A : Mat2ℂ) {w : EuclideanSpace ℂ (Fin 2)}
    (hw_norm : ‖w‖ = 1) (hw_mem : w ∈ lineSubmodule (uDir A)) :
    ‖Aᴴ.toEuclideanLin w‖ = sigma1 A := by
  rw [← sigma1_conjTranspose A]
  exact norm_apply_cp1Perp_sDir Aᴴ hw_norm hw_mem

/-- Inverse direction identity: for $A \in \mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$,
$u(A) = s(A^{-1})$. -/
theorem uDir_eq_sDir_inv {A : Mat2ℂ} (hdet : A.det ≠ 0) (hA : ¬ IsDegenerate A) :
    uDir A = sDir A⁻¹ := by
  obtain ⟨U, V, hsvd⟩ := exists_svd A
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  let Dinv : Mat2ℂ := Matrix.diagonal ![(sigma1 A⁻¹ : ℂ), (sigma2 A⁻¹ : ℂ)]
  have hs1 : 0 < sigma1 A := sigma1_pos_of_not_isDegenerate hA
  have hs2 : 0 < sigma2 A := sigma2_pos_iff.2 hdet
  let Jmat : Mat2ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hJ_unit : Jmat ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Jmat, Matrix.mul_apply, Fin.sum_univ_two]
  let J : unitaryGroup (Fin 2) ℂ := ⟨Jmat, hJ_unit⟩
  have hinv_svd : A⁻¹ = ((V * J : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) * Dinv *
      ((U * J : unitaryGroup (Fin 2) ℂ) : Mat2ℂ)ᴴ := by
    have hmul : A * (((V * J : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) * Dinv *
        ((U * J : unitaryGroup (Fin 2) ℂ) : Mat2ℂ)ᴴ) = 1 := by
      have hVhV : (V : Mat2ℂ)ᴴ * (V : Mat2ℂ) = 1 := mem_unitaryGroup_iff'.1 V.property
      have hUUh : (U : Mat2ℂ) * (U : Mat2ℂ)ᴴ = 1 := mem_unitaryGroup_iff.1 U.property
      have hmid : Jmat * Dinv * Jmatᴴ =
          Matrix.diagonal ![(sigma1 A : ℂ)⁻¹, (sigma2 A : ℂ)⁻¹] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Dinv, Jmat, Matrix.mul_apply, Fin.sum_univ_two, sigma1_inv hdet, sigma2_inv hdet]
      have hmid' : D * Matrix.diagonal ![(sigma1 A : ℂ)⁻¹, (sigma2 A : ℂ)⁻¹] = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext i; fin_cases i
        · simp [Complex.ofReal_ne_zero.2 hs1.ne']
        · simp [Complex.ofReal_ne_zero.2 hs2.ne']
      calc A * (((V * J : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) * Dinv *
              ((U * J : unitaryGroup (Fin 2) ℂ) : Mat2ℂ)ᴴ)
          = ((U : Mat2ℂ) * D * (V : Mat2ℂ)ᴴ) * (((V * J : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) * Dinv *
              ((U * J : unitaryGroup (Fin 2) ℂ) : Mat2ℂ)ᴴ) := congrArg (fun M ↦ M * _) hsvd
        _ = (U : Mat2ℂ) * D * ((V : Mat2ℂ)ᴴ * (V : Mat2ℂ)) *
              (Jmat * Dinv * Jmatᴴ) * (U : Mat2ℂ)ᴴ := by
            simp only [Submonoid.coe_mul, J, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (U : Mat2ℂ) * (D * Matrix.diagonal ![(sigma1 A : ℂ)⁻¹, (sigma2 A : ℂ)⁻¹]) *
              (U : Mat2ℂ)ᴴ := by
            rw [hVhV, Matrix.mul_one, hmid]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hmid', Matrix.mul_one, hUUh]
    exact Matrix.inv_eq_right_inv hmul
  have hs_inv := sDir_eq_of_svd ((not_isDegenerate_inv hdet).2 hA) hinv_svd
  have hJ_infty : matAct (J : Mat2ℂ) cp1Infty = cp1Zero := by
    rw [matAct_cp1Infty (J : Mat2ℂ) (by simp [J, Jmat])]
    simp [J, Jmat, cp1Zero_eq_cp1Affine]
  rw [uDir_eq_of_svd hA hsvd, hs_inv, Submonoid.coe_mul,
    matAct_mul (notInKernel_of_det_ne_zero (det_unitary_ne_zero J) _)
      (notInKernel_of_det_ne_zero (det_unitary_ne_zero U) _),
    hJ_infty]

/-- For a nonzero singular matrix $A$ ($\det A = 0$), $s(A)$ equals $\ker A$. -/
theorem sDir_eq_ker_of_det_eq_zero {A : Mat2ℂ} (hA : A ≠ 0) (hdet : A.det = 0) :
    lineSubmodule (sDir A) = LinearMap.ker A.toEuclideanLin := by
  have hle : lineSubmodule (sDir A) ≤ LinearMap.ker A.toEuclideanLin := by
    obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir A)
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
    have hsp : lineSubmodule (sDir A) = ℂ ∙ v := by
      rw [← (ne_zero_mem_lineSubmodule_iff hv0 _).1 hv_mem, lineSubmodule_ofNeZero hv0]
    rw [hsp, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    have hnv : ‖A.toEuclideanLin v‖ = 0 := by
      rw [norm_apply_sDir A hv_norm hv_mem, sigma2_eq_zero_iff.2 hdet]
    exact norm_eq_zero.1 hnv
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 : Module.finrank ℂ (lineSubmodule (sDir A)) = 1 := finrank_lineSubmodule (sDir A)
  have hker_lt : Module.finrank ℂ (LinearMap.ker A.toEuclideanLin) < 2 := by
    by_contra hge
    push Not at hge
    have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    have htop : LinearMap.ker A.toEuclideanLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (by rw [hdim]; exact hge))
    apply hA
    ext i j
    have hmem : EuclideanSpace.single j (1 : ℂ) ∈ LinearMap.ker A.toEuclideanLin := by
      rw [htop]; trivial
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x i) hmem
    simpa [toEuclideanLin, Matrix.mulVec_single] using h0
  have hker_ge : 1 ≤ Module.finrank ℂ (LinearMap.ker A.toEuclideanLin) :=
    h1 ▸ Submodule.finrank_mono hle
  rw [h1]
  exact le_antisymm hker_ge (Nat.lt_succ_iff.1 hker_lt)

/-- For a nonzero singular matrix $A$ ($\det A = 0$), $u(A)$ equals $\mathrm{range}\, A$. -/
theorem uDir_eq_range_of_det_eq_zero {A : Mat2ℂ} (hA : A ≠ 0) (hdet : A.det = 0) :
    lineSubmodule (uDir A) = LinearMap.range A.toEuclideanLin := by
  have hAH : Aᴴ ≠ 0 := fun h ↦ hA (by simpa using congrArg Matrix.conjTranspose h)
  have hdetH : Aᴴ.det = 0 := by rw [Matrix.det_conjTranspose, hdet, star_zero]
  have hkerH : lineSubmodule (sDir Aᴴ) = LinearMap.ker Aᴴ.toEuclideanLin :=
    sDir_eq_ker_of_det_eq_zero hAH hdetH
  have hle : LinearMap.range A.toEuclideanLin ≤ lineSubmodule (uDir A) := by
    rintro y ⟨x, rfl⟩
    obtain ⟨w, hw_norm, hw_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir Aᴴ)
    have hAw : Aᴴ.toEuclideanLin w = 0 := by
      rw [← LinearMap.mem_ker, ← hkerH]; exact hw_mem
    have horth : inner ℂ w (A.toEuclideanLin x) = 0 := by
      rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_left,
        Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply, hAw, inner_zero_left]
    have hperp_eq : (lineSubmodule (sDir Aᴴ))ᗮ = lineSubmodule (uDir A) := by
      have hsub : lineSubmodule (uDir A) ≤ (lineSubmodule (sDir Aᴴ))ᗮ := by
        obtain ⟨u, hu_norm, hu_mem⟩ := exists_unitVec_mem_lineSubmodule (uDir A)
        have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
        have hsp : lineSubmodule (uDir A) = ℂ ∙ u := by
          rw [← (ne_zero_mem_lineSubmodule_iff hu0 _).1 hu_mem, lineSubmodule_ofNeZero hu0]
        rw [hsp, Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
        intro z hz
        have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
        have hspw : lineSubmodule (sDir Aᴴ) = ℂ ∙ w := by
          rw [← (ne_zero_mem_lineSubmodule_iff hw0 _).1 hw_mem, lineSubmodule_ofNeZero hw0]
        rw [hspw, Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        rw [inner_smul_left]
        have ho : IsOrthogonal (sDir Aᴴ) (uDir A) := by
          rw [uDir_def]; exact isOrthogonal_cp1Perp _
        have hwm : mk 1 ⟨w, mem_sphere_zero_iff_norm.2 hw_norm⟩ = sDir Aᴴ :=
          (unit_mem_lineSubmodule_iff _ _).1 hw_mem
        have hum : mk 1 ⟨u, mem_sphere_zero_iff_norm.2 hu_norm⟩ = uDir A :=
          (unit_mem_lineSubmodule_iff _ _).1 hu_mem
        rw [← hwm, ← hum, isOrthogonal_mk_iff] at ho
        rw [ho, mul_zero]
      exact (Submodule.eq_of_le_of_finrank_eq hsub
        (by rw [finrank_lineSubmodule, finrank_orthogonal_lineSubmodule])).symm
    rw [← hperp_eq, Submodule.mem_orthogonal]
    intro z hz
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
    have hspw : lineSubmodule (sDir Aᴴ) = ℂ ∙ w := by
      rw [← (ne_zero_mem_lineSubmodule_iff hw0 _).1 hw_mem, lineSubmodule_ofNeZero hw0]
    rw [hspw, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    rw [inner_smul_left, horth, mul_zero]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have h1 : Module.finrank ℂ (lineSubmodule (uDir A)) = 1 := finrank_lineSubmodule (uDir A)
  have hrange_pos : 1 ≤ Module.finrank ℂ (LinearMap.range A.toEuclideanLin) := by
    by_contra h0
    push Not at h0
    have hbot : LinearMap.range A.toEuclideanLin = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    apply hA
    ext i j
    have hmem : A.toEuclideanLin (EuclideanSpace.single j 1) ∈ (⊥ : Submodule ℂ _) := by
      rw [← hbot]; exact ⟨EuclideanSpace.single j 1, rfl⟩
    have hzero := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x i)
      ((Submodule.mem_bot ℂ).1 hmem)
    simpa [toEuclideanLin, Matrix.mulVec_single] using hzero
  have hrange_le : Module.finrank ℂ (LinearMap.range A.toEuclideanLin) ≤ 1 :=
    h1 ▸ Submodule.finrank_mono hle
  rw [h1]
  omega

/-- Left unitary invariance of `sDir` off $\mathscr{D}$. -/
theorem sDir_unitary_mul (U : unitaryGroup (Fin 2) ℂ) {A : Mat2ℂ} (hA : ¬ IsDegenerate A) :
    sDir ((U : Mat2ℂ) * A) = sDir A := by
  obtain ⟨U₀, V₀, hsvd⟩ := exists_svd A
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  have hsvd' : (U : Mat2ℂ) * A = ((U * U₀ : unitaryGroup (Fin 2) ℂ) : Mat2ℂ) *
      Matrix.diagonal ![(sigma1 ((U : Mat2ℂ) * A) : ℂ), (sigma2 ((U : Mat2ℂ) * A) : ℂ)] *
      (V₀ : Mat2ℂ)ᴴ := by
    rw [sigma1_unitary_mul, sigma2_unitary_mul, Submonoid.coe_mul]
    calc (U : Mat2ℂ) * A
        = (U : Mat2ℂ) * ((U₀ : Mat2ℂ) * D * (V₀ : Mat2ℂ)ᴴ) :=
            congrArg (fun M ↦ (U : Mat2ℂ) * M) hsvd
      _ = (U : Mat2ℂ) * (U₀ : Mat2ℂ) * D * (V₀ : Mat2ℂ)ᴴ := by simp only [Matrix.mul_assoc]
  rw [sDir_eq_of_svd ((not_isDegenerate_unitary_mul U).2 hA) hsvd', sDir_eq_of_svd hA hsvd]

/-- Right unitary covariance of `sDir` off $\mathscr{D}$. -/
theorem sDir_mul_unitary {A : Mat2ℂ} (hA : ¬ IsDegenerate A) (V : unitaryGroup (Fin 2) ℂ) :
    sDir (A * (V : Mat2ℂ)) = matAct (V : Mat2ℂ)ᴴ (sDir A) := by
  obtain ⟨U₀, V₀, hsvd⟩ := exists_svd A
  let D : Mat2ℂ := Matrix.diagonal ![(sigma1 A : ℂ), (sigma2 A : ℂ)]
  have hsvd' : A * (V : Mat2ℂ) = (U₀ : Mat2ℂ) *
      Matrix.diagonal ![(sigma1 (A * (V : Mat2ℂ)) : ℂ), (sigma2 (A * (V : Mat2ℂ)) : ℂ)] *
      ((star V * V₀ : unitaryGroup (Fin 2) ℂ) : Mat2ℂ)ᴴ := by
    rw [sigma1_mul_unitary, sigma2_mul_unitary, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    change A * (V : Mat2ℂ) = (U₀ : Mat2ℂ) * D * ((V₀ : Mat2ℂ)ᴴ * (star (V : Mat2ℂ))ᴴ)
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    calc A * (V : Mat2ℂ)
        = ((U₀ : Mat2ℂ) * D * (V₀ : Mat2ℂ)ᴴ) * (V : Mat2ℂ) :=
            congrArg (fun M ↦ M * (V : Mat2ℂ)) hsvd
      _ = (U₀ : Mat2ℂ) * D * ((V₀ : Mat2ℂ)ᴴ * (V : Mat2ℂ)) := by simp only [Matrix.mul_assoc]
  rw [sDir_eq_of_svd ((not_isDegenerate_mul_unitary V).2 hA) hsvd', sDir_eq_of_svd hA hsvd,
    Submonoid.coe_mul, matAct_mul (notInKernel_of_det_ne_zero (det_unitary_ne_zero V₀) _)
      (notInKernel_of_det_ne_zero (det_unitary_ne_zero (star V)) _)]
  change matAct (star (V : Mat2ℂ)) (matAct (↑V₀) cp1Infty) = matAct (↑V)ᴴ (matAct (↑V₀) cp1Infty)
  rw [Matrix.star_eq_conjTranspose]

/-- Left unitary covariance of `uDir` off $\mathscr{D}$. -/
theorem uDir_unitary_mul (U : unitaryGroup (Fin 2) ℂ) {A : Mat2ℂ} (hA : ¬ IsDegenerate A) :
    uDir ((U : Mat2ℂ) * A) = matAct (U : Mat2ℂ) (uDir A) := by
  rw [uDir_def, uDir_def, Matrix.conjTranspose_mul]
  have h := sDir_mul_unitary (not_isDegenerate_conjTranspose.2 hA) (star U)
  change sDir (Aᴴ * star (U : Mat2ℂ)) = matAct (star (U : Mat2ℂ))ᴴ (sDir Aᴴ) at h
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  rw [h, cp1Perp_unitary_matAct]

/-- Right unitary invariance of `uDir` off $\mathscr{D}$. -/
theorem uDir_mul_unitary {A : Mat2ℂ} (hA : ¬ IsDegenerate A) (V : unitaryGroup (Fin 2) ℂ) :
    uDir (A * (V : Mat2ℂ)) = uDir A := by
  rw [uDir_def, uDir_def, Matrix.conjTranspose_mul]
  have h := sDir_unitary_mul (star V) (not_isDegenerate_conjTranspose.2 hA)
  change sDir (star (V : Mat2ℂ) * Aᴴ) = sDir Aᴴ at h
  rw [Matrix.star_eq_conjTranspose] at h
  exact congrArg cp1Perp h

/-- Nonzero scalar scaling preserves `sDir` off $\mathscr{D}$. -/
theorem sDir_smul {c : ℂ} (hc : c ≠ 0) {A : Mat2ℂ} (hA : ¬ IsDegenerate A) :
    sDir (c • A) = sDir A := by
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir A)
  have hv_norm_c : ‖(c • A).toEuclideanLin v‖ = sigma2 (c • A) := by
    have hlin : (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
      ext i; simp [toEuclideanLin]
    rw [hlin, norm_smul, norm_apply_sDir A hv_norm hv_mem, sigma2_smul]
  exact (eq_sDir_of_norm_apply_eq_sigma2 ((not_isDegenerate_smul hc).2 hA)
    hv_norm hv_mem hv_norm_c).symm

/-- Nonzero scalar scaling preserves `uDir` off $\mathscr{D}$. -/
theorem uDir_smul {c : ℂ} (hc : c ≠ 0) {A : Mat2ℂ} (hA : ¬ IsDegenerate A) :
    uDir (c • A) = uDir A := by
  rw [uDir_def, uDir_def, Matrix.conjTranspose_smul,
    sDir_smul (star_ne_zero.2 hc) (not_isDegenerate_conjTranspose.2 hA)]

end SingularDirections

/-! ### 2. Explicit spectral projections, global continuity, and Lemma `l:z_close_to_s` -/

section SpectralProjections

/-- Explicit orthogonal projection onto `sDir A` for $A \notin \mathscr{D}$:
$P_{s(A)} = (\sigma_1^2 I - A^* A) / (\sigma_1^2 - \sigma_2^2)$. -/
def sProj (A : Mat2ℂ) : Mat2ℂ :=
  ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹ •
    (((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) - Aᴴ * A)

/-- Unfolding identity for `sProj`. -/
theorem sProj_def (A : Mat2ℂ) :
    sProj A = ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹ •
      (((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) - Aᴴ * A) := by rfl

/-- Explicit orthogonal projection onto `uDir A` for $A \notin \mathscr{D}$:
$P_{u(A)} = (A A^* - \sigma_2^2 I) / (\sigma_1^2 - \sigma_2^2)$. -/
def uProj (A : Mat2ℂ) : Mat2ℂ :=
  ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹ •
    (A * Aᴴ - ((sigma2 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ))

/-- Unfolding identity for `uProj`. -/
theorem uProj_def (A : Mat2ℂ) :
    uProj A = ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹ •
      (A * Aᴴ - ((sigma2 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ)) := by rfl

/-- Off $\mathscr{D}$, `sProj A` is the Euclidean orthogonal projection `lineProjection (sDir A)`.
-/
theorem toEuclideanCLM_sProj {A : Mat2ℂ} (hA : ¬ IsDegenerate A) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (sProj A) = lineProjection (sDir A) := by
  obtain ⟨U, V, hsvd⟩ := exists_svd A
  have hV : (V : Mat2ℂ) * (V : Mat2ℂ)ᴴ = 1 := mem_unitaryGroup_iff.1 V.property
  have hgap : (sigma1 A : ℂ) ^ 2 - (sigma2 A : ℂ) ^ 2 ≠ 0 := by
    have hlt := not_isDegenerate_iff.1 hA
    have h : sigma1 A ^ 2 - sigma2 A ^ 2 ≠ 0 := by nlinarith [sigma2_nonneg A, sigma1_nonneg A]
    exact_mod_cast h
  have hsProj_svd : sProj A = (V : Mat2ℂ) * Matrix.diagonal ![(0 : ℂ), (1 : ℂ)] * (V : Mat2ℂ)ᴴ := by
    have hAA := conjTranspose_mul_self_of_svd hsvd
    have h1 : ((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) =
        (V : Mat2ℂ) * Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma1 A : ℂ) ^ 2] * (V : Mat2ℂ)ᴴ := by
      have hd : Matrix.diagonal ![(sigma1 A : ℂ) ^ 2, (sigma1 A : ℂ) ^ 2] =
          ((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
    rw [sProj_def, hAA, h1, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_pow]
      exact inv_mul_cancel₀ hgap
  have hs_eq : sDir A = matAct (V : Mat2ℂ) cp1Infty := sDir_eq_of_svd hA hsvd
  let v1 : EuclideanSpace ℂ (Fin 2) := (V : Mat2ℂ).toEuclideanLin (EuclideanSpace.single 1 1)
  have hv1_norm : ‖v1‖ = 1 := norm_unitary_single V 1
  let v1s : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    ⟨v1, mem_sphere_zero_iff_norm.2 hv1_norm⟩
  have hmk : mk 1 v1s = sDir A := by
    rw [hs_eq, ← ofNeZero_coe_sphere v1s]
    exact (matAct_eq_ofNeZero (by simp) single_one_mem_cp1Infty (unitary_single_ne_zero V 1)).symm
  have hv1_coord (k : Fin 2) : v1 k = (V : Mat2ℂ) k 1 := by
    simp [v1, toEuclideanLin, Matrix.mulVec_single]
  ext x i
  rw [← hmk, lineProjection_mk_apply, Matrix.toEuclideanCLM_apply, hsProj_svd]
  simp only [toEuclideanLin, toLpLin_apply, PiLp.smul_apply, smul_eq_mul, v1s,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    PiLp.inner_apply, RCLike.inner_apply', Matrix.mulVec, dotProduct, hv1_coord]
  fin_cases i <;> simp <;> ring

/-- Off $\mathscr{D}$, `uProj A` is the Euclidean orthogonal projection `lineProjection (uDir A)`.
-/
theorem toEuclideanCLM_uProj {A : Mat2ℂ} (hA : ¬ IsDegenerate A) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (uProj A) = lineProjection (uDir A) := by
  have huProj : uProj A = 1 - sProj Aᴴ := by
    have hgap : (sigma1 A : ℂ) ^ 2 - (sigma2 A : ℂ) ^ 2 ≠ 0 := by
      have hlt := not_isDegenerate_iff.1 hA
      have h : sigma1 A ^ 2 - sigma2 A ^ 2 ≠ 0 := by nlinarith [sigma2_nonneg A, sigma1_nonneg A]
      exact_mod_cast h
    rw [uProj_def, sProj_def, sigma1_conjTranspose, sigma2_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_pow]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      field_simp [hgap]
      ring
    · simp only [hij, ↓reduceIte, mul_zero, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
      ring
  rw [huProj, map_sub, map_one, toEuclideanCLM_sProj (not_isDegenerate_conjTranspose.2 hA)]
  have h1 : (1 - lineProjection (sDir Aᴴ)) = lineProjection (cp1Perp (sDir Aᴴ)) := by
    obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir Aᴴ)
    let vs : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := ⟨v, mem_sphere_zero_iff_norm.2 hv_norm⟩
    have hmk : mk 1 vs = sDir Aᴴ := (unit_mem_lineSubmodule_iff vs _).1 hv_mem
    rw [← hmk, cp1Perp_mk]
    apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply, one_apply_eq_self, lineProjection_mk_apply]
    have hlin : x = inner ℂ v x • v + inner ℂ (vecPerp v) x • vecPerp v := by
      have hnorm_v : conj (v 0) * v 0 + conj (v 1) * v 1 = 1 := by
        have h := EuclideanSpace.norm_sq_eq v
        rw [hv_norm, one_pow, Fin.sum_univ_two] at h
        have h0 : conj (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h1' : conj (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hr : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by linarith
        calc conj (v 0) * v 0 + conj (v 1) * v 1
            = ((‖v 0‖ ^ 2 : ℝ) : ℂ) + ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by rw [h0, h1']
          _ = ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_add]
          _ = 1 := by rw [hr, Complex.ofReal_one]
      ext j
      fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', vecPerp_zero, vecPerp_one,
          map_neg, Complex.conj_conj]
        calc x 0 = x 0 * (conj (v 0) * v 0 + conj (v 1) * v 1) := by rw [hnorm_v, mul_one]
          _ = _ := by ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', vecPerp_zero, vecPerp_one,
          map_neg, Complex.conj_conj]
        calc x 1 = x 1 * (conj (v 0) * v 0 + conj (v 1) * v 1) := by rw [hnorm_v, mul_one]
          _ = _ := by ring
    exact sub_eq_of_eq_add' hlin
  rw [h1, uDir_def]

/-- `sProj` is continuous on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$. -/
theorem continuousOn_sProj : ContinuousOn sProj {A : Mat2ℂ | ¬ IsDegenerate A} := by
  have hdenom : ∀ A ∈ {A : Mat2ℂ | ¬ IsDegenerate A},
      ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ) ≠ 0 := fun A hA ↦ by
    have hlt := not_isDegenerate_iff.1 hA
    exact Complex.ofReal_ne_zero.2 (by nlinarith [sigma2_nonneg A, sigma1_nonneg A])
  have h1 : ContinuousOn (fun A : Mat2ℂ ↦ ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹)
      {A : Mat2ℂ | ¬ IsDegenerate A} :=
    (Complex.continuous_ofReal.comp
      ((continuous_sigma1.pow 2).sub (continuous_sigma2.pow 2))).continuousOn.inv₀ hdenom
  have h2 : Continuous (fun A : Mat2ℂ ↦
      ((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) - Aᴴ * A) :=
    ((Complex.continuous_ofReal.comp (continuous_sigma1.pow 2)).smul continuous_const).sub
      (continuous_mat2ConjTranspose.mul continuous_id)
  have heq : sProj = (fun A : Mat2ℂ ↦ ((sigma1 A ^ 2 - sigma2 A ^ 2 : ℝ) : ℂ)⁻¹ •
      (((sigma1 A ^ 2 : ℝ) : ℂ) • (1 : Mat2ℂ) - Aᴴ * A)) := funext sProj_def
  rw [heq]
  exact h1.smul h2.continuousOn

/-- Global continuity of $s : \mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D} \to \mathbb{CP}^1$.
-/
theorem continuousOn_sDir : ContinuousOn sDir {A : Mat2ℂ | ¬ IsDegenerate A} := by
  have hclm : Continuous (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) :
      Mat2ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    Matrix.continuous_toEuclideanCLM (ι := Fin 2) (𝕜 := ℂ)
  have hcomp : ContinuousOn (fun A : Mat2ℂ ↦ lineProjection (sDir A))
      {A : Mat2ℂ | ¬ IsDegenerate A} := by
    refine (hclm.continuousOn.comp continuousOn_sProj (Set.mapsTo_univ _ _)).congr ?_
    intro A hA
    exact (toEuclideanCLM_sProj hA).symm
  have hwc : ContinuousOn (fun A : Mat2ℂ ↦ WithChordal.ofProj (sDir A))
      {A : Mat2ℂ | ¬ IsDegenerate A} :=
    ((isometry_lineProjection_withChordal 1).isEmbedding.continuousOn_iff).2 hcomp
  simpa only [Function.comp_def, withChordalHomeomorph_symm_apply] using
    (withChordalHomeomorph 1).symm.continuous.comp_continuousOn hwc

/-- Global continuity of $u : \mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D} \to \mathbb{CP}^1$.
-/
theorem continuousOn_uDir : ContinuousOn uDir {A : Mat2ℂ | ¬ IsDegenerate A} := by
  have hmaps : Set.MapsTo (fun A : Mat2ℂ ↦ Aᴴ) {A : Mat2ℂ | ¬ IsDegenerate A}
      {A : Mat2ℂ | ¬ IsDegenerate A} := fun A hA ↦ not_isDegenerate_conjTranspose.2 hA
  exact continuous_cp1Perp.comp_continuousOn
    (continuousOn_sDir.comp continuous_mat2ConjTranspose.continuousOn hmaps)

/-- Quantitative localization toward the most contracted direction (weak form of
`\label{l:z_close_to_s}`): if $A \neq 0$ and a unit vector $v \in L_z$ satisfies
$\|A v\| \le \delta$, then $d(z, s(A)) \le \frac{2(\delta + \sigma_2(A))}{\sigma_1(A)}$. -/
theorem cp1Dist_sDir_le_of_norm_apply_le {A : Mat2ℂ} (hA : A ≠ 0) {z : CP1}
    {v : EuclideanSpace ℂ (Fin 2)} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ lineSubmodule z)
    {δ : ℝ} (hAv : ‖A.toEuclideanLin v‖ ≤ δ) :
    cp1Dist z (sDir A) ≤ 2 * (δ + sigma2 A) / sigma1 A := by
  obtain ⟨es, hes_norm, hes_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir A)
  obtain ⟨ep, c₁, c₂, hep_norm, hep_mem, _, hv_eq, hc_sq, hc₂_dist, _⟩ :=
    unit_decomp_of_unit_mem_lineSubmodule hes_norm hes_mem hv_norm
  have hAs : ‖A.toEuclideanLin es‖ = sigma2 A := norm_apply_sDir A hes_norm hes_mem
  have hAp : ‖A.toEuclideanLin ep‖ = sigma1 A := norm_apply_cp1Perp_sDir A hep_norm hep_mem
  have hc₁_le : ‖c₁‖ ≤ 1 := by nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖, norm_nonneg c₁]
  have htri : ‖c₂‖ * sigma1 A ≤ δ + sigma2 A := by
    have hsub : c₂ • A.toEuclideanLin ep = A.toEuclideanLin v - c₁ • A.toEuclideanLin es := by
      have hmap : A.toEuclideanLin v = c₁ • A.toEuclideanLin es + c₂ • A.toEuclideanLin ep := by
        rw [hv_eq, map_add, map_smul, map_smul]
      exact eq_sub_of_add_eq' hmap.symm
    calc ‖c₂‖ * sigma1 A
        = ‖c₂ • A.toEuclideanLin ep‖ := by rw [norm_smul, hAp]
      _ = ‖A.toEuclideanLin v - c₁ • A.toEuclideanLin es‖ := by rw [hsub]
      _ ≤ ‖A.toEuclideanLin v‖ + ‖c₁ • A.toEuclideanLin es‖ := norm_sub_le _ _
      _ = ‖A.toEuclideanLin v‖ + ‖c₁‖ * sigma2 A := by rw [norm_smul, hAs]
      _ ≤ δ + 1 * sigma2 A := add_le_add hAv (mul_le_mul_of_nonneg_right hc₁_le (sigma2_nonneg A))
      _ = δ + sigma2 A := by rw [one_mul]
  have hv_mk : mk 1 ⟨v, mem_sphere_zero_iff_norm.2 hv_norm⟩ = z :=
    (unit_mem_lineSubmodule_iff _ _).1 hv_mem
  rw [hv_mk] at hc₂_dist
  rw [← hc₂_dist, le_div_iff₀ (sigma1_pos_iff.2 hA)]
  linarith

/-- Localization toward the most contracted direction (`\label{l:z_close_to_s}`):
if $A \neq 0$ and a unit vector $v \in L_z$ satisfies $\|A v\| < \delta$, then
$d(z, s(A)) \le \frac{2(\delta + \sigma_2(A))}{\sigma_1(A)}$. -/
theorem cp1Dist_sDir_le_of_norm_apply_lt {A : Mat2ℂ} (hA : A ≠ 0) {z : CP1}
    {v : EuclideanSpace ℂ (Fin 2)} (hv_norm : ‖v‖ = 1) (hv_mem : v ∈ lineSubmodule z)
    {δ : ℝ} (hAv : ‖A.toEuclideanLin v‖ < δ) :
    cp1Dist z (sDir A) ≤ 2 * (δ + sigma2 A) / sigma1 A :=
  cp1Dist_sDir_le_of_norm_apply_le hA hv_norm hv_mem hAv.le

end SpectralProjections

end Papers.arxiv_2501_15940
