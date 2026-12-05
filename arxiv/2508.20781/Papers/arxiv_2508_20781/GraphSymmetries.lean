module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moysey Brio, Jean-Guy Caputo, "Numerical
   analysis of scattering on combinatorial graphs", arXiv:2508.20781 (v1),
   https://arxiv.org/abs/2508.20781v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2508_20781.ScatteringFormalism

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Graph Automorphism Invariance and the Broken-Symmetry Graph `gsqaa`

This module formalizes general graph isomorphism invariance of the scattering matrix, the
broken-symmetry six-vertex graph `gsqaa`, its Laplacian spectrum and eigenvector erratum in
Fig. 6 (`eig.eps.png`), the `2 ↔ 5` automorphism symmetry, and exact scattering values (with
refutations of the `j = 3`, `k^2 = 3` and `v = 0.5, j = 3, k = √2 / 2` claims) from Moysey Brio
and Jean-Guy Caputo, "Numerical analysis of scattering on combinatorial graphs"
(`arXiv:2508.20781v1`, Section 3.1–3.2).

## Main declarations

- `Papers.arxiv_2508_20781.internalLap_iso_conj`,
  `Papers.arxiv_2508_20781.leadMatrix_iso_conj`,
  `Papers.arxiv_2508_20781.leadDegreeMatrix_iso_conj`,
  `Papers.arxiv_2508_20781.internalHelmholtz_iso_conj`,
  `Papers.arxiv_2508_20781.interiorMatrix_iso_conj`,
  `Papers.arxiv_2508_20781.couplingResolvent_iso_conj`,
  `Papers.arxiv_2508_20781.scatteringDenom_iso_conj`,
  `Papers.arxiv_2508_20781.scatteringMatrix_iso_conj`,
  `Papers.arxiv_2508_20781.scatteringMatrix_iso_apply`: general graph isomorphism
  covariance of the scattering operators and entrywise invariance of the scattering matrix.
- `Papers.arxiv_2508_20781.gsqaaGraph`, `Papers.arxiv_2508_20781.gsqaaAttach`,
  `Papers.arxiv_2508_20781.gsqaa_lapMatrix_eigenpairs`,
  `Papers.arxiv_2508_20781.eig_fig_five_vector_false`: `gsqaa` graph, true Laplacian
  eigenpairs, and disproof of the sign-swapped `λ = 5` eigenvector in `eig.eps.png`.
- `Papers.arxiv_2508_20781.gsqaaRefl`,
  `Papers.arxiv_2508_20781.gsqaa_trans_two_eq_five`: left-right automorphism and identical
  transmission `a_2(k) = a_5(k)`.
- `Papers.arxiv_2508_20781.gsqaa_vertex2_kSqrt2`,
  `Papers.arxiv_2508_20781.gsqaa_vertex5_kSqrt2`,
  `Papers.arxiv_2508_20781.gsqaa_vertex2_kSqrt3`,
  `Papers.arxiv_2508_20781.gsqaa_vertex5_kSqrt3`,
  `Papers.arxiv_2508_20781.gsqaa_vertex3_kSqrt3_false`,
  `Papers.arxiv_2508_20781.gsqaa_vHalf_vertex3_sqrtTwoDivTwo_not_min`: exact scattering
  calculations and refutations at `k = √2, √3` (`v = 1`) and `k = √2 / 2` (`v = 1 / 2`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open scoped Matrix

/-! ## General Graph Automorphism Invariance -/

/-- Left-right conjugation by permutation matrices agrees with `Matrix.submatrix`. -/
private theorem perm_mul_left_right {α₁ α₂ β₁ β₂ R : Type*}
    [Fintype α₁] [Fintype α₂] [DecidableEq α₁] [DecidableEq α₂] [NonAssocSemiring R]
    (e₁ : β₁ ≃ α₁) (e₂ : β₂ ≃ α₂) (M : Matrix α₁ α₂ R) :
    (e₁.toPEquiv.toMatrix : Matrix β₁ α₁ R) * M *
        (e₂.toPEquiv.toMatrix : Matrix β₂ α₂ R)ᵀ =
      M.submatrix e₁ e₂ := by
  classical
  rw [PEquiv.toMatrix_toPEquiv_mul, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp

/-- A permutation isomorphism matrix has orthogonal inverse given by its transpose. -/
private theorem perm_mul_transpose_self {α β R : Type*}
    [Fintype α] [DecidableEq α] [DecidableEq β] [NonAssocSemiring R] (e : β ≃ α) :
    (e.toPEquiv.toMatrix : Matrix β α R) * (e.toPEquiv.toMatrix : Matrix β α R)ᵀ = 1 := by
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- Transpose times permutation isomorphism matrix equals identity. -/
private theorem perm_transpose_mul_self {α β R : Type*}
    [Fintype β] [DecidableEq α] [NonAssocSemiring R] (e : β ≃ α) :
    (e.toPEquiv.toMatrix : Matrix β α R)ᵀ * (e.toPEquiv.toMatrix : Matrix β α R) = 1 := by
  classical
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- Mapping real matrix multiplication to `ℂ` commutes with multiplication. -/
private theorem map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Conjugation of the internal Laplacian `L₀` under a graph isomorphism. -/
theorem internalLap_iso_conj {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (σ : G₁ ≃g G₂) :
    (σ.toEquiv.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ) * internalLap G₁ *
        (σ.toEquiv.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ)ᵀ =
      internalLap G₂ := by
  rw [perm_mul_left_right]
  ext u w
  simp only [Matrix.submatrix_apply, internalLap_def, Matrix.neg_apply, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  have hdeg : G₁.degree (σ.toEquiv.symm u) = G₂.degree u := by
    convert σ.symm.degree_eq u; rfl
  have hadj : G₁.Adj (σ.toEquiv.symm u) (σ.toEquiv.symm w) ↔ G₂.Adj u w := by
    convert σ.symm.map_rel_iff <;> rfl
  have heq : σ.toEquiv.symm u = σ.toEquiv.symm w ↔ u = w := σ.toEquiv.symm.injective.eq_iff
  simp [hdeg, hadj, heq]

/-- Conjugation of the lead incidence matrix `W` under compatible vertex and lead bijections. -/
theorem leadMatrix_iso_conj {V₁ V₂ L₁ L₂ : Type*} [Fintype V₁] [Fintype L₁]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L₁]
    {σ : V₁ ≃ V₂} {π : L₁ ≃ L₂} {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) :
    (σ.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ) * leadMatrix attach₁ *
        (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℝ)ᵀ =
      leadMatrix attach₂ := by
  classical
  rw [perm_mul_left_right]
  ext u l₂
  simp only [Matrix.submatrix_apply, leadMatrix_apply]
  have hiff : σ.symm u = attach₁ (π.symm l₂) ↔ u = attach₂ l₂ := by
    rw [Equiv.symm_apply_eq, ← hAttach (π.symm l₂), π.apply_symm_apply]
  simp [hiff]

/-- Conjugation of the lead degree matrix `D̃ = W Wᵀ` under compatible vertex/lead bijections. -/
theorem leadDegreeMatrix_iso_conj {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype L₁] [Fintype L₂] [DecidableEq V₁] [DecidableEq V₂]
    {σ : V₁ ≃ V₂} {π : L₁ ≃ L₂} {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) :
    (σ.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ) * leadDegreeMatrix attach₁ *
        (σ.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ)ᵀ =
      leadDegreeMatrix attach₂ := by
  classical
  set P : Matrix V₂ V₁ ℝ := σ.symm.toPEquiv.toMatrix
  set Q : Matrix L₂ L₁ ℝ := π.symm.toPEquiv.toMatrix
  have hW : P * leadMatrix attach₁ * Qᵀ = leadMatrix attach₂ := leadMatrix_iso_conj hAttach
  have hQ : Qᵀ * Q = 1 := perm_transpose_mul_self π.symm
  rw [leadDegreeMatrix_def, leadDegreeMatrix_def, ← hW]
  calc
    P * (leadMatrix attach₁ * (leadMatrix attach₁)ᵀ) * Pᵀ
        = P * (leadMatrix attach₁ * ((1 : Matrix L₁ L₁ ℝ) * (leadMatrix attach₁)ᵀ)) * Pᵀ := by
          rw [Matrix.one_mul]
    _ = P * (leadMatrix attach₁ * ((Qᵀ * Q) * (leadMatrix attach₁)ᵀ)) * Pᵀ := by rw [hQ]
    _ = (P * leadMatrix attach₁ * Qᵀ) * (P * leadMatrix attach₁ * Qᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]

/-- Conjugation of the internal Helmholtz operator under a graph and lead isomorphism. -/
theorem internalHelmholtz_iso_conj {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v k : ℝ) :
    (σ.toEquiv.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ) *
        internalHelmholtz G₁ attach₁ v k *
        (σ.toEquiv.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ)ᵀ =
      internalHelmholtz G₂ attach₂ v k := by
  have hAttach' : ∀ l, attach₂ (π l) = σ.toEquiv (attach₁ l) := by
    simpa [RelIso.coe_fn_toEquiv] using hAttach
  rw [internalHelmholtz_def, internalHelmholtz_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, perm_mul_transpose_self,
    internalLap_iso_conj σ, leadDegreeMatrix_iso_conj hAttach']

/-- Conjugation of the interior matrix `F` under a graph and lead isomorphism. -/
theorem interiorMatrix_iso_conj {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v k : ℝ) :
    (σ.toEquiv.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ) *
        interiorMatrix G₁ attach₁ v k *
        (σ.toEquiv.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ)ᵀ =
      interiorMatrix G₂ attach₂ v k := by
  rw [interiorMatrix_def, interiorMatrix_def, Matrix.mul_neg, Matrix.neg_mul,
    internalHelmholtz_iso_conj σ π hAttach]

/-- Conjugation of `F⁻¹` under a graph and lead isomorphism (unconditional on invertibility). -/
theorem interiorMatrix_inv_iso_conj {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v k : ℝ) :
    (σ.toEquiv.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ) *
        (interiorMatrix G₁ attach₁ v k)⁻¹ *
        (σ.toEquiv.symm.toPEquiv.toMatrix : Matrix V₂ V₁ ℝ)ᵀ =
      (interiorMatrix G₂ attach₂ v k)⁻¹ := by
  rw [← interiorMatrix_iso_conj σ π hAttach v k, perm_mul_left_right, perm_mul_left_right,
    Matrix.inv_submatrix_equiv]

/-- Conjugation of the coupling resolvent `Wᵀ F⁻¹ W` under a graph and lead isomorphism. -/
theorem couplingResolvent_iso_conj {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v k : ℝ) :
    (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℂ) *
        couplingResolvent G₁ attach₁ v k *
        (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℂ)ᵀ =
      couplingResolvent G₂ attach₂ v k := by
  classical
  have hAttach' : ∀ l, attach₂ (π l) = σ.toEquiv (attach₁ l) := by
    simpa [RelIso.coe_fn_toEquiv] using hAttach
  set P : Matrix V₂ V₁ ℝ := σ.toEquiv.symm.toPEquiv.toMatrix
  set Q : Matrix L₂ L₁ ℝ := π.symm.toPEquiv.toMatrix
  have hW : P * leadMatrix attach₁ * Qᵀ = leadMatrix attach₂ := leadMatrix_iso_conj hAttach'
  have hWT : Q * (leadMatrix attach₁)ᵀ * Pᵀ = (leadMatrix attach₂)ᵀ := by
    have ht := congrArg Matrix.transpose hW
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using ht
  have hP : Pᵀ * P = 1 := perm_transpose_mul_self σ.toEquiv.symm
  have hFinv : P * (interiorMatrix G₁ attach₁ v k)⁻¹ * Pᵀ =
      (interiorMatrix G₂ attach₂ v k)⁻¹ :=
    interiorMatrix_inv_iso_conj σ π hAttach v k
  have hreal :
      Q * ((leadMatrix attach₁)ᵀ * (interiorMatrix G₁ attach₁ v k)⁻¹ * leadMatrix attach₁) * Qᵀ =
        (leadMatrix attach₂)ᵀ * (interiorMatrix G₂ attach₂ v k)⁻¹ * leadMatrix attach₂ := by
    rw [← hWT, ← hFinv, ← hW]
    calc
      Q * ((leadMatrix attach₁)ᵀ * (interiorMatrix G₁ attach₁ v k)⁻¹ * leadMatrix attach₁) * Qᵀ
          = Q * (leadMatrix attach₁)ᵀ *
              ((1 : Matrix V₁ V₁ ℝ) * (interiorMatrix G₁ attach₁ v k)⁻¹ *
                (1 : Matrix V₁ V₁ ℝ)) *
              leadMatrix attach₁ * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * (leadMatrix attach₁)ᵀ *
              ((Pᵀ * P) * (interiorMatrix G₁ attach₁ v k)⁻¹ * (Pᵀ * P)) *
              leadMatrix attach₁ * Qᵀ := by rw [hP]
      _ = (Q * (leadMatrix attach₁)ᵀ * Pᵀ) *
              (P * (interiorMatrix G₁ attach₁ v k)⁻¹ * Pᵀ) *
              (P * leadMatrix attach₁ * Qᵀ) := by simp only [Matrix.mul_assoc]
  have hC := congrArg (Matrix.map · Complex.ofReal) hreal
  have hQmap : Q.map Complex.ofReal = (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℂ) := by
    ext i j; simp only [Q, PEquiv.toMatrix_apply, Matrix.map_apply]; split_ifs <;> simp
  have hQTmap : Qᵀ.map Complex.ofReal = (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℂ)ᵀ := by
    rw [← hQmap, Matrix.transpose_map]
  rw [map_ofReal_mul, map_ofReal_mul, hQmap, hQTmap] at hC
  simpa [couplingResolvent_def] using hC

/-- Conjugation of `H = scatteringDenom` under a graph and lead isomorphism. -/
theorem scatteringDenom_iso_conj {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L₁] [DecidableEq L₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v k : ℝ) :
    (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℂ) *
        scatteringDenom G₁ attach₁ v k *
        (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℂ)ᵀ =
      scatteringDenom G₂ attach₂ v k := by
  rw [scatteringDenom_def, scatteringDenom_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, perm_mul_transpose_self,
    couplingResolvent_iso_conj σ π hAttach]

/-- Conjugation of the scattering matrix `S` under a graph and lead isomorphism. -/
theorem scatteringMatrix_iso_conj {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L₁] [DecidableEq L₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v k : ℝ) :
    (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℂ) *
        scatteringMatrix G₁ attach₁ v k *
        (π.symm.toPEquiv.toMatrix : Matrix L₂ L₁ ℂ)ᵀ =
      scatteringMatrix G₂ attach₂ v k := by
  set Q : Matrix L₂ L₁ ℂ := π.symm.toPEquiv.toMatrix
  have hQ : Qᵀ * Q = 1 := perm_transpose_mul_self π.symm
  have hH : Q * scatteringDenom G₁ attach₁ v k * Qᵀ = scatteringDenom G₂ attach₂ v k :=
    scatteringDenom_iso_conj σ π hAttach v k
  have hHinv : Q * (scatteringDenom G₁ attach₁ v k)⁻¹ * Qᵀ =
      (scatteringDenom G₂ attach₂ v k)⁻¹ := by
    rw [← hH, perm_mul_left_right, perm_mul_left_right, Matrix.inv_submatrix_equiv]
  have hHadj : Q * (scatteringDenom G₁ attach₁ v k)ᴴ * Qᵀ =
      (scatteringDenom G₂ attach₂ v k)ᴴ := by
    rw [scatteringDenom_conjTranspose_eq, scatteringDenom_conjTranspose_eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      perm_mul_transpose_self, couplingResolvent_iso_conj σ π hAttach]
  rw [scatteringMatrix_def, scatteringMatrix_def, ← hHinv, ← hHadj]
  calc
    Q * (-(scatteringDenom G₁ attach₁ v k)⁻¹ * (scatteringDenom G₁ attach₁ v k)ᴴ) * Qᵀ
        = -(Q * ((scatteringDenom G₁ attach₁ v k)⁻¹ *
            ((1 : Matrix L₁ L₁ ℂ) * (scatteringDenom G₁ attach₁ v k)ᴴ)) * Qᵀ) := by
          simp [Matrix.mul_neg, Matrix.neg_mul]
    _ = -(Q * ((scatteringDenom G₁ attach₁ v k)⁻¹ *
            ((Qᵀ * Q) * (scatteringDenom G₁ attach₁ v k)ᴴ)) * Qᵀ) := by rw [hQ]
    _ = -(Q * (scatteringDenom G₁ attach₁ v k)⁻¹ * Qᵀ) *
            (Q * (scatteringDenom G₁ attach₁ v k)ᴴ * Qᵀ) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]

/-- Entrywise invariance of the scattering matrix under a graph and lead isomorphism. -/
theorem scatteringMatrix_iso_apply {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L₁] [DecidableEq L₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (σ : G₁ ≃g G₂) (π : L₁ ≃ L₂) {attach₁ : L₁ → V₁} {attach₂ : L₂ → V₂}
    (hAttach : ∀ l, attach₂ (π l) = σ (attach₁ l)) (v k : ℝ) (l₁ l₂ : L₁) :
    scatteringMatrix G₂ attach₂ v k (π l₁) (π l₂) =
      scatteringMatrix G₁ attach₁ v k l₁ l₂ := by
  have h := congrFun (congrFun (scatteringMatrix_iso_conj σ π hAttach v k).symm (π l₁)) (π l₂)
  rw [perm_mul_left_right] at h
  simpa [Matrix.submatrix_apply] using h

/-- Unconditional reciprocity `(scatteringMatrix G attach v k).IsSymm` for all `v, k : ℝ`. -/
theorem scatteringMatrix_isSymm_all {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] [DecidableEq L]
    (G : SimpleGraph V) [DecidableRel G.Adj] (attach : L → V) (v k : ℝ) :
    (scatteringMatrix G attach v k).IsSymm := by
  set H := scatteringDenom G attach v k
  by_cases hH : IsUnit H.det
  · have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH
    have hinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH
    have hcomm : H * Hᴴ = Hᴴ * H := (commute_scatteringDenom_conjTranspose G attach v k).eq
    have hcomm_inv : H⁻¹ * Hᴴ = Hᴴ * H⁻¹ := by
      calc
        H⁻¹ * Hᴴ = H⁻¹ * Hᴴ * (H * H⁻¹) := by rw [hmul, mul_one]
        _ = H⁻¹ * (Hᴴ * H) * H⁻¹ := by simp only [Matrix.mul_assoc]
        _ = H⁻¹ * (H * Hᴴ) * H⁻¹ := by rw [hcomm]
        _ = (H⁻¹ * H) * Hᴴ * H⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Hᴴ * H⁻¹ := by rw [hinv, one_mul]
    have hHsymm : H.IsSymm := scatteringDenom_isSymm G attach v k
    have hHconjT : (Hᴴ)ᵀ = Hᴴ := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
      congr 1
      exact congrFun (congrFun hHsymm.eq j) i
    rw [Matrix.IsSymm, scatteringMatrix_def, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_nonsing_inv, hHsymm.eq, hHconjT, Matrix.mul_neg, ← hcomm_inv,
      ← Matrix.neg_mul]
  · rw [Matrix.IsSymm, scatteringMatrix_def, Matrix.nonsing_inv_apply_not_isUnit H hH,
      neg_zero, zero_mul, Matrix.transpose_zero]

/-! ## Broken-Symmetry Graph `gsqaa` and Laplacian Spectrum -/

/-- Broken-symmetry six-vertex graph `gsqaa` from Fig. 4 (`gsqaa.eps`), with 0-indexed
vertices `0..5` corresponding to paper vertices `1..6`: bottom `0-3-5`, top `1-2-4`, and
rungs `0-1`, `3-2`, `5-4`. -/
def gsqaaGraph : SimpleGraph (Fin 6) :=
  { Adj := fun u w ↦
      ((u == 0 && w == 1) || (u == 1 && w == 0) ||
       (u == 1 && w == 2) || (u == 2 && w == 1) ||
       (u == 2 && w == 4) || (u == 4 && w == 2) ||
       (u == 4 && w == 5) || (u == 5 && w == 4) ||
       (u == 5 && w == 3) || (u == 3 && w == 5) ||
       (u == 3 && w == 0) || (u == 0 && w == 3) ||
       (u == 2 && w == 3) || (u == 3 && w == 2)) = true
    symm := ⟨fun u w h ↦ by revert u w h; decide⟩
    loopless := ⟨fun u ↦ by revert u; decide⟩ }

/-- Decidable adjacency instance for `gsqaaGraph`. -/
instance instDecidableRelGsqaaGraphAdj : DecidableRel gsqaaGraph.Adj :=
  fun u w ↦ inferInstanceAs (Decidable (
    ((u == 0 && w == 1) || (u == 1 && w == 0) ||
     (u == 1 && w == 2) || (u == 2 && w == 1) ||
     (u == 2 && w == 4) || (u == 4 && w == 2) ||
     (u == 4 && w == 5) || (u == 5 && w == 4) ||
     (u == 5 && w == 3) || (u == 3 && w == 5) ||
     (u == 3 && w == 0) || (u == 0 && w == 3) ||
     (u == 2 && w == 3) || (u == 3 && w == 2)) = true))

/-- Definitional characterization of `gsqaaGraph.Adj`. -/
theorem gsqaaGraph_adj_iff (u w : Fin 6) :
    gsqaaGraph.Adj u w ↔
      ((u == 0 && w == 1) || (u == 1 && w == 0) ||
       (u == 1 && w == 2) || (u == 2 && w == 1) ||
       (u == 2 && w == 4) || (u == 4 && w == 2) ||
       (u == 4 && w == 5) || (u == 5 && w == 4) ||
       (u == 5 && w == 3) || (u == 3 && w == 5) ||
       (u == 3 && w == 0) || (u == 0 && w == 3) ||
       (u == 2 && w == 3) || (u == 3 && w == 2)) = true := by rfl

/-- Three-lead attachment map for `gsqaa` (`0` = right output `a` at vertex `6`/`5`,
`1` = left input `b` at vertex `1`/`0`, `2` = top output `c` at vertex `j + 1`/`j`). -/
def gsqaaAttach (j : Fin 6) : Fin 3 → Fin 6 :=
  ![5, 0, j]

/-- Definitional unfolding of `gsqaaAttach`. -/
theorem gsqaaAttach_def (j : Fin 6) : gsqaaAttach j = ![5, 0, j] := by rfl

/-- Pointwise evaluation of `gsqaaAttach`. -/
@[simp]
theorem gsqaaAttach_apply (j : Fin 6) (l : Fin 3) :
    gsqaaAttach j l = (![5, 0, j] : Fin 3 → Fin 6) l := by rfl

/-- Rational Laplacian matrix `D - A` of `gsqaaGraph`. -/
private def gsqaaLapRat : Matrix (Fin 6) (Fin 6) ℚ :=
  !![ 2, -1,  0, -1,  0,  0;
     -1,  2, -1,  0,  0,  0;
      0, -1,  3, -1, -1,  0;
     -1,  0, -1,  3,  0, -1;
      0,  0, -1,  0,  2, -1;
      0,  0,  0, -1, -1,  2]

private theorem gsqaa_degree_eq (i : Fin 6) :
    (gsqaaGraph.degree i : ℝ) = (![2, 2, 3, 3, 2, 2] : Fin 6 → ℝ) i := by
  rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_six]
  fin_cases i <;> simp [gsqaaGraph_adj_iff] <;> norm_num

private theorem gsqaa_lapMatrix_eq :
    gsqaaGraph.lapMatrix ℝ = gsqaaLapRat.map (Rat.castHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      gsqaa_degree_eq, gsqaaGraph_adj_iff, gsqaaLapRat]

/-- All six true Laplacian eigenpairs `(0, 1, 2, 3, 3, 5)` of `gsqaaGraph` (matching Fig. 6
`eig.eps`, with repaired `λ = 5` eigenvector `![-1, 1, -2, 2, 1, -1]`) and linear independence
of the two `λ = 3` eigenvectors. -/
theorem gsqaa_lapMatrix_eigenpairs :
    let L := gsqaaGraph.lapMatrix ℝ
    (L *ᵥ (![1, 1, 1, 1, 1, 1] : Fin 6 → ℝ) = (0 : ℝ) • ![1, 1, 1, 1, 1, 1]) ∧
    (L *ᵥ (![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) = (1 : ℝ) • ![1, 1, 0, 0, -1, -1]) ∧
    (L *ᵥ (![1, -1, -1, 1, -1, 1] : Fin 6 → ℝ) = (2 : ℝ) • ![1, -1, -1, 1, -1, 1]) ∧
    (L *ᵥ (![1, -1, 0, 0, 1, -1] : Fin 6 → ℝ) = (3 : ℝ) • ![1, -1, 0, 0, 1, -1]) ∧
    (L *ᵥ (![1, 0, -1, -1, 1, 0] : Fin 6 → ℝ) = (3 : ℝ) • ![1, 0, -1, -1, 1, 0]) ∧
    (L *ᵥ (![-1, 1, -2, 2, 1, -1] : Fin 6 → ℝ) = (5 : ℝ) • ![-1, 1, -2, 2, 1, -1]) ∧
    LinearIndependent ℝ
      ![(![1, -1, 0, 0, 1, -1] : Fin 6 → ℝ), (![1, 0, -1, -1, 1, 0] : Fin 6 → ℝ)] := by
  dsimp only
  rw [gsqaa_lapMatrix_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, gsqaaLapRat] <;> norm_num
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, gsqaaLapRat] <;> norm_num
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, gsqaaLapRat] <;> norm_num
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, gsqaaLapRat] <;> norm_num
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, gsqaaLapRat] <;> norm_num
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, gsqaaLapRat] <;> norm_num
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp [Fin.sum_univ_two] at h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> simp [hc0, hc1]

/-- Disproof of the `λ = 5` eigenvector `![-1, 1, 2, -2, 1, -1]` drawn in Box 5 of
`eig.eps.png`: the middle-column signs `(3, 4)` are inverted. -/
theorem eig_fig_five_vector_false :
    gsqaaGraph.lapMatrix ℝ *ᵥ (![-1, 1, 2, -2, 1, -1] : Fin 6 → ℝ) ≠
      (5 : ℝ) • ![-1, 1, 2, -2, 1, -1] := by
  rw [gsqaa_lapMatrix_eq]
  intro h
  have h2 := congrFun h 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, gsqaaLapRat] at h2
  norm_num at h2

/-! ## Automorphism Symmetry `2 ↔ 5` -/

/-- Left-right reflection automorphism of `gsqaaGraph` swapping `0 ↔ 5` (`1 ↔ 6`), `1 ↔ 4`
(`2 ↔ 5`), and fixing `2, 3` (`3, 4`). -/
def gsqaaRefl : gsqaaGraph ≃g gsqaaGraph where
  toFun := ![5, 4, 2, 3, 1, 0]
  invFun := ![5, 4, 2, 3, 1, 0]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [gsqaaGraph_adj_iff]

/-- Pointwise evaluation of `gsqaaRefl`. -/
@[simp]
theorem gsqaaRefl_apply (i : Fin 6) :
    gsqaaRefl i = (![5, 4, 2, 3, 1, 0] : Fin 6 → Fin 6) i := by rfl

/-- Exact symmetry `a_2(k) = a_5(k)` for all impedances `v` and wavenumbers `k`: attaching the
top lead at vertex 2 (`j = 1`) or vertex 5 (`j = 4`) gives identical `0 ← 1` transmission. -/
theorem gsqaa_trans_two_eq_five (v k : ℝ) :
    scatteringMatrix gsqaaGraph (gsqaaAttach 1) v k 0 1 =
      scatteringMatrix gsqaaGraph (gsqaaAttach 4) v k 0 1 := by
  have hAttach : ∀ l : Fin 3,
      gsqaaAttach 4 (Equiv.swap (0 : Fin 3) 1 l) = gsqaaRefl (gsqaaAttach 1 l) := by
    intro l
    fin_cases l <;> rfl
  have hiso := scatteringMatrix_iso_apply gsqaaRefl (Equiv.swap (0 : Fin 3) 1) hAttach v k 0 1
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hiso
  have hsymm := (scatteringMatrix_isSymm_all gsqaaGraph (gsqaaAttach 4) v k).apply 1 0
  exact hiso.symm.trans hsymm.symm

/-! ## Exact Scattering Solutions and Errata on `gsqaa` -/

/-- Exact dispersion phase exponential `e^{i α(k)}` in terms of `k` on `[0, 2]`. -/
private theorem cexp_dispersionAlpha_eq {k : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) :
    Complex.exp (Complex.I * dispersionAlpha k) =
      ((1 - k ^ 2 / 2 : ℝ) : ℂ) + ((k * Real.sqrt (4 - k ^ 2) / 2 : ℝ) : ℂ) * Complex.I := by
  set α := dispersionAlpha k
  have hα0 : 0 ≤ α / 2 := by linarith [dispersionAlpha_nonneg hk0]
  have hαπ : α / 2 ≤ Real.pi / 2 := by linarith [dispersionAlpha_le_pi hk2]
  have hsin_half : Real.sin (α / 2) = k / 2 := sin_dispersionAlpha_div_two (by linarith) hk2
  have hcos_nonneg : 0 ≤ Real.cos (α / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hαπ⟩
  have hcos_half : Real.cos (α / 2) = Real.sqrt (4 - k ^ 2) / 2 := by
    have hsq : Real.cos (α / 2) ^ 2 = (4 - k ^ 2) / 4 := by
      have h1 := Real.cos_sq_add_sin_sq (α / 2)
      rw [hsin_half] at h1
      linarith
    have h2 : Real.cos (α / 2) = Real.sqrt ((4 - k ^ 2) / 4) := by
      rw [← hsq, Real.sqrt_sq hcos_nonneg]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2, Real.sqrt_div (by nlinarith), hsqrt4]
  have hcos : Real.cos α = 1 - k ^ 2 / 2 := by
    have hα : α = 2 * (α / 2) := by ring
    have hsin_sq : Real.sin (α / 2) ^ 2 = k ^ 2 / 4 := by rw [hsin_half]; ring
    conv_lhs => rw [hα, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (α / 2), hsin_sq]
  have hsin : Real.sin α = k * Real.sqrt (4 - k ^ 2) / 2 := by
    have hα : α = 2 * (α / 2) := by ring
    conv_lhs => rw [hα, Real.sin_two_mul]
    rw [hsin_half, hcos_half]
    ring
  rw [mul_comm Complex.I (α : ℂ), Complex.exp_ofReal_mul_I, hcos, hsin]

/-- Exact conjugate dispersion phase exponential `e^{-i α(k)}` in terms of `k` on `[0, 2]`. -/
private theorem cexp_neg_dispersionAlpha_eq {k : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) :
    Complex.exp (-Complex.I * dispersionAlpha k) =
      ((1 - k ^ 2 / 2 : ℝ) : ℂ) - ((k * Real.sqrt (4 - k ^ 2) / 2 : ℝ) : ℂ) * Complex.I := by
  have hneg : -Complex.I * (dispersionAlpha k : ℂ) = -(Complex.I * dispersionAlpha k) := by ring
  rw [hneg, Complex.exp_neg, cexp_dispersionAlpha_eq hk0 hk2]
  set c : ℂ := ((1 - k ^ 2 / 2 : ℝ) : ℂ)
  set s : ℂ := ((k * Real.sqrt (4 - k ^ 2) / 2 : ℝ) : ℂ)
  have hcs : (c + s * Complex.I) * (c - s * Complex.I) = 1 := by
    have h1 : (1 - k ^ 2 / 2) ^ 2 + (k * Real.sqrt (4 - k ^ 2) / 2) ^ 2 = 1 := by
      have h4 : 0 ≤ 4 - k ^ 2 := by nlinarith
      nlinarith [Real.sq_sqrt h4]
    calc
      (c + s * Complex.I) * (c - s * Complex.I) = c ^ 2 - s ^ 2 * Complex.I ^ 2 := by ring
      _ = c ^ 2 + s ^ 2 := by rw [Complex.I_sq]; ring
      _ = (((1 - k ^ 2 / 2) ^ 2 + (k * Real.sqrt (4 - k ^ 2) / 2) ^ 2 : ℝ) : ℂ) := by
            dsimp only [c, s]; push_cast; ring
      _ = 1 := by rw [h1]; norm_num
  exact inv_eq_of_mul_eq_one_right hcs

private theorem cexp_dispersion_of_sq {k kSq r : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) (hr0 : 0 ≤ r)
    (hkSq : k ^ 2 = kSq) (hr : r ^ 2 = kSq * (4 - kSq)) :
    Complex.exp (Complex.I * dispersionAlpha k) =
      ((1 - kSq / 2 : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I ∧
    Complex.exp (-Complex.I * dispersionAlpha k) =
      ((1 - kSq / 2 : ℝ) : ℂ) - ((r / 2 : ℝ) : ℂ) * Complex.I := by
  have hprod : k * Real.sqrt (4 - k ^ 2) = r := by
    have h4 : 0 ≤ 4 - k ^ 2 := by nlinarith
    have hnn : 0 ≤ k * Real.sqrt (4 - k ^ 2) := mul_nonneg hk0 (Real.sqrt_nonneg _)
    have hsq : (k * Real.sqrt (4 - k ^ 2)) ^ 2 = r ^ 2 := by
      calc (k * Real.sqrt (4 - k ^ 2)) ^ 2 = k ^ 2 * (Real.sqrt (4 - k ^ 2)) ^ 2 := by ring
      _ = k ^ 2 * (4 - k ^ 2) := by rw [Real.sq_sqrt h4]
      _ = kSq * (4 - kSq) := by rw [hkSq]
      _ = r ^ 2 := hr.symm
    nlinarith
  exact ⟨by rw [cexp_dispersionAlpha_eq hk0 hk2, hprod, hkSq],
    by rw [cexp_neg_dispersionAlpha_eq hk0 hk2, hprod, hkSq]⟩

private def gsqaaInteriorRat (j : Fin 6) (vSq kSq : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  vSq • gsqaaLapRat +
    Matrix.diagonal (fun i ↦ (if i = 5 then 1 else 0) + (if i = 0 then 1 else 0) +
      (if i = j then 1 else 0)) -
    kSq • 1

private theorem gsqaaInteriorRat_apply (j : Fin 6) (vSq kSq : ℚ) (i r : Fin 6) :
    gsqaaInteriorRat j vSq kSq i r =
      vSq * gsqaaLapRat i r +
        (if i = r then (if i = 5 then 1 else 0) + (if i = 0 then 1 else 0) +
          (if i = j then 1 else 0) - kSq else 0) := by
  by_cases hir : i = r <;> simp [gsqaaInteriorRat, hir]; ring

private theorem gsqaa_leadDegreeMatrix_eq (j : Fin 6) :
    leadDegreeMatrix (gsqaaAttach j) =
      (Matrix.diagonal fun i : Fin 6 ↦
        (if i = 5 then (1 : ℚ) else 0) + (if i = 0 then 1 else 0) +
          (if i = j then 1 else 0)).map (Rat.castHom ℝ) := by
  have h0 : gsqaaAttach j 0 = 5 := rfl
  have h1 : gsqaaAttach j 1 = 0 := rfl
  have h2 : gsqaaAttach j 2 = j := rfl
  rw [leadDegreeMatrix_def]
  ext i r
  simp only [Matrix.mul_apply, Matrix.transpose_apply, leadMatrix_apply, Fin.sum_univ_three,
    h0, h1, h2, Matrix.map_apply, Rat.coe_castHom, Matrix.diagonal_apply]
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte, Rat.cast_add]
    split_ifs <;> norm_num
  · simp only [hir, ↓reduceIte, Rat.cast_zero]
    have hmul (a : Fin 6) :
        (if i = a then (1 : ℝ) else 0) * (if r = a then 1 else 0) = 0 := by
      split_ifs with ha hb
      · exact absurd (ha.trans hb.symm) hir
      · ring
      · ring
      · ring
    rw [hmul 5, hmul 0, hmul j]
    norm_num

private theorem gsqaa_interiorMatrix_eq (j : Fin 6) {v k : ℝ} {vSq kSq : ℚ}
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ)) :
    interiorMatrix gsqaaGraph (gsqaaAttach j) v k =
      (gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℝ) := by
  rw [interiorMatrix_def, internalHelmholtz_def, internalLap_def, gsqaa_lapMatrix_eq,
    gsqaa_leadDegreeMatrix_eq, hv, hk]
  ext i r
  by_cases hir : i = r <;> simp [gsqaaInteriorRat, hir]; ring

private theorem gsqaa_isUnit_interior (j : Fin 6) {v k : ℝ} {vSq kSq : ℚ}
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ))
    (Finv : Matrix (Fin 6) (Fin 6) ℚ) (hinv : gsqaaInteriorRat j vSq kSq * Finv = 1) :
    IsUnit (interiorMatrix gsqaaGraph (gsqaaAttach j) v k) := by
  rw [gsqaa_interiorMatrix_eq j hv hk]
  have h1 : (gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℝ) *
      Finv.map (Rat.castHom ℝ) = 1 := by
    rw [← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _)]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h1)

private theorem gsqaa_norm_sq_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

private theorem gsqaa_solve_col1 (j : Fin 6) (v k : ℝ) (vSq kSq : ℚ)
    (hv : v ^ 2 = (vSq : ℝ)) (hk : k ^ 2 = (kSq : ℝ)) (hk0 : 0 < k) (hk2 : k < 2)
    (Finv : Matrix (Fin 6) (Fin 6) ℚ) (hinv : gsqaaInteriorRat j vSq kSq * Finv = 1)
    (φ : Fin 6 → ℂ) (b : Fin 3 → ℂ)
    (h1 : -((gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℂ)) *ᵥ φ +
        (leadMatrix (gsqaaAttach j)).map Complex.ofReal *ᵥ b =
      -((leadMatrix (gsqaaAttach j)).map Complex.ofReal *ᵥ Pi.single 1 (1 : ℂ)))
    (h2 : (leadMatrix (gsqaaAttach j))ᵀ.map Complex.ofReal *ᵥ φ -
        Complex.exp (-Complex.I * dispersionAlpha k) • b =
      Complex.exp (Complex.I * dispersionAlpha k) • Pi.single 1 (1 : ℂ)) :
    scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 0 1 = b 0 ∧
      scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 1 1 = b 1 ∧
      scatteringMatrix gsqaaGraph (gsqaaAttach j) v k 2 1 = b 2 := by
  have hF := gsqaa_isUnit_interior j hv hk Finv hinv
  have hInt : (internalHelmholtz gsqaaGraph (gsqaaAttach j) v k).map Complex.ofReal =
      -((gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℂ)) := by
    have hF' : internalHelmholtz gsqaaGraph (gsqaaAttach j) v k =
        -((gsqaaInteriorRat j vSq kSq).map (Rat.castHom ℝ)) := by
      rw [← neg_neg (internalHelmholtz gsqaaGraph (gsqaaAttach j) v k), ← interiorMatrix_def,
        gsqaa_interiorMatrix_eq j hv hk]
    rw [hF']
    ext i r
    simp
  have hSys : scatteringBlockMatrix gsqaaGraph (gsqaaAttach j) v k *ᵥ Sum.elim φ b =
      scatteringBlockRhs (gsqaaAttach j) k (Pi.single 1 1) := by
    rw [scatteringBlockMatrix_mulVec, scatteringBlockRhs_def, hInt, h1, h2]
  have hb := ((scatSys_iff_scatteringMatrix hF hk0 hk2 (Pi.single 1 1) b φ).mp hSys).1
  have hcol : ∀ l : Fin 3, scatteringMatrix gsqaaGraph (gsqaaAttach j) v k l 1 = b l := by
    intro l
    simpa [Matrix.mulVec_single] using (congrFun hb l).symm
  exact ⟨hcol 0, hcol 1, hcol 2⟩

private theorem cexp_dispersion_kSqrt2 :
    Real.sqrt 2 ^ 2 = ((2 : ℚ) : ℝ) ∧ 0 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 ∧
      Complex.exp (Complex.I * dispersionAlpha (Real.sqrt 2)) =
        ((1 - (2 : ℝ) / 2 : ℝ) : ℂ) + ((2 / 2 : ℝ) : ℂ) * Complex.I ∧
      Complex.exp (-Complex.I * dispersionAlpha (Real.sqrt 2)) =
        ((1 - (2 : ℝ) / 2 : ℝ) : ℂ) - ((2 / 2 : ℝ) : ℂ) * Complex.I := by
  have hk2 : Real.sqrt 2 ^ 2 = ((2 : ℚ) : ℝ) := by norm_num
  have hk0 : 0 < Real.sqrt 2 := by positivity
  have hklt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq (kSq := 2) (r := 2) hk0.le hklt.le
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hk2, hk0, hklt, hexpP, hexpM⟩

private theorem cexp_dispersion_kSqrt3 :
    Real.sqrt 3 ^ 2 = ((3 : ℚ) : ℝ) ∧ 0 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 ∧
      Complex.exp (Complex.I * dispersionAlpha (Real.sqrt 3)) =
        ((1 - (3 : ℝ) / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∧
      Complex.exp (-Complex.I * dispersionAlpha (Real.sqrt 3)) =
        ((1 - (3 : ℝ) / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have hk2 : Real.sqrt 3 ^ 2 = ((3 : ℚ) : ℝ) := by norm_num
  have hk0 : 0 < Real.sqrt 3 := by positivity
  have hklt : Real.sqrt 3 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq (kSq := 3) (r := Real.sqrt 3) hk0.le hklt.le
    hk0.le (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  exact ⟨hk2, hk0, hklt, hexpP, hexpM⟩

/-- Exact scattering amplitudes at `k = √2, v = 1` for vertex 2 (`j = 1`):
`‖a‖^2 = 2/13, ‖b‖^2 = 1/13, ‖c‖^2 = 10/13` (`bc.tex:534-535`). -/
theorem gsqaa_vertex2_kSqrt2 :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 1) 1 (Real.sqrt 2)
    ‖S 0 1‖ ^ 2 = 2 / 13 ∧ ‖S 1 1‖ ^ 2 = 1 / 13 ∧ ‖S 2 1‖ ^ 2 = 10 / 13 := by
  dsimp only
  obtain ⟨hk2, hk0, hklt, hexpP, hexpM⟩ := cexp_dispersion_kSqrt2
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![-1 / 2, -1, -1 / 2, -1 / 2, 1, 1 / 2; -1, 0, 0, -1, 1, 0;
       -1 / 2, 0, 1 / 2, -1 / 2, 0, -1 / 2; -1 / 2, -1, -1 / 2, 1 / 2, 0, 1 / 2;
       1, 1, 0, 0, -1, -1; 1 / 2, 0, -1 / 2, 1 / 2, -1, 1 / 2]
  let φ : Fin 6 → ℂ :=
    ![((-3 / 13 : ℝ) : ℂ) + ((15 / 13 : ℝ) : ℂ) * Complex.I,
      ((-11 / 13 : ℝ) : ℂ) + ((3 / 13 : ℝ) : ℂ) * Complex.I,
      ((-5 / 13 : ℝ) : ℂ) + ((-1 / 13 : ℝ) : ℂ) * Complex.I,
      ((-3 / 13 : ℝ) : ℂ) + ((15 / 13 : ℝ) : ℂ) * Complex.I,
      ((9 / 13 : ℝ) : ℂ) + ((-19 / 13 : ℝ) : ℂ) * Complex.I,
      ((5 / 13 : ℝ) : ℂ) + ((1 / 13 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((-1 / 13 : ℝ) : ℂ) + ((5 / 13 : ℝ) : ℂ) * Complex.I,
      ((-2 / 13 : ℝ) : ℂ) + ((-3 / 13 : ℝ) : ℂ) * Complex.I,
      ((-3 / 13 : ℝ) : ℂ) + ((-11 / 13 : ℝ) : ℂ) * Complex.I]
  obtain ⟨ha, hb, hc⟩ := gsqaa_solve_col1 1 1 (Real.sqrt 2) 1 2
    (by norm_num) hk2 hk0 hklt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;> norm_num)
  rw [ha, hb, hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show b 0 = ((-1 / 13 : ℝ) : ℂ) + ((5 / 13 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num
  · rw [show b 1 = ((-2 / 13 : ℝ) : ℂ) + ((-3 / 13 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num
  · rw [show b 2 = ((-3 / 13 : ℝ) : ℂ) + ((-11 / 13 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num

/-- Exact scattering amplitudes at `k = √2, v = 1` for vertex 5 (`j = 4`):
`‖a‖^2 = 2/13, ‖b‖^2 = 9/13, ‖c‖^2 = 2/13` (`bc.tex:534-535`, with `‖b_2‖ ≠ ‖b_5‖`). -/
theorem gsqaa_vertex5_kSqrt2 :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 4) 1 (Real.sqrt 2)
    ‖S 0 1‖ ^ 2 = 2 / 13 ∧ ‖S 1 1‖ ^ 2 = 9 / 13 ∧ ‖S 2 1‖ ^ 2 = 2 / 13 := by
  dsimp only
  obtain ⟨hk2, hk0, hklt, hexpP, hexpM⟩ := cexp_dispersion_kSqrt2
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![1 / 2, -1, -1 / 2, 1 / 2, 0, 1 / 2; -1, -1, 0, 0, 1, 1;
       -1 / 2, 0, 1 / 2, -1 / 2, 0, -1 / 2; 1 / 2, 0, -1 / 2, 1 / 2, -1, -1 / 2;
       0, 1, 0, -1, 0, -1; 1 / 2, 1, -1 / 2, -1 / 2, -1, -1 / 2]
  let φ : Fin 6 → ℂ :=
    ![((9 / 13 : ℝ) : ℂ) + ((7 / 13 : ℝ) : ℂ) * Complex.I,
      ((-15 / 13 : ℝ) : ℂ) + ((-3 / 13 : ℝ) : ℂ) * Complex.I,
      ((-9 / 13 : ℝ) : ℂ) + ((-7 / 13 : ℝ) : ℂ) * Complex.I,
      ((5 / 13 : ℝ) : ℂ) + ((1 / 13 : ℝ) : ℂ) * Complex.I,
      ((1 / 13 : ℝ) : ℂ) + ((-5 / 13 : ℝ) : ℂ) * Complex.I,
      ((5 / 13 : ℝ) : ℂ) + ((1 / 13 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((-1 / 13 : ℝ) : ℂ) + ((5 / 13 : ℝ) : ℂ) * Complex.I,
      ((6 / 13 : ℝ) : ℂ) + ((9 / 13 : ℝ) : ℂ) * Complex.I,
      ((5 / 13 : ℝ) : ℂ) + ((1 / 13 : ℝ) : ℂ) * Complex.I]
  obtain ⟨ha, hb, hc⟩ := gsqaa_solve_col1 4 1 (Real.sqrt 2) 1 2
    (by norm_num) hk2 hk0 hklt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;> norm_num)
  rw [ha, hb, hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show b 0 = ((-1 / 13 : ℝ) : ℂ) + ((5 / 13 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num
  · rw [show b 1 = ((6 / 13 : ℝ) : ℂ) + ((9 / 13 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num
  · rw [show b 2 = ((5 / 13 : ℝ) : ℂ) + ((1 / 13 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]; norm_num

/-- Total reflection at `k = √3, v = 1` for vertex 2 (`j = 1`): `a = 0`, `c = 0`, `‖b‖ = 1`
(`bc.tex:538-541`). -/
theorem gsqaa_vertex2_kSqrt3 :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 1) 1 (Real.sqrt 3)
    S 0 1 = 0 ∧ S 2 1 = 0 ∧ ‖S 1 1‖ = 1 := by
  dsimp only
  obtain ⟨hk2, hk0, hklt, hexpP, hexpM⟩ := cexp_dispersion_kSqrt3
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![1, 0, -1, -1, 1, 0; 0, 0, -1, 0, 0, 1; -1, -1, 1, 1, -1, 0;
       -1, 0, 1, 0, 0, -1; 1, 0, -1, 0, 0, 0; 0, 1, 0, -1, 0, 0]
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  let φ : Fin 6 → ℂ := ![z, 0, -z, -z, z, 0]
  let b : Fin 3 → ℂ := ![0, ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I, 0]
  obtain ⟨ha, hb, hc⟩ := gsqaa_solve_col1 1 1 (Real.sqrt 3) 1 3
    (by norm_num) hk2 hk0 hklt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, z, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, z, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  rw [ha, hb, hc]
  refine ⟨rfl, rfl, ?_⟩
  have hsq : ‖b 1‖ ^ 2 = 1 := by
    rw [show b 1 = ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (b 1)]

/-- Complete top-lead switching at `k = √3, v = 1` for vertex 5 (`j = 4`): `a = 0`, `b = 0`,
`‖c‖ = 1` (`bc.tex:542-543`). -/
theorem gsqaa_vertex5_kSqrt3 :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 4) 1 (Real.sqrt 3)
    S 0 1 = 0 ∧ S 1 1 = 0 ∧ ‖S 2 1‖ = 1 := by
  dsimp only
  obtain ⟨hk2, hk0, hklt, hexpP, hexpM⟩ := cexp_dispersion_kSqrt3
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![0, 0, 0, -1, 1, 0; 0, 0, -1, 0, 0, 1; 0, -1, 1, 1, -1, -1;
       -1, 0, 1, 0, 0, -1; 1, 0, -1, 0, 0, 0; 0, 1, -1, -1, 0, 1]
  let w : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  let φ : Fin 6 → ℂ := ![w, 0, -w, -1, 1, 0]
  let b : Fin 3 → ℂ := ![0, 0, w]
  obtain ⟨ha, hb, hc⟩ := gsqaa_solve_col1 4 1 (Real.sqrt 3) 1 3
    (by norm_num) hk2 hk0 hklt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, w, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, w, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  rw [ha, hb, hc]
  refine ⟨rfl, rfl, ?_⟩
  have hsq : ‖b 2‖ ^ 2 = 1 := by
    rw [show b 2 = w from rfl]
    dsimp only [w]
    rw [gsqaa_norm_sq_add_mul_I]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (b 2)]

/-- Disproof of the `j = 3, k^2 = 3` claim (`bc.tex:543-545`) asserting `b = c = 0, a ≈ 1`:
the exact amplitudes satisfy `‖a‖^2 = 1/9, ‖b‖^2 = 7/9, ‖c‖^2 = 1/9` (hence `b ≠ 0`, `c ≠ 0`,
and `‖a‖ = 1/3`). -/
theorem gsqaa_vertex3_kSqrt3_false :
    let S := scatteringMatrix gsqaaGraph (gsqaaAttach 2) 1 (Real.sqrt 3)
    ‖S 0 1‖ ^ 2 = 1 / 9 ∧ ‖S 1 1‖ ^ 2 = 7 / 9 ∧ ‖S 2 1‖ ^ 2 = 1 / 9 ∧
      S 1 1 ≠ 0 ∧ S 2 1 ≠ 0 ∧ ‖S 0 1‖ = 1 / 3 := by
  dsimp only
  obtain ⟨hk2, hk0, hklt, hexpP, hexpM⟩ := cexp_dispersion_kSqrt3
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![2 / 3, -1 / 3, -1 / 3, -2 / 3, 2 / 3, -1 / 3;
       -1 / 3, -1 / 3, -1 / 3, 1 / 3, -1 / 3, 2 / 3;
       -1 / 3, -1 / 3, 2 / 3, 1 / 3, -1 / 3, -1 / 3;
       -2 / 3, 1 / 3, 1 / 3, -1 / 3, 1 / 3, -2 / 3;
       2 / 3, -1 / 3, -1 / 3, 1 / 3, -1 / 3, -1 / 3;
       -1 / 3, 2 / 3, -1 / 3, -2 / 3, -1 / 3, 2 / 3]
  let u : ℂ := ((1 / 6 : ℝ) : ℂ) + ((Real.sqrt 3 / 6 : ℝ) : ℂ) * Complex.I
  let φ : Fin 6 → ℂ :=
    ![2 * u, -u, -u, ((-2 / 3 : ℝ) : ℂ) + ((-Real.sqrt 3 / 3 : ℝ) : ℂ) * Complex.I, 2 * u, -u]
  let b : Fin 3 → ℂ :=
    ![(1 / 3 : ℂ), ((-1 / 6 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I, (1 / 3 : ℂ)]
  obtain ⟨ha, hb, hc⟩ := gsqaa_solve_col1 2 1 (Real.sqrt 3) 1 3
    (by norm_num) hk2 hk0 hklt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, u, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num <;> ring_nf)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, u, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  rw [ha, hb, hc]
  have na : ‖b 0‖ ^ 2 = 1 / 9 := by
    rw [show b 0 = (1 / 3 : ℂ) from rfl]; norm_num
  have nb : ‖b 1‖ ^ 2 = 7 / 9 := by
    rw [show b 1 = ((-1 / 6 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I from rfl,
      gsqaa_norm_sq_add_mul_I]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have nc : ‖b 2‖ ^ 2 = 1 / 9 := by
    rw [show b 2 = (1 / 3 : ℂ) from rfl]; norm_num
  refine ⟨na, nb, nc, ?_, ?_, ?_⟩
  · intro h0; rw [h0, norm_zero] at nb; norm_num at nb
  · intro h0; rw [h0, norm_zero] at nc; norm_num at nc
  · nlinarith [norm_nonneg (b 0)]

private theorem gsqaa_vHalf_vertex3_kSqrt2Div2 :
    ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) (Real.sqrt 2 / 2) 0 1‖ ^ 2 = 7 / 18 := by
  have hv : ((1 / 2 : ℝ) ^ 2) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hkA2 : (Real.sqrt 2 / 2) ^ 2 = ((1 / 2 : ℚ) : ℝ) := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast; linarith
  have hkA0 : 0 < Real.sqrt 2 / 2 := by positivity
  have hkAlt : Real.sqrt 2 / 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq (kSq := 1 / 2) (r := Real.sqrt 7 / 2)
    hkA0.le hkAlt.le (by positivity) (by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linarith)
    (by
      have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      linarith)
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![1 / 3, -3, -1 / 3, 1 / 3, 1, 1 / 3; -3, -9, -1, -3, 7, 1;
       -1 / 3, -1, 1 / 3, -1 / 3, -1, -1 / 3; 1 / 3, -3, -1 / 3, 13 / 3, -3, 1 / 3;
       1, 7, -1, -3, -9, -3; 1 / 3, 1, -1 / 3, 1 / 3, -3, 1 / 3]
  let φ : Fin 6 → ℂ :=
    ![((7 / 12 : ℝ) : ℂ) + ((Real.sqrt 7 / 12 : ℝ) : ℂ) * Complex.I,
      ((-35 / 12 : ℝ) : ℂ) + ((11 * Real.sqrt 7 / 12 : ℝ) : ℂ) * Complex.I,
      ((-7 / 12 : ℝ) : ℂ) + ((-Real.sqrt 7 / 12 : ℝ) : ℂ) * Complex.I,
      ((7 / 12 : ℝ) : ℂ) + ((Real.sqrt 7 / 12 : ℝ) : ℂ) * Complex.I,
      ((7 / 12 : ℝ) : ℂ) + ((-7 * Real.sqrt 7 / 12 : ℝ) : ℂ) * Complex.I,
      ((7 / 12 : ℝ) : ℂ) + ((Real.sqrt 7 / 12 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((7 / 24 : ℝ) : ℂ) + ((5 * Real.sqrt 7 / 24 : ℝ) : ℂ) * Complex.I,
      ((1 / 6 : ℝ) : ℂ) + ((-Real.sqrt 7 / 6 : ℝ) : ℂ) * Complex.I,
      ((-7 / 24 : ℝ) : ℂ) + ((-5 * Real.sqrt 7 / 24 : ℝ) : ℂ) * Complex.I]
  have hA := (gsqaa_solve_col1 2 (1 / 2) (Real.sqrt 2 / 2) (1 / 4) (1 / 2)
    hv hkA2 hkA0 hkAlt Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num <;> ring_nf)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)])).1
  rw [hA, show b 0 = ((7 / 24 : ℝ) : ℂ) + ((5 * Real.sqrt 7 / 24 : ℝ) : ℂ) * Complex.I from rfl,
    gsqaa_norm_sq_add_mul_I]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]

private theorem gsqaa_vHalf_vertex3_kOne :
    ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) 1 0 1‖ ^ 2 = 201 / 1813 := by
  have hv : ((1 / 2 : ℝ) ^ 2) = ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hkB2 : ((1 : ℝ) ^ 2) = ((1 : ℚ) : ℝ) := by norm_num
  obtain ⟨hexpP, hexpM⟩ := cexp_dispersion_of_sq (k := 1) (kSq := 1) (r := Real.sqrt 3)
    (by norm_num) (by norm_num) (by positivity) (by norm_num)
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  let Finv : Matrix (Fin 6) (Fin 6) ℚ :=
    !![61 / 45, -23 / 45, -1 / 3, -7 / 9, 13 / 45, -11 / 45;
       -23 / 45, -71 / 45, -1 / 3, 5 / 9, 1 / 45, 13 / 45;
       -1 / 3, -1 / 3, 1, -1 / 3, -1 / 3, -1 / 3;
       -7 / 9, 5 / 9, -1 / 3, -19 / 9, 5 / 9, -7 / 9;
       13 / 45, 1 / 45, -1 / 3, 5 / 9, -71 / 45, -23 / 45;
       -11 / 45, 13 / 45, -1 / 3, -7 / 9, -23 / 45, 61 / 45]
  let φ : Fin 6 → ℂ :=
    ![((4425 / 3626 : ℝ) : ℂ) + ((2559 * Real.sqrt 3 / 3626 : ℝ) : ℂ) * Complex.I,
      ((-2139 / 3626 : ℝ) : ℂ) + ((-765 * Real.sqrt 3 / 3626 : ℝ) : ℂ) * Complex.I,
      ((-3 / 74 : ℝ) : ℂ) + ((-21 * Real.sqrt 3 / 74 : ℝ) : ℂ) * Complex.I,
      ((-87 / 74 : ℝ) : ℂ) + ((-17 * Real.sqrt 3 / 74 : ℝ) : ℂ) * Complex.I,
      ((81 / 3626 : ℝ) : ℂ) + ((863 * Real.sqrt 3 / 3626 : ℝ) : ℂ) * Complex.I,
      ((-15 / 3626 : ℝ) : ℂ) + ((-697 * Real.sqrt 3 / 3626 : ℝ) : ℂ) * Complex.I]
  let b : Fin 3 → ℂ :=
    ![((519 / 1813 : ℝ) : ℂ) + ((-178 * Real.sqrt 3 / 1813 : ℝ) : ℂ) * Complex.I,
      ((187 / 3626 : ℝ) : ℂ) + ((1679 * Real.sqrt 3 / 3626 : ℝ) : ℂ) * Complex.I,
      ((15 / 37 : ℝ) : ℂ) + ((-6 * Real.sqrt 3 / 37 : ℝ) : ℂ) * Complex.I]
  have hB := (gsqaa_solve_col1 2 (1 / 2) 1 (1 / 4) 1
    hv hkB2 (by norm_num) (by norm_num) Finv
    (by
      ext i r; fin_cases i <;> fin_cases r <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, Finv, Matrix.mul_apply, Fin.sum_univ_six] <;>
        norm_num)
    φ b
    (by
      ext i; fin_cases i <;> apply Complex.ext <;>
        simp [gsqaaInteriorRat_apply, gsqaaLapRat, φ, b, Matrix.mulVec, dotProduct,
          Fin.sum_univ_six, Fin.sum_univ_three, leadMatrix_apply] <;> norm_num <;> ring_nf)
    (by
      rw [hexpP, hexpM]
      ext l; fin_cases l <;> apply Complex.ext <;>
        simp [φ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_six, leadMatrix_apply] <;>
        ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])).1
  rw [hB, show b 0 = ((519 / 1813 : ℝ) : ℂ) + ((-178 * Real.sqrt 3 / 1813 : ℝ) : ℂ) * Complex.I
    from rfl, gsqaa_norm_sq_add_mul_I]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Disproof of the `v = 0.5, j = 3, k = √2 / 2` minimum claim (`bc.tex:592`):
`‖a(√2 / 2)‖^2 = 7 / 18`, whereas `‖a(1)‖^2 = 201 / 1813 < 7 / 18`, so `√2 / 2` does not
minimize `|a|` on `(0, 2)`. -/
theorem gsqaa_vHalf_vertex3_sqrtTwoDivTwo_not_min :
    let aFn := fun k : ℝ ↦ scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) k 0 1
    ‖aFn (Real.sqrt 2 / 2)‖ ^ 2 = 7 / 18 ∧
      ‖aFn 1‖ ^ 2 = 201 / 1813 ∧
      ‖aFn 1‖ < ‖aFn (Real.sqrt 2 / 2)‖ ∧
      ¬ IsMinOn (fun k ↦ ‖aFn k‖) (Set.Ioo 0 2) (Real.sqrt 2 / 2) := by
  dsimp only
  have hnormA := gsqaa_vHalf_vertex3_kSqrt2Div2
  have hnormB := gsqaa_vHalf_vertex3_kOne
  have hlt : ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) 1 0 1‖ <
      ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) (Real.sqrt 2 / 2) 0 1‖ := by
    have hsq : ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) 1 0 1‖ ^ 2 <
        ‖scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) (Real.sqrt 2 / 2) 0 1‖ ^ 2 := by
      rw [hnormA, hnormB]; norm_num
    nlinarith [norm_nonneg (scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) 1 0 1),
      norm_nonneg (scatteringMatrix gsqaaGraph (gsqaaAttach 2) (1 / 2) (Real.sqrt 2 / 2) 0 1)]
  refine ⟨hnormA, hnormB, hlt, fun hmin ↦ not_lt_of_ge (hmin ⟨by norm_num, by norm_num⟩) hlt⟩

end Papers.arxiv_2508_20781
