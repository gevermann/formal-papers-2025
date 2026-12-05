module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16488.SphericalReduction
public import Papers.arxiv_2510_16488.SymmetricInequalities

import TauCeti.Analysis.InnerProductSpace.SchurHorn

/-!
# Global Maximisers of Total Facet Area in Ellipsoids

Formalization of the Gram-minor formula, spherical-orthotope facet-area formula, Schur–Horn
constant-diagonal attainment, sharp global upper bound, equality characterizations across all
dimensions `n ≥ 1`, and the unit-ball hypercube specialization for Section 4 of
`main.tex` (`arXiv:2510.16488v4`).

## Main declarations

* `posDef_det_submatrix_succAbove`
* `totalFacetArea_eq_sqrt_det_sum_inv`
* `totalFacetArea_map_ofOrthotope`
* `exists_mem_orthogonalGroup_diag_eq_const`
* `maxTotalFacetArea`, `maxTotalFacetArea_def`
* `totalFacetArea_le_maxTotalFacetArea`
* `exists_inscribed_totalFacetArea_eq`
* `totalFacetArea_eq_maxTotalFacetArea_iff`
* `totalFacetArea_eq_maxTotalFacetArea_iff_fin_two`
* `exists_fin_two_inscribed_totalFacetArea_eq_max_toSet_ne`
* `totalFacetArea_eq_maxTotalFacetArea_iff_one`

## Source correspondence

Read against Section 4 of `main.tex` (`arXiv:2510.16488v4`):

* `\label{eq:S-gram}` (`lines 407–413`):
  `posDef_det_submatrix_succAbove`,
  `totalFacetArea_eq_sqrt_det_sum_inv`.
* `\label{eq:S-key}` (`lines 421–425`):
  `totalFacetArea_map_ofOrthotope`.
* Theorem `\label{thm:schur-horn}`(a) and `\label{eq:S-equality-nge3}` (`lines 468–473`, `504–505`):
  `exists_mem_orthogonalGroup_diag_eq_const`.
* Theorem `\label{thm:S-global}` (`lines 461–514`) and Remark `\label{rem:n2-equality-different}`
  (`lines 516–522`):
  `maxTotalFacetArea`,
  `totalFacetArea_le_maxTotalFacetArea`,
  `exists_inscribed_totalFacetArea_eq`,
  `totalFacetArea_eq_maxTotalFacetArea_iff`,
  `totalFacetArea_eq_maxTotalFacetArea_iff_fin_two`,
  `exists_fin_two_inscribed_totalFacetArea_eq_max_toSet_ne`.
* Euclidean-ball characterization (`n ≥ 1`):
  `totalFacetArea_eq_maxTotalFacetArea_iff_one`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

/-! ### 1. Principal Minor Identity and Gram Formula for Facet Area -/

section GramFormula

/-- For a positive-definite real matrix `G` on `Fin (m + 1)`, the `(i, i)` principal minor equals
`G.det * G⁻¹ i i` (with `0 < G⁻¹ i i` via `hG.inv.diag_pos`). -/
theorem posDef_det_submatrix_succAbove {m : ℕ} {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : G.PosDef) (i : Fin (m + 1)) :
    (G.submatrix i.succAbove i.succAbove).det = G.det * G⁻¹ i i := by
  have hdet : IsUnit G.det := IsUnit.mk0 G.det hG.det_pos.ne'
  rw [Matrix.nonsing_inv_apply G hdet, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    hdet.mul_val_inv, one_mul, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsign : (-1 : ℝ) ^ ((i : ℕ) + (i : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hsign, one_mul]

/-- Expresses the total facet area of an `(m + 1)`-dimensional centred parallelepiped `P` in terms
of the determinant and inverse diagonal entries of its Gram matrix:
$S(P) = 2 \sqrt{\det G} \sum_i \sqrt{(G^{-1})_{ii}}$. -/
theorem totalFacetArea_eq_sqrt_det_sum_inv {m : ℕ} (P : CentredParallelepiped (m + 1)) :
    P.totalFacetArea = 2 * √(P.gramMatrix.det) * ∑ i, √(P.gramMatrix⁻¹ i i) := by
  rw [CentredParallelepiped.totalFacetArea_succ]
  have hG : P.gramMatrix.PosDef := P.posDef_gramMatrix
  have hterm : ∀ i : Fin (m + 1),
      √((P.gramMatrix.submatrix i.succAbove i.succAbove).det) =
        √(P.gramMatrix.det) * √(P.gramMatrix⁻¹ i i) := fun i ↦ by
    rw [posDef_det_submatrix_succAbove hG i, Real.sqrt_mul hG.det_pos.le]
  simp_rw [hterm, ← Finset.mul_sum, mul_assoc]

end GramFormula

/-! ### 2. Spherical Orthotope Facet-Area Formula -/

section OrthotopeFormula

/-- Orthogonal conjugation preserves positive definiteness of real matrices. -/
private lemma posDef_transpose_mul_mul_of_mem_orthogonalGroup {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Uᵀ * M * U).PosDef := by
  have hU_inj : Function.Injective U.mulVec := fun x y hxy ↦ by
    have h := congrArg Uᵀ.mulVec hxy
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU,
      Matrix.one_mulVec, Matrix.one_mulVec] at h
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM.conjTranspose_mul_mul_same hU_inj

/-- Orthogonal conjugation preserves matrix trace. -/
private lemma trace_transpose_mul_mul_of_mem_orthogonalGroup {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Uᵀ * M * U).trace = M.trace := by
  rw [Matrix.trace_mul_comm (Uᵀ * M) U, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU, Matrix.one_mul]

/-- Gram matrix of the `CFC.sqrt A`-image of an orthotope `ofOrthotope U hU lam hlam`. -/
private lemma gramMatrix_map_ofOrthotope {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    ((CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
      ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv).gramMatrix =
      Matrix.diagonal lam * (Uᵀ * A * U) * Matrix.diagonal lam := by
  have hsymm : (CFC.sqrt A).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (posDef_cfcSqrt hA).isHermitian
  have hquad : ∀ i j : Fin n,
      ⟪(CFC.sqrt A).toEuclideanLin (orthCol U i),
        (CFC.sqrt A).toEuclideanLin (orthCol U j)⟫_ℝ = (Uᵀ * A * U) i j := fun i j ↦ by
    rw [hsymm (orthCol U i) ((CFC.sqrt A).toEuclideanLin (orthCol U j)),
      show (CFC.sqrt A).toEuclideanLin ((CFC.sqrt A).toEuclideanLin (orthCol U j)) =
          (CFC.sqrt A * CFC.sqrt A).toEuclideanLin (orthCol U j) by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      cfcSqrt_mul_self hA, inner_orthCol_eq_transpose_mulVec]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      orthCol_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun s _ ↦ by ring)
  ext i j
  simp only [CentredParallelepiped.gramMatrix_apply, CentredParallelepiped.mapLinearEquiv_edgeVec,
    CentredParallelepiped.ofOrthotope_edgeVec, ContinuousLinearEquiv.coe_toLinearEquiv,
    Matrix.toEuclideanCLE_apply, map_smul, real_inner_smul_left, real_inner_smul_right, hquad,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- For `1 ≤ n`, positive-definite `A`, orthogonal `U`, and positive edge lengths `lam`, the total
facet area of the image under `CFC.sqrt A` of `CentredParallelepiped.ofOrthotope U hU lam hlam` is
$2 \sqrt{\det A} (\prod_j \lambda_j) \sum_i \sqrt{(U^{\top} A^{-1} U)_{ii}} / \lambda_i$. -/
theorem totalFacetArea_map_ofOrthotope {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    ((CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
      ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
      ).totalFacetArea =
      2 * √(A.det) * (∏ j, lam j) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / lam i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let P := (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
    ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  change P.totalFacetArea = _
  rw [totalFacetArea_eq_sqrt_det_sum_inv P]
  have hG : P.gramMatrix = Matrix.diagonal lam * (Uᵀ * A * U) * Matrix.diagonal lam :=
    gramMatrix_map_ofOrthotope hA hU hlam
  have hprod_pos : 0 < ∏ j, lam j := Finset.prod_pos fun j _ ↦ hlam j
  have hdet_U : (Uᵀ * U).det = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp hU, Matrix.det_one]
  have hdet_G : P.gramMatrix.det = A.det * (∏ j, lam j) ^ 2 := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hcomm : Uᵀ.det * A.det * U.det = (Uᵀ * U).det * A.det := by
      rw [Matrix.det_mul]
      ring
    rw [hcomm, hdet_U, one_mul]
    ring
  have hsqrt_det : √(P.gramMatrix.det) = √(A.det) * ∏ j, lam j := by
    rw [hdet_G, Real.sqrt_mul hA.det_pos.le, Real.sqrt_sq hprod_pos.le]
  let Dinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal fun i ↦ (lam i)⁻¹
  have hD_mul : Dinv * Matrix.diagonal lam = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin (m + 1)) (α := ℝ) with i
    exact inv_mul_cancel₀ (hlam i).ne'
  have hG_inv : P.gramMatrix⁻¹ = Dinv * (Uᵀ * A⁻¹ * U) * Dinv := by
    refine Matrix.inv_eq_left_inv ?_
    have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hU
    have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (IsUnit.mk0 A.det hA.det_pos.ne')
    calc
      (Dinv * (Uᵀ * A⁻¹ * U) * Dinv) * P.gramMatrix =
          Dinv * Uᵀ * A⁻¹ * U * (Dinv * Matrix.diagonal lam) * Uᵀ * A * U *
            Matrix.diagonal lam := by
        rw [hG]
        simp only [Matrix.mul_assoc]
      _ = Dinv * Uᵀ * A⁻¹ * (U * Uᵀ) * A * U * Matrix.diagonal lam := by
        rw [hD_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Dinv * Uᵀ * (A⁻¹ * A) * U * Matrix.diagonal lam := by
        rw [hUU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Dinv * (Uᵀ * U) * Matrix.diagonal lam := by
        rw [hAA, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [(Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp hU, Matrix.mul_one, hD_mul]
  have hUA_pos : (Uᵀ * A⁻¹ * U).PosDef :=
    posDef_transpose_mul_mul_of_mem_orthogonalGroup hA.inv hU
  have hdiag_inv : ∀ i : Fin (m + 1),
      √(P.gramMatrix⁻¹ i i) = √((Uᵀ * A⁻¹ * U) i i) / lam i := fun i ↦ by
    have hentry : P.gramMatrix⁻¹ i i = (Uᵀ * A⁻¹ * U) i i / lam i ^ 2 := by
      rw [hG_inv]
      simp only [Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [hentry, Real.sqrt_div hUA_pos.diag_pos.le, Real.sqrt_sq (hlam i).le]
  rw [hsqrt_det]
  simp_rw [hdiag_inv]
  ring

end OrthotopeFormula

/-! ### 3. Schur–Horn Constant-Diagonal Attainment -/

section SchurHorn

/-- By the Schur–Horn theorem, for `1 ≤ n` and any real symmetric (`IsHermitian`) $n \times n$
matrix `C`, there exists an orthogonal matrix `U` such that every diagonal entry of `Uᵀ * C * U`
equals `C.trace / n`. -/
theorem exists_mem_orthogonalGroup_diag_eq_const {n : ℕ} (hn : 1 ≤ n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsHermitian) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ i, (Uᵀ * C * U) i i = C.trace / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hT : C.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC
  have hn_finrank : Module.finrank ℝ E = m + 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let eig : Fin (m + 1) → ℝ := hT.eigenvalues hn_finrank
  have hsum_eig : ∑ i, eig i = C.trace := by
    let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    have hsum := (hT.sum_re_inner_apply_self_eq_sum_eigenvalues hn_finrank b).symm
    rw [hsum]
    simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [b, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
      PiLp.single_apply]
  let d : Fin (m + 1) → ℝ := fun _ ↦ C.trace / ((m + 1 : ℕ) : ℝ)
  have hd_mem : d ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin (m + 1)) ↦ eig ∘ σ) := by
    let w : Fin (m + 1) → ℝ := fun _ ↦ ((m + 1 : ℕ) : ℝ)⁻¹
    let z : Fin (m + 1) → (Fin (m + 1) → ℝ) := fun a k ↦ eig (k + a)
    refine mem_convexHull_of_exists_fintype w z (fun _ ↦ by positivity) ?_
      (fun a ↦ ⟨Equiv.addRight a, rfl⟩) ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    · ext k
      simp only [d, w, z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have hshift : ∑ a : Fin (m + 1), eig (k + a) = ∑ i : Fin (m + 1), eig i :=
        Equiv.sum_comp (Equiv.addLeft k) eig
      rw [hshift, hsum_eig, div_eq_inv_mul]
  obtain ⟨e, he⟩ :=
    hT.exists_orthonormalBasis_re_inner_apply_self_eq_of_mem_convexHull hn_finrank hd_mem
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun row col ↦ e col row
  have hU : U ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have horth := orthonormal_iff_ite.mp e.orthonormal i j
    rw [PiLp.inner_apply] at horth
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply,
      conj_trivial, Matrix.one_apply] at horth ⊢
    rw [← horth]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  refine ⟨U, hU, fun i ↦ ?_⟩
  have hi := he i
  simp only [RCLike.re_to_real, d] at hi
  rw [← hi, real_inner_comm]
  simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.toLpLin_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun s _ ↦ by ring)

end SchurHorn

/-! ### 4. Global Maximum of Total Facet Area and Equality Characterizations -/

section GlobalMax

/-- The sharp global upper bound $2^n n^{-(n - 2)/2} \sqrt{\det A} \sqrt{\mathrm{tr}(A^{-1})}$
for the total facet area of a centred parallelepiped inscribed in `ellipsoid A`. -/
@[expose] noncomputable def maxTotalFacetArea (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 ^ n * (n : ℝ) ^ (-(((n : ℝ) - 2) / 2)) * √(A.det) * √(A⁻¹.trace)

/-- Definitional unfolding of `maxTotalFacetArea`. -/
theorem maxTotalFacetArea_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    maxTotalFacetArea n A =
      2 ^ n * (n : ℝ) ^ (-(((n : ℝ) - 2) / 2)) * √(A.det) * √(A⁻¹.trace) := rfl

/-- Algebraic rewrite connecting `maxTotalFacetArea n A` to the product bound from
`prod_mul_sqrt_sum_inv_sq_le_four`. -/
private lemma maxTotalFacetArea_eq_two_mul {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    maxTotalFacetArea n A =
      2 * √(A.det) * √(A⁻¹.trace) * ((2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2)) := by
  rw [maxTotalFacetArea_def]
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [pow_succ']
  have hexp : -(((n : ℝ) - 2) / 2) = (2 - (n : ℝ)) / 2 := by ring
  rw [hexp, ← hpow2]
  ring

/-- Cauchy–Schwarz upper bound and equality characterization for `∑ i, α i / lam i` where
`α i = √((Uᵀ * A⁻¹ * U) i i)`. -/
private lemma sum_sqrt_diag_div_le_and_eq_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    (∑ i, √((Uᵀ * A⁻¹ * U) i i) / lam i ≤ √(A⁻¹.trace) * √(∑ i, (lam i ^ 2)⁻¹)) ∧
    (∑ i, √((Uᵀ * A⁻¹ * U) i i) / lam i = √(A⁻¹.trace) * √(∑ i, (lam i ^ 2)⁻¹) ↔
      ∀ i j : Fin n, lam i * √((Uᵀ * A⁻¹ * U) i i) = lam j * √((Uᵀ * A⁻¹ * U) j j)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hUA_pos : (Uᵀ * A⁻¹ * U).PosDef :=
    posDef_transpose_mul_mul_of_mem_orthogonalGroup hA.inv hU
  let α : Fin n → ℝ := fun i ↦ √((Uᵀ * A⁻¹ * U) i i)
  have hα_pos : ∀ i, 0 < α i := fun i ↦ Real.sqrt_pos.mpr hUA_pos.diag_pos
  have hsum_α_sq : ∑ i, α i ^ 2 = A⁻¹.trace := by
    calc
      ∑ i, α i ^ 2 = ∑ i, (Uᵀ * A⁻¹ * U) i i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt hUA_pos.diag_pos.le
      _ = (Uᵀ * A⁻¹ * U).trace := rfl
      _ = A⁻¹.trace := trace_transpose_mul_mul_of_mem_orthogonalGroup A⁻¹ hU
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 α
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (lam i)⁻¹
  have hinner : ⟪u, v⟫_ℝ = ∑ i, α i / lam i := by
    simp only [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, div_eq_mul_inv,
      mul_comm]
  have hnorm_u : ‖u‖ = √(A⁻¹.trace) := by
    simp [u, EuclideanSpace.norm_eq, hsum_α_sq]
  have hnorm_v : ‖v‖ = √(∑ i, (lam i ^ 2)⁻¹) := by
    simp [v, EuclideanSpace.norm_eq, inv_pow]
  have hcs : ∑ i, α i / lam i ≤ √(A⁻¹.trace) * √(∑ i, (lam i ^ 2)⁻¹) := by
    simpa [hinner, hnorm_u, hnorm_v] using real_inner_le_norm u v
  refine ⟨hcs, ?_⟩
  rw [← hinner, ← hnorm_u, ← hnorm_v, inner_eq_norm_mul_iff_real]
  constructor
  · intro hvec i j
    have hnorm_v_pos : 0 < ‖v‖ := by
      rw [norm_pos_iff]
      intro hv0
      have hi0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨0, by omega⟩) hv0
      exact (inv_pos.mpr (hlam ⟨0, by omega⟩)).ne' (by simpa [v] using hi0)
    have hcoord : ∀ k : Fin n, ‖v‖ * (lam k * α k) = ‖u‖ := fun k ↦ by
      have hk : ‖v‖ * α k = ‖u‖ * (lam k)⁻¹ := by
        simpa [u, v] using congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w k) hvec
      calc
        ‖v‖ * (lam k * α k) = lam k * (‖v‖ * α k) := by ring
        _ = lam k * (‖u‖ * (lam k)⁻¹) := by rw [hk]
        _ = ‖u‖ * (lam k * (lam k)⁻¹) := by ring
        _ = ‖u‖ := by rw [mul_inv_cancel₀ (hlam k).ne', mul_one]
    exact mul_left_cancel₀ hnorm_v_pos.ne' ((hcoord i).trans (hcoord j).symm)
  · intro hconst
    let i₀ : Fin n := ⟨0, by omega⟩
    let c : ℝ := lam i₀ * α i₀
    have hc_pos : 0 < c := mul_pos (hlam i₀) (hα_pos i₀)
    have hu_eq : u = c • v := by
      ext k
      change α k = c * (lam k)⁻¹
      have hk : lam k * α k = c := hconst k i₀
      calc
        α k = α k * (lam k * (lam k)⁻¹) := by rw [mul_inv_cancel₀ (hlam k).ne', mul_one]
        _ = (lam k * α k) * (lam k)⁻¹ := by ring
        _ = c * (lam k)⁻¹ := by rw [hk]
    rw [hu_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, smul_smul, mul_comm ‖v‖ c]

/-- Unified equality criterion for an inscribed `CFC.sqrt A`-orthotope to attain
`maxTotalFacetArea n A` across all dimensions `1 ≤ n`. -/
private lemma totalFacetArea_map_ofOrthotope_eq_max_iff {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hsum4 : ∑ i, lam i ^ 2 = 4) :
    ((CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
      ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
      ).totalFacetArea = maxTotalFacetArea n A ↔
      (∀ i j : Fin n, lam i * √((Uᵀ * A⁻¹ * U) i i) = lam j * √((Uᵀ * A⁻¹ * U) j j)) ∧
      (∏ j, lam j) * √(∑ i, (lam i ^ 2)⁻¹) = (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hcs_le, hcs_iff⟩ := sum_sqrt_diag_div_le_and_eq_iff hn hA hU hlam
  have hphi_le := prod_mul_sqrt_sum_inv_sq_le_four hn hlam hsum4
  have hc_pos : 0 < 2 * √(A.det) := mul_pos (by norm_num) (Real.sqrt_pos.mpr hA.det_pos)
  have htr_pos : 0 < √(A⁻¹.trace) := Real.sqrt_pos.mpr hA.inv.trace_pos
  have hprod_pos : 0 < ∏ j, lam j := Finset.prod_pos fun j _ ↦ hlam j
  rw [totalFacetArea_map_ofOrthotope hn hA hU hlam, maxTotalFacetArea_eq_two_mul hn A]
  let S := ∑ i, √((Uᵀ * A⁻¹ * U) i i) / lam i
  let R := √(∑ i, (lam i ^ 2)⁻¹)
  let P_lam := ∏ j, lam j
  let B_phi := (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2)
  have hstep1 : 2 * √(A.det) * P_lam * S ≤ 2 * √(A.det) * √(A⁻¹.trace) * (P_lam * R) := by
    calc
      2 * √(A.det) * P_lam * S ≤ 2 * √(A.det) * P_lam * (√(A⁻¹.trace) * R) :=
        mul_le_mul_of_nonneg_left hcs_le (mul_pos hc_pos hprod_pos).le
      _ = 2 * √(A.det) * √(A⁻¹.trace) * (P_lam * R) := by ring
  have hstep2 : 2 * √(A.det) * √(A⁻¹.trace) * (P_lam * R) ≤
      2 * √(A.det) * √(A⁻¹.trace) * B_phi :=
    mul_le_mul_of_nonneg_left hphi_le (mul_pos hc_pos htr_pos).le
  rw [← hcs_iff]
  constructor
  · intro heq
    have hmid1 : 2 * √(A.det) * P_lam * S = 2 * √(A.det) * √(A⁻¹.trace) * (P_lam * R) :=
      le_antisymm hstep1 (heq ▸ hstep2)
    have hmid2 : 2 * √(A.det) * √(A⁻¹.trace) * (P_lam * R) =
        2 * √(A.det) * √(A⁻¹.trace) * B_phi :=
      le_antisymm hstep2 (heq ▸ hstep1)
    have h1 : S = √(A⁻¹.trace) * R :=
      mul_left_cancel₀ (mul_pos hc_pos hprod_pos).ne' (by linarith)
    have h2 : P_lam * R = B_phi :=
      mul_left_cancel₀ (mul_pos hc_pos htr_pos).ne' hmid2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    change S = √(A⁻¹.trace) * R at h1
    change P_lam * R = B_phi at h2
    change 2 * √(A.det) * P_lam * S = 2 * √(A.det) * √(A⁻¹.trace) * B_phi
    calc
      2 * √(A.det) * P_lam * S = 2 * √(A.det) * P_lam * (√(A⁻¹.trace) * R) := by rw [h1]
      _ = 2 * √(A.det) * √(A⁻¹.trace) * (P_lam * R) := by ring
      _ = 2 * √(A.det) * √(A⁻¹.trace) * B_phi := by rw [h2]

/-- For `1 ≤ n` and positive-definite `A`, every centred parallelepiped `P` inscribed in
`ellipsoid A` has total facet area at most `maxTotalFacetArea n A`. -/
theorem totalFacetArea_le_maxTotalFacetArea {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {P : CentredParallelepiped n}
    (hP : P.IsInscribed (ellipsoid A)) :
    P.totalFacetArea ≤ maxTotalFacetArea n A := by
  obtain ⟨U, hU, lam, hlam, hsum4, rfl⟩ :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mp hP
  obtain ⟨hcs_le, -⟩ := sum_sqrt_diag_div_le_and_eq_iff hn hA hU hlam
  have hphi_le := prod_mul_sqrt_sum_inv_sq_le_four hn hlam hsum4
  have hprod_pos : 0 < ∏ j, lam j := Finset.prod_pos fun j _ ↦ hlam j
  rw [totalFacetArea_map_ofOrthotope hn hA hU hlam, maxTotalFacetArea_eq_two_mul hn A]
  calc
    2 * √(A.det) * (∏ j, lam j) * ∑ i, √((Uᵀ * A⁻¹ * U) i i) / lam i ≤
        2 * √(A.det) * (∏ j, lam j) * (√(A⁻¹.trace) * √(∑ i, (lam i ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_left hcs_le (by positivity)
    _ = 2 * √(A.det) * √(A⁻¹.trace) * ((∏ j, lam j) * √(∑ i, (lam i ^ 2)⁻¹)) := by ring
    _ ≤ 2 * √(A.det) * √(A⁻¹.trace) * ((2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2)) :=
      mul_le_mul_of_nonneg_left hphi_le (by positivity)

/-- Equilateral spherical normalization: `lam i = 2 / √n` satisfies `∑ i, lam i ^ 2 = 4`. -/
private lemma sum_sq_eq_four_of_eq_two_div_sqrt {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hconst : ∀ i, lam i = 2 / √(n : ℝ)) :
    ∑ i, lam i ^ 2 = 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp_rw [hconst, div_pow, Real.sq_sqrt hn_pos.le]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hn_pos.ne']
  norm_num

/-- Direct evaluation of `(∏ j, lam j) * √(∑ i, (lam i ^ 2)⁻¹)` when `lam i = 2 / √n` for all
`1 ≤ n`. -/
private lemma prod_mul_sqrt_sum_inv_sq_of_eq_two_div_sqrt {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hconst : ∀ i, lam i = 2 / √(n : ℝ)) :
    (∏ j, lam j) * √(∑ i, (lam i ^ 2)⁻¹) = (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((2 - (n : ℝ)) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by
    rw [hconst i]
    exact div_pos (by norm_num) (Real.sqrt_pos.mpr hn_pos)
  have hsum4 := sum_sq_eq_four_of_eq_two_div_sqrt hn hconst
  rcases (by omega : n = 2 ∨ (n = 1 ∨ 3 ≤ n)) with rfl | hn13
  · rw [prod_mul_sqrt_sum_inv_sq_four_fin_two hlam_pos hsum4]
    norm_num
  · exact (prod_mul_sqrt_sum_inv_sq_four_eq_iff hn13 hlam_pos hsum4).mpr hconst

/-- For `1 ≤ n` and positive-definite `A`, the bound `maxTotalFacetArea n A` is attained by a
centred parallelepiped inscribed in `ellipsoid A`. -/
theorem exists_inscribed_totalFacetArea_eq {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ P : CentredParallelepiped n,
      P.IsInscribed (ellipsoid A) ∧ P.totalFacetArea = maxTotalFacetArea n A := by
  obtain ⟨U, hU, hdiag⟩ := exists_mem_orthogonalGroup_diag_eq_const hn hA.inv.isHermitian
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let lam : Fin n → ℝ := fun _ ↦ 2 / √(n : ℝ)
  have hlam : ∀ i, 0 < lam i := fun _ ↦ div_pos (by norm_num) (Real.sqrt_pos.mpr hn_pos)
  have hsum4 : ∑ i, lam i ^ 2 = 4 := sum_sq_eq_four_of_eq_two_div_sqrt hn (fun _ ↦ rfl)
  let P := (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
    ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  have hP : P.IsInscribed (ellipsoid A) :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
      ⟨U, hU, lam, hlam, hsum4, rfl⟩
  refine ⟨P, hP, ?_⟩
  refine (totalFacetArea_map_ofOrthotope_eq_max_iff hn hA hU hlam hsum4).mpr ⟨?_, ?_⟩
  · intro i j
    simp [lam, hdiag i, hdiag j]
  · exact prod_mul_sqrt_sum_inv_sq_of_eq_two_div_sqrt hn (fun _ ↦ rfl)

/-- For `n = 1` or `3 ≤ n` and positive-definite `A`, an inscribed centred parallelepiped `P` in
`ellipsoid A` attains `maxTotalFacetArea n A` if and only if `P` is the image under `CFC.sqrt A`
of an equilateral orthotope with `lam i = 2 / √n` and orthogonal frame `U` equalizing the diagonal
of `Uᵀ * A⁻¹ * U` to `A⁻¹.trace / n`. -/
theorem totalFacetArea_eq_maxTotalFacetArea_iff {n : ℕ} (hn : n = 1 ∨ 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {P : CentredParallelepiped n}
    (hP : P.IsInscribed (ellipsoid A)) :
    P.totalFacetArea = maxTotalFacetArea n A ↔
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
        (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i),
        (∀ i, lam i = 2 / √(n : ℝ)) ∧
        (∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ)) ∧
        P = (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
          ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  constructor
  · intro heq
    obtain ⟨U, hU, lam, hlam, hsum4, rfl⟩ :=
      (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mp hP
    obtain ⟨hpair, hphi⟩ :=
      (totalFacetArea_map_ofOrthotope_eq_max_iff hn1 hA hU hlam hsum4).mp heq
    have hlam_const : ∀ i, lam i = 2 / √(n : ℝ) :=
      (prod_mul_sqrt_sum_inv_sq_four_eq_iff hn hlam hsum4).mp hphi
    have hUA_pos : (Uᵀ * A⁻¹ * U).PosDef :=
      posDef_transpose_mul_mul_of_mem_orthogonalGroup hA.inv hU
    have hdiag_const : ∀ i j : Fin n, (Uᵀ * A⁻¹ * U) i i = (Uᵀ * A⁻¹ * U) j j := by
      intro i j
      have hlam_ne : (2 / √(n : ℝ)) ≠ 0 :=
        (div_pos (by norm_num) (Real.sqrt_pos.mpr hn_pos)).ne'
      have hsqrt_eq : √((Uᵀ * A⁻¹ * U) i i) = √((Uᵀ * A⁻¹ * U) j j) := by
        have hij := hpair i j
        rw [hlam_const i, hlam_const j] at hij
        exact mul_left_cancel₀ hlam_ne hij
      have hsq := congrArg (fun t ↦ t ^ 2) hsqrt_eq
      simpa only [Real.sq_sqrt hUA_pos.diag_pos.le] using hsq
    have hdiag_eq : ∀ i, (Uᵀ * A⁻¹ * U) i i = A⁻¹.trace / (n : ℝ) := by
      intro i
      have htr : A⁻¹.trace = (n : ℝ) * (Uᵀ * A⁻¹ * U) i i := by
        calc
          A⁻¹.trace = (Uᵀ * A⁻¹ * U).trace :=
            (trace_transpose_mul_mul_of_mem_orthogonalGroup A⁻¹ hU).symm
          _ = ∑ j, (Uᵀ * A⁻¹ * U) j j := rfl
          _ = ∑ _j : Fin n, (Uᵀ * A⁻¹ * U) i i :=
            Finset.sum_congr rfl fun j _ ↦ hdiag_const j i
          _ = (n : ℝ) * (Uᵀ * A⁻¹ * U) i i := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [htr, mul_div_cancel_left₀ _ hn_pos.ne']
    exact ⟨U, hU, lam, hlam, hlam_const, hdiag_eq, rfl⟩
  · rintro ⟨U, hU, lam, hlam, hlam_const, hdiag_eq, rfl⟩
    have hsum4 : ∑ i, lam i ^ 2 = 4 := sum_sq_eq_four_of_eq_two_div_sqrt hn1 hlam_const
    refine (totalFacetArea_map_ofOrthotope_eq_max_iff hn1 hA hU hlam hsum4).mpr ⟨?_, ?_⟩
    · intro i j
      rw [hlam_const i, hlam_const j, hdiag_eq i, hdiag_eq j]
    · exact prod_mul_sqrt_sum_inv_sq_of_eq_two_div_sqrt hn1 hlam_const

/-- In dimension `2`, for positive-definite `A`, an inscribed centred parallelepiped `P` in
`ellipsoid A` attains `maxTotalFacetArea 2 A` if and only if `P` is the image under `CFC.sqrt A`
of a spherical orthotope (`∑ i, lam i ^ 2 = 4`) satisfying
`lam 0 * √((Uᵀ * A⁻¹ * U) 0 0) = lam 1 * √((Uᵀ * A⁻¹ * U) 1 1)`. -/
theorem totalFacetArea_eq_maxTotalFacetArea_iff_fin_two
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) {P : CentredParallelepiped 2}
    (hP : P.IsInscribed (ellipsoid A)) :
    P.totalFacetArea = maxTotalFacetArea 2 A ↔
      ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
        (lam : Fin 2 → ℝ) (hlam : ∀ i, 0 < lam i),
        (∑ i, lam i ^ 2 = 4) ∧
        lam 0 * √((Uᵀ * A⁻¹ * U) 0 0) = lam 1 * √((Uᵀ * A⁻¹ * U) 1 1) ∧
        P = (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
          ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv := by
  constructor
  · intro heq
    obtain ⟨U, hU, lam, hlam, hsum4, rfl⟩ :=
      (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mp hP
    obtain ⟨hpair, -⟩ :=
      (totalFacetArea_map_ofOrthotope_eq_max_iff (by omega) hA hU hlam hsum4).mp heq
    exact ⟨U, hU, lam, hlam, hsum4, hpair 0 1, rfl⟩
  · rintro ⟨U, hU, lam, hlam, hsum4, h01, rfl⟩
    refine (totalFacetArea_map_ofOrthotope_eq_max_iff (by omega) hA hU hlam hsum4).mpr ⟨?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [h01]
    · rw [prod_mul_sqrt_sum_inv_sq_four_fin_two hlam hsum4]
      norm_num

/-- In dimension `2`, the `n ≥ 3` equality characterization does not hold even up to underlying
set equality: for `A = Matrix.diagonal ![1, 4]`, there exists an inscribed centred parallelepiped
`P` attaining `maxTotalFacetArea 2 A` whose underlying set differs from the image under
`CFC.sqrt A` of every equilateral orthotope (`lam i = 2 / √2`). -/
theorem exists_fin_two_inscribed_totalFacetArea_eq_max_toSet_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (P : CentredParallelepiped 2),
      P.IsInscribed (ellipsoid A) ∧
      P.totalFacetArea = maxTotalFacetArea 2 A ∧
      ∀ (U : Matrix (Fin 2) (Fin 2) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
        (lam : Fin 2 → ℝ) (hlam : ∀ i, 0 < lam i),
        (∀ i, lam i = 2 / √(2 : ℝ)) →
        P.toSet ≠ ((CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
          ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv).toSet := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hU0 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    Submonoid.one_mem _
  let lam₀ : Fin 2 → ℝ := ![2 / √5, 4 / √5]
  have hlam₀ : ∀ i, 0 < lam₀ i := fun i ↦ by
    fin_cases i <;> exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hsum4 : ∑ i, lam₀ i ^ 2 = 4 := by
    rw [Fin.sum_univ_two]
    simp only [lam₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  let T := ((CFC.sqrt A).toEuclideanCLE (posDef_cfcSqrt hA).det_pos.ne').toLinearEquiv
  let Q₀ := CentredParallelepiped.ofOrthotope 1 hU0 lam₀ hlam₀
  let P := Q₀.mapLinearEquiv T
  have hP : P.IsInscribed (ellipsoid A) :=
    (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA P).mpr
      ⟨1, hU0, lam₀, hlam₀, hsum4, rfl⟩
  have hAinv : A⁻¹ = Matrix.diagonal ![1, 1 / 4] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hmax : P.totalFacetArea = maxTotalFacetArea 2 A := by
    refine (totalFacetArea_eq_maxTotalFacetArea_iff_fin_two hA hP).mpr
      ⟨1, hU0, lam₀, hlam₀, hsum4, ?_, rfl⟩
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hAinv,
      Matrix.diagonal_apply_eq, lam₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsqrt_quarter : √((1 : ℝ) / 4) = 1 / 2 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_one, hsqrt_quarter]
    ring
  refine ⟨A, hA, P, hP, hmax, fun U hU lam hlam hlam_const hset_eq ↦ ?_⟩
  rw [CentredParallelepiped.mapLinearEquiv_toSet,
    CentredParallelepiped.mapLinearEquiv_toSet] at hset_eq
  have hQ_set : Q₀.toSet = (CentredParallelepiped.ofOrthotope U hU lam hlam).toSet :=
    (Set.image_injective.mpr T.injective) hset_eq
  obtain ⟨σ, ε, hQ_eq⟩ := CentredParallelepiped.toSet_eq_iff.mp hQ_set
  have hedge0 := congrArg (fun R : CentredParallelepiped 2 ↦ ‖R.edgeVec 0‖ ^ 2) hQ_eq
  have hlhs : ‖Q₀.edgeVec 0‖ ^ 2 = 4 / 5 := by
    rw [CentredParallelepiped.ofOrthotope_edgeVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← real_inner_self_eq_norm_sq, inner_orthCol_eq, Matrix.transpose_one, Matrix.one_mul,
      Matrix.one_apply_eq, mul_one]
    simp only [lam₀, Matrix.cons_val_zero, div_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hrhs : ‖(((CentredParallelepiped.ofOrthotope U hU lam hlam).reindex σ).flipSigns
      ε).edgeVec 0‖ ^ 2 = 2 := by
    rw [CentredParallelepiped.flipSigns_edgeVec, CentredParallelepiped.reindex_edgeVec,
      CentredParallelepiped.ofOrthotope_edgeVec, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      inner_orthCol_eq, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hU, Matrix.one_apply_eq,
      mul_one]
    have hsign : (if ε 0 then (1 : ℝ) else -1) ^ 2 = 1 := by cases ε 0 <;> norm_num
    rw [hsign, one_mul, hlam_const (σ 0), div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

/-- For the unit sphere (`A = 1`) in any dimension `1 ≤ n` (including `n = 2`), an inscribed
centred parallelepiped `P` attains `maxTotalFacetArea n 1` if and only if `P` is a hypercube,
namely an orthotope with `lam i = 2 / √n` for all `i`. -/
theorem totalFacetArea_eq_maxTotalFacetArea_iff_one {n : ℕ} (hn : 1 ≤ n)
    {P : CentredParallelepiped n}
    (hP : P.IsInscribed (ellipsoid (1 : Matrix (Fin n) (Fin n) ℝ))) :
    P.totalFacetArea = maxTotalFacetArea n 1 ↔
      ∃ (U : Matrix (Fin n) (Fin n) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
        (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i),
        (∀ i, lam i = 2 / √(n : ℝ)) ∧
        P = CentredParallelepiped.ofOrthotope U hU lam hlam := by
  have hA1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  have hT1 : ((CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanCLE
      (posDef_cfcSqrt hA1).det_pos.ne').toLinearEquiv =
      LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
    ext x i
    simp [Matrix.toEuclideanCLE_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  constructor
  · intro heq
    obtain ⟨U, hU, lam, hlam, hsum4, hP_eq⟩ :=
      (CentredParallelepiped.isInscribed_ellipsoid_iff_exists_ofOrthotope hA1 P).mp hP
    subst hP_eq
    obtain ⟨hpair, -⟩ :=
      (totalFacetArea_map_ofOrthotope_eq_max_iff hn hA1 hU hlam hsum4).mp heq
    have hdiag1 : ∀ i : Fin n, √((Uᵀ * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * U) i i) = 1 := by
      intro i
      rw [inv_one, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU,
        Matrix.one_apply_eq, Real.sqrt_one]
    have hlam_eq : ∀ i j : Fin n, lam i = lam j := by
      intro i j
      have hij := hpair i j
      rwa [hdiag1 i, hdiag1 j, mul_one, mul_one] at hij
    have hlam_const : ∀ i, lam i = 2 / √(n : ℝ) := by
      intro i
      have hsq_sum : (n : ℝ) * lam i ^ 2 = 4 := by
        calc
          (n : ℝ) * lam i ^ 2 = ∑ _j : Fin n, lam i ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ∑ j : Fin n, lam j ^ 2 := Finset.sum_congr rfl fun j _ ↦ by rw [hlam_eq i j]
          _ = 4 := hsum4
      have hsq : lam i ^ 2 = (2 / √(n : ℝ)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        exact (eq_div_iff hn_pos.ne').mpr (by linarith)
      exact (sq_eq_sq₀ (hlam i).le (div_nonneg (by norm_num) hsqrt_pos.le)).mp hsq
    refine ⟨U, hU, lam, hlam, hlam_const, ?_⟩
    rw [hT1, CentredParallelepiped.mapLinearEquiv_refl]
  · rintro ⟨U, hU, lam, hlam, hlam_const, rfl⟩
    have hsum4 : ∑ i, lam i ^ 2 = 4 := sum_sq_eq_four_of_eq_two_div_sqrt hn hlam_const
    have hmap : CentredParallelepiped.ofOrthotope U hU lam hlam =
        (CentredParallelepiped.ofOrthotope U hU lam hlam).mapLinearEquiv
          ((CFC.sqrt (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanCLE
            (posDef_cfcSqrt hA1).det_pos.ne').toLinearEquiv := by
      rw [hT1, CentredParallelepiped.mapLinearEquiv_refl]
    rw [hmap]
    refine (totalFacetArea_map_ofOrthotope_eq_max_iff hn hA1 hU hlam hsum4).mpr ⟨?_, ?_⟩
    · intro i j
      rw [inv_one, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU,
        Matrix.one_apply_eq, Matrix.one_apply_eq, hlam_const i, hlam_const j]
    · exact prod_mul_sqrt_sum_inv_sq_of_eq_two_div_sqrt hn hlam_const

end GlobalMax

end Papers.arxiv_2510_16488
