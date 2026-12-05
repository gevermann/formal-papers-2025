module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_12531.AlmostAbelian
public import Papers.arxiv_2511_12531.AlmostAbelianClassification
public import Papers.arxiv_2511_12531.CocompleteCohomology

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Low-Dimensional Almost Abelian Cocomplete Lie Algebras (`arXiv:2511.12531`, §4.3 & Table 2)

This module formalizes the explicit low-dimensional classifications in Section 4.3 and the
solvable entries of Table 2 of `arXiv:2511.12531`:

1. **Dimension 3 (`C31`, `C32`, `R33`)**: cocompleteness criteria over `ℂ` and `ℝ`, parameter
   equivalences (`equiv_c31_iff`, `equiv_r33_iff`), and pairwise non-isomorphisms
   (`isEmpty_c31_lieEquiv_c32`, `isEmpty_r33_lieEquiv_c31`, `isEmpty_r33_lieEquiv_c32`).
2. **Dimension 4 (`C41`, `C42`, `R43`, `C44`)**: cocompleteness criteria over `ℂ` and `ℝ`, the
   exact 6-element parameter orbit `c41_equiv_iff_orbit`, parameter rigidity `equiv_c42_iff`,
   and the reflection symmetry `r43_equiv_neg` / `equiv_r43_iff`.
3. **Solvable Table 2 Lie algebras (`S3_1`–`S3_3`, `S4_2`–`S4_5`, `S4_8`–`S4_10`)**: realization
   with exact Table 2 bracket signs (`-Op`), cocompleteness characterizations over `ℂ` and `ℝ`,
   and explicit Lie algebra isomorphisms to Table 3 families.

## Main declarations

* `Papers.arxiv_2511_12531.c31Op`, `Papers.arxiv_2511_12531.C31`,
  `Papers.arxiv_2511_12531.c32Op`, `Papers.arxiv_2511_12531.C32`,
  `Papers.arxiv_2511_12531.r33Op`, `Papers.arxiv_2511_12531.R33`
* `Papers.arxiv_2511_12531.c41Op`, `Papers.arxiv_2511_12531.C41`,
  `Papers.arxiv_2511_12531.c42Op`, `Papers.arxiv_2511_12531.C42`,
  `Papers.arxiv_2511_12531.r43Op`, `Papers.arxiv_2511_12531.R43`,
  `Papers.arxiv_2511_12531.c44Op`, `Papers.arxiv_2511_12531.C44`
* `Papers.arxiv_2511_12531.S3_1`, `Papers.arxiv_2511_12531.S3_2`,
  `Papers.arxiv_2511_12531.S3_3`, `Papers.arxiv_2511_12531.S4_2`,
  `Papers.arxiv_2511_12531.S4_3`, `Papers.arxiv_2511_12531.s44Op`,
  `Papers.arxiv_2511_12531.S4_4`, `Papers.arxiv_2511_12531.S4_5`,
  `Papers.arxiv_2511_12531.s48Op`, `Papers.arxiv_2511_12531.S4_8`,
  `Papers.arxiv_2511_12531.s49Op`, `Papers.arxiv_2511_12531.S4_9`,
  `Papers.arxiv_2511_12531.s410Op`, `Papers.arxiv_2511_12531.S4_10`

## Source correspondence

* `ArXiv_Version.tex`: Example 4.18, Table 3 (`tab-aaCLA`), and solvable entries of Table 2
  (`tab-cocompleteLA`, lines 843–855).

## Formalization Notes

* Table 3 (`ArXiv_Version.tex:1113–1114`) lists the fifth parameter pair in the equivalence orbit
  of `C_{4.1}^{\lambda\mu}` as `(1/\mu, \mu/\lambda)` instead of `(1/\mu, \lambda/\mu)`
  (`c41_equiv_inv_right_div` and `not_equiv_c41_paper_typo_witness`).
* Table 3 (`ArXiv_Version.tex:1116`) omits the equivalence `(\lambda, \mu) \equiv (-\lambda,
  -\mu)` for `\rc_{4.3}^{\lambda\mu}` (`r43_equiv_neg` and `equiv_r43_iff`).
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra Module
open scoped TensorProduct

section GenericHelpers

private lemma isUnit_iff_not_hasEigenvalue_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    IsUnit f ↔ ¬ f.HasEigenvalue 0 := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, Module.End.hasEigenvalue_iff]
  have h0 : f.eigenspace 0 = LinearMap.ker f := by ext v; simp
  rw [h0, not_not]

private def perm2Equiv {K : Type*} [CommRing K] : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private def perm3Equiv {K : Type*} [CommRing K] (p q : Fin 3 → Fin 3)
    (hpq : ∀ i, p (q i) = i := by intro i; fin_cases i <;> rfl)
    (hqp : ∀ i, q (p i) = i := by intro i; fin_cases i <;> rfl) :
    (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v i := v (p i)
  invFun v i := v (q i)
  left_inv v := funext fun i ↦ congrArg v (hpq i)
  right_inv v := funext fun i ↦ congrArg v (hqp i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma exists_fin_three {P : Fin 3 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
    fun h ↦ by rcases h with h | h | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]⟩

private lemma toMatrix_pi_basisFun {K : Type*} [CommRing K] {n : ℕ}
    (f : Module.End K (Fin n → K)) (i j : Fin n) :
    LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) f i j =
      f (Pi.single j 1) i := by
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]

private lemma charpoly_upperTri {K : Type*} [Field K] {n : ℕ}
    (f : Module.End K (Fin n → K))
    (hup : ∀ i j : Fin n, j < i → f (Pi.single j 1) i = 0) :
    f.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (f (Pi.single i 1) i)) := by
  have hM : (LinearMap.toMatrix (Pi.basisFun K (Fin n))
      (Pi.basisFun K (Fin n)) f).IsUpperTriangular := by
    intro i j hij
    rw [toMatrix_pi_basisFun]
    exact hup i j hij
  rw [← LinearMap.charpoly_toMatrix (Pi.basisFun K (Fin n)) (f := f),
    Matrix.charpoly_of_isUpperTriangular _ hM]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toMatrix_pi_basisFun]

private lemma hasEigenvalue_upperTri_iff {K : Type*} [Field K] {n : ℕ}
    (f : Module.End K (Fin n → K))
    (hup : ∀ i j : Fin n, j < i → f (Pi.single j 1) i = 0) (μ : K) :
    f.HasEigenvalue μ ↔ ∃ i : Fin n, μ = f (Pi.single i 1) i := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_upperTri f hup,
    Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private lemma hasEigenvalue_fin_iff_det {K : Type*} [Field K] {n : ℕ}
    (f : Module.End K (Fin n → K)) (μ : K) :
    f.HasEigenvalue μ ↔
      (Matrix.scalar (Fin n) μ -
        LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) f).det = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
    ← LinearMap.charpoly_toMatrix (Pi.basisFun K (Fin n)) (f := f), Polynomial.IsRoot,
    Matrix.eval_charpoly]

private lemma hasEigenvalue_baseChange_complex_iff {n : ℕ}
    (D : Module.End ℝ (Fin n → ℝ)) (Dℂ : Module.End ℂ (Fin n → ℂ))
    (hcompat : ∀ i j : Fin n, Dℂ (Pi.single i 1) j = ((D (Pi.single i 1) j : ℝ) : ℂ))
    (μ : ℂ) :
    Module.End.HasEigenvalue (D.baseChange ℂ) μ ↔ Dℂ.HasEigenvalue μ := by
  let b := Pi.basisFun ℝ (Fin n)
  let bC := b.baseChange ℂ
  let e : (ℂ ⊗[ℝ] (Fin n → ℝ)) ≃ₗ[ℂ] (Fin n → ℂ) := bC.equivFun
  have he_symm (j : Fin n) : e.symm (Pi.single j 1) = (1 : ℂ) ⊗ₜ[ℝ] (Pi.single j 1) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    simp [e, bC, b, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      Pi.basisFun_repr, Pi.single_apply, eq_comm]
  have hconj : e.conj (D.baseChange ℂ) = Dℂ := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro j
    rw [Pi.basisFun_apply]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      he_symm, LinearMap.baseChange_tmul]
    ext i
    simp only [e, Module.Basis.equivFun_apply, bC, Module.Basis.baseChange_repr_tmul,
      b, Pi.basisFun_repr, Complex.real_smul, mul_one]
    exact (hcompat j i).symm
  rw [← hconj, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearEquiv.charpoly_conj]

private lemma isCocomplete_real_of_complex_iff {n : ℕ}
    (D : Module.End ℝ (Fin n → ℝ)) (Dℂ : Module.End ℂ (Fin n → ℂ))
    (hunit : IsUnit D ↔ IsUnit Dℂ)
    (hcompat : ∀ i j : Fin n, Dℂ (Pi.single i 1) j = ((D (Pi.single i 1) j : ℝ) : ℂ)) :
    IsCocomplete ℝ (almostAbelianLie D) ↔ IsCocomplete ℂ (almostAbelianLie Dℂ) := by
  rw [isCocomplete_almostAbelianLie_iff_real, isCocomplete_almostAbelianLie_iff_complex, hunit]
  simp_rw [hasEigenvalue_baseChange_complex_iff D Dℂ hcompat]

private def rot2Op {K : Type*} [CommRing K] (b : K) : Module.End K (Fin 2 → K) where
  toFun v := ![b * v 0 + v 1, -v 0 + b * v 1]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

private lemma rot2Op_det_eq {K : Type*} [CommRing K] (b μ : K) :
    (Matrix.scalar (Fin 2) μ -
      LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) (rot2Op b)).det =
      (μ - b) ^ 2 + 1 := by
  rw [Matrix.det_fin_two]
  simp [Matrix.scalar_apply, rot2Op]
  ring

private lemma hasEigenvalue_rot2Op_complex (b : ℝ) (μ : ℂ) :
    (rot2Op (b : ℂ)).HasEigenvalue μ ↔ μ = (b : ℂ) + Complex.I ∨ μ = (b : ℂ) - Complex.I := by
  rw [hasEigenvalue_fin_iff_det, rot2Op_det_eq]
  have hfac : (μ - (b : ℂ)) ^ 2 + 1 =
      (μ - ((b : ℂ) + Complex.I)) * (μ - ((b : ℂ) - Complex.I)) := by
    calc (μ - (b : ℂ)) ^ 2 + 1
        = (μ - (b : ℂ)) ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma multiset_pair_eq_cases {α : Type*} {x y u v : α}
    (h : ({x, y} : Multiset α) = {u, v}) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hx : x ∈ ({u, v} : Multiset α) := by rw [← h]; simp
  rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact Or.inl ⟨rfl, by simpa using (Multiset.cons_inj_right x).mp h⟩
  · rw [Multiset.pair_comm u x] at h
    exact Or.inr ⟨rfl, by simpa using (Multiset.cons_inj_right x).mp h⟩

end GenericHelpers

section Dim3Classification

/-- Linear endomorphism defining `C31 a`: `![v 0, a * v 1]`. -/
def c31Op {K : Type*} [CommRing K] (a : K) : Module.End K (Fin 2 → K) where
  toFun v := ![v 0, a * v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

/-- Definitional expansion of `c31Op`. -/
theorem c31Op_def {K : Type*} [CommRing K] (a : K) :
    ⇑(c31Op a) = fun v ↦ ![v 0, a * v 1] := by
  rfl

/-- Coordinate evaluation of `c31Op`. -/
@[simp]
theorem c31Op_apply {K : Type*} [CommRing K] (a : K) (v : Fin 2 → K) :
    c31Op a v = ![v 0, a * v 1] := by
  rfl

/-- The 3-dimensional almost abelian Lie algebra family `C31 a`. -/
abbrev C31 {K : Type*} [CommRing K] (a : K) : Type _ :=
  almostAbelianLie (c31Op a)

/-- Linear endomorphism defining `C32 K`: `![v 0 + v 1, v 1]`. -/
def c32Op (K : Type*) [CommRing K] : Module.End K (Fin 2 → K) where
  toFun v := ![v 0 + v 1, v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_add]

/-- Definitional expansion of `c32Op`. -/
theorem c32Op_def (K : Type*) [CommRing K] :
    ⇑(c32Op K) = fun v ↦ ![v 0 + v 1, v 1] := by
  rfl

/-- Coordinate evaluation of `c32Op`. -/
@[simp]
theorem c32Op_apply (K : Type*) [CommRing K] (v : Fin 2 → K) :
    c32Op K v = ![v 0 + v 1, v 1] := by
  rfl

/-- The 3-dimensional almost abelian Lie algebra `C32 K`. -/
abbrev C32 (K : Type*) [CommRing K] : Type _ :=
  almostAbelianLie (c32Op K)

/-- Linear endomorphism defining `R33 a`: `![a * v 0 + v 1, -v 0 + a * v 1]`. -/
def r33Op (a : ℝ) : Module.End ℝ (Fin 2 → ℝ) :=
  rot2Op a

/-- Definitional expansion of `r33Op`. -/
theorem r33Op_def (a : ℝ) :
    ⇑(r33Op a) = fun v ↦ ![a * v 0 + v 1, -v 0 + a * v 1] := by
  rfl

/-- Coordinate evaluation of `r33Op`. -/
@[simp]
theorem r33Op_apply (a : ℝ) (v : Fin 2 → ℝ) :
    r33Op a v = ![a * v 0 + v 1, -v 0 + a * v 1] := by
  rfl

/-- The real 3-dimensional almost abelian Lie algebra family `R33 a`. -/
abbrev R33 (a : ℝ) : Type _ :=
  almostAbelianLie (r33Op a)

private lemma hasEigenvalue_c31Op_iff {K : Type*} [Field K] (a μ : K) :
    (c31Op a).HasEigenvalue μ ↔ μ = 1 ∨ μ = a := by
  rw [hasEigenvalue_upperTri_iff _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all),
    Fin.exists_fin_two]
  simp

private lemma isUnit_c31Op_iff {K : Type*} [Field K] (a : K) : IsUnit (c31Op a) ↔ a ≠ 0 := by
  rw [isUnit_iff_not_hasEigenvalue_zero, hasEigenvalue_c31Op_iff]
  simp [eq_comm]

/-- Over `ℂ`, `C31 a` is cocomplete if and only if `a ≠ 0` and `a ≠ -1`. -/
theorem isCocomplete_c31_iff_complex (a : ℂ) : IsCocomplete ℂ (C31 a) ↔ a ≠ 0 ∧ a ≠ -1 := by
  rw [isCocomplete_almostAbelianLie_iff_complex, isUnit_c31Op_iff]
  simp only [hasEigenvalue_c31Op_iff]
  refine ⟨fun ⟨ha, hno⟩ ↦ ⟨ha, fun h ↦ hno 1 a (Or.inl rfl) (Or.inr rfl) (by rw [h]; norm_num)⟩,
    fun ⟨ha, hna⟩ ↦ ⟨ha, fun μ ν hμ hν hsum ↦ ?_⟩⟩
  rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl
  · norm_num at hsum
  · exact hna (eq_neg_of_add_eq_zero_right hsum)
  · exact hna (eq_neg_of_add_eq_zero_left hsum)
  · exact ha (by linear_combination (1 / 2 : ℂ) * hsum)

/-- Over `ℝ`, `C31 a` is cocomplete if and only if `a ≠ 0` and `a ≠ -1`. -/
theorem isCocomplete_c31_iff_real (a : ℝ) : IsCocomplete ℝ (C31 a) ↔ a ≠ 0 ∧ a ≠ -1 := by
  rw [isCocomplete_real_of_complex_iff (c31Op a) (c31Op (a : ℂ))
      (by simp [isUnit_c31Op_iff]) (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp),
    isCocomplete_c31_iff_complex]
  exact_mod_cast Iff.rfl

private lemma hasEigenvalue_c32Op_iff {K : Type*} [Field K] (μ : K) :
    (c32Op K).HasEigenvalue μ ↔ μ = 1 := by
  rw [hasEigenvalue_upperTri_iff _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all),
    Fin.exists_fin_two]
  simp

private lemma isUnit_c32Op {K : Type*} [Field K] : IsUnit (c32Op K) := by
  rw [isUnit_iff_not_hasEigenvalue_zero, hasEigenvalue_c32Op_iff]
  exact zero_ne_one

/-- Over `ℂ`, `C32 ℂ` is cocomplete. -/
theorem isCocomplete_c32_complex : IsCocomplete ℂ (C32 ℂ) := by
  rw [isCocomplete_almostAbelianLie_iff_complex]
  refine ⟨isUnit_c32Op, fun μ ν hμ hν ↦ ?_⟩
  rw [(hasEigenvalue_c32Op_iff μ).mp hμ, (hasEigenvalue_c32Op_iff ν).mp hν]
  norm_num

/-- Over `ℝ`, `C32 ℝ` is cocomplete. -/
theorem isCocomplete_c32_real : IsCocomplete ℝ (C32 ℝ) :=
  (isCocomplete_real_of_complex_iff (c32Op ℝ) (c32Op ℂ)
    ⟨fun _ ↦ isUnit_c32Op, fun _ ↦ isUnit_c32Op⟩
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).mpr isCocomplete_c32_complex

private lemma r33Op_no_eigenvalue (a μ : ℝ) : ¬ (r33Op a).HasEigenvalue μ := by
  rw [r33Op, hasEigenvalue_fin_iff_det, rot2Op_det_eq]
  nlinarith

private lemma isUnit_r33Op (a : ℝ) : IsUnit (r33Op a) := by
  rw [isUnit_iff_not_hasEigenvalue_zero]
  exact r33Op_no_eigenvalue a 0

/-- `R33 a` is cocomplete over `ℝ` if and only if `a ≠ 0`. -/
theorem isCocomplete_r33_iff (a : ℝ) : IsCocomplete ℝ (R33 a) ↔ a ≠ 0 := by
  rw [isCocomplete_almostAbelianLie_iff_real]
  have heig (z : ℂ) :
      Module.End.HasEigenvalue ((r33Op a).baseChange ℂ) z ↔ (rot2Op (a : ℂ)).HasEigenvalue z :=
    hasEigenvalue_baseChange_complex_iff (r33Op a) (rot2Op (a : ℂ))
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [rot2Op]) z
  simp_rw [heig, hasEigenvalue_rot2Op_complex]
  refine ⟨fun ⟨_, hno⟩ ha0 ↦
      hno ((a : ℂ) + Complex.I) ((a : ℂ) - Complex.I) (Or.inl rfl) (Or.inr rfl)
        (by rw [ha0]; simp),
    fun ha0 ↦ ⟨isUnit_r33Op a, fun μ ν hμ hν hsum ↦ ?_⟩⟩
  rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl
  · have him := congrArg Complex.im hsum; simp at him
  · have hre := congrArg Complex.re hsum; simp at hre; apply ha0; linarith
  · have hre := congrArg Complex.re hsum; simp at hre; apply ha0; linarith
  · have him := congrArg Complex.im hsum; simp at him

private lemma c31Op_ne_zero {K : Type*} [Field K] (a : K) : c31Op a ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun (LinearMap.congr_fun h0 ![1, 0]) 0)

private lemma c32Op_ne_zero {K : Type*} [Field K] : c32Op K ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun (LinearMap.congr_fun h0 ![1, 0]) 0)

private lemma r33Op_ne_zero (a : ℝ) : r33Op a ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun (LinearMap.congr_fun h0 ![1, 0]) 1)

/-- Explicit Lie algebra isomorphism `C31 a ≃ₗ⁅K⁆ C31 a⁻¹` for `a ≠ 0`. -/
def c31_equiv_inv {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : C31 a ≃ₗ⁅K⁆ C31 a⁻¹ :=
  almostAbelianLie_equiv_of_propSimilar (Units.mk0 a ha) perm2Equiv
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm2Equiv, mul_inv_cancel_left₀ ha])

private lemma charpoly_c31Op_scaled {K : Type*} [Field K] (α b : K) :
    (α • c31Op b).charpoly =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (α * b)) := by
  rw [charpoly_upperTri _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all),
    Fin.prod_univ_two]
  simp

/-- Classification of isomorphisms within `C31`: `C31 a ≃ₗ⁅K⁆ C31 b` if and only if
`b = a` or `a ≠ 0 ∧ b = a⁻¹`. -/
theorem equiv_c31_iff {K : Type*} [Field K] (a b : K) :
    Nonempty (C31 a ≃ₗ⁅K⁆ C31 b) ↔ b = a ∨ (a ≠ 0 ∧ b = a⁻¹) := by
  constructor
  · intro h
    have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
      (c31Op_ne_zero a) (c31Op_ne_zero b)).mp h
    rw [propSimilar_def] at hps
    rcases hps with ⟨α, Φ, hsim⟩
    have hcp := propSimilar_charpoly hsim
    rw [charpoly_c31Op_scaled,
      show c31Op a = (1 : K) • c31Op a from (one_smul K _).symm,
      charpoly_c31Op_scaled, one_mul] at hcp
    have hroots := congrArg Polynomial.roots hcp
    have hlhs :
        ((Polynomial.X - Polynomial.C α.1) * (Polynomial.X - Polynomial.C (α.1 * b))).roots =
          ({α.1, α.1 * b} : Multiset K) := by
      simpa using Polynomial.roots_multiset_prod_X_sub_C ({α.1, α.1 * b} : Multiset K)
    have hrhs :
        ((Polynomial.X - Polynomial.C (1 : K)) * (Polynomial.X - Polynomial.C a)).roots =
          ({1, a} : Multiset K) := by
      simpa using Polynomial.roots_multiset_prod_X_sub_C ({1, a} : Multiset K)
    rw [hlhs, hrhs] at hroots
    rcases multiset_pair_eq_cases hroots with ⟨h1, hb⟩ | ⟨ha, hb⟩
    · rw [h1, one_mul] at hb; exact Or.inl hb
    · have ha0 : a ≠ 0 := ha ▸ α.ne_zero
      rw [ha] at hb
      exact Or.inr ⟨ha0, by rw [← inv_mul_cancel_left₀ ha0 b, hb, mul_one]⟩
  · rintro (rfl | ⟨ha, rfl⟩)
    · exact ⟨LieEquiv.refl⟩
    · exact ⟨c31_equiv_inv ha⟩

/-- Explicit Lie algebra isomorphism `R33 a ≃ₗ⁅ℝ⁆ R33 (-a)`. -/
noncomputable def r33_equiv_neg (a : ℝ) : R33 a ≃ₗ⁅ℝ⁆ R33 (-a) :=
  almostAbelianLie_equiv_of_propSimilar (-1 : ℝˣ) perm2Equiv
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm2Equiv])

/-- Classification of isomorphisms within `R33`: `R33 a ≃ₗ⁅ℝ⁆ R33 b` if and only if
`b = a` or `b = -a`. -/
theorem equiv_r33_iff (a b : ℝ) : Nonempty (R33 a ≃ₗ⁅ℝ⁆ R33 b) ↔ b = a ∨ b = -a := by
  constructor
  · intro h
    have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
      (r33Op_ne_zero a) (r33Op_ne_zero b)).mp h
    rw [propSimilar_def] at hps
    rcases hps with ⟨α, Φ, hsim⟩
    have hspec := propSimilar_eigenvalue_scaling (L := ℂ) hsim
    have heig (x : ℝ) (z : ℂ) :
        Module.End.HasEigenvalue ((r33Op x).baseChange ℂ) z ↔ (rot2Op (x : ℂ)).HasEigenvalue z :=
      hasEigenvalue_baseChange_complex_iff (r33Op x) (rot2Op (x : ℂ))
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [rot2Op]) z
    have hplus : Module.End.HasEigenvalue ((r33Op b).baseChange ℂ) ((b : ℂ) + Complex.I) :=
      (heig b _).mpr ((hasEigenvalue_rot2Op_complex b _).mpr (Or.inl rfl))
    have hscaled :
        Module.End.HasEigenvalue ((r33Op a).baseChange ℂ) (α.1 * ((b : ℂ) + Complex.I)) :=
      (hspec _).mpr (by
        simpa [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr α.ne_zero)] using hplus)
    rw [heig, hasEigenvalue_rot2Op_complex] at hscaled
    rcases hscaled with heq | heq
    · have him : α.1 = 1 := by simpa using congrArg Complex.im heq
      have hre : α.1 * b = a := by simpa using congrArg Complex.re heq
      rw [him, one_mul] at hre
      exact Or.inl hre
    · have him : α.1 = -1 := by simpa using congrArg Complex.im heq
      have hre : α.1 * b = a := by simpa using congrArg Complex.re heq
      rw [him] at hre
      exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact ⟨LieEquiv.refl⟩
    · exact ⟨r33_equiv_neg a⟩

/-- No `C31 a` is isomorphic to `C32 K` over any field `K`. -/
theorem isEmpty_c31_lieEquiv_c32 {K : Type*} [Field K] (a : K) : IsEmpty (C31 a ≃ₗ⁅K⁆ C32 K) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
    (c31Op_ne_zero a) c32Op_ne_zero).mp ⟨ψ⟩
  rw [propSimilar_def] at hps
  rcases hps with ⟨α, Φ, hsim⟩
  have h1 := propSimilar_genEigenspace_finrank_eq hsim 1 1
  have h2 := propSimilar_genEigenspace_finrank_eq hsim 1 2
  have hc31_eq : (c31Op a).genEigenspace α.1 2 = (c31Op a).genEigenspace α.1 1 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
      show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl,
      Module.End.genEigenspace_nat, Module.End.genEigenspace_nat]
    ext v
    simp only [LinearMap.mem_ker, pow_two, pow_one, mul_apply_eq_comp]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, map_zero]⟩
    have hz0 : (1 - α.1) ^ 2 * v 0 = 0 := by
      have h := congrFun hv 0
      simp [Matrix.vecHead, Matrix.vecTail] at h
      linear_combination h
    have hz1 : (a - α.1) ^ 2 * v 1 = 0 := by
      have h := congrFun hv 1
      simp [Matrix.vecHead, Matrix.vecTail] at h
      linear_combination h
    have hv0 : (1 - α.1) * v 0 = 0 := by
      rcases mul_eq_zero.mp hz0 with h | h
      · rw [sq_eq_zero_iff.mp h, zero_mul]
      · rw [h, mul_zero]
    have hv1 : (a - α.1) * v 1 = 0 := by
      rcases mul_eq_zero.mp hz1 with h | h
      · rw [sq_eq_zero_iff.mp h, zero_mul]
      · rw [h, mul_zero]
    ext i; fin_cases i
    · simp; linear_combination hv0
    · simp; linear_combination hv1
  have hc32_1 : (c32Op K).genEigenspace 1 1 = Submodule.span K {(![1, 0] : Fin 2 → K)} := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat]
    ext v
    simp only [LinearMap.mem_ker, pow_one, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hv1 : v 1 = 0 := by simpa using congrFun hv 0
      exact ⟨v 0, by ext i; fin_cases i <;> simp [hv1]⟩
    · rintro ⟨c, rfl⟩; ext i; fin_cases i <;> simp
  have hc32_2 : (c32Op K).genEigenspace 1 2 = ⊤ := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat, eq_top_iff]
    intro v _; rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  have hd1 : Module.finrank K ((c32Op K).genEigenspace 1 1) = 1 := by
    rw [hc32_1, finrank_span_singleton]; exact fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hd2 : Module.finrank K ((c32Op K).genEigenspace 1 2) = 2 := by
    rw [hc32_2, finrank_top, Module.finrank_fin_fun]
  rw [mul_one] at h1 h2
  rw [hc31_eq, h1, hd1] at h2
  omega

/-- No real `R33 a` is isomorphic to `C31 b`. -/
theorem isEmpty_r33_lieEquiv_c31 (a b : ℝ) : IsEmpty (R33 a ≃ₗ⁅ℝ⁆ C31 b) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
    (r33Op_ne_zero a) (c31Op_ne_zero b)).mp ⟨ψ⟩
  rw [propSimilar_def] at hps
  rcases hps with ⟨α, Φ, hsim⟩
  have hc31 : (c31Op b).HasEigenvalue 1 := (hasEigenvalue_c31Op_iff b 1).mpr (Or.inl rfl)
  exact r33Op_no_eigenvalue a α.1 (by
    simpa [mul_one] using (propSimilar_eigenvalue_scaling_self hsim 1).mpr hc31)

/-- No real `R33 a` is isomorphic to `C32 ℝ`. -/
theorem isEmpty_r33_lieEquiv_c32 (a : ℝ) : IsEmpty (R33 a ≃ₗ⁅ℝ⁆ C32 ℝ) := by
  refine ⟨fun ψ ↦ ?_⟩
  have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
    (r33Op_ne_zero a) c32Op_ne_zero).mp ⟨ψ⟩
  rw [propSimilar_def] at hps
  rcases hps with ⟨α, Φ, hsim⟩
  have hc32 : (c32Op ℝ).HasEigenvalue 1 := (hasEigenvalue_c32Op_iff 1).mpr rfl
  exact r33Op_no_eigenvalue a α.1 (by
    simpa [mul_one] using (propSimilar_eigenvalue_scaling_self hsim 1).mpr hc32)

end Dim3Classification

section Dim4Classification

/-- Linear endomorphism defining `C41 a b`: `![v 0, a * v 1, b * v 2]`. -/
def c41Op {K : Type*} [CommRing K] (a b : K) : Module.End K (Fin 3 → K) where
  toFun v := ![v 0, a * v 1, b * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

/-- Definitional expansion of `c41Op`. -/
theorem c41Op_def {K : Type*} [CommRing K] (a b : K) :
    ⇑(c41Op a b) = fun v ↦ ![v 0, a * v 1, b * v 2] := by
  rfl

/-- Coordinate evaluation of `c41Op`. -/
@[simp]
theorem c41Op_apply {K : Type*} [CommRing K] (a b : K) (v : Fin 3 → K) :
    c41Op a b v = ![v 0, a * v 1, b * v 2] := by
  rfl

/-- The 4-dimensional almost abelian Lie algebra family `C41 a b`. -/
abbrev C41 {K : Type*} [CommRing K] (a b : K) : Type _ :=
  almostAbelianLie (c41Op a b)

/-- Linear endomorphism defining `C42 a`: `![v 0, a * v 1 + v 2, a * v 2]`. -/
def c42Op {K : Type*} [CommRing K] (a : K) : Module.End K (Fin 3 → K) where
  toFun v := ![v 0, a * v 1 + v 2, a * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add, add_add_add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_add, mul_left_comm]

/-- Definitional expansion of `c42Op`. -/
theorem c42Op_def {K : Type*} [CommRing K] (a : K) :
    ⇑(c42Op a) = fun v ↦ ![v 0, a * v 1 + v 2, a * v 2] := by
  rfl

/-- Coordinate evaluation of `c42Op`. -/
@[simp]
theorem c42Op_apply {K : Type*} [CommRing K] (a : K) (v : Fin 3 → K) :
    c42Op a v = ![v 0, a * v 1 + v 2, a * v 2] := by
  rfl

/-- The 4-dimensional almost abelian Lie algebra family `C42 a`. -/
abbrev C42 {K : Type*} [CommRing K] (a : K) : Type _ :=
  almostAbelianLie (c42Op a)

private def r43OpGen {K : Type*} [CommRing K] (a b : K) : Module.End K (Fin 3 → K) where
  toFun v := ![a * v 0, b * v 1 + v 2, -v 1 + b * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add, add_add_add_comm, add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_add, mul_left_comm]

/-- Linear endomorphism defining `R43 a b`: `![a * v 0, b * v 1 + v 2, -v 1 + b * v 2]`. -/
def r43Op (a b : ℝ) : Module.End ℝ (Fin 3 → ℝ) :=
  r43OpGen a b

/-- Definitional expansion of `r43Op`. -/
theorem r43Op_def (a b : ℝ) :
    ⇑(r43Op a b) = fun v ↦ ![a * v 0, b * v 1 + v 2, -v 1 + b * v 2] := by
  rfl

/-- Coordinate evaluation of `r43Op`. -/
@[simp]
theorem r43Op_apply (a b : ℝ) (v : Fin 3 → ℝ) :
    r43Op a b v = ![a * v 0, b * v 1 + v 2, -v 1 + b * v 2] := by
  rfl

/-- The real 4-dimensional almost abelian Lie algebra family `R43 a b`. -/
abbrev R43 (a b : ℝ) : Type _ :=
  almostAbelianLie (r43Op a b)

/-- Linear endomorphism defining `C44 K`: `![v 0 + v 1, v 1 + v 2, v 2]`. -/
def c44Op (K : Type*) [CommRing K] : Module.End K (Fin 3 → K) where
  toFun v := ![v 0 + v 1, v 1 + v 2, v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_add]

/-- Definitional expansion of `c44Op`. -/
theorem c44Op_def (K : Type*) [CommRing K] :
    ⇑(c44Op K) = fun v ↦ ![v 0 + v 1, v 1 + v 2, v 2] := by
  rfl

/-- Coordinate evaluation of `c44Op`. -/
@[simp]
theorem c44Op_apply (K : Type*) [CommRing K] (v : Fin 3 → K) :
    c44Op K v = ![v 0 + v 1, v 1 + v 2, v 2] := by
  rfl

/-- The 4-dimensional almost abelian Lie algebra `C44 K`. -/
abbrev C44 (K : Type*) [CommRing K] : Type _ :=
  almostAbelianLie (c44Op K)

private lemma hasEigenvalue_c41Op_iff {K : Type*} [Field K] (a b μ : K) :
    (c41Op a b).HasEigenvalue μ ↔ μ = 1 ∨ μ = a ∨ μ = b := by
  rw [hasEigenvalue_upperTri_iff _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all),
    exists_fin_three]
  simp

private lemma isUnit_c41Op_iff {K : Type*} [Field K] (a b : K) :
    IsUnit (c41Op a b) ↔ a ≠ 0 ∧ b ≠ 0 := by
  rw [isUnit_iff_not_hasEigenvalue_zero, hasEigenvalue_c41Op_iff]
  simp [eq_comm]

/-- Over `ℂ`, `C41 a b` is cocomplete if and only if
`a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0`. -/
theorem isCocomplete_c41_iff_complex (a b : ℂ) :
    IsCocomplete ℂ (C41 a b) ↔ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 := by
  rw [isCocomplete_almostAbelianLie_iff_complex, isUnit_c41Op_iff]
  simp_rw [hasEigenvalue_c41Op_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hno⟩
    refine ⟨ha, hb, ?_, ?_, fun h ↦ hno a b (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h⟩
    · intro h; exact hno 1 a (Or.inl rfl) (Or.inr (Or.inl rfl)) (by rw [h]; norm_num)
    · intro h; exact hno 1 b (Or.inl rfl) (Or.inr (Or.inr rfl)) (by rw [h]; norm_num)
  · rintro ⟨ha, hb, hna, hnb, hnab⟩
    refine ⟨⟨ha, hb⟩, fun μ ν hμ hν hsum ↦ ?_⟩
    rcases hμ with rfl | rfl | rfl <;> rcases hν with rfl | rfl | rfl
    · norm_num at hsum
    · exact hna (eq_neg_of_add_eq_zero_right hsum)
    · exact hnb (eq_neg_of_add_eq_zero_right hsum)
    · exact hna (eq_neg_of_add_eq_zero_left hsum)
    · exact ha (by linear_combination (1 / 2 : ℂ) * hsum)
    · exact hnab hsum
    · exact hnb (eq_neg_of_add_eq_zero_left hsum)
    · exact hnab (by linear_combination hsum)
    · exact hb (by linear_combination (1 / 2 : ℂ) * hsum)

/-- Over `ℝ`, `C41 a b` is cocomplete if and only if
`a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0`. -/
theorem isCocomplete_c41_iff_real (a b : ℝ) :
    IsCocomplete ℝ (C41 a b) ↔ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 := by
  rw [isCocomplete_real_of_complex_iff (c41Op a b) (c41Op (a : ℂ) (b : ℂ))
      (by simp [isUnit_c41Op_iff]) (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp),
    isCocomplete_c41_iff_complex]
  exact_mod_cast Iff.rfl

private lemma hasEigenvalue_c42Op_iff {K : Type*} [Field K] (a μ : K) :
    (c42Op a).HasEigenvalue μ ↔ μ = 1 ∨ μ = a := by
  rw [hasEigenvalue_upperTri_iff _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all),
    exists_fin_three]
  simp [or_self]

private lemma isUnit_c42Op_iff {K : Type*} [Field K] (a : K) : IsUnit (c42Op a) ↔ a ≠ 0 := by
  rw [isUnit_iff_not_hasEigenvalue_zero, hasEigenvalue_c42Op_iff]
  simp [eq_comm]

/-- Over `ℂ`, `C42 a` is cocomplete if and only if `a ≠ 0` and `a ≠ -1`. -/
theorem isCocomplete_c42_iff_complex (a : ℂ) : IsCocomplete ℂ (C42 a) ↔ a ≠ 0 ∧ a ≠ -1 := by
  rw [isCocomplete_almostAbelianLie_iff_complex, isUnit_c42Op_iff]
  simp_rw [hasEigenvalue_c42Op_iff]
  refine ⟨fun ⟨ha, hno⟩ ↦ ⟨ha, fun h ↦ hno 1 a (Or.inl rfl) (Or.inr rfl) (by rw [h]; norm_num)⟩,
    fun ⟨ha, hna⟩ ↦ ⟨ha, fun μ ν hμ hν hsum ↦ ?_⟩⟩
  rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl
  · norm_num at hsum
  · exact hna (eq_neg_of_add_eq_zero_right hsum)
  · exact hna (eq_neg_of_add_eq_zero_left hsum)
  · exact ha (by linear_combination (1 / 2 : ℂ) * hsum)

/-- Over `ℝ`, `C42 a` is cocomplete if and only if `a ≠ 0` and `a ≠ -1`. -/
theorem isCocomplete_c42_iff_real (a : ℝ) : IsCocomplete ℝ (C42 a) ↔ a ≠ 0 ∧ a ≠ -1 := by
  rw [isCocomplete_real_of_complex_iff (c42Op a) (c42Op (a : ℂ))
      (by simp [isUnit_c42Op_iff]) (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp),
    isCocomplete_c42_iff_complex]
  exact_mod_cast Iff.rfl

private lemma r43OpGen_det_eq {K : Type*} [CommRing K] (a b μ : K) :
    (Matrix.scalar (Fin 3) μ -
      LinearMap.toMatrix (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) (r43OpGen a b)).det =
      (μ - a) * ((μ - b) ^ 2 + 1) := by
  rw [Matrix.det_fin_three]
  simp [Matrix.scalar_apply, r43OpGen]
  ring

private lemma isUnit_r43Op_iff (a b : ℝ) : IsUnit (r43Op a b) ↔ a ≠ 0 := by
  rw [isUnit_iff_not_hasEigenvalue_zero, r43Op, hasEigenvalue_fin_iff_det, r43OpGen_det_eq]
  have hpos : b ^ 2 + 1 ≠ 0 := by positivity
  simp [mul_eq_zero, hpos]

private lemma hasEigenvalue_r43Op_complex (a b : ℝ) (μ : ℂ) :
    (r43OpGen (a : ℂ) (b : ℂ)).HasEigenvalue μ ↔
      μ = (a : ℂ) ∨ μ = (b : ℂ) + Complex.I ∨ μ = (b : ℂ) - Complex.I := by
  rw [hasEigenvalue_fin_iff_det, r43OpGen_det_eq]
  have hfac : (μ - (b : ℂ)) ^ 2 + 1 =
      (μ - ((b : ℂ) + Complex.I)) * (μ - ((b : ℂ) - Complex.I)) := by
    calc (μ - (b : ℂ)) ^ 2 + 1
        = (μ - (b : ℂ)) ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- `R43 a b` is cocomplete over `ℝ` if and only if `a ≠ 0` and `b ≠ 0`. -/
theorem isCocomplete_r43_iff (a b : ℝ) : IsCocomplete ℝ (R43 a b) ↔ a ≠ 0 ∧ b ≠ 0 := by
  rw [isCocomplete_almostAbelianLie_iff_real, isUnit_r43Op_iff]
  have heig (z : ℂ) :
      Module.End.HasEigenvalue ((r43Op a b).baseChange ℂ) z ↔
        (r43OpGen (a : ℂ) (b : ℂ)).HasEigenvalue z :=
    hasEigenvalue_baseChange_complex_iff (r43Op a b) (r43OpGen (a : ℂ) (b : ℂ))
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [r43OpGen]) z
  simp_rw [heig, hasEigenvalue_r43Op_complex]
  constructor
  · rintro ⟨ha, hno⟩
    exact ⟨ha, fun hb0 ↦ hno ((b : ℂ) + Complex.I) ((b : ℂ) - Complex.I)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by rw [hb0]; simp)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨ha, fun μ ν hμ hν hsum ↦ ?_⟩
    rcases hμ with rfl | rfl | rfl <;> rcases hν with rfl | rfl | rfl
    · exact ha (Complex.ofReal_injective (by
        have h : (a : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * hsum
        simpa using h))
    · have him := congrArg Complex.im hsum; simp at him
    · have him := congrArg Complex.im hsum; simp at him
    · have him := congrArg Complex.im hsum; simp at him
    · have him := congrArg Complex.im hsum; simp at him
    · have hre := congrArg Complex.re hsum; simp at hre; apply hb; linarith
    · have him := congrArg Complex.im hsum; simp at him
    · have hre := congrArg Complex.re hsum; simp at hre; apply hb; linarith
    · have him := congrArg Complex.im hsum; simp at him

private lemma hasEigenvalue_c44Op_iff {K : Type*} [Field K] (μ : K) :
    (c44Op K).HasEigenvalue μ ↔ μ = 1 := by
  rw [hasEigenvalue_upperTri_iff _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all),
    exists_fin_three]
  simp

private lemma isUnit_c44Op {K : Type*} [Field K] : IsUnit (c44Op K) := by
  rw [isUnit_iff_not_hasEigenvalue_zero, hasEigenvalue_c44Op_iff]
  exact zero_ne_one

/-- Over `ℂ`, `C44 ℂ` is cocomplete. -/
theorem isCocomplete_c44_complex : IsCocomplete ℂ (C44 ℂ) := by
  rw [isCocomplete_almostAbelianLie_iff_complex]
  refine ⟨isUnit_c44Op, fun μ ν hμ hν ↦ ?_⟩
  rw [(hasEigenvalue_c44Op_iff μ).mp hμ, (hasEigenvalue_c44Op_iff ν).mp hν]
  norm_num

/-- Over `ℝ`, `C44 ℝ` is cocomplete. -/
theorem isCocomplete_c44_real : IsCocomplete ℝ (C44 ℝ) :=
  (isCocomplete_real_of_complex_iff (c44Op ℝ) (c44Op ℂ)
    ⟨fun _ ↦ isUnit_c44Op, fun _ ↦ isUnit_c44Op⟩
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).mpr isCocomplete_c44_complex

private lemma c41Op_ne_zero {K : Type*} [Field K] (a b : K) : c41Op a b ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun (LinearMap.congr_fun h0 ![1, 0, 0]) 0)

private lemma c42Op_ne_zero {K : Type*} [Field K] (a : K) : c42Op a ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun (LinearMap.congr_fun h0 ![1, 0, 0]) 0)

private lemma r43Op_ne_zero (a b : ℝ) : r43Op a b ≠ 0 :=
  fun h0 ↦ one_ne_zero (α := ℝ) (by simpa using congrFun (LinearMap.congr_fun h0 ![0, 0, 1]) 1)

/-- Explicit Lie algebra isomorphism `C41 a b ≃ₗ⁅K⁆ C41 b a`. -/
def c41_equiv_swap {K : Type*} [Field K] (a b : K) : C41 a b ≃ₗ⁅K⁆ C41 b a :=
  almostAbelianLie_equiv_of_propSimilar 1 (perm3Equiv ![0, 2, 1] ![0, 2, 1])
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm3Equiv])

/-- Explicit Lie algebra isomorphism `C41 a b ≃ₗ⁅K⁆ C41 (a / b) b⁻¹` when `b ≠ 0`. -/
def c41_equiv_div_inv_right {K : Type*} [Field K] (a : K) {b : K} (hb : b ≠ 0) :
    C41 a b ≃ₗ⁅K⁆ C41 (a / b) b⁻¹ :=
  almostAbelianLie_equiv_of_propSimilar (Units.mk0 b hb) (perm3Equiv ![2, 1, 0] ![2, 1, 0])
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm3Equiv] <;> field_simp)

/-- Explicit Lie algebra isomorphism `C41 a b ≃ₗ⁅K⁆ C41 (b / a) a⁻¹` when `a ≠ 0`. -/
def c41_equiv_div_inv_left {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b : K) :
    C41 a b ≃ₗ⁅K⁆ C41 (b / a) a⁻¹ :=
  almostAbelianLie_equiv_of_propSimilar (Units.mk0 a ha) (perm3Equiv ![2, 0, 1] ![1, 2, 0])
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm3Equiv] <;> field_simp)

/-- Explicit Lie algebra isomorphism `C41 a b ≃ₗ⁅K⁆ C41 b⁻¹ (a / b)` when `b ≠ 0`. -/
def c41_equiv_inv_right_div {K : Type*} [Field K] (a : K) {b : K} (hb : b ≠ 0) :
    C41 a b ≃ₗ⁅K⁆ C41 b⁻¹ (a / b) :=
  almostAbelianLie_equiv_of_propSimilar (Units.mk0 b hb) (perm3Equiv ![1, 2, 0] ![2, 0, 1])
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm3Equiv] <;> field_simp)

/-- Explicit Lie algebra isomorphism `C41 a b ≃ₗ⁅K⁆ C41 a⁻¹ (b / a)` when `a ≠ 0`. -/
def c41_equiv_inv_left_div {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b : K) :
    C41 a b ≃ₗ⁅K⁆ C41 a⁻¹ (b / a) :=
  almostAbelianLie_equiv_of_propSimilar (Units.mk0 a ha) (perm3Equiv ![1, 0, 2] ![1, 0, 2])
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm3Equiv] <;> field_simp)

private lemma charpoly_c41Op_scaled {K : Type*} [Field K] (α b c : K) :
    (α • c41Op b c).charpoly =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (α * b)) *
        (Polynomial.X - Polynomial.C (α * c)) := by
  rw [charpoly_upperTri _ (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all),
    Fin.prod_univ_three]
  simp

/-- Complete 6-tuple orbit classification for `C41`: `C41 a b ≃ₗ⁅K⁆ C41 c d` if and only if
`(c, d)` belongs to the 6-element orbit
`{(a, b), (b, a), (a / b, b⁻¹), (b / a, a⁻¹), (b⁻¹, a / b), (a⁻¹, b / a)}`. -/
theorem c41_equiv_iff_orbit {K : Type*} [Field K] (a b c d : K) :
    Nonempty (C41 a b ≃ₗ⁅K⁆ C41 c d) ↔
      (c = a ∧ d = b) ∨ (c = b ∧ d = a) ∨
      (b ≠ 0 ∧ c = a / b ∧ d = b⁻¹) ∨ (a ≠ 0 ∧ c = b / a ∧ d = a⁻¹) ∨
      (b ≠ 0 ∧ c = b⁻¹ ∧ d = a / b) ∨ (a ≠ 0 ∧ c = a⁻¹ ∧ d = b / a) := by
  constructor
  · intro h
    have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
      (c41Op_ne_zero a b) (c41Op_ne_zero c d)).mp h
    rw [propSimilar_def] at hps
    rcases hps with ⟨α, Φ, hsim⟩
    have hcp := propSimilar_charpoly hsim
    rw [charpoly_c41Op_scaled,
      show c41Op a b = (1 : K) • c41Op a b from (one_smul K _).symm,
      charpoly_c41Op_scaled] at hcp
    simp only [one_mul] at hcp
    have hroots := congrArg Polynomial.roots hcp
    have hlhs :
        ((Polynomial.X - Polynomial.C α.1) * (Polynomial.X - Polynomial.C (α.1 * c)) *
          (Polynomial.X - Polynomial.C (α.1 * d))).roots =
          ({α.1, α.1 * c, α.1 * d} : Multiset K) := by
      simpa [mul_assoc] using
        Polynomial.roots_multiset_prod_X_sub_C ({α.1, α.1 * c, α.1 * d} : Multiset K)
    have hrhs :
        ((Polynomial.X - Polynomial.C (1 : K)) * (Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C b)).roots = ({1, a, b} : Multiset K) := by
      simpa [mul_assoc] using Polynomial.roots_multiset_prod_X_sub_C ({1, a, b} : Multiset K)
    rw [hlhs, hrhs] at hroots
    have hmem : α.1 ∈ ({1, a, b} : Multiset K) := by rw [← hroots]; simp
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with h1 | ha | hb
    · rw [h1] at hroots; simp only [one_mul] at hroots
      rcases multiset_pair_eq_cases ((Multiset.cons_inj_right (1 : K)).mp hroots) with
          ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inl ⟨hc, hd⟩
      · exact Or.inr (Or.inl ⟨hc, hd⟩)
    · have ha0 : a ≠ 0 := ha ▸ α.ne_zero
      rw [ha] at hroots
      have hroots' : ({a, a * c, a * d} : Multiset K) = {a, 1, b} :=
        hroots.trans (Multiset.cons_swap (1 : K) a {b})
      rcases multiset_pair_eq_cases ((Multiset.cons_inj_right a).mp hroots') with
          ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha0,
          by rw [← inv_mul_cancel_left₀ ha0 c, hc, mul_one],
          by rw [← hd, mul_div_cancel_left₀ _ ha0]⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0,
          by rw [← hc, mul_div_cancel_left₀ _ ha0],
          by rw [← inv_mul_cancel_left₀ ha0 d, hd, mul_one]⟩)))
    · have hb0 : b ≠ 0 := hb ▸ α.ne_zero
      rw [hb] at hroots
      have hrw : ({1, a, b} : Multiset K) = {b, 1, a} := by
        rw [show ({1, a, b} : Multiset K) = {1, b, a} from
          congrArg (insert (1 : K)) (Multiset.pair_comm a b)]
        exact Multiset.cons_swap (1 : K) b {a}
      have hroots' : ({b, b * c, b * d} : Multiset K) = {b, 1, a} :=
        hroots.trans hrw
      rcases multiset_pair_eq_cases ((Multiset.cons_inj_right b).mp hroots') with
          ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb0,
          by rw [← inv_mul_cancel_left₀ hb0 c, hc, mul_one],
          by rw [← hd, mul_div_cancel_left₀ _ hb0]⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨hb0,
          by rw [← hc, mul_div_cancel_left₀ _ hb0],
          by rw [← inv_mul_cancel_left₀ hb0 d, hd, mul_one]⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hb, rfl, rfl⟩ | ⟨ha, rfl, rfl⟩ |
      ⟨hb, rfl, rfl⟩ | ⟨ha, rfl, rfl⟩)
    · exact ⟨LieEquiv.refl⟩
    · exact ⟨c41_equiv_swap _ _⟩
    · exact ⟨c41_equiv_div_inv_right _ hb⟩
    · exact ⟨c41_equiv_div_inv_left ha _⟩
    · exact ⟨c41_equiv_inv_right_div _ hb⟩
    · exact ⟨c41_equiv_inv_left_div ha _⟩

/-- Counterexample refuting the fifth equivalence pair `(1/μ, μ/λ)` printed in Table 3 for
`(λ, μ) = (2, 3)`. -/
theorem not_equiv_c41_paper_typo_witness :
    ¬ Nonempty (C41 (2 : ℂ) (3 : ℂ) ≃ₗ⁅ℂ⁆ C41 ((1 : ℂ) / 3) ((3 : ℂ) / 2)) := by
  rw [c41_equiv_iff_orbit]
  norm_num

private lemma c42Op_eq_one_of_propSimilar {K : Type*} [Field K] {b : K}
    (h : PropSimilar (c42Op (1 : K)) (c42Op b)) : b = 1 := by
  rw [propSimilar_def] at h
  rcases h with ⟨α, Φ, hsim⟩
  have htop1 : (c42Op (1 : K)).genEigenspace 1 2 = ⊤ := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat, eq_top_iff]
    intro v _; rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail]
  have hdim := propSimilar_genEigenspace_finrank_eq hsim α.1⁻¹ 2
  rw [mul_inv_cancel₀ α.ne_zero, htop1, finrank_top, Module.finrank_fin_fun] at hdim
  have hall : (c42Op b).genEigenspace α.1⁻¹ 2 = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← hdim, Module.finrank_fin_fun])
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat] at hall
  have h1 : (((c42Op b - α.1⁻¹ • (1 : Module.End K (Fin 3 → K))) ^ 2) ![1, 0, 0]) = 0 := by
    have hm : (![1, 0, 0] : Fin 3 → K) ∈ LinearMap.ker ((c42Op b - α.1⁻¹ • 1) ^ 2) :=
      hall ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hm
  have h2 : (((c42Op b - α.1⁻¹ • (1 : Module.End K (Fin 3 → K))) ^ 2) ![0, 0, 1]) = 0 := by
    have hm : (![0, 0, 1] : Fin 3 → K) ∈ LinearMap.ker ((c42Op b - α.1⁻¹ • 1) ^ 2) :=
      hall ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hm
  rw [pow_two, mul_apply_eq_comp] at h1 h2
  have hα : α.1⁻¹ = 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    have h := congrFun h1 0
    simp [Matrix.vecHead, Matrix.vecTail] at h
    linear_combination h))).symm
  have hb : b = α.1⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    have h := congrFun h2 2
    simp [Matrix.vecHead, Matrix.vecTail] at h
    linear_combination h))
  exact hb.trans hα

private lemma c42Op_genEigenspace_finrank_le_one_of_ne {K : Type*} [Field K]
    {a μ : K} (hμa : μ ≠ a) :
    Module.finrank K ((c42Op a).genEigenspace μ 2) ≤ 1 := by
  have hsub : (c42Op a).genEigenspace μ 2 ≤ Submodule.span K {(![1, 0, 0] : Fin 3 → K)} := by
    intro v hv
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat,
      LinearMap.mem_ker, pow_two, mul_apply_eq_comp] at hv
    have haμ : (a - μ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμa.symm)
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (by
      have h := congrFun hv 2
      simp [Matrix.vecHead, Matrix.vecTail] at h
      linear_combination h)).resolve_left haμ
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by
      have h := congrFun hv 1
      simp [Matrix.vecHead, Matrix.vecTail, hv2] at h
      linear_combination h)).resolve_left haμ
    rw [Submodule.mem_span_singleton]
    exact ⟨v 0, by ext i; fin_cases i <;> simp [hv1, hv2]⟩
  exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card _)

/-- Parameter rigidity of the family `C42`: `C42 a ≃ₗ⁅K⁆ C42 b` if and only if `b = a`. -/
theorem equiv_c42_iff {K : Type*} [Field K] (a b : K) :
    Nonempty (C42 a ≃ₗ⁅K⁆ C42 b) ↔ b = a := by
  constructor
  · intro h
    have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
      (c42Op_ne_zero a) (c42Op_ne_zero b)).mp h
    by_cases ha : a = 1
    · subst ha; exact c42Op_eq_one_of_propSimilar hps
    · have hb : b ≠ 1 := fun hb1 ↦ by
        subst hb1; exact ha (c42Op_eq_one_of_propSimilar (propSimilar_symm hps))
      rw [propSimilar_def] at hps
      rcases hps with ⟨α, Φ, hsim⟩
      have h2le : 2 ≤ Module.finrank K ((c42Op b).genEigenspace b 2) := by
        let S : Submodule K (Fin 3 → K) :=
          Submodule.span K {(![0, 1, 0] : Fin 3 → K), ![0, 0, 1]}
        have hSle : S ≤ (c42Op b).genEigenspace b 2 := by
          rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat,
            Submodule.span_le]
          rintro _ (rfl | rfl)
          · rw [SetLike.mem_coe, LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
            ext i; fin_cases i <;> simp
          · rw [SetLike.mem_coe, LinearMap.mem_ker, pow_two, mul_apply_eq_comp]
            ext i; fin_cases i <;> simp
        have hl : LinearIndependent K ![(![0, 1, 0] : Fin 3 → K), ![0, 0, 1]] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i; fin_cases i
          · simpa [Fin.sum_univ_two] using congrFun hc 1
          · simpa [Fin.sum_univ_two] using congrFun hc 2
        have hSdim : Module.finrank K S = 2 := by
          have hsr : Set.range ![(![0, 1, 0] : Fin 3 → K), ![0, 0, 1]] =
              {(![0, 1, 0] : Fin 3 → K), ![0, 0, 1]} := by
            ext x; simp; tauto
          exact (congrArg (fun t : Set (Fin 3 → K) ↦
              Module.finrank K (Submodule.span K t)) hsr.symm).trans
            ((finrank_span_eq_card hl).trans (Fintype.card_fin 2))
        exact hSdim ▸ Submodule.finrank_mono hSle
      have hdim_b := propSimilar_genEigenspace_finrank_eq hsim b 2
      have hαb : α.1 * b = a := by
        by_contra hne
        have hle := c42Op_genEigenspace_finrank_le_one_of_ne hne
        omega
      have hc42_1 : (c42Op b).HasEigenvalue 1 := (hasEigenvalue_c42Op_iff b 1).mpr (Or.inl rfl)
      have hc42_α : (c42Op a).HasEigenvalue α.1 := by
        simpa [mul_one] using (propSimilar_eigenvalue_scaling_self hsim 1).mpr hc42_1
      rw [hasEigenvalue_c42Op_iff] at hc42_α
      rcases hc42_α with hα1 | hαa
      · rw [hα1, one_mul] at hαb; exact hαb
      · exfalso
        rw [hαa] at hαb
        exact hb (mul_left_cancel₀ (hαa ▸ α.ne_zero) (by simpa using hαb))
  · rintro rfl; exact ⟨LieEquiv.refl⟩

/-- Explicit Lie algebra isomorphism `R43 a b ≃ₗ⁅ℝ⁆ R43 (-a) (-b)`. -/
noncomputable def r43_equiv_neg (a b : ℝ) : R43 a b ≃ₗ⁅ℝ⁆ R43 (-a) (-b) :=
  almostAbelianLie_equiv_of_propSimilar (-1 : ℝˣ) (perm3Equiv ![0, 2, 1] ![0, 2, 1])
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm3Equiv])

/-- Classification of isomorphisms within `R43`: `R43 a b ≃ₗ⁅ℝ⁆ R43 c d` if and only if
`(c = a ∧ d = b)` or `(c = -a ∧ d = -b)`. -/
theorem equiv_r43_iff (a b c d : ℝ) :
    Nonempty (R43 a b ≃ₗ⁅ℝ⁆ R43 c d) ↔ (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) := by
  constructor
  · intro h
    have hps := (lieEquiv_almostAbelianLie_iff_propSimilar
      (r43Op_ne_zero a b) (r43Op_ne_zero c d)).mp h
    rw [propSimilar_def] at hps
    rcases hps with ⟨α, Φ, hsim⟩
    have hspec := propSimilar_eigenvalue_scaling (L := ℂ) hsim
    have heig (x y : ℝ) (z : ℂ) :
        Module.End.HasEigenvalue ((r43Op x y).baseChange ℂ) z ↔
          (r43OpGen (x : ℂ) (y : ℂ)).HasEigenvalue z :=
      hasEigenvalue_baseChange_complex_iff (r43Op x y) (r43OpGen (x : ℂ) (y : ℂ))
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [r43OpGen]) z
    have hplus : Module.End.HasEigenvalue ((r43Op c d).baseChange ℂ) ((d : ℂ) + Complex.I) :=
      (heig c d _).mpr ((hasEigenvalue_r43Op_complex c d _).mpr (Or.inr (Or.inl rfl)))
    have hscaled :
        Module.End.HasEigenvalue ((r43Op a b).baseChange ℂ) (α.1 * ((d : ℂ) + Complex.I)) :=
      (hspec _).mpr (by
        simpa [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr α.ne_zero)] using hplus)
    rw [heig, hasEigenvalue_r43Op_complex] at hscaled
    have hc_eig : Module.End.HasEigenvalue ((r43Op c d).baseChange ℂ) (c : ℂ) :=
      (heig c d _).mpr ((hasEigenvalue_r43Op_complex c d _).mpr (Or.inl rfl))
    have hc_scaled :
        Module.End.HasEigenvalue ((r43Op a b).baseChange ℂ) (α.1 * (c : ℂ)) :=
      (hspec _).mpr (by
        simpa [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr α.ne_zero)] using hc_eig)
    rw [heig, hasEigenvalue_r43Op_complex] at hc_scaled
    have hαc : α.1 * c = a := by
      rcases hc_scaled with hca | hca | hca
      · exact Complex.ofReal_injective (by simpa using hca)
      · exfalso; have him := congrArg Complex.im hca; simp at him
      · exfalso; have him := congrArg Complex.im hca; simp at him
    rcases hscaled with heq | heq | heq
    · exfalso; have him := congrArg Complex.im heq; simp at him
    · have him : α.1 = 1 := by simpa using congrArg Complex.im heq
      have hre : α.1 * d = b := by simpa using congrArg Complex.re heq
      rw [him, one_mul] at hαc hre
      exact Or.inl ⟨hαc, hre⟩
    · have him : α.1 = -1 := by simpa using congrArg Complex.im heq
      have hre : α.1 * d = b := by simpa using congrArg Complex.re heq
      rw [him] at hαc hre
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨LieEquiv.refl⟩
    · exact ⟨r43_equiv_neg a b⟩

end Dim4Classification

section SolvableTable2

/-- Solvable Table 2 Lie algebra `S3_1 a` (`[e₁, e₃] = e₁`, `[e₂, e₃] = a e₂`). -/
abbrev S3_1 {K : Type*} [CommRing K] (a : K) : Type _ :=
  almostAbelianLie (-c31Op a)

/-- Solvable Table 2 Lie algebra `S3_2 K` (`[e₁, e₃] = e₁`, `[e₂, e₃] = e₁ + e₂`). -/
abbrev S3_2 (K : Type*) [CommRing K] : Type _ :=
  almostAbelianLie (-c32Op K)

/-- Solvable Table 2 Lie algebra `S3_3 a` over `ℝ` (`[e₁, e₃] = a e₁ - e₂`,
`[e₂, e₃] = e₁ + a e₂`). -/
abbrev S3_3 (a : ℝ) : Type _ :=
  almostAbelianLie (-r33Op a)

/-- Solvable Table 2 Lie algebra `S4_2 K` (`[e₁, e₄] = e₁`, `[e₂, e₄] = e₁ + e₂`,
`[e₃, e₄] = e₂ + e₃`). -/
abbrev S4_2 (K : Type*) [CommRing K] : Type _ :=
  almostAbelianLie (-c44Op K)

/-- Solvable Table 2 Lie algebra `S4_3 a b` (`[e₁, e₄] = e₁`, `[e₂, e₄] = a e₂`,
`[e₃, e₄] = b e₃`). -/
abbrev S4_3 {K : Type*} [CommRing K] (a b : K) : Type _ :=
  almostAbelianLie (-c41Op a b)

/-- Linear endomorphism whose negation defines `S4_4 a`: `![v 0 + v 1, v 1, a * v 2]`. -/
def s44Op {K : Type*} [CommRing K] (a : K) : Module.End K (Fin 3 → K) where
  toFun v := ![v 0 + v 1, v 1, a * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add, add_add_add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_add, mul_left_comm]

/-- Definitional expansion of `s44Op`. -/
theorem s44Op_def {K : Type*} [CommRing K] (a : K) :
    ⇑(s44Op a) = fun v ↦ ![v 0 + v 1, v 1, a * v 2] := by
  rfl

/-- Coordinate evaluation of `s44Op`. -/
@[simp]
theorem s44Op_apply {K : Type*} [CommRing K] (a : K) (v : Fin 3 → K) :
    s44Op a v = ![v 0 + v 1, v 1, a * v 2] := by
  rfl

/-- Solvable Table 2 Lie algebra `S4_4 a` (`[e₁, e₄] = e₁`, `[e₂, e₄] = e₁ + e₂`,
`[e₃, e₄] = a e₃`). -/
abbrev S4_4 {K : Type*} [CommRing K] (a : K) : Type _ :=
  almostAbelianLie (-s44Op a)

/-- Solvable Table 2 Lie algebra `S4_5 a b` over `ℝ` (`[e₁, e₄] = a e₁`, `[e₂, e₄] = b e₂ - e₃`,
`[e₃, e₄] = e₂ + b e₃`). -/
abbrev S4_5 (a b : ℝ) : Type _ :=
  almostAbelianLie (-r43Op a b)

/-- Linear endomorphism whose negation defines `S4_8 a`: `![(1 + a) * v 0, v 1, a * v 2]`. -/
def s48Op {K : Type*} [CommRing K] (a : K) : Module.End K (Fin 3 → K) where
  toFun v := ![(1 + a) * v 0, v 1, a * v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_left_comm]

/-- Definitional expansion of `s48Op`. -/
theorem s48Op_def {K : Type*} [CommRing K] (a : K) :
    ⇑(s48Op a) = fun v ↦ ![(1 + a) * v 0, v 1, a * v 2] := by
  rfl

/-- Coordinate evaluation of `s48Op`. -/
@[simp]
theorem s48Op_apply {K : Type*} [CommRing K] (a : K) (v : Fin 3 → K) :
    s48Op a v = ![(1 + a) * v 0, v 1, a * v 2] := by
  rfl

/-- Solvable Table 2 Lie algebra `S4_8 a` (`[e₁, e₄] = (1 + a) e₁`, `[e₂, e₄] = e₂`,
`[e₃, e₄] = a e₃`). -/
abbrev S4_8 {K : Type*} [CommRing K] (a : K) : Type _ :=
  almostAbelianLie (-s48Op a)

/-- Linear endomorphism whose negation defines `S4_9 a`:
`![2 * a * v 0, a * v 1 + v 2, -v 1 + a * v 2]`. -/
def s49Op (a : ℝ) : Module.End ℝ (Fin 3 → ℝ) :=
  r43Op (2 * a) a

/-- Definitional expansion of `s49Op`. -/
theorem s49Op_def (a : ℝ) :
    ⇑(s49Op a) = fun v ↦ ![2 * a * v 0, a * v 1 + v 2, -v 1 + a * v 2] := by
  rfl

/-- Coordinate evaluation of `s49Op`. -/
@[simp]
theorem s49Op_apply (a : ℝ) (v : Fin 3 → ℝ) :
    s49Op a v = ![2 * a * v 0, a * v 1 + v 2, -v 1 + a * v 2] := by
  rfl

/-- Solvable Table 2 Lie algebra `S4_9 a` over `ℝ` (`[e₁, e₄] = 2 a e₁`, `[e₂, e₄] = a e₂ - e₃`,
`[e₃, e₄] = e₂ + a e₃`). -/
abbrev S4_9 (a : ℝ) : Type _ :=
  almostAbelianLie (-s49Op a)

/-- Linear endomorphism whose negation defines `S4_10 K`: `![2 * v 0, v 1 + v 2, v 2]`. -/
def s410Op (K : Type*) [CommRing K] : Module.End K (Fin 3 → K) where
  toFun v := ![2 * v 0, v 1 + v 2, v 2]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add, add_add_add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp [smul_eq_mul, mul_add, mul_left_comm]

/-- Definitional expansion of `s410Op`. -/
theorem s410Op_def (K : Type*) [CommRing K] :
    ⇑(s410Op K) = fun v ↦ ![2 * v 0, v 1 + v 2, v 2] := by
  rfl

/-- Coordinate evaluation of `s410Op`. -/
@[simp]
theorem s410Op_apply (K : Type*) [CommRing K] (v : Fin 3 → K) :
    s410Op K v = ![2 * v 0, v 1 + v 2, v 2] := by
  rfl

/-- Solvable Table 2 Lie algebra `S4_10 K` (`[e₁, e₄] = 2 e₁`, `[e₂, e₄] = e₂`,
`[e₃, e₄] = e₂ + e₃`). -/
abbrev S4_10 (K : Type*) [CommRing K] : Type _ :=
  almostAbelianLie (-s410Op K)

/-- Explicit Lie algebra isomorphism `S3_1 a ≃ₗ⁅K⁆ C31 a`. -/
def s3_1_lieEquiv_c31 {K : Type*} [Field K] (a : K) : S3_1 a ≃ₗ⁅K⁆ C31 a :=
  almostAbelianLie_equiv_of_propSimilar (-1 : Kˣ) (LinearEquiv.refl K _) (by ext v i; simp)

/-- Over `ℂ`, `S3_1 a` is cocomplete if and only if `a ≠ 0` and `a ≠ -1`. -/
theorem isCocomplete_s3_1_iff_complex (a : ℂ) : IsCocomplete ℂ (S3_1 a) ↔ a ≠ 0 ∧ a ≠ -1 :=
  (isCocomplete_congr (s3_1_lieEquiv_c31 a)).trans (isCocomplete_c31_iff_complex a)

/-- Over `ℝ`, `S3_1 a` is cocomplete if and only if `a ≠ 0` and `a ≠ -1`. -/
theorem isCocomplete_s3_1_iff_real (a : ℝ) : IsCocomplete ℝ (S3_1 a) ↔ a ≠ 0 ∧ a ≠ -1 :=
  (isCocomplete_congr (s3_1_lieEquiv_c31 a)).trans (isCocomplete_c31_iff_real a)

/-- Explicit Lie algebra isomorphism `S3_2 K ≃ₗ⁅K⁆ C32 K`. -/
def s3_2_lieEquiv_c32 (K : Type*) [Field K] : S3_2 K ≃ₗ⁅K⁆ C32 K :=
  almostAbelianLie_equiv_of_propSimilar (-1 : Kˣ) (LinearEquiv.refl K _) (by ext v i; simp)

/-- Over `ℂ`, `S3_2 ℂ` is cocomplete. -/
theorem isCocomplete_s3_2_complex : IsCocomplete ℂ (S3_2 ℂ) :=
  (isCocomplete_congr (s3_2_lieEquiv_c32 ℂ)).mpr isCocomplete_c32_complex

/-- Over `ℝ`, `S3_2 ℝ` is cocomplete. -/
theorem isCocomplete_s3_2_real : IsCocomplete ℝ (S3_2 ℝ) :=
  (isCocomplete_congr (s3_2_lieEquiv_c32 ℝ)).mpr isCocomplete_c32_real

/-- Explicit Lie algebra isomorphism `S3_3 a ≃ₗ⁅ℝ⁆ R33 a`. -/
noncomputable def s3_3_lieEquiv_r33 (a : ℝ) : S3_3 a ≃ₗ⁅ℝ⁆ R33 a :=
  almostAbelianLie_equiv_of_propSimilar (-1 : ℝˣ) (LinearEquiv.refl ℝ _) (by ext v i; simp)

/-- `S3_3 a` is cocomplete over `ℝ` if and only if `a ≠ 0`. -/
theorem isCocomplete_s3_3_iff (a : ℝ) : IsCocomplete ℝ (S3_3 a) ↔ a ≠ 0 :=
  (isCocomplete_congr (s3_3_lieEquiv_r33 a)).trans (isCocomplete_r33_iff a)

/-- Explicit Lie algebra isomorphism `S4_2 K ≃ₗ⁅K⁆ C44 K`. -/
def s4_2_lieEquiv_c44 (K : Type*) [Field K] : S4_2 K ≃ₗ⁅K⁆ C44 K :=
  almostAbelianLie_equiv_of_propSimilar (-1 : Kˣ) (LinearEquiv.refl K _) (by ext v i; simp)

/-- Over `ℂ`, `S4_2 ℂ` is cocomplete. -/
theorem isCocomplete_s4_2_complex : IsCocomplete ℂ (S4_2 ℂ) :=
  (isCocomplete_congr (s4_2_lieEquiv_c44 ℂ)).mpr isCocomplete_c44_complex

/-- Over `ℝ`, `S4_2 ℝ` is cocomplete. -/
theorem isCocomplete_s4_2_real : IsCocomplete ℝ (S4_2 ℝ) :=
  (isCocomplete_congr (s4_2_lieEquiv_c44 ℝ)).mpr isCocomplete_c44_real

/-- Explicit Lie algebra isomorphism `S4_3 a b ≃ₗ⁅K⁆ C41 a b`. -/
def s4_3_lieEquiv_c41 {K : Type*} [Field K] (a b : K) : S4_3 a b ≃ₗ⁅K⁆ C41 a b :=
  almostAbelianLie_equiv_of_propSimilar (-1 : Kˣ) (LinearEquiv.refl K _) (by ext v i; simp)

/-- Over `ℂ`, `S4_3 a b` is cocomplete if and only if
`a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0`. -/
theorem isCocomplete_s4_3_iff_complex (a b : ℂ) :
    IsCocomplete ℂ (S4_3 a b) ↔ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 :=
  (isCocomplete_congr (s4_3_lieEquiv_c41 a b)).trans (isCocomplete_c41_iff_complex a b)

/-- Over `ℝ`, `S4_3 a b` is cocomplete if and only if
`a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0`. -/
theorem isCocomplete_s4_3_iff_real (a b : ℝ) :
    IsCocomplete ℝ (S4_3 a b) ↔ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ -1 ∧ b ≠ -1 ∧ a + b ≠ 0 :=
  (isCocomplete_congr (s4_3_lieEquiv_c41 a b)).trans (isCocomplete_c41_iff_real a b)

/-- Explicit Lie algebra isomorphism `S4_4 a ≃ₗ⁅K⁆ C42 a⁻¹` when `a ≠ 0`. -/
def s4_4_lieEquiv_c42_inv {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    S4_4 a ≃ₗ⁅K⁆ C42 a⁻¹ :=
  let Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun v ↦ ![v 1, a * v 2, v 0]
      invFun := fun v ↦ ![v 2, v 0, a⁻¹ * v 1]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ ha]
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ ha]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [smul_eq_mul, mul_left_comm] }
  almostAbelianLie_equiv_of_propSimilar (Units.mk0 (-a) (neg_ne_zero.mpr ha)) Φ
    (LinearMap.ext fun v ↦ by
      ext i; fin_cases i <;> simp [Φ, mul_add, mul_inv_cancel_left₀ ha, inv_mul_cancel_left₀ ha])

/-- Over `ℂ`, `S4_4 a` is cocomplete if and only if `a ≠ 0` and `a ≠ -1`. -/
theorem isCocomplete_s4_4_iff_complex (a : ℂ) : IsCocomplete ℂ (S4_4 a) ↔ a ≠ 0 ∧ a ≠ -1 := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨fun hcoc ↦ ?_, fun ⟨h0, _⟩ ↦ False.elim (h0 rfl)⟩
    rw [isCocomplete_almostAbelianLie_iff_complex, LinearMap.isUnit_iff_ker_eq_bot] at hcoc
    have hmem : (![0, 0, 1] : Fin 3 → ℂ) ∈ LinearMap.ker (-s44Op (0 : ℂ)) := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp
    rw [hcoc.1, Submodule.mem_bot] at hmem
    exact False.elim (one_ne_zero (congrFun hmem 2))
  · rw [isCocomplete_congr (s4_4_lieEquiv_c42_inv ha), isCocomplete_c42_iff_complex]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨ha, fun h1 ↦ h (by rw [h1, inv_neg, inv_one])⟩,
      fun ⟨_, h⟩ ↦ ⟨inv_ne_zero ha, fun h1 ↦ h (by rw [← inv_inv a, h1, inv_neg, inv_one])⟩⟩

/-- Over `ℝ`, `S4_4 a` is cocomplete if and only if `a ≠ 0` and `a ≠ -1`. -/
theorem isCocomplete_s4_4_iff_real (a : ℝ) : IsCocomplete ℝ (S4_4 a) ↔ a ≠ 0 ∧ a ≠ -1 := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨fun hcoc ↦ ?_, fun ⟨h0, _⟩ ↦ False.elim (h0 rfl)⟩
    rw [isCocomplete_almostAbelianLie_iff_real, LinearMap.isUnit_iff_ker_eq_bot] at hcoc
    have hmem : (![0, 0, 1] : Fin 3 → ℝ) ∈ LinearMap.ker (-s44Op (0 : ℝ)) := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp
    rw [hcoc.1, Submodule.mem_bot] at hmem
    exact False.elim (one_ne_zero (congrFun hmem 2))
  · rw [isCocomplete_congr (s4_4_lieEquiv_c42_inv ha), isCocomplete_c42_iff_real]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨ha, fun h1 ↦ h (by rw [h1, inv_neg, inv_one])⟩,
      fun ⟨_, h⟩ ↦ ⟨inv_ne_zero ha, fun h1 ↦ h (by rw [← inv_inv a, h1, inv_neg, inv_one])⟩⟩

/-- Explicit Lie algebra isomorphism `S4_5 a b ≃ₗ⁅ℝ⁆ R43 a b`. -/
noncomputable def s4_5_lieEquiv_r43 (a b : ℝ) : S4_5 a b ≃ₗ⁅ℝ⁆ R43 a b :=
  almostAbelianLie_equiv_of_propSimilar (-1 : ℝˣ) (LinearEquiv.refl ℝ _) (by ext v i; simp)

/-- `S4_5 a b` is cocomplete over `ℝ` if and only if `a ≠ 0` and `b ≠ 0`. -/
theorem isCocomplete_s4_5_iff (a b : ℝ) : IsCocomplete ℝ (S4_5 a b) ↔ a ≠ 0 ∧ b ≠ 0 :=
  (isCocomplete_congr (s4_5_lieEquiv_r43 a b)).trans (isCocomplete_r43_iff a b)

/-- Explicit Lie algebra isomorphism `S4_8 a ≃ₗ⁅K⁆ C41 (1 + a) a`. -/
def s4_8_lieEquiv_c41 {K : Type*} [Field K] (a : K) : S4_8 a ≃ₗ⁅K⁆ C41 (1 + a) a :=
  almostAbelianLie_equiv_of_propSimilar (-1 : Kˣ) (perm3Equiv ![1, 0, 2] ![1, 0, 2])
    (LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [perm3Equiv])

/-- Over `ℂ`, `S4_8 a` is cocomplete if and only if
`a ≠ 0 ∧ a ≠ -1 ∧ a ≠ -2 ∧ a ≠ -(2 : ℂ)⁻¹`. -/
theorem isCocomplete_s4_8_iff_complex (a : ℂ) :
    IsCocomplete ℂ (S4_8 a) ↔ a ≠ 0 ∧ a ≠ -1 ∧ a ≠ -2 ∧ a ≠ -(2 : ℂ)⁻¹ := by
  rw [isCocomplete_congr (s4_8_lieEquiv_c41 a), isCocomplete_c41_iff_complex]
  refine ⟨fun ⟨_, ha, h1a1, ha1, hsum⟩ ↦
      ⟨ha, ha1, fun h ↦ h1a1 (by linear_combination h),
        fun h ↦ hsum (by linear_combination 2 * h)⟩,
    fun ⟨ha, ha1, ha2, ha12⟩ ↦
      ⟨fun h ↦ ha1 (by linear_combination h), ha,
        fun h ↦ ha2 (by linear_combination h), ha1,
        fun h ↦ ha12 (by linear_combination (1 / 2 : ℂ) * h)⟩⟩

/-- Over `ℝ`, `S4_8 a` is cocomplete if and only if
`a ≠ 0 ∧ a ≠ -1 ∧ a ≠ -2 ∧ a ≠ -(2 : ℝ)⁻¹`. -/
theorem isCocomplete_s4_8_iff_real (a : ℝ) :
    IsCocomplete ℝ (S4_8 a) ↔ a ≠ 0 ∧ a ≠ -1 ∧ a ≠ -2 ∧ a ≠ -(2 : ℝ)⁻¹ := by
  rw [isCocomplete_congr (s4_8_lieEquiv_c41 a), isCocomplete_c41_iff_real]
  refine ⟨fun ⟨_, ha, h1a1, ha1, hsum⟩ ↦
      ⟨ha, ha1, fun h ↦ h1a1 (by linarith), fun h ↦ hsum (by linarith)⟩,
    fun ⟨ha, ha1, ha2, ha12⟩ ↦
      ⟨fun h ↦ ha1 (by linarith), ha, fun h ↦ ha2 (by linarith), ha1,
        fun h ↦ ha12 (by linarith)⟩⟩

/-- Explicit Lie algebra isomorphism `S4_9 a ≃ₗ⁅ℝ⁆ R43 (2 * a) a`. -/
noncomputable def s4_9_lieEquiv_r43 (a : ℝ) : S4_9 a ≃ₗ⁅ℝ⁆ R43 (2 * a) a :=
  almostAbelianLie_equiv_of_propSimilar (-1 : ℝˣ) (LinearEquiv.refl ℝ _)
    (by ext v i; fin_cases i <;> simp)

/-- `S4_9 a` is cocomplete over `ℝ` if and only if `a ≠ 0`. -/
theorem isCocomplete_s4_9_iff (a : ℝ) : IsCocomplete ℝ (S4_9 a) ↔ a ≠ 0 := by
  rw [isCocomplete_congr (s4_9_lieEquiv_r43 a), isCocomplete_r43_iff]
  exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨mul_ne_zero two_ne_zero ha, ha⟩⟩

/-- Explicit Lie algebra isomorphism `S4_10 K ≃ₗ⁅K⁆ C42 (2 : K)⁻¹` when `2 ≠ 0`. -/
def s4_10_lieEquiv_c42 (K : Type*) [Field K] [NeZero (2 : K)] : S4_10 K ≃ₗ⁅K⁆ C42 (2 : K)⁻¹ :=
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  let Φ : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
    { toFun := fun v ↦ ![v 0, v 1, 2 * v 2]
      invFun := fun v ↦ ![v 0, v 1, (2 : K)⁻¹ * v 2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ h2]
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp [mul_inv_cancel_left₀ h2]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp [smul_eq_mul, mul_left_comm] }
  almostAbelianLie_equiv_of_propSimilar (Units.mk0 (-2 : K) (neg_ne_zero.mpr h2)) Φ
    (LinearMap.ext fun v ↦ by
      ext i; fin_cases i <;> simp [Φ, mul_add, mul_inv_cancel_left₀ h2, inv_mul_cancel_left₀ h2])

/-- Over `ℂ`, `S4_10 ℂ` is cocomplete. -/
theorem isCocomplete_s4_10_complex : IsCocomplete ℂ (S4_10 ℂ) := by
  rw [isCocomplete_congr (s4_10_lieEquiv_c42 ℂ), isCocomplete_c42_iff_complex]
  norm_num

/-- Over `ℝ`, `S4_10 ℝ` is cocomplete. -/
theorem isCocomplete_s4_10_real : IsCocomplete ℝ (S4_10 ℝ) := by
  rw [isCocomplete_congr (s4_10_lieEquiv_c42 ℝ), isCocomplete_c42_iff_real]
  norm_num

end SolvableTable2

end Papers.arxiv_2511_12531
