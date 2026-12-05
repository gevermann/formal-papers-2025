module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Hashemi Sababe, "On Kernels and
   Covariance Structures in Hilbert Space Gaussian Processes", arXiv:2511.00142,
   https://arxiv.org/abs/2511.00142. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Preliminaries on Operator-Valued Kernels and Reproducing Kernel Hilbert Spaces

This module formalizes the foundational definitions and theorems on scalar-valued and
operator-valued positive definite kernels, reproducing kernel Hilbert spaces, orthonormal basis
expansions, induced scalar kernels, Kolmogorov–Aronszajn operator factorizations, and covariance
operators from Section 2 of Saeed Hashemi Sababe, *"On Kernels and Covariance Structures in
Hilbert Space Gaussian Processes"* (`arXiv:2511.00142v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_00142.IsOperatorPDKernel`,
  `Papers.arxiv_2511_00142.posSemidef_iff_isHermitian_and_fin_sum`,
  `Papers.arxiv_2511_00142.isOperatorPDKernel_iff_posSemidef`:
  finite-sum operator-valued positive definiteness and equivalence with `Matrix.PosSemidef`.
* `Papers.arxiv_2511_00142.ScalarRKHS`, `Papers.arxiv_2511_00142.scalarSection`,
  `Papers.arxiv_2511_00142.reproducing_scalarSection`,
  `Papers.arxiv_2511_00142.dense_span_scalarSection`,
  `Papers.arxiv_2511_00142.inner_sum_scalarSection`,
  `Papers.arxiv_2511_00142.inner_sum_scalarSection_real`:
  canonical scalar reproducing kernel Hilbert space and reproducing kernel sections.
* `Papers.arxiv_2511_00142.hasSum_hilbertBasis_rkhs_kernel`,
  `Papers.arxiv_2511_00142.rkhs_kernel_eq_tsum_hilbertBasis`,
  `Papers.arxiv_2511_00142.hasSum_hilbertBasis_scalarRKHS`,
  `Papers.arxiv_2511_00142.scalarRKHS_eq_tsum_hilbertBasis`,
  `Papers.arxiv_2511_00142.hasSum_hilbertBasis_scalarRKHS_real`,
  `Papers.arxiv_2511_00142.scalarRKHS_eq_tsum_hilbertBasis_real`,
  `Papers.arxiv_2511_00142.exists_complex_scalarRKHS_hilbertBasis_unconjugated_ne`:
  orthonormal basis expansions of reproducing kernels over `RCLike` and `ℝ`, together with a
  complex counterexample to the unconjugated formula.
* `Papers.arxiv_2511_00142.inducedScalarKernel`,
  `Papers.arxiv_2511_00142.posSemidef_inducedScalarKernel`,
  `Papers.arxiv_2511_00142.posSemidef_inducedScalarKernel_iff`:
  scalar kernel `((s, a), (t, b)) ↦ ⟪a, K s t b⟫` induced by an operator-valued kernel.
* `Papers.arxiv_2511_00142.InducedRKHS`, `Papers.arxiv_2511_00142.inducedSection`,
  `Papers.arxiv_2511_00142.dilationOp`,
  `Papers.arxiv_2511_00142.adjoint_dilationOp_comp_dilationOp`,
  `Papers.arxiv_2511_00142.dense_span_dilationOp`,
  `Papers.arxiv_2511_00142.exists_rkhs_factorization`,
  `Papers.arxiv_2511_00142.exists_rkhs_factorization_of_isOperatorPDKernel`:
  dilation operators `V_s : H →L[𝕜] InducedRKHS hK` and factorization `K(s, t) = V_s^* V_t`.
* `Papers.arxiv_2511_00142.covarianceOp`, `Papers.arxiv_2511_00142.rkhsCovarianceOp`,
  `Papers.arxiv_2511_00142.isSelfAdjoint_rkhsCovarianceOp`,
  `Papers.arxiv_2511_00142.isPositive_rkhsCovarianceOp`,
  `Papers.arxiv_2511_00142.isometry_dilationOp_of_diag_eq_one`,
  `Papers.arxiv_2511_00142.norm_dilationOp_of_diag_eq_one`,
  `Papers.arxiv_2511_00142.isIdempotentElem_rkhsCovarianceOp_of_diag_eq_one`,
  `Papers.arxiv_2511_00142.isometry_and_projection_of_diag_eq_one`:
  diagonal covariance operators and the normalized isometry/projection theorem.

## Source correspondence

* `Hashemi-PAFA-R1.tex`, Section 2 (`Preliminaries`, lines 70–131):
  - Definitions 2.1 & 2.4 (lines 74–79, 99–104): `IsOperatorPDKernel`,
    `posSemidef_iff_isHermitian_and_fin_sum`, `isOperatorPDKernel_iff_posSemidef`.
  - Definition 2.2 (lines 81–90): `ScalarRKHS`, `scalarSection`, `reproducing_scalarSection`,
    `dense_span_scalarSection`, `inner_sum_scalarSection`, `inner_sum_scalarSection_real`.
  - Theorem 2.3 (lines 92–97): `hasSum_hilbertBasis_rkhs_kernel`,
    `rkhs_kernel_eq_tsum_hilbertBasis`, `hasSum_hilbertBasis_scalarRKHS`,
    `scalarRKHS_eq_tsum_hilbertBasis`, `hasSum_hilbertBasis_scalarRKHS_real`,
    `scalarRKHS_eq_tsum_hilbertBasis_real`.
  - Definition 2.5 (lines 106–112): `inducedScalarKernel`, `posSemidef_inducedScalarKernel`,
    `posSemidef_inducedScalarKernel_iff`.
  - Theorem 2.6 (lines 114–119): `InducedRKHS`, `inducedSection`, `dilationOp`,
    `adjoint_dilationOp_comp_dilationOp`, `exists_rkhs_factorization`,
    `exists_rkhs_factorization_of_isOperatorPDKernel`.
  - Definition 2.7 (lines 121–126): `covarianceOp`, `rkhsCovarianceOp`.
  - Theorem 2.8 (lines 128–130): `isSelfAdjoint_rkhsCovarianceOp`, `isPositive_rkhsCovarianceOp`,
    `isometry_dilationOp_of_diag_eq_one`, `norm_dilationOp_of_diag_eq_one`,
    `isIdempotentElem_rkhsCovarianceOp_of_diag_eq_one`,
    `isometry_and_projection_of_diag_eq_one`,
    `isometry_and_projection_of_isOperatorPDKernel`.

## Formalization Notes

* Section 2, Theorem 2.3 (eq. 95, lines 92–97 of `arXiv:2511.00142v1`): for a complex-valued
  reproducing kernel Hilbert space (`Definition 2.2`, $K : S \times S \to \mathbb{C}$), the
  displayed expansion $K(x, y) = \sum_i \phi_i(x)\phi_i(y)$ omits complex conjugation on the
  second factor (and similarly eq. 84 omits $\overline{c_i}$ on the left scalar in the
  sesquilinear inner product). Over $\mathbb{R}$ the unconjugated formula holds verbatim
  (`scalarRKHS_eq_tsum_hilbertBasis_real`); over $\mathbb{C}$ the sharp expansion is
  $K(x, y) = \sum_i \phi_i(x)\overline{\phi_i(y)}$ (`scalarRKHS_eq_tsum_hilbertBasis`), while
  `exists_complex_scalarRKHS_hilbertBasis_unconjugated_ne` exhibits $K \equiv 1$ on $S = \{*\}$
  with orthonormal basis $\phi_* = i K(\cdot, *)$ where $\phi_*(*)\phi_*(*) = -1 \neq 1 = K(*, *)$.
-/

public section

open ComplexConjugate ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder

namespace Papers.arxiv_2511_00142

universe u v w

/-! ### 1. Operator-Valued Positive Definite Kernels -/

section OperatorPDKernel

/-- An operator-valued kernel `K : S → S → (H →L[ℂ] H)` on a complex Hilbert space `H` is
positive definite if every finite quadratic form `∑ i, ∑ j, ⟪a i, K (s i) (s j) (a j)⟫_ℂ` is
nonnegative in the complex order (real with nonnegative real part). -/
def IsOperatorPDKernel {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : S → S → (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ

/-- Explicit unfolding of `IsOperatorPDKernel`. -/
theorem isOperatorPDKernel_def {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : S → S → (H →L[ℂ] H)) :
    IsOperatorPDKernel K =
      ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ := by
  rfl

/-- Logical characterization of `IsOperatorPDKernel` in terms of finite vector families. -/
@[grind =]
theorem isOperatorPDKernel_iff {S H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : S → S → (H →L[ℂ] H)} :
    IsOperatorPDKernel K ↔
      ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ := by
  rfl

/-- Biadditive finitely supported quadratic pairing `(u, v) ↦ ∑_{x, x'} ⟪u x, K x x' (v x')⟫_𝕜`
used to bridge finite `Fin n` families (allowing repeated points) and `S →₀ H`. -/
private noncomputable def finsuppKernelPairing {𝕜 S H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (K : Matrix S S (H →L[𝕜] H)) :
    (S →₀ H) →+ (S →₀ H) →+ 𝕜 where
  toFun u :=
    { toFun := fun w₀ ↦ u.sum fun x w ↦ w₀.sum fun x' w' ↦ ⟪w, K x x' w'⟫_𝕜
      map_zero' := by simp
      map_add' := fun v₁ v₂ ↦ by
        have h_inner (x : S) (w : H) :
            (v₁ + v₂).sum (fun x' w' ↦ ⟪w, K x x' w'⟫_𝕜) =
              (v₁.sum fun x' w' ↦ ⟪w, K x x' w'⟫_𝕜) +
                (v₂.sum fun x' w' ↦ ⟪w, K x x' w'⟫_𝕜) :=
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, inner_add_right])
        simp_rw [h_inner]
        simp only [Finsupp.sum, Finset.sum_add_distrib] }
  map_zero' := AddMonoidHom.ext fun _ ↦ by simp
  map_add' u₁ u₂ := AddMonoidHom.ext fun w₀ ↦ by
    change (u₁ + u₂).sum (fun x w ↦ w₀.sum fun x' w' ↦ ⟪w, K x x' w'⟫_𝕜) =
      (u₁.sum fun x w ↦ w₀.sum fun x' w' ↦ ⟪w, K x x' w'⟫_𝕜) +
        (u₂.sum fun x w ↦ w₀.sum fun x' w' ↦ ⟪w, K x x' w'⟫_𝕜)
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun x w₁ w₂ ↦ ?_
    simp only [Finsupp.sum, inner_add_left, Finset.sum_add_distrib]

private theorem finsuppKernelPairing_single {𝕜 S H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (K : Matrix S S (H →L[𝕜] H))
    (x x' : S) (w w' : H) :
    finsuppKernelPairing K (Finsupp.single x w) (Finsupp.single x' w') = ⟪w, K x x' w'⟫_𝕜 := by
  change (Finsupp.single x w).sum (fun y u ↦ (Finsupp.single x' w').sum
    fun y' u' ↦ ⟪u, K y y' u'⟫_𝕜) = ⟪w, K x x' w'⟫_𝕜
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private theorem addMonoidHom_sum_apply {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (I : Finset ι) (g : ι → α →+ β) (a : α) :
    (∑ i ∈ I, g i) a = ∑ i ∈ I, g i a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert _ _ hni ih => simp [Finset.sum_insert hni, ih]

/-- Finite-sum characterization of operator-valued positive semidefinite kernels over `𝕜`:
`K.PosSemidef` holds if and only if `K` is Hermitian (`K t s† = K s t`) and all finite sums
`∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_𝕜` have nonnegative real part. -/
theorem posSemidef_iff_isHermitian_and_fin_sum {𝕜 S H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {K : Matrix S S (H →L[𝕜] H)} :
    K.PosSemidef ↔ K.IsHermitian ∧
      ∀ (n : ℕ) (s : Fin n → S) (a : Fin n → H),
        0 ≤ RCLike.re (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_𝕜) := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine and_congr_right fun hHerm ↦ ?_
  have hadj (x x' : S) (w w' : H) : ⟪K x' x w, w'⟫_𝕜 = ⟪w, K x x' w'⟫_𝕜 := by
    have hKxx' : (K x' x).adjoint = K x x' := hHerm.apply x x'
    rw [← ContinuousLinearMap.adjoint_inner_right, hKxx']
  constructor
  · intro hvv n s a
    let vv : S →₀ H := ∑ i : Fin n, Finsupp.single (s i) (a i)
    have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪K x' x w, w'⟫_𝕜) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_𝕜 := by
      simp_rw [hadj]
      change finsuppKernelPairing K vv vv = _
      dsimp only [vv]
      rw [map_sum, Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, addMonoidHom_sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ finsuppKernelPairing_single K (s i) (s j) (a i) (a j)
    simpa only [hsum] using hvv vv
  · intro hfin vv
    let e : Fin vv.support.card ≃ vv.support := vv.support.equivFin.symm
    let s : Fin vv.support.card → S := fun i ↦ (e i : S)
    let a : Fin vv.support.card → H := fun i ↦ vv (e i)
    have hsum : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪K x' x w, w'⟫_𝕜) =
        ∑ i : Fin vv.support.card, ∑ j : Fin vv.support.card, ⟪a i, K (s i) (s j) (a j)⟫_𝕜 := by
      simp_rw [hadj, Finsupp.sum]
      rw [← Finset.sum_coe_sort vv.support, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort vv.support, ← e.sum_comp]
    rw [hsum]
    exact hfin vv.support.card s a

/-- Over a complex Hilbert space `H`, `IsOperatorPDKernel K` is equivalent to
`(Matrix.of K).PosSemidef`: complex order nonnegativity on finite sums automatically forces
Hermitian symmetry `K t s† = K s t` via polarization on `Fin 1` and `Fin 2`. -/
@[simp]
theorem isOperatorPDKernel_iff_posSemidef {S H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : S → S → (H →L[ℂ] H)} :
    IsOperatorPDKernel K ↔ (Matrix.of K).PosSemidef := by
  rw [posSemidef_iff_isHermitian_and_fin_sum]
  constructor
  · intro hK
    refine ⟨?_, fun n s a ↦ (RCLike.nonneg_iff.mp (hK n s a)).1⟩
    have hdiag (x : S) (w : H) : conj ⟪w, K x x w⟫_ℂ = ⟪w, K x x w⟫_ℂ := by
      have h1 := hK 1 (fun _ ↦ x) (fun _ ↦ w)
      simp only [Fin.sum_univ_one] at h1
      exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp h1).2.symm
    ext x y v₀
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_eq_adjoint]
    refine ext_inner_left ℂ fun u ↦ ?_
    -- Polarize `Q c` on `s = ![x, y]` and `a = ![u, c • v₀]` for `c = 1` and `c = Complex.I`.
    have hpol (c : ℂ) :
        c * (⟪u, K x y v₀⟫_ℂ - conj ⟪v₀, K y x u⟫_ℂ) =
          conj (c * (⟪u, K x y v₀⟫_ℂ - conj ⟪v₀, K y x u⟫_ℂ)) := by
      have h2 := hK 2 ![x, y] ![u, c • v₀]
      have him := Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp h2).2.symm
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
        hdiag x u, hdiag y (c • v₀)] at him
      simp only [map_smul, inner_smul_right, inner_smul_left, map_mul,
        starRingEnd_self_apply] at him
      simp only [map_mul, map_sub, starRingEnd_self_apply]
      linear_combination him.symm
    set δ : ℂ := ⟪u, K x y v₀⟫_ℂ - conj ⟪v₀, K y x u⟫_ℂ
    have h1 := hpol 1
    have hI := hpol Complex.I
    simp only [one_mul, map_mul, Complex.conj_I] at h1 hI
    have hδ : δ = 0 := by
      rw [← h1] at hI
      have h2I : (2 * Complex.I) * δ = 0 := by linear_combination hI
      exact (mul_eq_zero.mp h2I).resolve_left (by norm_num [Complex.ext_iff])
    have hEq : ⟪u, K x y v₀⟫_ℂ = conj ⟪v₀, K y x u⟫_ℂ := sub_eq_zero.mp hδ
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (K y x u) v₀, hEq]
  · rintro ⟨hHerm, hfin⟩ n s a
    let z : ℂ := ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ
    have hconj : conj z = z := by
      simp only [z, map_sum, inner_conj_symm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hadj : (K (s j) (s i)).adjoint = K (s i) (s j) := hHerm.apply (s i) (s j)
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
    rw [Complex.nonneg_iff]
    exact ⟨hfin n s a, (Complex.conj_eq_iff_im.mp hconj).symm⟩

end OperatorPDKernel

/-! ### 2. Scalar Reproducing Kernel Hilbert Space -/

section ScalarRKHS

variable {𝕜 S : Type*} [RCLike 𝕜] {K : S → S → 𝕜}

/-- Scalar reproducing kernel Hilbert space `H_K` associated with a positive semidefinite scalar
kernel `K : S → S → 𝕜`, realized via the canonical Kolmogorov–Moore completion. -/
noncomputable abbrev ScalarRKHS (hK : Matrix.PosSemidef K) :=
  Matrix.PosSemidef.KolmogorovSpace hK

/-- Canonical reproducing kernel section `y ↦ K(·, y)` in `ScalarRKHS hK`. -/
noncomputable def scalarSection (hK : Matrix.PosSemidef K) (y : S) : ScalarRKHS hK :=
  RKHS.kerFun (ScalarRKHS hK) y 1

/-- Explicit unfolding of `scalarSection` as `RKHS.kerFun (ScalarRKHS hK) y 1`. -/
theorem scalarSection_def (hK : Matrix.PosSemidef K) (y : S) :
    scalarSection hK y = RKHS.kerFun (ScalarRKHS hK) y 1 := by
  rfl

/-- Evaluating the reproducing kernel of `ScalarRKHS hK` at `1` recovers `K x y`. -/
theorem kernel_scalarRKHS_apply_one (hK : Matrix.PosSemidef K) (x y : S) :
    RKHS.kernel (ScalarRKHS hK) x y 1 = K x y := by
  simp

/-- Pointwise evaluation of a kernel section: `scalarSection hK y x = K x y`. -/
@[simp, grind =]
theorem scalarSection_apply (hK : Matrix.PosSemidef K) (y x : S) :
    scalarSection hK y x = K x y := by
  rw [scalarSection_def, RKHS.kerFun_apply, kernel_scalarRKHS_apply_one]

/-- Reproducing property in `ScalarRKHS hK`: `ϕ x = ⟪scalarSection hK x, ϕ⟫_𝕜`. -/
theorem reproducing_scalarSection (hK : Matrix.PosSemidef K) (x : S) (ϕ : ScalarRKHS hK) :
    ϕ x = ⟪scalarSection hK x, ϕ⟫_𝕜 := by
  rw [scalarSection_def, RKHS.kerFun_inner, RCLike.inner_apply', map_one, one_mul]

/-- Inner product of canonical kernel sections:
`⟪scalarSection hK x, scalarSection hK y⟫_𝕜 = K x y`. -/
@[simp]
theorem inner_scalarSection (hK : Matrix.PosSemidef K) (x y : S) :
    ⟪scalarSection hK x, scalarSection hK y⟫_𝕜 = K x y := by
  rw [← reproducing_scalarSection, scalarSection_apply]

/-- Squared norm of a canonical kernel section: `‖scalarSection hK x‖ ^ 2 = re (K x x)`. -/
@[simp]
theorem norm_scalarSection_sq (hK : Matrix.PosSemidef K) (x : S) :
    ‖scalarSection hK x‖ ^ 2 = RCLike.re (K x x) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_scalarSection]

/-- Squared distance between two canonical kernel sections in `ScalarRKHS hK`. -/
theorem norm_scalarSection_sub_sq (hK : Matrix.PosSemidef K) (x y : S) :
    ‖scalarSection hK x - scalarSection hK y‖ ^ 2 =
      RCLike.re (K x x) - 2 * RCLike.re (K x y) + RCLike.re (K y y) := by
  rw [norm_sub_sq (𝕜 := 𝕜), norm_scalarSection_sq, norm_scalarSection_sq, inner_scalarSection]

/-- The linear span of the canonical kernel sections `scalarSection hK y` is dense in
`ScalarRKHS hK`. -/
theorem dense_span_scalarSection (hK : Matrix.PosSemidef K) :
    (Submodule.span 𝕜 (Set.range (scalarSection hK))).topologicalClosure = ⊤ := by
  have hspan :
      Submodule.span 𝕜 {f | ∃ (y : S) (z : 𝕜), RKHS.kerFun (ScalarRKHS hK) y z = f} =
        Submodule.span 𝕜 (Set.range (scalarSection hK)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro f ⟨y, z, rfl⟩
      have hsmul : RKHS.kerFun (ScalarRKHS hK) y z = z • scalarSection hK y := by
        rw [scalarSection_def, ← map_smul, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨y, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro f ⟨y, rfl⟩
      exact Submodule.subset_span ⟨y, 1, rfl⟩
  have hdense := RKHS.kerFun_dense (ScalarRKHS hK)
  rwa [hspan] at hdense

/-- Sesquilinear inner product of finite linear combinations of kernel sections over `𝕜`. -/
theorem inner_sum_scalarSection {ι₁ ι₂ : Type*} (hK : Matrix.PosSemidef K)
    (I : Finset ι₁) (J : Finset ι₂) (c : ι₁ → 𝕜) (x : ι₁ → S) (d : ι₂ → 𝕜) (y : ι₂ → S) :
    ⟪∑ i ∈ I, c i • scalarSection hK (x i), ∑ j ∈ J, d j • scalarSection hK (y j)⟫_𝕜 =
      ∑ i ∈ I, ∑ j ∈ J, star (c i) * d j * K (x i) (y j) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_scalarSection, RCLike.star_def, mul_assoc]

/-- Real bilinear inner product of finite linear combinations of kernel sections over `ℝ`. -/
theorem inner_sum_scalarSection_real {S ι₁ ι₂ : Type*} {K : S → S → ℝ}
    (hK : Matrix.PosSemidef K) (I : Finset ι₁) (J : Finset ι₂)
    (c : ι₁ → ℝ) (x : ι₁ → S) (d : ι₂ → ℝ) (y : ι₂ → S) :
    ⟪∑ i ∈ I, c i • scalarSection hK (x i), ∑ j ∈ J, d j • scalarSection hK (y j)⟫_ℝ =
      ∑ i ∈ I, ∑ j ∈ J, c i * d j * K (x i) (y j) := by
  simpa only [star_trivial] using inner_sum_scalarSection hK I J c x d y

end ScalarRKHS

/-! ### 3. RKHS Orthonormal Basis Expansion & Complex Counterexample -/

section OrthonormalBasisExpansion

/-- Unconditional convergence of the orthonormal basis kernel series `∑_i b_i(x) * star(b_i(y))`
for any scalar reproducing kernel Hilbert space `H_K` over `𝕜`. -/
theorem hasSum_hilbertBasis_rkhs_kernel {𝕜 S H_K ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_K] [InnerProductSpace 𝕜 H_K] [RKHS 𝕜 H_K S 𝕜] [CompleteSpace H_K]
    (b : HilbertBasis ι 𝕜 H_K) (x y : S) :
    HasSum (fun i ↦ b i x * star (b i y)) (RKHS.kernel H_K x y 1) := by
  have hparseval := b.hasSum_inner_mul_inner (RKHS.kerFun H_K x 1) (RKHS.kerFun H_K y 1)
  have hval : ⟪RKHS.kerFun H_K x 1, RKHS.kerFun H_K y 1⟫_𝕜 = RKHS.kernel H_K x y 1 := by
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply, RCLike.inner_apply', map_one, one_mul]
  rw [hval] at hparseval
  refine hparseval.congr_fun fun i ↦ ?_
  rw [RKHS.kerFun_inner, RKHS.inner_kerFun, RCLike.inner_apply', RCLike.inner_apply',
    map_one, one_mul, mul_one, RCLike.star_def]

/-- Pointwise `tsum` expansion `RKHS.kernel H_K x y 1 = ∑' i, b i x * star (b i y)` for any
orthonormal Hilbert basis `b` of a scalar reproducing kernel Hilbert space `H_K`. -/
theorem rkhs_kernel_eq_tsum_hilbertBasis {𝕜 S H_K ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H_K] [InnerProductSpace 𝕜 H_K] [RKHS 𝕜 H_K S 𝕜] [CompleteSpace H_K]
    (b : HilbertBasis ι 𝕜 H_K) (x y : S) :
    RKHS.kernel H_K x y 1 = ∑' i, b i x * star (b i y) :=
  (hasSum_hilbertBasis_rkhs_kernel b x y).tsum_eq.symm

/-- Unconditional convergence of `∑_i b_i(x) * star(b_i(y))` to `K x y` for any Hilbert basis `b`
of `ScalarRKHS hK`. -/
theorem hasSum_hilbertBasis_scalarRKHS {𝕜 S ι : Type*} [RCLike 𝕜] {K : S → S → 𝕜}
    (hK : Matrix.PosSemidef K) (b : HilbertBasis ι 𝕜 (ScalarRKHS hK)) (x y : S) :
    HasSum (fun i ↦ b i x * star (b i y)) (K x y) := by
  simpa only [kernel_scalarRKHS_apply_one] using hasSum_hilbertBasis_rkhs_kernel b x y

/-- Pointwise `tsum` expansion `K x y = ∑' i, b i x * star (b i y)` in `ScalarRKHS hK`. -/
theorem scalarRKHS_eq_tsum_hilbertBasis {𝕜 S ι : Type*} [RCLike 𝕜] {K : S → S → 𝕜}
    (hK : Matrix.PosSemidef K) (b : HilbertBasis ι 𝕜 (ScalarRKHS hK)) (x y : S) :
    K x y = ∑' i, b i x * star (b i y) :=
  (hasSum_hilbertBasis_scalarRKHS hK b x y).tsum_eq.symm

/-- Real specialization: for `K : S → S → ℝ` positive semidefinite and any Hilbert basis `b` of
`ScalarRKHS hK`, `∑_i b_i(x) * b_i(y)` converges unconditionally to `K x y`. -/
theorem hasSum_hilbertBasis_scalarRKHS_real {S ι : Type*} {K : S → S → ℝ}
    (hK : Matrix.PosSemidef K) (b : HilbertBasis ι ℝ (ScalarRKHS hK)) (x y : S) :
    HasSum (fun i ↦ b i x * b i y) (K x y) := by
  simpa only [star_trivial] using hasSum_hilbertBasis_scalarRKHS hK b x y

/-- Real specialization: `K x y = ∑' i, b i x * b i y` for any Hilbert basis `b` of
`ScalarRKHS hK`. -/
theorem scalarRKHS_eq_tsum_hilbertBasis_real {S ι : Type*} {K : S → S → ℝ}
    (hK : Matrix.PosSemidef K) (b : HilbertBasis ι ℝ (ScalarRKHS hK)) (x y : S) :
    K x y = ∑' i, b i x * b i y :=
  (hasSum_hilbertBasis_scalarRKHS_real hK b x y).tsum_eq.symm

/-- Over `ℂ`, omitting conjugation on the second factor in the orthonormal basis expansion fails:
on `Unit` with constant positive semidefinite kernel `K _ _ = 1`, the vector
`Complex.I • scalarSection hK ()` forms an orthonormal basis `b` of `ScalarRKHS hK` for which
`∑ i : Unit, b i () * b i () = -1 ≠ 1 = K () ()`. -/
theorem exists_complex_scalarRKHS_hilbertBasis_unconjugated_ne :
    ∃ (K : Unit → Unit → ℂ) (hK : Matrix.PosSemidef K)
      (b : HilbertBasis Unit ℂ (ScalarRKHS hK)),
      K = (fun _ _ ↦ 1) ∧
      (∑ i : Unit, b i () * b i ()) ≠ K () () ∧
      (∑' i : Unit, b i () * b i ()) ≠ K () () := by
  let K : Unit → Unit → ℂ := fun _ _ ↦ 1
  have hK : Matrix.PosSemidef K := TauCeti.posSemidef_const_one
  let v : Unit → ScalarRKHS hK := fun _ ↦ Complex.I • scalarSection hK ()
  have hv : Orthonormal ℂ v := by
    have hsq : ‖scalarSection hK ()‖ ^ 2 = 1 := by simp [K]
    have hnorm : ‖scalarSection hK ()‖ = 1 := by
      nlinarith [norm_nonneg (scalarSection hK ())]
    refine ⟨fun _ ↦ ?_, fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    simp [v, norm_smul, hnorm]
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [← dense_span_scalarSection hK]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro f ⟨⟨⟩, rfl⟩
    have hmem : v () ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨(), rfl⟩
    have hsmul := Submodule.smul_mem (Submodule.span ℂ (Set.range v)) (-Complex.I) hmem
    have hv_eq : (-Complex.I) • v () = scalarSection hK () := by
      simp [v, smul_smul]
    rwa [hv_eq] at hsmul
  let b : HilbertBasis Unit ℂ (ScalarRKHS hK) := HilbertBasis.mk hv hsp
  have hb_eval : b () () = Complex.I := by
    change (HilbertBasis.mk hv hsp) () () = Complex.I
    rw [HilbertBasis.coe_mk]
    simp [v, K]
  have hne : (∑ i : Unit, b i () * b i ()) ≠ K () () := by
    rw [Fintype.sum_unique, hb_eval]
    norm_num [K]
  refine ⟨K, hK, b, rfl, hne, ?_⟩
  rwa [tsum_fintype]

end OrthonormalBasisExpansion

/-! ### 4. Induced Scalar Kernel -/

section InducedScalarKernel

/-- Scalar-valued kernel `((s, a), (t, b)) ↦ ⟪a, K s t b⟫_𝕜` on `S × H` induced by an
operator-valued kernel `K : Matrix S S (H →L[𝕜] H)`. -/
def inducedScalarKernel {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (K : Matrix S S (H →L[𝕜] H)) (p q : S × H) : 𝕜 :=
  ⟪p.2, K p.1 q.1 q.2⟫_𝕜

/-- Explicit unfolding of `inducedScalarKernel` on pairs `p, q : S × H`. -/
theorem inducedScalarKernel_def {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (K : Matrix S S (H →L[𝕜] H)) (p q : S × H) :
    inducedScalarKernel K p q = ⟪p.2, K p.1 q.1 q.2⟫_𝕜 := by
  rfl

/-- Evaluation of `inducedScalarKernel` on explicit pairs `(s, a)` and `(t, b)`. -/
@[simp, grind =]
theorem inducedScalarKernel_apply {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (K : Matrix S S (H →L[𝕜] H)) (s t : S) (a b : H) :
    inducedScalarKernel K (s, a) (t, b) = ⟪a, K s t b⟫_𝕜 := by
  rfl

/-- The induced scalar kernel on `S × H` is positive semidefinite if and only if the operator
kernel `K` is positive semidefinite. -/
@[simp]
theorem posSemidef_inducedScalarKernel_iff {𝕜 S H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {K : Matrix S S (H →L[𝕜] H)} :
    Matrix.PosSemidef (inducedScalarKernel K) ↔ K.PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel]
  have hherm_iff : (Matrix.of (inducedScalarKernel K)).IsHermitian ↔ K.IsHermitian := by
    constructor
    · intro hh
      ext s t b
      rw [Matrix.conjTranspose_apply, star_eq_adjoint]
      refine ext_inner_left 𝕜 fun a ↦ ?_
      have hpq := hh.apply (s, a) (t, b)
      simp only [Matrix.of_apply, inducedScalarKernel_apply,
        RCLike.star_def, inner_conj_symm] at hpq
      rw [ContinuousLinearMap.adjoint_inner_right, hpq]
    · intro hh
      ext ⟨s, a⟩ ⟨t, b⟩
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, inducedScalarKernel_apply,
        RCLike.star_def, inner_conj_symm]
      have hadj : (K t s).adjoint = K s t := hh.apply s t
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  constructor
  · intro hpsd
    have hK_herm : K.IsHermitian := hherm_iff.mp hpsd.isHermitian
    refine ⟨hK_herm, fun f ↦ ?_⟩
    have hre := (RCLike.nonneg_iff.mp (hpsd.2 f)).1
    have hterm (p q : S × H) (zp zq : 𝕜) :
        star zp * inducedScalarKernel K p q * zq =
          conj zp * zq * ⟪K q.1 p.1 p.2, q.2⟫_𝕜 := by
      have hadj : (K q.1 p.1).adjoint = K p.1 q.1 := hK_herm.apply p.1 q.1
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inducedScalarKernel_def,
        RCLike.star_def]
      ring
    simpa only [Matrix.of_apply, hterm] using hre
  · rintro ⟨hK_herm, hre⟩
    have hind_herm : (Matrix.of (inducedScalarKernel K)).IsHermitian := hherm_iff.mpr hK_herm
    refine ⟨hind_herm, fun f ↦ ?_⟩
    let z : 𝕜 := f.sum fun p zp ↦ f.sum fun q zq ↦ star zp * inducedScalarKernel K p q * zq
    have hconj : conj z = z := by
      simp only [z, map_finsuppSum, map_mul, RCLike.star_def, starRingEnd_self_apply]
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun p zp ↦ Finsupp.sum_congr fun q zq ↦ ?_
      have hpq : conj (inducedScalarKernel K q p) = inducedScalarKernel K p q := by
        simpa only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def] using
          hind_herm.apply p q
      rw [hpq]
      ring
    have hterm (p q : S × H) (zp zq : 𝕜) :
        star zp * inducedScalarKernel K p q * zq =
          conj zp * zq * ⟪K q.1 p.1 p.2, q.2⟫_𝕜 := by
      have hadj : (K q.1 p.1).adjoint = K p.1 q.1 := hK_herm.apply p.1 q.1
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inducedScalarKernel_def,
        RCLike.star_def]
      ring
    have hz_re : 0 ≤ RCLike.re z := by
      simpa only [z, hterm] using hre f
    exact RCLike.nonneg_iff.mpr ⟨hz_re, RCLike.conj_eq_iff_im.mp hconj⟩

/-- If an operator-valued kernel `K` is positive semidefinite, then its induced scalar kernel
`inducedScalarKernel K` on `S × H` is positive semidefinite. -/
theorem posSemidef_inducedScalarKernel {𝕜 S H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {K : Matrix S S (H →L[𝕜] H)} (hK : K.PosSemidef) :
    Matrix.PosSemidef (inducedScalarKernel K) :=
  posSemidef_inducedScalarKernel_iff.mpr hK

end InducedScalarKernel

/-! ### 5. Factorization Property & Dilation Operators -/

section DilationAndFactorization

variable {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {K : Matrix S S (H →L[𝕜] H)}

/-- Scalar reproducing kernel Hilbert space `H_{\tilde{K}}` of functions on `S × H` attached to a
positive semidefinite operator-valued kernel `K`. -/
noncomputable abbrev InducedRKHS (hK : K.PosSemidef) :=
  ScalarRKHS (posSemidef_inducedScalarKernel hK)

/-- Canonical section `inducedSection hK s a = \tilde{K}(·, (s, a))` in `InducedRKHS hK`. -/
noncomputable def inducedSection (hK : K.PosSemidef) (s : S) (a : H) : InducedRKHS hK :=
  scalarSection (posSemidef_inducedScalarKernel hK) (s, a)

/-- Explicit unfolding of `inducedSection` in terms of `scalarSection`. -/
theorem inducedSection_def (hK : K.PosSemidef) (s : S) (a : H) :
    inducedSection hK s a = scalarSection (posSemidef_inducedScalarKernel hK) (s, a) := by
  rfl

/-- Pointwise evaluation of `inducedSection`: `inducedSection hK s a (t, b) = ⟪b, K t s a⟫_𝕜`. -/
@[simp, grind =]
theorem inducedSection_eval (hK : K.PosSemidef) (s t : S) (a b : H) :
    inducedSection hK s a (t, b) = ⟪b, K t s a⟫_𝕜 := by
  rw [inducedSection_def, scalarSection_apply, inducedScalarKernel_apply]

/-- Inner product of induced sections:
`⟪inducedSection hK s a, inducedSection hK t b⟫_𝕜 = ⟪a, K s t b⟫_𝕜`. -/
@[simp]
theorem inner_inducedSection (hK : K.PosSemidef) (s t : S) (a b : H) :
    ⟪inducedSection hK s a, inducedSection hK t b⟫_𝕜 = ⟪a, K s t b⟫_𝕜 := by
  rw [inducedSection_def, inducedSection_def, inner_scalarSection, inducedScalarKernel_apply]

/-- Squared norm of an induced section: `‖inducedSection hK s a‖ ^ 2 = re ⟪a, K s s a⟫_𝕜`. -/
@[simp]
theorem norm_inducedSection_sq (hK : K.PosSemidef) (s : S) (a : H) :
    ‖inducedSection hK s a‖ ^ 2 = RCLike.re ⟪a, K s s a⟫_𝕜 := by
  rw [inducedSection_def, norm_scalarSection_sq, inducedScalarKernel_apply]

/-- Squared distance between two induced sections in `InducedRKHS hK`. -/
theorem norm_inducedSection_sub_sq (hK : K.PosSemidef) (s t : S) (a b : H) :
    ‖inducedSection hK s a - inducedSection hK t b‖ ^ 2 =
      RCLike.re ⟪a, K s s a⟫_𝕜 - 2 * RCLike.re ⟪a, K s t b⟫_𝕜 + RCLike.re ⟪b, K t t b⟫_𝕜 := by
  rw [inducedSection_def, inducedSection_def, norm_scalarSection_sub_sq]
  simp only [inducedScalarKernel_apply]

/-- Reproducing property in `InducedRKHS hK`: `f (s, a) = ⟪inducedSection hK s a, f⟫_𝕜`. -/
theorem reproducing_inducedSection (hK : K.PosSemidef) (s : S) (a : H) (f : InducedRKHS hK) :
    f (s, a) = ⟪inducedSection hK s a, f⟫_𝕜 :=
  reproducing_scalarSection (posSemidef_inducedScalarKernel hK) (s, a) f

/-- `inducedSection hK s` maps `0` to `0`. -/
@[simp]
theorem inducedSection_zero (hK : K.PosSemidef) (s : S) :
    inducedSection hK s 0 = 0 := by
  refine RKHS.ext fun ⟨t, b⟩ ↦ ?_
  simp

/-- `inducedSection hK s` is additive in the vector argument. -/
theorem inducedSection_add (hK : K.PosSemidef) (s : S) (a₁ a₂ : H) :
    inducedSection hK s (a₁ + a₂) = inducedSection hK s a₁ + inducedSection hK s a₂ := by
  refine RKHS.ext fun ⟨t, b⟩ ↦ ?_
  simp [map_add, inner_add_right]

/-- `inducedSection hK s` is `𝕜`-homogeneous in the vector argument. -/
theorem inducedSection_smul (hK : K.PosSemidef) (s : S) (c : 𝕜) (a : H) :
    inducedSection hK s (c • a) = c • inducedSection hK s a := by
  refine RKHS.ext fun ⟨t, b⟩ ↦ ?_
  simp [map_smul, inner_smul_right]

private noncomputable def dilationLinearMap (hK : K.PosSemidef) (s : S) :
    H →ₗ[𝕜] InducedRKHS hK where
  toFun := inducedSection hK s
  map_add' := inducedSection_add hK s
  map_smul' := inducedSection_smul hK s

private theorem norm_inducedSection_le (hK : K.PosSemidef) (s : S) (a : H) :
    ‖inducedSection hK s a‖ ≤ Real.sqrt ‖K s s‖ * ‖a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_inducedSection_sq, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc RCLike.re ⟪a, K s s a⟫_𝕜
      ≤ ‖⟪a, K s s a⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖a‖ * ‖K s s a‖ := norm_inner_le_norm a (K s s a)
    _ ≤ ‖a‖ * (‖K s s‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left ((K s s).le_opNorm a) (norm_nonneg a)
    _ = ‖K s s‖ * ‖a‖ ^ 2 := by ring

/-- Bounded linear dilation operator `V_s : H →L[𝕜] InducedRKHS hK` sending
`a ↦ \tilde{K}(·, (s, a))`. -/
noncomputable def dilationOp (hK : K.PosSemidef) (s : S) : H →L[𝕜] InducedRKHS hK :=
  (dilationLinearMap hK s).mkContinuous (Real.sqrt ‖K s s‖) (norm_inducedSection_le hK s)

/-- Explicit characterization of `dilationOp` on vectors. -/
theorem dilationOp_def (hK : K.PosSemidef) (s : S) :
    (dilationOp hK s : H → InducedRKHS hK) = inducedSection hK s := by
  rfl

/-- Applying `dilationOp hK s` to `a` produces `inducedSection hK s a`. -/
@[simp, grind =]
theorem dilationOp_apply (hK : K.PosSemidef) (s : S) (a : H) :
    dilationOp hK s a = inducedSection hK s a := by
  rfl

/-- Pointwise evaluation of `dilationOp hK s a` at `(t, b)`. -/
theorem dilationOp_eval (hK : K.PosSemidef) (s t : S) (a b : H) :
    dilationOp hK s a (t, b) = ⟪b, K t s a⟫_𝕜 := by
  simp

/-- Inner product of dilation images:
`⟪dilationOp hK s a, dilationOp hK t b⟫_𝕜 = ⟪a, K s t b⟫_𝕜`. -/
theorem inner_dilationOp (hK : K.PosSemidef) (s t : S) (a b : H) :
    ⟪dilationOp hK s a, dilationOp hK t b⟫_𝕜 = ⟪a, K s t b⟫_𝕜 := by
  simp

/-- Squared norm of `dilationOp hK s a`: `‖dilationOp hK s a‖ ^ 2 = re ⟪a, K s s a⟫_𝕜`. -/
theorem norm_dilationOp_sq (hK : K.PosSemidef) (s : S) (a : H) :
    ‖dilationOp hK s a‖ ^ 2 = RCLike.re ⟪a, K s s a⟫_𝕜 := by
  simp

/-- Squared distance between `dilationOp hK s a` and `dilationOp hK t b` in `InducedRKHS hK`. -/
theorem norm_dilationOp_sub_sq (hK : K.PosSemidef) (s t : S) (a b : H) :
    ‖dilationOp hK s a - dilationOp hK t b‖ ^ 2 =
      RCLike.re ⟪a, K s s a⟫_𝕜 - 2 * RCLike.re ⟪a, K s t b⟫_𝕜 + RCLike.re ⟪b, K t t b⟫_𝕜 :=
  norm_inducedSection_sub_sq hK s t a b

/-- Operator norm bound `‖dilationOp hK s‖ ≤ √‖K s s‖`. -/
theorem norm_dilationOp_le (hK : K.PosSemidef) (s : S) :
    ‖dilationOp hK s‖ ≤ Real.sqrt ‖K s s‖ :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) (norm_inducedSection_le hK s)

/-- Adjoint of `dilationOp hK s` evaluated on `inducedSection hK t b` equals `K s t b`. -/
@[simp]
theorem adjoint_dilationOp_inducedSection (hK : K.PosSemidef) (s t : S) (b : H) :
    (dilationOp hK s).adjoint (inducedSection hK t b) = K s t b := by
  refine ext_inner_left 𝕜 fun a ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, dilationOp_apply, inner_inducedSection]

/-- Adjoint of `dilationOp hK s` evaluated on `dilationOp hK t b` equals `K s t b`. -/
theorem adjoint_dilationOp_dilationOp (hK : K.PosSemidef) (s t : S) (b : H) :
    (dilationOp hK s).adjoint (dilationOp hK t b) = K s t b := by
  simp

/-- Pointwise evaluation of `(dilationOp hK s).adjoint f` via inner products:
`⟪a, (dilationOp hK s).adjoint f⟫_𝕜 = f (s, a)`. -/
theorem inner_adjoint_dilationOp (hK : K.PosSemidef) (s : S) (a : H) (f : InducedRKHS hK) :
    ⟪a, (dilationOp hK s).adjoint f⟫_𝕜 = f (s, a) := by
  rw [ContinuousLinearMap.adjoint_inner_right, dilationOp_apply, ← reproducing_inducedSection]

/-- **Kolmogorov–Aronszajn operator factorization**:
`(dilationOp hK s).adjoint ∘L dilationOp hK t = K s t`. -/
@[simp]
theorem adjoint_dilationOp_comp_dilationOp (hK : K.PosSemidef) (s t : S) :
    (dilationOp hK s).adjoint ∘L dilationOp hK t = K s t := by
  ext b
  simp

/-- The linear span of `{dilationOp hK s a | (s : S) (a : H)}` is dense in `InducedRKHS hK`. -/
theorem dense_span_dilationOp (hK : K.PosSemidef) :
    (Submodule.span 𝕜 {dilationOp hK s a | (s : S) (a : H)}).topologicalClosure = ⊤ := by
  have hset : {dilationOp hK s a | (s : S) (a : H)} =
      Set.range (scalarSection (posSemidef_inducedScalarKernel hK)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, dilationOp_apply, inducedSection_def]
  rw [hset]
  exact dense_span_scalarSection (posSemidef_inducedScalarKernel hK)

end DilationAndFactorization

/-- Existential operator-valued kernel factorization over `𝕜`: every positive semidefinite kernel
`K : Matrix S S (H →L[𝕜] H)` admits a complete Hilbert space `H_K` and bounded linear operators
`V : S → H →L[𝕜] H_K` such that `(V s).adjoint ∘L V t = K s t` for all `s, t : S`. -/
theorem exists_rkhs_factorization {𝕜 : Type u} {S : Type v} {H : Type w} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {K : Matrix S S (H →L[𝕜] H)} (hK : K.PosSemidef) :
    ∃ (H_K : Type (max u v w)) (_ : NormedAddCommGroup H_K) (_ : InnerProductSpace 𝕜 H_K)
      (_ : CompleteSpace H_K) (V : S → H →L[𝕜] H_K),
      ∀ s t : S, (V s).adjoint ∘L V t = K s t :=
  ⟨InducedRKHS hK, inferInstance, inferInstance, inferInstance, dilationOp hK,
    adjoint_dilationOp_comp_dilationOp hK⟩

/-- Existential operator-valued kernel factorization over `ℂ` from `IsOperatorPDKernel K`. -/
theorem exists_rkhs_factorization_of_isOperatorPDKernel {S : Type v} {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : S → S → (H →L[ℂ] H)} (hK : IsOperatorPDKernel K) :
    ∃ (H_K : Type (max v w)) (_ : NormedAddCommGroup H_K) (_ : InnerProductSpace ℂ H_K)
      (_ : CompleteSpace H_K) (V : S → H →L[ℂ] H_K),
      ∀ s t : S, (V s).adjoint ∘L V t = K s t :=
  exists_rkhs_factorization (isOperatorPDKernel_iff_posSemidef.mp hK)

/-! ### 6. Covariance Operator & Normalized Isometry/Projection -/

section CovarianceAndProjection

/-- Diagonal covariance operator `Σ_s = K s s : H →L[𝕜] H` associated with an operator-valued
kernel `K` at `s : S`. -/
def covarianceOp {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (K : Matrix S S (H →L[𝕜] H)) (s : S) : H →L[𝕜] H :=
  K s s

/-- Explicit unfolding of `covarianceOp`. -/
theorem covarianceOp_def {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (K : Matrix S S (H →L[𝕜] H)) (s : S) :
    covarianceOp K s = K s s := by
  rfl

/-- Pointwise action of `covarianceOp`: `covarianceOp K s a = K s s a`. -/
@[simp, grind =]
theorem covarianceOp_apply {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (K : Matrix S S (H →L[𝕜] H)) (s : S) (a : H) :
    covarianceOp K s a = K s s a := by
  rfl

section Complete

variable {𝕜 S H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {K : Matrix S S (H →L[𝕜] H)}

/-- Factorization of the diagonal covariance operator: `covarianceOp K s = V_s^* ∘L V_s`. -/
theorem covarianceOp_eq_adjoint_dilationOp_comp_dilationOp (hK : K.PosSemidef) (s : S) :
    covarianceOp K s = (dilationOp hK s).adjoint ∘L dilationOp hK s :=
  (adjoint_dilationOp_comp_dilationOp hK s s).symm

/-- For positive semidefinite `K`, the diagonal covariance operator `covarianceOp K s` is
positive. -/
theorem isPositive_covarianceOp (hK : K.PosSemidef) (s : S) :
    (covarianceOp K s).IsPositive := by
  rw [covarianceOp_eq_adjoint_dilationOp_comp_dilationOp hK s]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (dilationOp hK s)

/-- For positive semidefinite `K`, the diagonal covariance operator `covarianceOp K s` is
self-adjoint. -/
theorem isSelfAdjoint_covarianceOp (hK : K.PosSemidef) (s : S) :
    IsSelfAdjoint (covarianceOp K s) :=
  (isPositive_covarianceOp hK s).isSelfAdjoint

/-- RKHS-level covariance / projection operator
`V_s ∘L V_s^* : InducedRKHS hK →L[𝕜] InducedRKHS hK`. -/
noncomputable def rkhsCovarianceOp (hK : K.PosSemidef) (s : S) :
    InducedRKHS hK →L[𝕜] InducedRKHS hK :=
  dilationOp hK s ∘L (dilationOp hK s).adjoint

/-- Explicit unfolding of `rkhsCovarianceOp`. -/
theorem rkhsCovarianceOp_def (hK : K.PosSemidef) (s : S) :
    rkhsCovarianceOp hK s = dilationOp hK s ∘L (dilationOp hK s).adjoint := by
  rfl

/-- Pointwise action of `rkhsCovarianceOp`:
`rkhsCovarianceOp hK s f = dilationOp hK s (V_s^* f)`. -/
theorem rkhsCovarianceOp_apply (hK : K.PosSemidef) (s : S) (f : InducedRKHS hK) :
    rkhsCovarianceOp hK s f = dilationOp hK s ((dilationOp hK s).adjoint f) := by
  rfl

/-- Action of `rkhsCovarianceOp hK s` on canonical induced sections:
`rkhsCovarianceOp hK s (inducedSection hK t b) = inducedSection hK s (K s t b)`. -/
@[simp]
theorem rkhsCovarianceOp_inducedSection (hK : K.PosSemidef) (s t : S) (b : H) :
    rkhsCovarianceOp hK s (inducedSection hK t b) = inducedSection hK s (K s t b) := by
  rw [rkhsCovarianceOp_apply, adjoint_dilationOp_inducedSection, dilationOp_apply]

/-- Action of `rkhsCovarianceOp hK s` on `dilationOp` images:
`rkhsCovarianceOp hK s (dilationOp hK t b) = dilationOp hK s (K s t b)`. -/
theorem rkhsCovarianceOp_dilationOp (hK : K.PosSemidef) (s t : S) (b : H) :
    rkhsCovarianceOp hK s (dilationOp hK t b) = dilationOp hK s (K s t b) := by
  simp

/-- For every `s : S`, `rkhsCovarianceOp hK s = V_s ∘L V_s^*` is a positive operator on
`InducedRKHS hK`. -/
theorem isPositive_rkhsCovarianceOp (hK : K.PosSemidef) (s : S) :
    (rkhsCovarianceOp hK s).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (dilationOp hK s)

/-- For every `s : S`, `rkhsCovarianceOp hK s = V_s ∘L V_s^*` is self-adjoint on
`InducedRKHS hK`. -/
theorem isSelfAdjoint_rkhsCovarianceOp (hK : K.PosSemidef) (s : S) :
    IsSelfAdjoint (rkhsCovarianceOp hK s) :=
  (isPositive_rkhsCovarianceOp hK s).isSelfAdjoint

/-- Under diagonal normalization `∀ s, K s s = 1`, each dilation operator `dilationOp hK s`
preserves norms: `‖dilationOp hK s a‖ = ‖a‖`. -/
theorem norm_dilationOp_of_diag_eq_one (hK : K.PosSemidef) (hI : ∀ s, K s s = 1)
    (s : S) (a : H) :
    ‖dilationOp hK s a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_dilationOp_sq, hI s, one_apply_eq_self, inner_self_eq_norm_sq]

/-- Under diagonal normalization `∀ s, K s s = 1`, each dilation operator `dilationOp hK s` is an
isometry `H → InducedRKHS hK`. -/
theorem isometry_dilationOp_of_diag_eq_one (hK : K.PosSemidef) (hI : ∀ s, K s s = 1) (s : S) :
    Isometry (dilationOp hK s) :=
  AddMonoidHomClass.isometry_of_norm (dilationOp hK s) (norm_dilationOp_of_diag_eq_one hK hI s)

/-- Under diagonal normalization `∀ s, K s s = 1`, each `rkhsCovarianceOp hK s = V_s ∘L V_s^*` is
idempotent (`P * P = P`). -/
theorem isIdempotentElem_rkhsCovarianceOp_of_diag_eq_one (hK : K.PosSemidef)
    (hI : ∀ s, K s s = 1) (s : S) :
    IsIdempotentElem (rkhsCovarianceOp hK s) := by
  change (dilationOp hK s ∘L (dilationOp hK s).adjoint) ∘L
      (dilationOp hK s ∘L (dilationOp hK s).adjoint) =
    dilationOp hK s ∘L (dilationOp hK s).adjoint
  calc (dilationOp hK s ∘L (dilationOp hK s).adjoint) ∘L
        (dilationOp hK s ∘L (dilationOp hK s).adjoint)
      = dilationOp hK s ∘L ((dilationOp hK s).adjoint ∘L dilationOp hK s) ∘L
          (dilationOp hK s).adjoint := by
        ext f; rfl
    _ = dilationOp hK s ∘L (1 : H →L[𝕜] H) ∘L (dilationOp hK s).adjoint := by
        rw [adjoint_dilationOp_comp_dilationOp, hI s]
    _ = dilationOp hK s ∘L (dilationOp hK s).adjoint := by
        ext f; simp

/-- **Normalized kernel isometry and projection theorem**: if `∀ s, K s s = 1`, then for every
`s : S`, `dilationOp hK s` is an isometry and `rkhsCovarianceOp hK s = V_s ∘L V_s^*` is a
self-adjoint idempotent projection on `InducedRKHS hK`. -/
theorem isometry_and_projection_of_diag_eq_one (hK : K.PosSemidef) (hI : ∀ s, K s s = 1)
    (s : S) :
    Isometry (dilationOp hK s) ∧
      IsSelfAdjoint (rkhsCovarianceOp hK s) ∧
      IsIdempotentElem (rkhsCovarianceOp hK s) :=
  ⟨isometry_dilationOp_of_diag_eq_one hK hI s,
    isSelfAdjoint_rkhsCovarianceOp hK s,
    isIdempotentElem_rkhsCovarianceOp_of_diag_eq_one hK hI s⟩

end Complete

/-- Complex specialization of the normalized isometry and projection theorem from
`IsOperatorPDKernel K`. -/
theorem isometry_and_projection_of_isOperatorPDKernel {S H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : S → S → (H →L[ℂ] H)} (hK : IsOperatorPDKernel K) (hI : ∀ s, K s s = 1) (s : S) :
    Isometry (dilationOp (isOperatorPDKernel_iff_posSemidef.mp hK) s) ∧
      IsSelfAdjoint (rkhsCovarianceOp (isOperatorPDKernel_iff_posSemidef.mp hK) s) ∧
      IsIdempotentElem (rkhsCovarianceOp (isOperatorPDKernel_iff_posSemidef.mp hK) s) :=
  isometry_and_projection_of_diag_eq_one (isOperatorPDKernel_iff_posSemidef.mp hK) hI s

end CovarianceAndProjection

end Papers.arxiv_2511_00142

end
