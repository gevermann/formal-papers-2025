module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Andre L. F. de Almeida, "Randomized block Krylov method for approximation of
   truncated tensor SVD", arXiv:2504.04989, https://arxiv.org/abs/2504.04989. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Decompositions
public import Papers.arxiv_2504_04989.Norms

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Frobenius

/-!
# T-Positive Semidefinite Tensors, T-Positive Definite Tensors, and T-Eigenvalues

Formalizes T-positive semidefinite and T-positive definite third-order tensors on the canonical
`Matrix.IsTPSD` carrier, their block-circulant (`Matrix.tCirc`) characterizations, congruence
and power closure properties, single-term spectral-norm monotonicity for sums of T-positive
semidefinite tensors, and T-eigenvalues with their spectral positivity characterization for
`arXiv:2504.04989` under standard Lean axioms.

## Main declarations

1. **T-positive semidefinite and T-positive definite tensors (Definition 9, Lemmas 4, 8, 10, 11)**:
   `isTPSD_iff_forall_ne_zero_nonneg`, `isTPSD_tMul_tTranspose`, `isTPSD_sum`, `IsTPosDef`,
   `isTPosDef_def`, `isTPosDef_iff`, `IsTPosDef.isTSymmetric`, `IsTPosDef.isTPSD`,
   `isTPosDef_tIdentity`, `isTPSD_iff_tCirc_posSemidef`, `isTPosDef_iff_tCirc_posDef`,
   `isTPSD_conj_tTranspose_tMul`, `isTPSD_tPow`,
   `tSpectralNorm_le_sum_of_isTPSD`, `tSpectralNorm_sq_le_sum_sq_of_isTPSD`.
2. **T-eigenvalues and spectral positivity (Definition 10, Lemma 5)**:
   `IsTEigenvalue`, `isTEigenvalue_def`, `isTEigenvalue_iff`,
   `IsTEigenvalueC`, `isTEigenvalueC_def`, `isTEigenvalueC_iff`,
   `isTEigenvalue_iff_isTEigenvalueC`, `isTEigenvalueC_iff_tCirc_eigenvalue`,
   `isTEigenvalue_iff_tCirc_eigenvalue`, `isTPSD_iff_forall_isTEigenvalue_nonneg`,
   `isTPosDef_iff_forall_isTEigenvalue_pos`.

## Source correspondence

- `elsarticle-template-num.tex`:
  - Definition 9 and Lemma 4 (, lines 337--346): `Matrix.IsTPSD`,
    `isTPSD_tMul_tTranspose`, `IsTPosDef`, `isTPSD_iff_tCirc_posSemidef`,
    `isTPosDef_iff_tCirc_posDef`.
  - Definition 10 (, lines 348--358): `IsTEigenvalue`, `IsTEigenvalueC`,
    `isTEigenvalueC_iff_tCirc_eigenvalue`, `isTEigenvalue_iff_tCirc_eigenvalue`.
  - Lemma 5 (, lines 359--361): `isTPSD_iff_forall_isTEigenvalue_nonneg`,
    `isTPosDef_iff_forall_isTEigenvalue_pos`.
  - Lemma 8 (, line 553): `isTPSD_conj_tTranspose_tMul`.
  - Lemma 10 (, line 581): `isTPSD_tPow`.
  - Lemma 11 (, line 594): `isTPSD_sum`, `tSpectralNorm_le_sum_of_isTPSD`,
    `tSpectralNorm_sq_le_sum_sq_of_isTPSD`.

## Formalization Notes

See `README.md#formalization-notes` for the single-term correction to Equation `(4)` /
Lemma 11.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_04989

/-! ### Private helpers for block-circulant quadratic forms and spectral data -/

private def vecToColTensor {n n₃ : ℕ} {R : Type*} (v : Fin n₃ × Fin n → R) :
    Fin n₃ → Matrix (Fin n) (Fin 1) R :=
  fun k ↦ Matrix.of fun i _ ↦ v (k, i)

private def colTensorToVec {n n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n) (Fin 1) R) : Fin n₃ × Fin n → R :=
  fun p ↦ X p.1 p.2 0

private lemma tFrobInner_colTensor_eq_dotProduct {n n₃ : ℕ}
    (A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ) (X : Fin n₃ → Matrix (Fin n) (Fin 1) ℝ) :
    Matrix.tFrobInner X (Matrix.tMul A X) =
      colTensorToVec X ⬝ᵥ (Matrix.tCirc A *ᵥ colTensorToVec X) := by
  simp only [Matrix.tFrobInner_def, Matrix.tMul_entry, dotProduct, Fintype.sum_prod_type,
    Matrix.mulVec, Matrix.tCirc_apply, colTensorToVec, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, Finset.sum_singleton, Finset.mul_sum]

private lemma isTSymmetric_iff_tCirc_isHermitian {n n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} :
    Matrix.IsTSymmetric A ↔ (Matrix.tCirc A).IsHermitian := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · constructor
    · intro _; ext ⟨k, _⟩; exact k.elim0
    · intro _; rw [Matrix.isTSymmetric_iff]; ext k; exact k.elim0
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    rw [Matrix.isTSymmetric_iff, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.tCirc_tTranspose, Matrix.tCirc_inj]

private lemma tCirc_tComplexOfReal {n₁ n₂ n₃ : ℕ}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.tCirc (Matrix.tComplexOfReal X) = (Matrix.tCirc X).map Complex.ofReal := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [Matrix.tCirc_apply, Matrix.tComplexOfReal_apply]

private lemma dotProduct_mulVec_real {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : m → ℝ) (w : n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma real_hermitian_spectral {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (hM : M.IsHermitian) :
    ∃ (U : Matrix N N ℝ) (d : N → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal d * Uᵀ ∧
      (∀ p, M *ᵥ (fun r ↦ U r p) = d p • (fun r ↦ U r p)) := by
  let U : Matrix N N ℝ := (hM.eigenvectorUnitary : Matrix N N ℝ)
  let d : N → ℝ := hM.eigenvalues
  refine ⟨U, d, ?_, ?_, ?_, fun p ↦ ?_⟩
  · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  · simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  · simpa [U, d] using hM.mulVec_eigenvectorBasis p

private lemma exists_real_spectral_tCirc {n n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hSymm : Matrix.IsTSymmetric A) :
    ∃ (U : Matrix (Fin n₃ × Fin n) (Fin n₃ × Fin n) ℝ) (d : Fin n₃ × Fin n → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Matrix.tCirc A = U * Matrix.diagonal d * Uᵀ ∧
      (∀ p, Matrix.tCirc A *ᵥ (fun r ↦ U r p) = d p • (fun r ↦ U r p)) ∧
      ((Matrix.tCirc A).PosSemidef ↔ ∀ p, 0 ≤ d p) := by
  have hB : (Matrix.tCirc A).IsHermitian := isTSymmetric_iff_tCirc_isHermitian.mp hSymm
  obtain ⟨U, d, hU_mul_self, hU_self_mul, hspec, heig⟩ := real_hermitian_spectral hB
  refine ⟨U, d, hU_mul_self, hU_self_mul, hspec, heig, ⟨fun hpsd p ↦ ?_, fun hd ↦ ?_⟩⟩
  · let u : Fin n₃ × Fin n → ℝ := fun r ↦ U r p
    have hu_norm : u ⬝ᵥ u = 1 := by
      simpa [u, Matrix.mul_apply, dotProduct] using congrFun₂ hU_mul_self p p
    have hq := hpsd.dotProduct_mulVec_nonneg u
    rwa [star_trivial, heig p, dotProduct_smul, hu_norm, smul_eq_mul, mul_one] at hq
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hB, fun x ↦ ?_⟩
    rw [star_trivial, hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_real U, dotProduct]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    simp only [Matrix.mulVec_diagonal]
    have hsq : 0 ≤ (Uᵀ *ᵥ x) p ^ 2 := sq_nonneg _
    nlinarith [hd p]

private lemma l2OpNorm_le_of_posSemidef_quad_le {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (hM : M.PosSemidef) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x : N → ℝ, x ⬝ᵥ x = 1 → x ⬝ᵥ (M *ᵥ x) ≤ C) :
    Matrix.l2OpNorm M ≤ C := by
  obtain ⟨U, d, hU_mul_self, hU_self_mul, hspec, heig⟩ := real_hermitian_spectral hM.1
  have hcol_data : ∀ i : N, 0 ≤ d i ∧ d i ≤ C := fun i ↦ by
    let u : N → ℝ := fun r ↦ U r i
    have hu_norm : u ⬝ᵥ u = 1 := by
      simpa [u, Matrix.mul_apply, dotProduct] using congrFun₂ hU_mul_self i i
    have hnn := hM.dotProduct_mulVec_nonneg u
    rw [star_trivial, heig i, dotProduct_smul, hu_norm, smul_eq_mul, mul_one] at hnn
    have hq := hquad u hu_norm
    rw [heig i, dotProduct_smul, hu_norm, smul_eq_mul, mul_one] at hq
    exact ⟨hnn, hq⟩
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  let z : N → ℝ := Uᵀ *ᵥ x.ofLp
  have hz_sq : z ⬝ᵥ z = ‖x‖ ^ 2 := by
    calc
      (Uᵀ *ᵥ x.ofLp) ⬝ᵥ (Uᵀ *ᵥ x.ofLp) =
          ((Uᵀ)ᵀ *ᵥ (Uᵀ *ᵥ x.ofLp)) ⬝ᵥ x.ofLp := dotProduct_mulVec_real Uᵀ _ x.ofLp
      _ = ((U * Uᵀ) *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by
          rw [Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
      _ = x.ofLp ⬝ᵥ x.ofLp := by rw [hU_self_mul, Matrix.one_mulVec]
      _ = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hMx : M *ᵥ x.ofLp = U *ᵥ (Matrix.diagonal d *ᵥ z) := by
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hMx_sq : ‖Matrix.toEuclideanRectCLM M x‖ ^ 2 = ∑ i : N, d i ^ 2 * z i ^ 2 := by
    have h1 : ‖Matrix.toEuclideanRectCLM M x‖ ^ 2 = (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [h1, hMx, dotProduct_mulVec_real U, Matrix.mulVec_mulVec, hU_mul_self,
      Matrix.one_mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_diagonal]; ring
  rw [hMx_sq, mul_pow, ← hz_sq, dotProduct]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdsq : d i ^ 2 ≤ C ^ 2 := (sq_le_sq₀ (hcol_data i).1 hC).mpr (hcol_data i).2
  nlinarith [sq_nonneg (z i)]

private lemma tCirc_eigenvalue_iff_mem_range_eigenvalues {n n₃ : ℕ}
    {U : Matrix (Fin n₃ × Fin n) (Fin n₃ × Fin n) ℝ} {d : Fin n₃ × Fin n → ℝ}
    {B : Matrix (Fin n₃ × Fin n) (Fin n₃ × Fin n) ℝ}
    (hU_mul_self : Uᵀ * U = 1) (hU_self_mul : U * Uᵀ = 1)
    (hspec : B = U * Matrix.diagonal d * Uᵀ) (lam : ℂ) :
    (∃ v : Fin n₃ × Fin n → ℂ, v ≠ 0 ∧ (B.map Complex.ofReal) *ᵥ v = lam • v) ↔
      ∃ p : Fin n₃ × Fin n, lam = (d p : ℂ) := by
  let Uc : Matrix (Fin n₃ × Fin n) (Fin n₃ × Fin n) ℂ := U.map Complex.ofRealHom
  have hUc_mul_self : Ucᵀ * Uc = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hU_mul_self]
    exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)
  have hUc_self_mul : Uc * Ucᵀ = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hU_self_mul]
    exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)
  have hspecC : B.map Complex.ofReal = Uc * Matrix.diagonal (fun p ↦ (d p : ℂ)) * Ucᵀ := by
    change B.map Complex.ofRealHom =
      (U.map Complex.ofRealHom) * Matrix.diagonal (fun p ↦ Complex.ofRealHom (d p)) *
        (U.map Complex.ofRealHom)ᵀ
    rw [← Matrix.transpose_map, ← Matrix.diagonal_map (map_zero Complex.ofRealHom),
      ← Matrix.map_mul, ← Matrix.map_mul, ← hspec]
  constructor
  · rintro ⟨v, hv, hBv⟩
    let w : Fin n₃ × Fin n → ℂ := Ucᵀ *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hv
      calc
        v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (Uc * Ucᵀ) *ᵥ v := by rw [hUc_self_mul]
        _ = Uc *ᵥ w := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hdiag : Matrix.diagonal (fun p ↦ (d p : ℂ)) *ᵥ w = lam • w := by
      calc
        Matrix.diagonal (fun p ↦ (d p : ℂ)) *ᵥ w =
            (Ucᵀ * Uc) *ᵥ (Matrix.diagonal (fun p ↦ (d p : ℂ)) *ᵥ (Ucᵀ *ᵥ v)) := by
          rw [hUc_mul_self, Matrix.one_mulVec]
        _ = Ucᵀ *ᵥ ((Uc * Matrix.diagonal (fun p ↦ (d p : ℂ)) * Ucᵀ) *ᵥ v) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Ucᵀ *ᵥ (lam • v) := by rw [← hspecC, hBv]
        _ = lam • w := Matrix.mulVec_smul Ucᵀ lam v
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hw_ne
    have hlp : (d p : ℂ) * w p = lam * w p := by
      simpa [Matrix.mulVec_diagonal] using congrFun hdiag p
    exact ⟨p, (mul_right_cancel₀ hp hlp).symm⟩
  · rintro ⟨p, rfl⟩
    refine ⟨Uc *ᵥ Pi.single p 1, ?_, ?_⟩
    · intro hv0
      have h1 : (Pi.single p (1 : ℂ) : Fin n₃ × Fin n → ℂ) p = 0 := by
        have h := congrFun (congrArg (Ucᵀ *ᵥ ·) hv0) p
        rwa [Matrix.mulVec_mulVec, hUc_mul_self, Matrix.one_mulVec, Matrix.mulVec_zero] at h
      simp at h1
    · rw [hspecC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (M := Ucᵀ) (N := Uc), hUc_mul_self, Matrix.one_mulVec]
      ext r
      simp [Matrix.mulVec_single, mul_comm]

/-!
### 1. T-Positive Semidefinite and T-Positive Definite Tensors
(Definition 9, Lemmas 4, 8, 10, 11)
-/

/-- Nonzero-vector quadratic-form characterization of `Matrix.IsTPSD` (Definition 9). -/
theorem isTPSD_iff_forall_ne_zero_nonneg {n n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} :
    Matrix.IsTPSD A ↔
      Matrix.IsTSymmetric A ∧
        ∀ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℝ,
          X ≠ 0 → 0 ≤ Matrix.tFrobInner X (Matrix.tMul A X) := by
  rw [Matrix.isTPSD_iff]
  refine and_congr_right fun _ ↦ ⟨fun h X _ ↦ h X, fun h X ↦ ?_⟩
  by_cases hX : X = 0
  · subst hX; simp
  · exact h X hX

/-- For any real tensor `A`, `A * Aᵀ` is T-positive semidefinite (Definition 9). -/
theorem isTPSD_tMul_tTranspose {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix.IsTPSD (Matrix.tMul A (Matrix.tTranspose A)) := by
  simpa only [Matrix.tTranspose_tTranspose] using
    Matrix.isTPSD_tTranspose_tMul_self (Matrix.tTranspose A)

/-- A finite sum of T-positive semidefinite tensors is T-positive semidefinite. -/
theorem isTPSD_sum {ι : Type*} {n n₃ : ℕ} (s : Finset ι)
    {A : ι → Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i ∈ s, Matrix.IsTPSD (A i)) :
    Matrix.IsTPSD (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.isTPSD_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- A square real third-order tensor `A` is *T-positive definite* if it is T-symmetric and
`⟪X, A * X⟫_F > 0` for all nonzero lateral-slice tensors `X` (Definition 9). -/
def IsTPosDef {n n₃ : ℕ} (A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.IsTSymmetric A ∧
    ∀ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℝ, X ≠ 0 → 0 < Matrix.tFrobInner X (Matrix.tMul A X)

theorem isTPosDef_def {n n₃ : ℕ} (A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ) :
    IsTPosDef A ↔
      Matrix.IsTSymmetric A ∧
        ∀ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℝ,
          X ≠ 0 → 0 < Matrix.tFrobInner X (Matrix.tMul A X) := by
  exact Iff.rfl

@[simp, grind =]
theorem isTPosDef_iff {n n₃ : ℕ} {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} :
    IsTPosDef A ↔
      Matrix.IsTSymmetric A ∧
        ∀ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℝ,
          X ≠ 0 → 0 < Matrix.tFrobInner X (Matrix.tMul A X) := by
  exact Iff.rfl

theorem IsTPosDef.isTSymmetric {n n₃ : ℕ} {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsTPosDef A) : Matrix.IsTSymmetric A :=
  hA.1

theorem IsTPosDef.isTPSD {n n₃ : ℕ} {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsTPosDef A) : Matrix.IsTPSD A := by
  rw [Matrix.isTPSD_iff]
  refine ⟨hA.1, fun X ↦ ?_⟩
  by_cases hX : X = 0
  · subst hX; simp
  · exact (hA.2 X hX).le

theorem isTPosDef_tIdentity {n n₃ : ℕ} [NeZero n₃] :
    IsTPosDef (Matrix.tIdentity (Fin n) n₃ ℝ) := by
  rw [isTPosDef_iff]
  refine ⟨Matrix.isTSymmetric_tIdentity, fun X hX ↦ ?_⟩
  rw [Matrix.tIdentity_tMul, ← Matrix.tFrobNormSq_def]
  exact lt_of_le_of_ne (Matrix.tFrobNormSq_nonneg X)
    (Ne.symm (mt Matrix.tFrobNormSq_eq_zero_iff.mp hX))

/-- **Lemma 4 (, PSD part)**: A real square tensor `X` is T-positive semidefinite if
and only if `Matrix.tCirc X` is a symmetric positive semidefinite matrix. -/
theorem isTPSD_iff_tCirc_posSemidef {n n₃ : ℕ} {X : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} :
    Matrix.IsTPSD X ↔ (Matrix.tCirc X).PosSemidef := by
  rw [Matrix.isTPSD_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    isTSymmetric_iff_tCirc_isHermitian]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h Y ↦ ?_⟩
  · have h1 := h (vecToColTensor x)
    have hY : colTensorToVec (vecToColTensor x) = x := funext fun ⟨_, _⟩ ↦ rfl
    rw [tFrobInner_colTensor_eq_dotProduct, hY] at h1
    simpa only [star_trivial] using h1
  · rw [tFrobInner_colTensor_eq_dotProduct]
    simpa only [star_trivial] using h (colTensorToVec Y)

/-- **Lemma 4 (, PD part)**: A real square tensor `X` is T-positive definite if and
only if `Matrix.tCirc X` is a symmetric positive definite matrix. -/
theorem isTPosDef_iff_tCirc_posDef {n n₃ : ℕ} {X : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} :
    IsTPosDef X ↔ (Matrix.tCirc X).PosDef := by
  rw [isTPosDef_iff, Matrix.posDef_iff_dotProduct_mulVec, isTSymmetric_iff_tCirc_isHermitian]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h Y hY ↦ ?_⟩
  · have hY : colTensorToVec (vecToColTensor x) = x := funext fun ⟨_, _⟩ ↦ rfl
    have hYne : vecToColTensor x ≠ 0 := fun h0 ↦ hx (by
      ext p; exact congrFun₂ (congrArg (fun T ↦ T p.1) h0) p.2 0)
    have h1 := h (vecToColTensor x) hYne
    rw [tFrobInner_colTensor_eq_dotProduct, hY] at h1
    simpa only [star_trivial] using h1
  · rw [tFrobInner_colTensor_eq_dotProduct]
    have hxne : colTensorToVec Y ≠ 0 := fun h0 ↦ hY (by
      ext k i j; fin_cases j; exact congrFun h0 (k, i))
    simpa only [star_trivial] using h hxne

/-- **Lemma 8**: Congruence `Cᵀ * A * C` of a T-positive semidefinite tensor `A`
by any conformable real tensor `C` is T-positive semidefinite. -/
theorem isTPSD_conj_tTranspose_tMul {n m n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hA : Matrix.IsTPSD A)
    (C : Fin n₃ → Matrix (Fin n) (Fin m) ℝ) :
    Matrix.IsTPSD (Matrix.tMul (Matrix.tMul (Matrix.tTranspose C) A) C) := by
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · have h0 : Matrix.tMul (Matrix.tMul (Matrix.tTranspose C) A) C = 0 := by
      ext k; exact k.elim0
    rw [h0]
    exact Matrix.isTPSD_zero
  · have : NeZero n₃ := ⟨hn₃.ne'⟩
    rw [isTPSD_iff_tCirc_posSemidef, Matrix.tCirc_tMul, Matrix.tCirc_tMul, Matrix.tCirc_tTranspose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (isTPSD_iff_tCirc_posSemidef.mp hA).conjTranspose_mul_mul_same (Matrix.tCirc C)

/-- **Lemma 10**: Every non-negative T-product power `A ^ k` of a T-positive
semidefinite tensor `A` is T-positive semidefinite. -/
theorem isTPSD_tPow {n n₃ : ℕ} [NeZero n₃]
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hA : Matrix.IsTPSD A) (k : ℕ) :
    Matrix.IsTPSD (tPow A k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rw [tPow_zero]; exact Matrix.isTPSD_tIdentity
    · rw [tPow_one]; exact hA
    · have hstep : tPow A (k + 2) =
          Matrix.tMul (Matrix.tMul (Matrix.tTranspose A) (tPow A k)) A := by
        rw [tPow_succ A (k + 1), tPow_succ' A k, Matrix.isTSymmetric_iff.mp hA.1]
      rw [hstep]
      exact isTPSD_conj_tTranspose_tMul (ih k (by omega)) A

/-- **Lemma 11 (, single-term spectral-norm monotonicity)**: For a finite sum of
T-positive semidefinite tensors, each summand has spectral norm bounded by the spectral norm of
the sum. -/
theorem tSpectralNorm_le_sum_of_isTPSD {ι : Type*} {n n₃ : ℕ} {s : Finset ι}
    {A : ι → Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i ∈ s, Matrix.IsTPSD (A i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    tSpectralNorm (A i₀) ≤ tSpectralNorm (∑ i ∈ s, A i) := by
  classical
  set S : Fin n₃ → Matrix (Fin n) (Fin n) ℝ := ∑ i ∈ s, A i
  set R : Fin n₃ → Matrix (Fin n) (Fin n) ℝ := ∑ i ∈ s.erase i₀, A i
  have hSR : S = A i₀ + R := (Finset.add_sum_erase s A hi₀).symm
  have hR_psd : (Matrix.tCirc R).PosSemidef :=
    isTPSD_iff_tCirc_posSemidef.mp
      (isTPSD_sum (s.erase i₀) fun i hi ↦ hA i (Finset.mem_of_mem_erase hi))
  have hi₀_psd : (Matrix.tCirc (A i₀)).PosSemidef :=
    isTPSD_iff_tCirc_posSemidef.mp (hA i₀ hi₀)
  rw [tSpectralNorm_def]
  refine l2OpNorm_le_of_posSemidef_quad_le hi₀_psd (tSpectralNorm_nonneg S) fun x hx ↦ ?_
  have hR_nonneg : 0 ≤ x ⬝ᵥ (Matrix.tCirc R *ᵥ x) := by
    simpa [star_trivial] using hR_psd.dotProduct_mulVec_nonneg x
  have hle_S : x ⬝ᵥ (Matrix.tCirc (A i₀) *ᵥ x) ≤ x ⬝ᵥ (Matrix.tCirc S *ᵥ x) := by
    rw [hSR, Matrix.tCirc_add, Matrix.add_mulVec, dotProduct_add]; linarith
  let xE : EuclideanSpace ℝ (Fin n₃ × Fin n) := WithLp.toLp 2 x
  have hxE : ‖xE‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.norm_sq_eq]; simpa [xE, dotProduct, sq] using hx)
  have hcs :
      x ⬝ᵥ (Matrix.tCirc S *ᵥ x) ≤ ‖xE‖ * ‖Matrix.toEuclideanRectCLM (Matrix.tCirc S) xE‖ := by
    have hinner := real_inner_le_norm xE (Matrix.toEuclideanRectCLM (Matrix.tCirc S) xE)
    simpa [xE, PiLp.inner_apply, dotProduct, mul_comm] using hinner
  have hop : ‖Matrix.toEuclideanRectCLM (Matrix.tCirc S) xE‖ ≤ tSpectralNorm S * ‖xE‖ := by
    simpa [tSpectralNorm_def, Matrix.l2OpNorm_def] using
      (Matrix.toEuclideanRectCLM (Matrix.tCirc S)).le_opNorm xE
  rw [hxE, one_mul] at hcs
  rw [hxE, mul_one] at hop
  exact hle_S.trans (hcs.trans hop)

/-- **Lemma 11 (, squared single-term bound)**: `‖A_{i₀}‖₂² ≤ ‖∑_{i ∈ s} A_i‖₂²`
when each `A_i` is T-positive semidefinite and `i₀ ∈ s`. -/
theorem tSpectralNorm_sq_le_sum_sq_of_isTPSD {ι : Type*} {n n₃ : ℕ} {s : Finset ι}
    {A : ι → Fin n₃ → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i ∈ s, Matrix.IsTPSD (A i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    tSpectralNorm (A i₀) ^ 2 ≤ tSpectralNorm (∑ i ∈ s, A i) ^ 2 :=
  (sq_le_sq₀ (tSpectralNorm_nonneg _) (tSpectralNorm_nonneg _)).mpr
    (tSpectralNorm_le_sum_of_isTPSD hA hi₀)

/-! ### 2. T-Eigenvalues and Spectral Positivity Characterization (Definition 10, Lemma 5) -/

/-- A complex scalar `λ : ℂ` is a *T-eigenvalue* of a real square tensor `A` if there exists a
nonzero complex lateral-slice tensor `X` such that `tComplexOfReal A * X = λ • X`
(Definition 10). -/
def IsTEigenvalue {n n₃ : ℕ} (A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) : Prop :=
  ∃ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℂ,
    X ≠ 0 ∧ Matrix.tMul (Matrix.tComplexOfReal A) X = lam • X

theorem isTEigenvalue_def {n n₃ : ℕ} (A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) :
    IsTEigenvalue A lam ↔
      ∃ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℂ,
        X ≠ 0 ∧ Matrix.tMul (Matrix.tComplexOfReal A) X = lam • X := by
  exact Iff.rfl

@[simp, grind =]
theorem isTEigenvalue_iff {n n₃ : ℕ} {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} {lam : ℂ} :
    IsTEigenvalue A lam ↔
      ∃ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℂ,
        X ≠ 0 ∧ Matrix.tMul (Matrix.tComplexOfReal A) X = lam • X := by
  exact Iff.rfl

/-- Complex-tensor T-eigenvalue predicate `A * X = λ • X` for
`A : Fin n₃ → Matrix (Fin n) (Fin n) ℂ` (Definition 10). -/
def IsTEigenvalueC {n n₃ : ℕ} (A : Fin n₃ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) : Prop :=
  ∃ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℂ, X ≠ 0 ∧ Matrix.tMul A X = lam • X

theorem isTEigenvalueC_def {n n₃ : ℕ} (A : Fin n₃ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    IsTEigenvalueC A lam ↔
      ∃ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℂ, X ≠ 0 ∧ Matrix.tMul A X = lam • X := by
  exact Iff.rfl

@[simp, grind =]
theorem isTEigenvalueC_iff {n n₃ : ℕ} {A : Fin n₃ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} :
    IsTEigenvalueC A lam ↔
      ∃ X : Fin n₃ → Matrix (Fin n) (Fin 1) ℂ, X ≠ 0 ∧ Matrix.tMul A X = lam • X := by
  exact Iff.rfl

theorem isTEigenvalue_iff_isTEigenvalueC {n n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} {lam : ℂ} :
    IsTEigenvalue A lam ↔ IsTEigenvalueC (Matrix.tComplexOfReal A) lam := by
  exact Iff.rfl

/-- The T-eigenvalues of a complex tensor `A` coincide with the eigenvalues of `Matrix.tCirc A`
(Definition 10). -/
theorem isTEigenvalueC_iff_tCirc_eigenvalue {n n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} :
    IsTEigenvalueC A lam ↔
      ∃ v : Fin n₃ × Fin n → ℂ, v ≠ 0 ∧ Matrix.tCirc A *ᵥ v = lam • v := by
  rw [isTEigenvalueC_iff]
  constructor
  · rintro ⟨X, hX, hAX⟩
    refine ⟨colTensorToVec X,
      fun hv ↦ hX (by ext k i j; fin_cases j; exact congrFun hv (k, i)), ?_⟩
    ext p
    have hp := congrFun₂ (congrArg Matrix.tUnfold hAX) p 0
    rw [Matrix.tMul_eq_tFold_tCirc_tUnfold, Matrix.tUnfold_tFold] at hp
    simpa [Matrix.mulVec, dotProduct, colTensorToVec, Matrix.tUnfold_apply, Matrix.mul_apply]
      using hp
  · rintro ⟨v, hv, hAv⟩
    refine ⟨vecToColTensor v,
      fun hX ↦ hv (by ext ⟨k, i⟩; exact congrFun₂ (congrArg (fun T ↦ T k) hX) i 0), ?_⟩
    apply Matrix.tUnfoldLinearEquiv (Fin n) (Fin 1) n₃ ℂ |>.injective
    ext p j
    fin_cases j
    have hp := congrFun hAv p
    rw [Matrix.tUnfoldLinearEquiv_apply, Matrix.tUnfoldLinearEquiv_apply,
      Matrix.tMul_eq_tFold_tCirc_tUnfold, Matrix.tUnfold_tFold]
    simpa [Matrix.mulVec, dotProduct, vecToColTensor, Matrix.tUnfold_apply, Matrix.mul_apply]
      using hp

/-- The T-eigenvalues of a real tensor `A` coincide with the eigenvalues of `Matrix.tCirc A`
(Definition 10). -/
theorem isTEigenvalue_iff_tCirc_eigenvalue {n n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} {lam : ℂ} :
    IsTEigenvalue A lam ↔
      ∃ v : Fin n₃ × Fin n → ℂ,
        v ≠ 0 ∧ ((Matrix.tCirc A).map Complex.ofReal) *ᵥ v = lam • v := by
  rw [isTEigenvalue_iff_isTEigenvalueC, isTEigenvalueC_iff_tCirc_eigenvalue, tCirc_tComplexOfReal]

/-- **Lemma 5 (, PSD part)**: A real T-symmetric tensor `A` is T-positive
semidefinite if and only if all of its T-eigenvalues are real and non-negative. -/
theorem isTPSD_iff_forall_isTEigenvalue_nonneg {n n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} :
    Matrix.IsTPSD A ↔
      Matrix.IsTSymmetric A ∧ ∀ lam : ℂ, IsTEigenvalue A lam → lam.im = 0 ∧ 0 ≤ lam.re := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hSymm, heig⟩ ↦ ?_⟩
  · obtain ⟨U, d, hU1, hU2, hspec, _, hpsd_iff⟩ := exists_real_spectral_tCirc h.1
    have hd := hpsd_iff.mp (isTPSD_iff_tCirc_posSemidef.mp h)
    intro lam hlam
    rw [isTEigenvalue_iff_tCirc_eigenvalue,
      tCirc_eigenvalue_iff_mem_range_eigenvalues hU1 hU2 hspec] at hlam
    rcases hlam with ⟨p, rfl⟩
    exact ⟨Complex.ofReal_im _, hd p⟩
  · obtain ⟨U, d, hU1, hU2, hspec, _, hpsd_iff⟩ := exists_real_spectral_tCirc hSymm
    rw [isTPSD_iff_tCirc_posSemidef, hpsd_iff]
    intro p
    have hlam : IsTEigenvalue A (d p : ℂ) := by
      rw [isTEigenvalue_iff_tCirc_eigenvalue,
        tCirc_eigenvalue_iff_mem_range_eigenvalues hU1 hU2 hspec]
      exact ⟨p, rfl⟩
    exact (heig _ hlam).2

/-- **Lemma 5 (, PD part)**: A real T-symmetric tensor `A` is T-positive definite
if and only if all of its T-eigenvalues are real and strictly positive. -/
theorem isTPosDef_iff_forall_isTEigenvalue_pos {n n₃ : ℕ}
    {A : Fin n₃ → Matrix (Fin n) (Fin n) ℝ} :
    IsTPosDef A ↔
      Matrix.IsTSymmetric A ∧ ∀ lam : ℂ, IsTEigenvalue A lam → lam.im = 0 ∧ 0 < lam.re := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hSymm, heig⟩ ↦ ?_⟩
  · obtain ⟨U, d, hU1, hU2, hspec, heig_vec, _⟩ := exists_real_spectral_tCirc h.1
    intro lam hlam
    rw [isTEigenvalue_iff_tCirc_eigenvalue,
      tCirc_eigenvalue_iff_mem_range_eigenvalues hU1 hU2 hspec] at hlam
    rcases hlam with ⟨p, rfl⟩
    refine ⟨Complex.ofReal_im _, ?_⟩
    let u : Fin n₃ × Fin n → ℝ := fun r ↦ U r p
    have hunorm : u ⬝ᵥ u = 1 := by
      simpa [u, Matrix.mul_apply, dotProduct] using congrFun₂ hU1 p p
    have hu_ne : u ≠ 0 := fun hu0 ↦ by simp [hu0] at hunorm
    have hq := (isTPosDef_iff_tCirc_posDef.mp h).dotProduct_mulVec_pos hu_ne
    rw [star_trivial, heig_vec p, dotProduct_smul, hunorm, smul_eq_mul, mul_one] at hq
    exact hq
  · obtain ⟨U, d, hU1, hU2, hspec, _, _⟩ := exists_real_spectral_tCirc hSymm
    have hd_pos : ∀ p, 0 < d p := fun p ↦ by
      have hlam : IsTEigenvalue A (d p : ℂ) := by
        rw [isTEigenvalue_iff_tCirc_eigenvalue,
          tCirc_eigenvalue_iff_mem_range_eigenvalues hU1 hU2 hspec]
        exact ⟨p, rfl⟩
      exact (heig _ hlam).2
    rw [isTPosDef_iff_tCirc_posDef, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isTSymmetric_iff_tCirc_isHermitian.mp hSymm, fun x hx ↦ ?_⟩
    let z : Fin n₃ × Fin n → ℝ := Uᵀ *ᵥ x
    have hz_ne : z ≠ 0 := by
      intro hz0; apply hx
      calc
        x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (U * Uᵀ) *ᵥ x := by rw [hU2]
        _ = U *ᵥ z := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hz0, Matrix.mulVec_zero]
    rw [star_trivial, hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_real U, dotProduct]
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hz_ne
    refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
    · simp only [Matrix.mulVec_diagonal]
      have hsq : 0 ≤ z p ^ 2 := sq_nonneg _
      nlinarith [(hd_pos p).le]
    · simp only [Matrix.mulVec_diagonal]
      have hsq : 0 < z p₀ ^ 2 := sq_pos_of_ne_zero hp₀
      nlinarith [hd_pos p₀]

end Papers.arxiv_2504_04989
