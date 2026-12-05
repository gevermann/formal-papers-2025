module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.IRDiracAlgebra
public import Papers.arxiv_2508_19329.FreeFermionNoGo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kronecker–Pauli Matrix Tools, Spin-1/2 TR Operators, and Weyl Derivative Helpers

Shared 4-band and 8-band Kronecker-Pauli toolkit (`kron4`, `kron8`, `pauli4`, `k4`, `k8`),
canonical spin-`1/2` time-reversal unitaries `utTR4` and `utTR8`, Clifford-sum squaring identities
(`clifford_sum_sq`, `sq_add_noncomm`), conjugation and Hermiticity helpers (`i_conj`,
`isHermitian_real_smul`, `isHermitian_fromBlocks_one`), trigonometric BZ helpers
(`sin_add_two_pi_coord`, `cos_add_two_pi_coord`, `cos_lt_one_of_pos_lt_pi`,
`neg_one_lt_cos_of_pos_lt_pi`), and Weyl linearization continuous linear maps used by the
lattice converse and multi-node models of `arXiv:2508.19329v1`.
-/

@[expose] public section

namespace Papers.arxiv_2508_19329

open Complex Matrix
open scoped Kronecker Matrix

/-! ## 1. 4-Band and 8-Band Kronecker Products -/

/-- Canonical index equivalence `Fin 2 × Fin 2 × Fin 2 ≃ Fin 8` for `8`-band BdG models. -/
def finProd3Equiv : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans finProdFinEquiv

/-- Kronecker product `A ⊗ B` reindexed as a `4 × 4` matrix on `Fin 4`. -/
def kron4 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv

/-- Triple Kronecker product `A ⊗ B ⊗ C` reindexed as an `8 × 8` matrix on `Fin 8`. -/
def kron8 (A B C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (A ⊗ₖ (B ⊗ₖ C)).reindex finProd3Equiv finProd3Equiv

private theorem finProdFinEquiv_00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 := rfl
private theorem finProdFinEquiv_01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 := rfl
private theorem finProdFinEquiv_10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 := rfl
private theorem finProdFinEquiv_11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 := rfl

theorem kron4_def (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 A B = (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv := rfl

theorem kron8_def (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron8 A B C = (A ⊗ₖ (B ⊗ₖ C)).reindex finProd3Equiv finProd3Equiv := rfl

@[simp] theorem kron4_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (a c b d : Fin 2) :
    kron4 A B (finProdFinEquiv (a, b)) (finProdFinEquiv (c, d)) = A a c * B b d := by
  simp [kron4]

@[simp] theorem kron8_apply_finProd3 (A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 2) :
    kron8 A B C (finProd3Equiv (a₁, b₁, c₁)) (finProd3Equiv (a₂, b₂, c₂)) =
      A a₁ a₂ * (B b₁ b₂ * C c₁ c₂) := by
  simp [kron8]

theorem pauliI_eq_one : pauliI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

@[simp] theorem kron4_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 A B * kron4 C D = kron4 (A * C) (B * D) := by
  simp only [kron4, ← coe_reindexAlgEquiv ℂ ℂ finProdFinEquiv, ← map_mul, ← mul_kronecker_mul]

@[simp] theorem kron8_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron8 A₁ B₁ C₁ * kron8 A₂ B₂ C₂ = kron8 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  simp only [kron8, ← coe_reindexAlgEquiv ℂ ℂ finProd3Equiv, ← map_mul, ← mul_kronecker_mul]

@[simp] theorem kron4_one : kron4 pauliI pauliI = 1 := by simp [kron4, pauliI_eq_one]

@[simp] theorem kron8_one : kron8 pauliI pauliI pauliI = 1 := by simp [kron8, pauliI_eq_one]

theorem det_kron4_pauliI_right (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron4 A pauliI).det = A.det ^ 2 := by
  rw [kron4, det_reindex_self, det_kronecker, pauliI_eq_one, det_one, one_pow, mul_one,
    Fintype.card_fin]

theorem kron4_map_star (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron4 A B).map star = kron4 (A.map star) (B.map star) := by ext i j; simp [kron4]

theorem kron8_map_star (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron8 A B C).map star = kron8 (A.map star) (B.map star) (C.map star) := by
  ext i j; simp [kron8]

@[simp] theorem kron8_transpose (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron8 A B C)ᵀ = kron8 Aᵀ Bᵀ Cᵀ := by ext i j; simp [kron8]

@[simp] theorem kron4_star (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    star (kron4 A B) = kron4 (star A) (star B) := by
  ext i j; simp [kron4, Matrix.star_eq_conjTranspose]

@[simp] theorem kron8_star (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    star (kron8 A B C) = kron8 (star A) (star B) (star C) := by
  ext i j; simp [kron8, Matrix.star_eq_conjTranspose]

theorem isHermitian_real_smul {d : Type*} {A : Matrix d d ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  simp [IsHermitian, hA.eq]

theorem map_star_add {d : Type*} (A B : Matrix d d ℂ) :
    (A + B).map star = A.map star + B.map star := by ext i j; simp

theorem map_star_sub {d : Type*} (A B : Matrix d d ℂ) :
    (A - B).map star = A.map star - B.map star := by ext i j; simp

theorem map_star_neg {d : Type*} (A : Matrix d d ℂ) : (-A).map star = -A.map star := by
  ext i j; simp

theorem map_star_real_smul {d : Type*} (r : ℝ) (A : Matrix d d ℂ) :
    ((r : ℂ) • A).map star = (r : ℂ) • A.map star := by ext i j; simp

theorem eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 :=
  (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z = 0)).resolve_left two_ne_zero

theorem continuous_fromBlocks_reindex {α : Type*} [TopologicalSpace α] {m n : ℕ}
    {A : α → Matrix (Fin m) (Fin m) ℂ} {D : α → Matrix (Fin n) (Fin n) ℂ}
    (hA : Continuous A) (hD : Continuous D) :
    Continuous (fun k => (Matrix.fromBlocks (A k) 0 0 (D k)).reindex
      finSumFinEquiv finSumFinEquiv) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp only [
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  exacts [(continuous_apply _).comp ((continuous_apply _).comp hA), continuous_const,
    continuous_const, (continuous_apply _).comp ((continuous_apply _).comp hD)]

theorem isHermitian_fromBlocks_one {m n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.IsHermitian) :
    ((Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 B).reindex
      finSumFinEquiv finSumFinEquiv).IsHermitian :=
  IsHermitian.reindex (by simp [IsHermitian, fromBlocks_conjTranspose, hB.eq]) _

theorem kron4_isHermitian {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (kron4 A B).IsHermitian := by
  rw [IsHermitian, kron4, conjTranspose_reindex, conjTranspose_kronecker, hA.eq, hB.eq]

theorem kron8_isHermitian {A B C : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hC : C.IsHermitian) : (kron8 A B C).IsHermitian := by
  rw [IsHermitian, kron8, conjTranspose_reindex, conjTranspose_kronecker, conjTranspose_kronecker,
    hA.eq, hB.eq, hC.eq]

theorem kron4_isHermitian_real_smul {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (r : ℝ) :
    ((r : ℂ) • kron4 A B).IsHermitian :=
  isHermitian_real_smul (kron4_isHermitian hA hB) r

theorem kron8_isHermitian_real_smul {A B C : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (r : ℝ) :
    ((r : ℂ) • kron8 A B C).IsHermitian :=
  isHermitian_real_smul (kron8_isHermitian hA hB hC) r

theorem kron4_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 (c • A) B = c • kron4 A B := by ext i j; simp [kron4]; ring

theorem kron4_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 A (c • B) = c • kron4 A B := by ext i j; simp [kron4]; ring

theorem kron4_add_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 (A + B) C = kron4 A C + kron4 B C := by ext i j; simp [kron4, add_mul]

theorem kron4_add_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 A (B + C) = kron4 A B + kron4 A C := by ext i j; simp [kron4, mul_add]

theorem kron4_sub_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 (A - B) C = kron4 A C - kron4 B C := by ext i j; simp [kron4, sub_mul]

theorem kron4_neg_left (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 (-A) B = -kron4 A B := by ext i j; simp [kron4]

theorem kron4_neg_right (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 A (-B) = -kron4 A B := by ext i j; simp [kron4]

theorem kron8_smul_left (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron8 (c • A) B C = c • kron8 A B C := by ext i j; simp [kron8]; ring

theorem kron8_smul_mid (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron8 A (c • B) C = c • kron8 A B C := by ext i j; simp [kron8]; ring

theorem kron8_smul_right (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron8 A B (c • C) = c • kron8 A B C := by ext i j; simp [kron8]; ring

theorem kron4_trace (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron4 A B).trace = A.trace * B.trace := by
  have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 := by decide
  have h01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 := by decide
  have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 := by decide
  have h11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 := by decide
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.sum_univ_two, kron4, ← h00, ← h01,
    ← h10, ← h11, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    kroneckerMap_apply]
  ring

theorem mat4_mul_apply (A B : Matrix (Fin 4) (Fin 4) ℂ) (a s b s' : Fin 2) :
    (A * B) (finProdFinEquiv (a, s)) (finProdFinEquiv (b, s')) =
      ∑ c : Fin 2, ∑ t : Fin 2, A (finProdFinEquiv (a, s)) (finProdFinEquiv (c, t)) *
        B (finProdFinEquiv (c, t)) (finProdFinEquiv (b, s')) := by
  let x := finProdFinEquiv (a, s); let y := finProdFinEquiv (b, s')
  change ∑ j : Fin 4, A x j * B j y = ∑ c : Fin 2, ∑ t : Fin 2,
    A x (finProdFinEquiv (c, t)) * B (finProdFinEquiv (c, t)) y
  rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    finProdFinEquiv_00, finProdFinEquiv_01, finProdFinEquiv_10, finProdFinEquiv_11, add_assoc]

theorem kron4_mulVec_cons (A B : Matrix (Fin 2) (Fin 2) ℂ) (v₀ v₁ v₂ v₃ : ℂ) :
    kron4 A B *ᵥ ![v₀, v₁, v₂, v₃] =
      ![A 0 0 * B 0 0 * v₀ + A 0 0 * B 0 1 * v₁ + A 0 1 * B 0 0 * v₂ + A 0 1 * B 0 1 * v₃,
        A 0 0 * B 1 0 * v₀ + A 0 0 * B 1 1 * v₁ + A 0 1 * B 1 0 * v₂ + A 0 1 * B 1 1 * v₃,
        A 1 0 * B 0 0 * v₀ + A 1 0 * B 0 1 * v₁ + A 1 1 * B 0 0 * v₂ + A 1 1 * B 0 1 * v₃,
        A 1 0 * B 1 0 * v₀ + A 1 0 * B 1 1 * v₁ + A 1 1 * B 1 0 * v₂ + A 1 1 * B 1 1 * v₃] := by
  have s0 : finProdFinEquiv.symm (0 : Fin 4) = ((0 : Fin 2), (0 : Fin 2)) := by decide
  have s1 : finProdFinEquiv.symm (1 : Fin 4) = ((0 : Fin 2), (1 : Fin 2)) := by decide
  have s2 : finProdFinEquiv.symm (2 : Fin 4) = ((1 : Fin 2), (0 : Fin 2)) := by decide
  have s3 : finProdFinEquiv.symm (3 : Fin 4) = ((1 : Fin 2), (1 : Fin 2)) := by decide
  ext i; fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_four, kron4, s0, s1, s2, s3, add_assoc]

/-! ## 2. Indexed Pauli Basis, Signs, and Canonical TR Unitaries `utTR4`, `utTR8` -/

/-- Indexed `2 × 2` Pauli basis `0 ↦ 1, 1 ↦ σˣ, 2 ↦ σʸ, 3 ↦ σᶻ`. -/
def pauli4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI | 1 => pauliX | 2 => pauliY | 3 => pauliZ

/-- Commutation sign `+1` or `-1` of `pauli4 a * pauli4 b`. -/
def p4CommSign (a b : Fin 4) : ℤ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

/-- Complex conjugation sign of `pauli4 a`. -/
def p4StarSign : Fin 4 → ℤ | 2 => -1 | _ => 1

/-- Particle-hole `σˣ (pauli4 a)ᵀ σˣ` sign. -/
def p4TauPHSign (a : Fin 4) : ℤ := if a = 3 then -1 else 1

/-- Spin-`1/2` time-reversal sign on `pauli4 a`. -/
def p4TRSign (a : Fin 4) : ℤ := if a = 0 then 1 else -1

/-- `4`-band Pauli basis matrix `k4 a b = kron4 (pauli4 a) (pauli4 b)`. -/
def k4 (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := kron4 (pauli4 a) (pauli4 b)

/-- `8`-band Pauli basis matrix `k8 a b c = kron8 (pauli4 a) (pauli4 b) (pauli4 c)`. -/
def k8 (a b c : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ := kron8 (pauli4 a) (pauli4 b) (pauli4 c)

/-- Spin-`1/2` `4`-band time-reversal unitary `1 ⊗ (-i sʸ)`. -/
def utTR4 : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨kron4 pauliI (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))), by
    rw [mem_unitaryGroup_iff, kron4_star, kron4_mul, star_neg, neg_mul_neg,
      mem_unitaryGroup_iff.mp spinHalfTR.2, show star pauliI = pauliI by simp [pauliI_eq_one],
      pauliI_sq, ← pauliI_eq_one, kron4_one]⟩

/-- Spin-`1/2` `8`-band BdG time-reversal unitary `1 ⊗ 1 ⊗ (-i sʸ)`. -/
def utTR8 : Matrix.unitaryGroup (Fin 8) ℂ :=
  ⟨kron8 pauliI pauliI (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))), by
    rw [mem_unitaryGroup_iff, kron8_star, kron8_mul, star_neg, neg_mul_neg,
      mem_unitaryGroup_iff.mp spinHalfTR.2, show star pauliI = pauliI by simp [pauliI_eq_one],
      pauliI_sq, ← pauliI_eq_one, kron8_one]⟩

theorem pauli4_def (a : Fin 4) :
    pauli4 a = match a with | 0 => pauliI | 1 => pauliX | 2 => pauliY | 3 => pauliZ := by
  fin_cases a <;> rfl

@[simp] theorem pauli4_zero : pauli4 0 = pauliI := rfl
@[simp] theorem pauli4_one : pauli4 1 = pauliX := rfl
@[simp] theorem pauli4_two : pauli4 2 = pauliY := rfl
@[simp] theorem pauli4_three : pauli4 3 = pauliZ := rfl

theorem p4CommSign_def (a b : Fin 4) :
    p4CommSign a b = if a = 0 ∨ b = 0 ∨ a = b then 1 else -1 := rfl
theorem p4StarSign_def (a : Fin 4) : p4StarSign a = if a = 2 then -1 else 1 := by
  fin_cases a <;> rfl
theorem p4TauPHSign_def (a : Fin 4) : p4TauPHSign a = if a = 3 then -1 else 1 := rfl
theorem p4TRSign_def (a : Fin 4) : p4TRSign a = if a = 0 then 1 else -1 := rfl

@[simp] theorem p4StarSign_zero : p4StarSign 0 = 1 := rfl
@[simp] theorem p4StarSign_one : p4StarSign 1 = 1 := rfl
@[simp] theorem p4StarSign_two : p4StarSign 2 = -1 := rfl
@[simp] theorem p4StarSign_three : p4StarSign 3 = 1 := rfl

@[simp] theorem p4TauPHSign_zero : p4TauPHSign 0 = 1 := rfl
@[simp] theorem p4TauPHSign_one : p4TauPHSign 1 = 1 := rfl
@[simp] theorem p4TauPHSign_two : p4TauPHSign 2 = 1 := rfl
@[simp] theorem p4TauPHSign_three : p4TauPHSign 3 = -1 := rfl

@[simp] theorem p4TRSign_zero : p4TRSign 0 = 1 := rfl
@[simp] theorem p4TRSign_one : p4TRSign 1 = -1 := rfl
@[simp] theorem p4TRSign_two : p4TRSign 2 = -1 := rfl
@[simp] theorem p4TRSign_three : p4TRSign 3 = -1 := rfl

@[simp] theorem p4CommSign_zero_left (b : Fin 4) : p4CommSign 0 b = 1 := by
  simp [p4CommSign]
@[simp] theorem p4CommSign_zero_right (a : Fin 4) : p4CommSign a 0 = 1 := by
  simp [p4CommSign]
@[simp] theorem p4CommSign_self (a : Fin 4) : p4CommSign a a = 1 := by
  simp [p4CommSign]

theorem k4_def (a b : Fin 4) : k4 a b = kron4 (pauli4 a) (pauli4 b) := rfl
theorem k8_def (a b c : Fin 4) : k8 a b c = kron8 (pauli4 a) (pauli4 b) (pauli4 c) := rfl

@[simp] theorem k4_apply (a b : Fin 4) (i j : Fin 4) :
    k4 a b i j = kron4 (pauli4 a) (pauli4 b) i j := rfl

@[simp] theorem k8_apply (a b c : Fin 4) (i j : Fin 8) :
    k8 a b c i j = kron8 (pauli4 a) (pauli4 b) (pauli4 c) i j := rfl

theorem utTR4_coe :
    (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) =
      kron4 pauliI (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))) := rfl

theorem utTR4_explicit :
    (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) =
      !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  have s0 : finProdFinEquiv.symm (0 : Fin 4) = ((0 : Fin 2), (0 : Fin 2)) := by decide
  have s1 : finProdFinEquiv.symm (1 : Fin 4) = ((0 : Fin 2), (1 : Fin 2)) := by decide
  have s2 : finProdFinEquiv.symm (2 : Fin 4) = ((1 : Fin 2), (0 : Fin 2)) := by decide
  have s3 : finProdFinEquiv.symm (3 : Fin 4) = ((1 : Fin 2), (1 : Fin 2)) := by decide
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [utTR4, kron4, pauliI_eq_one, spinHalfTR_coe, s0, s1, s2, s3]

theorem utTR4_star_explicit :
    star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) =
      !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [utTR4_explicit, Matrix.star_apply]

theorem utTR8_coe :
    (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) =
      kron8 pauliI pauliI (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))) := rfl

theorem k4_three_three_diagonal : k4 3 3 = Matrix.diagonal ![1, -1, -1, 1] := by
  have s0 : finProdFinEquiv.symm (0 : Fin 4) = ((0 : Fin 2), (0 : Fin 2)) := by decide
  have s1 : finProdFinEquiv.symm (1 : Fin 4) = ((0 : Fin 2), (1 : Fin 2)) := by decide
  have s2 : finProdFinEquiv.symm (2 : Fin 4) = ((1 : Fin 2), (0 : Fin 2)) := by decide
  have s3 : finProdFinEquiv.symm (3 : Fin 4) = ((1 : Fin 2), (1 : Fin 2)) := by decide
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [k4, kron4, pauli4, pauliZ_eq_of, s0, s1, s2, s3]

theorem k4_three_three_zero_zero : (k4 3 3) 0 0 = 1 := by
  rw [k4_three_three_diagonal]; simp

theorem k8_three_zero_zero_at_00 :
    (k8 3 0 0) (finProd3Equiv (0, 0, 0)) (finProd3Equiv (0, 0, 0)) = 1 := by
  simp [k8, kron8, pauli4, pauliZ_eq_of, pauliI_eq_one]

theorem k8_three_zero_zero_at_07 :
    (k8 3 0 0) (finProd3Equiv (0, 0, 0)) (finProd3Equiv (1, 1, 1)) = 0 := by
  simp [k8, kron8, pauli4, pauliZ_eq_of, pauliI_eq_one]

theorem k8_two_one_two_at_07 :
    (k8 2 1 2) (finProd3Equiv (0, 0, 0)) (finProd3Equiv (1, 1, 1)) = -1 := by
  simp [k8, kron8, pauli4, pauliY_eq_of, pauliX_eq_of, I_mul_I]

theorem sum3_smul_congr {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℂ} {x₁ x₂ x₃ : M} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) :
    a₁ • x₁ + a₂ • x₂ + a₃ • x₃ = b₁ • x₁ + b₂ • x₂ + b₃ • x₃ := by subst h₁ h₂ h₃; rfl

theorem sum4_smul_congr {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℂ} {x₁ x₂ x₃ x₄ : M} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂)
    (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) :
    a₁ • x₁ + a₂ • x₂ + a₃ • x₃ + a₄ • x₄ = b₁ • x₁ + b₂ • x₂ + b₃ • x₃ + b₄ • x₄ := by
  subst h₁ h₂ h₃ h₄; rfl

theorem i_conj {n : ℕ} (U X : Matrix (Fin n) (Fin n) ℂ) :
    (I • U) * X * ((-I) • U) = U * X * U := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; rw [mul_comm (-I) I]; simp [I_mul_I]

theorem sq_add_noncomm {R : Type*} [Ring R] (A B : R) :
    (A + B) ^ 2 = A ^ 2 + (A * B + B * A) + B ^ 2 := by
  simp only [sq, add_mul, mul_add, add_assoc]; abel

theorem conj_anticomm_pair {n : ℕ} (E₁ E₂ M : Matrix (Fin n) (Fin n) ℂ) (c s : ℝ)
    (h12 : E₁ * E₂ + E₂ * E₁ = 0) (hs1 : E₁ * E₁ = 1) (hs2 : E₂ * E₂ = 1)
    {ε : ℂ} (hE₁ : E₁ * M * E₁ = ε • M) (hE₂ : E₂ * M * E₂ = ε • M) :
    ((c : ℂ) • E₁ + (s : ℂ) • E₂) * M * ((c : ℂ) • E₁ + (s : ℂ) • E₂) =
      (((c ^ 2 + s ^ 2 : ℝ) : ℂ) * ε) • M := by
  have hL1 : E₁ * M = ε • (M * E₁) := by
    calc E₁ * M = (E₁ * M * E₁) * E₁ := by simp only [mul_assoc, hs1, mul_one]
      _ = ε • (M * E₁) := by rw [hE₁, smul_mul_assoc]
  have hL2 : E₂ * M = ε • (M * E₂) := by
    calc E₂ * M = (E₂ * M * E₂) * E₂ := by simp only [mul_assoc, hs2, mul_one]
      _ = ε • (M * E₂) := by rw [hE₂, smul_mul_assoc]
  have hcross : E₁ * M * E₂ + E₂ * M * E₁ = 0 := by
    rw [hL1, hL2, smul_mul_assoc, smul_mul_assoc, mul_assoc M E₁ E₂, mul_assoc M E₂ E₁,
      ← smul_add, ← mul_add, h12, mul_zero, smul_zero]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hE₁, hE₂]
  have hsum : (((c : ℂ) * ((c : ℂ) * ε)) • M + ((c : ℂ) * s) • (E₂ * M * E₁)) +
      (((s : ℂ) * c) • (E₁ * M * E₂) + ((s : ℂ) * ((s : ℂ) * ε)) • M) =
      (((c : ℂ) ^ 2 + (s : ℂ) ^ 2) * ε) • M + ((c : ℂ) * s) • (E₁ * M * E₂ + E₂ * M * E₁) := by
    module
  rw [hsum, hcross, smul_zero, add_zero]; congr 1; push_cast; ring

theorem pauli4_isHermitian (a : Fin 4) : (pauli4 a).IsHermitian := by
  fin_cases a <;> simp [pauli4]

theorem pauli4_sq (a : Fin 4) : pauli4 a * pauli4 a = 1 := by
  fin_cases a <;> simp [pauli4, pauliI_eq_one]

theorem pauli4_mul_comm (a b : Fin 4) :
    pauli4 a * pauli4 b = (p4CommSign a b : ℂ) • (pauli4 b * pauli4 a) := by
  fin_cases a <;> fin_cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauli4, p4CommSign, pauliI_eq_one, pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of]

theorem pauli4_conj (a b : Fin 4) :
    pauli4 a * pauli4 b * pauli4 a = (p4CommSign a b : ℂ) • pauli4 b := by
  rw [pauli4_mul_comm a b, smul_mul_assoc, mul_assoc, pauli4_sq, mul_one]

theorem pauli4_map_star (a : Fin 4) :
    (pauli4 a).map star = (p4StarSign a : ℂ) • pauli4 a := by
  fin_cases a <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauli4, p4StarSign, pauliI_eq_one, pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of]

theorem pauli4_transpose (a : Fin 4) : (pauli4 a)ᵀ = (p4StarSign a : ℂ) • pauli4 a := by
  fin_cases a <;> simp [pauli4, p4StarSign]

theorem pauli4_tauPH (a : Fin 4) :
    pauliX * (pauli4 a)ᵀ * pauliX = (p4TauPHSign a : ℂ) • pauli4 a := by
  rw [pauli4_transpose, mul_smul_comm, smul_mul_assoc]
  fin_cases a <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauli4, p4StarSign, p4TauPHSign, pauliI_eq_one, pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of]

theorem pauli4_tr (a : Fin 4) :
    (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))) * (pauli4 a).map star *
      star (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))) = (p4TRSign a : ℂ) • pauli4 a := by
  have h1 : (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))) = (-I) • pauliY := by
    rw [spinHalfTR_coe, pauliY_eq_of]; ext r c; fin_cases r <;> fin_cases c <;> simp
  have h2 : star (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))) = I • pauliY := by
    rw [h1, star_smul, Matrix.star_eq_conjTranspose, pauliY_conjTranspose]; simp
  rw [h2, h1, pauli4_map_star, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, show pauliY * pauli4 a * pauliY = pauli4 2 * pauli4 a * pauli4 2 from rfl,
    pauli4_conj, smul_smul, smul_smul]
  fin_cases a <;> simp [p4StarSign, p4CommSign, p4TRSign]

theorem k4_isHermitian (a b : Fin 4) : (k4 a b).IsHermitian :=
  kron4_isHermitian (pauli4_isHermitian a) (pauli4_isHermitian b)

theorem k8_isHermitian (a b c : Fin 4) : (k8 a b c).IsHermitian :=
  kron8_isHermitian (pauli4_isHermitian a) (pauli4_isHermitian b) (pauli4_isHermitian c)

theorem k4_sq (a b : Fin 4) : k4 a b * k4 a b = 1 := by
  rw [k4, kron4_mul, pauli4_sq, pauli4_sq, ← pauliI_eq_one, kron4_one]

theorem k8_sq (a b c : Fin 4) : k8 a b c * k8 a b c = 1 := by
  rw [k8, kron8_mul, pauli4_sq, pauli4_sq, pauli4_sq, ← pauliI_eq_one, kron8_one]

theorem k4_mul_comm (a b a' b' : Fin 4) :
    k4 a b * k4 a' b' =
      ((p4CommSign a a' * p4CommSign b b' : ℤ) : ℂ) • (k4 a' b' * k4 a b) := by
  simp only [k4, kron4_mul]
  rw [pauli4_mul_comm a a', pauli4_mul_comm b b', kron4_smul_left, kron4_smul_right, smul_smul]
  push_cast; ring_nf

theorem k8_mul_comm (a b c a' b' c' : Fin 4) :
    k8 a b c * k8 a' b' c' = ((p4CommSign a a' * p4CommSign b b' * p4CommSign c c' : ℤ) : ℂ) •
      (k8 a' b' c' * k8 a b c) := by
  simp only [k8, kron8_mul]
  rw [pauli4_mul_comm a a', pauli4_mul_comm b b', pauli4_mul_comm c c', kron8_smul_left,
    kron8_smul_mid, kron8_smul_right, smul_smul, smul_smul]
  push_cast; ring_nf

theorem k4_conj (a b c d : Fin 4) :
    k4 a b * k4 c d * k4 a b = ((p4CommSign a c * p4CommSign b d : ℤ) : ℂ) • k4 c d := by
  rw [k4_mul_comm, smul_mul_assoc, mul_assoc (k4 c d), k4_sq, mul_one]

theorem k8_conj (a b c d e f : Fin 4) : k8 a b c * k8 d e f * k8 a b c =
    ((p4CommSign a d * p4CommSign b e * p4CommSign c f : ℤ) : ℂ) • k8 d e f := by
  rw [k8_mul_comm, smul_mul_assoc, mul_assoc (k8 d e f), k8_sq, mul_one]

theorem k4_anticomm {a b a' b' : Fin 4} (h : p4CommSign a a' * p4CommSign b b' = -1) :
    k4 a b * k4 a' b' + k4 a' b' * k4 a b = 0 := by rw [k4_mul_comm, h]; simp

theorem k8_anticomm {a b c a' b' c' : Fin 4}
    (h : p4CommSign a a' * p4CommSign b b' * p4CommSign c c' = -1) :
    k8 a b c * k8 a' b' c' + k8 a' b' c' * k8 a b c = 0 := by rw [k8_mul_comm, h]; simp

theorem k8_comm {a b c a' b' c' : Fin 4}
    (h : p4CommSign a a' * p4CommSign b b' * p4CommSign c c' = 1) :
    k8 a b c * k8 a' b' c' = k8 a' b' c' * k8 a b c := by rw [k8_mul_comm, h]; simp

private theorem map_star_neg_spinHalfTR :
    (-((spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ))).map star =
      -(spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ).map star := by
  ext r c; simp only [Matrix.map_apply, Matrix.neg_apply, Complex.star_def, map_neg]

theorem utTR4_sq :
    (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * (utTR4 : Matrix (Fin 4) (Fin 4) ℂ).map star = -1 := by
  change kron4 pauliI (-spinHalfTR) * (kron4 pauliI (-spinHalfTR)).map star = -1
  rw [kron4_map_star, kron4_mul, pauliI_map_star, pauliI_sq, map_star_neg_spinHalfTR,
    neg_mul_neg, spinHalfTR_sq, ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), ← pauliI_eq_one,
    kron4_smul_right, kron4_one, neg_one_smul]

theorem utTR8_sq :
    (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) * (utTR8 : Matrix (Fin 8) (Fin 8) ℂ).map star = -1 := by
  change kron8 pauliI pauliI (-spinHalfTR) * (kron8 pauliI pauliI (-spinHalfTR)).map star = -1
  rw [kron8_map_star, kron8_mul, pauliI_map_star, pauliI_sq, map_star_neg_spinHalfTR,
    neg_mul_neg, spinHalfTR_sq, ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), ← pauliI_eq_one,
    kron8_smul_right, kron8_one, neg_one_smul]

theorem k4_tr (a b : Fin 4) : (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * (k4 a b).map star *
    star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) = ((p4StarSign a * p4TRSign b : ℤ) : ℂ) • k4 a b := by
  change kron4 pauliI (-spinHalfTR) * (kron4 (pauli4 a) (pauli4 b)).map star *
    star (kron4 pauliI (-spinHalfTR)) = _
  rw [kron4_map_star, kron4_star, show star pauliI = pauliI by simp [pauliI_eq_one],
    kron4_mul, kron4_mul, pauliI_eq_one, one_mul, mul_one, pauli4_map_star, pauli4_tr,
    kron4_smul_left, kron4_smul_right, smul_smul]
  congr 1; push_cast; ring

theorem k4_tr_smul (a b : Fin 4) (s : ℝ) :
    (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) * ((s : ℂ) • k4 a b).map star *
      star (utTR4 : Matrix (Fin 4) (Fin 4) ℂ) =
      (((p4StarSign a * p4TRSign b : ℤ) : ℂ) * (s : ℂ)) • k4 a b := by
  have hm : ((s : ℂ) • k4 a b).map star = (s : ℂ) • (k4 a b).map star := by ext i j; simp
  rw [hm, mul_smul_comm, smul_mul_assoc, k4_tr, smul_smul]; congr 1; ring

theorem k8_tr (a b c : Fin 4) : (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) * (k8 a b c).map star *
    star (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) =
    ((p4StarSign a * p4StarSign b * p4TRSign c : ℤ) : ℂ) • k8 a b c := by
  change kron8 pauliI pauliI (-spinHalfTR) * (kron8 (pauli4 a) (pauli4 b) (pauli4 c)).map star *
    star (kron8 pauliI pauliI (-spinHalfTR)) = _
  rw [kron8_map_star, kron8_star, show star pauliI = pauliI by simp [pauliI_eq_one],
    kron8_mul, kron8_mul, pauliI_eq_one]
  simp only [one_mul, mul_one]
  rw [pauli4_map_star a, pauli4_map_star b, pauli4_tr c, kron8_smul_left, kron8_smul_mid,
    kron8_smul_right, smul_smul, smul_smul]
  congr 1; push_cast; ring

theorem k8_tr_smul (a b c : Fin 4) (s : ℝ) :
    (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) * ((s : ℂ) • k8 a b c).map star *
      star (utTR8 : Matrix (Fin 8) (Fin 8) ℂ) =
      (((p4StarSign a * p4StarSign b * p4TRSign c : ℤ) : ℂ) * (s : ℂ)) • k8 a b c := by
  have hm : ((s : ℂ) • k8 a b c).map star = (s : ℂ) • (k8 a b c).map star := by ext i j; simp
  rw [hm, mul_smul_comm, smul_mul_assoc, k8_tr, smul_smul]; congr 1; ring

theorem k8_ph (a b c : Fin 4) : k8 1 0 0 * (k8 a b c)ᵀ * k8 1 0 0 =
    ((p4TauPHSign a * p4StarSign b * p4StarSign c : ℤ) : ℂ) • k8 a b c := by
  change kron8 pauliX pauliI pauliI * (kron8 (pauli4 a) (pauli4 b) (pauli4 c))ᵀ *
    kron8 pauliX pauliI pauliI = _
  rw [kron8_transpose, kron8_mul, kron8_mul, pauliI_eq_one, one_mul, mul_one, one_mul, mul_one,
    pauli4_tauPH a, pauli4_transpose b, pauli4_transpose c, kron8_smul_left, kron8_smul_mid,
    kron8_smul_right, smul_smul, smul_smul]
  congr 1; push_cast; ring

theorem conj_unit_k4_smul (z : ℂ) (hz : z * star z = 1) (a b c d : Fin 4) (s : ℂ) :
    (z • k4 a b) * (s • k4 c d) * star (z • k4 a b) =
      (((p4CommSign a c * p4CommSign b d : ℤ) : ℂ) * s) • k4 c d := by
  have hst : star (k4 a b) = k4 a b := by
    rw [Matrix.star_eq_conjTranspose, (k4_isHermitian a b).eq]
  rw [star_smul, hst]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, k4_conj]
  congr 1; linear_combination s * ((p4CommSign a c * p4CommSign b d : ℤ) : ℂ) * hz

theorem k4_anti_forbids (z : ℂ) (hz : z * star z = 1) (a b c d : Fin 4)
    (hs : p4CommSign a c * p4CommSign b d = -1) (r : ℝ) :
    (z • k4 a b) * ((r : ℂ) • k4 c d) * star (z • k4 a b) = (r : ℂ) • k4 c d → r = 0 := by
  intro h; rw [conj_unit_k4_smul z hz, hs] at h
  have hmul : ((-(r : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = (r : ℂ) • 1 := by
    have hm := congrArg (· * k4 c d) h
    simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, smul_mul_assoc, k4_sq] using hm
  have h00 := congrFun (congrFun hmul 0) 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination -h00 : (2 : ℂ) * r = 0)).resolve_left two_ne_zero)

theorem k4_map_star_smul (a b : Fin 4) (s : ℝ) :
    ((s : ℂ) • k4 a b).map star = (((p4StarSign a * p4StarSign b : ℤ) : ℂ) * (s : ℂ)) • k4 a b := by
  have hm : ((s : ℂ) • k4 a b).map star = (s : ℂ) • (k4 a b).map star := by ext i j; simp
  rw [hm, show (k4 a b).map star = kron4 ((pauli4 a).map star) ((pauli4 b).map star) from
    kron4_map_star _ _, pauli4_map_star, pauli4_map_star, kron4_smul_left, kron4_smul_right,
    smul_smul, smul_smul]
  congr 1; push_cast; ring

/-! ## 3. Clifford Sums, Determinants, and `BlochHamiltonian` Gap Helpers -/

/-- Squaring identity for pairwise anticommuting Hermitian generators with `g i * g i = 1`. -/
theorem clifford_sum_sq {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (v : Fin m → ℝ) (g : Fin m → Matrix d d ℂ) (hsq : ∀ i, g i * g i = 1)
    (hanti : ∀ i j, i < j → g i * g j + g j * g i = 0) :
    (∑ i : Fin m, (v i : ℂ) • g i) ^ 2 = ((∑ i : Fin m, v i ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
  have hp (i j : Fin m) : ((v i : ℂ) * v j) • (g i * g j) + ((v j : ℂ) * v i) • (g j * g i) =
      if i = j then (2 * (v i : ℂ) ^ 2) • (1 : Matrix d d ℂ) else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [ite_eq_right_iff.mpr fun he => absurd he h.ne, mul_comm (v j : ℂ), ← smul_add,
        hanti i j h, smul_zero]
    · simp only [↓reduceIte, ← two_smul ℂ, hsq, smul_smul]; congr 1; ring
    · rw [ite_eq_right_iff.mpr fun he => absurd he h.ne', mul_comm (v j : ℂ), ← smul_add,
        add_comm, hanti j i h, smul_zero]
  refine smul_right_injective (Matrix d d ℂ) (by norm_num : (2 : ℂ) ≠ 0) ?_
  dsimp only; rw [two_smul ℂ, sq, Finset.sum_mul_sum]; simp_rw [smul_mul_smul_comm]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib, hp, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_smul, ← Finset.mul_sum, smul_smul]
  congr 1; push_cast; ring

theorem k4_fin_sum_sq {m : ℕ} (a b : Fin m → Fin 4) (c : Fin m → ℝ)
    (hanti : ∀ i j : Fin m, i < j → p4CommSign (a i) (a j) * p4CommSign (b i) (b j) = -1) :
    (∑ i : Fin m, (c i : ℂ) • k4 (a i) (b i)) ^ 2 =
      ((∑ i : Fin m, c i ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
  clifford_sum_sq c (fun i => k4 (a i) (b i)) (fun _ => k4_sq _ _)
    (fun _ _ hij => k4_anticomm (hanti _ _ hij))

theorem k4_sum3_sq (a₀ b₀ a₁ b₁ a₂ b₂ : Fin 4)
    (hanti : ∀ i j : Fin 3, i < j → p4CommSign (![a₀, a₁, a₂] i) (![a₀, a₁, a₂] j) *
      p4CommSign (![b₀, b₁, b₂] i) (![b₀, b₁, b₂] j) = -1 := by decide) (c₀ c₁ c₂ : ℝ) :
    ((c₀ : ℂ) • k4 a₀ b₀ + (c₁ : ℂ) • k4 a₁ b₁ + (c₂ : ℂ) • k4 a₂ b₂) ^ 2 =
      ((c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] using k4_fin_sum_sq ![a₀, a₁, a₂] ![b₀, b₁, b₂] ![c₀, c₁, c₂] hanti

theorem k4_sum4_sq (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : Fin 4)
    (hanti : ∀ i j : Fin 4, i < j → p4CommSign (![a₁, a₂, a₃, a₄] i) (![a₁, a₂, a₃, a₄] j) *
      p4CommSign (![b₁, b₂, b₃, b₄] i) (![b₁, b₂, b₃, b₄] j) = -1 := by decide) (c₁ c₂ c₃ c₄ : ℝ) :
    ((c₁ : ℂ) • k4 a₁ b₁ + (c₂ : ℂ) • k4 a₂ b₂ + (c₃ : ℂ) • k4 a₃ b₃ +
      (c₄ : ℂ) • k4 a₄ b₄) ^ 2 =
      ((c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simpa only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] using k4_fin_sum_sq ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃, b₄] ![c₁, c₂, c₃, c₄] hanti

theorem k8_sum4_sq (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ : Fin 4)
    (h12 : p4CommSign a₁ a₂ * p4CommSign b₁ b₂ * p4CommSign c₁ c₂ = -1)
    (h13 : p4CommSign a₁ a₃ * p4CommSign b₁ b₃ * p4CommSign c₁ c₃ = -1)
    (h14 : p4CommSign a₁ a₄ * p4CommSign b₁ b₄ * p4CommSign c₁ c₄ = -1)
    (h23 : p4CommSign a₂ a₃ * p4CommSign b₂ b₃ * p4CommSign c₂ c₃ = -1)
    (h24 : p4CommSign a₂ a₄ * p4CommSign b₂ b₄ * p4CommSign c₂ c₄ = -1)
    (h34 : p4CommSign a₃ a₄ * p4CommSign b₃ b₄ * p4CommSign c₃ c₄ = -1) (r₁ r₂ r₃ r₄ : ℝ) :
    ((r₁ : ℂ) • k8 a₁ b₁ c₁ + (r₂ : ℂ) • k8 a₂ b₂ c₂ + (r₃ : ℂ) • k8 a₃ b₃ c₃ +
      (r₄ : ℂ) • k8 a₄ b₄ c₄) ^ 2 =
      ((r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  have hanti : ∀ i j : Fin 4, i < j →
      k8 (![a₁, a₂, a₃, a₄] i) (![b₁, b₂, b₃, b₄] i) (![c₁, c₂, c₃, c₄] i) *
        k8 (![a₁, a₂, a₃, a₄] j) (![b₁, b₂, b₃, b₄] j) (![c₁, c₂, c₃, c₄] j) +
      k8 (![a₁, a₂, a₃, a₄] j) (![b₁, b₂, b₃, b₄] j) (![c₁, c₂, c₃, c₄] j) *
        k8 (![a₁, a₂, a₃, a₄] i) (![b₁, b₂, b₃, b₄] i) (![c₁, c₂, c₃, c₄] i) = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide) | exact k8_anticomm h12 | exact k8_anticomm h13
      | exact k8_anticomm h14 | exact k8_anticomm h23 | exact k8_anticomm h24
      | exact k8_anticomm h34
  simpa only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc] using clifford_sum_sq ![r₁, r₂, r₃, r₄]
    (fun i => k8 (![a₁, a₂, a₃, a₄] i) (![b₁, b₂, b₃, b₄] i) (![c₁, c₂, c₃, c₄] i))
    (fun _ => k8_sq _ _ _) hanti

theorem sum2_sq_of_clifford {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ)
    (hs1 : A₁ * A₁ = 1) (hs2 : A₂ * A₂ = 1) (h12 : A₁ * A₂ + A₂ * A₁ = 0) (c₁ c₂ : ℝ) :
    ((c₁ : ℂ) • A₁ + (c₂ : ℂ) • A₂) ^ 2 =
      ((c₁ ^ 2 + c₂ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
    clifford_sum_sq ![c₁, c₂] ![A₁, A₂] (fun i => by fin_cases i <;> assumption)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide) | exact h12)

theorem det_eq_zero_iff_of_sq_eq_smul_one {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} {r : ℝ} (hsq : A ^ 2 = (r : ℂ) • 1) : A.det = 0 ↔ r = 0 := by
  have hd : A.det ^ 2 = (r : ℂ) ^ n := by
    rw [← det_pow, hsq, det_smul, det_one, mul_one, Fintype.card_fin]
  refine ⟨fun h0 => Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero (by
    rw [h0, zero_pow two_ne_zero] at hd; exact hd.symm)), fun h0 => eq_zero_of_pow_eq_zero (n := 2)
    (by rw [hd, h0, Complex.ofReal_zero, zero_pow (NeZero.ne n)])⟩

theorem BlochHamiltonian.not_hasGapAt_zero_iff_det {d n : ℕ} (H : BlochHamiltonian d n)
    (k : Fin d → ℝ) : ¬ H.HasGapAt k 0 ↔ (H k).det = 0 := by
  rw [H.hasGapAt_iff_det_ne_zero]; simp only [Complex.ofReal_zero, zero_smul, sub_zero, not_not]

theorem BlochHamiltonian.not_hasGapAt_zero_iff_sq {d n : ℕ} [NeZero n] (H : BlochHamiltonian d n)
    {k : Fin d → ℝ} {r : ℝ} (hsq : H k ^ 2 = (r : ℂ) • 1) : ¬ H.HasGapAt k 0 ↔ r = 0 :=
  (H.not_hasGapAt_zero_iff_det k).trans (det_eq_zero_iff_of_sq_eq_smul_one hsq)

theorem BlochHamiltonian.hasGapAt_zero_of_sq_ne {d n : ℕ} [NeZero n] (H : BlochHamiltonian d n)
    {k : Fin d → ℝ} {r : ℝ} (hr : r ≠ 0) (hsq : H k ^ 2 = (r : ℂ) • 1) : H.HasGapAt k 0 := by
  by_contra hgap; exact hr ((H.not_hasGapAt_zero_iff_sq hsq).mp hgap)

theorem sin_sq_sum_eq_zero_iff_isTRIM (k : Fin 3 → ℝ) :
    Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2 = 0 ↔ IsTRIM 3 k := by
  have hs : Real.sin (k 0) ^ 2 + Real.sin (k 1) ^ 2 + Real.sin (k 2) ^ 2 = 0 ↔
      ∀ i : Fin 3, Real.sin (k i) = 0 := by
    refine ⟨fun h i => ?_, fun h => by simp [h 0, h 1, h 2]⟩
    have hsq : Real.sin (k i) ^ 2 = 0 := by
      have s0 := sq_nonneg (Real.sin (k 0)); have s1 := sq_nonneg (Real.sin (k 1))
      have s2 := sq_nonneg (Real.sin (k 2))
      fin_cases i <;> [change Real.sin (k 0) ^ 2 = 0; change Real.sin (k 1) ^ 2 = 0;
        change Real.sin (k 2) ^ 2 = 0] <;> linarith
    exact sq_eq_zero_iff.mp hsq
  rw [hs, isTRIM_def]
  exact forall_congr' fun i => Real.sin_eq_zero_iff.trans (exists_congr fun _ => eq_comm)

/-! ## 4. Continuous Linear Maps and Derivative Helpers for `2`-Band Weyl Nodes -/

/-- `TauCeti.pauli` bundled as an `ℝ`-continuous linear map. -/
noncomputable def pauliCLM : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  { toLinearMap := TauCeti.pauli
    cont := continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j <;>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, TauCeti.pauli_apply,
          Matrix.of_apply] <;> fun_prop }

/-- Coordinate projection `k ↦ k i` bundled as an `ℝ`-continuous linear map. -/
noncomputable def coordCLM (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ where
  toFun k := k i; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := continuous_apply i

/-- Diagonal `3 × 3` Weyl linearization `q ↦ pauli ![q 0, q 1, c * q 2]`. -/
noncomputable def diagWeylCLM (c : ℝ) : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  pauliCLM.comp (ContinuousLinearMap.pi ![coordCLM 0, coordCLM 1, c • coordCLM 2])

theorem diagWeylCLM_lin (c : ℝ) :
    IsTwoBandWeylLinearization (Matrix.diagonal ![1, 1, c]) (diagWeylCLM c) := fun q => by
  change TauCeti.pauli (fun i => ![coordCLM 0, coordCLM 1, c • coordCLM 2] i q) =
    TauCeti.pauli (Matrix.diagonal ![1, 1, c] *ᵥ q)
  congr 1; ext i; fin_cases i <;> simp [coordCLM, mulVec, dotProduct, Fin.sum_univ_three]

theorem weylVelocity_diagWeylCLM (c : ℝ) :
    weylVelocity (diagWeylCLM c : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1, 1, c] := by
  ext a j
  have hvel : ∀ a j, weylVelocity (diagWeylCLM c : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
      a j = TauCeti.pauliCoord (tracelessPart (diagWeylCLM c (Pi.single j 1))) a := fun _ _ => rfl
  have htp : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, tracelessPart A = A - (A.trace / 2) • 1 := fun _ => rfl
  have hpauli : ∀ v : Fin 3 → ℝ, pauliCLM v = TauCeti.pauli v := fun _ => rfl
  have hcoord (i j : Fin 3) : coordCLM i (Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
    simp [coordCLM, Pi.single_apply]
  rw [hvel, htp]; simp only [diagWeylCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_pi', hpauli, TauCeti.trace_pauli, zero_div, zero_smul, sub_zero,
    TauCeti.pauliCoord_pauli, Matrix.diagonal_apply]
  fin_cases a <;> fin_cases j <;> simp [hcoord]

theorem weylChirality_diagWeylCLM_pos {c : ℝ} (h : 0 < c) :
    weylChirality (weylVelocity (diagWeylCLM c : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) =
      1 := by
  rw [weylVelocity_diagWeylCLM, weylChirality_of_det_pos]
  simp [Matrix.det_diagonal, Fin.prod_univ_three, h]

theorem weylChirality_diagWeylCLM_neg {c : ℝ} (h : c < 0) :
    weylChirality (weylVelocity (diagWeylCLM c : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) =
      -1 := by
  rw [weylVelocity_diagWeylCLM, weylChirality_of_det_neg]
  simp [Matrix.det_diagonal, Fin.prod_univ_three, h]

theorem hasFDerivAt_pauli_vec {f₀ f₁ f₂ : (Fin 3 → ℝ) → ℝ} {L₀ L₁ L₂ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {k₀ : Fin 3 → ℝ} (h₀ : HasFDerivAt f₀ L₀ k₀) (h₁ : HasFDerivAt f₁ L₁ k₀)
    (h₂ : HasFDerivAt f₂ L₂ k₀) :
    HasFDerivAt (fun k => TauCeti.pauli ![f₀ k, f₁ k, f₂ k])
      (pauliCLM.comp (ContinuousLinearMap.pi ![L₀, L₁, L₂])) k₀ :=
  HasFDerivAt.comp k₀ pauliCLM.hasFDerivAt <| by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> simpa using ‹_›

theorem hasDerivAt_sin_coord (i : Fin 3) (k₀ : Fin 3 → ℝ) :
    HasFDerivAt (fun k : Fin 3 → ℝ => Real.sin (k i)) (Real.cos (k₀ i) • coordCLM i) k₀ := by
  simpa [Function.comp_def, coordCLM] using
    (Real.hasDerivAt_sin (k₀ i)).comp_hasFDerivAt k₀ (coordCLM i).hasFDerivAt

theorem hasDerivAt_cos_coord (i : Fin 3) (k₀ : Fin 3 → ℝ) :
    HasFDerivAt (fun k : Fin 3 → ℝ => Real.cos (k i)) ((-Real.sin (k₀ i)) • coordCLM i) k₀ := by
  simpa [Function.comp_def, coordCLM, neg_smul] using
    (Real.hasDerivAt_cos (k₀ i)).comp_hasFDerivAt k₀ (coordCLM i).hasFDerivAt

/-! ## 5. Trigonometric Periodicity and Brillouin-Zone Coordinate Helpers -/

theorem sin_add_two_pi_coord (k : Fin 3 → ℝ) (i j : Fin 3) :
    Real.sin ((k + (Pi.single i (2 * Real.pi) : Fin 3 → ℝ)) j) = Real.sin (k j) := by
  simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp [Real.sin_add_two_pi]

theorem cos_add_two_pi_coord (k : Fin 3 → ℝ) (i j : Fin 3) :
    Real.cos ((k + (Pi.single i (2 * Real.pi) : Fin 3 → ℝ)) j) = Real.cos (k j) := by
  simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> simp [Real.cos_add_two_pi]

theorem cos_eq_one_iff_int (t : ℝ) : Real.cos t = 1 ↔ ∃ m : ℤ, t = m * (2 * Real.pi) :=
  (Real.cos_eq_one_iff t).trans (exists_congr fun _ => eq_comm)

theorem sin_int_two_pi (m : ℤ) : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
  simpa [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring] using
    Real.sin_int_mul_pi (2 * m)

theorem eq_zero_of_cos_eq_one_of_mem_Icc {x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) (hc : Real.cos x = 1) : x = 0 := by
  rcases le_total 0 x with h | h
  · exact Real.strictAntiOn_cos.injOn ⟨h, hx.2⟩ ⟨le_rfl, Real.pi_nonneg⟩
      (hc.trans Real.cos_zero.symm)
  · have hneg : -x = 0 := Real.strictAntiOn_cos.injOn ⟨neg_nonneg.mpr h, by linarith [hx.1]⟩
      ⟨le_rfl, Real.pi_nonneg⟩ (by rw [Real.cos_neg, hc, Real.cos_zero])
    linarith

theorem cos_eq_one_or_neg_one_of_sin_eq_zero {x : ℝ} (hs : Real.sin x = 0) :
    Real.cos x = 1 ∨ Real.cos x = -1 :=
  sq_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq x, hs])

theorem xy_zero_of_sin_cos_lt_two {k : Fin 3 → ℝ}
    (hk0 : k 0 ∈ Set.Icc (-Real.pi) Real.pi) (hk1 : k 1 ∈ Set.Icc (-Real.pi) Real.pi)
    (hs0 : Real.sin (k 0) = 0) (hs1 : Real.sin (k 1) = 0)
    (hlt : 2 - Real.cos (k 0) - Real.cos (k 1) < 2) : k 0 = 0 ∧ k 1 = 0 := by
  have c0 : Real.cos (k 0) = 1 := (cos_eq_one_or_neg_one_of_sin_eq_zero hs0).resolve_right
    fun h => by linarith [Real.cos_le_one (k 1)]
  have c1 : Real.cos (k 1) = 1 := (cos_eq_one_or_neg_one_of_sin_eq_zero hs1).resolve_right
    fun h => by linarith [Real.cos_le_one (k 0)]
  exact ⟨eq_zero_of_cos_eq_one_of_mem_Icc hk0 c0, eq_zero_of_cos_eq_one_of_mem_Icc hk1 c1⟩

theorem sin_eq_zero_Ico {t : ℝ} (ht : t ∈ Set.Ico 0 (2 * Real.pi))
    (hs : Real.sin t = 0) : t = 0 ∨ t = Real.pi := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
  have h0 : 0 ≤ m := by exact_mod_cast nonneg_of_mul_nonneg_left (hm ▸ ht.1) Real.pi_pos
  have h2 : m < 2 := by
    exact_mod_cast (lt_of_mul_lt_mul_right (hm ▸ ht.2) Real.pi_pos.le : (m : ℝ) < (2 : ℤ))
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · exact Or.inl (by push_cast at hm; linarith)
  · exact Or.inr (by push_cast at hm; linarith)

theorem sin_eq_sin_Ico {Q z : ℝ} (hQ0 : 0 ≤ Q) (hQpi : Q < Real.pi / 2)
    (hz : z ∈ Set.Ico 0 (2 * Real.pi)) (heq : Real.sin z = Real.sin Q) :
    z = Q ∨ z = Real.pi - Q := by
  have hQ_mem : Q ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], hQpi.le⟩
  rcases le_or_gt z (Real.pi / 2) with hz1 | hz1
  · exact Or.inl (Real.strictMonoOn_sin.injOn ⟨by linarith [Real.pi_pos, hz.1], hz1⟩ hQ_mem heq)
  · rcases le_or_gt z Real.pi with hz2 | hz2
    · have hp : Real.pi - z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith⟩
      have heq' := Real.strictMonoOn_sin.injOn hp hQ_mem (by simpa [Real.sin_pi_sub] using heq)
      exact Or.inr (by linarith)
    · have hsin_neg : Real.sin z < 0 := by
        have hpos : 0 < Real.sin (z - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hz.2])
        rw [show z - Real.pi = -(Real.pi - z) by ring, Real.sin_neg, Real.sin_pi_sub] at hpos
        linarith
      have hsin_nonneg : 0 ≤ Real.sin Q :=
        Real.sin_nonneg_of_nonneg_of_le_pi hQ0 (by linarith [Real.pi_pos])
      linarith

theorem cos_lt_one_of_pos_lt_pi {Q : ℝ} (h0 : 0 < Q) (hpi : Q ≤ Real.pi) :
    Real.cos Q < 1 := by
  simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩ ⟨h0.le, hpi⟩ h0

theorem neg_one_lt_cos_of_pos_lt_pi {Q : ℝ} (h0 : 0 ≤ Q) (hpi : Q < Real.pi) :
    -1 < Real.cos Q := by
  simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨h0, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi

end Papers.arxiv_2508_19329
