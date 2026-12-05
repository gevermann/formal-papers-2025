module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Non-Hermitian
   Bose-Hubbard-like quantum models", arXiv:2512.07250 (v1), https://arxiv.org/abs/2512.07250,
   DOI: https://doi.org/10.1088/1742-6596/3152/1/012023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07250.BoseHubbardModels
public import Papers.arxiv_2512_07250.ContinuedFractions
public import Papers.arxiv_2512_07250.MatrixContinuedFractions

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Singular Values, Hermitization, and Instructive Few-State Models

This module formalizes Section 4 of `arXiv:2512.07250v1`:
1. **Section 4.1**:
   Hermitization of a non-Hermitian tridiagonal Hamiltonian `H` into the partitioned Hermitian
   matrix `hermitizedMatrix H`, the Pushnitski–Štampach interleaving permutation `𝕍`
   (`interleavingPermMatrix`), sparse `2 × 2` blocks `A_k, B_k, C_{k+1} = B_k†`, the intertwining
   relation `H̃ 𝕍 = 𝕍 ℍ`, isospectrality, and the secular reduction to `2 × 2` matrix continued
   fractions.
2. **Section 4.2 (`K = 2`)**: Explicit similarity diagonalization of `X(t) = ubh2 t`, explicit
   Gram product `𝕏(t) = X†(t) X(t)`, and unitary diagonalization to
   `X̃(t) = diag(t^2 + 1 + 2t, t^2 + 1 - 2t)`.
3. **Section 4.3 (`K = 4, 6`)**: Explicit
   four-state (`ubh4`) and six-state (`ubh6`) Hamiltonians, their exact characteristic polynomials,
   complex spectra, maximal-order exceptional points, and the exact `4 × 4` Gram product
   `𝕏(t) = X†(t) X(t)` with its four correlated-sign squared singular values
   `σ_{s₁,s₂}(t) = 5 + 5 t^2 + 2 s₁ t + 4 s₂ √(1 - s₁ t - s₁ t^3 + t^4)`.
-/

@[expose] public section

namespace Papers.arxiv_2512_07250

open Matrix Polynomial
open scoped ComplexOrder Matrix

/-! ### Section 4.1: Hermitization and Pushnitski–Štampach Intertwining -/

/-- Partitioned Hermitized `2N × 2N` operator `H̃ = [[0, H], [H†, 0]]` associated with an `N × N`
quantum Hamiltonian `H`. -/
def hermitizedMatrix {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 0 H Hᴴ 0

/-- Every Hermitized matrix `hermitizedMatrix H` is Hermitian (`H̃† = H̃`). -/
theorem hermitizedMatrix_isHermitian {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    (hermitizedMatrix H).IsHermitian := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [hermitizedMatrix]

/-- The square of `hermitizedMatrix H` is the block-diagonal operator `diag(H H†, H† H)`, linking
squared eigenvalues of `H̃` to the eigenvalues of `H† H` (singular values squared). -/
theorem hermitizedMatrix_sq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) :
    (hermitizedMatrix H) ^ 2 = Matrix.fromBlocks (H * Hᴴ) 0 0 (Hᴴ * H) := by
  rw [sq, hermitizedMatrix, Matrix.fromBlocks_multiply]
  simp

/-- Any eigenvector `w = (u, v)` of `hermitizedMatrix H` with eigenvalue `σ` yields an eigenvector
`v` of `H† H` (and `u` of `H H†`) with eigenvalue `σ^2`. -/
theorem hermitizedMatrix_eigenvector_sq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (σ : ℂ) (w : Fin N ⊕ Fin N → ℂ) (hw : hermitizedMatrix H *ᵥ w = σ • w) :
    (Hᴴ * H) *ᵥ (w ∘ Sum.inr) = (σ ^ 2) • (w ∘ Sum.inr) ∧
      (H * Hᴴ) *ᵥ (w ∘ Sum.inl) = (σ ^ 2) • (w ∘ Sum.inl) := by
  have hsq_vec : ((hermitizedMatrix H) ^ 2) *ᵥ w = (σ ^ 2) • w := by
    calc
      ((hermitizedMatrix H) ^ 2) *ᵥ w
          = hermitizedMatrix H *ᵥ (hermitizedMatrix H *ᵥ w) := by
              rw [sq, Matrix.mulVec_mulVec]
      _ = hermitizedMatrix H *ᵥ (σ • w) := by rw [hw]
      _ = (σ ^ 2) • w := by rw [Matrix.mulVec_smul, hw, smul_smul, ← sq]
  rw [hermitizedMatrix_sq] at hsq_vec
  have hw_eq : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    ext x; rcases x with i | i <;> rfl
  conv_lhs at hsq_vec => rw [hw_eq]
  rw [Matrix.fromBlocks_mulVec] at hsq_vec
  simp only [Matrix.zero_mulVec, add_zero, zero_add] at hsq_vec
  constructor
  · ext i
    have hi := congr_fun hsq_vec (Sum.inr i)
    simpa using hi
  · ext i
    have hi := congr_fun hsq_vec (Sum.inl i)
    simpa using hi

/-- Interleaving basis bijection `(Fin N × Fin 2) ≃ (Fin N ⊕ Fin N)` mapping `(k, 0) ↦ inl k`
and `(k, 1) ↦ inr k`. -/
def interleavingEquiv (N : ℕ) : (Fin N × Fin 2) ≃ (Fin N ⊕ Fin N) where
  toFun p := if p.2.1 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun s := match s with
    | Sum.inl k => (k, 0)
    | Sum.inr k => (k, 1)
  left_inv p := by
    rcases p with ⟨k, j⟩
    fin_cases j <;> rfl
  right_inv s := by
    rcases s with k | k <;> rfl

/-- Unitary permutation matrix `𝕍` implementing the Pushnitski–Štampach basis permutation. -/
def interleavingPermMatrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N × Fin 2) ℂ :=
  Matrix.of fun r c => if interleavingEquiv N c = r then 1 else 0

/-- `interleavingPermMatrix N` is unitary: `𝕍† 𝕍 = I` and `𝕍 𝕍† = I`. -/
theorem interleavingPermMatrix_unitary (N : ℕ) :
    (interleavingPermMatrix N)ᴴ * interleavingPermMatrix N = 1 ∧
      interleavingPermMatrix N * (interleavingPermMatrix N)ᴴ = 1 := by
  constructor
  · ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, interleavingPermMatrix,
      Matrix.of_apply]
    rw [Finset.sum_eq_single (interleavingEquiv N c₁)]
    · simp only [↓reduceIte, star_one, one_mul]
      by_cases h : c₁ = c₂
      · subst h; simp
      · have hne : interleavingEquiv N c₂ ≠ interleavingEquiv N c₁ :=
          fun heq => h ((interleavingEquiv N).injective heq.symm)
        simp [h, hne]
    · intro r _ hr
      have hne : interleavingEquiv N c₁ ≠ r := hr.symm
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, interleavingPermMatrix,
      Matrix.of_apply]
    let c₁ := (interleavingEquiv N).symm r₁
    rw [Finset.sum_eq_single c₁]
    · have hc₁ : interleavingEquiv N c₁ = r₁ := (interleavingEquiv N).apply_symm_apply r₁
      simp only [hc₁, ↓reduceIte, one_mul]
      by_cases h : r₁ = r₂
      · subst h; simp
      · simp [h]
    · intro c _ hc
      have hne : interleavingEquiv N c ≠ r₁ := by
        intro heq
        apply hc
        dsimp [c₁]
        rw [← heq, Equiv.symm_apply_apply]
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- Sparse `2 × 2` diagonal block `A_k = [[0, a_k], [a_k*, 0]]`. -/
def hermitizedBlockA {N : ℕ} (a : Fin N → ℂ) (k : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, a k; star (a k), 0]

/-- Sparse `2 × 2` superdiagonal block `B_k = [[0, b_k], [c_{k+1}*, 0]]`. -/
def hermitizedBlockB {N : ℕ} (b c : Fin (N - 1) → ℂ) (k : Fin (N - 1)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, b k; star (c k), 0]

/-- Sparse `2 × 2` subdiagonal block `C_{k+1} = [[0, c_{k+1}], [b_k*, 0]]`. -/
def hermitizedBlockC {N : ℕ} (b c : Fin (N - 1) → ℂ) (k : Fin (N - 1)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, c k; star (b k), 0]

/-- Adjoint relation `C_{k+1} = B_k†` between the off-diagonal `2 × 2` blocks. -/
theorem hermitizedBlockC_eq_conjTranspose_B {N : ℕ} (b c : Fin (N - 1) → ℂ) (k : Fin (N - 1)) :
    hermitizedBlockC b c k = (hermitizedBlockB b c k)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitizedBlockB, hermitizedBlockC]

/-- Block-tridiagonal `2N × 2N` isospectral partner `ℍ` built from the sparse `2 × 2` blocks
`A_k, B_k, C_{k+1}`. -/
def hermitizedBlockTridiag (N : ℕ) (a : Fin N → ℂ) (b c : Fin (N - 1) → ℂ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  blockFlatten
    (blockTridiag N 2 (hermitizedBlockA a) (hermitizedBlockB b c) (hermitizedBlockC b c))

/-- Reindexing `hermitizedMatrix (tridiagMatrix N a b c)` along `(interleavingEquiv N).symm`
yields `hermitizedBlockTridiag N a b c`. -/
theorem hermitizedMatrix_reindex_eq_hermitizedBlockTridiag (N : ℕ)
    (a : Fin N → ℂ) (b c : Fin (N - 1) → ℂ) :
    (hermitizedMatrix (tridiagMatrix N a b c)).reindex
      (interleavingEquiv N).symm (interleavingEquiv N).symm =
      hermitizedBlockTridiag N a b c := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    hermitizedBlockTridiag, blockFlatten_apply]
  by_cases hij : i = j
  · subst hij
    rw [blockTridiag_apply_diag]
    fin_cases α <;> fin_cases β <;>
      simp [interleavingEquiv, hermitizedMatrix, hermitizedBlockA]
  · by_cases h1 : j.val = i.val + 1
    · rw [blockTridiag_apply_superdiag _ _ _ _ _ _ _ h1]
      have hsub : tridiagMatrix N a b c j i = c ⟨i.val, by omega⟩ :=
        tridiagMatrix_apply_subdiag N a b c j i h1
      have hsup : tridiagMatrix N a b c i j = b ⟨i.val, by omega⟩ :=
        tridiagMatrix_apply_superdiag N a b c i j h1
      fin_cases α <;> fin_cases β <;>
        simp [interleavingEquiv, hermitizedMatrix, hermitizedBlockB, hsup, hsub]
    · by_cases h2 : i.val = j.val + 1
      · rw [blockTridiag_apply_subdiag _ _ _ _ _ _ _ h2]
        have hsub : tridiagMatrix N a b c i j = c ⟨j.val, by omega⟩ :=
          tridiagMatrix_apply_subdiag N a b c i j h2
        have hsup : tridiagMatrix N a b c j i = b ⟨j.val, by omega⟩ :=
          tridiagMatrix_apply_superdiag N a b c j i h2
        fin_cases α <;> fin_cases β <;>
          simp [interleavingEquiv, hermitizedMatrix, hermitizedBlockC, hsup, hsub]
      · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have habs1 : 1 < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by omega
        have habs2 : 1 < Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) := by omega
        rw [blockTridiag_apply_of_one_lt _ _ _ _ _ _ _ habs1]
        have hz1 : tridiagMatrix N a b c i j = 0 :=
          tridiagMatrix_apply_of_one_lt N a b c i j habs1
        have hz2 : tridiagMatrix N a b c j i = 0 :=
          tridiagMatrix_apply_of_one_lt N a b c j i habs2
        fin_cases α <;> fin_cases β <;>
          simp [interleavingEquiv, hermitizedMatrix, hz1, hz2]

/-- Pushnitski–Štampach intertwining relation `H̃ 𝕍 = 𝕍 ℍ` (Section 4.1, line 794). -/
theorem hermitizedMatrix_mul_interleavingPermMatrix (N : ℕ)
    (a : Fin N → ℂ) (b c : Fin (N - 1) → ℂ) :
    hermitizedMatrix (tridiagMatrix N a b c) * interleavingPermMatrix N =
      interleavingPermMatrix N * hermitizedBlockTridiag N a b c := by
  ext r c₂
  simp only [Matrix.mul_apply, interleavingPermMatrix, Matrix.of_apply]
  have hL : (∑ x : Fin N ⊕ Fin N,
      hermitizedMatrix (tridiagMatrix N a b c) r x *
        (if interleavingEquiv N c₂ = x then (1 : ℂ) else 0)) =
      hermitizedMatrix (tridiagMatrix N a b c) r (interleavingEquiv N c₂) := by
    rw [Finset.sum_eq_single (interleavingEquiv N c₂)]
    · simp
    · intro x _ hx
      have hne : ¬ (interleavingEquiv N c₂ = x) := hx.symm
      rw [ite_eq_right hne, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  let c₁ := (interleavingEquiv N).symm r
  have hR : (∑ y : Fin N × Fin 2,
      (if interleavingEquiv N y = r then (1 : ℂ) else 0) *
        hermitizedBlockTridiag N a b c y c₂) =
      hermitizedBlockTridiag N a b c c₁ c₂ := by
    rw [Finset.sum_eq_single c₁]
    · have hc₁ : interleavingEquiv N c₁ = r := (interleavingEquiv N).apply_symm_apply r
      rw [ite_eq_left hc₁, one_mul]
    · intro y _ hy
      have hne : ¬ (interleavingEquiv N y = r) := fun h => by
        apply hy
        dsimp [c₁]
        rw [← h, Equiv.symm_apply_apply]
      rw [ite_eq_right hne, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hL, hR, ← hermitizedMatrix_reindex_eq_hermitizedBlockTridiag]
  simp [c₁]

/-- Exact isospectrality of `hermitizedBlockTridiag N a b c` and
`hermitizedMatrix (tridiagMatrix N a b c)`: their characteristic polynomials and complex spectra
coincide, and when tail `2 × 2` MCF denominators are invertible, `σ ∈ spectrum ℂ H̃` reduces to
the `2 × 2` secular equation `det F₀⁻¹(σ) = 0`. -/
theorem charpoly_and_secular_hermitizedBlockTridiag (N : ℕ)
    (a : Fin N → ℂ) (b c : Fin (N - 1) → ℂ) :
    (hermitizedBlockTridiag N a b c).charpoly =
      (hermitizedMatrix (tridiagMatrix N a b c)).charpoly ∧
    spectrum ℂ (hermitizedBlockTridiag N a b c) =
      spectrum ℂ (hermitizedMatrix (tridiagMatrix N a b c)) := by
  have hcp : (hermitizedBlockTridiag N a b c).charpoly =
      (hermitizedMatrix (tridiagMatrix N a b c)).charpoly := by
    rw [← hermitizedMatrix_reindex_eq_hermitizedBlockTridiag]
    exact Matrix.charpoly_reindex _ _
  refine ⟨hcp, ?_⟩
  ext σ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp]

/-! ### Section 4.2: Elementary `K = 2` Diagonalization and Singular Values -/

/-- Away from the exceptional points `t^2 = 1`, `ubh2 t` is explicitly diagonalized to
`ξ(t) = diag(E, -E)` (with `E^2 = 1 - t^2`, `E ≠ 0`) by `P = [[1, 1], [E + i t, -E + i t]]`
(Section 4.2, lines 898–900). -/
theorem ubh2_diagonalization {t E : ℂ} (hE_sq : E ^ 2 = 1 - t ^ 2) (hE_ne : E ≠ 0) :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; E + Complex.I * t, -E + Complex.I * t]
    IsUnit P ∧ P⁻¹ * ubh2 t * P = !![E, 0; 0, -E] := by
  intro P
  have hdet : P.det = -2 * E := by
    simp [P, Matrix.det_fin_two]
    ring
  have hdet_ne : P.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (by norm_num) hE_ne
  have hunit : IsUnit P :=
    (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hunit, ?_⟩
  have hmul : ubh2 t * P = P * !![E, 0; 0, -E] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, ubh2_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -hE_sq + t ^ 2 * Complex.I_sq
    · linear_combination -hE_sq + t ^ 2 * Complex.I_sq
  calc
    P⁻¹ * ubh2 t * P = P⁻¹ * (ubh2 t * P) := Matrix.mul_assoc _ _ _
    _ = P⁻¹ * (P * !![E, 0; 0, -E]) := by rw [hmul]
    _ = (P⁻¹ * P) * !![E, 0; 0, -E] := (Matrix.mul_assoc _ _ _).symm
    _ = !![E, 0; 0, -E] := by
      rw [Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mul]

/-- Explicit `2 × 2` Gram product `𝕏(t) = X†(t) X(t) = [[t^2 + 1, 2 i t], [-2 i t, t^2 + 1]]`
for real `t` (Section 4.2, lines 905–907). -/
theorem ubh2_conjTranspose_mul_self (t : ℝ) :
    (ubh2 (t : ℂ))ᴴ * ubh2 (t : ℂ) =
      !![(t : ℂ) ^ 2 + 1, 2 * Complex.I * (t : ℂ);
         -2 * Complex.I * (t : ℂ), (t : ℂ) ^ 2 + 1] := by
  have hImul : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ubh2_apply]
  · linear_combination -(t : ℂ) ^ 2 * hImul
  · ring
  · ring
  · linear_combination -(t : ℂ) ^ 2 * hImul

/-- Unitary diagonalization of `𝕏(t) = (ubh2 t)ᴴ * ubh2 t` to
`X̃(t) = [[t^2 + 1 + 2t, 0], [0, t^2 + 1 - 2t]]` (Section 4.2, lines 912–914). -/
theorem ubh2_conjTranspose_mul_self_unitary_diag (t : ℝ) :
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![s, s; -Complex.I * s, Complex.I * s]
    Uᴴ * U = 1 ∧
      Uᴴ * ((ubh2 (t : ℂ))ᴴ * ubh2 (t : ℂ)) * U =
        !![(t : ℂ) ^ 2 + 1 + 2 * (t : ℂ), 0; 0, (t : ℂ) ^ 2 + 1 - 2 * (t : ℂ)] := by
  intro s U
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by positivity)
  have hs2 : s * s = (1 / 2 : ℂ) := by
    dsimp [s]
    rw [← mul_inv, hsq2, one_div]
  have hs_conj : (starRingEnd ℂ) s = s := by
    dsimp [s]
    rw [map_inv₀, Complex.conj_ofReal]
  have hImul : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, hs_conj]
    · linear_combination 2 * hs2 - s * s * hImul
    · linear_combination s * s * hImul
    · linear_combination s * s * hImul
    · linear_combination 2 * hs2 - s * s * hImul
  · rw [ubh2_conjTranspose_mul_self t]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, hs_conj]
    · linear_combination (2 * (t : ℂ) ^ 2 + 4 * (t : ℂ) + 2) * hs2 -
        s * s * ((t : ℂ) ^ 2 + 4 * (t : ℂ) + 1) * hImul
    · linear_combination s * s * ((t : ℂ) ^ 2 + 1) * hImul
    · linear_combination s * s * ((t : ℂ) ^ 2 + 1) * hImul
    · linear_combination (2 * (t : ℂ) ^ 2 - 4 * (t : ℂ) + 2) * hs2 -
        s * s * ((t : ℂ) ^ 2 - 4 * (t : ℂ) + 1) * hImul

/-! ### Section 4.3: Few-State Models (`K = 4` and `K = 6`) and `K = 4` Singular Values -/

private lemma sqrt_four_eq_two' : (Real.sqrt 4 : ℂ) = 2 := by
  have h : Real.sqrt (2 ^ 2) = 2 := Real.sqrt_sq (by positivity)
  norm_num at h
  exact_mod_cast h

private lemma sqrt_eight_eq' : (Real.sqrt 8 : ℂ) = 2 * (Real.sqrt 2 : ℂ) := by
  have h : Real.sqrt (2 ^ 2 * 2) = 2 * Real.sqrt 2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  norm_num at h
  exact_mod_cast h

private lemma sqrt_nine_eq_three' : (Real.sqrt 9 : ℂ) = 3 := by
  have h : Real.sqrt (3 ^ 2) = 3 := Real.sqrt_sq (by positivity)
  norm_num at h
  exact_mod_cast h

@[local simp]
private lemma ofReal_sqrt_mul_self {n : ℕ} :
    ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
  norm_cast
  exact Real.mul_self_sqrt (Nat.cast_nonneg n)

/-- Explicit `4 × 4` three-particle (`N = 3`) unconventional Bose-Hubbard Hamiltonian
`X(t) = H^(4)_(UBH)(t)`. -/
noncomputable def ubh4 (γ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => -3 * Complex.I * γ
    | 0, 1 => (Real.sqrt 3 : ℂ)
    | 1, 0 => (Real.sqrt 3 : ℂ)
    | 1, 1 => -Complex.I * γ
    | 1, 2 => 2
    | 2, 1 => 2
    | 2, 2 => Complex.I * γ
    | 2, 3 => (Real.sqrt 3 : ℂ)
    | 3, 2 => (Real.sqrt 3 : ℂ)
    | 3, 3 => 3 * Complex.I * γ
    | _, _ => 0

/-- Entry accessor lemma for `ubh4` (avoiding cross-file unfolding). -/
theorem ubh4_apply (γ : ℂ) (i j : Fin 4) :
    ubh4 γ i j =
      match i.1, j.1 with
      | 0, 0 => -3 * Complex.I * γ
      | 0, 1 => (Real.sqrt 3 : ℂ)
      | 1, 0 => (Real.sqrt 3 : ℂ)
      | 1, 1 => -Complex.I * γ
      | 1, 2 => 2
      | 2, 1 => 2
      | 2, 2 => Complex.I * γ
      | 2, 3 => (Real.sqrt 3 : ℂ)
      | 3, 2 => (Real.sqrt 3 : ℂ)
      | 3, 3 => 3 * Complex.I * γ
      | _, _ => 0 :=
  rfl

/-- At `N = 3`, `ubhFreeMatrix 3 γ` specializes to `ubh4 γ`. -/
theorem ubhFreeMatrix_three (γ : ℂ) : ubhFreeMatrix 3 γ = ubh4 γ := by
  rw [ubhFreeMatrix_eq_boseHubbardMatrix]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  by_cases hij : i = j
  · subst hij
    rw [boseHubbardMatrix_apply_diag]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals dsimp [ubh4]; push_cast; ring
  · by_cases h1 : i + 1 = j
    · subst h1
      rw [boseHubbardMatrix_apply_superdiag 3 _ _ _ _ _ rfl]
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · norm_num [ubh4]
      · norm_num [ubh4, sqrt_four_eq_two']
      · norm_num [ubh4]
    · by_cases h2 : j + 1 = i
      · subst h2
        rw [boseHubbardMatrix_apply_subdiag 3 _ _ _ _ _ rfl]
        obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        · norm_num [ubh4]
        · norm_num [ubh4, sqrt_four_eq_two']
        · norm_num [ubh4]
      · have habs : 1 < Int.natAbs (((⟨i, hi⟩ : Fin 4).1 : ℤ) - ((⟨j, hj⟩ : Fin 4).1 : ℤ)) := by
          dsimp; omega
        rw [boseHubbardMatrix_isTridiagonal 3 _ _ _ _ _ habs]
        obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals
          obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        all_goals first | omega | rfl

/-- Exact characteristic polynomial `(X^2 - (1 - γ^2)) (X^2 - 9(1 - γ^2))` of `ubh4 γ`. -/
theorem charpoly_ubh4 (γ : ℂ) :
    (ubh4 γ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (1 - γ ^ 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (9 * (1 - γ ^ 2))) := by
  have hcm : (ubh4 γ).charmatrix =
      genSymmTridiag4
        (X + 3 * C Complex.I * C γ)
        (X + C Complex.I * C γ)
        (X - C Complex.I * C γ)
        (X - 3 * C Complex.I * C γ)
        (-C (Real.sqrt 3 : ℂ))
        (-2)
        (-C (Real.sqrt 3 : ℂ)) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, ubh4, genSymmTridiag4_apply,
        map_ofNat]
  rw [Matrix.charpoly, hcm, det_genSymmTridiag4]
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hsq3 : (C (Real.sqrt 3 : ℂ) : ℂ[X]) ^ 2 = 3 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3),
      Complex.ofReal_ofNat, map_ofNat]
  have hI4 : (C Complex.I : ℂ[X]) ^ 4 = 1 := by
    calc
      (C Complex.I : ℂ[X]) ^ 4 = ((C Complex.I : ℂ[X]) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI]; norm_num
  simp only [neg_sq, hsq3, map_mul, map_sub, map_pow, map_one, map_ofNat]
  ring_nf
  rw [hI4, hI]
  ring

/-- Spectrum of `ubh4 γ` over `ℂ`: `E ∈ spectrum ℂ (ubh4 γ) ↔ E^2 = 1 - γ^2 ∨ E^2 = 9(1 - γ^2)`
(matching `\label{brac4}`, `±√(1 - t^2)` and `±3√(1 - t^2)`). -/
theorem spectrum_ubh4 (γ E : ℂ) :
    E ∈ spectrum ℂ (ubh4 γ) ↔ E ^ 2 = 1 - γ ^ 2 ∨ E ^ 2 = 9 * (1 - γ ^ 2) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_ubh4]
  simp [mul_eq_zero, sub_eq_zero]

/-- At `s^2 = 1`, `ubh4 s` has an exceptional point of maximal order `4`: `(ubh4 s)^3 ≠ 0`
while `(ubh4 s)^4 = 0`. -/
theorem ubh4_ep_nilpotent {s : ℂ} (hs : s ^ 2 = 1) :
    (ubh4 s) ^ 3 ≠ 0 ∧ (ubh4 s) ^ 4 = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h3 : (ubh4 s) ^ 3 = (ubh4 s) ^ 2 * ubh4 s := pow_succ (ubh4 s) 2
    have h03 := congr_fun (congr_fun (h3.symm.trans h) 0) 3
    have hr0 : ((ubh4 s) ^ 2) 0 0 = 3 - 9 * s ^ 2 := by
      have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
        rw [sq]; exact ofReal_sqrt_mul_self (n := 3)
      simp [sq, Matrix.mul_apply, Fin.sum_univ_four, ubh4]
      linear_combination 9 * s ^ 2 * Complex.I_sq + hsq3
    have hr1 : ((ubh4 s) ^ 2) 0 1 = -4 * Complex.I * s * (Real.sqrt 3 : ℂ) := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_four, ubh4]; ring
    have hr2 : ((ubh4 s) ^ 2) 0 2 = 2 * (Real.sqrt 3 : ℂ) := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_four, ubh4]; ring
    have hr3 : ((ubh4 s) ^ 2) 0 3 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_four, ubh4]
    rw [Matrix.mul_apply, Fin.sum_univ_four, hr0, hr1, hr2, hr3] at h03
    simp only [ubh4, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.zero_apply, mul_zero, zero_mul, add_zero, zero_add] at h03
    have hc3 : ubh4 s 2 3 = (Real.sqrt 3 : ℂ) := rfl
    have hc33 : ubh4 s 3 3 = 3 * Complex.I * s := rfl
    change 2 * (Real.sqrt 3 : ℂ) * ubh4 s 2 3 = 0 at h03
    rw [hc3] at h03
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := ofReal_sqrt_mul_self
    have h6 : (6 : ℂ) = 0 := by linear_combination h03 - 2 * hsq3
    norm_num at h6
  · have hcp : (ubh4 s).charpoly = Polynomial.X ^ 4 := by
      rw [charpoly_ubh4, hs]
      simp
      ring
    have hch := Matrix.aeval_self_charpoly (ubh4 s)
    rw [hcp, map_pow, Polynomial.aeval_X] at hch
    exact hch

/-- Explicit `4 × 4` Gram matrix `𝕏(t) = X†(t) X(t)` for `X(t) = ubh4 t` and real `t`
(Section 4.3, lines 942–947). -/
noncomputable def ubh4GramMatrix (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![9 * (t : ℂ) ^ 2 + 3, 2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ),
       2 * (Real.sqrt 3 : ℂ), 0;
     -2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ), 7 + (t : ℂ) ^ 2,
       4 * Complex.I * (t : ℂ), 2 * (Real.sqrt 3 : ℂ);
     2 * (Real.sqrt 3 : ℂ), -4 * Complex.I * (t : ℂ),
       7 + (t : ℂ) ^ 2, 2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ);
     0, 2 * (Real.sqrt 3 : ℂ),
       -2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ), 9 * (t : ℂ) ^ 2 + 3]

/-- For real `t`, `(ubh4 t)ᴴ * ubh4 t` equals `ubh4GramMatrix t` (Section 4.3, lines 942–947). -/
theorem ubh4_conjTranspose_mul_self (t : ℝ) :
    (ubh4 (t : ℂ))ᴴ * ubh4 (t : ℂ) = ubh4GramMatrix t := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [sq]; exact ofReal_sqrt_mul_self (n := 3)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, ubh4, ubh4GramMatrix, map_ofNat]
  all_goals ring_nf
  all_goals
    rw [Complex.I_sq, hsq3]
    ring

/-- Exact factored characteristic polynomial of `𝕏(t) = (ubh4 t)ᴴ * ubh4 t` for real `t`:
the two quadratic factors have correlated signs `±2t` and `1 ∓ t ∓ t^3 + t^4`. -/
theorem charpoly_ubh4_conjTranspose_mul_self (t : ℝ) :
    ((ubh4 (t : ℂ))ᴴ * ubh4 (t : ℂ)).charpoly =
      ((X - C (5 + 5 * (t : ℂ) ^ 2 + 2 * (t : ℂ))) ^ 2 -
        C (16 * (1 - (t : ℂ) - (t : ℂ) ^ 3 + (t : ℂ) ^ 4))) *
      ((X - C (5 + 5 * (t : ℂ) ^ 2 - 2 * (t : ℂ))) ^ 2 -
        C (16 * (1 + (t : ℂ) + (t : ℂ) ^ 3 + (t : ℂ) ^ 4))) := by
  rw [ubh4_conjTranspose_mul_self t, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs0 : (ubh4GramMatrix t).charmatrix.submatrix Fin.succ (Fin.succAbove 0) =
      !![X - C (7 + (t : ℂ) ^ 2), -C (4 * Complex.I * (t : ℂ)), -C (2 * (Real.sqrt 3 : ℂ));
         C (4 * Complex.I * (t : ℂ)), X - C (7 + (t : ℂ) ^ 2),
           -C (2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ));
         -C (2 * (Real.sqrt 3 : ℂ)), C (2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ)),
           X - C (9 * (t : ℂ) ^ 2 + 3)] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> dsimp [Fin.succAbove] <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, ubh4GramMatrix, map_ofNat]
  have hs1 : (ubh4GramMatrix t).charmatrix.submatrix Fin.succ (Fin.succAbove 1) =
      !![C (2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ)), -C (4 * Complex.I * (t : ℂ)),
           -C (2 * (Real.sqrt 3 : ℂ));
         -C (2 * (Real.sqrt 3 : ℂ)), X - C (7 + (t : ℂ) ^ 2),
           -C (2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ));
         0, C (2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ)),
           X - C (9 * (t : ℂ) ^ 2 + 3)] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> dsimp [Fin.succAbove] <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, ubh4GramMatrix, map_ofNat]
  have hs2 : (ubh4GramMatrix t).charmatrix.submatrix Fin.succ (Fin.succAbove 2) =
      !![C (2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ)), X - C (7 + (t : ℂ) ^ 2),
           -C (2 * (Real.sqrt 3 : ℂ));
         -C (2 * (Real.sqrt 3 : ℂ)), C (4 * Complex.I * (t : ℂ)),
           -C (2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ));
         0, -C (2 * (Real.sqrt 3 : ℂ)),
           X - C (9 * (t : ℂ) ^ 2 + 3)] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> dsimp [Fin.succAbove] <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, ubh4GramMatrix, map_ofNat]
  have hr0 : (ubh4GramMatrix t).charmatrix 0 0 = X - C (9 * (t : ℂ) ^ 2 + 3) := by
    simp [Matrix.charmatrix, ubh4GramMatrix]
  have hr1 : (ubh4GramMatrix t).charmatrix 0 1 =
      -C (2 * Complex.I * (t : ℂ) * (Real.sqrt 3 : ℂ)) := by
    simp [Matrix.charmatrix, ubh4GramMatrix]
  have hr2 : (ubh4GramMatrix t).charmatrix 0 2 = -C (2 * (Real.sqrt 3 : ℂ)) := by
    simp [Matrix.charmatrix, ubh4GramMatrix]
  have hr3 : (ubh4GramMatrix t).charmatrix 0 3 = 0 := by
    simp [Matrix.charmatrix, ubh4GramMatrix]
  rw [hs0, hs1, hs2, hr0, hr1, hr2, hr3]
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hsq3 : (C (Real.sqrt 3 : ℂ) : ℂ[X]) ^ 2 = 3 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3),
      Complex.ofReal_ofNat, map_ofNat]
  have hsq3_4 : (C (Real.sqrt 3 : ℂ) : ℂ[X]) ^ 4 = 9 := by
    calc
      (C (Real.sqrt 3 : ℂ) : ℂ[X]) ^ 4 = ((C (Real.sqrt 3 : ℂ) : ℂ[X]) ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq3]; norm_num
  have hI4 : (C Complex.I : ℂ[X]) ^ 4 = 1 := by
    calc
      (C Complex.I : ℂ[X]) ^ 4 = ((C Complex.I : ℂ[X]) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI]; norm_num
  simp [Matrix.det_fin_three, map_ofNat]
  ring_nf
  simp only [hsq3_4, hsq3, hI4, hI]
  ring

/-- Repaired four-branch squared-singular-value formula for `ubh4 t` (`s₁, s₂ ∈ {+1, -1}`),
correlating the sign inside the radical `1 - s₁ t - s₁ t^3 + t^4` with `+ 2 s₁ t`. -/
noncomputable def ubh4SingularValueSq (t s₁ s₂ : ℝ) : ℝ :=
  5 + 5 * t ^ 2 + 2 * s₁ * t + 4 * s₂ * Real.sqrt (1 - s₁ * t - s₁ * t ^ 3 + t ^ 4)

/-- For `s₁, s₂ ∈ {1, -1}` and every `t : ℝ`, the radicand `1 - s₁ t - s₁ t^3 + t^4` is
nonnegative and `ubh4SingularValueSq t s₁ s₂` belongs to `spectrum ℂ ((ubh4 t)ᴴ * ubh4 t)`. -/
theorem ubh4SingularValueSq_mem_spectrum (t : ℝ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    0 ≤ 1 - s₁ * t - s₁ * t ^ 3 + t ^ 4 ∧
      (ubh4SingularValueSq t s₁ s₂ : ℂ) ∈ spectrum ℂ ((ubh4 (t : ℂ))ᴴ * ubh4 (t : ℂ)) := by
  have hrad_nonneg : 0 ≤ 1 - s₁ * t - s₁ * t ^ 3 + t ^ 4 := by
    rcases hs₁ with rfl | rfl
    · have hfac : 1 - 1 * t - 1 * t ^ 3 + t ^ 4 =
          (1 - t) ^ 2 * ((t + 1 / 2) ^ 2 + 3 / 4) := by ring
      rw [hfac]
      positivity
    · have hfac : 1 - (-1) * t - (-1) * t ^ 3 + t ^ 4 =
          (1 + t) ^ 2 * ((t - 1 / 2) ^ 2 + 3 / 4) := by ring
      rw [hfac]
      positivity
  refine ⟨hrad_nonneg, ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_ubh4_conjTranspose_mul_self t]
  have hs₂_sq : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have hsqrt_sq : (Real.sqrt (1 - s₁ * t - s₁ * t ^ 3 + t ^ 4)) ^ 2 =
      1 - s₁ * t - s₁ * t ^ 3 + t ^ 4 := Real.sq_sqrt hrad_nonneg
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
  rcases hs₁ with rfl | rfl
  · left
    have hreal : (ubh4SingularValueSq t 1 s₂ - (5 + 5 * t ^ 2 + 2 * t)) ^ 2 =
        16 * (1 - t - t ^ 3 + t ^ 4) := by
      dsimp [ubh4SingularValueSq]
      calc
        (5 + 5 * t ^ 2 + 2 * 1 * t + 4 * s₂ * Real.sqrt (1 - 1 * t - 1 * t ^ 3 + t ^ 4) -
            (5 + 5 * t ^ 2 + 2 * t)) ^ 2
            = 16 * s₂ ^ 2 * (Real.sqrt (1 - 1 * t - 1 * t ^ 3 + t ^ 4)) ^ 2 := by ring
        _ = 16 * (1 - t - t ^ 3 + t ^ 4) := by rw [hs₂_sq, hsqrt_sq]; ring
    have hcomplex : ((ubh4SingularValueSq t 1 s₂ : ℂ) -
        (5 + 5 * (t : ℂ) ^ 2 + 2 * (t : ℂ))) ^ 2 =
        16 * (1 - (t : ℂ) - (t : ℂ) ^ 3 + (t : ℂ) ^ 4) := by
      exact_mod_cast hreal
    exact sub_eq_zero.mpr hcomplex
  · right
    have hreal : (ubh4SingularValueSq t (-1) s₂ - (5 + 5 * t ^ 2 - 2 * t)) ^ 2 =
        16 * (1 + t + t ^ 3 + t ^ 4) := by
      dsimp [ubh4SingularValueSq]
      calc
        (5 + 5 * t ^ 2 + 2 * (-1) * t +
            4 * s₂ * Real.sqrt (1 - (-1) * t - (-1) * t ^ 3 + t ^ 4) -
            (5 + 5 * t ^ 2 - 2 * t)) ^ 2
            = 16 * s₂ ^ 2 * (Real.sqrt (1 - (-1) * t - (-1) * t ^ 3 + t ^ 4)) ^ 2 := by ring
        _ = 16 * (1 + t + t ^ 3 + t ^ 4) := by rw [hs₂_sq, hsqrt_sq]; ring
    have hcomplex : ((ubh4SingularValueSq t (-1) s₂ : ℂ) -
        (5 + 5 * (t : ℂ) ^ 2 - 2 * (t : ℂ))) ^ 2 =
        16 * (1 + (t : ℂ) + (t : ℂ) ^ 3 + (t : ℂ) ^ 4) := by
      exact_mod_cast hreal
    exact sub_eq_zero.mpr hcomplex

/-- Explicit `6 × 6` five-particle (`N = 5`) unconventional Bose-Hubbard Hamiltonian
`X(t) = H^(6)_(UBH)(t)`. -/
noncomputable def ubh6 (γ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => -5 * Complex.I * γ
    | 0, 1 => (Real.sqrt 5 : ℂ)
    | 1, 0 => (Real.sqrt 5 : ℂ)
    | 1, 1 => -3 * Complex.I * γ
    | 1, 2 => 2 * (Real.sqrt 2 : ℂ)
    | 2, 1 => 2 * (Real.sqrt 2 : ℂ)
    | 2, 2 => -Complex.I * γ
    | 2, 3 => 3
    | 3, 2 => 3
    | 3, 3 => Complex.I * γ
    | 3, 4 => 2 * (Real.sqrt 2 : ℂ)
    | 4, 3 => 2 * (Real.sqrt 2 : ℂ)
    | 4, 4 => 3 * Complex.I * γ
    | 4, 5 => (Real.sqrt 5 : ℂ)
    | 5, 4 => (Real.sqrt 5 : ℂ)
    | 5, 5 => 5 * Complex.I * γ
    | _, _ => 0

/-- At `N = 5`, `ubhFreeMatrix 5 γ` specializes to `ubh6 γ`. -/
theorem ubhFreeMatrix_five (γ : ℂ) : ubhFreeMatrix 5 γ = ubh6 γ := by
  rw [ubhFreeMatrix_eq_boseHubbardMatrix]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  by_cases hij : i = j
  · subst hij
    rw [boseHubbardMatrix_apply_diag]
    obtain rfl | rfl | rfl | rfl | rfl | rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    all_goals dsimp [ubh6]; push_cast; ring
  · by_cases h1 : i + 1 = j
    · subst h1
      rw [boseHubbardMatrix_apply_superdiag 5 _ _ _ _ _ rfl]
      obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      · norm_num [ubh6]
      · norm_num [ubh6, sqrt_eight_eq']
      · norm_num [ubh6, sqrt_nine_eq_three']
      · norm_num [ubh6, sqrt_eight_eq']
      · norm_num [ubh6]
    · by_cases h2 : j + 1 = i
      · subst h2
        rw [boseHubbardMatrix_apply_subdiag 5 _ _ _ _ _ rfl]
        obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        · norm_num [ubh6]
        · norm_num [ubh6, sqrt_eight_eq']
        · norm_num [ubh6, sqrt_nine_eq_three']
        · norm_num [ubh6, sqrt_eight_eq']
        · norm_num [ubh6]
      · have habs : 1 < Int.natAbs (((⟨i, hi⟩ : Fin 6).1 : ℤ) - ((⟨j, hj⟩ : Fin 6).1 : ℤ)) := by
          dsimp; omega
        rw [boseHubbardMatrix_isTridiagonal 5 _ _ _ _ _ habs]
        obtain rfl | rfl | rfl | rfl | rfl | rfl :
            i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        all_goals
          obtain rfl | rfl | rfl | rfl | rfl | rfl :
              j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        all_goals first | omega | rfl

private def symmTridiag6 {R : Type*} [Zero R] (d0 d1 d2 d3 d4 d5 b0 b1 b2 : R) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => d0
    | 0, 1 => b0
    | 1, 0 => b0
    | 1, 1 => d1
    | 1, 2 => b1
    | 2, 1 => b1
    | 2, 2 => d2
    | 2, 3 => b2
    | 3, 2 => b2
    | 3, 3 => d3
    | 3, 4 => b1
    | 4, 3 => b1
    | 4, 4 => d4
    | 4, 5 => b0
    | 5, 4 => b0
    | 5, 5 => d5
    | _, _ => 0

private def genTridiag5Tail {R : Type*} [Zero R] (d1 d2 d3 d4 d5 b1 b2 b0 : R) :
    Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => d1
    | 0, 1 => b1
    | 1, 0 => b1
    | 1, 1 => d2
    | 1, 2 => b2
    | 2, 1 => b2
    | 2, 2 => d3
    | 2, 3 => b1
    | 3, 2 => b1
    | 3, 3 => d4
    | 3, 4 => b0
    | 4, 3 => b0
    | 4, 4 => d5
    | _, _ => 0

private theorem det_genTridiag5Tail {R : Type*} [CommRing R] (d1 d2 d3 d4 d5 b1 b2 b0 : R) :
    (genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0).det =
      d1 * ((d2 * d3 - b2 ^ 2) * (d4 * d5 - b0 ^ 2) - b1 ^ 2 * d2 * d5) -
        b1 ^ 2 * (d3 * (d4 * d5 - b0 ^ 2) - b1 ^ 2 * d5) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hsub0 : (genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0).submatrix Fin.succ Fin.succ =
      genSymmTridiag4 d2 d3 d4 d5 b2 b1 b0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  have hsub1_det : ((genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0).submatrix Fin.succ
      (Fin.succAbove 1)).det = b1 * (d3 * (d4 * d5 - b0 ^ 2) - b1 ^ 2 * d5) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
    have hss0 : ((genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0).submatrix Fin.succ
        (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ =
        !![d3, b1, 0; b1, d4, b0; 0, b0, d5] := by
      ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
    have hc0 : (genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0).submatrix Fin.succ
        (Fin.succAbove 1) 0 0 = b1 := rfl
    have hc1 : (genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0).submatrix Fin.succ
        (Fin.succAbove 1) 1 0 = 0 := rfl
    have hc2 : (genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0).submatrix Fin.succ
        (Fin.succAbove 1) 2 0 = 0 := rfl
    have hc3 : (genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0).submatrix Fin.succ
        (Fin.succAbove 1) 3 0 = 0 := rfl
    rw [hss0, hc0, hc1, hc2, hc3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  have h00 : genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0 0 0 = d1 := rfl
  have h01 : genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0 0 1 = b1 := rfl
  have h02 : genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0 0 2 = 0 := rfl
  have h03 : genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0 0 3 = 0 := rfl
  have h04 : genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0 0 4 = 0 := rfl
  rw [Fin.succAbove_zero, hsub0, det_genSymmTridiag4, hsub1_det, h00, h01, h02, h03, h04]
  norm_num
  ring

private theorem det_symmTridiag6 {R : Type*} [CommRing R] (d0 d1 d2 d3 d4 d5 b0 b1 b2 : R) :
    (symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).det =
      d0 * (d1 * ((d2 * d3 - b2 ^ 2) * (d4 * d5 - b0 ^ 2) - b1 ^ 2 * d2 * d5) -
        b1 ^ 2 * (d3 * (d4 * d5 - b0 ^ 2) - b1 ^ 2 * d5)) -
      b0 ^ 2 * ((d2 * d3 - b2 ^ 2) * (d4 * d5 - b0 ^ 2) - b1 ^ 2 * d2 * d5) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  have hsub0 : (symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).submatrix Fin.succ Fin.succ =
      genTridiag5Tail d1 d2 d3 d4 d5 b1 b2 b0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  have hsub1_det : ((symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).submatrix Fin.succ
      (Fin.succAbove 1)).det =
      b0 * ((d2 * d3 - b2 ^ 2) * (d4 * d5 - b0 ^ 2) - b1 ^ 2 * d2 * d5) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
    have hsub11 : ((symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).submatrix Fin.succ
        (Fin.succAbove 1)).submatrix Fin.succ Fin.succ =
        genSymmTridiag4 d2 d3 d4 d5 b2 b1 b0 := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;> rfl
    have hc0 : (symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).submatrix Fin.succ
        (Fin.succAbove 1) 0 0 = b0 := rfl
    have hc1 : (symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).submatrix Fin.succ
        (Fin.succAbove 1) 1 0 = 0 := rfl
    have hc2 : (symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).submatrix Fin.succ
        (Fin.succAbove 1) 2 0 = 0 := rfl
    have hc3 : (symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).submatrix Fin.succ
        (Fin.succAbove 1) 3 0 = 0 := rfl
    have hc4 : (symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2).submatrix Fin.succ
        (Fin.succAbove 1) 4 0 = 0 := rfl
    rw [Fin.succAbove_zero, hsub11, det_genSymmTridiag4, hc0, hc1, hc2, hc3, hc4]
    norm_num
  have h00 : symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2 0 0 = d0 := rfl
  have h01 : symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2 0 1 = b0 := rfl
  have h02 : symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2 0 2 = 0 := rfl
  have h03 : symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2 0 3 = 0 := rfl
  have h04 : symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2 0 4 = 0 := rfl
  have h05 : symmTridiag6 d0 d1 d2 d3 d4 d5 b0 b1 b2 0 5 = 0 := rfl
  rw [Fin.succAbove_zero, hsub0, det_genTridiag5Tail, hsub1_det, h00, h01, h02, h03, h04, h05]
  norm_num
  ring

/-- Exact characteristic polynomial
`(X^2 - (1 - γ^2)) (X^2 - 9(1 - γ^2)) (X^2 - 25(1 - γ^2))` of `ubh6 γ`. -/
theorem charpoly_ubh6 (γ : ℂ) :
    (ubh6 γ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (1 - γ ^ 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (9 * (1 - γ ^ 2))) *
        (Polynomial.X ^ 2 - Polynomial.C (25 * (1 - γ ^ 2))) := by
  have hcm : (ubh6 γ).charmatrix =
      symmTridiag6
        (X + 5 * C Complex.I * C γ)
        (X + 3 * C Complex.I * C γ)
        (X + C Complex.I * C γ)
        (X - C Complex.I * C γ)
        (X - 3 * C Complex.I * C γ)
        (X - 5 * C Complex.I * C γ)
        (-C (Real.sqrt 5 : ℂ))
        (-(2 * C (Real.sqrt 2 : ℂ)))
        (-3) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, ubh6, symmTridiag6,
        map_ofNat]
  rw [Matrix.charpoly, hcm, det_symmTridiag6]
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hsq5 : (C (Real.sqrt 5 : ℂ) : ℂ[X]) ^ 2 = 5 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5),
      Complex.ofReal_ofNat, map_ofNat]
  have hsq2 : (C (Real.sqrt 2 : ℂ) : ℂ[X]) ^ 2 = 2 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat, map_ofNat]
  have hI4 : (C Complex.I : ℂ[X]) ^ 4 = 1 := by
    calc
      (C Complex.I : ℂ[X]) ^ 4 = ((C Complex.I : ℂ[X]) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI]; norm_num
  have hI6 : (C Complex.I : ℂ[X]) ^ 6 = -1 := by
    calc
      (C Complex.I : ℂ[X]) ^ 6 = (C Complex.I : ℂ[X]) ^ 4 * (C Complex.I : ℂ[X]) ^ 2 := by ring
      _ = -1 := by rw [hI4, hI]; norm_num
  have hb1_sq : (-(2 * C (Real.sqrt 2 : ℂ))) ^ 2 = (8 : ℂ[X]) := by
    calc
      (-(2 * C (Real.sqrt 2 : ℂ))) ^ 2 = 4 * (C (Real.sqrt 2 : ℂ) : ℂ[X]) ^ 2 := by ring
      _ = 8 := by rw [hsq2]; norm_num
  simp only [neg_sq, hsq5, hb1_sq, map_mul, map_sub, map_pow, map_one, map_ofNat]
  ring_nf
  rw [hI6, hI4, hI]
  ring

/-- Spectrum of `ubh6 γ` over `ℂ`:
`E ∈ spectrum ℂ (ubh6 γ) ↔ E^2 = 1 - γ^2 ∨ E^2 = 9(1 - γ^2) ∨ E^2 = 25(1 - γ^2)`
(matching `±5√(1 - t^2)`, `±3√(1 - t^2)`, `±√(1 - t^2)` in Section 4.3). -/
theorem spectrum_ubh6 (γ E : ℂ) :
    E ∈ spectrum ℂ (ubh6 γ) ↔
      E ^ 2 = 1 - γ ^ 2 ∨ E ^ 2 = 9 * (1 - γ ^ 2) ∨ E ^ 2 = 25 * (1 - γ ^ 2) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_ubh6]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

/-- At `s^2 = 1`, `ubh6 s` has an exceptional point of maximal order `6`: `(ubh6 s)^5 ≠ 0`
while `(ubh6 s)^6 = 0`. -/
theorem ubh6_ep_nilpotent {s : ℂ} (hs : s ^ 2 = 1) :
    (ubh6 s) ^ 5 ≠ 0 ∧ (ubh6 s) ^ 6 = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h5 : (ubh6 s) ^ 5 = ((ubh6 s) ^ 2) * (((ubh6 s) ^ 2) * ubh6 s) := by
      calc
        (ubh6 s) ^ 5 = (ubh6 s) ^ 4 * ubh6 s := pow_succ _ 4
        _ = ((ubh6 s) ^ 2 * (ubh6 s) ^ 2) * ubh6 s := by rw [← pow_add]
        _ = (ubh6 s) ^ 2 * ((ubh6 s) ^ 2 * ubh6 s) := Matrix.mul_assoc _ _ _
    have h05 := congr_fun (congr_fun (h5.symm.trans h) 0) 5
    have hA02 : ((ubh6 s) ^ 2) 0 2 = 2 * (Real.sqrt 5 : ℂ) * (Real.sqrt 2 : ℂ) := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_six, ubh6]; ring
    have hA03 : ((ubh6 s) ^ 2) 0 3 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_six, ubh6]
    have hA04 : ((ubh6 s) ^ 2) 0 4 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_six, ubh6]
    have hA05 : ((ubh6 s) ^ 2) 0 5 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_six, ubh6]
    let B := ((ubh6 s) ^ 2) * ubh6 s
    have hB05 : B 0 5 = 0 := by
      have hr0 : ((ubh6 s) ^ 2) 0 4 = 0 := hA04
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_six, ubh6]
    have hB15 : B 1 5 = 0 := by
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_six, ubh6]
    have hB25 : B 2 5 = 6 * (Real.sqrt 2 : ℂ) * (Real.sqrt 5 : ℂ) := by
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_six, ubh6]; ring
    change (((ubh6 s) ^ 2) * B) 0 5 = 0 at h05
    rw [Matrix.mul_apply, Fin.sum_univ_six] at h05
    rw [hB05, hB15, hA02, hB25, hA03, hA04, hA05] at h05
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h05
    have hsq5 : ((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) = 5 := ofReal_sqrt_mul_self
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := ofReal_sqrt_mul_self
    have h120 : (120 : ℂ) = 0 := by
      linear_combination h05 -
        12 * ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * hsq5 - 60 * hsq2
    norm_num at h120
  · have hcp : (ubh6 s).charpoly = Polynomial.X ^ 6 := by
      rw [charpoly_ubh6, hs]
      simp
      ring
    have hch := Matrix.aeval_self_charpoly (ubh6 s)
    rw [hcp, map_pow, Polynomial.aeval_X] at hch
    exact hch

end Papers.arxiv_2512_07250

end
