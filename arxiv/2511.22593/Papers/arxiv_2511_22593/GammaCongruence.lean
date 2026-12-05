module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaromir Viswanathan, Olivier Adjoua, César
   Feniou, Siwar Badreddine, Jean-Philip Piquemal, "An Optimized Construction of Lie Algebra
   Generator Pools for Variational Quantum Eigensolvers in Chemistry", arXiv:2511.22593,
   https://arxiv.org/abs/2511.22593, DOI: https://doi.org/10.1038/s42005-026-02879-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2511_22593.LiePrelims
public import Papers.arxiv_2511_22593.PauliStrings

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Anti-Commutation Matrices `Γ_A`, Contractions, and Binary Congruence

This module formalizes the anti-commutation matrix and congruence framework of
Viswanathan–Adjoua–Feniou–Badreddine–Piquemal (`arXiv:2511.22593`, `main.tex` §2.3):

- **Definition 10** (`main.tex:311-312`): anti-commuting pair-wise contraction `contractPool`
  replacing `P_j` by `P_j P_i = (1/2) [P_j, P_i]`, together with `lieClosure_contractPool` proving
  preservation of the generated Lie algebra.
- **Definition 11** (`main.tex:324-335`): the binary anti-commutation
  adjacency matrix `gammaMatrix P ∈ M_{m × m}(𝔽₂)`, proved symmetric with zero diagonal and equal
  to `pauliSymp (v i) (v j)` for Pauli pools.
- **Proposition 13** (`main.tex:350-357`) and **Remark 14**
  (`main.tex:358-361`): `prop_contraction_gammaMatrix`, showing contraction acts on `Γ_A` by
  congruence with the elementary matrix `elementaryAddMatrix i j = I + E_{ij}` (built from standard
  basis columns), plus `prop_transformation_literal_columns_counterexample` refuting the literal
  typo in `main.tex:356` where `e_i, e_j` were described as columns of `Γ_A` instead of `I`.
- **Proposition 15** (`main.tex:364-370`) and the binary alternating
  congruence classification (`main.tex:376`, proved unconditionally via
  `TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis`): every symmetric zero-diagonal matrix over
  `𝔽₂` has even rank (`even_rank_of_isSymm_diag_zero`), is congruent to `canonicalAltMatrix m k`,
  and two such matrices are congruent iff they have the same rank (`matrixCongruent_iff_rank_eq`).
- **Sound forward directions of Theorems 18 & 19** (`theorem:1`, `theorem:2`, `main.tex:393-417`):
  `completePool_gammaMatrix_rank_eq`, `theorem_2_forward_of_mcp`, and `theorem_1_forward_of_mcp`.
-/

public section

namespace Papers.arxiv_2511_22593

open Matrix Finset Module

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isUnit_of_mul_eq_one_zmod2 {a b : ZMod 2} (h : a * b = 1) : IsUnit a :=
  Units.isUnit ⟨a, b, h, by rw [mul_comm, h]⟩

/-! ### Anti-commutation matrix `Γ_A` and binary matrix congruence -/

section GammaMatrix

/-- **Definition 11** (`main.tex:324-335`): the binary anti-commutation
adjacency matrix `Γ_A ∈ M_{m × m}(𝔽₂)` of an indexed pool `P` of `N`-qubit matrices, with entry
`0` if `[P i, P j] = 0` and `1` otherwise. -/
noncomputable def gammaMatrix {N m : ℕ}
    (P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦ by
    classical
    exact if ⁅P i, P j⁆ = 0 then 0 else 1

theorem gammaMatrix_apply {N m : ℕ}
    (P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i j : Fin m) :
    gammaMatrix P i j = by
      classical
      exact if ⁅P i, P j⁆ = 0 then 0 else 1 := by
  rfl

/-- `Γ_A` is always symmetric (`main.tex:334`). -/
theorem gammaMatrix_isSymm {N m : ℕ}
    (P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (gammaMatrix P).IsSymm := by
  classical
  ext i j
  simp only [transpose_apply, gammaMatrix_apply]
  have hiff : ⁅P j, P i⁆ = 0 ↔ ⁅P i, P j⁆ = 0 := by
    rw [← lie_skew (P i) (P j), neg_eq_zero]
  by_cases h : ⁅P i, P j⁆ = 0
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hj ↦ h (hiff.mp hj))]

/-- `Γ_A` always has zero diagonal entries (`main.tex:334`). -/
@[simp]
theorem gammaMatrix_diag {N m : ℕ}
    (P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin m) :
    gammaMatrix P i i = 0 := by
  classical
  simp [gammaMatrix_apply, lie_self]

/-- On skew-Hermitian Pauli strings `P i = skewPauli N (v i)`, `Γ_A(i, j)` equals the binary
symplectic pairing `pauliSymp (v i) (v j)`. -/
theorem gammaMatrix_skewPauli_apply {N m : ℕ} (v : Fin m → PauliVec N) (i j : Fin m) :
    gammaMatrix (fun k ↦ skewPauli N (v k)) i j = pauliSymp (v i) (v j) := by
  classical
  rw [gammaMatrix_apply]
  rcases zmod2_eq_zero_or_one (pauliSymp (v i) (v j)) with h0 | h1
  · rw [ite_eq_left ((skewPauli_lie_eq_zero_iff (v i) (v j)).mpr h0), h0]
  · have hne : ⁅skewPauli N (v i), skewPauli N (v j)⁆ ≠ 0 := by
      intro h0
      have := (skewPauli_lie_eq_zero_iff (v i) (v j)).mp h0
      rw [h1] at this
      exact one_ne_zero this
    rw [ite_eq_right hne, h1]

/-- Congruence relation on square binary matrices (`main.tex:404`): `A ~ B` iff there exists an
invertible matrix `P ∈ GL_m(𝔽₂)` such that `Pᵀ * A * P = B`. -/
def MatrixCongruent {m : ℕ} (A B : Matrix (Fin m) (Fin m) (ZMod 2)) : Prop :=
  ∃ P : Matrix (Fin m) (Fin m) (ZMod 2), IsUnit P.det ∧ Pᵀ * A * P = B

theorem MatrixCongruent.refl {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)) :
    MatrixCongruent A A :=
  ⟨1, by simp, by simp⟩

theorem MatrixCongruent.symm {m : ℕ} {A B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (h : MatrixCongruent A B) : MatrixCongruent B A := by
  rcases h with ⟨P, hP, rfl⟩
  have hPin : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  refine ⟨P⁻¹, ?_, ?_⟩
  · rw [Matrix.det_nonsing_inv]
    exact hP.ringInverse
  · calc (P⁻¹)ᵀ * (Pᵀ * A * P) * P⁻¹
        = ((P⁻¹)ᵀ * Pᵀ) * A * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (P * P⁻¹)ᵀ * A * (P * P⁻¹) := by rw [← Matrix.transpose_mul]
      _ = A := by rw [hPin, transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem MatrixCongruent.trans {m : ℕ} {A B C : Matrix (Fin m) (Fin m) (ZMod 2)}
    (h₁ : MatrixCongruent A B) (h₂ : MatrixCongruent B C) : MatrixCongruent A C := by
  rcases h₁ with ⟨P, hP, rfl⟩
  rcases h₂ with ⟨Q, hQ, rfl⟩
  refine ⟨P * Q, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hP.mul hQ
  · rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem MatrixCongruent.rank_eq {m : ℕ} {A B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (h : MatrixCongruent A B) : A.rank = B.rank := by
  rcases h with ⟨P, hP, rfl⟩
  have hPt : IsUnit Pᵀ.det := by simpa [Matrix.det_transpose] using hP
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hP,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hPt]

/-- Reindexing an indexed pool by a permutation `σ : Equiv.Perm (Fin m)` yields a congruent
`Γ`-matrix (hence `rank (Γ_A)` and the congruence class of `Γ_A` depend only on the unordered set).
-/
theorem gammaMatrix_comp_perm_congruent {N m : ℕ}
    (P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (σ : Equiv.Perm (Fin m)) :
    MatrixCongruent (gammaMatrix P) (gammaMatrix (P ∘ σ)) := by
  let Q : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  let Qinv : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  have hQQ : Q * Qinv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Q, Qinv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : i ≠ σ k := fun h ↦ hk (σ.symm_apply_eq.mpr h).symm
      rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet : IsUnit Q.det := by
    have hmul : Q.det * Qinv.det = 1 := by rw [← Matrix.det_mul, hQQ, Matrix.det_one]
    exact isUnit_of_mul_eq_one_zmod2 hmul
  refine ⟨Q, hdet, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Q, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single (σ i)]
    · rw [ite_eq_left rfl, one_mul]
      simp [gammaMatrix_apply]
    · intro k _ hk
      rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    rw [ite_eq_right hl, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end GammaMatrix

/-! ### Pairwise contractions and Propositions 13 & 15 -/

section Contractions

/-- **Definition 10** (`main.tex:311-312`): contracting `P i` onto `P j` replaces the `j`-th
element by `P j * P i` (which equals `(1/2) [P j, P i]` when `P i, P j` anticommute). -/
noncomputable def contractPool {N m : ℕ}
    (P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i j : Fin m) :
    Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Function.update P j (P j * P i)

/-- When `P i, P j ∈ i P_N^*` anticommute, `P j * P i = (1/2) [P j, P i]` (`main.tex:311`). -/
theorem contractPool_eq_half_lie {N m : ℕ}
    {P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {i j : Fin m}
    (hi : P i ∈ skewPauliStar N) (hj : P j ∈ skewPauliStar N) (hanti : ⁅P i, P j⁆ ≠ 0) :
    contractPool P i j j = (2⁻¹ : ℝ) • ⁅P j, P i⁆ := by
  have hanti' : ⁅P j, P i⁆ ≠ 0 := by
    intro h0; apply hanti; rw [← lie_skew, h0, neg_zero]
  rcases prop_commutator_dichotomy hj hi with h0 | ⟨hlie, _⟩
  · exact absurd h0 hanti'
  · rw [contractPool, Function.update_self, hlie, smul_smul]
    norm_num

/-- Contracting an anticommuting pair `P i, P j ∈ i P_N^*` preserves the generated Lie algebra
`⟨P⟩_Lie` (`main.tex:313`). -/
theorem lieClosure_contractPool {N m : ℕ}
    {P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {i j : Fin m}
    (hi : P i ∈ skewPauliStar N) (hj : P j ∈ skewPauliStar N) (hanti : ⁅P i, P j⁆ ≠ 0) :
    lieClosure ℝ (Set.range (contractPool P i j)) = lieClosure ℝ (Set.range P) := by
  have hij : i ≠ j := by
    intro h; subst h; exact hanti (lie_self _)
  rw [lieClosure_eq_lieSpan, lieClosure_eq_lieSpan]
  apply congrArg LieSubalgebra.toSubmodule
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨k, rfl⟩
    by_cases hkj : k = j
    · subst k
      rw [contractPool_eq_half_lie hi hj hanti]
      exact (LieSubalgebra.lieSpan ℝ _ _).smul_mem _
        ((LieSubalgebra.lieSpan ℝ _ _).lie_mem
          (LieSubalgebra.subset_lieSpan ⟨j, rfl⟩)
          (LieSubalgebra.subset_lieSpan ⟨i, rfl⟩))
    · rw [contractPool, Function.update_of_ne hkj]
      exact LieSubalgebra.subset_lieSpan ⟨k, rfl⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨k, rfl⟩
    by_cases hkj : k = j
    · subst k
      rcases (mem_skewPauliStar_iff.mp hi) with ⟨vi, _, hvi⟩
      rcases (mem_skewPauliStar_iff.mp hj) with ⟨vj, _, hvj⟩
      have hsymp : pauliSymp vj vi = 1 := by
        rcases zmod2_eq_zero_or_one (pauliSymp vj vi) with h0 | h1
        · exfalso
          apply hanti
          rw [← hvi, ← hvj, skewPauli_lie_eq_zero_iff, pauliSymp_comm]
          exact h0
        · exact h1
      have hprod : P j * P i * P i = -P j := by
        rw [Matrix.mul_assoc, ← hvi, skewPauli_mul_self, Matrix.mul_neg, Matrix.mul_one]
      have hprod2 : P i * (P j * P i) = P j := by
        have hswap : P i * P j = -(P j * P i) := by
          have h1 := (skewPauli_lie_of_symp_one hsymp).2.1
          have h2 := (skewPauli_lie_of_symp_one (by rw [pauliSymp_comm]; exact hsymp)).2.1
          rw [hvi, hvj] at h1 h2
          have hsum : (2 : ℝ) • (P i * P j + P j * P i) = 0 := by
            rw [smul_add, ← h2, ← h1, ← lie_skew (P i) (P j), neg_add_cancel]
          have hzero : P i * P j + P j * P i = 0 :=
            (smul_eq_zero.mp hsum).resolve_left (by norm_num)
          exact eq_neg_of_add_eq_zero_left hzero
        rw [← Matrix.mul_assoc, hswap, Matrix.neg_mul, hprod, neg_neg]
      have hrec : P j = (-(2⁻¹ : ℝ)) • ⁅contractPool P i j j, contractPool P i j i⁆ := by
        rw [contractPool, Function.update_self, Function.update_of_ne hij]
        change P j = (-(2⁻¹ : ℝ)) • ((P j * P i) * P i - P i * (P j * P i))
        rw [hprod, hprod2]
        have hneg2 : -P j - P j = (-(2 : ℝ)) • P j := by
          rw [sub_eq_add_neg, neg_smul, two_smul, neg_add]
        rw [hneg2, smul_smul]
        norm_num
      rw [hrec]
      exact (LieSubalgebra.lieSpan ℝ _ _).smul_mem _
        ((LieSubalgebra.lieSpan ℝ _ _).lie_mem
          (LieSubalgebra.subset_lieSpan ⟨j, rfl⟩)
          (LieSubalgebra.subset_lieSpan ⟨i, rfl⟩))
    · have heq : P k = contractPool P i j k := by
        rw [contractPool, Function.update_of_ne hkj]
      rw [heq]
      exact LieSubalgebra.subset_lieSpan ⟨k, rfl⟩

/-- Elementary binary column-addition matrix `E_{i → j} = I + E_{ij} ∈ M_{m × m}(𝔽₂)` whose
columns are the standard basis vectors `e_1, ..., e_i + e_j (at column j), ..., e_m`
(`main.tex:354, 358-361`). -/
@[expose] def elementaryAddMatrix {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  1 + Matrix.single i j 1

theorem elementaryAddMatrix_apply {m : ℕ} (i j r c : Fin m) :
    elementaryAddMatrix i j r c = (if r = c then 1 else 0) + (if r = i ∧ c = j then 1 else 0) := by
  simp only [elementaryAddMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    eq_comm (a := i), eq_comm (a := j)]

theorem elementaryAddMatrix_mul_self {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    elementaryAddMatrix i j * elementaryAddMatrix i j = 1 := by
  have hsq : Matrix.single i j (1 : ZMod 2) * Matrix.single i j 1 = 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.single_apply]
    by_cases hk : j = k
    · subst hk
      have hne : ¬ (i = j ∧ j = c) := fun h ↦ hij h.1
      rw [ite_eq_right hne, mul_zero]
    · have hne : ¬ (i = r ∧ j = k) := fun h ↦ hk h.2
      rw [ite_eq_right hne, zero_mul]
  rw [elementaryAddMatrix, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hsq, add_zero, add_assoc]
  ext r c
  simp only [Matrix.add_apply, zmod2_add_self, add_zero]

theorem isUnit_det_elementaryAddMatrix {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    IsUnit (elementaryAddMatrix i j).det := by
  have hmul : (elementaryAddMatrix i j).det * (elementaryAddMatrix i j).det = 1 := by
    rw [← Matrix.det_mul, elementaryAddMatrix_mul_self hij, Matrix.det_one]
  exact isUnit_of_mul_eq_one_zmod2 hmul

/-- **Proposition 13** (`main.tex:350-357`, with **Remark 14**
`main.tex:358-361`): contracting `P i` onto `P j` (where `P i, P j` anticommute in a pool of
Pauli strings) transforms the adjacency matrix `Γ_A` by congruence with the elementary matrix
`elementaryAddMatrix i j` built from standard basis vectors `e_k`. -/
theorem prop_contraction_gammaMatrix {N m : ℕ}
    {P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hP : ∀ k, P k ∈ skewPauliStar N) {i j : Fin m} (hanti : ⁅P i, P j⁆ ≠ 0) :
    gammaMatrix (contractPool P i j) =
      (elementaryAddMatrix i j)ᵀ * gammaMatrix P * elementaryAddMatrix i j := by
  have hv_ex : ∀ k, ∃ v : PauliVec N, P k = skewPauli N v := fun k ↦ by
    rcases (mem_skewPauliStar_iff.mp (hP k)) with ⟨v, _, hv⟩
    exact ⟨v, hv.symm⟩
  choose v hv using hv_ex
  have hPeq : P = fun k ↦ skewPauli N (v k) := funext hv
  have hsymp_ij : pauliSymp (v j) (v i) = 1 := by
    rcases zmod2_eq_zero_or_one (pauliSymp (v j) (v i)) with h0 | h1
    · exfalso; apply hanti
      rw [hv i, hv j, skewPauli_lie_eq_zero_iff, pauliSymp_comm]; exact h0
    · exact h1
  obtain ⟨_, _, s, hs, hmul⟩ := skewPauli_lie_of_symp_one hsymp_ij
  have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hgamma_c : ∀ r c : Fin m,
      gammaMatrix (contractPool P i j) r c =
        pauliSymp (if r = j then v j + v i else v r) (if c = j then v j + v i else v c) := by
    intro r c
    classical
    have hlie_iff : ∀ k, ∃ c' : ℝ, c' ≠ 0 ∧
        contractPool P i j k = c' • skewPauli N (if k = j then v j + v i else v k) := by
      intro k
      by_cases hkj : k = j
      · subst k
        refine ⟨s, hsne, ?_⟩
        rw [contractPool, Function.update_self, hv j, hv i, hmul, ite_eq_left rfl]
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [contractPool, Function.update_of_ne hkj, hv k, one_smul, ite_eq_right hkj]
    obtain ⟨cr, hcr, hPr⟩ := hlie_iff r
    obtain ⟨cc, hcc, hPc⟩ := hlie_iff c
    rw [gammaMatrix_apply, hPr, hPc, smul_lie, lie_smul, smul_smul]
    have hmul_ne : cr * cc ≠ 0 := mul_ne_zero hcr hcc
    have hzero_iff : (cr * cc) • ⁅skewPauli N (if r = j then v j + v i else v r),
        skewPauli N (if c = j then v j + v i else v c)⁆ = 0 ↔
        pauliSymp (if r = j then v j + v i else v r) (if c = j then v j + v i else v c) = 0 := by
      rw [smul_eq_zero, or_iff_right hmul_ne, skewPauli_lie_eq_zero_iff]
    rcases zmod2_eq_zero_or_one
      (pauliSymp (if r = j then v j + v i else v r) (if c = j then v j + v i else v c))
      with h0 | h1
    · rw [ite_eq_left (hzero_iff.mpr h0), h0]
    · rw [ite_eq_right (fun h ↦ one_ne_zero (h1 ▸ hzero_iff.mp h)), h1]
  ext r c
  rw [hgamma_c r c]
  have hmul_E : ((elementaryAddMatrix i j)ᵀ * gammaMatrix P * elementaryAddMatrix i j) r c =
      (gammaMatrix P r c + if r = j then gammaMatrix P i c else 0) +
        (if c = j then (gammaMatrix P r i + if r = j then gammaMatrix P i i else 0) else 0) := by
    have hleft : ∀ a b : Fin m,
        ((elementaryAddMatrix i j)ᵀ * gammaMatrix P) a b =
          gammaMatrix P a b + if a = j then gammaMatrix P i b else 0 := by
      intro a b
      rw [Matrix.mul_apply]
      simp_rw [transpose_apply, elementaryAddMatrix_apply, add_mul]
      rw [Finset.sum_add_distrib]
      have ha1 : (∑ k : Fin m, (if k = a then (1 : ZMod 2) else 0) * gammaMatrix P k b) =
          gammaMatrix P a b := by simp
      have ha2 : (∑ k : Fin m, (if k = i ∧ a = j then (1 : ZMod 2) else 0) * gammaMatrix P k b) =
          if a = j then gammaMatrix P i b else 0 := by
        by_cases haj : a = j
        · subst a; simp
        · simp [haj]
      rw [ha1, ha2]
    rw [Matrix.mul_apply]
    simp_rw [hleft, elementaryAddMatrix_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have hc1 : (∑ k : Fin m, (gammaMatrix P r k + if r = j then gammaMatrix P i k else 0) *
          (if k = c then 1 else 0)) =
        gammaMatrix P r c + if r = j then gammaMatrix P i c else 0 := by simp
    have hc2 : (∑ k : Fin m, (gammaMatrix P r k + if r = j then gammaMatrix P i k else 0) *
          (if k = i ∧ c = j then 1 else 0)) =
        if c = j then gammaMatrix P r i + if r = j then gammaMatrix P i i else 0 else 0 := by
      by_cases hcj : c = j
      · subst c; simp
      · simp [hcj]
    rw [hc1, hc2]
  rw [hmul_E]
  simp only [hPeq, gammaMatrix_skewPauli_apply, pauliSymp_self]
  by_cases hr : r = j <;> by_cases hc : c = j
  · subst r; subst c
    simp only [↓reduceIte, pauliSymp_self, add_zero, zero_add]
    rw [pauliSymp_comm (v j) (v i)]
    exact (zmod2_add_self _).symm
  · subst r
    simp only [↓reduceIte, hc, add_zero, pauliSymp_add_left]
  · subst c
    simp only [hr, ↓reduceIte, add_zero, pauliSymp_add_right]
  · simp [hr, hc]

/-- **Formalization note / Case-1 counterexample (`main.tex:356`)**: if `e_k` in
Proposition 13 (`prop:transformation`) were literally the `k`-th column of `Γ_A` (instead of the
`k`-th standard basis vector as clarified in Remark 14), then on the 3-element 2-qubit path pool
`{i Z_0, i X_0 Z_1, i X_1}` the matrix `M = Γ_A * E_{0 → 1}` satisfies `Mᵀ * Γ_A * M = 0`, which
does not equal `Γ_{A'}` (rank `2`). -/
theorem prop_transformation_literal_columns_counterexample :
    let v : Fin 3 → PauliVec 2 :=
      ![![0, 0, 1, 0], ![1, 0, 0, 1], ![0, 1, 0, 0]]
    let P : Fin 3 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun k ↦ skewPauli 2 (v k)
    let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := gammaMatrix P * elementaryAddMatrix 0 1
    ⁅P 0, P 1⁆ ≠ 0 ∧ Mᵀ * gammaMatrix P * M ≠ gammaMatrix (contractPool P 0 1) := by
  intro v P M
  have hP : ∀ k, P k ∈ skewPauliStar 2 := fun k ↦
    skewPauli_mem_skewPauliStar (by fin_cases k <;> decide)
  have hanti : ⁅P 0, P 1⁆ ≠ 0 := by
    intro h0
    have hs := (skewPauli_lie_eq_zero_iff (v 0) (v 1)).mp h0
    have h1 : pauliSymp (v 0) (v 1) = 1 := by decide
    rw [h1] at hs
    exact one_ne_zero hs
  refine ⟨hanti, ?_⟩
  rw [prop_contraction_gammaMatrix hP hanti]
  have hG : gammaMatrix P = Matrix.of fun i j ↦ pauliSymp (v i) (v j) := by
    ext i j; exact gammaMatrix_skewPauli_apply v i j
  intro heq
  have h01 := congrFun₂ heq 0 1
  simp only [M, hG] at h01
  revert h01
  decide

/-- Reflexive-transitive closure of anti-commuting pairwise contractions on `m`-element pools of
skew-Hermitian Pauli strings. -/
inductive ContractionReachable {N m : ℕ} :
    (Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) →
    (Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) → Prop
  | refl (P) : ContractionReachable P P
  | step {P Q} {i j : Fin m}
      (hP : ∀ k, P k ∈ skewPauliStar N)
      (hanti : ⁅P i, P j⁆ ≠ 0)
      (hnext : ContractionReachable (contractPool P i j) Q) :
      ContractionReachable P Q

/-- **Proposition 15 (contraction sequence)** (`main.tex:364-370`):
any finite sequence of anti-commuting pairwise contractions preserves the generated Lie algebra and
transforms `Γ_A` by congruence `Pᵀ Γ_A P` with an invertible matrix `P ∈ GL_m(𝔽₂)`. -/
theorem prop_contraction_sequence_congruent {N m : ℕ}
    {P Q : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (h : ContractionReachable P Q) :
    lieClosure ℝ (Set.range P) = lieClosure ℝ (Set.range Q) ∧
      MatrixCongruent (gammaMatrix P) (gammaMatrix Q) := by
  induction h with
  | refl P => exact ⟨rfl, MatrixCongruent.refl _⟩
  | @step P' Q' i j hP hanti _ ih =>
    have hij : i ≠ j := fun h ↦ by subst h; exact hanti (lie_self _)
    have hlie := lieClosure_contractPool (hP i) (hP j) hanti
    have hcong : MatrixCongruent (gammaMatrix P') (gammaMatrix (contractPool P' i j)) :=
      ⟨elementaryAddMatrix i j, isUnit_det_elementaryAddMatrix hij,
        (prop_contraction_gammaMatrix hP hanti).symm⟩
    exact ⟨hlie.symm.trans ih.1, hcong.trans ih.2⟩

end Contractions

/-! ### Classification of symmetric zero-diagonal `𝔽₂`-matrices by even rank (`main.tex:376`) -/

section AlternatingClassification

/-- The canonical block-diagonal alternating binary matrix of size `m × m` with `k` diagonal
blocks `!![0, 1; 1, 0]` on indices `(2t, 2t + 1)` (`t < k`, `2t + 1 < m`) and `0` elsewhere. -/
def canonicalAltMatrix (m k : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (i.1 < 2 * k ∧ i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨
       (j.1 < 2 * k ∧ j.1 % 2 = 0 ∧ i.1 = j.1 + 1)
    then 1 else 0

/-- Over `𝔽₂`, a symmetric matrix with zero diagonal defines an alternating bilinear form. -/
theorem isAlt_toBilin'_of_isSymm_diag_zero {m : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod 2)} (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0) :
    (Matrix.toBilin' A).IsAlt := by
  intro x
  rw [Matrix.toBilin'_apply]
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, x i * A i j * x j =
      (∑ i : Fin m, x i * A i i * x i) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (x i * A i j * x j + x j * A j i * x i)) := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, x i * A i j * x j =
        x i * A i i * x i +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), x i * A i j * x j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), x i * A i j * x j) := by
      intro i
      have hpart : (Finset.univ : Finset (Fin m)) =
          {i} ∪ Finset.univ.filter (fun j : Fin m ↦ i < j) ∪
            Finset.univ.filter (fun j : Fin m ↦ j < i) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · exact Or.inr hlt
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hgt)
      have hd1 : Disjoint ({i} : Finset (Fin m)) (Finset.univ.filter (fun j : Fin m ↦ i < j)) := by
        rw [Finset.disjoint_singleton_left]; simp
      have hd2 : Disjoint ({i} ∪ Finset.univ.filter (fun j : Fin m ↦ i < j))
          (Finset.univ.filter (fun j : Fin m ↦ j < i)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj1 hj2
        rcases hj1 with rfl | hgt
        · exact lt_irrefl _ hj2
        · exact lt_asymm hgt hj2
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    have hswap : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i),
          x i * A i j * x j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          x j * A j i * x i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hdiag0 : (∑ i : Fin m, x i * A i i * x i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hDiag i, mul_zero, zero_mul]
  have hoff0 : (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
      (x i * A i j * x j + x j * A j i * x i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hij : A j i = A i j := by simpa [transpose_apply] using congrFun₂ hSymm i j
    rw [hij]
    have heq : x j * A i j * x i = x i * A i j * x j := by ring
    rw [heq]
    exact zmod2_add_self _
  rw [hdiag0, hoff0, add_zero]

/-- Reindexing equivalence `(Fin k ⊕ Fin k) ⊕ Fin r ≃ Fin m` sending `inl t ↦ 2t`,
`inr t ↦ 2t + 1`, and `inr s ↦ 2k + s` when `2 * k + r = m`. -/
private def altBlockEquiv {m k r : ℕ} (hkr : 2 * k + r = m) :
    (Fin k ⊕ Fin k) ⊕ Fin r ≃ Fin m where
  toFun := fun x ↦ match x with
    | Sum.inl (Sum.inl t) => ⟨2 * t.1, by omega⟩
    | Sum.inl (Sum.inr t) => ⟨2 * t.1 + 1, by omega⟩
    | Sum.inr s => ⟨2 * k + s.1, by omega⟩
  invFun := fun i ↦
    if h : i.1 < 2 * k then
      if i.1 % 2 = 0 then Sum.inl (Sum.inl ⟨i.1 / 2, by omega⟩)
      else Sum.inl (Sum.inr ⟨i.1 / 2, by omega⟩)
    else Sum.inr ⟨i.1 - 2 * k, by omega⟩
  left_inv := fun x ↦ by
    rcases x with (t | t) | s
    · have h1 : 2 * t.1 < 2 * k := by omega
      have h2 : (2 * t.1) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      congr 2; ext; dsimp; omega
    · have h1 : 2 * t.1 + 1 < 2 * k := by omega
      have h2 : (2 * t.1 + 1) % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
      congr 2; ext; dsimp; omega
    · have h1 : ¬ (2 * k + s.1 < 2 * k) := by omega
      simp only [h1, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv := fun i ↦ by
    by_cases h1 : i.1 < 2 * k
    · by_cases h2 : i.1 % 2 = 0
      · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]; ext; dsimp; omega
      · simp only [h1, ↓reduceDIte, h2, ↓reduceIte]; ext; dsimp; omega
    · simp only [h1, ↓reduceDIte]; ext; dsimp; omega

/-- **Classification of symmetric zero-diagonal binary matrices (`main.tex:376`)**, proved via
`TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis`: every symmetric zero-diagonal matrix
`A ∈ M_{m × m}(𝔽₂)` has even rank `2 * k` and is congruent to `canonicalAltMatrix m k`. -/
theorem exists_congruent_canonicalAltMatrix {m : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod 2)} (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0) :
    ∃ k : ℕ, 2 * k = A.rank ∧ MatrixCongruent A (canonicalAltMatrix m k) := by
  let B : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2) := Matrix.toBilin' A
  have hAlt : B.IsAlt := isAlt_toBilin'_of_isSymm_diag_zero hSymm hDiag
  have hRefl : B.IsRefl := hAlt.isRefl
  let R : Submodule (ZMod 2) (Fin m → ZMod 2) := LinearMap.ker B
  obtain ⟨W, hWR⟩ := Submodule.exists_isCompl R
  have hAltW : (B.restrict W).IsAlt := fun w ↦ hAlt w.1
  have hndW : (B.restrict W).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hwR : w.1 ∈ R := by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun u ↦ ?_
      have hu : u ∈ W ⊔ R := by rw [hWR.symm.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hu with ⟨w', hw', r', hr', rfl⟩
      rw [map_add]
      have h1 : B w.1 w' = 0 := by
        have hfun := LinearMap.mem_ker.mp hw
        have hval := congrArg (fun f : W →ₗ[ZMod 2] ZMod 2 ↦ f ⟨w', hw'⟩) hfun
        simpa using hval
      have h2 : B w.1 r' = 0 := hRefl r' w.1 (by
        have hr0 := LinearMap.mem_ker.mp hr'
        exact congrArg (fun f ↦ f w.1) hr0)
      rw [h1, h2, add_zero]
      rfl
    have hbot : w.1 ∈ R ⊓ W := ⟨hwR, w.2⟩
    rw [hWR.inf_eq_bot] at hbot
    exact Subtype.ext (by simpa using hbot)
  obtain ⟨k, bW, hbW⟩ := hAltW.exists_basis_toMatrix_eq_J hndW
  have hfinW : Module.finrank (ZMod 2) W = 2 * k := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_sum, Fintype.card_fin, two_mul]
  have hrank : A.rank = 2 * k := by
    have hrank_toLin : A.rank = Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' A)) :=
      Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun (ZMod 2) (Fin m))
        (Pi.basisFun (ZMod 2) (Fin m))
    have hker_eq : LinearMap.ker (Matrix.toLin' A) = R := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      constructor
      · intro hx
        refine LinearMap.ext fun y ↦ ?_
        change B x y = 0
        rw [Matrix.toBilin'_apply', Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hSymm.eq]
        change (Matrix.toLin' A x) ⬝ᵥ y = 0
        rw [hx, zero_dotProduct]
      · intro hx
        ext i
        have hval := congrArg (fun f : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 ↦
          f (Pi.single i 1)) hx
        change B x (Pi.single i 1) = 0 at hval
        rw [Matrix.toBilin'_apply', Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hSymm.eq] at hval
        simpa [Matrix.toLin'_apply, dotProduct_single] using hval
    have hadd1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
    have hadd2 : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) R =
        Module.finrank (ZMod 2) (Fin m → ZMod 2) := by
      rw [← Submodule.finrank_sup_add_finrank_inf_eq W R, hWR.symm.sup_eq_top,
        hWR.symm.inf_eq_bot, finrank_top, finrank_bot, add_zero]
    rw [hker_eq] at hadd1
    rw [hrank_toLin]
    omega
  let bR := Module.finBasis (ZMod 2) R
  have hdim_sum : 2 * k + Module.finrank (ZMod 2) R = m := by
    have hadd2 : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) R =
        Module.finrank (ZMod 2) (Fin m → ZMod 2) := by
      rw [← Submodule.finrank_sup_add_finrank_inf_eq W R, hWR.symm.sup_eq_top,
        hWR.symm.inf_eq_bot, finrank_top, finrank_bot, add_zero]
    rw [hfinW, Module.finrank_fin_fun] at hadd2
    exact hadd2
  let eCompl : (W × R) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := Submodule.prodEquivOfIsCompl W R hWR.symm
  let bProd : Module.Basis ((Fin k ⊕ Fin k) ⊕ Fin (Module.finrank (ZMod 2) R)) (ZMod 2)
      (Fin m → ZMod 2) :=
    (bW.prod bR).map eCompl
  let c : Module.Basis (Fin m) (ZMod 2) (Fin m → ZMod 2) :=
    bProd.reindex (altBlockEquiv hdim_sum)
  let eStd := Pi.basisFun (ZMod 2) (Fin m)
  let Pmat : Matrix (Fin m) (Fin m) (ZMod 2) := eStd.toMatrix c
  have hPunit : IsUnit Pmat.det := by
    have hmul : Pmat * c.toMatrix eStd = 1 := eStd.toMatrix_mul_toMatrix_flip c
    have hdet : Pmat.det * (c.toMatrix eStd).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_of_mul_eq_one_zmod2 hdet
  refine ⟨k, hrank.symm, ⟨Pmat, hPunit, ?_⟩⟩
  have hcong : Pmatᵀ * LinearMap.BilinForm.toMatrix eStd B * Pmat =
      LinearMap.BilinForm.toMatrix c B :=
    LinearMap.BilinForm.toMatrix_mul_basis_toMatrix eStd c B
  have hBstd : LinearMap.BilinForm.toMatrix eStd B = A := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    simp [eStd, B]
  rw [hBstd] at hcong
  rw [hcong]
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  have hc_eval : ∀ x : (Fin k ⊕ Fin k) ⊕ Fin (Module.finrank (ZMod 2) R),
      bProd x = match x with
        | Sum.inl y => (bW y : Fin m → ZMod 2)
        | Sum.inr s => (bR s : Fin m → ZMod 2) := by
    intro x
    rcases x with y | s <;> simp [bProd, eCompl]
  have hB_bProd : ∀ x y : (Fin k ⊕ Fin k) ⊕ Fin (Module.finrank (ZMod 2) R),
      B (bProd x) (bProd y) = match x, y with
        | Sum.inl u, Sum.inl v => Matrix.J (Fin k) (ZMod 2) u v
        | _, _ => 0 := by
    intro x y
    rw [hc_eval x, hc_eval y]
    rcases x with u | s <;> rcases y with v | t
    · have := congrFun₂ hbW u v
      simpa [LinearMap.BilinForm.toMatrix_apply] using this
    · exact hRefl (bR t).1 (bW u).1 (congrArg (fun f ↦ f (bW u).1) (LinearMap.mem_ker.mp (bR t).2))
    · exact congrArg (fun f ↦ f (bW v).1) (LinearMap.mem_ker.mp (bR s).2)
    · exact congrArg (fun f ↦ f (bR t).1) (LinearMap.mem_ker.mp (bR s).2)
  have hcij : B (c i) (c j) = B (bProd ((altBlockEquiv hdim_sum).symm i))
      (bProd ((altBlockEquiv hdim_sum).symm j)) := by
    simp [c]
  rw [hcij, hB_bProd]
  dsimp only [altBlockEquiv, Equiv.coe_fn_symm_mk, canonicalAltMatrix, Matrix.of_apply]
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  by_cases hi : i.1 < 2 * k <;> by_cases hj : j.1 < 2 * k
  · by_cases hip : i.1 % 2 = 0 <;> by_cases hjp : j.1 % 2 = 0
    · simp only [hi, hj, ↓reduceDIte, hip, hjp, ↓reduceIte]
      have hfalse1 : ¬ (j.1 = i.1 + 1) := by omega
      have hfalse2 : ¬ (i.1 = j.1 + 1) := by omega
      simp [Matrix.J, hfalse1, hfalse2]
    · simp only [hi, hj, ↓reduceDIte, hip, hjp, ↓reduceIte]
      have hiff : (⟨i.1 / 2, by omega⟩ : Fin k) = ⟨j.1 / 2, by omega⟩ ↔ j.1 = i.1 + 1 := by
        simp only [Fin.mk.injEq]; omega
      simp only [Matrix.J, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply, hiff,
        false_and, or_false, true_and]
      split_ifs <;> simp [hneg1]
    · simp only [hi, hj, ↓reduceDIte, hip, hjp, ↓reduceIte]
      have hiff : (⟨i.1 / 2, by omega⟩ : Fin k) = ⟨j.1 / 2, by omega⟩ ↔ i.1 = j.1 + 1 := by
        simp only [Fin.mk.injEq]; omega
      simp only [Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.one_apply, hiff,
        false_and, false_or, true_and]
    · simp only [hi, hj, ↓reduceDIte, hip, hjp, ↓reduceIte]
      simp [Matrix.J]
  · have hnot : ¬ ((i.1 < 2 * k ∧ i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨
        (j.1 < 2 * k ∧ j.1 % 2 = 0 ∧ i.1 = j.1 + 1)) := by omega
    rw [ite_eq_right hnot]
    simp only [hi, hj, ↓reduceDIte]
    split_ifs <;> rfl
  · have hnot : ¬ ((i.1 < 2 * k ∧ i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨
        (j.1 < 2 * k ∧ j.1 % 2 = 0 ∧ i.1 = j.1 + 1)) := by omega
    rw [ite_eq_right hnot]
    simp only [hi, hj, ↓reduceDIte]
  · have hnot : ¬ ((i.1 < 2 * k ∧ i.1 % 2 = 0 ∧ j.1 = i.1 + 1) ∨
        (j.1 < 2 * k ∧ j.1 % 2 = 0 ∧ i.1 = j.1 + 1)) := by omega
    rw [ite_eq_right hnot]
    simp only [hi, hj, ↓reduceDIte]

/-- Every symmetric zero-diagonal matrix over `𝔽₂` has even rank (`main.tex:376`). -/
theorem even_rank_of_isSymm_diag_zero {m : ℕ}
    {A : Matrix (Fin m) (Fin m) (ZMod 2)} (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0) :
    Even A.rank := by
  obtain ⟨k, hk, _⟩ := exists_congruent_canonicalAltMatrix hSymm hDiag
  exact ⟨k, by omega⟩

/-- **Complete congruence classification of symmetric zero-diagonal `𝔽₂`-matrices**
(`main.tex:376`): two symmetric zero-diagonal binary matrices of the same size are congruent over
`𝔽₂` if and only if they have the same rank. -/
theorem matrixCongruent_iff_rank_eq {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hAsymm : A.IsSymm) (hAdiag : ∀ i, A i i = 0)
    (hBsymm : B.IsSymm) (hBdiag : ∀ i, B i i = 0) :
    MatrixCongruent A B ↔ A.rank = B.rank := by
  constructor
  · exact MatrixCongruent.rank_eq
  · intro hrank
    obtain ⟨kA, hkA, hAcong⟩ := exists_congruent_canonicalAltMatrix hAsymm hAdiag
    obtain ⟨kB, hkB, hBcong⟩ := exists_congruent_canonicalAltMatrix hBsymm hBdiag
    have hk : kA = kB := by omega
    subst hk
    exact hAcong.trans hBcong.symm

/-- **Proposition 15 (canonical reduction)** (`main.tex:364-370, 376`): for any indexed pool `P`
of matrices, there exists an invertible binary matrix `Q ∈ GL_m(𝔽₂)` transforming `Γ_P` to the
canonical block-diagonal form `canonicalAltMatrix m ((gammaMatrix P).rank / 2)`. -/
theorem prop_gammaMatrix_congruent_canonical {N m : ℕ}
    (P : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    MatrixCongruent (gammaMatrix P) (canonicalAltMatrix m ((gammaMatrix P).rank / 2)) := by
  obtain ⟨k, hk, hcong⟩ := exists_congruent_canonicalAltMatrix
    (gammaMatrix_isSymm P) (gammaMatrix_diag P)
  have hkdiv : (gammaMatrix P).rank / 2 = k := by omega
  rwa [hkdiv]

end AlternatingClassification

/-! ### Binary-span rank invariance and sound forward directions of Theorems 1 & 2 -/

section ForwardTheorems

/-- The standard symplectic bilinear form on `PauliVec N = Fin (2 * N) → ZMod 2`. -/
def pauliSympBilin (N : ℕ) : LinearMap.BilinForm (ZMod 2) (PauliVec N) :=
  LinearMap.mk₂ (ZMod 2) pauliSymp pauliSymp_add_left pauliSymp_smul_left
    pauliSymp_add_right pauliSymp_smul_right

@[simp]
theorem pauliSympBilin_apply {N : ℕ} (v w : PauliVec N) :
    pauliSympBilin N v w = pauliSymp v w := by rfl

/-- If every element of `A` is a skew Pauli string with binary vector in a subspace
`W ≤ PauliVec N`, then the entire Lie closure `⟨A⟩_Lie` lies in `span_ℝ { i P(v) | v ∈ W }`. -/
theorem lieClosure_skewPauli_le_span_subspace {N : ℕ}
    (W : Submodule (ZMod 2) (PauliVec N))
    {A : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)}
    (hA : ∀ a ∈ A, ∃ v ∈ W, a = skewPauli N v) :
    lieClosure ℝ A ≤ Submodule.span ℝ { M | ∃ v ∈ W, M = skewPauli N v } := by
  let S : Set (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := { M | ∃ v ∈ W, M = skewPauli N v }
  let K : LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :=
    { Submodule.span ℝ S with
      lie_mem' := fun {x y} hx hy ↦ by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨v, hv, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨w, hw, rfl⟩
            rcases zmod2_eq_zero_or_one (pauliSymp v w) with h0 | h1
            · rw [skewPauli_lie_eq_zero_of_symp_zero h0]; exact Submodule.zero_mem _
            · obtain ⟨_, hlie, s, _, hmul⟩ := skewPauli_lie_of_symp_one h1
              rw [hlie, hmul, smul_smul]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v + w, W.add_mem hv hw, rfl⟩)
          · simp
          · intro y₁ y₂ _ _ hy₁ hy₂
            rw [lie_add]; exact Submodule.add_mem _ hy₁ hy₂
          · intro c y' _ hy'
            rw [lie_smul]; exact Submodule.smul_mem _ _ hy'
        · simp
        · intro x₁ x₂ _ _ hx₁ hx₂
          rw [add_lie]; exact Submodule.add_mem _ hx₁ hx₂
        · intro c x' _ hx'
          rw [smul_lie]; exact Submodule.smul_mem _ _ hx' }
  rw [lieClosure_eq_lieSpan]
  have hle : LieSubalgebra.lieSpan ℝ _ A ≤ K :=
    LieSubalgebra.lieSpan_le.mpr fun a ha ↦ Submodule.subset_span (hA a ha)
  exact hle

/-- If `skewPauli N w` lies in `span_ℝ { skewPauli N v | v ∈ W }`, then `w ∈ W`. -/
theorem mem_subspace_of_skewPauli_mem_span {N : ℕ}
    {W : Submodule (ZMod 2) (PauliVec N)} {w : PauliVec N}
    (hw : skewPauli N w ∈ Submodule.span ℝ { M | ∃ v ∈ W, M = skewPauli N v }) :
    w ∈ W := by
  by_contra hnot
  have hmem_image : skewPauli N w ∈ Submodule.span ℝ (skewPauli N '' (W : Set (PauliVec N))) := by
    convert hw using 2
    ext M
    simp [eq_comm]
  have hdisj : w ∉ (W : Set (PauliVec N)) := hnot
  exact (skewPauli_linearIndependent_real N).notMem_span_image hdisj hmem_image

/-- Any two Pauli pools generating the same Lie algebra have the exact same `𝔽₂`-span of binary
vectors. -/
theorem pauliSpan_eq_of_lieClosure_eq {N m₁ m₂ : ℕ}
    {v₁ : Fin m₁ → PauliVec N} {v₂ : Fin m₂ → PauliVec N}
    (hEq : lieClosure ℝ (Set.range (fun i ↦ skewPauli N (v₁ i))) =
           lieClosure ℝ (Set.range (fun j ↦ skewPauli N (v₂ j)))) :
    Submodule.span (ZMod 2) (Set.range v₁) = Submodule.span (ZMod 2) (Set.range v₂) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : skewPauli N (v₁ i) ∈
        lieClosure ℝ (Set.range (fun j ↦ skewPauli N (v₂ j))) := by
      rw [← hEq]
      exact subset_lieClosure _ ⟨i, rfl⟩
    have hle := lieClosure_skewPauli_le_span_subspace (Submodule.span (ZMod 2) (Set.range v₂))
      (A := Set.range (fun j ↦ skewPauli N (v₂ j)))
      (by rintro _ ⟨j, rfl⟩; exact ⟨v₂ j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩)
    exact mem_subspace_of_skewPauli_mem_span (hle hmem)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem : skewPauli N (v₂ j) ∈
        lieClosure ℝ (Set.range (fun i ↦ skewPauli N (v₁ i))) := by
      rw [hEq]
      exact subset_lieClosure _ ⟨j, rfl⟩
    have hle := lieClosure_skewPauli_le_span_subspace (Submodule.span (ZMod 2) (Set.range v₁))
      (A := Set.range (fun i ↦ skewPauli N (v₁ i)))
      (by rintro _ ⟨i, rfl⟩; exact ⟨v₁ i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)
    exact mem_subspace_of_skewPauli_mem_span (hle hmem)

/-- The `𝔽₂`-rank of `Γ_A` equals the rank of the symplectic bilinear form restricted to the
`𝔽₂`-span `W = span_{𝔽₂}(range v)` of the pool's binary vectors. -/
theorem gammaMatrix_rank_eq_finrank_range_restrict {N m : ℕ} (v : Fin m → PauliVec N) :
    (gammaMatrix (fun i ↦ skewPauli N (v i))).rank =
      Module.finrank (ZMod 2)
        (LinearMap.range
          ((pauliSympBilin N).restrict (Submodule.span (ZMod 2) (Set.range v)))) := by
  let W := Submodule.span (ZMod 2) (Set.range v)
  let G := gammaMatrix (fun i ↦ skewPauli N (v i))
  let BW : W →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) := (pauliSympBilin N).restrict W
  let T : (Fin m → ZMod 2) →ₗ[ZMod 2] W :=
    { toFun := fun c ↦ ⟨∑ i : Fin m, c i • v i,
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      map_add' := fun c₁ c₂ ↦ by
        ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext; simp [Finset.smul_sum, smul_smul] }
  have hTsurj : Function.Surjective T := by
    rintro ⟨x, hx⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, Subtype.ext rfl⟩
  let Tdual : (W →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun φ i ↦ φ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hTdual_inj : Function.Injective Tdual := by
    intro φ₁ φ₂ h
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨c, hc⟩ := hTsurj w
    have hcx : w = ∑ i : Fin m, c i • (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : W) := by
      rw [← hc]
      ext
      simp [T]
    rw [hcx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : φ₁ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ =
        φ₂ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ := congrFun h i
    rw [map_smul, map_smul, hi]
  have hfactor : Matrix.toLin' G = Tdual.comp (BW.comp T) := by
    refine LinearMap.ext fun c ↦ ?_
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, LinearMap.comp_apply, Tdual,
      LinearMap.coe_mk, AddHom.coe_mk, BW, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, pauliSympBilin_apply, T]
    have hsum : pauliSymp (∑ j : Fin m, c j • v j) (v i) =
        ∑ j : Fin m, c j * pauliSymp (v j) (v i) := by
      have hlin := map_sum (pauliSympBilin N) (fun j ↦ c j • v j) Finset.univ
      have hval := congrArg (fun f : PauliVec N →ₗ[ZMod 2] ZMod 2 ↦ f (v i)) hlin
      simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        pauliSympBilin_apply] at hval
      exact hval
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [G]
    rw [gammaMatrix_skewPauli_apply, pauliSymp_comm (v i) (v j), mul_comm]
  rw [Matrix.rank_eq_finrank_range_toLin G (Pi.basisFun (ZMod 2) (Fin m))
    (Pi.basisFun (ZMod 2) (Fin m))]
  change Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' G)) = _
  rw [hfactor, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hTsurj,
    Submodule.map_top]
  exact ((Submodule.equivMapOfInjective Tdual hTdual_inj (LinearMap.range BW)).symm).finrank_eq

/-- **Rank invariance across all complete Pauli pools**: any two complete pools of skew-Hermitian
Pauli strings generating the same Lie subalgebra `g ≤ su(2^N)` have the exact same `Γ`-matrix rank.
-/
theorem completePool_gammaMatrix_rank_eq {N m₁ m₂ : ℕ}
    {g : LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)}
    {P₁ : Fin m₁ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    {P₂ : Fin m₂ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hP₁ : ∀ i, P₁ i ∈ skewPauliStar N) (hP₂ : ∀ j, P₂ j ∈ skewPauliStar N)
    (hc₁ : IsCompletePool ℝ g (Set.range P₁)) (hc₂ : IsCompletePool ℝ g (Set.range P₂)) :
    (gammaMatrix P₁).rank = (gammaMatrix P₂).rank := by
  have hv₁_ex : ∀ i, ∃ v : PauliVec N, P₁ i = skewPauli N v := fun i ↦ by
    rcases (mem_skewPauliStar_iff.mp (hP₁ i)) with ⟨v, _, hv⟩; exact ⟨v, hv.symm⟩
  have hv₂_ex : ∀ j, ∃ v : PauliVec N, P₂ j = skewPauli N v := fun j ↦ by
    rcases (mem_skewPauliStar_iff.mp (hP₂ j)) with ⟨v, _, hv⟩; exact ⟨v, hv.symm⟩
  choose v₁ hv₁ using hv₁_ex
  choose v₂ hv₂ using hv₂_ex
  have hP₁eq : P₁ = fun i ↦ skewPauli N (v₁ i) := funext hv₁
  have hP₂eq : P₂ = fun j ↦ skewPauli N (v₂ j) := funext hv₂
  subst hP₁eq; subst hP₂eq
  have hspan : Submodule.span (ZMod 2) (Set.range v₁) = Submodule.span (ZMod 2) (Set.range v₂) :=
    pauliSpan_eq_of_lieClosure_eq (hc₁.lieClosure_eq.trans hc₂.lieClosure_eq.symm)
  rw [gammaMatrix_rank_eq_finrank_range_restrict, gammaMatrix_rank_eq_finrank_range_restrict,
    hspan]

/-- **Sound forward direction of Theorem 19** (`theorem:2`, `main.tex:409-417`): if `P₁` and `P₂`
enumerate two Pauli-string Minimal Complete Pools of the same Lie subalgebra `g`, then they have
the same cardinality and their `Γ`-matrices have equal rank over `𝔽₂`. -/
theorem theorem_2_forward_of_mcp {N m₁ m₂ : ℕ}
    {g : LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)}
    {P₁ : Fin m₁ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    {P₂ : Fin m₂ → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hinj₁ : Function.Injective P₁) (hinj₂ : Function.Injective P₂)
    (hM₁ : IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image P₁))
    (hM₂ : IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image P₂)) :
    (gammaMatrix P₁).rank = (gammaMatrix P₂).rank ∧ m₁ = m₂ := by
  have hset₁ : ((Finset.univ.image P₁ : Finset _) : Set _) = Set.range P₁ := by
    simp [Finset.coe_image]
  have hset₂ : ((Finset.univ.image P₂ : Finset _) : Set _) = Set.range P₂ := by
    simp [Finset.coe_image]
  have hP₁ : ∀ i, P₁ i ∈ skewPauliStar N :=
    fun i ↦ hM₁.subset_alphabet (by rw [hset₁]; exact ⟨i, rfl⟩)
  have hP₂ : ∀ j, P₂ j ∈ skewPauliStar N :=
    fun j ↦ hM₂.subset_alphabet (by rw [hset₂]; exact ⟨j, rfl⟩)
  have hc₁ : IsCompletePool ℝ g (Set.range P₁) := by
    rw [← hset₁]; exact hM₁.isCompletePool
  have hc₂ : IsCompletePool ℝ g (Set.range P₂) := by
    rw [← hset₂]; exact hM₂.isCompletePool
  refine ⟨completePool_gammaMatrix_rank_eq hP₁ hP₂ hc₁ hc₂, ?_⟩
  have hcard := hM₁.card_eq hM₂
  rw [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
    Finset.card_fin, Finset.card_fin] at hcard
  exact hcard

/-- **Sound forward direction of Theorem 18** (`theorem:1`, `main.tex:393-405`): any two
`m`-element Pauli-string Minimal Complete Pools of the same Lie subalgebra `g` have congruent
`Γ`-matrices over `𝔽₂`. -/
theorem theorem_1_forward_of_mcp {N m : ℕ}
    {g : LieSubalgebra ℝ (Matrix (Fin N → Bool) (Fin N → Bool) ℂ)}
    {P₁ P₂ : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hinj₁ : Function.Injective P₁) (hinj₂ : Function.Injective P₂)
    (hM₁ : IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image P₁))
    (hM₂ : IsMinimalCompletePoolIn ℝ g (skewPauliStar N) (Finset.univ.image P₂)) :
    MatrixCongruent (gammaMatrix P₁) (gammaMatrix P₂) := by
  rw [matrixCongruent_iff_rank_eq (gammaMatrix_isSymm P₁) (gammaMatrix_diag P₁)
    (gammaMatrix_isSymm P₂) (gammaMatrix_diag P₂)]
  exact (theorem_2_forward_of_mcp hinj₁ hinj₂ hM₁ hM₂).1

end ForwardTheorems

end Papers.arxiv_2511_22593
