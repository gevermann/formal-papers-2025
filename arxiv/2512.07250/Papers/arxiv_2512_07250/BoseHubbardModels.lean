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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Non-Hermitian Bose-Hubbard-like Quantum Models and Exceptional Points

This module formalizes the two-mode bosonic Fock-sector ladder operators, fixed-particle-number
matrix representations, complex symmetry, parity-time (PT) symmetry, closed-system positive-definite
inner-product metric operators `Θ`, explicit few-particle models (`K = 2, 3, 5`), exact
characteristic polynomials and spectra, and maximal-order exceptional points of the Bose-Hubbard
and Bose-Hubbard-like models studied by Miloslav Znojil in `arXiv:2512.07250v1` (Sections 1–2).
The even-dimensional few-state models (`K = 4, 6`) and singular-value Hermitization of Section 4
are formalized in `SingularValues.lean`.

## Main declarations

- `bosonAnnihilate`, `bosonCreate`, `boson_commutator_eq_one`, `twoModeNumber1`, `twoModeNumber2`,
  `twoModeHop12`, `twoModeHop21`, `twoModeBoseHubbard_eq_boseHubbardMatrix`: canonical bosonic
  ladder operators satisfying `[a, a†] = I` and derivation of the `N`-particle two-mode
  Bose-Hubbard matrix `H^(BH)(ε, v, c)`.
- `boseHubbardMatrix`, `ubhMatrix`, `ubhFreeMatrix`: general `N`-particle Bose-Hubbard matrix,
  its analytically continued non-Hermitian counterpart `H_(UBH)(γ, v, c) = H^(BH)(i γ, v, c)`,
  and its interaction-free unit-tunneling specialization `H_(UBH)(γ, 1, 0)`.
- `boseHubbardMatrix_transpose`, `boseHubbardMatrix_isTridiagonal`,
  `ubhFreeMatrix_not_isHermitian`, `parityMatrix`, `ubhMatrix_pt_symmetric`: complex symmetry,
  tridiagonality, non-Hermiticity, and PT symmetry.
- `eigenvalue_im_eq_zero_of_posDef_metric`, `spectrum_im_eq_zero_of_posDef_metric`,
  `not_exists_posDef_metric_of_jordan_chain`, `ubh2Metric`, `ubh2_exists_posDef_metric_iff`:
  real-spectrum theorem under closed-system quasi-Hermiticity `Hᴴ * Θ = Θ * H` (`Θ.PosDef`),
  obstruction at exceptional points, and sharp characterization `γ ∈ (-1, 1)` for `ubh2`.
- `ubh2`, `ubh3`, `ubh5`, `nonBh5`: explicit few-particle Hamiltonians for `K = 2, 3, 5` and the
  generalized non-Bose-Hubbard five-state model.
- `charpoly_ubh2`, `charpoly_ubh3`, `charpoly_ubh5`, `charpoly_nonBh5`, `spectrum_ubh2`,
  `ubh2_real_discriminant_iff`, `ubh2_pos_discriminant_iff`, `spectrum_ubh3`, `spectrum_ubh5`,
  `not_diagonalizable_of_ne_zero_of_pow_eq_zero`, `ubh2_ep_nilpotent`,
  `ubh2_ep_not_diagonalizable`, `ubh3_ep_nilpotent`, `ubh5_ep_nilpotent`, `nonBh5_ep_nilpotent`,
  `charpoly_nonBh5_ne_ubh5`: exact characteristic polynomials, complex spectra, real-eigenvalue
  discriminant intervals, and maximal-order exceptional-point Jordan nilpotency and
  non-diagonalizability.

## Source correspondence

- `twoModeBoseHubbard_eq_boseHubbardMatrix`, `boseHubbardMatrix`: `\label{Ham1}` (Section 1).
- `ubhMatrix`, `ubhMatrix_pt_symmetric`, `eigenvalue_im_eq_zero_of_posDef_metric`,
  `ubh2_exists_posDef_metric_iff`: Sections 1.1 and 2.1.
- `ubh2`, `ubhFreeMatrix_one`, `charpoly_ubh2`, `spectrum_ubh2`: `\label{dopp2}` (Section 1.2).
- `ubh3`, `ubhFreeMatrix_two`, `charpoly_ubh3`, `spectrum_ubh3`: `\label{3wg}` (Section 2.1).
- `ubh5`, `ubhFreeMatrix_four`, `charpoly_ubh5`, `spectrum_ubh5`: `\label{petpa}` (Section 2.2).
- `nonBh5`, `charpoly_nonBh5`, `nonBh5_ep_nilpotent`, `charpoly_nonBh5_ne_ubh5`: `\label{zpetpa}`
  (Section 2.2).
-/

@[expose] public section

namespace Papers.arxiv_2512_07250

open Matrix Polynomial
open scoped ComplexOrder

/-! ### Bosonic Fock-sector ladder operators and derivation of `H^(BH)(ε, v, c)` -/

/-- Single-mode bosonic annihilation transition matrix `a : ℂ^(N + 1) → ℂ^N` mapping occupation
state `|j + 1⟩` to `√(j + 1) |j⟩`. -/
noncomputable def bosonAnnihilate (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j =>
    if i.1 + 1 = j.1 then ((Real.sqrt (j.1 : ℝ) : ℝ) : ℂ) else 0

/-- Single-mode bosonic creation transition matrix `a† : ℂ^N → ℂ^(N + 1)`, defined as the
conjugate transpose of `bosonAnnihilate N`. -/
noncomputable def bosonCreate (N : ℕ) : Matrix (Fin (N + 1)) (Fin N) ℂ :=
  (bosonAnnihilate N)ᴴ

@[local simp]
private lemma complex_ofReal_sqrt_sq {n : ℕ} :
    ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
  norm_cast
  exact Real.mul_self_sqrt (Nat.cast_nonneg n)

/-- Canonical bosonic commutation relation `a a† - a† a = I` on the `(N + 1)`-state sector. -/
theorem boson_commutator_eq_one (N : ℕ) :
    bosonAnnihilate (N + 1) * bosonCreate (N + 1) -
      bosonCreate N * bosonAnnihilate N = 1 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, bosonCreate, Matrix.conjTranspose_apply,
    bosonAnnihilate, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : (∑ k : Fin (N + 2),
        (if i.1 + 1 = k.1 then ((Real.sqrt (k.1 : ℝ) : ℝ) : ℂ) else 0) *
          star (if i.1 + 1 = k.1 then ((Real.sqrt (k.1 : ℝ) : ℝ) : ℂ) else 0)) =
        ((i.1 : ℂ) + 1) := by
      let k0 : Fin (N + 2) := ⟨i.1 + 1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · have hk0 : i.1 + 1 = k0.1 := rfl
        simp only [hk0, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
          complex_ofReal_sqrt_sq]
        dsimp [k0]
        push_cast
        ring
      · intro k _ hk
        have hne : ¬ (i.1 + 1 = k.1) := fun h => hk (Fin.ext h.symm)
        rw [ite_eq_right hne, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ k0))
    have h2 : (∑ k : Fin N,
        star (if k.1 + 1 = i.1 then ((Real.sqrt (i.1 : ℝ) : ℝ) : ℂ) else 0) *
          (if k.1 + 1 = i.1 then ((Real.sqrt (i.1 : ℝ) : ℝ) : ℂ) else 0)) =
        (i.1 : ℂ) := by
      cases hi : i.1 with
      | zero =>
        simp
      | succ m =>
        let k0 : Fin N := ⟨m, by omega⟩
        rw [Finset.sum_eq_single k0]
        · have hk0 : k0.1 + 1 = m + 1 := rfl
          simp only [hk0, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
            complex_ofReal_sqrt_sq]
        · intro k _ hk
          have hne : ¬ (k.1 + 1 = m + 1) := fun h => hk (Fin.ext (by dsimp [k0]; omega))
          rw [ite_eq_right hne, mul_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ k0))
    rw [h1, h2, Matrix.one_apply_eq]
    ring
  · rw [Matrix.one_apply_ne hij]
    have h1 : (∑ k : Fin (N + 2),
        (if i.1 + 1 = k.1 then ((Real.sqrt (k.1 : ℝ) : ℝ) : ℂ) else 0) *
          star (if j.1 + 1 = k.1 then ((Real.sqrt (k.1 : ℝ) : ℝ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i.1 + 1 = k.1
      · have hjk : ¬ (j.1 + 1 = k.1) := fun h => hij (Fin.ext (by omega))
        rw [ite_eq_right hjk, star_zero, mul_zero]
      · rw [ite_eq_right hik, zero_mul]
    have h2 : (∑ k : Fin N,
        star (if k.1 + 1 = i.1 then ((Real.sqrt (i.1 : ℝ) : ℝ) : ℂ) else 0) *
          (if k.1 + 1 = j.1 then ((Real.sqrt (j.1 : ℝ) : ℝ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k.1 + 1 = i.1
      · have hkj : ¬ (k.1 + 1 = j.1) := fun h => hij (Fin.ext (by omega))
        rw [ite_eq_right hkj, mul_zero]
      · rw [ite_eq_right hki, star_zero, zero_mul]
    rw [h1, h2, sub_zero]

/-- Mode-1 number operator `a₁† a₁` on the `N`-particle two-mode Fock basis `|j, N - j⟩`. -/
def twoModeNumber1 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun j => (j.1 : ℂ)

/-- Mode-2 number operator `a₂† a₂` on the `N`-particle two-mode Fock basis `|j, N - j⟩`. -/
def twoModeNumber2 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun j => ((N - j.1 : ℕ) : ℂ)

/-- Total particle-number conservation `a₁† a₁ + a₂† a₂ = N I` on the `N`-boson sector. -/
theorem twoModeNumber1_add_twoModeNumber2 (N : ℕ) :
    twoModeNumber1 N + twoModeNumber2 N = (N : ℂ) • 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [twoModeNumber1, twoModeNumber2, Matrix.add_apply, Matrix.diagonal_apply_eq,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hle : i.1 ≤ N := Nat.le_of_lt_succ i.2
    exact_mod_cast Nat.add_sub_of_le hle
  · simp [twoModeNumber1, twoModeNumber2, hij]

/-- Inter-mode tunneling operator `a₁† a₂` on the `N`-boson Fock basis `|j, N - j⟩`, built from
the single-mode matrix elements of `bosonCreate N` and `bosonAnnihilate N`. -/
noncomputable def twoModeHop12 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j =>
    if h : j.1 + 1 = i.1 then
      bosonCreate N i ⟨j.1, by omega⟩ *
        bosonAnnihilate N ⟨N - 1 - j.1, by omega⟩ ⟨N - j.1, by omega⟩
    else 0

/-- Conjugate inter-mode tunneling operator `a₂† a₁ = (a₁† a₂)†` on the `N`-boson sector. -/
noncomputable def twoModeHop21 (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (twoModeHop12 N)ᴴ

/-! ### General N-particle two-mode Bose-Hubbard Hamiltonian -/

/-- Matrix representation of the standard three-parameter two-mode Bose-Hubbard Hamiltonian
`H^(BH)(ε, v, c)` on the fixed-`N`-particle Fock space `ℂ^(N + 1)` spanned by the occupation
basis `|j, N - j⟩` for `j ∈ {0, ..., N}`. -/
noncomputable def boseHubbardMatrix (N : ℕ) (ε v c : ℂ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j =>
    if i = j then
      let m : ℂ := ((2 * (i.1 : ℤ) - (N : ℤ) : ℤ) : ℂ)
      ε * m + (c / 2) * m ^ 2
    else if i.1 + 1 = j.1 then
      v * ((Real.sqrt (((i.1 + 1) * (N - i.1) : ℕ) : ℝ) : ℝ) : ℂ)
    else if j.1 + 1 = i.1 then
      v * ((Real.sqrt (((j.1 + 1) * (N - j.1) : ℕ) : ℝ) : ℝ) : ℂ)
    else
      0

/-- Diagonal entry `(j, j)` of the `N`-particle two-mode Bose-Hubbard matrix. -/
@[simp]
theorem boseHubbardMatrix_apply_diag (N : ℕ) (ε v c : ℂ) (j : Fin (N + 1)) :
    boseHubbardMatrix N ε v c j j =
      ε * ((2 * (j.1 : ℤ) - (N : ℤ) : ℤ) : ℂ) +
        (c / 2) * (((2 * (j.1 : ℤ) - (N : ℤ) : ℤ) : ℂ) ^ 2) := by
  simp [boseHubbardMatrix]

/-- Superdiagonal entry `(i, j)` with `i + 1 = j` of the Bose-Hubbard matrix. -/
theorem boseHubbardMatrix_apply_superdiag (N : ℕ) (ε v c : ℂ) (i j : Fin (N + 1))
    (h : i.1 + 1 = j.1) :
    boseHubbardMatrix N ε v c i j =
      v * ((Real.sqrt (((i.1 + 1) * (N - i.1) : ℕ) : ℝ) : ℝ) : ℂ) := by
  have hne : i ≠ j := fun hij => by subst hij; omega
  rw [boseHubbardMatrix, Matrix.of_apply, ite_eq_right hne, ite_eq_left h]

/-- Subdiagonal entry `(i, j)` with `j + 1 = i` of the Bose-Hubbard matrix. -/
theorem boseHubbardMatrix_apply_subdiag (N : ℕ) (ε v c : ℂ) (i j : Fin (N + 1))
    (h : j.1 + 1 = i.1) :
    boseHubbardMatrix N ε v c i j =
      v * ((Real.sqrt (((j.1 + 1) * (N - j.1) : ℕ) : ℝ) : ℝ) : ℂ) := by
  have hne : i ≠ j := fun hij => by subst hij; omega
  have hnot : ¬ (i.1 + 1 = j.1) := by omega
  rw [boseHubbardMatrix, Matrix.of_apply, ite_eq_right hne, ite_eq_right hnot, ite_eq_left h]

/-- All entries of `boseHubbardMatrix N ε v c` outside the main diagonal and its two
adjacent diagonals vanish. -/
theorem boseHubbardMatrix_isTridiagonal (N : ℕ) (ε v c : ℂ) (i j : Fin (N + 1))
    (h : 1 < Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) :
    boseHubbardMatrix N ε v c i j = 0 := by
  have hne : i ≠ j := fun hij => by subst hij; simp at h
  have h1 : ¬ (i.1 + 1 = j.1) := by omega
  have h2 : ¬ (j.1 + 1 = i.1) := by omega
  rw [boseHubbardMatrix, Matrix.of_apply, ite_eq_right hne, ite_eq_right h1, ite_eq_right h2]

/-- The operator expression `ε(a₁† a₁ - a₂† a₂) + v(a₁† a₂ + a₂† a₁) + (c/2)(a₁† a₁ - a₂† a₂)²`
on the `N`-boson Fock sector equals `boseHubbardMatrix N ε v c`. -/
theorem twoModeBoseHubbard_eq_boseHubbardMatrix (N : ℕ) (ε v c : ℂ) :
    ε • (twoModeNumber1 N - twoModeNumber2 N) +
      v • (twoModeHop12 N + twoModeHop21 N) +
      (c / 2) • (twoModeNumber1 N - twoModeNumber2 N) ^ 2 =
      boseHubbardMatrix N ε v c := by
  have hdiff : twoModeNumber1 N - twoModeNumber2 N =
      Matrix.diagonal (fun i : Fin (N + 1) => ((2 * (i.1 : ℤ) - (N : ℤ) : ℤ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, twoModeNumber1, twoModeNumber2, Matrix.diagonal_apply_eq]
      have hle : i.1 ≤ N := Nat.le_of_lt_succ i.2
      rw [Nat.cast_sub hle]
      push_cast
      ring
    · simp [twoModeNumber1, twoModeNumber2, hij]
  have hsq : (twoModeNumber1 N - twoModeNumber2 N) ^ 2 =
      Matrix.diagonal (fun i : Fin (N + 1) => (((2 * (i.1 : ℤ) - (N : ℤ) : ℤ) : ℂ) ^ 2)) := by
    rw [hdiff, sq, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sq]
    · simp [hij]
  rw [hsq, hdiff]
  ext i j
  by_cases hij : i = j
  · subst hij
    have h12 : twoModeHop12 N i i = 0 := by simp [twoModeHop12]
    have h21 : twoModeHop21 N i i = 0 := by simp [twoModeHop21, twoModeHop12]
    simp [h12, h21]
  · by_cases h1 : i.1 + 1 = j.1
    · rw [boseHubbardMatrix_apply_superdiag N ε v c i j h1]
      have hnot : ¬ (j.1 + 1 = i.1) := by omega
      have h12 : twoModeHop12 N i j = 0 := by simp [twoModeHop12, hnot]
      have h21 : twoModeHop21 N i j =
          ((Real.sqrt (((i.1 + 1) * (N - i.1) : ℕ) : ℝ) : ℝ) : ℂ) := by
        simp only [twoModeHop21, Matrix.conjTranspose_apply, twoModeHop12, Matrix.of_apply,
          dite_eq_left h1, bosonCreate, bosonAnnihilate, star_mul', star_star]
        have ha : (⟨i.1, by omega⟩ : Fin N).1 + 1 = j.1 := h1
        have hb : (⟨N - 1 - i.1, by omega⟩ : Fin N).1 + 1 =
            (⟨N - i.1, by omega⟩ : Fin (N + 1)).1 := by
          dsimp; omega
        rw [ite_eq_left ha, ite_eq_left hb]
        simp only [Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← h1]
        congr 2
        push_cast
        ring
      simp [hij, h12, h21]
    · by_cases h2 : j.1 + 1 = i.1
      · rw [boseHubbardMatrix_apply_subdiag N ε v c i j h2]
        have h12 : twoModeHop12 N i j =
            ((Real.sqrt (((j.1 + 1) * (N - j.1) : ℕ) : ℝ) : ℝ) : ℂ) := by
          simp only [twoModeHop12, Matrix.of_apply, dite_eq_left h2, bosonCreate,
            Matrix.conjTranspose_apply, bosonAnnihilate]
          have ha : (⟨j.1, by omega⟩ : Fin N).1 + 1 = i.1 := h2
          have hb : (⟨N - 1 - j.1, by omega⟩ : Fin N).1 + 1 =
              (⟨N - j.1, by omega⟩ : Fin (N + 1)).1 := by
            dsimp; omega
          rw [ite_eq_left ha, ite_eq_left hb]
          simp only [Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← h2]
          congr 2
          push_cast
          ring
        have h21 : twoModeHop21 N i j = 0 := by simp [twoModeHop21, twoModeHop12, h1]
        simp [hij, h12, h21]
      · have habs : 1 < Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by
          have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          omega
        rw [boseHubbardMatrix_isTridiagonal N ε v c i j habs]
        have h12 : twoModeHop12 N i j = 0 := by simp [twoModeHop12, h2]
        have h21 : twoModeHop21 N i j = 0 := by simp [twoModeHop21, twoModeHop12, h1]
        simp [hij, h12, h21]

/-- Analytically continued unconventional Bose-Hubbard Hamiltonian
`H_(UBH)(γ, v, c) = H^(BH)(i γ, v, c)`. -/
noncomputable def ubhMatrix (N : ℕ) (γ v c : ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  boseHubbardMatrix N (Complex.I * γ) v c

/-- Interaction-free, unit-tunneling unconventional Bose-Hubbard Hamiltonian
`H_(UBH)(γ, 1, 0)` on the `(N + 1)`-dimensional Fock space. -/
noncomputable def ubhFreeMatrix (N : ℕ) (γ : ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ubhMatrix N γ 1 0

/-- Equation lemma expressing `ubhFreeMatrix N γ` directly as `boseHubbardMatrix N (I * γ) 1 0`. -/
theorem ubhFreeMatrix_eq_boseHubbardMatrix (N : ℕ) (γ : ℂ) :
    ubhFreeMatrix N γ = boseHubbardMatrix N (Complex.I * γ) 1 0 :=
  rfl

/-! ### Complex symmetry, non-Hermiticity, PT symmetry, and metric operators `Θ` -/

/-- Every two-mode Bose-Hubbard matrix is complex-symmetric (`Hᵀ = H`). -/
theorem boseHubbardMatrix_transpose (N : ℕ) (ε v c : ℂ) :
    (boseHubbardMatrix N ε v c)ᵀ = boseHubbardMatrix N ε v c := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases h1 : i.1 + 1 = j.1
    · rw [boseHubbardMatrix_apply_subdiag N ε v c j i h1,
        boseHubbardMatrix_apply_superdiag N ε v c i j h1]
    · by_cases h2 : j.1 + 1 = i.1
      · rw [boseHubbardMatrix_apply_superdiag N ε v c j i h2,
          boseHubbardMatrix_apply_subdiag N ε v c i j h2]
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        have habs1 : 1 < Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) := by omega
        have habs2 : 1 < Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) := by omega
        rw [boseHubbardMatrix_isTridiagonal N ε v c j i habs1,
          boseHubbardMatrix_isTridiagonal N ε v c i j habs2]

/-- The unconventional Bose-Hubbard Hamiltonian `H_(UBH)(γ, v, c)` is complex-symmetric. -/
theorem ubhMatrix_transpose (N : ℕ) (γ v c : ℂ) :
    (ubhMatrix N γ v c)ᵀ = ubhMatrix N γ v c :=
  boseHubbardMatrix_transpose N (Complex.I * γ) v c

/-- For `N ≥ 1` and nonzero real coupling `γ`, `ubhFreeMatrix N γ` is not Hermitian because
its `(0, 0)` diagonal entry `-N i γ` has nonzero imaginary part. -/
theorem ubhFreeMatrix_not_isHermitian {N : ℕ} (hN : 1 ≤ N) {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ (ubhFreeMatrix N (γ : ℂ)).IsHermitian := by
  intro hH
  have h00_eq : (ubhFreeMatrix N (γ : ℂ))ᴴ 0 0 = ubhFreeMatrix N (γ : ℂ) 0 0 :=
    congr_fun (congr_fun hH.eq 0) 0
  have h00_val : ubhFreeMatrix N (γ : ℂ) 0 0 = -(Complex.I * (γ : ℂ) * (N : ℂ)) := by
    simp only [ubhFreeMatrix, ubhMatrix, boseHubbardMatrix_apply_diag, Fin.val_zero]
    push_cast
    ring
  rw [Matrix.conjTranspose_apply, h00_val] at h00_eq
  have him := congr_arg Complex.im h00_eq
  rw [Complex.star_def, Complex.conj_im] at him
  have hzim : (-(Complex.I * (γ : ℂ) * (N : ℂ))).im = -γ * (N : ℝ) := by simp
  rw [hzim] at him
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod : γ * (N : ℝ) = 0 := by linarith
  exact (mul_ne_zero hγ hN') hprod

/-- Parity reversal operator `P` on `ℂ^(N + 1)` exchanging modes `1 ↔ 2` (`j ↦ N - j`). -/
def parityMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j => if i.1 + j.1 = N then 1 else 0

/-- The parity matrix `parityMatrix N` is involutive (`P^2 = I`). -/
theorem parityMatrix_sq (N : ℕ) : (parityMatrix N) ^ 2 = 1 := by
  rw [sq]
  ext i j
  simp only [Matrix.mul_apply, parityMatrix, Matrix.of_apply]
  let k0 : Fin (N + 1) := ⟨N - i.1, by omega⟩
  rw [Finset.sum_eq_single k0]
  · have hik0 : i.1 + k0.1 = N := by dsimp [k0]; omega
    rw [ite_eq_left hik0, one_mul]
    by_cases hij : i = j
    · subst hij
      have hk0i : k0.1 + i.1 = N := by dsimp [k0]; omega
      rw [ite_eq_left hk0i, Matrix.one_apply_eq]
    · have hk0j : ¬ (k0.1 + j.1 = N) := fun h => hij (Fin.ext (by dsimp [k0] at h; omega))
      rw [ite_eq_right hk0j, Matrix.one_apply_ne hij]
  · intro k _ hk
    have hik : ¬ (i.1 + k.1 = N) := fun h => hk (Fin.ext (by dsimp [k0]; omega))
    rw [ite_eq_right hik, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ k0))

/-- For real parameters `γ, v, c`, `ubhMatrix N γ v c` is PT-symmetric:
`P * conj(H) = H * P`. -/
theorem ubhMatrix_pt_symmetric (N : ℕ) (γ v c : ℝ) :
    parityMatrix N * (ubhMatrix N (γ : ℂ) (v : ℂ) (c : ℂ)).map star =
      ubhMatrix N (γ : ℂ) (v : ℂ) (c : ℂ) * parityMatrix N := by
  ext i j
  simp only [Matrix.mul_apply, parityMatrix, Matrix.of_apply, Matrix.map_apply]
  let i' : Fin (N + 1) := ⟨N - i.1, by omega⟩
  let j' : Fin (N + 1) := ⟨N - j.1, by omega⟩
  have hL : (∑ k : Fin (N + 1),
      (if i.1 + k.1 = N then (1 : ℂ) else 0) *
        star (ubhMatrix N (γ : ℂ) (v : ℂ) (c : ℂ) k j)) =
      star (ubhMatrix N (γ : ℂ) (v : ℂ) (c : ℂ) i' j) := by
    rw [Finset.sum_eq_single i']
    · have hi' : i.1 + i'.1 = N := by dsimp [i']; omega
      rw [ite_eq_left hi', one_mul]
    · intro k _ hk
      have hik : ¬ (i.1 + k.1 = N) := fun h => hk (Fin.ext (by dsimp [i']; omega))
      rw [ite_eq_right hik, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i'))
  have hR : (∑ k : Fin (N + 1),
      ubhMatrix N (γ : ℂ) (v : ℂ) (c : ℂ) i k *
        (if k.1 + j.1 = N then (1 : ℂ) else 0)) =
      ubhMatrix N (γ : ℂ) (v : ℂ) (c : ℂ) i j' := by
    rw [Finset.sum_eq_single j']
    · have hj' : j'.1 + j.1 = N := by dsimp [j']; omega
      rw [ite_eq_left hj', mul_one]
    · intro k _ hk
      have hkj : ¬ (k.1 + j.1 = N) := fun h => hk (Fin.ext (by dsimp [j']; omega))
      rw [ite_eq_right hkj, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j'))
  rw [hL, hR]
  dsimp only [ubhMatrix]
  by_cases hdiag : i' = j
  · have hij' : i = j' := Fin.ext (by
      have := congr_arg Fin.val hdiag
      dsimp [i', j'] at this ⊢
      omega)
    rw [hdiag, hij']
    simp only [boseHubbardMatrix_apply_diag, Complex.star_def, map_add, map_mul,
      map_pow, map_div₀, map_intCast, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    have hm : ((2 * (j'.1 : ℤ) - (N : ℤ) : ℤ) : ℂ) = -((2 * (j.1 : ℤ) - (N : ℤ) : ℤ) : ℂ) := by
      have hj_le : j.1 ≤ N := Nat.le_of_lt_succ j.2
      dsimp [j']
      rw [Nat.cast_sub hj_le]
      push_cast
      ring
    rw [hm]
    ring
  · by_cases h1 : i'.1 + 1 = j.1
    · have h2 : j'.1 + 1 = i.1 := by dsimp [i', j'] at h1 ⊢; omega
      rw [boseHubbardMatrix_apply_superdiag N _ _ _ i' j h1,
        boseHubbardMatrix_apply_subdiag N _ _ _ i j' h2]
      have hprod : (i'.1 + 1) * (N - i'.1) = (j'.1 + 1) * (N - j'.1) := by
        have hp1 : i'.1 + 1 = N - j'.1 := by dsimp [i', j'] at h1 ⊢; omega
        have hp2 : N - i'.1 = j'.1 + 1 := by dsimp [i', j'] at h1 ⊢; omega
        rw [hp1, hp2, Nat.mul_comm]
      rw [hprod]
      simp [Complex.conj_ofReal]
    · by_cases h2 : j.1 + 1 = i'.1
      · have h1' : i.1 + 1 = j'.1 := by dsimp [i', j'] at h2 ⊢; omega
        rw [boseHubbardMatrix_apply_subdiag N _ _ _ i' j h2,
          boseHubbardMatrix_apply_superdiag N _ _ _ i j' h1']
        have hprod : (j.1 + 1) * (N - j.1) = (i.1 + 1) * (N - i.1) := by
          have hp1 : j.1 + 1 = N - i.1 := by dsimp [i'] at h2 ⊢; omega
          have hp2 : N - j.1 = i.1 + 1 := by dsimp [i'] at h2 ⊢; omega
          rw [hp1, hp2, Nat.mul_comm]
        rw [hprod]
        simp [Complex.conj_ofReal]
      · have hne : i'.1 ≠ j.1 := fun h => hdiag (Fin.ext h)
        have habsL : 1 < Int.natAbs ((i'.1 : ℤ) - (j.1 : ℤ)) := by omega
        have habsR : 1 < Int.natAbs ((i.1 : ℤ) - (j'.1 : ℤ)) := by
          dsimp [i', j'] at hne h1 h2 ⊢
          omega
        rw [boseHubbardMatrix_isTridiagonal N _ _ _ i' j habsL,
          boseHubbardMatrix_isTridiagonal N _ _ _ i j' habsR, star_zero]

/-- Closed-system reality theorem: if `H` is quasi-Hermitian (`Hᴴ * Θ = Θ * H`) with respect to
a positive-definite inner-product metric operator `Θ` (`Θ.PosDef`), then every eigenvalue `E`
with a nonzero eigenvector `ψ` is real (`E.im = 0`). -/
theorem eigenvalue_im_eq_zero_of_posDef_metric {K : ℕ}
    {H Θ : Matrix (Fin K) (Fin K) ℂ} (hΘ : Θ.PosDef) (hq : Hᴴ * Θ = Θ * H)
    {E : ℂ} {ψ : Fin K → ℂ} (hψ : ψ ≠ 0) (heig : H *ᵥ ψ = E • ψ) :
    E.im = 0 := by
  have hpos : (0 : ℂ) < star ψ ⬝ᵥ (Θ *ᵥ ψ) := hΘ.dotProduct_mulVec_pos hψ
  have hne : star ψ ⬝ᵥ (Θ *ᵥ ψ) ≠ 0 := ne_of_gt hpos
  have hL : star (H *ᵥ ψ) ⬝ᵥ (Θ *ᵥ ψ) = star E * (star ψ ⬝ᵥ (Θ *ᵥ ψ)) := by
    rw [heig, star_smul, smul_dotProduct, smul_eq_mul]
  have hR : star (H *ᵥ ψ) ⬝ᵥ (Θ *ᵥ ψ) = E * (star ψ ⬝ᵥ (Θ *ᵥ ψ)) := by
    calc
      star (H *ᵥ ψ) ⬝ᵥ (Θ *ᵥ ψ) = (star ψ ᵥ* Hᴴ) ⬝ᵥ (Θ *ᵥ ψ) := by rw [Matrix.star_mulVec]
      _ = star ψ ⬝ᵥ (Hᴴ *ᵥ (Θ *ᵥ ψ)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star ψ ⬝ᵥ ((Hᴴ * Θ) *ᵥ ψ) := by rw [Matrix.mulVec_mulVec]
      _ = star ψ ⬝ᵥ ((Θ * H) *ᵥ ψ) := by rw [hq]
      _ = star ψ ⬝ᵥ (Θ *ᵥ (H *ᵥ ψ)) := by rw [Matrix.mulVec_mulVec]
      _ = E * (star ψ ⬝ᵥ (Θ *ᵥ ψ)) := by rw [heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hE : star E = E := mul_right_cancel₀ hne (hL.symm.trans hR)
  have him := congr_arg Complex.im hE
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Closed-system spectral reality: if `Hᴴ * Θ = Θ * H` with `Θ.PosDef`, then the entire spectrum
`spectrum ℂ H` is real (`∀ E ∈ spectrum ℂ H, E.im = 0`). -/
theorem spectrum_im_eq_zero_of_posDef_metric {K : ℕ}
    {H Θ : Matrix (Fin K) (Fin K) ℂ} (hΘ : Θ.PosDef) (hq : Hᴴ * Θ = Θ * H)
    {E : ℂ} (hE : E ∈ spectrum ℂ H) :
    E.im = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hE
  obtain ⟨ψ, hψ, hker⟩ := hE
  have heig : H *ᵥ ψ = E • ψ := by
    have hsub : (algebraMap ℂ (Matrix (Fin K) (Fin K) ℂ) E - H) *ᵥ ψ = 0 := hker
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub.symm
  exact eigenvalue_im_eq_zero_of_posDef_metric hΘ hq hψ heig

/-- Exceptional-point metric obstruction: if `H` possesses a length-2 Jordan chain at zero
(`w ≠ 0`, `H *ᵥ w = 0`, `H *ᵥ v = w`), then no positive-definite metric `Θ` can satisfy
`Hᴴ * Θ = Θ * H`. -/
theorem not_exists_posDef_metric_of_jordan_chain {K : ℕ}
    {H : Matrix (Fin K) (Fin K) ℂ} {v w : Fin K → ℂ}
    (hw : w ≠ 0) (hw0 : H *ᵥ w = 0) (hvw : H *ᵥ v = w) :
    ¬ ∃ Θ : Matrix (Fin K) (Fin K) ℂ, Θ.PosDef ∧ Hᴴ * Θ = Θ * H := by
  rintro ⟨Θ, hΘ, hq⟩
  have hpos : (0 : ℂ) < star w ⬝ᵥ (Θ *ᵥ w) := hΘ.dotProduct_mulVec_pos hw
  have hzero : star w ⬝ᵥ (Θ *ᵥ w) = 0 := by
    calc
      star w ⬝ᵥ (Θ *ᵥ w) = star (H *ᵥ v) ⬝ᵥ (Θ *ᵥ w) := by rw [hvw]
      _ = (star v ᵥ* Hᴴ) ⬝ᵥ (Θ *ᵥ w) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Hᴴ *ᵥ (Θ *ᵥ w)) := by rw [← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ ((Hᴴ * Θ) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ ((Θ * H) *ᵥ w) := by rw [hq]
      _ = star v ⬝ᵥ (Θ *ᵥ (H *ᵥ w)) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw0, Matrix.mulVec_zero, dotProduct_zero]
  exact (ne_of_gt hpos) hzero

/-! ### Explicit few-particle Hamiltonians (`K = 2, 3, 5`) -/

private lemma sqrt_four_eq_two : (Real.sqrt 4 : ℂ) = 2 := by
  have h : Real.sqrt (2 ^ 2) = 2 := Real.sqrt_sq (by positivity)
  norm_num at h
  exact_mod_cast h

/-- Explicit `2 × 2` single-particle (`N = 1`) unconventional Bose-Hubbard Hamiltonian
`H^(2)_(UBH)(γ)`. -/
def ubh2 (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => -Complex.I * γ
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => Complex.I * γ
    | _, _ => 0

/-- Entry accessor lemma for `ubh2` (avoiding cross-file unfolding). -/
theorem ubh2_apply (γ : ℂ) (i j : Fin 2) :
    ubh2 γ i j =
      match i.1, j.1 with
      | 0, 0 => -Complex.I * γ
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => Complex.I * γ
      | _, _ => 0 :=
  rfl

/-- At `N = 1`, `ubhFreeMatrix 1 γ` specializes to `ubh2 γ`. -/
theorem ubhFreeMatrix_one (γ : ℂ) : ubhFreeMatrix 1 γ = ubh2 γ := by
  ext i j
  (fin_cases i <;> fin_cases j <;> simp [ubhFreeMatrix, ubhMatrix, boseHubbardMatrix, ubh2]); ring

/-- Explicit `3 × 3` two-particle (`N = 2`) unconventional Bose-Hubbard Hamiltonian
`H^(3)_(UBH)(γ)`. -/
noncomputable def ubh3 (γ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => -2 * Complex.I * γ
    | 0, 1 => (Real.sqrt 2 : ℂ)
    | 1, 0 => (Real.sqrt 2 : ℂ)
    | 1, 2 => (Real.sqrt 2 : ℂ)
    | 2, 1 => (Real.sqrt 2 : ℂ)
    | 2, 2 => 2 * Complex.I * γ
    | _, _ => 0

/-- At `N = 2`, `ubhFreeMatrix 2 γ` specializes to `ubh3 γ`. -/
theorem ubhFreeMatrix_two (γ : ℂ) : ubhFreeMatrix 2 γ = ubh3 γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ubhFreeMatrix, ubhMatrix, boseHubbardMatrix, ubh3] <;> ring

/-- Explicit `5 × 5` four-particle (`N = 4`) unconventional Bose-Hubbard Hamiltonian
`H^(5)_(UBH)(γ)`. -/
noncomputable def ubh5 (γ : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => -4 * Complex.I * γ
    | 0, 1 => 2
    | 1, 0 => 2
    | 1, 1 => -2 * Complex.I * γ
    | 1, 2 => (Real.sqrt 6 : ℂ)
    | 2, 1 => (Real.sqrt 6 : ℂ)
    | 2, 3 => (Real.sqrt 6 : ℂ)
    | 3, 2 => (Real.sqrt 6 : ℂ)
    | 3, 3 => 2 * Complex.I * γ
    | 3, 4 => 2
    | 4, 3 => 2
    | 4, 4 => 4 * Complex.I * γ
    | _, _ => 0

/-- At `N = 4`, `ubhFreeMatrix 4 γ` specializes to `ubh5 γ`. -/
theorem ubhFreeMatrix_four (γ : ℂ) : ubhFreeMatrix 4 γ = ubh5 γ := by
  rw [ubhFreeMatrix_eq_boseHubbardMatrix]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  by_cases hij : i = j
  · subst hij
    rw [boseHubbardMatrix_apply_diag]
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    all_goals dsimp [ubh5]; push_cast; ring
  · by_cases h1 : i + 1 = j
    · subst h1
      rw [boseHubbardMatrix_apply_superdiag 4 _ _ _ _ _ rfl]
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · norm_num [ubh5, sqrt_four_eq_two]
      · norm_num [ubh5]
      · norm_num [ubh5]
      · norm_num [ubh5, sqrt_four_eq_two]
    · by_cases h2 : j + 1 = i
      · subst h2
        rw [boseHubbardMatrix_apply_subdiag 4 _ _ _ _ _ rfl]
        obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        · norm_num [ubh5, sqrt_four_eq_two]
        · norm_num [ubh5]
        · norm_num [ubh5]
        · norm_num [ubh5, sqrt_four_eq_two]
      · have habs : 1 < Int.natAbs (((⟨i, hi⟩ : Fin 5).1 : ℤ) - ((⟨j, hj⟩ : Fin 5).1 : ℤ)) := by
          dsimp; omega
        rw [boseHubbardMatrix_isTridiagonal 4 _ _ _ _ _ habs]
        obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        all_goals
          obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        all_goals first | omega | rfl

/-- Generalized non-Bose-Hubbard complex-symmetric `5 × 5` Hamiltonian `H^(5)_(non-BH)(γ)`
exhibiting a fifth-order exceptional point at `γ = ±1`. -/
noncomputable def nonBh5 (γ : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => -4 * Complex.I * γ
    | 0, 1 => 8
    | 1, 0 => 8
    | 1, 1 => -2 * Complex.I * γ
    | 1, 2 => Complex.I * (Real.sqrt 54 : ℂ)
    | 2, 1 => Complex.I * (Real.sqrt 54 : ℂ)
    | 2, 3 => Complex.I * (Real.sqrt 54 : ℂ)
    | 3, 2 => Complex.I * (Real.sqrt 54 : ℂ)
    | 3, 3 => 2 * Complex.I * γ
    | 3, 4 => 8
    | 4, 3 => 8
    | 4, 4 => 4 * Complex.I * γ
    | _, _ => 0

/-- The generalized five-state Hamiltonian `nonBh5 γ` is complex-symmetric. -/
theorem nonBh5_transpose (γ : ℂ) : (nonBh5 γ)ᵀ = nonBh5 γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- All entries of `nonBh5 γ` outside the tridiagonal band vanish. -/
theorem nonBh5_isTridiagonal (γ : ℂ) (i j : Fin 5)
    (h : 1 < Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) :
    nonBh5 γ i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp at h <;> rfl

/-! ### Exact characteristic polynomials, complex spectra, and exceptional points -/

/-- Exact characteristic polynomial `X^2 - (1 - γ^2)` of the two-state model `ubh2 γ`. -/
theorem charpoly_ubh2 (γ : ℂ) :
    (ubh2 γ).charpoly = Polynomial.X ^ 2 - Polynomial.C (1 - γ ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    ubh2, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    map_neg, map_mul, map_one, map_sub, map_pow]
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  linear_combination -(C γ) ^ 2 * hI

/-- Spectrum of `ubh2 γ` over `ℂ`: `E ∈ spectrum ℂ (ubh2 γ) ↔ E^2 = 1 - γ^2`
(giving the doublet `E_± = ±√(1 - γ^2)`). -/
theorem spectrum_ubh2 (γ E : ℂ) :
    E ∈ spectrum ℂ (ubh2 γ) ↔ E ^ 2 = 1 - γ ^ 2 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_ubh2]
  simp [sub_eq_zero]

/-- Any complex root `E` of `E^2 = 1 - γ^2` (in particular `±√(1 - γ^2)`) is a root of the
characteristic polynomial of `ubh2 γ`. -/
theorem ubh2_aeval_charpoly_eq_zero {γ E : ℂ} (hE : E ^ 2 = 1 - γ ^ 2) :
    Polynomial.aeval E (ubh2 γ).charpoly = 0 := by
  rw [charpoly_ubh2]
  simp [hE]

/-- For real coupling `γ`, the discriminant `1 - γ^2` of `ubh2 γ` is nonnegative if and only
if `|γ| ≤ 1` (the closed interval of real eigenvalues). -/
theorem ubh2_real_discriminant_iff (γ : ℝ) : 0 ≤ 1 - γ ^ 2 ↔ |γ| ≤ 1 := by
  rw [sub_nonneg, sq_le_one_iff_abs_le_one]

/-- For real coupling `γ`, `1 - γ^2 > 0` if and only if `|γ| < 1` (the open interval of
two distinct real eigenvalues). -/
theorem ubh2_pos_discriminant_iff (γ : ℝ) : 0 < 1 - γ ^ 2 ↔ |γ| < 1 := by
  rw [sub_pos, sq_lt_one_iff_abs_lt_one]

/-- Explicit closed-system inner-product metric operator `Θ(γ) = [[1, iγ], [-iγ, 1]]` for the
single-particle model `ubh2 γ`. -/
def ubh2Metric (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, Complex.I * (γ : ℂ); -Complex.I * (γ : ℂ), 1]

/-- For `γ ∈ (-1, 1)`, `ubh2Metric γ` is positive-definite and satisfies the quasi-Hermiticity
intertwining relation `(ubh2 γ)ᴴ * Θ = Θ * ubh2 γ`. -/
theorem ubh2Metric_posDef_and_intertwining {γ : ℝ} (hγ : γ ∈ Set.Ioo (-1 : ℝ) 1) :
    (ubh2Metric γ).PosDef ∧
      (ubh2 (γ : ℂ))ᴴ * ubh2Metric γ = ubh2Metric γ * ubh2 (γ : ℂ) := by
  have hγ_sq : γ ^ 2 < 1 := by nlinarith [hγ.1, hγ.2]
  have hH : (ubh2Metric γ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ubh2Metric, Complex.conj_I, Complex.conj_ofReal]
  have hpos : ∀ x : Fin 2 → ℂ, x ≠ 0 → 0 < star x ⬝ᵥ (ubh2Metric γ *ᵥ x) := by
    intro x hx
    have hx_not_both : ¬ (x 0 = 0 ∧ x 1 = 0) := by
      rintro ⟨h0, h1⟩
      apply hx
      ext i
      fin_cases i <;> assumption
    let a0 := (x 0).re
    let b0 := (x 0).im
    let a1 := (x 1).re
    let b1 := (x 1).im
    have hnorm_pos : 0 < a0 ^ 2 + b0 ^ 2 + a1 ^ 2 + b1 ^ 2 := by
      by_contra hle
      push Not at hle
      have ha0 : a0 = 0 := by nlinarith
      have hb0 : b0 = 0 := by nlinarith
      have ha1 : a1 = 0 := by nlinarith
      have hb1 : b1 = 0 := by nlinarith
      apply hx_not_both
      exact ⟨Complex.ext ha0 hb0, Complex.ext ha1 hb1⟩
    have hquad_real :
        0 < (a0 - γ * b1) ^ 2 + (b0 + γ * a1) ^ 2 + (1 - γ ^ 2) * (a1 ^ 2 + b1 ^ 2) := by
      by_cases h1 : a1 ^ 2 + b1 ^ 2 = 0
      · have ha1 : a1 = 0 := by nlinarith
        have hb1 : b1 = 0 := by nlinarith
        have h0_pos : 0 < a0 ^ 2 + b0 ^ 2 := by linarith
        simpa [ha1, hb1] using h0_pos
      · have h1_pos : 0 < a1 ^ 2 + b1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h1)
        have hprod_pos : 0 < (1 - γ ^ 2) * (a1 ^ 2 + b1 ^ 2) :=
          mul_pos (by linarith) h1_pos
        linarith [sq_nonneg (a0 - γ * b1), sq_nonneg (b0 + γ * a1)]
    have heval : star x ⬝ᵥ (ubh2Metric γ *ᵥ x) =
        (((a0 - γ * b1) ^ 2 + (b0 + γ * a1) ^ 2 +
          (1 - γ ^ 2) * (a1 ^ 2 + b1 ^ 2) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ubh2Metric,
        Complex.conj_re, Complex.conj_im, Complex.ext_iff, sq, a0, b0, a1, b1]
      constructor <;> ring
    rw [heval]
    exact Complex.zero_lt_real.mpr hquad_real
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hH hpos, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ubh2, ubh2Metric] <;> ring

/-- Sharp characterization of the closed-system unitary regime for `ubh2 γ` (Sections 1.1 and 2.1):
a positive-definite inner-product metric `Θ` satisfying `(ubh2 γ)ᴴ * Θ = Θ * ubh2 γ` exists if and
only if `γ ∈ (-1, 1)`. -/
theorem ubh2_exists_posDef_metric_iff (γ : ℝ) :
    (∃ Θ : Matrix (Fin 2) (Fin 2) ℂ,
      Θ.PosDef ∧ (ubh2 (γ : ℂ))ᴴ * Θ = Θ * ubh2 (γ : ℂ)) ↔ γ ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine ⟨?_, fun hγ => ⟨ubh2Metric γ, ubh2Metric_posDef_and_intertwining hγ⟩⟩
  rintro ⟨Θ, hΘ, hq⟩
  rcases lt_trichotomy (|γ|) 1 with hlt | heq | hgt
  · exact abs_lt.mp hlt
  · have hs : (γ : ℂ) ^ 2 = 1 := by
      have hreal : γ ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      exact_mod_cast hreal
    let v : Fin 2 → ℂ := ![1, 0]
    let w : Fin 2 → ℂ := ubh2 (γ : ℂ) *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 : (ubh2 (γ : ℂ) *ᵥ v) 1 = 0 := by simpa [w] using congr_fun h0 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
      dsimp [ubh2, v] at h1
      norm_num at h1
    have hw0 : ubh2 (γ : ℂ) *ᵥ w = 0 := by
      have hsq : (ubh2 (γ : ℂ)) ^ 2 = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, ubh2, Matrix.of_apply,
            Fin.val_zero, Fin.val_one, Matrix.zero_apply]
        · linear_combination (γ : ℂ) ^ 2 * Complex.I_sq - hs
        · ring
        · ring
        · linear_combination (γ : ℂ) ^ 2 * Complex.I_sq - hs
      calc
        ubh2 (γ : ℂ) *ᵥ w = (ubh2 (γ : ℂ) * ubh2 (γ : ℂ)) *ᵥ v := Matrix.mulVec_mulVec _ _ _
        _ = ((ubh2 (γ : ℂ)) ^ 2) *ᵥ v := by rw [← sq]
        _ = 0 := by rw [hsq, Matrix.zero_mulVec]
    exact False.elim (not_exists_posDef_metric_of_jordan_chain hw_ne hw0 rfl ⟨Θ, hΘ, hq⟩)
  · have hpos_rad : 0 < γ ^ 2 - 1 := by
      have : 1 < γ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg γ]
      linarith
    let E : ℂ := Complex.I * (Real.sqrt (γ ^ 2 - 1) : ℂ)
    have hE_sq : E ^ 2 = 1 - (γ : ℂ) ^ 2 := by
      dsimp [E]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hpos_rad.le]
      push_cast
      ring
    have hmem : E ∈ spectrum ℂ (ubh2 (γ : ℂ)) := (spectrum_ubh2 (γ : ℂ) E).mpr hE_sq
    have him0 : E.im = 0 := spectrum_im_eq_zero_of_posDef_metric hΘ hq hmem
    have him_pos : 0 < E.im := by
      simp only [E, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add]
      exact Real.sqrt_pos.mpr hpos_rad
    linarith

/-- Any nonzero nilpotent matrix `M ≠ 0` (`M ^ m = 0` for `m ≥ 1`) is not diagonalizable over
`ℂ`. -/
theorem not_diagonalizable_of_ne_zero_of_pow_eq_zero {K m : ℕ}
    {M : Matrix (Fin K) (Fin K) ℂ} (hne : M ≠ 0) (hnil : M ^ m = 0)
    (P : Matrix (Fin K) (Fin K) ℂ) (hP : IsUnit P) (d : Fin K → ℂ) :
    P⁻¹ * M * P ≠ Matrix.diagonal d := by
  intro hdiag
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [pow_zero] at hnil
    by_cases hK : K = 0
    · subst hK
      exact hne (Subsingleton.elim _ _)
    · have h00 := congr_fun (congr_fun hnil ⟨0, Nat.pos_of_ne_zero hK⟩) ⟨0, Nat.pos_of_ne_zero hK⟩
      simp at h00
  · have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
    have hconj_pow : ∀ k : ℕ, (P⁻¹ * M * P) ^ k = P⁻¹ * M ^ k * P := by
      intro k
      induction k with
      | zero => simp [Matrix.nonsing_inv_mul P hdet]
      | succ k ih =>
        calc
          (P⁻¹ * M * P) ^ (k + 1) = (P⁻¹ * M * P) ^ k * (P⁻¹ * M * P) := pow_succ _ k
          _ = (P⁻¹ * M ^ k * P) * (P⁻¹ * M * P) := by rw [ih]
          _ = P⁻¹ * M ^ k * (P * P⁻¹) * M * P := by simp only [Matrix.mul_assoc]
          _ = P⁻¹ * (M ^ k * M) * P := by rw [hPPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = P⁻¹ * M ^ (k + 1) * P := by rw [← pow_succ]
    have hdiag_pow : (Matrix.diagonal d) ^ m = 0 := by
      rw [← hdiag, hconj_pow m, hnil, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.diagonal_pow] at hdiag_pow
    have hd_zero : Matrix.diagonal d = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hi : d i ^ m = 0 := by
          simpa using congr_fun (congr_fun hdiag_pow i) i
        have hdi : d i = 0 := (pow_eq_zero_iff (by omega : m ≠ 0)).mp hi
        simp [hdi]
      · simp [hij]
    have hzero : M = 0 := by
      calc
        M = (P * P⁻¹) * M * (P * P⁻¹) := by rw [hPPinv, Matrix.one_mul, Matrix.mul_one]
        _ = P * (P⁻¹ * M * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hdiag, hd_zero, Matrix.mul_zero, Matrix.zero_mul]
    exact hne hzero

/-- At the exceptional points `s^2 = 1` (`s = ±1`), `ubh2 s` is nonzero yet nilpotent of
index `2`. -/
theorem ubh2_ep_nilpotent {s : ℂ} (hs : s ^ 2 = 1) :
    ubh2 s ≠ 0 ∧ (ubh2 s) ^ 2 = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [ubh2] at h01
  · rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, ubh2, Matrix.of_apply,
        Fin.val_zero, Fin.val_one, Matrix.zero_apply]
    · linear_combination s ^ 2 * Complex.I_sq - hs
    · ring
    · ring
    · linear_combination s ^ 2 * Complex.I_sq - hs

/-- At the exceptional points `s^2 = 1`, `ubh2 s` is not diagonalizable over `ℂ`. -/
theorem ubh2_ep_not_diagonalizable {s : ℂ} (hs : s ^ 2 = 1)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : IsUnit P) (d : Fin 2 → ℂ) :
    P⁻¹ * ubh2 s * P ≠ Matrix.diagonal d := by
  obtain ⟨hne, hnil⟩ := ubh2_ep_nilpotent hs
  exact not_diagonalizable_of_ne_zero_of_pow_eq_zero hne hnil P hP d

/-- Exact characteristic polynomial `X (X^2 - 4(1 - γ^2))` of the three-state model `ubh3 γ`. -/
theorem charpoly_ubh3 (γ : ℂ) :
    (ubh3 γ).charpoly = Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (4 * (1 - γ ^ 2))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    ubh3, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    map_zero, map_neg, map_mul, map_sub, map_pow, map_one, map_ofNat, sub_zero, neg_zero]
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hsq2 : (C (Real.sqrt 2 : ℂ) : ℂ[X]) ^ 2 = 2 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat, map_ofNat]
  linear_combination -(4 : ℂ[X]) * X * (C γ) ^ 2 * hI - 2 * X * hsq2

/-- Spectrum of `ubh3 γ` over `ℂ`: `E ∈ spectrum ℂ (ubh3 γ) ↔ E = 0 ∨ E^2 = 4(1 - γ^2)`. -/
theorem spectrum_ubh3 (γ E : ℂ) :
    E ∈ spectrum ℂ (ubh3 γ) ↔ E = 0 ∨ E ^ 2 = 4 * (1 - γ ^ 2) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_ubh3]
  simp [mul_eq_zero, sub_eq_zero]

/-- At `s^2 = 1`, `ubh3 s` has an exceptional point of maximal order `3`: `(ubh3 s)^2 ≠ 0`
while `(ubh3 s)^3 = 0`. -/
theorem ubh3_ep_nilpotent {s : ℂ} (hs : s ^ 2 = 1) :
    (ubh3 s) ^ 2 ≠ 0 ∧ (ubh3 s) ^ 3 = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h02 := congr_fun (congr_fun h 0) 2
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, ubh3, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, mul_zero, add_zero, zero_add,
      Matrix.zero_apply] at h02
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← sq, hsq2] at h02
    norm_num at h02
  · have hcp : (ubh3 s).charpoly = Polynomial.X ^ 3 := by
      rw [charpoly_ubh3, hs]
      simp
      ring
    have hch := Matrix.aeval_self_charpoly (ubh3 s)
    rw [hcp, map_pow, Polynomial.aeval_X] at hch
    exact hch

/-- General `4 × 4` symmetric tridiagonal matrix helper over a type with zero. -/
def genSymmTridiag4 {R : Type*} [Zero R] (d0 d1 d2 d3 b0 b1 b2 : R) :
    Matrix (Fin 4) (Fin 4) R :=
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
    | _, _ => 0

/-- Entry accessor lemma for `genSymmTridiag4` (avoiding cross-file unfolding). -/
theorem genSymmTridiag4_apply {R : Type*} [Zero R] (d0 d1 d2 d3 b0 b1 b2 : R) (i j : Fin 4) :
    genSymmTridiag4 d0 d1 d2 d3 b0 b1 b2 i j =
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
      | _, _ => 0 :=
  rfl

/-- Exact continuant determinant formula for `genSymmTridiag4`. -/
theorem det_genSymmTridiag4 {R : Type*} [CommRing R] (d0 d1 d2 d3 b0 b1 b2 : R) :
    (genSymmTridiag4 d0 d1 d2 d3 b0 b1 b2).det =
      (d0 * d1 - b0 ^ 2) * (d2 * d3 - b2 ^ 2) - b1 ^ 2 * d0 * d3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hs0 : (genSymmTridiag4 d0 d1 d2 d3 b0 b1 b2).submatrix Fin.succ (Fin.succAbove 0) =
      !![d1, b1, 0; b1, d2, b2; 0, b2, d3] := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
  have hs1 : (genSymmTridiag4 d0 d1 d2 d3 b0 b1 b2).submatrix Fin.succ (Fin.succAbove 1) =
      !![b0, b1, 0; 0, d2, b2; 0, b2, d3] := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
  have h00 : genSymmTridiag4 d0 d1 d2 d3 b0 b1 b2 0 0 = d0 := rfl
  have h01 : genSymmTridiag4 d0 d1 d2 d3 b0 b1 b2 0 1 = b0 := rfl
  have h02 : genSymmTridiag4 d0 d1 d2 d3 b0 b1 b2 0 2 = 0 := rfl
  have h03 : genSymmTridiag4 d0 d1 d2 d3 b0 b1 b2 0 3 = 0 := rfl
  rw [hs0, hs1, h00, h01, h02, h03]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  ring

private def symmTridiag5 {R : Type*} [Zero R] (d0 d1 d2 d3 d4 u w : R) :
    Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => d0
    | 0, 1 => u
    | 1, 0 => u
    | 1, 1 => d1
    | 1, 2 => w
    | 2, 1 => w
    | 2, 2 => d2
    | 2, 3 => w
    | 3, 2 => w
    | 3, 3 => d3
    | 3, 4 => u
    | 4, 3 => u
    | 4, 4 => d4
    | _, _ => 0

private theorem det_symmTridiag5 {R : Type*} [CommRing R] (d0 d1 d2 d3 d4 u w : R) :
    (symmTridiag5 d0 d1 d2 d3 d4 u w).det =
      d2 * (d0 * d1 - u ^ 2) * (d3 * d4 - u ^ 2) -
        w ^ 2 * d0 * (d3 * d4 - u ^ 2) - w ^ 2 * d4 * (d0 * d1 - u ^ 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hsub0 : (symmTridiag5 d0 d1 d2 d3 d4 u w).submatrix Fin.succ Fin.succ =
      genSymmTridiag4 d1 d2 d3 d4 w w u := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> rfl
  have hsub1_det : ((symmTridiag5 d0 d1 d2 d3 d4 u w).submatrix Fin.succ
      (Fin.succAbove 1)).det = u * (d2 * (d3 * d4 - u ^ 2) - w ^ 2 * d4) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
    have hss0 : ((symmTridiag5 d0 d1 d2 d3 d4 u w).submatrix Fin.succ
        (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ =
        !![d2, w, 0; w, d3, u; 0, u, d4] := by
      ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
    have hc0 : (symmTridiag5 d0 d1 d2 d3 d4 u w).submatrix Fin.succ (Fin.succAbove 1) 0 0 = u := rfl
    have hc1 : (symmTridiag5 d0 d1 d2 d3 d4 u w).submatrix Fin.succ (Fin.succAbove 1) 1 0 = 0 := rfl
    have hc2 : (symmTridiag5 d0 d1 d2 d3 d4 u w).submatrix Fin.succ (Fin.succAbove 1) 2 0 = 0 := rfl
    have hc3 : (symmTridiag5 d0 d1 d2 d3 d4 u w).submatrix Fin.succ (Fin.succAbove 1) 3 0 = 0 := rfl
    rw [hss0, hc0, hc1, hc2, hc3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  have h00 : symmTridiag5 d0 d1 d2 d3 d4 u w 0 0 = d0 := rfl
  have h01 : symmTridiag5 d0 d1 d2 d3 d4 u w 0 1 = u := rfl
  have h02 : symmTridiag5 d0 d1 d2 d3 d4 u w 0 2 = 0 := rfl
  have h03 : symmTridiag5 d0 d1 d2 d3 d4 u w 0 3 = 0 := rfl
  have h04 : symmTridiag5 d0 d1 d2 d3 d4 u w 0 4 = 0 := rfl
  rw [Fin.succAbove_zero, hsub0, det_genSymmTridiag4, hsub1_det, h00, h01, h02, h03, h04]
  norm_num
  ring

/-- Exact characteristic polynomial `X (X^2 - 4(1 - γ^2)) (X^2 - 16(1 - γ^2))` of the
four-particle model `ubh5 γ`. -/
theorem charpoly_ubh5 (γ : ℂ) :
    (ubh5 γ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (4 * (1 - γ ^ 2))) *
        (Polynomial.X ^ 2 - Polynomial.C (16 * (1 - γ ^ 2))) := by
  have hcm : (ubh5 γ).charmatrix =
      symmTridiag5
        (X + 4 * C Complex.I * C γ)
        (X + 2 * C Complex.I * C γ)
        X
        (X - 2 * C Complex.I * C γ)
        (X - 4 * C Complex.I * C γ)
        (-2)
        (-C (Real.sqrt 6 : ℂ)) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, ubh5, symmTridiag5,
        map_ofNat]
  rw [Matrix.charpoly, hcm, det_symmTridiag5]
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hsq6 : (C (Real.sqrt 6 : ℂ) : ℂ[X]) ^ 2 = 6 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6),
      Complex.ofReal_ofNat, map_ofNat]
  have hI4 : (C Complex.I : ℂ[X]) ^ 4 = 1 := by
    calc
      (C Complex.I : ℂ[X]) ^ 4 = ((C Complex.I : ℂ[X]) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI]; norm_num
  simp only [neg_sq, hsq6, map_mul, map_sub, map_pow, map_one, map_ofNat]
  ring_nf
  rw [hI4, hI]
  ring

/-- Spectrum of `ubh5 γ` over `ℂ`:
`E ∈ spectrum ℂ (ubh5 γ) ↔ E = 0 ∨ E^2 = 4(1 - γ^2) ∨ E^2 = 16(1 - γ^2)`. -/
theorem spectrum_ubh5 (γ E : ℂ) :
    E ∈ spectrum ℂ (ubh5 γ) ↔
      E = 0 ∨ E ^ 2 = 4 * (1 - γ ^ 2) ∨ E ^ 2 = 16 * (1 - γ ^ 2) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_ubh5]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

/-- At `s^2 = 1`, `ubh5 s` has an exceptional point of maximal order `5`: `(ubh5 s)^4 ≠ 0`
while `(ubh5 s)^5 = 0`. -/
theorem ubh5_ep_nilpotent {s : ℂ} (hs : s ^ 2 = 1) :
    (ubh5 s) ^ 4 ≠ 0 ∧ (ubh5 s) ^ 5 = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h4 : (ubh5 s) ^ 4 = ((ubh5 s) ^ 2) * ((ubh5 s) ^ 2) := by rw [← pow_add]
    have h04 := congr_fun (congr_fun (h4.symm.trans h) 0) 4
    rw [Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_five] at h04
    have hsq_02 : ((ubh5 s) ^ 2) 0 2 = 2 * (Real.sqrt 6 : ℂ) := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, ubh5]
    have hsq_03 : ((ubh5 s) ^ 2) 0 3 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, ubh5]
    have hsq_04 : ((ubh5 s) ^ 2) 0 4 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, ubh5]
    have hsq_14 : ((ubh5 s) ^ 2) 1 4 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, ubh5]
    have hsq_24 : ((ubh5 s) ^ 2) 2 4 = 2 * (Real.sqrt 6 : ℂ) := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, ubh5]; ring
    rw [hsq_04, hsq_14, hsq_02, hsq_24, hsq_03] at h04
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h04
    have hsq6 : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ) = 6 := complex_ofReal_sqrt_sq
    have h24 : (24 : ℂ) = 0 := by linear_combination h04 - 4 * hsq6
    norm_num at h24
  · have hcp : (ubh5 s).charpoly = Polynomial.X ^ 5 := by
      rw [charpoly_ubh5, hs]
      simp
      ring
    have hch := Matrix.aeval_self_charpoly (ubh5 s)
    rw [hcp, map_pow, Polynomial.aeval_X] at hch
    exact hch

/-- Exact characteristic polynomial of the generalized five-state model `nonBh5 γ`. -/
theorem charpoly_nonBh5 (γ : ℂ) :
    (nonBh5 γ).charpoly =
      Polynomial.X *
        (Polynomial.X ^ 4 + Polynomial.C (20 * (γ ^ 2 - 1)) * Polynomial.X ^ 2 +
          Polynomial.C (64 * (γ ^ 2 - 1) * (γ ^ 2 + 44))) := by
  have hcm : (nonBh5 γ).charmatrix =
      symmTridiag5
        (X + 4 * C Complex.I * C γ)
        (X + 2 * C Complex.I * C γ)
        X
        (X - 2 * C Complex.I * C γ)
        (X - 4 * C Complex.I * C γ)
        (-8)
        (-C (Complex.I * (Real.sqrt 54 : ℂ))) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, nonBh5, symmTridiag5,
        map_ofNat]
  rw [Matrix.charpoly, hcm, det_symmTridiag5]
  have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hsq54 : (C (Real.sqrt 54 : ℂ) : ℂ[X]) ^ 2 = 54 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 54),
      Complex.ofReal_ofNat, map_ofNat]
  have hI4 : (C Complex.I : ℂ[X]) ^ 4 = 1 := by
    calc
      (C Complex.I : ℂ[X]) ^ 4 = ((C Complex.I : ℂ[X]) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI]; norm_num
  have hw2 : (-C (Complex.I * (Real.sqrt 54 : ℂ))) ^ 2 = -54 := by
    rw [neg_sq, map_mul, mul_pow, hI, hsq54]
    norm_num
  rw [hw2]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat]
  ring_nf
  rw [hI4, hI]
  ring

/-- At `s^2 = 1`, `nonBh5 s` also has an exceptional point of maximal order `5`:
`(nonBh5 s)^4 ≠ 0` while `(nonBh5 s)^5 = 0`. -/
theorem nonBh5_ep_nilpotent {s : ℂ} (hs : s ^ 2 = 1) :
    (nonBh5 s) ^ 4 ≠ 0 ∧ (nonBh5 s) ^ 5 = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h4 : (nonBh5 s) ^ 4 = ((nonBh5 s) ^ 2) * ((nonBh5 s) ^ 2) := by rw [← pow_add]
    have h04 := congr_fun (congr_fun (h4.symm.trans h) 0) 4
    have hc0 : ((nonBh5 s) ^ 2) 0 4 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, nonBh5]
    have hc1 : ((nonBh5 s) ^ 2) 1 4 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, nonBh5]
    have hc2 : ((nonBh5 s) ^ 2) 2 4 = 8 * Complex.I * (Real.sqrt 54 : ℂ) := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, nonBh5]; ring
    have hr2 : ((nonBh5 s) ^ 2) 0 2 = 8 * Complex.I * (Real.sqrt 54 : ℂ) := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, nonBh5]; ring
    have hr3 : ((nonBh5 s) ^ 2) 0 3 = 0 := by
      simp [sq, Matrix.mul_apply, Fin.sum_univ_five, nonBh5]
    rw [Matrix.mul_apply, Fin.sum_univ_five] at h04
    rw [hc0, hc1, hr2, hc2, hr3] at h04
    simp only [Matrix.zero_apply, mul_zero, zero_mul, add_zero, zero_add] at h04
    have hsq54 : ((Real.sqrt 54 : ℝ) : ℂ) * ((Real.sqrt 54 : ℝ) : ℂ) = 54 := complex_ofReal_sqrt_sq
    have hImul : Complex.I * Complex.I = -1 := by
      rw [← sq]
      exact Complex.I_sq
    have h3456 : (-3456 : ℂ) = 0 := by
      linear_combination h04 -
        64 * ((Real.sqrt 54 : ℝ) : ℂ) * ((Real.sqrt 54 : ℝ) : ℂ) * hImul + 64 * hsq54
    norm_num at h3456
  · have hcp : (nonBh5 s).charpoly = Polynomial.X ^ 5 := by
      rw [charpoly_nonBh5, hs]
      simp
      ring
    have hch := Matrix.aeval_self_charpoly (nonBh5 s)
    rw [hcp, map_pow, Polynomial.aeval_X] at hch
    exact hch

/-- Away from the exceptional-point locus `γ^2 = 1`, the generalized five-state Hamiltonian
`nonBh5 γ` has a strictly different characteristic polynomial from `ubh5 γ`. -/
theorem charpoly_nonBh5_ne_ubh5 {γ : ℂ} (hγ : γ ^ 2 ≠ 1) :
    (nonBh5 γ).charpoly ≠ (ubh5 γ).charpoly := by
  intro h
  have hc := congr_arg (fun p : ℂ[X] => Polynomial.eval 0 (Polynomial.derivative p)) h
  rw [charpoly_nonBh5, charpoly_ubh5] at hc
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_zero] at hc
  have hdiff : 2880 * (γ ^ 2 - 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hdiff with h2880 | h0
  · norm_num at h2880
  · exact hγ (sub_eq_zero.mp h0)

end Papers.arxiv_2512_07250

end
