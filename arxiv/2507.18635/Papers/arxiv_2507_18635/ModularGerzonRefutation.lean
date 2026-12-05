module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Equiangular Lines: van Lint-Seidel Relative and Gerzon Universal Bounds", arXiv:2507.18635,
   https://arxiv.org/abs/2507.18635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18635.Defs
public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Refutation of the Noncommutative Modular Gerzon Universal Bound

Formal refutation (under standard Lean axioms) of the noncommutative Modular Gerzon Universal
Bound and its `(a, b)`-variant, together with joint non-vacuity witnesses for the standing
hypotheses on noncommutative and commutative unital `C*`-algebras.

Using five pairwise anticommuting Hermitian unitary Dirac matrices `γ₀, …, γ₄ ∈ M₄(ℂ)`, the
vectors `τ j = ((3/5) • I₄, (4/5) • γⱼ) ∈ M₄(ℂ)²` form `n = 5` modular `a`-equiangular lines
in dimension `d = 2` with `a = (337/625) • I₄ ≥ 0` and `1 - a = (288/625) • I₄` strictly positive
and invertible, while `M₄(ℂ)` has the invariant basis number (IBN) property and `5 > 2² = 4`.
Thus both `n ≤ d²` bounds fail in general for noncommutative unital `C*`-algebras with IBN.

## Main declarations

- `Papers.arxiv_2507_18635.diracGamma`: five pairwise anticommuting Hermitian unitary matrices
  in `Matrix (Fin 4) (Fin 4) ℂ`.
- `Papers.arxiv_2507_18635.diracLines`: family of `5` modular `(337/625) • 1`-equiangular
  lines in `C⋆ᵐᵒᵈ(Matrix (Fin 4) (Fin 4) ℂ, Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)`.
- `Papers.arxiv_2507_18635.not_modularGerzonBound`: refutation of the noncommutative Modular
  Gerzon Universal Bound retaining every standing and local hypothesis.
- `Papers.arxiv_2507_18635.not_modularABGerzonBound`: refutation of the noncommutative
  `(a, b)` Modular Gerzon Universal Bound retaining every standing and local hypothesis.
- `Papers.arxiv_2507_18635.standing_hypotheses_nonvacuous_noncomm`,
  `Papers.arxiv_2507_18635.standing_hypotheses_nonvacuous_comm`: non-vacuity witnesses.

## Source correspondence

From `MODEQU.tex` (`arXiv:2507.18635`):

- `MODEQU.tex:257-262`: refuted by `not_modularGerzonBound`.
- `MODEQU.tex:320-325`: refuted by `not_modularABGerzonBound`.

## Formalization Notes

Both noncommutative Modular Gerzon Universal Bound statements (`MODEQU.tex:257-262` and
`MODEQU.tex:320-325`) are false for noncommutative unital `C*`-algebras with IBN; see
`README.md#formalization-notes`.
-/

public section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder WithCStarModule

namespace Papers.arxiv_2507_18635

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ

private def pauli1 : Mat2 :=
  Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0

private def pauli2 : Mat2 :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0

private def pauli3 : Mat2 :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then -1 else 0

private lemma pauli1_herm : pauli1ᴴ = pauli1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1]

private lemma pauli2_herm : pauli2ᴴ = pauli2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2]

private lemma pauli3_herm : pauli3ᴴ = pauli3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3]

private lemma pauli1_sq : pauli1 * pauli1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.mul_apply]

private lemma pauli2_sq : pauli2 * pauli2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauli2, Matrix.mul_apply, Complex.I_mul_I]

private lemma pauli3_sq : pauli3 * pauli3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply]

private lemma pauli12_anticomm : pauli1 * pauli2 + pauli2 * pauli1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, pauli2, Matrix.mul_apply]

private lemma pauli13_anticomm : pauli1 * pauli3 + pauli3 * pauli1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, pauli3, Matrix.mul_apply]

private lemma pauli23_anticomm : pauli2 * pauli3 + pauli3 * pauli2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2, pauli3, Matrix.mul_apply]

private def kron2 (A B : Mat2) : Mat4 :=
  Matrix.of fun i j ↦
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    A p.1 q.1 * B p.2 q.2

private lemma kron2_conjTranspose (A B : Mat2) :
    (kron2 A B)ᴴ = kron2 Aᴴ Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kron2, Matrix.of_apply, star_mul']

private lemma kron2_mul (A₁ B₁ A₂ B₂ : Mat2) :
    kron2 A₁ B₁ * kron2 A₂ B₂ = kron2 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [Matrix.mul_apply, kron2, Matrix.of_apply]
  let e : Fin 2 × Fin 2 ≃ Fin 4 := @finProdFinEquiv 2 2
  let p := e.symm i
  let q := e.symm j
  let g : Fin 2 × Fin 2 → ℂ := fun r ↦ A₁ p.1 r.1 * B₁ p.2 r.2 * (A₂ r.1 q.1 * B₂ r.2 q.2)
  have hsum : (∑ k : Fin 4, g (e.symm k)) = ∑ r : Fin 2 × Fin 2, g r :=
    Equiv.sum_comp e.symm g
  change (∑ k : Fin 4, g (e.symm k)) =
      (∑ x, A₁ p.1 x * A₂ x q.1) * (∑ y, B₁ p.2 y * B₂ y q.2)
  rw [hsum, Fintype.sum_prod_type]
  simp only [g, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private lemma kron2_one_one : kron2 (1 : Mat2) (1 : Mat2) = (1 : Mat4) := by
  ext i j
  simp only [kron2, Matrix.of_apply, Matrix.one_apply]
  let e : Fin 2 × Fin 2 ≃ Fin 4 := @finProdFinEquiv 2 2
  by_cases hij : i = j
  · subst hij; simp
  · have hneq : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
    have hor : (e.symm i).1 ≠ (e.symm j).1 ∨ (e.symm i).2 ≠ (e.symm j).2 :=
      not_and_or.mp fun ⟨h1, h2⟩ ↦ hneq (Prod.ext h1 h2)
    rcases hor with h1 | h2
    · simp [e, h1, hij]
    · simp [e, h2, hij]

private lemma kron2_add_left (A₁ A₂ B : Mat2) :
    kron2 (A₁ + A₂) B = kron2 A₁ B + kron2 A₂ B := by
  ext i j; simp [kron2, add_mul]

private lemma kron2_add_right (A B₁ B₂ : Mat2) :
    kron2 A (B₁ + B₂) = kron2 A B₁ + kron2 A B₂ := by
  ext i j; simp [kron2, mul_add]

private lemma kron2_zero_left (B : Mat2) : kron2 0 B = 0 := by
  ext i j; simp [kron2]

private lemma kron2_zero_right (A : Mat2) : kron2 A 0 = 0 := by
  ext i j; simp [kron2]

/-- Five pairwise anticommuting Hermitian unitary Dirac matrices in `Matrix (Fin 4) (Fin 4) ℂ`. -/
def diracGamma (j : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  match j with
  | 0 => kron2 pauli1 1
  | 1 => kron2 pauli2 1
  | 2 => kron2 pauli3 pauli1
  | 3 => kron2 pauli3 pauli2
  | 4 => kron2 pauli3 pauli3

theorem diracGamma_star (j : Fin 5) : star (diracGamma j) = diracGamma j := by
  change (diracGamma j)ᴴ = diracGamma j
  fin_cases j
  · simp [diracGamma, kron2_conjTranspose, pauli1_herm]
  · simp [diracGamma, kron2_conjTranspose, pauli2_herm]
  · simp [diracGamma, kron2_conjTranspose, pauli3_herm, pauli1_herm]
  · simp [diracGamma, kron2_conjTranspose, pauli3_herm, pauli2_herm]
  · simp [diracGamma, kron2_conjTranspose, pauli3_herm]

theorem diracGamma_sq (j : Fin 5) : diracGamma j * diracGamma j = 1 := by
  fin_cases j
  · simp [diracGamma, kron2_mul, pauli1_sq, kron2_one_one]
  · simp [diracGamma, kron2_mul, pauli2_sq, kron2_one_one]
  · simp [diracGamma, kron2_mul, pauli3_sq, pauli1_sq, kron2_one_one]
  · simp [diracGamma, kron2_mul, pauli3_sq, pauli2_sq, kron2_one_one]
  · simp [diracGamma, kron2_mul, pauli3_sq, kron2_one_one]

theorem diracGamma_anticomm {j k : Fin 5} (hjk : j ≠ k) :
    diracGamma j * diracGamma k + diracGamma k * diracGamma j = 0 := by
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · simp [diracGamma, kron2_mul, ← kron2_add_left, pauli12_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, pauli13_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, pauli13_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, pauli13_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, add_comm (pauli2 * pauli1),
      pauli12_anticomm, kron2_zero_left]
  · exact absurd rfl hjk
  · simp [diracGamma, kron2_mul, ← kron2_add_left, pauli23_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, pauli23_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, pauli23_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, add_comm (pauli3 * pauli1),
      pauli13_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, add_comm (pauli3 * pauli2),
      pauli23_anticomm, kron2_zero_left]
  · exact absurd rfl hjk
  · simp [diracGamma, kron2_mul, pauli3_sq, ← kron2_add_right, pauli12_anticomm,
      kron2_zero_right]
  · simp [diracGamma, kron2_mul, pauli3_sq, ← kron2_add_right, pauli13_anticomm,
      kron2_zero_right]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, add_comm (pauli3 * pauli1),
      pauli13_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, add_comm (pauli3 * pauli2),
      pauli23_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, pauli3_sq, ← kron2_add_right, add_comm (pauli2 * pauli1),
      pauli12_anticomm, kron2_zero_right]
  · exact absurd rfl hjk
  · simp [diracGamma, kron2_mul, pauli3_sq, ← kron2_add_right, pauli23_anticomm,
      kron2_zero_right]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, add_comm (pauli3 * pauli1),
      pauli13_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, ← kron2_add_left, add_comm (pauli3 * pauli2),
      pauli23_anticomm, kron2_zero_left]
  · simp [diracGamma, kron2_mul, pauli3_sq, ← kron2_add_right, add_comm (pauli3 * pauli1),
      pauli13_anticomm, kron2_zero_right]
  · simp [diracGamma, kron2_mul, pauli3_sq, ← kron2_add_right, add_comm (pauli3 * pauli2),
      pauli23_anticomm, kron2_zero_right]
  · exact absurd rfl hjk

private lemma invariantBasisNumber_mat4 : InvariantBasisNumber Mat4 := by
  refine ⟨fun {p q} e ↦ ?_⟩
  have hfin := (e.restrictScalars ℂ).finrank_eq
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at hfin
  omega

/-- Family of `5` modular `a`-equiangular lines in `M₄(ℂ)²` with `a = (337/625) • 1`:
`diracLines j = ((3/5) • 1, (4/5) • diracGamma j)`. -/
noncomputable def diracLines (j : Fin 5) :
    C⋆ᵐᵒᵈ(Matrix (Fin 4) (Fin 4) ℂ, Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) :=
  (WithCStarModule.equiv Mat4 (Fin 2 → Mat4)).symm fun i ↦
    if i = 0 then (3 / 5 : ℂ) • (1 : Mat4) else (4 / 5 : ℂ) • diracGamma j

theorem isModularEquiangular_diracLines :
    IsModularEquiangular diracLines ((337 / 625 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  have ha_nonneg : (0 : Mat4) ≤ (337 / 625 : ℂ) • (1 : Mat4) := by
    have hsm : (337 / 625 : ℂ) • (1 : Mat4) = (337 / 625 : ℝ) • (1 : Mat4) := by
      rw [← Complex.coe_smul]
      norm_num
    rw [hsm]
    exact smul_nonneg (by norm_num) zero_le_one
  refine (isModularEquiangular_iff).mpr ⟨ha_nonneg, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [modInner_apply, Fin.sum_univ_two]
    simp only [diracLines, WithCStarModule.equiv_symm_pi_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, star_smul, star_one, diracGamma_star, smul_mul_smul_comm]
    rw [diracGamma_sq j, mul_one, ← add_smul]
    norm_num
  · have hinner (r s : Fin 5) :
        modInner (diracLines r) (diracLines s) =
          (9 / 25 : ℂ) • (1 : Mat4) + (16 / 25 : ℂ) • (diracGamma r * diracGamma s) := by
      rw [modInner_apply, Fin.sum_univ_two]
      simp only [diracLines, WithCStarModule.equiv_symm_pi_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero, star_smul, star_one, diracGamma_star, smul_mul_smul_comm, mul_one]
      norm_num
    rw [hinner j k, hinner k j]
    have hsqprod : diracGamma j * diracGamma k * (diracGamma k * diracGamma j) = 1 := by
      calc diracGamma j * diracGamma k * (diracGamma k * diracGamma j)
          = diracGamma j * ((diracGamma k * diracGamma k) * diracGamma j) := by
            simp only [mul_assoc]
        _ = diracGamma j * diracGamma j := by rw [diracGamma_sq k, one_mul]
        _ = 1 := diracGamma_sq j
    have h9 : (9 / 25 : ℂ) * (9 / 25 : ℂ) = 81 / 625 := by norm_num
    have h12 : (9 / 25 : ℂ) * (16 / 25 : ℂ) = 144 / 625 := by norm_num
    have h16 : (16 / 25 : ℂ) * (16 / 25 : ℂ) = 256 / 625 := by norm_num
    calc ((9 / 25 : ℂ) • (1 : Mat4) + (16 / 25 : ℂ) • (diracGamma j * diracGamma k)) *
          ((9 / 25 : ℂ) • (1 : Mat4) + (16 / 25 : ℂ) • (diracGamma k * diracGamma j))
        = (81 / 625 : ℂ) • (1 : Mat4) +
            (144 / 625 : ℂ) • (diracGamma j * diracGamma k + diracGamma k * diracGamma j) +
            (256 / 625 : ℂ) • (diracGamma j * diracGamma k * (diracGamma k * diracGamma j)) := by
          simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, h9, h12, h16, smul_add]
          rw [mul_comm (16 / 25 : ℂ) (9 / 25 : ℂ), h12]
          abel
      _ = (337 / 625 : ℂ) • (1 : Mat4) := by
          rw [diracGamma_anticomm hjk, smul_zero, add_zero, hsqprod, ← add_smul]
          norm_num

private lemma dirac_one_sub_a_eq :
    (1 : Mat4) - (337 / 625 : ℂ) • (1 : Mat4) = (288 / 625 : ℂ) • (1 : Mat4) := by
  calc (1 : Mat4) - (337 / 625 : ℂ) • (1 : Mat4)
      = (1 : ℂ) • (1 : Mat4) - (337 / 625 : ℂ) • (1 : Mat4) := by rw [one_smul]
    _ = ((1 : ℂ) - 337 / 625) • (1 : Mat4) := (sub_smul _ _ _).symm
    _ = (288 / 625 : ℂ) • (1 : Mat4) := by norm_num

private lemma isStrictlyPositive_dirac_one_sub_a :
    IsStrictlyPositive ((1 : Mat4) - (337 / 625 : ℂ) • (1 : Mat4)) := by
  rw [dirac_one_sub_a_eq]
  refine IsUnit.isStrictlyPositive ⟨⟨(288 / 625 : ℂ) • 1, (625 / 288 : ℂ) • 1,
    by rw [smul_mul_smul_comm, mul_one]; norm_num,
    by rw [smul_mul_smul_comm, mul_one]; norm_num⟩, rfl⟩ ?_
  have hsm : (288 / 625 : ℂ) • (1 : Mat4) = (288 / 625 : ℝ) • (1 : Mat4) := by
    rw [← Complex.coe_smul]; norm_num
  rw [hsm]
  exact smul_nonneg (by norm_num) zero_le_one

/-- **Disproof of the noncommutative Modular Gerzon Universal Bound**: retaining every standing
and local hypothesis (unital `C*`-algebra with IBN, `1 ≤ d`, `1 ≤ n`, modular `a`-equiangular
lines with `IsUnit (1 - a)`, and even `0 ≤ 1 - a`), the bound `n ≤ d ^ 2` fails on `M₄(ℂ)²`
with `d = 2` and `n = 5`. -/
theorem not_modularGerzonBound :
    ¬ ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [InvariantBasisNumber A]
      (d n : ℕ), 1 ≤ d → 1 ≤ n →
      ∀ (a : A) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)),
        IsModularEquiangular τ a → IsUnit (1 - a) → 0 ≤ 1 - a → n ≤ d ^ 2 := by
  intro h
  let : InvariantBasisNumber Mat4 := invariantBasisNumber_mat4
  have hle := h Mat4 2 5 (by omega) (by omega) ((337 / 625 : ℂ) • (1 : Mat4)) diracLines
    isModularEquiangular_diracLines isStrictlyPositive_dirac_one_sub_a.isUnit
    isStrictlyPositive_dirac_one_sub_a.nonneg
  omega

/-- **Disproof of the noncommutative `(a, b)` Modular Gerzon Universal Bound**: retaining every
standing and local hypothesis (unital `C*`-algebra with IBN, `1 ≤ d`, `1 ≤ n`, modular
`(a, b)`-equiangular lines with `IsUnit (b ^ 2 - a)` and `IsUnit ((n - 1) • a + b ^ 2)`, plus
positivity of `b ^ 2 - a` and `IsUnit b`), the bound `n ≤ d ^ 2` fails on `M₄(ℂ)²` with
`d = 2` and `n = 5`. -/
theorem not_modularABGerzonBound :
    ¬ ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [InvariantBasisNumber A]
      (d n : ℕ), 1 ≤ d → 1 ≤ n →
      ∀ (a b : A) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)),
        IsModularABEquiangular τ a b → IsUnit b → IsUnit (b ^ 2 - a) → 0 ≤ b ^ 2 - a →
        IsUnit ((n - 1 : ℕ) • a + b ^ 2) → n ≤ d ^ 2 := by
  intro h
  let : InvariantBasisNumber Mat4 := invariantBasisNumber_mat4
  let a : Mat4 := (337 / 625 : ℂ) • (1 : Mat4)
  have hsum_unit : IsUnit ((5 - 1 : ℕ) • a + (1 : Mat4) ^ 2) := by
    have heq : (5 - 1 : ℕ) • a + (1 : Mat4) ^ 2 = (1973 / 625 : ℂ) • (1 : Mat4) := by
      calc (5 - 1 : ℕ) • a + (1 : Mat4) ^ 2
          = (4 : ℂ) • ((337 / 625 : ℂ) • (1 : Mat4)) + (1 : ℂ) • (1 : Mat4) := by
            rw [one_pow, one_smul]
            congr 1
            change (4 : ℕ) • a = (4 : ℂ) • a
            rw [← Nat.cast_smul_eq_nsmul ℂ 4 a]
            norm_num
        _ = (4 * (337 / 625 : ℂ) + 1) • (1 : Mat4) := by rw [smul_smul, ← add_smul]
        _ = (1973 / 625 : ℂ) • (1 : Mat4) := by norm_num
    rw [heq]
    exact ⟨⟨(1973 / 625 : ℂ) • 1, (625 / 1973 : ℂ) • 1,
      by rw [smul_mul_smul_comm, mul_one]; norm_num,
      by rw [smul_mul_smul_comm, mul_one]; norm_num⟩, rfl⟩
  have hle := h Mat4 2 5 (by omega) (by omega) a 1 diracLines
    isModularEquiangular_diracLines.isModularABEquiangular isUnit_one
    (by simpa [one_pow] using isStrictlyPositive_dirac_one_sub_a.isUnit)
    (by simpa [one_pow] using isStrictlyPositive_dirac_one_sub_a.nonneg) hsum_unit
  omega

/-- Non-vacuity of the standing hypotheses for noncommutative Modular Gerzon statements: `M₄(ℂ)`
is a genuinely noncommutative unital `C*`-algebra with IBN admitting `n = 5` modular
`a`-equiangular lines in `M₄(ℂ)²` with `a ≠ 0` and `IsStrictlyPositive (1 - a)`. -/
theorem standing_hypotheses_nonvacuous_noncomm :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (_ : InvariantBasisNumber A) (d n : ℕ) (a : A) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)),
      (¬ ∀ x y : A, x * y = y * x) ∧ 1 ≤ d ∧ 2 ≤ n ∧ a ≠ 0 ∧
        IsModularEquiangular τ a ∧ IsStrictlyPositive (1 - a) := by
  let : InvariantBasisNumber Mat4 := invariantBasisNumber_mat4
  refine ⟨Mat4, inferInstance, inferInstance, inferInstance, inferInstance, 2, 5,
    (337 / 625 : ℂ) • 1, diracLines, ?_, by omega, by omega, ?_,
    isModularEquiangular_diracLines, isStrictlyPositive_dirac_one_sub_a⟩
  · intro hcomm
    have h01 := hcomm (diracGamma 0) (diracGamma 1)
    have hantic := diracGamma_anticomm (j := 0) (k := 1) (by decide)
    have hmul : (2 : ℂ) • (diracGamma 0 * diracGamma 1) = 0 := by
      calc (2 : ℂ) • (diracGamma 0 * diracGamma 1)
          = diracGamma 0 * diracGamma 1 + diracGamma 0 * diracGamma 1 := two_smul _ _
        _ = diracGamma 0 * diracGamma 1 + diracGamma 1 * diracGamma 0 := by rw [← h01]
        _ = 0 := hantic
    have hzero : diracGamma 0 * diracGamma 1 = 0 :=
      (smul_eq_zero.mp hmul).resolve_left (by norm_num)
    have h1 : (1 : Mat4) = 0 := by
      calc (1 : Mat4) = (diracGamma 0 * diracGamma 0) * (diracGamma 1 * diracGamma 1) := by
            rw [diracGamma_sq 0, diracGamma_sq 1, mul_one]
        _ = diracGamma 0 * (diracGamma 0 * diracGamma 1) * diracGamma 1 := by
            simp only [mul_assoc]
        _ = 0 := by rw [hzero, mul_zero, zero_mul]
    have h00 := congrFun (congrFun h1 0) 0
    simp at h00
  · intro ha
    have h00 := congrFun (congrFun ha 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    norm_num at h00

/-- Non-vacuity of the standing hypotheses for commutative modular equiangular bounds: `ℂ × ℂ` is
a commutative, non-field unital `C*`-algebra admitting `2` modular `a`-equiangular lines in
`(ℂ × ℂ)²` with `a ≠ 0`, `IsStrictlyPositive (1 - a)`, and `IsStrictlyPositive (1 - 2 • a)`. -/
theorem standing_hypotheses_nonvacuous_comm :
    ∃ (A : Type) (_ : CommCStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (_ : Nontrivial A) (d n : ℕ) (a : A) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)),
      1 ≤ d ∧ 2 ≤ n ∧ a ≠ 0 ∧ IsModularEquiangular τ a ∧
        IsStrictlyPositive (1 - a) ∧ IsStrictlyPositive (1 - d • a) := by
  let A := ℂ × ℂ
  let v : Fin 2 → Fin 2 → ℝ
    | 0 => fun i ↦ if i = 0 then (3 / 5 : ℝ) else (4 / 5 : ℝ)
    | 1 => fun i ↦ if i = 0 then (3 / 5 : ℝ) else -(4 / 5 : ℝ)
  let τ : Fin 2 → C⋆ᵐᵒᵈ(A, Fin 2 → A) := fun j ↦
    (WithCStarModule.equiv A (Fin 2 → A)).symm fun i ↦ ((v j i : ℂ), (v j i : ℂ))
  let a : A := ((49 / 625 : ℂ), (49 / 625 : ℂ))
  have hv_norm (j : Fin 2) :
      (v j 0 : ℂ) * star (v j 0 : ℂ) + (v j 1 : ℂ) * star (v j 1 : ℂ) = 1 := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    fin_cases j <;> simp [v] <;> norm_num
  have hv_dot {j k : Fin 2} (hjk : j ≠ k) :
      (v j 0 : ℂ) * star (v k 0 : ℂ) + (v j 1 : ℂ) * star (v k 1 : ℂ) = (-7 / 25 : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · simp [v]; norm_num
    · simp [v]; norm_num
    · exact absurd rfl hjk
  have ha_nonneg : (0 : A) ≤ a := by
    rw [Prod.le_def]
    refine ⟨?_, ?_⟩ <;> rw [Complex.le_def] <;> simp [a] <;> norm_num
  have hpair (x y : ℂ) : (x, x) * star (y, y) = (x * star y, x * star y) := rfl
  have hmod : IsModularEquiangular τ a := by
    refine (isModularEquiangular_iff).mpr ⟨ha_nonneg, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [modInner_apply, Fin.sum_univ_two]
      simp only [τ, WithCStarModule.equiv_symm_pi_apply, hpair]
      exact Prod.ext (hv_norm j) (hv_norm j)
    · rw [modInner_apply, modInner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [τ, WithCStarModule.equiv_symm_pi_apply, hpair]
      refine Prod.ext ?_ ?_ <;>
        · change ((v j 0 : ℂ) * star (v k 0 : ℂ) + (v j 1 : ℂ) * star (v k 1 : ℂ)) *
              ((v k 0 : ℂ) * star (v j 0 : ℂ) + (v k 1 : ℂ) * star (v j 1 : ℂ)) = (49 / 625 : ℂ)
          rw [hv_dot hjk, hv_dot hjk.symm]
          norm_num
  have h1a : IsStrictlyPositive (1 - a) := by
    refine IsUnit.isStrictlyPositive ⟨⟨1 - a, ((625 / 576 : ℂ), (625 / 576 : ℂ)), ?_, ?_⟩, rfl⟩ ?_
    · refine Prod.ext ?_ ?_ <;> · change (1 - (49 / 625 : ℂ)) * (625 / 576 : ℂ) = 1; norm_num
    · refine Prod.ext ?_ ?_ <;> · change (625 / 576 : ℂ) * (1 - (49 / 625 : ℂ)) = 1; norm_num
    · rw [Prod.le_def]
      refine ⟨?_, ?_⟩ <;> · change (0 : ℂ) ≤ 1 - (49 / 625 : ℂ); rw [Complex.le_def]; norm_num
  have h12a : IsStrictlyPositive (1 - (2 : ℕ) • a) := by
    refine IsUnit.isStrictlyPositive
      ⟨⟨1 - (2 : ℕ) • a, ((625 / 527 : ℂ), (625 / 527 : ℂ)), ?_, ?_⟩, rfl⟩ ?_
    · refine Prod.ext ?_ ?_ <;>
        · change (1 - ((2 : ℕ) • (49 / 625 : ℂ))) * (625 / 527 : ℂ) = 1
          rw [nsmul_eq_mul]; norm_num
    · refine Prod.ext ?_ ?_ <;>
        · change (625 / 527 : ℂ) * (1 - ((2 : ℕ) • (49 / 625 : ℂ))) = 1
          rw [nsmul_eq_mul]; norm_num
    · rw [Prod.le_def]
      refine ⟨?_, ?_⟩ <;>
        · change (0 : ℂ) ≤ 1 - ((2 : ℕ) • (49 / 625 : ℂ))
          rw [nsmul_eq_mul, Complex.le_def]; norm_num
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, 2, 2, a, τ,
    by omega, by omega, ?_, hmod, h1a, h12a⟩
  intro ha0
  have := congrArg Prod.fst ha0
  norm_num [a] at this

end Papers.arxiv_2507_18635
