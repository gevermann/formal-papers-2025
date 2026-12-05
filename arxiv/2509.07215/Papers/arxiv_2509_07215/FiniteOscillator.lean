module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro R. Urzúa, "Construction of the
   Jaynes-Cummings interaction over the finite two-dimensional oscillator", arXiv:2509.07215
   (v1), https://arxiv.org/abs/2509.07215. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Complex.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Finite $\mathfrak{su}(2)$ Oscillator Model, Lie Structure, and Unitary Position Rotation

This module formalizes the first half of Section 2 of `arXiv:2509.07215v1`
on canonical finite-dimensional Hilbert and matrix carriers (`EuclideanSpace ℂ (Fin (d + 1))` and
`Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ`, where $d = 2j \in \mathbb{N}$ covers both integer and
half-integer spins $j = d / 2$):

1. Orthonormal energy-mode basis states `fockKet d n` and spin-$d/2$ angular momentum matrices
   (`spinPlus`, `spinMinus`, `spinX`, `spinY`, `spinZ`, `spinCasimir`), Hermiticity,
   $\mathfrak{su}(2)$ Lie commutation relations, centrality of $c\mathbb{I}$, and Casimir
   eigenvalue $j(j + 1)$.
2. Finite oscillator operators (`oscPosition`, `oscMomentum`, `oscHamiltonian`, `modeNumberOp`),
   dynamical commutators $[\hat{q}, \hat{H}] = \mathrm{i}\hat{p}$ and
   $[\hat{p}, \hat{H}] = -\mathrm{i}\hat{q}$, repaired canonical bracket
   $+\mathrm{i}[\hat{q}, \hat{p}] = \hat{H} - (j + \tfrac{1}{2})\mathbb{I}$ (with a counterexample
   refuting the paper's minus sign), energy-mode eigenvalues (with counterexample for Eq. 6), and
   the $\hat{J}_y$ conjugation identity $e^{-\mathrm{i}\theta\hat{J}_y}\hat{J}_z
   e^{\mathrm{i}\theta\hat{J}_y} = \cos\theta\,\hat{J}_z + \sin\theta\,\hat{J}_x$.

## Main declarations

- `Papers.arxiv_2509_07215.fockKet`: energy-mode orthonormal basis states $\ket{j, n}$.
- `Papers.arxiv_2509_07215.spinPlus`, `Papers.arxiv_2509_07215.spinMinus`,
  `Papers.arxiv_2509_07215.spinX`, `Papers.arxiv_2509_07215.spinY`,
  `Papers.arxiv_2509_07215.spinZ`, `Papers.arxiv_2509_07215.spinCasimir`.
- `Papers.arxiv_2509_07215.modeNumberOp`, `Papers.arxiv_2509_07215.oscPosition`,
  `Papers.arxiv_2509_07215.oscMomentum`, `Papers.arxiv_2509_07215.oscHamiltonian`.
- `Papers.arxiv_2509_07215.exp_neg_I_spinY_conj_spinZ`,
  `Papers.arxiv_2509_07215.oscPosition_toEuclideanLin_rotated_fockKet`: continuous unitary
  $\hat{J}_y$ rotation and position-mode eigenvector relation.

## Source correspondence

- `main.tex:58-70`: `spinX_comm_spinY`, `spinY_comm_spinZ`, `spinZ_comm_spinX`,
  `spinOp_comm_central`, `spinCasimir_eq`.
- `main.tex:72-78`: `oscPosition_comm_oscHamiltonian`,
  `oscMomentum_comm_oscHamiltonian`, `oscPosition_comm_oscMomentum_repaired`,
  `oscPosition_comm_oscMomentum_literal_false`.
- `main.tex:81-90`: `spinZ_toEuclideanLin_fockKet`, `modeNumberOp_toEuclideanLin_fockKet`,
  `oscHamiltonian_toEuclideanLin_fockKet`, `oscHamiltonian_toEuclideanLin_fockKet_literal_ne`,
  `spinCasimir_toEuclideanLin_fockKet`, `exp_neg_I_spinY_conj_spinZ`,
  `oscPosition_toEuclideanLin_rotated_fockKet`.

## Formalization Notes

- `main.tex:77`: Eq. (5) has sign error $-\mathrm{i}[\hat{q}, \hat{p}] = \hat{H} -
  (j+\tfrac{1}{2})\mathbb{I}$ instead of $+\mathrm{i}[\hat{q}, \hat{p}]$.
- `main.tex:83`: Eq. (6) writes $\hat{H}\ket{j, n} = n\ket{j, n}$ instead of $\hat{n}\ket{j, n} =
  n\ket{j, n}$ or $\hat{H}\ket{j, n} = (n + \tfrac{1}{2})\ket{j, n}$.
-/

public section

open Complex Filter Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Operator Topology

namespace Papers.arxiv_2509_07215

/-! ### 1. Energy-Mode Basis States and Spin-$d/2$ Matrix Generators -/

section BasisAndGenerators

/-- Energy-mode basis ket $\ket{j, n}$ in `EuclideanSpace ℂ (Fin (d + 1))` ($d = 2j$). -/
noncomputable def fockKet (d : ℕ) (n : Fin (d + 1)) : EuclideanSpace ℂ (Fin (d + 1)) :=
  EuclideanSpace.single n (1 : ℂ)

/-- Definitional expansion of `fockKet`. -/
lemma fockKet_def (d : ℕ) (n : Fin (d + 1)) :
    fockKet d n = EuclideanSpace.single n (1 : ℂ) := by
  rfl

/-- Coordinate evaluation of `fockKet`. -/
@[simp, grind =]
lemma fockKet_apply (d : ℕ) (n k : Fin (d + 1)) :
    (fockKet d n).ofLp k = if k = n then 1 else 0 := by
  simp [fockKet_def]

/-- Every `fockKet d n` is a normalized quantum state. -/
theorem isNormalizedState_fockKet (d : ℕ) (n : Fin (d + 1)) :
    QuantumInformation.IsNormalizedState (fockKet d n) := by
  simp [QuantumInformation.isNormalizedState_iff, fockKet_def]

/-- Inner product between basis kets `fockKet d m` and `fockKet d n`. -/
@[simp, grind =]
lemma inner_fockKet (d : ℕ) (m n : Fin (d + 1)) :
    ⟪fockKet d m, fockKet d n⟫_ℂ = if m = n then 1 else 0 := by
  rw [fockKet_def, fockKet_def, EuclideanSpace.inner_single_left]
  simp

/-- Orthonormality of the basis kets `fockKet d`. -/
theorem orthonormal_fockKet (d : ℕ) : Orthonormal ℂ (fockKet d) :=
  orthonormal_iff_ite.mpr fun m n ↦ by rw [inner_fockKet]

private lemma sqrt_mul_self_ofNat_sub (a b : ℕ) :
    (Real.sqrt ((a : ℝ) * (b : ℝ)) : ℂ) * (Real.sqrt ((a : ℝ) * (b : ℝ)) : ℂ) =
      ((a : ℂ) * (b : ℂ)) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- Spin-$d/2$ raising matrix $\hat{J}_+$ on `Fin (d + 1)` with nonzero entries
$(\hat{J}_+)_{n+1, n} = \sqrt{(n + 1)(d - n)}$. -/
noncomputable def spinPlus (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i k : Fin (d + 1) ↦
    if (i : ℕ) = (k : ℕ) + 1 then
      ((Real.sqrt ((((k : ℕ) + 1 : ℝ)) * ((d - (k : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ)
    else 0

/-- Definitional expansion of `spinPlus`. -/
lemma spinPlus_def (d : ℕ) :
    spinPlus d = Matrix.of fun i k : Fin (d + 1) ↦
      if (i : ℕ) = (k : ℕ) + 1 then
        ((Real.sqrt ((((k : ℕ) + 1 : ℝ)) * ((d - (k : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0 := by
  rfl

/-- Entrywise evaluation of `spinPlus`. -/
@[simp, grind =]
lemma spinPlus_apply (d : ℕ) (i k : Fin (d + 1)) :
    spinPlus d i k =
      if (i : ℕ) = (k : ℕ) + 1 then
        ((Real.sqrt ((((k : ℕ) + 1 : ℝ)) * ((d - (k : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0 := by
  rfl

/-- Spin-$d/2$ lowering matrix $\hat{J}_- = (\hat{J}_+)^\dagger$. -/
noncomputable def spinMinus (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (spinPlus d)ᴴ

/-- Definitional expansion of `spinMinus`. -/
lemma spinMinus_def (d : ℕ) : spinMinus d = (spinPlus d)ᴴ := by
  rfl

/-- Entrywise evaluation of `spinMinus`:
$(\hat{J}_-)_{i, k} = \sqrt{k(d - k + 1)}\delta_{i+1, k}$. -/
@[simp, grind =]
lemma spinMinus_apply (d : ℕ) (i k : Fin (d + 1)) :
    spinMinus d i k =
      if (i : ℕ) + 1 = (k : ℕ) then
        ((Real.sqrt ((((i : ℕ) + 1 : ℝ)) * ((d - (i : ℕ) : ℕ) : ℝ)) : ℝ) : ℂ)
      else 0 := by
  rw [spinMinus_def, Matrix.conjTranspose_apply, spinPlus_apply]
  split_ifs with h1 h2 h2
  · simp [Complex.conj_ofReal]
  · omega
  · omega
  · simp

/-- Conjugate transpose of `spinPlus d` is `spinMinus d`. -/
@[simp]
lemma conjTranspose_spinPlus (d : ℕ) : (spinPlus d)ᴴ = spinMinus d := by
  rfl

/-- Conjugate transpose of `spinMinus d` is `spinPlus d`. -/
@[simp]
lemma conjTranspose_spinMinus (d : ℕ) : (spinMinus d)ᴴ = spinPlus d := by
  rw [spinMinus_def, Matrix.conjTranspose_conjTranspose]

/-- Spin-$d/2$ angular momentum $x$-generator $\hat{J}_x = \frac{1}{2}(\hat{J}_+ + \hat{J}_-)$. -/
noncomputable def spinX (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (1 / 2 : ℂ) • (spinPlus d + spinMinus d)

/-- Definitional expansion of `spinX`. -/
lemma spinX_def (d : ℕ) :
    spinX d = (1 / 2 : ℂ) • (spinPlus d + spinMinus d) := by
  rfl

/-- Entrywise evaluation of `spinX`. -/
@[simp, grind =]
lemma spinX_apply (d : ℕ) (i k : Fin (d + 1)) :
    spinX d i k = (1 / 2 : ℂ) * (spinPlus d i k + spinMinus d i k) := by
  rfl

/-- Spin-$d/2$ angular momentum $y$-generator
$\hat{J}_y = \frac{1}{2\mathrm{i}}(\hat{J}_+ - \hat{J}_-)$. -/
noncomputable def spinY (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  (-(Complex.I / 2)) • (spinPlus d - spinMinus d)

/-- Definitional expansion of `spinY`. -/
lemma spinY_def (d : ℕ) :
    spinY d = (-(Complex.I / 2)) • (spinPlus d - spinMinus d) := by
  rfl

/-- Entrywise evaluation of `spinY`. -/
@[simp, grind =]
lemma spinY_apply (d : ℕ) (i k : Fin (d + 1)) :
    spinY d i k = (-(Complex.I / 2)) * (spinPlus d i k - spinMinus d i k) := by
  rfl

/-- Spin-$d/2$ angular momentum $z$-generator $\hat{J}_z = \mathrm{diag}(n - d / 2)_{n=0}^d$. -/
noncomputable def spinZ (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal fun n : Fin (d + 1) ↦ ((n : ℂ) - (d : ℂ) / 2)

/-- Definitional expansion of `spinZ`. -/
lemma spinZ_def (d : ℕ) :
    spinZ d = Matrix.diagonal fun n : Fin (d + 1) ↦ ((n : ℂ) - (d : ℂ) / 2) := by
  rfl

/-- Entrywise evaluation of `spinZ`. -/
@[simp, grind =]
lemma spinZ_apply (d : ℕ) (i k : Fin (d + 1)) :
    spinZ d i k = if i = k then ((i : ℂ) - (d : ℂ) / 2) else 0 := by
  rw [spinZ_def, Matrix.diagonal_apply]

/-- `spinX d` is Hermitian. -/
theorem isHermitian_spinX (d : ℕ) : (spinX d).IsHermitian := by
  rw [Matrix.IsHermitian, spinX_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    conjTranspose_spinPlus, conjTranspose_spinMinus]
  have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hstar]
  ext i k
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- `spinY d` is Hermitian. -/
theorem isHermitian_spinY (d : ℕ) : (spinY d).IsHermitian := by
  rw [Matrix.IsHermitian, spinY_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    conjTranspose_spinPlus, conjTranspose_spinMinus]
  have hstar : star (-(Complex.I / 2)) = Complex.I / 2 := by
    simp
    ring
  rw [hstar]
  ext i k
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- `spinZ d` is Hermitian. -/
theorem isHermitian_spinZ (d : ℕ) : (spinZ d).IsHermitian := by
  rw [Matrix.IsHermitian, spinZ_def, Matrix.diagonal_conjTranspose]
  congr 1
  ext n
  simp

/-- Raising and lowering operators recover $\hat{J}_\pm = \hat{J}_x \pm \mathrm{i}\hat{J}_y$. -/
theorem spinX_add_I_smul_spinY (d : ℕ) :
    spinX d + Complex.I • spinY d = spinPlus d := by
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, spinX_apply, spinY_apply]
  linear_combination (-(spinPlus d i k - spinMinus d i k) / 2) * Complex.I_sq

/-- Lowering operator recovery $\hat{J}_- = \hat{J}_x - \mathrm{i}\hat{J}_y$. -/
theorem spinX_sub_I_smul_spinY (d : ℕ) :
    spinX d - Complex.I • spinY d = spinMinus d := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, spinX_apply, spinY_apply]
  linear_combination ((spinPlus d i k - spinMinus d i k) / 2) * Complex.I_sq

end BasisAndGenerators

/-! ### 2. $\mathfrak{su}(2)$ Commutation Relations and Casimir Operator -/

section LieRelations

private lemma spinPlus_mul_spinMinus_apply (d : ℕ) (i k : Fin (d + 1)) :
    (spinPlus d * spinMinus d) i k =
      if i = k then ((i : ℂ) * ((d : ℂ) - (i : ℂ) + 1)) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    cases hi : (i : ℕ) with
    | zero =>
      simp [hi]
    | succ m =>
      have hm : m < d + 1 := by omega
      let m₀ : Fin (d + 1) := ⟨m, hm⟩
      have hterm : ∀ x : Fin (d + 1),
          spinPlus d i x * spinMinus d x i =
            if x = m₀ then ((m : ℂ) + 1) * ((d : ℂ) - (m : ℂ)) else 0 := fun x ↦ by
        by_cases hx : x = m₀
        · subst hx
          have hix : (i : ℕ) = (m₀ : ℕ) + 1 := by simp [m₀, hi]
          have hd : m ≤ d := by have := i.isLt; omega
          simp only [spinPlus_apply, spinMinus_apply, hix, ↓reduceIte]
          simp only [m₀]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Nat.cast_sub hd]
          push_cast
          ring
        · have hne : (i : ℕ) ≠ (x : ℕ) + 1 := fun heq ↦ hx (Fin.ext (by simp [m₀]; omega))
          simp [spinPlus_apply, spinMinus_apply, hx, hne, show ¬((x : ℕ) + 1 = (i : ℕ)) by omega]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      push_cast
      ring
  · simp only [hik, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ by
      simp only [spinPlus_apply, spinMinus_apply]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (by omega)) hik
      · simp
      · simp
      · simp

private lemma spinMinus_mul_spinPlus_apply (d : ℕ) (i k : Fin (d + 1)) :
    (spinMinus d * spinPlus d) i k =
      if i = k then (((i : ℂ) + 1) * ((d : ℂ) - (i : ℂ))) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    by_cases hi : (i : ℕ) < d
    · have hp : (i : ℕ) + 1 < d + 1 := by omega
      let p₀ : Fin (d + 1) := ⟨(i : ℕ) + 1, hp⟩
      have hterm : ∀ x : Fin (d + 1),
          spinMinus d i x * spinPlus d x i =
            if x = p₀ then (((i : ℂ) + 1) * ((d : ℂ) - (i : ℂ))) else 0 := fun x ↦ by
        by_cases hx : x = p₀
        · subst hx
          have hxi : (p₀ : ℕ) = (i : ℕ) + 1 := rfl
          have hd : (i : ℕ) ≤ d := hi.le
          simp only [spinMinus_apply, spinPlus_apply, hxi, ↓reduceIte]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Nat.cast_sub hd]
          push_cast
          ring
        · have hne : (i : ℕ) + 1 ≠ (x : ℕ) := fun heq ↦ hx (Fin.ext (by simp [p₀]; omega))
          simp [spinMinus_apply, spinPlus_apply, hx, hne, show ¬((x : ℕ) = (i : ℕ) + 1) by omega]
      simp_rw [hterm]
      simp
    · have hid : (i : ℕ) = d := by have := i.isLt; omega
      have hzero : ∀ x ∈ (Finset.univ : Finset (Fin (d + 1))),
          spinMinus d i x * spinPlus d x i = 0 := fun x _ ↦ by
        simp [spinMinus_apply, spinPlus_apply, show ¬((i : ℕ) + 1 = (x : ℕ)) by omega]
      rw [Finset.sum_eq_zero hzero, hid, sub_self, mul_zero]
  · simp only [hik, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ by
      simp only [spinMinus_apply, spinPlus_apply]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (by omega)) hik
      · simp
      · simp
      · simp

/-- Ladder commutator $[\hat{J}_+, \hat{J}_-] = 2 \hat{J}_z$. -/
theorem spinPlus_comm_spinMinus (d : ℕ) :
    spinPlus d * spinMinus d - spinMinus d * spinPlus d = (2 : ℂ) • spinZ d := by
  ext i k
  rw [Matrix.sub_apply, spinPlus_mul_spinMinus_apply, spinMinus_mul_spinPlus_apply,
    Matrix.smul_apply, smul_eq_mul, spinZ_apply]
  split_ifs <;> ring

/-- Cartan-raising commutator $[\hat{J}_z, \hat{J}_+] = \hat{J}_+$. -/
theorem spinZ_comm_spinPlus (d : ℕ) :
    spinZ d * spinPlus d - spinPlus d * spinZ d = spinPlus d := by
  ext i k
  rw [Matrix.sub_apply, spinZ_def, Matrix.diagonal_mul, Matrix.mul_diagonal, spinPlus_apply]
  split_ifs with h
  · have hnat : ((i : ℕ) : ℂ) = ((k : ℕ) : ℂ) + 1 := by exact_mod_cast h
    rw [hnat]
    ring
  · ring

/-- Cartan-lowering commutator $[\hat{J}_z, \hat{J}_-] = -\hat{J}_-$. -/
theorem spinZ_comm_spinMinus (d : ℕ) :
    spinZ d * spinMinus d - spinMinus d * spinZ d = -spinMinus d := by
  ext i k
  rw [Matrix.sub_apply, Matrix.neg_apply, spinZ_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    spinMinus_apply]
  split_ifs with h
  · have hnat : ((i : ℕ) : ℂ) + 1 = ((k : ℕ) : ℂ) := by exact_mod_cast h
    rw [← hnat]
    ring
  · ring

/-- $\mathfrak{su}(2)$ bracket $[\hat{J}_x, \hat{J}_y] = \mathrm{i}\hat{J}_z$. -/
theorem spinX_comm_spinY (d : ℕ) :
    spinX d * spinY d - spinY d * spinX d = Complex.I • spinZ d := by
  rw [spinX_def, spinY_def]
  have halg : ((1 / 2 : ℂ) • (spinPlus d + spinMinus d)) *
        ((-(Complex.I / 2)) • (spinPlus d - spinMinus d)) -
      ((-(Complex.I / 2)) • (spinPlus d - spinMinus d)) *
        ((1 / 2 : ℂ) • (spinPlus d + spinMinus d)) =
      (Complex.I / 2) • (spinPlus d * spinMinus d - spinMinus d * spinPlus d) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    ext i k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [halg, spinPlus_comm_spinMinus, smul_smul]
  norm_num

/-- Cyclic $\mathfrak{su}(2)$ bracket $[\hat{J}_y, \hat{J}_z] = \mathrm{i}\hat{J}_x$. -/
theorem spinY_comm_spinZ (d : ℕ) :
    spinY d * spinZ d - spinZ d * spinY d = Complex.I • spinX d := by
  rw [spinY_def, spinX_def]
  have halg : ((-(Complex.I / 2)) • (spinPlus d - spinMinus d)) * spinZ d -
      spinZ d * ((-(Complex.I / 2)) • (spinPlus d - spinMinus d)) =
      (-(Complex.I / 2)) • (-(spinZ d * spinPlus d - spinPlus d * spinZ d) +
        (spinZ d * spinMinus d - spinMinus d * spinZ d)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
    ext i k
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [halg, spinZ_comm_spinPlus, spinZ_comm_spinMinus, smul_smul]
  ext i k
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Cyclic $\mathfrak{su}(2)$ bracket $[\hat{J}_z, \hat{J}_x] = \mathrm{i}\hat{J}_y$. -/
theorem spinZ_comm_spinX (d : ℕ) :
    spinZ d * spinX d - spinX d * spinZ d = Complex.I • spinY d := by
  rw [spinX_def, spinY_def]
  have halg : spinZ d * ((1 / 2 : ℂ) • (spinPlus d + spinMinus d)) -
      ((1 / 2 : ℂ) • (spinPlus d + spinMinus d)) * spinZ d =
      (1 / 2 : ℂ) • ((spinZ d * spinPlus d - spinPlus d * spinZ d) +
        (spinZ d * spinMinus d - spinMinus d * spinZ d)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
    ext i k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [halg, spinZ_comm_spinPlus, spinZ_comm_spinMinus, smul_smul]
  ext i k
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination ((spinPlus d i k - spinMinus d i k) / 2) * Complex.I_sq

/-- Centrality of $\hat{E}_j = j \mathbb{I}$ in $\mathfrak{u}(2)$: every generator commutes with
scalar multiples of the identity. -/
theorem spinOp_comm_central {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (c : ℂ) :
    A * (c • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) -
      (c • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) * A = 0 := by
  simp

/-- The $\mathfrak{su}(2)$ Casimir operator
$\vec{J}^2 = \hat{J}_x^2 + \hat{J}_y^2 + \hat{J}_z^2$. -/
noncomputable def spinCasimir (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  spinX d * spinX d + spinY d * spinY d + spinZ d * spinZ d

/-- Definitional expansion of `spinCasimir`. -/
lemma spinCasimir_def (d : ℕ) :
    spinCasimir d = spinX d * spinX d + spinY d * spinY d + spinZ d * spinZ d := by
  rfl

/-- Casimir identity $\vec{J}^2 = j(j + 1)\mathbb{I}$ where $j = d / 2$. -/
theorem spinCasimir_eq (d : ℕ) :
    spinCasimir d =
      ((d : ℂ) / 2 * ((d : ℂ) / 2 + 1)) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
  have hxy : spinX d * spinX d + spinY d * spinY d =
      (1 / 2 : ℂ) • (spinPlus d * spinMinus d + spinMinus d * spinPlus d) := by
    rw [spinX_def, spinY_def]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    ext i k
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [spinCasimir_def, hxy]
  ext i k
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, spinPlus_mul_spinMinus_apply,
    spinMinus_mul_spinPlus_apply, spinZ_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply]
  simp only [smul_eq_mul]
  split_ifs <;> ring

end LieRelations

/-! ### 3. Finite Oscillator Realization, Errata Repairs, and Unitary Position Rotation -/

section OscillatorRealization

/-- Mode number matrix $\hat{n} = \hat{J}_z + \frac{d}{2}\mathbb{I}$. -/
noncomputable def modeNumberOp (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  spinZ d + ((d : ℂ) / 2) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)

/-- Definitional expansion of `modeNumberOp`. -/
lemma modeNumberOp_def (d : ℕ) :
    modeNumberOp d = spinZ d + ((d : ℂ) / 2) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
  rfl

/-- Diagonal normal form $\hat{n} = \mathrm{diag}(0, 1, \dots, d)$. -/
theorem modeNumberOp_eq_diagonal (d : ℕ) :
    modeNumberOp d = Matrix.diagonal fun n : Fin (d + 1) ↦ (n : ℂ) := by
  ext i k
  rw [modeNumberOp_def, Matrix.add_apply, spinZ_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  split_ifs with h <;> simp [smul_eq_mul]

/-- Entrywise evaluation of `modeNumberOp`. -/
@[simp, grind =]
lemma modeNumberOp_apply (d : ℕ) (i k : Fin (d + 1)) :
    modeNumberOp d i k = if i = k then (i : ℂ) else 0 := by
  rw [modeNumberOp_eq_diagonal, Matrix.diagonal_apply]

/-- Position matrix $\hat{q} = \hat{J}_x$ of the finite oscillator. -/
noncomputable def oscPosition (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  spinX d

/-- Definitional expansion of `oscPosition`. -/
lemma oscPosition_def (d : ℕ) : oscPosition d = spinX d := by rfl

/-- Momentum matrix $\hat{p} = -\hat{J}_y$ of the finite oscillator. -/
noncomputable def oscMomentum (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  -spinY d

/-- Definitional expansion of `oscMomentum`. -/
lemma oscMomentum_def (d : ℕ) : oscMomentum d = -spinY d := by rfl

/-- Oscillator Hamiltonian matrix $\hat{H} = \hat{J}_z + (\frac{d}{2} + \frac{1}{2})\mathbb{I}$. -/
noncomputable def oscHamiltonian (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  spinZ d + ((d : ℂ) / 2 + 1 / 2) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)

/-- Definitional expansion of `oscHamiltonian`. -/
lemma oscHamiltonian_def (d : ℕ) :
    oscHamiltonian d =
      spinZ d + ((d : ℂ) / 2 + 1 / 2) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
  rfl

/-- Dynamical postulate $[\hat{q}, \hat{H}] = \mathrm{i}\hat{p}$ (Eqs. 1 and 4). -/
theorem oscPosition_comm_oscHamiltonian (d : ℕ) :
    oscPosition d * oscHamiltonian d - oscHamiltonian d * oscPosition d =
      Complex.I • oscMomentum d := by
  rw [oscPosition_def, oscHamiltonian_def, oscMomentum_def]
  have h : spinX d * (spinZ d + ((d : ℂ) / 2 + 1 / 2) • 1) -
      (spinZ d + ((d : ℂ) / 2 + 1 / 2) • 1) * spinX d =
      -(spinZ d * spinX d - spinX d * spinZ d) := by
    simp [Matrix.mul_add, Matrix.add_mul]
  rw [h, spinZ_comm_spinX, smul_neg]

/-- Dynamical postulate $[\hat{p}, \hat{H}] = -\mathrm{i}\hat{q}$ (Eqs. 1 and 4). -/
theorem oscMomentum_comm_oscHamiltonian (d : ℕ) :
    oscMomentum d * oscHamiltonian d - oscHamiltonian d * oscMomentum d =
      (-Complex.I) • oscPosition d := by
  rw [oscPosition_def, oscHamiltonian_def, oscMomentum_def]
  have h : (-spinY d) * (spinZ d + ((d : ℂ) / 2 + 1 / 2) • 1) -
      (spinZ d + ((d : ℂ) / 2 + 1 / 2) • 1) * (-spinY d) =
      -(spinY d * spinZ d - spinZ d * spinY d) := by
    simp [Matrix.mul_add, Matrix.add_mul]
    abel
  rw [h, spinY_comm_spinZ, neg_smul]

/-- Repaired Eq. (5) (`main.tex:77`):
$+\mathrm{i}[\hat{q}, \hat{p}] = \hat{H} - (\frac{d}{2} + \frac{1}{2})\mathbb{I} = \hat{J}_z$. -/
theorem oscPosition_comm_oscMomentum_repaired (d : ℕ) :
    Complex.I • (oscPosition d * oscMomentum d - oscMomentum d * oscPosition d) =
      oscHamiltonian d -
        ((d : ℂ) / 2 + 1 / 2) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
  rw [oscPosition_def, oscMomentum_def, oscHamiltonian_def]
  have h : spinX d * (-spinY d) - (-spinY d) * spinX d =
      -(spinX d * spinY d - spinY d * spinX d) := by
    simp; abel
  rw [h, spinX_comm_spinY, smul_neg, smul_smul, Complex.I_mul_I]
  ext i k
  simp

/-- Case 1 counterexample refuting literal Eq. (5) (`main.tex:77`) for every $d \ge 1$:
$-\mathrm{i}[\hat{q}, \hat{p}] \ne \hat{H} - (\frac{d}{2} + \frac{1}{2})\mathbb{I}$. -/
theorem oscPosition_comm_oscMomentum_literal_false {d : ℕ} (hd : 1 ≤ d) :
    (-Complex.I) • (oscPosition d * oscMomentum d - oscMomentum d * oscPosition d) ≠
      oscHamiltonian d -
        ((d : ℂ) / 2 + 1 / 2) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
  intro heq
  have hrep := oscPosition_comm_oscMomentum_repaired d
  have hsum := congrArg₂ (· + ·) heq hrep
  have h0 : (-Complex.I) • (oscPosition d * oscMomentum d - oscMomentum d * oscPosition d) +
      Complex.I • (oscPosition d * oscMomentum d - oscMomentum d * oscPosition d) = 0 := by
    rw [neg_smul, neg_add_cancel]
  rw [h0] at hsum
  have h00 := congrFun (congrFun hsum 0) 0
  simp only [Matrix.zero_apply, Matrix.add_apply, oscHamiltonian_def, add_sub_cancel_right,
    spinZ_apply, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, zero_sub] at h00
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply hd0
  linear_combination h00

/-- Eigenvalue equation $\hat{J}_z \ket{j, n} = (n - j)\ket{j, n}$. -/
theorem spinZ_toEuclideanLin_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (spinZ d).toEuclideanLin (fockKet d n) = ((n : ℂ) - (d : ℂ) / 2) • fockKet d n := by
  ext k
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, spinZ_def, Matrix.mulVec_diagonal]
  simp only [fockKet_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

/-- Eigenvalue equation $\hat{n} \ket{j, n} = n \ket{j, n}$. -/
theorem modeNumberOp_toEuclideanLin_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (modeNumberOp d).toEuclideanLin (fockKet d n) = (n : ℂ) • fockKet d n := by
  ext k
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, modeNumberOp_eq_diagonal, Matrix.mulVec_diagonal]
  simp only [fockKet_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

/-- Eigenvalue equation $\hat{H} \ket{j, n} = (n + \frac{1}{2})\ket{j, n}$ (repairing Eq. 6). -/
theorem oscHamiltonian_toEuclideanLin_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (oscHamiltonian d).toEuclideanLin (fockKet d n) =
      ((n : ℂ) + 1 / 2) • fockKet d n := by
  rw [oscHamiltonian_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, spinZ_toEuclideanLin_fockKet, ← add_smul]
  congr 1
  ring

/-- Counterexample refuting the literal Eq. (6) claim $\hat{H}\ket{j,n} = n\ket{j,n}$
(`main.tex:83`) for every $d$ and every mode $n$. -/
theorem oscHamiltonian_toEuclideanLin_fockKet_literal_ne (d : ℕ) (n : Fin (d + 1)) :
    (oscHamiltonian d).toEuclideanLin (fockKet d n) ≠ (n : ℂ) • fockKet d n := by
  rw [oscHamiltonian_toEuclideanLin_fockKet]
  intro heq
  have hk := congrArg (fun v : EuclideanSpace ℂ (Fin (d + 1)) ↦ v.ofLp n) heq
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fockKet_apply, ↓reduceIte, mul_one] at hk
  norm_num at hk

/-- Casimir eigenvalue equation $\vec{J}^2 \ket{j, n} = j(j + 1)\ket{j, n}$ (Eq. 6). -/
theorem spinCasimir_toEuclideanLin_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (spinCasimir d).toEuclideanLin (fockKet d n) =
      ((d : ℂ) / 2 * ((d : ℂ) / 2 + 1)) • fockKet d n := by
  rw [spinCasimir_eq, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]

private lemma spinY_comm_spinX_I (d : ℕ) :
    ((-Complex.I) • spinY d) * spinX d - spinX d * ((-Complex.I) • spinY d) = -spinZ d := by
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, neg_smul]
  have h1 : spinY d * spinX d - spinX d * spinY d = -(Complex.I • spinZ d) := by
    rw [← spinX_comm_spinY d]
    abel
  rw [h1, smul_neg, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma spinY_comm_spinZ_I (d : ℕ) :
    ((-Complex.I) • spinY d) * spinZ d - spinZ d * ((-Complex.I) • spinY d) = spinX d := by
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, neg_smul, spinY_comm_spinZ,
    smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

section SpinRotation

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Unitary rotation identity
$e^{-\mathrm{i}\theta \hat{J}_y} \hat{J}_z e^{\mathrm{i}\theta \hat{J}_y} =
\cos\theta\,\hat{J}_z + \sin\theta\,\hat{J}_x$. -/
theorem exp_neg_I_spinY_conj_spinZ (d : ℕ) (θ : ℝ) :
    NormedSpace.exp ((-(θ : ℂ) * Complex.I) • spinY d) * spinZ d *
        NormedSpace.exp (((θ : ℂ) * Complex.I) • spinY d) =
      (Real.cos θ : ℂ) • spinZ d + (Real.sin θ : ℂ) • spinX d := by
  let K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Complex.I • spinY d
  let M : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    fun t ↦ (Real.cos t : ℂ) • spinZ d + (Real.sin t : ℂ) • spinX d
  let F : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    fun t ↦ NormedSpace.exp (t • K) * M t * NormedSpace.exp (t • (-K))
  have hM : ∀ t : ℝ, HasDerivAt M
      ((-Real.sin t : ℂ) • spinZ d + (Real.cos t : ℂ) • spinX d) t := fun t ↦ by
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) ((-Real.sin t : ℝ) : ℂ) t :=
      (Real.hasDerivAt_cos t).ofReal_comp
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) ((Real.cos t : ℝ) : ℂ) t :=
      (Real.hasDerivAt_sin t).ofReal_comp
    convert (hcos.smul_const (spinZ d)).add (hsin.smul_const (spinX d)) using 1
    simp [Complex.ofReal_neg, neg_smul]
  have hK_comm : ∀ t : ℝ, K * M t + M t * (-K) =
      (Real.sin t : ℂ) • spinZ d - (Real.cos t : ℂ) • spinX d := fun t ↦ by
    have hKZ : K * spinZ d - spinZ d * K = -spinX d := by
      have h1 : K * spinZ d - spinZ d * K =
          -(((-Complex.I) • spinY d) * spinZ d - spinZ d * ((-Complex.I) • spinY d)) := by
        simp only [K, neg_smul, Matrix.neg_mul, Matrix.mul_neg]
        abel
      rw [h1, spinY_comm_spinZ_I]
    have hKX : K * spinX d - spinX d * K = spinZ d := by
      have h1 : K * spinX d - spinX d * K =
          -(((-Complex.I) • spinY d) * spinX d - spinX d * ((-Complex.I) • spinY d)) := by
        simp only [K, neg_smul, Matrix.neg_mul, Matrix.mul_neg]
        abel
      rw [h1, spinY_comm_spinX_I, neg_neg]
    calc K * M t + M t * (-K)
      _ = (Real.cos t : ℂ) • (K * spinZ d - spinZ d * K) +
            (Real.sin t : ℂ) • (K * spinX d - spinX d * K) := by
          simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_neg]
          module
      _ = (Real.sin t : ℂ) • spinZ d - (Real.cos t : ℂ) • spinX d := by
          rw [hKZ, hKX]
          module
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have hL : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • K))
        (NormedSpace.exp (t • K) * K) t :=
      hasDerivAt_exp_smul_const (𝕂 := ℝ) K t
    have hR : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-K)))
        ((-K) * NormedSpace.exp (t • (-K))) t :=
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-K) t
    have hprod := (hL.mul (hM t)).mul hR
    convert hprod using 1
    have hsum : K * M t + M t * (-K) +
        ((-Real.sin t : ℂ) • spinZ d + (Real.cos t : ℂ) • spinX d) = 0 := by
      rw [hK_comm t]
      simp only [neg_smul]
      module
    have hmul0 : NormedSpace.exp (t • K) *
        (K * M t + M t * (-K) +
          ((-Real.sin t : ℂ) • spinZ d + (Real.cos t : ℂ) • spinX d)) *
        NormedSpace.exp (t • (-K)) = 0 := by
      rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
    rw [← hmul0]
    simp only [Pi.mul_apply, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hF_deriv t).differentiableAt)
    (fun t ↦ (hF_deriv t).deriv) θ 0
  have hF0 : F 0 = spinZ d := by simp [F, M]
  have hFθ : F θ = spinZ d := hconst.trans hF0
  have hinv : NormedSpace.exp (-(θ • K)) * NormedSpace.exp (θ • K) = 1 :=
    Matrix.exp_neg_mul_exp (θ • K)
  have hres : M θ = NormedSpace.exp (-(θ • K)) * spinZ d * NormedSpace.exp (θ • K) := by
    calc M θ = 1 * M θ * 1 := by simp
      _ = (NormedSpace.exp (-(θ • K)) * NormedSpace.exp (θ • K)) * M θ *
            (NormedSpace.exp (-(θ • K)) * NormedSpace.exp (θ • K)) := by rw [hinv]
      _ = NormedSpace.exp (-(θ • K)) * F θ * NormedSpace.exp (θ • K) := by
          simp only [F, Matrix.mul_assoc, smul_neg]
      _ = NormedSpace.exp (-(θ • K)) * spinZ d * NormedSpace.exp (θ • K) := by rw [hFθ]
  have hcoe : θ • K = ((θ : ℂ) * Complex.I) • spinY d := by
    rw [← Complex.coe_smul, smul_smul]
  have hnegcoe : -(θ • K) = (-(θ : ℂ) * Complex.I) • spinY d := by
    rw [hcoe, ← neg_smul, ← neg_mul]
  rw [hnegcoe, hcoe] at hres
  exact hres.symm

end SpinRotation

/-- Position-mode eigenvector relation $\ket{j, q}_{\hat{J}_x} =
e^{-\mathrm{i}\frac{\pi}{2}\hat{J}_y} \ket{j, q + j}_{\hat{J}_z}$ (Eq. 7, `main.tex:89`). -/
theorem oscPosition_toEuclideanLin_rotated_fockKet (d : ℕ) (n : Fin (d + 1)) :
    (oscPosition d).toEuclideanLin
        ((NormedSpace.exp ((-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d)).toEuclideanLin
          (fockKet d n)) =
      ((n : ℂ) - (d : ℂ) / 2) •
        ((NormedSpace.exp ((-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d)).toEuclideanLin
          (fockKet d n)) := by
  have hconj := exp_neg_I_spinY_conj_spinZ d (Real.pi / 2)
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    zero_smul, one_smul, zero_add] at hconj
  have hneg : ((-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d) =
      -((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d) := by
    rw [← neg_smul, ← neg_mul]
  have hinv : NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d) *
      NormedSpace.exp ((-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d) = 1 := by
    rw [hneg]
    exact Matrix.exp_mul_exp_neg _
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    NormedSpace.exp ((-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d)
  have hmul : spinX d * E = E * spinZ d := by
    calc spinX d * E
      _ = (E * spinZ d *
            NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d)) * E := by
          rw [← hconj]
      _ = E * spinZ d *
            (NormedSpace.exp ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) • spinY d) * E) := by
          simp only [Matrix.mul_assoc]
      _ = E * spinZ d := by
          rw [hinv, Matrix.mul_one]
  have hlin := congrArg (fun M ↦ M.toEuclideanLin (fockKet d n)) hmul
  change (spinX d * E).toLpLin 2 2 (fockKet d n) = (E * spinZ d).toLpLin 2 2 (fockKet d n) at hlin
  rw [Matrix.toLpLin_mul (q := 2), LinearMap.comp_apply,
    Matrix.toLpLin_mul (q := 2), LinearMap.comp_apply] at hlin
  change (oscPosition d).toEuclideanLin (E.toEuclideanLin (fockKet d n)) =
    E.toEuclideanLin ((spinZ d).toEuclideanLin (fockKet d n)) at hlin
  rw [hlin, spinZ_toEuclideanLin_fockKet, map_smul]

end OscillatorRealization

end Papers.arxiv_2509_07215
