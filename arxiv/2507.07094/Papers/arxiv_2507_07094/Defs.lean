module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan,
   "Numbers with three close factorizations and central lattice points on hyperbolas",
   arXiv:2507.07094 (v1), https://arxiv.org/abs/2507.07094. Original paper copyright (c) 2025
   Tsz Ho Chan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Pell

/-!
# Core Definitions for Close Factorizations and Pell Lattice Families

Shared carrier definitions and unfolding lemmas for `arXiv:2507.07094v1`
(`New3CloseFactor.tex`):
* `Papers.«arxiv-2507.07094».IsCloseFactorization` (`\eqref{factor1}`, general $k = m + 1$);
* `Papers.«arxiv-2507.07094».IsThreeCloseFactorization` ($k = 3$ specialization);
* `Papers.«arxiv-2507.07094».pellThreeTwoSol` (`Pell.Solution₁ 2` carrier for $(3 + 2\sqrt{2})^n$)
  and its coordinate/factor sequences `pellThreeTwoX`, `pellThreeTwoY`, `pellThreeTwoB1`,
  `pellThreeTwoB2`, `pellThreeTwoA1`, `pellThreeTwoA2`, `pellThreeTwoB`, `pellThreeTwoA`,
  `pellThreeTwoN` (`\eqref{pell}`).
-/

public section

namespace Papers.arxiv_2507_07094

/-- A positive integer $N$ admits a $(m + 1)$-close factorization with base factors $A, B > 0$
and strictly increasing positive shifts $a, b : \mathrm{Fin}\ m \to \mathbb{N}$ when $N = A B$
and $(N : \mathbb{Z}) = (A + a_i)(B - b_i)$ for every $i$. -/
@[expose] def IsCloseFactorization (N A B : ℕ) {m : ℕ} (a b : Fin m → ℕ) : Prop :=
  0 < N ∧ 0 < A ∧ 0 < B ∧ StrictMono a ∧ StrictMono b ∧
    (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ N = A * B ∧
    ∀ i, (N : ℤ) = (A + a i) * ((B : ℤ) - b i)

/-- Definitional unfolding of `IsCloseFactorization`. -/
theorem isCloseFactorization_def (N A B : ℕ) {m : ℕ} (a b : Fin m → ℕ) :
    IsCloseFactorization N A B a b =
      (0 < N ∧ 0 < A ∧ 0 < B ∧ StrictMono a ∧ StrictMono b ∧
        (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ N = A * B ∧
        ∀ i, (N : ℤ) = (A + a i) * ((B : ℤ) - b i)) :=
  rfl

/-- Characterization of `IsCloseFactorization`. -/
@[simp, grind =]
theorem isCloseFactorization_iff {N A B m : ℕ} {a b : Fin m → ℕ} :
    IsCloseFactorization N A B a b ↔
      0 < N ∧ 0 < A ∧ 0 < B ∧ StrictMono a ∧ StrictMono b ∧
        (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ N = A * B ∧
        ∀ i, (N : ℤ) = (A + a i) * ((B : ℤ) - b i) :=
  Iff.rfl

/-- A positive integer $N$ admits three close factorizations $N = A B = (A + a_1)(B - b_1) =
(A + a_2)(B - b_2)$ with $0 < A, B$, $0 < a_1 < a_2$, and $0 < b_1 < b_2$. -/
@[expose] def IsThreeCloseFactorization (N A B a₁ a₂ b₁ b₂ : ℕ) : Prop :=
  0 < N ∧ 0 < A ∧ 0 < B ∧ 0 < a₁ ∧ a₁ < a₂ ∧ 0 < b₁ ∧ b₁ < b₂ ∧ N = A * B ∧
    (N : ℤ) = (A + a₁) * ((B : ℤ) - b₁) ∧ (N : ℤ) = (A + a₂) * ((B : ℤ) - b₂)

/-- Definitional unfolding of `IsThreeCloseFactorization`. -/
theorem isThreeCloseFactorization_def (N A B a₁ a₂ b₁ b₂ : ℕ) :
    IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ =
      (0 < N ∧ 0 < A ∧ 0 < B ∧ 0 < a₁ ∧ a₁ < a₂ ∧ 0 < b₁ ∧ b₁ < b₂ ∧ N = A * B ∧
        (N : ℤ) = (A + a₁) * ((B : ℤ) - b₁) ∧ (N : ℤ) = (A + a₂) * ((B : ℤ) - b₂)) :=
  rfl

/-- Characterization of `IsThreeCloseFactorization`. -/
@[simp, grind =]
theorem isThreeCloseFactorization_iff {N A B a₁ a₂ b₁ b₂ : ℕ} :
    IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ ↔
      0 < N ∧ 0 < A ∧ 0 < B ∧ 0 < a₁ ∧ a₁ < a₂ ∧ 0 < b₁ ∧ b₁ < b₂ ∧ N = A * B ∧
        (N : ℤ) = (A + a₁) * ((B : ℤ) - b₁) ∧ (N : ℤ) = (A + a₂) * ((B : ℤ) - b₂) :=
  Iff.rfl

/-- Fundamental solution `(3, 2)` of Pell's equation `x ^ 2 - 2 * y ^ 2 = 1` in `Mathlib`'s
canonical `Pell.Solution₁ 2` carrier, corresponding to `3 + 2 * √2`. -/
@[expose] def pellThreeTwoSol : _root_.Pell.Solution₁ 2 :=
  _root_.Pell.Solution₁.mk 3 2 (by norm_num)

/-- The `x`-coordinate of the fundamental Pell solution `pellThreeTwoSol` is `3`. -/
@[simp, grind =]
theorem pellThreeTwoSol_x : pellThreeTwoSol.x = 3 := by
  rw [pellThreeTwoSol, _root_.Pell.Solution₁.x_mk]

/-- The `y`-coordinate of the fundamental Pell solution `pellThreeTwoSol` is `2`. -/
@[simp, grind =]
theorem pellThreeTwoSol_y : pellThreeTwoSol.y = 2 := by
  rw [pellThreeTwoSol, _root_.Pell.Solution₁.y_mk]

/-- The `x`-coordinate sequence `x_n` defined by `x_n + y_n * √2 = (3 + 2 * √2)^n`. -/
@[expose] def pellThreeTwoX (n : ℕ) : ℤ :=
  (pellThreeTwoSol ^ n).x

/-- The `y`-coordinate sequence `y_n` defined by `x_n + y_n * √2 = (3 + 2 * √2)^n`. -/
@[expose] def pellThreeTwoY (n : ℕ) : ℤ :=
  (pellThreeTwoSol ^ n).y

/-- Definitional unfolding of `pellThreeTwoX`. -/
theorem pellThreeTwoX_def (n : ℕ) : pellThreeTwoX n = (pellThreeTwoSol ^ n).x :=
  rfl

/-- Definitional unfolding of `pellThreeTwoY`. -/
theorem pellThreeTwoY_def (n : ℕ) : pellThreeTwoY n = (pellThreeTwoSol ^ n).y :=
  rfl

/-- Shift parameter `b₁(n) = (x_n - 3) / 2` in the Pell construction. -/
@[expose] def pellThreeTwoB1 (n : ℕ) : ℤ :=
  (pellThreeTwoX n - 3) / 2

/-- Shift parameter `b₂(n) = y_n - 2` in the Pell construction. -/
@[expose] def pellThreeTwoB2 (n : ℕ) : ℤ :=
  pellThreeTwoY n - 2

/-- Shift parameter `a₁(n) = (x_n - 1) / 2` in the Pell construction. -/
@[expose] def pellThreeTwoA1 (n : ℕ) : ℤ :=
  (pellThreeTwoX n - 1) / 2

/-- Shift parameter `a₂(n) = y_n` in the Pell construction. -/
@[expose] def pellThreeTwoA2 (n : ℕ) : ℤ :=
  pellThreeTwoY n

/-- Smaller base factor `B(n) = b₁(n) * (b₁(n) + 3)` in the Pell construction. -/
@[expose] def pellThreeTwoB (n : ℕ) : ℤ :=
  pellThreeTwoB1 n * (pellThreeTwoB1 n + 3)

/-- Larger base factor `A(n) = (b₁(n) + 1) * (b₁(n) + 2)` in the Pell construction. -/
@[expose] def pellThreeTwoA (n : ℕ) : ℤ :=
  (pellThreeTwoB1 n + 1) * (pellThreeTwoB1 n + 2)

/-- Product `N(n) = A(n) * B(n)` in the Pell construction. -/
@[expose] def pellThreeTwoN (n : ℕ) : ℤ :=
  pellThreeTwoA n * pellThreeTwoB n

/-- Definitional unfolding of `pellThreeTwoB1`. -/
theorem pellThreeTwoB1_def (n : ℕ) : pellThreeTwoB1 n = (pellThreeTwoX n - 3) / 2 :=
  rfl

/-- Definitional unfolding of `pellThreeTwoB2`. -/
theorem pellThreeTwoB2_def (n : ℕ) : pellThreeTwoB2 n = pellThreeTwoY n - 2 :=
  rfl

/-- Definitional unfolding of `pellThreeTwoA1`. -/
theorem pellThreeTwoA1_def (n : ℕ) : pellThreeTwoA1 n = (pellThreeTwoX n - 1) / 2 :=
  rfl

/-- Definitional unfolding of `pellThreeTwoA2`. -/
theorem pellThreeTwoA2_def (n : ℕ) : pellThreeTwoA2 n = pellThreeTwoY n :=
  rfl

/-- Definitional unfolding of `pellThreeTwoB`. -/
theorem pellThreeTwoB_def (n : ℕ) :
    pellThreeTwoB n = pellThreeTwoB1 n * (pellThreeTwoB1 n + 3) :=
  rfl

/-- Definitional unfolding of `pellThreeTwoA`. -/
theorem pellThreeTwoA_def (n : ℕ) :
    pellThreeTwoA n = (pellThreeTwoB1 n + 1) * (pellThreeTwoB1 n + 2) :=
  rfl

/-- Definitional unfolding of `pellThreeTwoN`. -/
theorem pellThreeTwoN_def (n : ℕ) : pellThreeTwoN n = pellThreeTwoA n * pellThreeTwoB n :=
  rfl

end Papers.arxiv_2507_07094
