module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00645.SHOLax
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 24-Parameter Linear SHO Library, Sparse Recoveries, and 1-DOF Potential Lax Pair

Formalization of the 24-parameter linear SILO operator library, exact embeddings and recovered
6-parameter sparse forms for the simple harmonic oscillator (SHO), and the general 1-DOF potential
Lax pair from Section 2 of Adriazola, Zhu, Kevrekidis, and Aceves (`arXiv:2503.00645v1`), carried
out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **24-parameter linear SHO library (`main.tex:191-196`)**: `shoLinearLibraryL`,
   `shoLinearLibraryP`, `shoLinearLibrary_paramCount`, and embeddings `shoFirstEmbedL`,
   `shoFirstEmbedP`, `shoSecondEmbedL`, `shoSecondEmbedP`, `shoFourParamEmbedL`,
   `shoFourParamEmbedP` (with definitional APIs `shoLinearLibraryL_def`, `shoLinearLibraryP_def`,
   `shoFirstEmbedL_def`, `shoFirstEmbedL_apply`, `shoFirstEmbedP_def`, `shoFirstEmbedP_apply`,
   `shoSecondEmbedL_def`, `shoSecondEmbedL_apply`, `shoSecondEmbedP_def`, `shoSecondEmbedP_apply`,
   `shoFourParamEmbedL_def`, `shoFourParamEmbedL_apply`, `shoFourParamEmbedP_def`,
   `shoFourParamEmbedP_apply`), together with exact `ℓ⁰` sparsity `= 6` in
   `siloL0Norm_shoFirstEmbed` and `siloL0Norm_shoSecondEmbed`.
2. **Recovered 6-parameter sparse forms (`main.tex:276-294`)**:
   `shoLinearLibrary_recoveredL1_isLaxPairAt`, `shoLinearLibrary_recoveredL2_isLaxPairAt`, and
   direct fidelity witnesses `shoLinearLibrary_recoveredL1_shoSecond` and
   `shoLinearLibrary_recoveredL2_shoFirst` connecting the recovered 6-parameter sparse forms to
   the embedded SHO families.
3. **1-DOF general potential Lax pair (`Section 2`)**: `(oneDofPotentialL, oneDofPotentialP)`
   with verification `isLaxPairAt_oneDofPotential` and harmonic witness
   `isLaxPairAt_oneDofPotential_harmonic`.

## Source correspondence

- `main.tex`, Section 2 (lines 188–196 and lines 274–317).

## Formalization Notes

- In the 1-DOF potential formula (Section 2), `P` requires a factor `1 / 2` in front of
  `∂_q √(2 V(q))`.
-/

public section

namespace Papers.arxiv_2503_00645

open scoped Matrix

/-! ### 24-Parameter Linear SHO Library and Recovered Sparse Forms -/

/-- General 12-parameter `2×2` linear phase-space operator `L̃(q, p)` for the SHO
(`main.tex:191-196`). -/
def shoLinearLibraryL (ξ : Fin 12 → ℝ) (q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ξ 0 * q + ξ 1 * p + ξ 8, ξ 2 * q + ξ 3 * p + ξ 9;
     ξ 4 * q + ξ 5 * p + ξ 10, ξ 6 * q + ξ 7 * p + ξ 11]

/-- Function-level definitional equation for `shoLinearLibraryL`. -/
theorem shoLinearLibraryL_def :
    shoLinearLibraryL = fun ξ q p ↦
      !![ξ 0 * q + ξ 1 * p + ξ 8, ξ 2 * q + ξ 3 * p + ξ 9;
         ξ 4 * q + ξ 5 * p + ξ 10, ξ 6 * q + ξ 7 * p + ξ 11] := by
  rfl

/-- `(0, 0)` entry of `shoLinearLibraryL`. -/
@[simp, grind =]
theorem shoLinearLibraryL_zero_zero (ξ : Fin 12 → ℝ) (q p : ℝ) :
    shoLinearLibraryL ξ q p 0 0 = ξ 0 * q + ξ 1 * p + ξ 8 := by
  rfl

/-- `(0, 1)` entry of `shoLinearLibraryL`. -/
@[simp, grind =]
theorem shoLinearLibraryL_zero_one (ξ : Fin 12 → ℝ) (q p : ℝ) :
    shoLinearLibraryL ξ q p 0 1 = ξ 2 * q + ξ 3 * p + ξ 9 := by
  rfl

/-- `(1, 0)` entry of `shoLinearLibraryL`. -/
@[simp, grind =]
theorem shoLinearLibraryL_one_zero (ξ : Fin 12 → ℝ) (q p : ℝ) :
    shoLinearLibraryL ξ q p 1 0 = ξ 4 * q + ξ 5 * p + ξ 10 := by
  rfl

/-- `(1, 1)` entry of `shoLinearLibraryL`. -/
@[simp, grind =]
theorem shoLinearLibraryL_one_one (ξ : Fin 12 → ℝ) (q p : ℝ) :
    shoLinearLibraryL ξ q p 1 1 = ξ 6 * q + ξ 7 * p + ξ 11 := by
  rfl

/-- General 12-parameter `2×2` linear phase-space operator `P̃(q, p)` for the SHO
(`main.tex:191-196`). -/
def shoLinearLibraryP (ζ : Fin 12 → ℝ) (q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ζ 0 * q + ζ 1 * p + ζ 8, ζ 2 * q + ζ 3 * p + ζ 9;
     ζ 4 * q + ζ 5 * p + ζ 10, ζ 6 * q + ζ 7 * p + ζ 11]

/-- Function-level definitional equation for `shoLinearLibraryP`. -/
theorem shoLinearLibraryP_def :
    shoLinearLibraryP = fun ζ q p ↦
      !![ζ 0 * q + ζ 1 * p + ζ 8, ζ 2 * q + ζ 3 * p + ζ 9;
         ζ 4 * q + ζ 5 * p + ζ 10, ζ 6 * q + ζ 7 * p + ζ 11] := by
  rfl

/-- `(0, 0)` entry of `shoLinearLibraryP`. -/
@[simp, grind =]
theorem shoLinearLibraryP_zero_zero (ζ : Fin 12 → ℝ) (q p : ℝ) :
    shoLinearLibraryP ζ q p 0 0 = ζ 0 * q + ζ 1 * p + ζ 8 := by
  rfl

/-- `(0, 1)` entry of `shoLinearLibraryP`. -/
@[simp, grind =]
theorem shoLinearLibraryP_zero_one (ζ : Fin 12 → ℝ) (q p : ℝ) :
    shoLinearLibraryP ζ q p 0 1 = ζ 2 * q + ζ 3 * p + ζ 9 := by
  rfl

/-- `(1, 0)` entry of `shoLinearLibraryP`. -/
@[simp, grind =]
theorem shoLinearLibraryP_one_zero (ζ : Fin 12 → ℝ) (q p : ℝ) :
    shoLinearLibraryP ζ q p 1 0 = ζ 4 * q + ζ 5 * p + ζ 10 := by
  rfl

/-- `(1, 1)` entry of `shoLinearLibraryP`. -/
@[simp, grind =]
theorem shoLinearLibraryP_one_one (ζ : Fin 12 → ℝ) (q p : ℝ) :
    shoLinearLibraryP ζ q p 1 1 = ζ 6 * q + ζ 7 * p + ζ 11 := by
  rfl

/-- Total dimension `12 + 12 = 24` of the linear SHO operator library (`main.tex:195`). -/
theorem shoLinearLibrary_paramCount : Fintype.card (Fin 12) + Fintype.card (Fin 12) = 24 := by
  norm_num

/-- Embedding of `shoFirstL a b m ω` into the 12-parameter linear SHO library. -/
noncomputable def shoFirstEmbedL (a b m ω : ℝ) : Fin 12 → ℝ :=
  ![0, a / m, a * b * ω, 0, a * ω / b, 0, 0, -a / m, 0, 0, 0, 0]

/-- Function-level definitional equation for `shoFirstEmbedL`. -/
theorem shoFirstEmbedL_def :
    shoFirstEmbedL = fun a b m ω ↦
      ![0, a / m, a * b * ω, 0, a * ω / b, 0, 0, -a / m, 0, 0, 0, 0] := by
  rfl

/-- Pointwise evaluation of `shoFirstEmbedL`. -/
theorem shoFirstEmbedL_apply (a b m ω : ℝ) (i : Fin 12) :
    shoFirstEmbedL a b m ω i =
      ![0, a / m, a * b * ω, 0, a * ω / b, 0, 0, -a / m, 0, 0, 0, 0] i := by
  rfl

/-- Embedding of `shoFirstP b ω` into the 12-parameter linear SHO library. -/
noncomputable def shoFirstEmbedP (b ω : ℝ) : Fin 12 → ℝ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, b * ω / 2, -ω / (2 * b), 0]

/-- Function-level definitional equation for `shoFirstEmbedP`. -/
theorem shoFirstEmbedP_def :
    shoFirstEmbedP = fun b ω ↦
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, b * ω / 2, -ω / (2 * b), 0] := by
  rfl

/-- Pointwise evaluation of `shoFirstEmbedP`. -/
theorem shoFirstEmbedP_apply (b ω : ℝ) (i : Fin 12) :
    shoFirstEmbedP b ω i =
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, b * ω / 2, -ω / (2 * b), 0] i := by
  rfl

/-- `shoLinearLibraryL` evaluated at `shoFirstEmbedL` recovers `shoFirstL`. -/
theorem shoLinearLibraryL_shoFirstEmbed (a b m ω q p : ℝ) :
    shoLinearLibraryL (shoFirstEmbedL a b m ω) q p = shoFirstL a b m ω q p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shoFirstEmbedL_apply] <;> ring

/-- `shoLinearLibraryP` evaluated at `shoFirstEmbedP` recovers `shoFirstP`. -/
theorem shoLinearLibraryP_shoFirstEmbed (b ω q p : ℝ) :
    shoLinearLibraryP (shoFirstEmbedP b ω) q p = shoFirstP b ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shoFirstEmbedP_apply]

/-- Embedding of `shoSecondL a b ω` into the 12-parameter linear SHO library. -/
noncomputable def shoSecondEmbedL (a b ω : ℝ) : Fin 12 → ℝ :=
  ![a, 0, 0, a / (b * ω), 0, a * b / ω, -a, 0, 0, 0, 0, 0]

/-- Function-level definitional equation for `shoSecondEmbedL`. -/
theorem shoSecondEmbedL_def :
    shoSecondEmbedL = fun a b ω ↦
      ![a, 0, 0, a / (b * ω), 0, a * b / ω, -a, 0, 0, 0, 0, 0] := by
  rfl

/-- Pointwise evaluation of `shoSecondEmbedL`. -/
theorem shoSecondEmbedL_apply (a b ω : ℝ) (i : Fin 12) :
    shoSecondEmbedL a b ω i =
      ![a, 0, 0, a / (b * ω), 0, a * b / ω, -a, 0, 0, 0, 0, 0] i := by
  rfl

/-- Embedding of `shoSecondP b ω` into the 12-parameter linear SHO library. -/
noncomputable def shoSecondEmbedP (b ω : ℝ) : Fin 12 → ℝ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, -ω / (2 * b), b * ω / 2, 0]

/-- Function-level definitional equation for `shoSecondEmbedP`. -/
theorem shoSecondEmbedP_def :
    shoSecondEmbedP = fun b ω ↦
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, -ω / (2 * b), b * ω / 2, 0] := by
  rfl

/-- Pointwise evaluation of `shoSecondEmbedP`. -/
theorem shoSecondEmbedP_apply (b ω : ℝ) (i : Fin 12) :
    shoSecondEmbedP b ω i =
      ![0, 0, 0, 0, 0, 0, 0, 0, 0, -ω / (2 * b), b * ω / 2, 0] i := by
  rfl

/-- `shoLinearLibraryL` evaluated at `shoSecondEmbedL` recovers `shoSecondL`. -/
theorem shoLinearLibraryL_shoSecondEmbed (a b ω q p : ℝ) :
    shoLinearLibraryL (shoSecondEmbedL a b ω) q p = shoSecondL a b ω q p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shoSecondEmbedL_apply] <;> ring

/-- `shoLinearLibraryP` evaluated at `shoSecondEmbedP` recovers `shoSecondP`. -/
theorem shoLinearLibraryP_shoSecondEmbed (b ω q p : ℝ) :
    shoLinearLibraryP (shoSecondEmbedP b ω) q p = shoSecondP b ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shoSecondEmbedP_apply]

/-- Embedding of `shoFourParamL` into the 12-parameter linear SHO library. -/
def shoFourParamEmbedL (ξ₁ ξ₂ ξ₃ ξ₄ : ℝ) : Fin 12 → ℝ :=
  ![ξ₁, ξ₃, ξ₂, ξ₄, ξ₂, ξ₄, -ξ₁, -ξ₃, 0, 0, 0, 0]

/-- Function-level definitional equation for `shoFourParamEmbedL`. -/
theorem shoFourParamEmbedL_def :
    shoFourParamEmbedL = fun ξ₁ ξ₂ ξ₃ ξ₄ ↦
      ![ξ₁, ξ₃, ξ₂, ξ₄, ξ₂, ξ₄, -ξ₁, -ξ₃, 0, 0, 0, 0] := by
  rfl

/-- Pointwise evaluation of `shoFourParamEmbedL`. -/
theorem shoFourParamEmbedL_apply (ξ₁ ξ₂ ξ₃ ξ₄ : ℝ) (i : Fin 12) :
    shoFourParamEmbedL ξ₁ ξ₂ ξ₃ ξ₄ i =
      ![ξ₁, ξ₃, ξ₂, ξ₄, ξ₂, ξ₄, -ξ₁, -ξ₃, 0, 0, 0, 0] i := by
  rfl

/-- Embedding of `shoFourParamP` into the 12-parameter linear SHO library. -/
def shoFourParamEmbedP (ζ₁ ζ₂ ζ₃ : ℝ) : Fin 12 → ℝ :=
  ![0, 0, ζ₁, ζ₂, -ζ₁, -ζ₂, 0, 0, 0, ζ₃, -ζ₃, 0]

/-- Function-level definitional equation for `shoFourParamEmbedP`. -/
theorem shoFourParamEmbedP_def :
    shoFourParamEmbedP = fun ζ₁ ζ₂ ζ₃ ↦
      ![0, 0, ζ₁, ζ₂, -ζ₁, -ζ₂, 0, 0, 0, ζ₃, -ζ₃, 0] := by
  rfl

/-- Pointwise evaluation of `shoFourParamEmbedP`. -/
theorem shoFourParamEmbedP_apply (ζ₁ ζ₂ ζ₃ : ℝ) (i : Fin 12) :
    shoFourParamEmbedP ζ₁ ζ₂ ζ₃ i =
      ![0, 0, ζ₁, ζ₂, -ζ₁, -ζ₂, 0, 0, 0, ζ₃, -ζ₃, 0] i := by
  rfl

/-- `shoLinearLibraryL` evaluated at `shoFourParamEmbedL` recovers `shoFourParamL`. -/
theorem shoLinearLibraryL_shoFourParamEmbed (ξ₁ ξ₂ ξ₃ ξ₄ q p : ℝ) :
    shoLinearLibraryL (shoFourParamEmbedL ξ₁ ξ₂ ξ₃ ξ₄) q p =
      shoFourParamL ξ₁ ξ₂ ξ₃ ξ₄ q p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shoFourParamEmbedL_apply]; ring

/-- `shoLinearLibraryP` evaluated at `shoFourParamEmbedP` recovers `shoFourParamP`. -/
theorem shoLinearLibraryP_shoFourParamEmbed (ζ₁ ζ₂ ζ₃ q p : ℝ) :
    shoLinearLibraryP (shoFourParamEmbedP ζ₁ ζ₂ ζ₃) q p =
      shoFourParamP ζ₁ ζ₂ ζ₃ q p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shoFourParamEmbedP_apply]; ring

private theorem sum_fin_twelve (f : Fin 12 → ℕ) :
    (∑ i : Fin 12, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ]
  ring

/-- The embedded first 2-parameter SHO family uses exactly `6` nonzero parameters out of `24`
when `a, b, m, ω ≠ 0` (`main.tex:274`). -/
theorem siloL0Norm_shoFirstEmbed {a b m ω : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : m ≠ 0) (hω : ω ≠ 0) :
    siloL0Norm (Fin.append (shoFirstEmbedL a b m ω) (shoFirstEmbedP b ω)) = 6 := by
  rw [siloL0Norm_append, siloL0Norm_eq_sum, siloL0Norm_eq_sum, sum_fin_twelve, sum_fin_twelve]
  have h1 : a / m ≠ 0 := div_ne_zero ha hm
  have h2 : a * b * ω ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hω
  have h4 : a * ω / b ≠ 0 := div_ne_zero (mul_ne_zero ha hω) hb
  have h7 : -a / m ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hm
  have h9 : b * ω / 2 ≠ 0 := div_ne_zero (mul_ne_zero hb hω) two_ne_zero
  have h10 : -ω / (2 * b) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hω) (mul_ne_zero two_ne_zero hb)
  simp [shoFirstEmbedL_apply, shoFirstEmbedP_apply, h1, h2, h4, h7, h9, h10]

/-- The embedded second 2-parameter SHO family uses exactly `6` nonzero parameters out of `24`
when `a, b, ω ≠ 0` (`main.tex:274`). -/
theorem siloL0Norm_shoSecondEmbed {a b ω : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hω : ω ≠ 0) :
    siloL0Norm (Fin.append (shoSecondEmbedL a b ω) (shoSecondEmbedP b ω)) = 6 := by
  rw [siloL0Norm_append, siloL0Norm_eq_sum, siloL0Norm_eq_sum, sum_fin_twelve, sum_fin_twelve]
  have h3 : a / (b * ω) ≠ 0 := div_ne_zero ha (mul_ne_zero hb hω)
  have h5 : a * b / ω ≠ 0 := div_ne_zero (mul_ne_zero ha hb) hω
  have h6 : -a ≠ 0 := neg_ne_zero.mpr ha
  have h9 : -ω / (2 * b) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hω) (mul_ne_zero two_ne_zero hb)
  have h10 : b * ω / 2 ≠ 0 := div_ne_zero (mul_ne_zero hb hω) two_ne_zero
  simp [shoSecondEmbedL_apply, shoSecondEmbedP_apply, ha, h3, h5, h6, h9, h10]

/-- Verification of the first recovered 6-parameter form `L̃₁` (`η₁, η₄, η₆, η₇` at
`ξ 0, ξ 3, ξ 5, ξ 6`) and `P̃` (`η₂₂, η₂₃` at `ζ 9, ζ 10`): when all other 18 parameters vanish,
the library evaluates to `[[η₁ q, η₄ p], [η₆ p, η₇ q]]` and `[[0, η₂₂], [η₂₃, 0]]`, and solves
`IsLaxPairAt` along `IsSHOSolution m ω q p t` under the four algebraic compatibility relations
(`main.tex:278-293`). -/
theorem shoLinearLibrary_recoveredL1_isLaxPairAt {ξ ζ : Fin 12 → ℝ}
    (hξ : ξ 1 = 0 ∧ ξ 2 = 0 ∧ ξ 4 = 0 ∧ ξ 7 = 0 ∧
      ξ 8 = 0 ∧ ξ 9 = 0 ∧ ξ 10 = 0 ∧ ξ 11 = 0)
    (hζ : ζ 0 = 0 ∧ ζ 1 = 0 ∧ ζ 2 = 0 ∧ ζ 3 = 0 ∧ ζ 4 = 0 ∧
      ζ 5 = 0 ∧ ζ 6 = 0 ∧ ζ 7 = 0 ∧ ζ 8 = 0 ∧ ζ 11 = 0)
    {m ω : ℝ} (hm : m ≠ 0)
    (hcompat1 : ξ 0 / m = ξ 3 * ζ 10 - ξ 5 * ζ 9)
    (hcompat2 : -ξ 3 * (m * ω ^ 2) = (ξ 0 - ξ 6) * ζ 9)
    (hcompat3 : -ξ 5 * (m * ω ^ 2) = (ξ 6 - ξ 0) * ζ 10)
    (hcompat4 : ξ 6 / m = ξ 5 * ζ 9 - ξ 3 * ζ 10)
    {q p : ℝ → ℝ} {t : ℝ} (hsol : IsSHOSolution m ω q p t) :
    (∀ u v, shoLinearLibraryL ξ u v = !![ξ 0 * u, ξ 3 * v; ξ 5 * v, ξ 6 * u] ∧
        shoLinearLibraryP ζ u v = !![0, ζ 9; ζ 10, 0]) ∧
      Matrix.IsLaxPairAt (fun s ↦ shoLinearLibraryL ξ (q s) (p s))
        (fun s ↦ shoLinearLibraryP ζ (q s) (p s)) t := by
  rcases hξ with ⟨h1, h2, h4, h7, h8, h9, h10, h11⟩
  rcases hζ with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z11⟩
  refine ⟨fun u v ↦ ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h1, h2, h4, h7, h8, h9, h10, h11]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z0, z1, z2, z3, z4, z5, z6, z7, z8, z11]
  · rcases isSHOSolution_iff.mp hsol with ⟨hq, hp⟩
    rw [Matrix.isLaxPairAt_iff, hasEntryDerivAt_fin_two_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((hq.const_mul (ξ 0)).add (hp.const_mul (ξ 1)) |>.add_const (ξ 8)).congr_deriv ?_
      rw [adCommutator_two_zero_zero]
      simp only [shoLinearLibraryL_zero_zero, shoLinearLibraryL_zero_one,
        shoLinearLibraryL_one_zero, shoLinearLibraryP_zero_zero, shoLinearLibraryP_zero_one,
        shoLinearLibraryP_one_zero, h1, h2, h4, h8, h9, h10, z0, z1, z2, z3, z4, z5, z8]
      have hmul1 : ξ 0 = (ξ 3 * ζ 10 - ξ 5 * ζ 9) * m := (div_eq_iff hm).mp hcompat1
      rw [hmul1]
      field_simp [hm]
      ring
    · refine ((hq.const_mul (ξ 2)).add (hp.const_mul (ξ 3)) |>.add_const (ξ 9)).congr_deriv ?_
      rw [adCommutator_two_zero_one]
      simp only [shoLinearLibraryL_zero_zero, shoLinearLibraryL_zero_one,
        shoLinearLibraryL_one_one, shoLinearLibraryP_zero_zero, shoLinearLibraryP_zero_one,
        shoLinearLibraryP_one_one, h1, h2, h7, h8, h9, h11, z0, z1, z2, z3, z6, z7, z8, z11]
      linear_combination (q t) * hcompat2
    · refine ((hq.const_mul (ξ 4)).add (hp.const_mul (ξ 5)) |>.add_const (ξ 10)).congr_deriv ?_
      rw [adCommutator_two_one_zero]
      simp only [shoLinearLibraryL_zero_zero, shoLinearLibraryL_one_zero,
        shoLinearLibraryL_one_one, shoLinearLibraryP_zero_zero, shoLinearLibraryP_one_zero,
        shoLinearLibraryP_one_one, h1, h4, h7, h8, h10, h11, z0, z1, z4, z5, z6, z7, z8, z11]
      linear_combination (q t) * hcompat3
    · refine ((hq.const_mul (ξ 6)).add (hp.const_mul (ξ 7)) |>.add_const (ξ 11)).congr_deriv ?_
      rw [adCommutator_two_one_one]
      simp only [shoLinearLibraryL_zero_one, shoLinearLibraryL_one_zero,
        shoLinearLibraryL_one_one, shoLinearLibraryP_zero_one, shoLinearLibraryP_one_zero,
        shoLinearLibraryP_one_one, h2, h4, h7, h9, h10, h11, z2, z3, z4, z5, z6, z7, z11]
      have hmul4 : ξ 6 = (ξ 5 * ζ 9 - ξ 3 * ζ 10) * m := (div_eq_iff hm).mp hcompat4
      rw [hmul4]
      field_simp [hm]
      ring

/-- Verification of the second recovered 6-parameter form `L̃₂` (`η₂, η₃, η₅, η₈` at
`ξ 1, ξ 2, ξ 4, ξ 7`) and `P̃` (`η₂₂, η₂₃` at `ζ 9, ζ 10`): when all other 18 parameters vanish,
the library evaluates to `[[η₂ p, η₃ q], [η₅ q, η₈ p]]` and `[[0, η₂₂], [η₂₃, 0]]`, and solves
`IsLaxPairAt` along `IsSHOSolution m ω q p t` under the four algebraic compatibility relations
(`main.tex:278-293`). -/
theorem shoLinearLibrary_recoveredL2_isLaxPairAt {ξ ζ : Fin 12 → ℝ}
    (hξ : ξ 0 = 0 ∧ ξ 3 = 0 ∧ ξ 5 = 0 ∧ ξ 6 = 0 ∧
      ξ 8 = 0 ∧ ξ 9 = 0 ∧ ξ 10 = 0 ∧ ξ 11 = 0)
    (hζ : ζ 0 = 0 ∧ ζ 1 = 0 ∧ ζ 2 = 0 ∧ ζ 3 = 0 ∧ ζ 4 = 0 ∧
      ζ 5 = 0 ∧ ζ 6 = 0 ∧ ζ 7 = 0 ∧ ζ 8 = 0 ∧ ζ 11 = 0)
    {m ω : ℝ} (hm : m ≠ 0)
    (hcompat1 : -ξ 1 * (m * ω ^ 2) = ξ 2 * ζ 10 - ξ 4 * ζ 9)
    (hcompat2 : ξ 2 / m = (ξ 1 - ξ 7) * ζ 9)
    (hcompat3 : ξ 4 / m = (ξ 7 - ξ 1) * ζ 10)
    (hcompat4 : -ξ 7 * (m * ω ^ 2) = ξ 4 * ζ 9 - ξ 2 * ζ 10)
    {q p : ℝ → ℝ} {t : ℝ} (hsol : IsSHOSolution m ω q p t) :
    (∀ u v, shoLinearLibraryL ξ u v = !![ξ 1 * v, ξ 2 * u; ξ 4 * u, ξ 7 * v] ∧
        shoLinearLibraryP ζ u v = !![0, ζ 9; ζ 10, 0]) ∧
      Matrix.IsLaxPairAt (fun s ↦ shoLinearLibraryL ξ (q s) (p s))
        (fun s ↦ shoLinearLibraryP ζ (q s) (p s)) t := by
  rcases hξ with ⟨h0, h3, h5, h6, h8, h9, h10, h11⟩
  rcases hζ with ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z11⟩
  refine ⟨fun u v ↦ ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h0, h3, h5, h6, h8, h9, h10, h11]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z0, z1, z2, z3, z4, z5, z6, z7, z8, z11]
  · rcases isSHOSolution_iff.mp hsol with ⟨hq, hp⟩
    rw [Matrix.isLaxPairAt_iff, hasEntryDerivAt_fin_two_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ((hq.const_mul (ξ 0)).add (hp.const_mul (ξ 1)) |>.add_const (ξ 8)).congr_deriv ?_
      rw [adCommutator_two_zero_zero]
      simp only [shoLinearLibraryL_zero_zero, shoLinearLibraryL_zero_one,
        shoLinearLibraryL_one_zero, shoLinearLibraryP_zero_zero, shoLinearLibraryP_zero_one,
        shoLinearLibraryP_one_zero, h0, h3, h5, h8, h9, h10, z0, z1, z2, z3, z4, z5, z8]
      linear_combination (q t) * hcompat1
    · refine ((hq.const_mul (ξ 2)).add (hp.const_mul (ξ 3)) |>.add_const (ξ 9)).congr_deriv ?_
      rw [adCommutator_two_zero_one]
      simp only [shoLinearLibraryL_zero_zero, shoLinearLibraryL_zero_one,
        shoLinearLibraryL_one_one, shoLinearLibraryP_zero_zero, shoLinearLibraryP_zero_one,
        shoLinearLibraryP_one_one, h0, h3, h6, h8, h9, h11, z0, z1, z2, z3, z6, z7, z8, z11]
      have hmul2 : ξ 2 = (ξ 1 - ξ 7) * ζ 9 * m := (div_eq_iff hm).mp hcompat2
      rw [hmul2]
      field_simp [hm]
      ring
    · refine ((hq.const_mul (ξ 4)).add (hp.const_mul (ξ 5)) |>.add_const (ξ 10)).congr_deriv ?_
      rw [adCommutator_two_one_zero]
      simp only [shoLinearLibraryL_zero_zero, shoLinearLibraryL_one_zero,
        shoLinearLibraryL_one_one, shoLinearLibraryP_zero_zero, shoLinearLibraryP_one_zero,
        shoLinearLibraryP_one_one, h0, h5, h6, h8, h10, h11, z0, z1, z4, z5, z6, z7, z8, z11]
      have hmul3 : ξ 4 = (ξ 7 - ξ 1) * ζ 10 * m := (div_eq_iff hm).mp hcompat3
      rw [hmul3]
      field_simp [hm]
      ring
    · refine ((hq.const_mul (ξ 6)).add (hp.const_mul (ξ 7)) |>.add_const (ξ 11)).congr_deriv ?_
      rw [adCommutator_two_one_one]
      simp only [shoLinearLibraryL_zero_one, shoLinearLibraryL_one_zero,
        shoLinearLibraryL_one_one, shoLinearLibraryP_zero_one, shoLinearLibraryP_one_zero,
        shoLinearLibraryP_one_one, h3, h5, h6, h9, h10, h11, z2, z3, z4, z5, z6, z7, z11]
      linear_combination (q t) * hcompat4

/-- Fidelity witness: instantiating `shoLinearLibrary_recoveredL1_isLaxPairAt` at the embedded
second 2-parameter SHO family (`shoSecondEmbedL`, `shoSecondEmbedP`) for unit mass `m = 1`
when `b ≠ 0` and `ω ≠ 0` yields the recovered `L̃₁, P̃` block equations and `Matrix.IsLaxPairAt`
along `IsSHOSolution 1 ω q p t` (`main.tex:276-294`). -/
theorem shoLinearLibrary_recoveredL1_shoSecond {a b ω : ℝ} (hb : b ≠ 0) (hω : ω ≠ 0)
    {q p : ℝ → ℝ} {t : ℝ} (hsol : IsSHOSolution 1 ω q p t) :
    (∀ u v, shoLinearLibraryL (shoSecondEmbedL a b ω) u v =
          !![a * u, a / (b * ω) * v; a * b / ω * v, -a * u] ∧
        shoLinearLibraryP (shoSecondEmbedP b ω) u v =
          !![0, -ω / (2 * b); b * ω / 2, 0]) ∧
      Matrix.IsLaxPairAt (fun s ↦ shoLinearLibraryL (shoSecondEmbedL a b ω) (q s) (p s))
        (fun s ↦ shoLinearLibraryP (shoSecondEmbedP b ω) (q s) (p s)) t := by
  have h := shoLinearLibrary_recoveredL1_isLaxPairAt
    (ξ := shoSecondEmbedL a b ω) (ζ := shoSecondEmbedP b ω) (m := 1) (ω := ω)
    (by simp [shoSecondEmbedL_apply]) (by simp [shoSecondEmbedP_apply]) one_ne_zero
    (by simp [shoSecondEmbedL_apply, shoSecondEmbedP_apply]; field_simp [hb, hω]; ring)
    (by simp [shoSecondEmbedL_apply, shoSecondEmbedP_apply]; field_simp [hb, hω]; ring)
    (by simp [shoSecondEmbedL_apply, shoSecondEmbedP_apply]; field_simp [hb, hω]; ring)
    (by simp [shoSecondEmbedL_apply, shoSecondEmbedP_apply]; field_simp [hb, hω]; ring)
    hsol
  simpa [shoSecondEmbedL_apply, shoSecondEmbedP_apply] using h

/-- Fidelity witness: instantiating `shoLinearLibrary_recoveredL2_isLaxPairAt` at the embedded
first 2-parameter SHO family (`shoFirstEmbedL`, `shoFirstEmbedP`) when `b ≠ 0` and `m ≠ 0`
yields the recovered `L̃₂, P̃` block equations and `Matrix.IsLaxPairAt` along
`IsSHOSolution m ω q p t` (`main.tex:276-294`). -/
theorem shoLinearLibrary_recoveredL2_shoFirst {a b m ω : ℝ} (hb : b ≠ 0) (hm : m ≠ 0)
    {q p : ℝ → ℝ} {t : ℝ} (hsol : IsSHOSolution m ω q p t) :
    (∀ u v, shoLinearLibraryL (shoFirstEmbedL a b m ω) u v =
          !![a / m * v, a * b * ω * u; a * ω / b * u, -a / m * v] ∧
        shoLinearLibraryP (shoFirstEmbedP b ω) u v =
          !![0, b * ω / 2; -ω / (2 * b), 0]) ∧
      Matrix.IsLaxPairAt (fun s ↦ shoLinearLibraryL (shoFirstEmbedL a b m ω) (q s) (p s))
        (fun s ↦ shoLinearLibraryP (shoFirstEmbedP b ω) (q s) (p s)) t := by
  have h := shoLinearLibrary_recoveredL2_isLaxPairAt
    (ξ := shoFirstEmbedL a b m ω) (ζ := shoFirstEmbedP b ω) (m := m) (ω := ω)
    (by simp [shoFirstEmbedL_apply]) (by simp [shoFirstEmbedP_apply]) hm
    (by simp [shoFirstEmbedL_apply, shoFirstEmbedP_apply]; field_simp [hb, hm]; ring)
    (by simp [shoFirstEmbedL_apply, shoFirstEmbedP_apply]; field_simp [hb, hm]; ring)
    (by simp [shoFirstEmbedL_apply, shoFirstEmbedP_apply]; field_simp [hb, hm]; ring)
    (by simp [shoFirstEmbedL_apply, shoFirstEmbedP_apply]; field_simp [hb, hm]; ring)
    hsol
  simpa [shoFirstEmbedL_apply, shoFirstEmbedP_apply] using h

/-! ### One-Degree-of-Freedom General Potential Lax Pair -/

/-- Lax operator `L = [[p, √(2 V(q))], [√(2 V(q)), -p]]` for a 1-DOF mechanical system
`H = p^2 / 2 + V(q)` (`Section 2`). -/
noncomputable def oneDofPotentialL (V : ℝ → ℝ) (q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.tracelessSymmTwo p (Real.sqrt (2 * V q))

/-- Function-level definitional equation for `oneDofPotentialL`. -/
theorem oneDofPotentialL_def :
    oneDofPotentialL = fun V q p ↦ Matrix.tracelessSymmTwo p (Real.sqrt (2 * V q)) := by
  rfl

/-- Pointwise expansion of `oneDofPotentialL`. -/
@[simp, grind =]
theorem oneDofPotentialL_apply (V : ℝ → ℝ) (q p : ℝ) :
    oneDofPotentialL V q p = Matrix.tracelessSymmTwo p (Real.sqrt (2 * V q)) := by
  rfl

/-- Companion operator `P = skewTwo ((1 / 2) * V'(q) / √(2 V(q)))` for a 1-DOF mechanical
system `H = p^2 / 2 + V(q)` (`Section 2`). -/
noncomputable def oneDofPotentialP (V V' : ℝ → ℝ) (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.skewTwo ((1 / 2) * (V' q / Real.sqrt (2 * V q)))

/-- Function-level definitional equation for `oneDofPotentialP`. -/
theorem oneDofPotentialP_def :
    oneDofPotentialP = fun V V' q ↦ Matrix.skewTwo ((1 / 2) * (V' q / Real.sqrt (2 * V q))) := by
  rfl

/-- Pointwise expansion of `oneDofPotentialP`. -/
@[simp, grind =]
theorem oneDofPotentialP_apply (V V' : ℝ → ℝ) (q : ℝ) :
    oneDofPotentialP V V' q = Matrix.skewTwo ((1 / 2) * (V' q / Real.sqrt (2 * V q))) := by
  rfl

/-- For `0 < V(q(t))`, any solution `(q, p)` of `q'(t) = p(t)`, `p'(t) = -V'(q(t))`
satisfies the Lax pair equation for `(oneDofPotentialL V, oneDofPotentialP V V')`. -/
theorem isLaxPairAt_oneDofPotential {V V' q p : ℝ → ℝ} {t : ℝ}
    (hVpos : 0 < V (q t)) (hV : HasDerivAt V (V' (q t)) (q t))
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-V' (q t)) t) :
    Matrix.IsLaxPairAt (fun s ↦ oneDofPotentialL V (q s) (p s))
      (fun s ↦ oneDofPotentialP V V' (q s)) t := by
  rw [oneDofPotentialL_def, oneDofPotentialP_def, Matrix.isLaxPairAt_tracelessSymmTwo_skewTwo_iff]
  have h2Vpos : 0 < 2 * V (q t) := by positivity
  have hsqrt_ne : Real.sqrt (2 * V (q t)) ≠ 0 := (Real.sqrt_pos.mpr h2Vpos).ne'
  have h2V : HasDerivAt (fun s ↦ 2 * V (q s)) (2 * (V' (q t) * p t)) t :=
    (hV.comp t hq).const_mul 2
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * V (q s)))
      ((2 * (V' (q t) * p t)) / (2 * Real.sqrt (2 * V (q t)))) t :=
    h2V.sqrt h2Vpos.ne'
  refine ⟨hp.congr_deriv ?_, hsqrt.congr_deriv ?_⟩
  · field_simp [hsqrt_ne]
  · field_simp [hsqrt_ne]

/-- Non-vacuity witness for `isLaxPairAt_oneDofPotential`: `V(q) = q^2 / 2` along
`q(t) = cos t`, `p(t) = -sin t` at `t = 0`. -/
theorem isLaxPairAt_oneDofPotential_harmonic :
    Matrix.IsLaxPairAt
      (fun s ↦ oneDofPotentialL (fun q ↦ q ^ 2 / 2) (Real.cos s) (-Real.sin s))
      (fun s ↦ oneDofPotentialP (fun q ↦ q ^ 2 / 2) (fun q ↦ q) (Real.cos s)) 0 := by
  refine isLaxPairAt_oneDofPotential (by norm_num) ?_ ?_ ?_
  · convert ((hasDerivAt_id' (Real.cos 0)).pow 2).div_const 2 using 1
    simp
  · simpa using Real.hasDerivAt_cos 0
  · convert (Real.hasDerivAt_sin 0).neg using 1

end Papers.arxiv_2503_00645
