module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2512_14871.Defs
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# Canonical Jordan, Skew-Symmetric, and Sylvester Transition Blocks

Jordan blocks `J_m(λ)`, skew-symmetric normal-form blocks `M_m`, `N_m(λ)`, `K_m(λ)`, `L_{2m-1}`,
and Sylvester transition matrices `E_α`, `F_α`, `P_α`, `R_α`, `S_α` for `arXiv:2512.14871v1`.

## Main declarations

- `Papers.arxiv_2512_14871.jordanBlock`, `Papers.arxiv_2512_14871.skewSubdiagBlock`,
  `Papers.arxiv_2512_14871.skewAntiBlock`, `Papers.arxiv_2512_14871.skewCanonicalPair`,
  `Papers.arxiv_2512_14871.skewOddBlock`: blocks `(2.2)–(2.5)`.
- `Papers.arxiv_2512_14871.antiDiagBlock`, `Papers.arxiv_2512_14871.altSignDiag`,
  `Papers.arxiv_2512_14871.sylvesterP`, `Papers.arxiv_2512_14871.sylvesterR`,
  `Papers.arxiv_2512_14871.sylvesterS`: transition matrices `(4.16)` and `(4.33)`.

## Source correspondence

- Equations `(2.2)–(2.5)`: `jordanBlock`,
  `skewSubdiagBlock`, `skewAntiBlock`, `skewCanonicalPair`, `skewOddBlock`.
- Equations `(4.16)`, `(4.33)`: `antiDiagBlock`, `altSignDiag`,
  `sylvesterP`, `sylvesterR`, `sylvesterS`.

## Source notes

- None in this module.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

/-- Upper Jordan block `J_m(λ)` of size `m × m` with eigenvalue `λ` on the diagonal and `1` on
the superdiagonal, expressed with `TauCeti.superdiagonalShift`. -/
def jordanBlock (m : ℕ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  z • (1 : Matrix (Fin m) (Fin m) ℂ) + TauCeti.superdiagonalShift m

theorem jordanBlock_def (m : ℕ) (z : ℂ) :
    jordanBlock m z = z • (1 : Matrix (Fin m) (Fin m) ℂ) + TauCeti.superdiagonalShift m := by
  rfl

@[simp, grind =]
theorem jordanBlock_apply (m : ℕ) (z : ℂ) (j k : Fin m) :
    jordanBlock m z j k = (if j = k then z else 0) + if (k : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  simp [jordanBlock, Matrix.one_apply, TauCeti.superdiagonalShift_apply]

/-- The `m × m` skew-symmetric tridiagonal block `M_m` with `1/2` on the superdiagonal and `-1/2`
on the subdiagonal. -/
noncomputable def skewSubdiagBlock (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k =>
    if (k : ℕ) = (j : ℕ) + 1 then (1 / 2 : ℂ)
    else if (j : ℕ) = (k : ℕ) + 1 then -(1 / 2 : ℂ)
    else 0

@[simp, grind =]
theorem skewSubdiagBlock_apply (m : ℕ) (j k : Fin m) :
    skewSubdiagBlock m j k =
      if (k : ℕ) = (j : ℕ) + 1 then (1 / 2 : ℂ)
      else if (j : ℕ) = (k : ℕ) + 1 then -(1 / 2 : ℂ)
      else 0 := by
  rfl

/-- The `m × m` symmetric Hankel/anti-bidiagonal block `N_m(λ)` with `i λ` on the main
anti-diagonal `j + k = m - 1` and `i / 2` on the adjacent anti-diagonals `j + k + 2 = m` and
`j + k = m`. -/
noncomputable def skewAntiBlock (m : ℕ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k =>
    (if (j : ℕ) + (k : ℕ) + 1 = m then Complex.I * z else 0) +
      (if (j : ℕ) + (k : ℕ) + 2 = m ∨ (j : ℕ) + (k : ℕ) = m then Complex.I / 2 else 0)

@[simp, grind =]
theorem skewAntiBlock_apply (m : ℕ) (z : ℂ) (j k : Fin m) :
    skewAntiBlock m z j k =
      (if (j : ℕ) + (k : ℕ) + 1 = m then Complex.I * z else 0) +
        (if (j : ℕ) + (k : ℕ) + 2 = m ∨ (j : ℕ) + (k : ℕ) = m then Complex.I / 2 else 0) := by
  rfl

/-- The `2m × 2m` skew-symmetric normal-form block
`K_m(λ) = [[M_m, N_m(λ)], [-N_m(λ), -M_m]]` on `Fin (2 * m)`. -/
noncomputable def skewCanonicalPair (m : ℕ) (z : ℂ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  (Matrix.fromBlocks (skewSubdiagBlock m) (skewAntiBlock m z)
    (-skewAntiBlock m z) (-skewSubdiagBlock m)).submatrix
      (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm

theorem skewCanonicalPair_def (m : ℕ) (z : ℂ) :
    skewCanonicalPair m z =
      (Matrix.fromBlocks (skewSubdiagBlock m) (skewAntiBlock m z)
        (-skewAntiBlock m z) (-skewSubdiagBlock m)).submatrix
          (twoMulFinEquiv m).symm (twoMulFinEquiv m).symm := by
  rfl

@[simp]
theorem skewCanonicalPair_twoMulFinEquiv_apply (m : ℕ) (z : ℂ) (p q : Fin m ⊕ Fin m) :
    skewCanonicalPair m z (twoMulFinEquiv m p) (twoMulFinEquiv m q) =
      Matrix.fromBlocks (skewSubdiagBlock m) (skewAntiBlock m z)
        (-skewAntiBlock m z) (-skewSubdiagBlock m) p q := by
  simp [skewCanonicalPair]

/-- The odd-size `(2m - 1) × (2m - 1)` skew-symmetric nilpotent normal-form block `L_n` (for
`n` odd, typically `n = 2m - 1`; defined uniformly for any `n : ℕ` with `m := (n + 1) / 2`). -/
noncomputable def skewOddBlock (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  let m := (n + 1) / 2
  Matrix.of fun j k =>
    (if (k : ℕ) = (j : ℕ) + 1 then
      (if (j : ℕ) + 1 < m then (1 / 2 : ℂ) else -(1 / 2 : ℂ))
     else if (j : ℕ) = (k : ℕ) + 1 then
      (if (k : ℕ) + 1 < m then -(1 / 2 : ℂ) else (1 / 2 : ℂ))
     else 0) +
    (if (j : ℕ) + (k : ℕ) + 2 = n ∨ (j : ℕ) + (k : ℕ) = n then
      (if (j : ℕ) < (k : ℕ) then Complex.I / 2
       else if (k : ℕ) < (j : ℕ) then -(Complex.I / 2)
       else 0)
     else 0)

@[simp, grind =]
theorem skewOddBlock_apply (n : ℕ) (j k : Fin n) :
    skewOddBlock n j k =
      (if (k : ℕ) = (j : ℕ) + 1 then
        (if (j : ℕ) + 1 < (n + 1) / 2 then (1 / 2 : ℂ) else -(1 / 2 : ℂ))
       else if (j : ℕ) = (k : ℕ) + 1 then
        (if (k : ℕ) + 1 < (n + 1) / 2 then -(1 / 2 : ℂ) else (1 / 2 : ℂ))
       else 0) +
      (if (j : ℕ) + (k : ℕ) + 2 = n ∨ (j : ℕ) + (k : ℕ) = n then
        (if (j : ℕ) < (k : ℕ) then Complex.I / 2
         else if (k : ℕ) < (j : ℕ) then -(Complex.I / 2)
         else 0)
       else 0) := by
  rfl

/-- The `m × m` backward-identity (anti-diagonal identity) matrix `E_m(1)`. -/
def antiDiagBlock (m : ℕ) {R : Type*} [Zero R] [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun j k => if j.rev = k then 1 else 0

@[simp, grind =]
theorem antiDiagBlock_apply (m : ℕ) {R : Type*} [Zero R] [One R] (j k : Fin m) :
    (antiDiagBlock m : Matrix (Fin m) (Fin m) R) j k = if j.rev = k then 1 else 0 := by
  rfl

/-- The alternating sign diagonal matrix `F_α = diag_{k=1..α} (-1)^k` (0-indexed `(-1)^(k+1)`). -/
def altSignDiag (α : ℕ) {R : Type*} [Ring R] : Matrix (Fin α) (Fin α) R :=
  Matrix.diagonal fun k => (-1 : R) ^ ((k : ℕ) + 1)

theorem altSignDiag_def (α : ℕ) {R : Type*} [Ring R] :
    (altSignDiag α : Matrix (Fin α) (Fin α) R) =
      Matrix.diagonal fun (k : Fin α) => (-1 : R) ^ ((k : ℕ) + 1) := by
  rfl

@[simp, grind =]
theorem altSignDiag_apply (α : ℕ) {R : Type*} [Ring R] (j k : Fin α) :
    (altSignDiag α : Matrix (Fin α) (Fin α) R) j k =
      if j = k then (-1 : R) ^ ((j : ℕ) + 1) else 0 := by
  simp [altSignDiag, Matrix.diagonal_apply]

/-- The complex matrix `P_α = (1 / √2) (I_α + i E_α)`. -/
noncomputable def sylvesterP (α : ℕ) : Matrix (Fin α) (Fin α) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • ((1 : Matrix (Fin α) (Fin α) ℂ) +
    Complex.I • (antiDiagBlock α : Matrix (Fin α) (Fin α) ℂ))

theorem sylvesterP_def (α : ℕ) :
    sylvesterP α = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ((1 : Matrix (Fin α) (Fin α) ℂ) +
      Complex.I • (antiDiagBlock α : Matrix (Fin α) (Fin α) ℂ)) := by
  rfl

@[simp]
theorem sylvesterP_apply (α : ℕ) (j k : Fin α) :
    sylvesterP α j k =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if j = k then 1 else 0) + Complex.I * if j.rev = k then 1 else 0) := by
  simp [sylvesterP, Matrix.one_apply]

/-- The diagonal involution `R_α`: `I_m ⊕ F_m` for `α = 2m`, and `I_m ⊕ F_{m-1}` for
`α = 2m - 1`, i.e., `1` on the first `(α + 1) / 2` diagonal entries and `(-1)^(k - ⌈α/2⌉ + 1)`
on the remaining entries. -/
def sylvesterR (α : ℕ) : Matrix (Fin α) (Fin α) ℂ :=
  Matrix.diagonal fun k =>
    if (k : ℕ) < (α + 1) / 2 then (1 : ℂ) else (-1 : ℂ) ^ ((k : ℕ) - (α + 1) / 2 + 1)

theorem sylvesterR_def (α : ℕ) :
    sylvesterR α = Matrix.diagonal fun (k : Fin α) =>
      if (k : ℕ) < (α + 1) / 2 then (1 : ℂ) else (-1 : ℂ) ^ ((k : ℕ) - (α + 1) / 2 + 1) := by
  rfl

@[simp]
theorem sylvesterR_apply (α : ℕ) (j k : Fin α) :
    sylvesterR α j k =
      if j = k then
        if (j : ℕ) < (α + 1) / 2 then (1 : ℂ) else (-1 : ℂ) ^ ((j : ℕ) - (α + 1) / 2 + 1)
      else 0 := by
  simp [sylvesterR, Matrix.diagonal_apply]

/-- The Sylvester/Jordan transition matrix `S_α = R_α * P_α`. -/
noncomputable def sylvesterS (α : ℕ) : Matrix (Fin α) (Fin α) ℂ :=
  sylvesterR α * sylvesterP α

theorem sylvesterS_def (α : ℕ) : sylvesterS α = sylvesterR α * sylvesterP α := by rfl

end Papers.arxiv_2512_14871
