module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne, "Rationally-extended
   radial harmonic oscillator in a position-dependent mass background", arXiv:2512.16510 (v1),
   https://arxiv.org/abs/2512.16510. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16510.PdmOscillator

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Type I, II, and III Rational Extensions of the Pöschl–Teller I Potential

Formalizes Section 3.1 of Christiane Quesne's *Rationally-extended radial harmonic oscillator in a
position-dependent mass background* (`arXiv:2512.16510v1`):

* Classification of one-step Darboux / `X_m` rational extensions into Types I, II, and III
  (`ExtensionType`), virtual-state seed wavefunctions `ptSeedWave`, seed energies `ptSeedEnergy`,
  partner parameters `ptPartnerA` / `ptPartnerB`, Jacobi denominator polynomials `ptDenomPoly`,
  rational extension potentials `ptRationalPotential`, and `X_m`-Jacobi exceptional orthogonal
  polynomials `xmJacobiPoly`.
* Characteristic-zero Jacobi polynomial derivative identity `derivative_jacobiPoly`, exact PT I
  seed eigenvalue equation `schrodingerOp_ptSeedWave`, and Darboux partner potential theorem
  `darbouxPotential_ptSeedWave_eq`.
* Exact Wronskian-to-`X_m` representation `wronskian_ptSeed_ptWave_eq` and extended PT I
  bound-state eigenvalue equations `schrodingerOp_ptExtWave` (`n ≥ 0`) and
  `schrodingerOp_ptExtGroundIII` (`n = -m - 1` for Type III).

## Main declarations

* `Papers.arxiv_2512_16510.ExtensionType`,
  `Papers.arxiv_2512_16510.ptSeedWave`, `Papers.arxiv_2512_16510.ptSeedEnergy`,
  `Papers.arxiv_2512_16510.ptPartnerA`, `Papers.arxiv_2512_16510.ptPartnerB`,
  `Papers.arxiv_2512_16510.ptDenomPoly`, `Papers.arxiv_2512_16510.ptRationalPotential`,
  `Papers.arxiv_2512_16510.ptExtPotential`, `Papers.arxiv_2512_16510.ptExtEigenvalue`,
  `Papers.arxiv_2512_16510.xmJacobiPoly`, `Papers.arxiv_2512_16510.ptExtWave`,
  `Papers.arxiv_2512_16510.ptExtGroundIII`.
* `Papers.arxiv_2512_16510.derivative_jacobiPoly`,
  `Papers.arxiv_2512_16510.schrodingerOp_ptSeedWave`,
  `Papers.arxiv_2512_16510.darbouxPotential_ptSeedWave_eq`,
  `Papers.arxiv_2512_16510.wronskian_ptSeed_ptWave_eq`,
  `Papers.arxiv_2512_16510.schrodingerOp_ptExtWave`,
  `Papers.arxiv_2512_16510.schrodingerOp_ptExtGroundIII`.

## Source correspondence

* `RHO-PDM.tex` (`arXiv:2512.16510v1`, Section 3.1):
  - `\label{eq:varphi}`–`\label{eq:phi-m}` (`ExtensionType`, `ptSeedWave`, `ptSeedEnergy`,
    `schrodingerOp_ptSeedWave`).
  - `\label{eq:U_0-U_1}`–`\label{eq:g}` (`ptPartnerA`, `ptPartnerB`, `ptDenomPoly`,
    `ptRationalPotential`, `ptExtPotential`, `darbouxPotential_ptSeedWave_eq`).
  - Eqs. (3.6)–`\label{eq:Q}` (`ptExtEigenvalue`, `xmJacobiPoly`, `ptExtWave`,
    `ptExtGroundIII`, `wronskian_ptSeed_ptWave_eq`, `schrodingerOp_ptExtWave`,
    `schrodingerOp_ptExtGroundIII`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2512_16510

/-! ### 1. Types I, II, III Rational Extensions of the PT I Potential -/

/-- Classification of one-step Darboux / `X_m` rational extensions into Types I, II, and III. -/
inductive ExtensionType
  | typeI
  | typeII
  | typeIII
  deriving DecidableEq, Repr, Inhabited

/-- PT I virtual-state seed wavefunction `φ_m^{type}(u; A, B)`. -/
def ptSeedWave (tp : ExtensionType) (m : ℕ) (A B u : ℝ) : ℝ :=
  match tp with
  | .typeI => Polynomial.jacobiWave A (1 - B) m u
  | .typeII => Polynomial.jacobiWave (1 - A) B m u
  | .typeIII => Polynomial.jacobiWave (1 - A) (1 - B) m u

/-- Definitional formula for `ptSeedWave`. -/
theorem ptSeedWave_def (tp : ExtensionType) (m : ℕ) (A B u : ℝ) :
    ptSeedWave tp m A B u =
      match tp with
      | .typeI => Polynomial.jacobiWave A (1 - B) m u
      | .typeII => Polynomial.jacobiWave (1 - A) B m u
      | .typeIII => Polynomial.jacobiWave (1 - A) (1 - B) m u := rfl

/-- PT I virtual-state seed energy `e_m^{type}(A, B)`. -/
def ptSeedEnergy (tp : ExtensionType) (m : ℕ) (A B : ℝ) : ℝ :=
  match tp with
  | .typeI => (A - B + 1 + 2 * (m : ℝ)) ^ 2
  | .typeII => (B - A + 1 + 2 * (m : ℝ)) ^ 2
  | .typeIII => (-A - B + 2 + 2 * (m : ℝ)) ^ 2

/-- Definitional formula for `ptSeedEnergy`. -/
theorem ptSeedEnergy_def (tp : ExtensionType) (m : ℕ) (A B : ℝ) :
    ptSeedEnergy tp m A B =
      match tp with
      | .typeI => (A - B + 1 + 2 * (m : ℝ)) ^ 2
      | .typeII => (B - A + 1 + 2 * (m : ℝ)) ^ 2
      | .typeIII => (-A - B + 2 + 2 * (m : ℝ)) ^ 2 := rfl

/-- Partner PT I parameter `A'` for target parameters `(A, B)`. -/
def ptPartnerA (tp : ExtensionType) (A : ℝ) : ℝ :=
  match tp with
  | .typeI => A - 1
  | .typeII => A + 1
  | .typeIII => A + 1

/-- Definitional formula for `ptPartnerA`. -/
theorem ptPartnerA_def (tp : ExtensionType) (A : ℝ) :
    ptPartnerA tp A =
      match tp with
      | .typeI => A - 1
      | .typeII => A + 1
      | .typeIII => A + 1 := rfl

/-- Partner PT I parameter `B'` for target parameters `(A, B)`. -/
def ptPartnerB (tp : ExtensionType) (B : ℝ) : ℝ :=
  match tp with
  | .typeI => B + 1
  | .typeII => B - 1
  | .typeIII => B + 1

/-- Definitional formula for `ptPartnerB`. -/
theorem ptPartnerB_def (tp : ExtensionType) (B : ℝ) :
    ptPartnerB tp B =
      match tp with
      | .typeI => B + 1
      | .typeII => B - 1
      | .typeIII => B + 1 := rfl

/-- Jacobi denominator polynomial `g_m^{(A, B)}(z)` of the rationally-extended PT I potential. -/
def ptDenomPoly (tp : ExtensionType) (m : ℕ) (A B : ℝ) : ℝ[X] :=
  match tp with
  | .typeI => Polynomial.jacobiPoly ℝ (A - 3 / 2) (-B - 1 / 2) m
  | .typeII => Polynomial.jacobiPoly ℝ (-A - 1 / 2) (B - 3 / 2) m
  | .typeIII => Polynomial.jacobiPoly ℝ (-A - 1 / 2) (-B - 1 / 2) m

/-- Definitional formula for `ptDenomPoly`. -/
theorem ptDenomPoly_def (tp : ExtensionType) (m : ℕ) (A B : ℝ) :
    ptDenomPoly tp m A B =
      match tp with
      | .typeI => Polynomial.jacobiPoly ℝ (A - 3 / 2) (-B - 1 / 2) m
      | .typeII => Polynomial.jacobiPoly ℝ (-A - 1 / 2) (B - 3 / 2) m
      | .typeIII => Polynomial.jacobiPoly ℝ (-A - 1 / 2) (-B - 1 / 2) m := rfl

/-- Rational correction term `U_{rat}^{(m)}(u; A, B)` of the extended PT I potential
(Eq. (3.4)). -/
def ptRationalPotential (tp : ExtensionType) (m : ℕ) (A B u : ℝ) : ℝ :=
  let g := ptDenomPoly tp m A B
  let z := Real.cos (2 * u)
  8 * (z * (g.derivative.eval z / g.eval z) -
    (1 - z ^ 2) * (g.derivative.derivative.eval z / g.eval z -
      (g.derivative.eval z / g.eval z) ^ 2))

/-- Definitional formula for `ptRationalPotential`. -/
theorem ptRationalPotential_def (tp : ExtensionType) (m : ℕ) (A B u : ℝ) :
    ptRationalPotential tp m A B u =
      let g := ptDenomPoly tp m A B
      let z := Real.cos (2 * u)
      8 * (z * (g.derivative.eval z / g.eval z) -
        (1 - z ^ 2) * (g.derivative.derivative.eval z / g.eval z -
          (g.derivative.eval z / g.eval z) ^ 2)) := rfl

/-- Rationally-extended PT I potential
`U_{ext}^{(m)}(u; A, B) = U(u; A, B) + U_{rat}^{(m)}(u; A, B)`. -/
def ptExtPotential (tp : ExtensionType) (m : ℕ) (A B u : ℝ) : ℝ :=
  poschlTellerIPotential A B u + ptRationalPotential tp m A B u

/-- Definitional formula for `ptExtPotential`. -/
theorem ptExtPotential_def (tp : ExtensionType) (m : ℕ) (A B u : ℝ) :
    ptExtPotential tp m A B u =
      poschlTellerIPotential A B u + ptRationalPotential tp m A B u := rfl

/-- Spectrum `ε_n^{(ext)}(A, B)` of the rationally-extended PT I potential:
`(A + B + 2 n)^2` for Types I and II (`n ≥ 0`), and `(A + B + 2 n + 2)^2` for Type III
(`n ∈ {-m - 1, 0, 1, 2, ...}`) (Eqs. (3.6)–(3.7)). -/
def ptExtEigenvalue (tp : ExtensionType) (A B : ℝ) (n : ℤ) : ℝ :=
  match tp with
  | .typeI | .typeII => (A + B + 2 * (n : ℝ)) ^ 2
  | .typeIII => (A + B + 2 * (n : ℝ) + 2) ^ 2

/-- Definitional formula for `ptExtEigenvalue`. -/
theorem ptExtEigenvalue_def (tp : ExtensionType) (A B : ℝ) (n : ℤ) :
    ptExtEigenvalue tp A B n =
      match tp with
      | .typeI | .typeII => (A + B + 2 * (n : ℝ)) ^ 2
      | .typeIII => (A + B + 2 * (n : ℝ) + 2) ^ 2 := rfl

/-- `X_m`-Jacobi exceptional orthogonal polynomial `Q_n^{(m)}(z; A, B)` for Types I, II, and III
(Eqs. (3.9)–`\label{eq:Q}`). -/
def xmJacobiPoly (tp : ExtensionType) (m n : ℕ) (A B : ℝ) : ℝ[X] :=
  match tp with
  | .typeI =>
      C (B + 1 / 2) * ptDenomPoly .typeI m A B *
          Polynomial.jacobiPoly ℝ (A - 3 / 2) (B + 1 / 2) n +
        C (1 / 2 : ℝ) * (1 + X) *
          (C ((n : ℝ) + A + B) * ptDenomPoly .typeI m A B *
              (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A - 1 / 2) (B + 3 / 2) (n - 1)) -
            C ((m : ℝ) + A - B - 1) *
              (if m = 0 then 0 else ptDenomPoly .typeI (m - 1) (A + 1) (B - 1)) *
              Polynomial.jacobiPoly ℝ (A - 3 / 2) (B + 1 / 2) n)
  | .typeII =>
      C (-(A + 1 / 2)) * ptDenomPoly .typeII m A B *
          Polynomial.jacobiPoly ℝ (A + 1 / 2) (B - 3 / 2) n +
        C (1 / 2 : ℝ) * (1 - X) *
          (C ((n : ℝ) + A + B) * ptDenomPoly .typeII m A B *
              (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A + 3 / 2) (B - 1 / 2) (n - 1)) -
            C ((m : ℝ) - A + B - 1) *
              (if m = 0 then 0 else ptDenomPoly .typeII (m - 1) (A - 1) (B + 1)) *
              Polynomial.jacobiPoly ℝ (A + 1 / 2) (B - 3 / 2) n)
  | .typeIII =>
      (C (B - A) - C (A + B + 1) * X) * ptDenomPoly .typeIII m A B *
          Polynomial.jacobiPoly ℝ (A + 1 / 2) (B + 1 / 2) n +
        C (1 / 2 : ℝ) * (1 - X ^ 2) *
          (C ((n : ℝ) + A + B + 2) * ptDenomPoly .typeIII m A B *
              (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A + 3 / 2) (B + 3 / 2) (n - 1)) -
            C ((m : ℝ) - A - B) *
              (if m = 0 then 0 else ptDenomPoly .typeIII (m - 1) (A - 1) (B - 1)) *
              Polynomial.jacobiPoly ℝ (A + 1 / 2) (B + 1 / 2) n)

/-- Definitional formula for `xmJacobiPoly`. -/
theorem xmJacobiPoly_def (tp : ExtensionType) (m n : ℕ) (A B : ℝ) :
    xmJacobiPoly tp m n A B =
      match tp with
      | .typeI =>
          C (B + 1 / 2) * ptDenomPoly .typeI m A B *
              Polynomial.jacobiPoly ℝ (A - 3 / 2) (B + 1 / 2) n +
            C (1 / 2 : ℝ) * (1 + X) *
              (C ((n : ℝ) + A + B) * ptDenomPoly .typeI m A B *
                  (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A - 1 / 2) (B + 3 / 2) (n - 1)) -
                C ((m : ℝ) + A - B - 1) *
                  (if m = 0 then 0 else ptDenomPoly .typeI (m - 1) (A + 1) (B - 1)) *
                  Polynomial.jacobiPoly ℝ (A - 3 / 2) (B + 1 / 2) n)
      | .typeII =>
          C (-(A + 1 / 2)) * ptDenomPoly .typeII m A B *
              Polynomial.jacobiPoly ℝ (A + 1 / 2) (B - 3 / 2) n +
            C (1 / 2 : ℝ) * (1 - X) *
              (C ((n : ℝ) + A + B) * ptDenomPoly .typeII m A B *
                  (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A + 3 / 2) (B - 1 / 2) (n - 1)) -
                C ((m : ℝ) - A + B - 1) *
                  (if m = 0 then 0 else ptDenomPoly .typeII (m - 1) (A - 1) (B + 1)) *
                  Polynomial.jacobiPoly ℝ (A + 1 / 2) (B - 3 / 2) n)
      | .typeIII =>
          (C (B - A) - C (A + B + 1) * X) * ptDenomPoly .typeIII m A B *
              Polynomial.jacobiPoly ℝ (A + 1 / 2) (B + 1 / 2) n +
            C (1 / 2 : ℝ) * (1 - X ^ 2) *
              (C ((n : ℝ) + A + B + 2) * ptDenomPoly .typeIII m A B *
                  (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A + 3 / 2) (B + 3 / 2) (n - 1)) -
                C ((m : ℝ) - A - B) *
                  (if m = 0 then 0 else ptDenomPoly .typeIII (m - 1) (A - 1) (B - 1)) *
                  Polynomial.jacobiPoly ℝ (A + 1 / 2) (B + 1 / 2) n) := rfl

/-- Extended PT I bound-state wavefunction (`n ≥ 0`)
`φ_n^{ext}(u; A, B) = (φ_0(u; A, B) / g_m^{(A, B)}(cos 2u)) Q_n^{(m)}(cos 2u; A, B)`. -/
def ptExtWave (tp : ExtensionType) (m n : ℕ) (A B u : ℝ) : ℝ :=
  Polynomial.jacobiGround A B u / (ptDenomPoly tp m A B).eval (Real.cos (2 * u)) *
    (xmJacobiPoly tp m n A B).eval (Real.cos (2 * u))

/-- Definitional formula for `ptExtWave`. -/
theorem ptExtWave_def (tp : ExtensionType) (m n : ℕ) (A B u : ℝ) :
    ptExtWave tp m n A B u =
      Polynomial.jacobiGround A B u / (ptDenomPoly tp m A B).eval (Real.cos (2 * u)) *
        (xmJacobiPoly tp m n A B).eval (Real.cos (2 * u)) := rfl

/-- Extra below-spectrum bound-state wavefunction (`n = -m - 1`, `Q_{-m-1}^{(m)} = 1`) for Type III
extended PT I potentials (`φ_{-m-1}^{ext}(u; A, B) = φ_0(u; A, B) / g_m^{(A, B)}(cos 2u)`). -/
def ptExtGroundIII (m : ℕ) (A B u : ℝ) : ℝ :=
  Polynomial.jacobiGround A B u / (ptDenomPoly .typeIII m A B).eval (Real.cos (2 * u))

/-- Definitional formula for `ptExtGroundIII`. -/
theorem ptExtGroundIII_def (m : ℕ) (A B u : ℝ) :
    ptExtGroundIII m A B u =
      Polynomial.jacobiGround A B u / (ptDenomPoly .typeIII m A B).eval (Real.cos (2 * u)) := rfl

/-- Wronskian prefactor `-2` (Types I and II) or `-1` (Type III). -/
def ptWronskianFactor (tp : ExtensionType) : ℝ :=
  match tp with
  | .typeI | .typeII => -2
  | .typeIII => -1

/-- Definitional formula for `ptWronskianFactor`. -/
theorem ptWronskianFactor_def (tp : ExtensionType) :
    ptWronskianFactor tp =
      match tp with
      | .typeI | .typeII => -2
      | .typeIII => -1 := rfl

/-! ### 2. Jacobi Derivative Ladder, Darboux Partner Potential, and Wronskian Formula -/

/-- **Derivative formula for classical Jacobi polynomials** over any characteristic-zero field:
`d/dX P_n^{(α, β)}(X) = ((n + α + β + 1) / 2) P_{n-1}^{(α + 1, β + 1)}(X)` for `n ≥ 1`. -/
theorem derivative_jacobiPoly (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    (Polynomial.jacobiPoly K α β n).derivative =
      if n = 0 then 0
      else C (((n : K) + α + β + 1) / 2) * Polynomial.jacobiPoly K (α + 1) (β + 1) (n - 1) := by
  cases n with
  | zero => simp [Polynomial.jacobiPoly_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let u : K[X] := C (2 : K)⁻¹ * (X - 1)
    let v : K[X] := C (2 : K)⁻¹ * (X + 1)
    have hu : u.derivative = C (2 : K)⁻¹ := by
      simp [u, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one]
    have hv : v.derivative = C (2 : K)⁻¹ := by
      simp [v, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one]
    have hP : Polynomial.jacobiPoly K α β (k + 1) =
        ∑ j ∈ Finset.range (k + 2),
          C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
            Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
            (u ^ (k + 1 - j) * v ^ j) := by
      rw [Polynomial.jacobiPoly_def]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp [u, v]; ring
    let T1 : ℕ → K[X] := fun j ↦
      if j < k + 1 then
        C (((β + ((k + 1 : ℕ) : K)) / 2) *
          (Ring.choose (α + 1 + (k : K)) j * Ring.choose (β + (k : K)) (k - j))) *
          (u ^ (k - j) * v ^ j)
      else 0
    let T2 : ℕ → K[X] := fun j ↦
      if 0 < j then
        C (((α + ((k + 1 : ℕ) : K)) / 2) *
          (Ring.choose (α + (k : K)) (j - 1) * Ring.choose (β + 1 + (k : K)) (k + 1 - j))) *
          (u ^ (k + 1 - j) * v ^ (j - 1))
      else 0
    have hterm : ∀ j ∈ Finset.range (k + 2),
        (C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
            Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
            (u ^ (k + 1 - j) * v ^ j)).derivative =
          T1 j + T2 j := by
      intro j hj
      have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_pow, hu, hv]
      have h1 : C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
            Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
          (C ((k + 1 - j : ℕ) : K) * u ^ (k + 1 - j - 1) * C 2⁻¹ * v ^ j) = T1 j := by
        by_cases hlt : j < k + 1
        · simp only [T1, hlt, ↓reduceIte]
          have hsub : k + 1 - j - 1 = k - j := by omega
          have hsub_pos : 1 ≤ k + 1 - j := by omega
          have hch := Ring.choose_smul_choose (β + ((k + 1 : ℕ) : K)) hsub_pos
          simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at hch
          have hβsub : β + ((k + 1 : ℕ) : K) - 1 = β + (k : K) := by push_cast; ring
          have hαeq : α + ((k + 1 : ℕ) : K) = α + 1 + (k : K) := by push_cast; ring
          rw [hsub, hβsub] at hch
          rw [hsub, hαeq]
          have hassoc : C (Ring.choose (α + 1 + (k : K)) j *
                Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
              (C ((k + 1 - j : ℕ) : K) * u ^ (k - j) * C 2⁻¹ * v ^ j) =
            C (Ring.choose (α + 1 + (k : K)) j *
                Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j) *
                ((k + 1 - j : ℕ) : K) * 2⁻¹) * (u ^ (k - j) * v ^ j) := by
            simp only [map_mul]; ring
          rw [hassoc]
          congr 2
          calc Ring.choose (α + 1 + (k : K)) j *
                Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j) *
                ((k + 1 - j : ℕ) : K) * 2⁻¹
              = Ring.choose (α + 1 + (k : K)) j *
                  (((k + 1 - j : ℕ) : K) * Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
                  2⁻¹ := by ring
            _ = Ring.choose (α + 1 + (k : K)) j *
                  (Ring.choose (β + (k : K)) (k - j) * (β + ((k + 1 : ℕ) : K))) * 2⁻¹ := by
                rw [hch]; ring
            _ = _ := by ring
        · have heq : j = k + 1 := by omega
          subst heq; simp [T1]
      have h2 : C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
            Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
          (u ^ (k + 1 - j) * (C (j : K) * v ^ (j - 1) * C 2⁻¹)) = T2 j := by
        by_cases h0 : 0 < j
        · simp only [T2, h0, ↓reduceIte]
          have hch := Ring.choose_smul_choose (α + ((k + 1 : ℕ) : K)) h0
          simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at hch
          have hαsub : α + ((k + 1 : ℕ) : K) - 1 = α + (k : K) := by push_cast; ring
          have hβeq : β + ((k + 1 : ℕ) : K) = β + 1 + (k : K) := by push_cast; ring
          simp only [Nat.succ_eq_add_one, zero_add] at hch
          rw [hαsub] at hch
          rw [hβeq]
          have hassoc : C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
                Ring.choose (β + 1 + (k : K)) (k + 1 - j)) *
              (u ^ (k + 1 - j) * (C (j : K) * v ^ (j - 1) * C 2⁻¹)) =
            C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
                Ring.choose (β + 1 + (k : K)) (k + 1 - j) *
                ((j : K) * 2⁻¹)) * (u ^ (k + 1 - j) * v ^ (j - 1)) := by
            simp only [map_mul]; ring
          rw [hassoc]
          congr 2
          calc Ring.choose (α + ((k + 1 : ℕ) : K)) j *
                Ring.choose (β + 1 + (k : K)) (k + 1 - j) * ((j : K) * 2⁻¹)
              = ((j : K) * Ring.choose (α + ((k + 1 : ℕ) : K)) j) *
                  Ring.choose (β + 1 + (k : K)) (k + 1 - j) * 2⁻¹ := by ring
            _ = (Ring.choose (α + (k : K)) (j - 1) * (α + ((k + 1 : ℕ) : K))) *
                  Ring.choose (β + 1 + (k : K)) (k + 1 - j) * 2⁻¹ := by rw [hch]; ring
            _ = _ := by ring
        · have heq : j = 0 := by omega
          subst heq; simp [T2]
      calc C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
              Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
            (C ((k + 1 - j : ℕ) : K) * u ^ (k + 1 - j - 1) * C 2⁻¹ * v ^ j +
              u ^ (k + 1 - j) * (C (j : K) * v ^ (j - 1) * C 2⁻¹))
          = C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
                Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
              (C ((k + 1 - j : ℕ) : K) * u ^ (k + 1 - j - 1) * C 2⁻¹ * v ^ j) +
            C (Ring.choose (α + ((k + 1 : ℕ) : K)) j *
                Ring.choose (β + ((k + 1 : ℕ) : K)) (k + 1 - j)) *
              (u ^ (k + 1 - j) * (C (j : K) * v ^ (j - 1) * C 2⁻¹)) := by ring
        _ = T1 j + T2 j := by rw [h1, h2]
    have hsum1 : ∑ j ∈ Finset.range (k + 2), T1 j =
        ∑ j ∈ Finset.range (k + 1),
          C (((β + (j : K) + 1) / 2) *
            (Ring.choose (α + 1 + (k : K)) j * Ring.choose (β + 1 + (k : K)) (k - j))) *
            (u ^ (k - j) * v ^ j) := by
      rw [Finset.sum_range_succ]
      simp only [T1, lt_self_iff_false, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < k + 1 := Finset.mem_range.mp hj
      simp only [hlt, ↓reduceIte]
      congr 2
      have hid : (β + ((k + 1 : ℕ) : K)) * Ring.choose (β + (k : K)) (k - j) =
          (β + (j : K) + 1) * Ring.choose (β + 1 + (k : K)) (k - j) := by
        by_cases hkj : k - j = 0
        · rw [hkj]; simp
          have hj_eq : j = k := by omega
          subst hj_eq; ring
        · have hkj_pos : 1 ≤ k - j := by omega
          have hpas := Ring.choose_succ_succ (β + (k : K)) (k - j - 1)
          have hidx : k - j - 1 + 1 = k - j := by omega
          have harg : β + (k : K) + 1 = β + 1 + (k : K) := by ring
          rw [hidx, harg] at hpas
          have hch := Ring.choose_smul_choose (β + 1 + (k : K)) hkj_pos
          simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at hch
          have harg2 : β + 1 + (k : K) - 1 = β + (k : K) := by ring
          rw [harg2] at hch
          have hcast1 : (((k - j : ℕ) : K)) = (k : K) - (j : K) := Nat.cast_sub (by omega)
          have hcast2 : β + ((k + 1 : ℕ) : K) = β + 1 + (k : K) := by push_cast; ring
          rw [hcast1] at hch
          rw [hcast2]
          linear_combination -((β + 1 + (k : K)) * hpas) + hch
      calc ((β + ((k + 1 : ℕ) : K)) / 2) *
              (Ring.choose (α + 1 + (k : K)) j * Ring.choose (β + (k : K)) (k - j))
          = Ring.choose (α + 1 + (k : K)) j *
              ((β + ((k + 1 : ℕ) : K)) * Ring.choose (β + (k : K)) (k - j)) / 2 := by ring
        _ = Ring.choose (α + 1 + (k : K)) j *
              ((β + (j : K) + 1) * Ring.choose (β + 1 + (k : K)) (k - j)) / 2 := by rw [hid]
        _ = _ := by ring
    have hsum2 : ∑ j ∈ Finset.range (k + 2), T2 j =
        ∑ j ∈ Finset.range (k + 1),
          C (((α + (k : K) + 1 - (j : K)) / 2) *
            (Ring.choose (α + 1 + (k : K)) j * Ring.choose (β + 1 + (k : K)) (k - j))) *
            (u ^ (k - j) * v ^ j) := by
      rw [Finset.sum_range_succ']
      simp only [T2, lt_self_iff_false, ↓reduceIte, add_zero, Nat.succ_pos',
        Nat.add_sub_cancel, Nat.reduceSubDiff]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < k + 1 := Finset.mem_range.mp hj
      congr 2
      have hid : (α + ((k + 1 : ℕ) : K)) * Ring.choose (α + (k : K)) j =
          (α + (k : K) + 1 - (j : K)) * Ring.choose (α + 1 + (k : K)) j := by
        by_cases hj0 : j = 0
        · subst hj0; simp; ring
        · have hj_pos : 1 ≤ j := by omega
          have hpas := Ring.choose_succ_succ (α + (k : K)) (j - 1)
          have hidx : j - 1 + 1 = j := by omega
          have harg : α + (k : K) + 1 = α + 1 + (k : K) := by ring
          rw [hidx, harg] at hpas
          have hch := Ring.choose_smul_choose (α + 1 + (k : K)) hj_pos
          simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at hch
          have harg2 : α + 1 + (k : K) - 1 = α + (k : K) := by ring
          rw [harg2] at hch
          have hcast2 : α + ((k + 1 : ℕ) : K) = α + 1 + (k : K) := by push_cast; ring
          rw [hcast2]
          linear_combination -((α + 1 + (k : K)) * hpas) + hch
      calc ((α + ((k + 1 : ℕ) : K)) / 2) *
              (Ring.choose (α + (k : K)) j * Ring.choose (β + 1 + (k : K)) (k - j))
          = ((α + ((k + 1 : ℕ) : K)) * Ring.choose (α + (k : K)) j) *
              Ring.choose (β + 1 + (k : K)) (k - j) / 2 := by ring
        _ = ((α + (k : K) + 1 - (j : K)) * Ring.choose (α + 1 + (k : K)) j) *
              Ring.choose (β + 1 + (k : K)) (k - j) / 2 := by rw [hid]
        _ = _ := by ring
    rw [hP, Polynomial.derivative_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      hsum1, hsum2, ← Finset.sum_add_distrib, Polynomial.jacobiPoly_def, Finset.mul_sum]
    have hαk : α + 1 + (k : K) = α + ((k + 1 : ℕ) : K) := by push_cast; ring
    have hβk : β + 1 + (k : K) = β + ((k + 1 : ℕ) : K) := by push_cast; ring
    simp only [hαk, hβk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc C (((β + (j : K) + 1) / 2) *
            (Ring.choose (α + ((k + 1 : ℕ) : K)) j * Ring.choose (β + ((k + 1 : ℕ) : K)) (k - j))) *
          (u ^ (k - j) * v ^ j) +
        C (((α + (k : K) + 1 - (j : K)) / 2) *
            (Ring.choose (α + ((k + 1 : ℕ) : K)) j * Ring.choose (β + ((k + 1 : ℕ) : K)) (k - j))) *
          (u ^ (k - j) * v ^ j)
        = C ((((β + (j : K) + 1) / 2) + ((α + (k : K) + 1 - (j : K)) / 2)) *
            (Ring.choose (α + ((k + 1 : ℕ) : K)) j * Ring.choose (β + ((k + 1 : ℕ) : K)) (k - j))) *
          (u ^ (k - j) * v ^ j) := by simp only [map_add, map_mul]; ring
      _ = C (((((k + 1 : ℕ) : K) + α + β + 1) / 2) *
            (Ring.choose (α + ((k + 1 : ℕ) : K)) j * Ring.choose (β + ((k + 1 : ℕ) : K)) (k - j))) *
          (u ^ (k - j) * v ^ j) := by
          congr 2; push_cast; ring
      _ = _ := by simp only [map_mul, mul_assoc]; rfl

private lemma sin_pos_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.sin u :=
  Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])

private lemma cos_pos_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos u :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩

private lemma poly_eval_contDiff (P : ℝ[X]) : ContDiff ℝ ⊤ (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma deriv_deriv_log_sin {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    deriv (deriv (fun t ↦ Real.log |Real.sin t|)) u = -(1 / Real.sin u ^ 2) := by
  have hs := sin_pos_Ioo hu
  rw [ODE.deriv_deriv_log_abs Real.contDiff_sin.contDiffAt hs.ne', Real.deriv_sin]
  have hd2 : deriv Real.cos u = -Real.sin u := (Real.hasDerivAt_cos u).deriv
  rw [hd2]
  have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  field_simp [hs.ne']; linear_combination -hsc

private lemma deriv_deriv_log_cos {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    deriv (deriv (fun t ↦ Real.log |Real.cos t|)) u = -(1 / Real.cos u ^ 2) := by
  have hc := cos_pos_Ioo hu
  have hdc : deriv Real.cos = fun t ↦ -Real.sin t := funext fun t ↦ Real.deriv_cos
  have hd2 : deriv (deriv Real.cos) u = -Real.cos u := by
    rw [hdc]
    exact (Real.hasDerivAt_sin u).neg.deriv
  rw [ODE.deriv_deriv_log_abs Real.contDiff_cos.contDiffAt hc.ne', Real.deriv_cos, hd2]
  have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  field_simp [hc.ne']; linear_combination -hsc

private lemma deriv_deriv_log_poly_cos2 (P : ℝ[X]) (u : ℝ) (hP : P.eval (Real.cos (2 * u)) ≠ 0) :
    deriv (deriv (fun t ↦ Real.log |P.eval (Real.cos (2 * t))|)) u =
      -4 * (Real.cos (2 * u) * (P.derivative.eval (Real.cos (2 * u)) /
          P.eval (Real.cos (2 * u))) -
        (1 - Real.cos (2 * u) ^ 2) *
          (P.derivative.derivative.eval (Real.cos (2 * u)) / P.eval (Real.cos (2 * u)) -
            (P.derivative.eval (Real.cos (2 * u)) / P.eval (Real.cos (2 * u))) ^ 2)) := by
  let f : ℝ → ℝ := fun t ↦ P.eval (Real.cos (2 * t))
  have hcos2_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (2 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hf_cd : ContDiffAt ℝ 2 f u :=
    ((poly_eval_contDiff P).contDiffAt.comp u hcos2_cd.contDiffAt).of_le le_top
  have hd1 : deriv f u = -2 * Real.sin (2 * u) * P.derivative.eval (Real.cos (2 * u)) := by
    have hd := (P.hasDerivAt (Real.cos (2 * u))).comp u
      ((Real.hasDerivAt_cos (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2))
    exact hd.deriv.trans (by ring)
  have hd1_fn : deriv f =
      fun t ↦ -2 * Real.sin (2 * t) * P.derivative.eval (Real.cos (2 * t)) := by
    ext t
    have hd := (P.hasDerivAt (Real.cos (2 * t))).comp t
      ((Real.hasDerivAt_cos (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2))
    exact hd.deriv.trans (by ring)
  have hd2 : deriv (deriv f) u =
      -4 * Real.cos (2 * u) * P.derivative.eval (Real.cos (2 * u)) +
        4 * (1 - Real.cos (2 * u) ^ 2) * P.derivative.derivative.eval (Real.cos (2 * u)) := by
    rw [hd1_fn]
    have hsin2 : HasDerivAt (fun t : ℝ ↦ -2 * Real.sin (2 * t)) (-4 * Real.cos (2 * u)) u := by
      have hd := ((Real.hasDerivAt_sin (2 * u)).comp u
        (by simpa using (hasDerivAt_id u).const_mul 2)).const_mul (-2)
      exact hd.congr_deriv (by ring)
    have hP2 : HasDerivAt (fun t : ℝ ↦ P.derivative.eval (Real.cos (2 * t)))
        (-2 * Real.sin (2 * u) * P.derivative.derivative.eval (Real.cos (2 * u))) u := by
      have hd := (P.derivative.hasDerivAt (Real.cos (2 * u))).comp u
        ((Real.hasDerivAt_cos (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2))
      exact hd.congr_deriv (by ring)
    rw [(hsin2.fun_mul hP2).deriv]
    have hsc : Real.sin (2 * u) ^ 2 + Real.cos (2 * u) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * u)
    linear_combination 4 * P.derivative.derivative.eval (Real.cos (2 * u)) * hsc
  change deriv (deriv (fun t ↦ Real.log |f t|)) u = _
  rw [ODE.deriv_deriv_log_abs hf_cd hP, hd1, hd2]
  dsimp only [f]
  have hsc : Real.sin (2 * u) ^ 2 + Real.cos (2 * u) ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * u)
  have hsin2_sq : Real.sin (2 * u) ^ 2 = 1 - Real.cos (2 * u) ^ 2 := by linear_combination hsc
  field_simp [hP]
  rw [hsin2_sq]; ring

/-- Exact Schrödinger eigenvalue equation for the PT I virtual-state seed wavefunctions
`ptSeedWave tp m A B` on `(0, π/2)`. -/
theorem schrodingerOp_ptSeedWave (tp : ExtensionType) (m : ℕ) (A B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    ODE.schrodingerOp (poschlTellerIPotential A B) (ptSeedWave tp m A B) u =
      ptSeedEnergy tp m A B * ptSeedWave tp m A B u := by
  have hpot : poschlTellerIPotential A B = fun t ↦ Polynomial.jacobiPotential A B t + (A + B) ^ 2 :=
    funext (poschlTellerIPotential_eq_jacobiPotential_add A B)
  rw [hpot, ODE.schrodingerOp_def, add_mul, ← add_assoc, ← ODE.schrodingerOp_def]
  cases tp with
  | typeI =>
    have hsw : ptSeedWave .typeI m A B = Polynomial.jacobiSeedWaveI A B m :=
      funext fun t ↦ by
        simp only [ptSeedWave_def, Polynomial.jacobiSeedWaveI_def, Polynomial.jacobiWave_def,
          Polynomial.jacobiGround_def, Polynomial.jacobiSeedPolyI_def]
        rw [show (1 - B - 1 / 2 : ℝ) = 1 / 2 - B by ring]
    rw [hsw, ptSeedEnergy_def, Polynomial.schrodingerOp_jacobiSeedWaveI A B m hu,
      Polynomial.jacobiSeedEnergyI_def]
    ring
  | typeII =>
    have hsw : ptSeedWave .typeII m A B = Polynomial.jacobiSeedWaveII A B m :=
      funext fun t ↦ by
        simp only [ptSeedWave_def, Polynomial.jacobiSeedWaveII_def, Polynomial.jacobiWave_def,
          Polynomial.jacobiGround_def, Polynomial.jacobiSeedPolyII_def]
        rw [show (1 - A - 1 / 2 : ℝ) = 1 / 2 - A by ring]
    rw [hsw, ptSeedEnergy_def, Polynomial.schrodingerOp_jacobiSeedWaveII A B m hu,
      Polynomial.jacobiSeedEnergyII_def]
    ring
  | typeIII =>
    have hflip : ODE.schrodingerOp (Polynomial.jacobiPotential A B)
        (Polynomial.jacobiWave (1 - A) (1 - B) m) u =
        (Polynomial.jacobiEnergy (1 - A) (1 - B) m +
          ((1 - A + (1 - B)) ^ 2 - (A + B) ^ 2)) *
          Polynomial.jacobiWave (1 - A) (1 - B) m u := by
      rw [ODE.schrodingerOp_def,
        show Polynomial.jacobiPotential A B u = Polynomial.jacobiPotential (1 - A) (1 - B) u +
          ((1 - A + (1 - B)) ^ 2 - (A + B) ^ 2) by
            rw [Polynomial.jacobiPotential_def, Polynomial.jacobiPotential_def]; ring,
        add_mul, ← add_assoc, ← ODE.schrodingerOp_def,
        Polynomial.schrodingerOp_jacobiWave (1 - A) (1 - B) m hu]
      ring
    have hsw : ptSeedWave .typeIII m A B = Polynomial.jacobiWave (1 - A) (1 - B) m :=
      funext fun t ↦ by simp [ptSeedWave_def]
    rw [hsw, ptSeedEnergy_def, hflip, Polynomial.jacobiEnergy_def]
    ring

/-- **Darboux partner potential theorem for PT I extensions** (`\label{eq:U_0-U_1}`–`\label{eq:g}`):
for Types I, II, and III,
`U(u; A', B') - 2 (log |φ_m^{type}(u; A', B')|)'' = U_{ext}^{(m)}(u; A, B)`. -/
theorem darbouxPotential_ptSeedWave_eq (tp : ExtensionType) (m : ℕ) (A B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2))
    (hg : (ptDenomPoly tp m A B).eval (Real.cos (2 * u)) ≠ 0) :
    ODE.darbouxPotential (poschlTellerIPotential (ptPartnerA tp A) (ptPartnerB tp B))
        (ptSeedWave tp m (ptPartnerA tp A) (ptPartnerB tp B)) u =
      ptExtPotential tp m A B u := by
  have hs := sin_pos_Ioo hu
  have hc := cos_pos_Ioo hu
  have hlog_jacobi : ∀ (a b : ℝ),
      (Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) m).eval (Real.cos (2 * u)) ≠ 0 →
      deriv (deriv (fun t ↦ Real.log |Polynomial.jacobiWave a b m t|)) u =
        -(a / Real.sin u ^ 2) - b / Real.cos u ^ 2 +
          deriv (deriv (fun t ↦
            Real.log |(Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) m).eval
              (Real.cos (2 * t))|)) u := by
    intro a b hP
    let P := Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) m
    have hsin_cd : ContDiffAt ℝ 2 (fun t ↦ Real.sin t ^ a) u :=
      Real.contDiff_sin.contDiffAt.rpow_const_of_ne hs.ne'
    have hcos_cd : ContDiffAt ℝ 2 (fun t ↦ Real.cos t ^ b) u :=
      Real.contDiff_cos.contDiffAt.rpow_const_of_ne hc.ne'
    have hP_cd : ContDiffAt ℝ 2 (fun t ↦ P.eval (Real.cos (2 * t))) u :=
      ((poly_eval_contDiff P).contDiffAt.comp u
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt).of_le le_top
    have hsin_ne : Real.sin u ^ a ≠ 0 := (Real.rpow_pos_of_pos hs a).ne'
    have hcos_ne : Real.cos u ^ b ≠ 0 := (Real.rpow_pos_of_pos hc b).ne'
    have hlog_sin_pow : (fun t ↦ Real.log |Real.sin t ^ a|) =ᶠ[𝓝 u]
        fun t ↦ a * Real.log |Real.sin t| := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
      have hst := sin_pos_Ioo ht
      rw [abs_of_pos (Real.rpow_pos_of_pos hst a), abs_of_pos hst, Real.log_rpow hst]
    have hlog_cos_pow : (fun t ↦ Real.log |Real.cos t ^ b|) =ᶠ[𝓝 u]
        fun t ↦ b * Real.log |Real.cos t| := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
      have hct := cos_pos_Ioo ht
      rw [abs_of_pos (Real.rpow_pos_of_pos hct b), abs_of_pos hct, Real.log_rpow hct]
    have hd_sin_pow : deriv (deriv (fun t ↦ Real.log |Real.sin t ^ a|)) u =
        -(a / Real.sin u ^ 2) := by
      rw [hlog_sin_pow.deriv.deriv_eq]
      have hd1 : deriv (fun t ↦ a * Real.log |Real.sin t|) =
          fun t ↦ a * deriv (fun s ↦ Real.log |Real.sin s|) t := by
        ext t; exact deriv_const_mul_field a
      rw [hd1, deriv_const_mul_field, deriv_deriv_log_sin hu]; ring
    have hd_cos_pow : deriv (deriv (fun t ↦ Real.log |Real.cos t ^ b|)) u =
        -(b / Real.cos u ^ 2) := by
      rw [hlog_cos_pow.deriv.deriv_eq]
      have hd1 : deriv (fun t ↦ b * Real.log |Real.cos t|) =
          fun t ↦ b * deriv (fun s ↦ Real.log |Real.cos s|) t := by
        ext t; exact deriv_const_mul_field b
      rw [hd1, deriv_const_mul_field, deriv_deriv_log_cos hu]; ring
    have hwave_fn : Polynomial.jacobiWave a b m =
        fun t ↦ (Real.sin t ^ a * Real.cos t ^ b) * P.eval (Real.cos (2 * t)) := by
      ext t; simp [Polynomial.jacobiWave_def, Polynomial.jacobiGround_def, P]
    rw [hwave_fn, ODE.deriv_deriv_log_abs_mul (hsin_cd.mul hcos_cd) hP_cd
        (mul_ne_zero hsin_ne hcos_ne) hP,
      ODE.deriv_deriv_log_abs_mul hsin_cd hcos_cd hsin_ne hcos_ne, hd_sin_pow, hd_cos_pow]
    ring
  rw [ODE.darbouxPotential_def, ptExtPotential_def, ptRationalPotential_def]
  cases tp with
  | typeI =>
    have hP : ptDenomPoly .typeI m A B =
        Polynomial.jacobiPoly ℝ (ptPartnerA .typeI A - 1 / 2)
          (1 - ptPartnerB .typeI B - 1 / 2) m := by
      rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
    simp only [ptSeedWave_def]
    rw [hlog_jacobi _ _ (hP ▸ hg), ← hP,
      deriv_deriv_log_poly_cos2 _ u hg, poschlTellerIPotential_def, poschlTellerIPotential_def,
      ptPartnerA_def, ptPartnerB_def]
    field_simp [hs.ne', hc.ne']; ring
  | typeII =>
    have hP : ptDenomPoly .typeII m A B =
        Polynomial.jacobiPoly ℝ (1 - ptPartnerA .typeII A - 1 / 2)
          (ptPartnerB .typeII B - 1 / 2) m := by
      rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
    simp only [ptSeedWave_def]
    rw [hlog_jacobi _ _ (hP ▸ hg), ← hP,
      deriv_deriv_log_poly_cos2 _ u hg, poschlTellerIPotential_def, poschlTellerIPotential_def,
      ptPartnerA_def, ptPartnerB_def]
    field_simp [hs.ne', hc.ne']; ring
  | typeIII =>
    have hP : ptDenomPoly .typeIII m A B =
        Polynomial.jacobiPoly ℝ (1 - ptPartnerA .typeIII A - 1 / 2)
          (1 - ptPartnerB .typeIII B - 1 / 2) m := by
      rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
    simp only [ptSeedWave_def]
    rw [hlog_jacobi _ _ (hP ▸ hg), ← hP,
      deriv_deriv_log_poly_cos2 _ u hg, poschlTellerIPotential_def, poschlTellerIPotential_def,
      ptPartnerA_def, ptPartnerB_def]
    field_simp [hs.ne', hc.ne']; ring

private lemma deriv_jacobiWave_eval (a b : ℝ) (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    deriv (Polynomial.jacobiWave a b n) u =
      (a * (Real.cos u / Real.sin u) - b * (Real.sin u / Real.cos u)) *
          Polynomial.jacobiWave a b n u +
        Real.sin u ^ a * Real.cos u ^ b *
          (-4 * Real.sin u * Real.cos u *
            (Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) n).derivative.eval
              (Real.cos (2 * u))) := by
  have hs := sin_pos_Ioo hu
  have hc := cos_pos_Ioo hu
  have h1 := ((Real.hasDerivAt_sin u).rpow_const (p := a) (Or.inl hs.ne')).fun_mul
    ((Real.hasDerivAt_cos u).rpow_const (p := b) (Or.inl hc.ne'))
  have h2 : HasDerivAt
      (fun t ↦ (Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) n).eval (Real.cos (2 * t)))
      (-2 * Real.sin (2 * u) *
        (Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) n).derivative.eval
          (Real.cos (2 * u))) u := by
    have hd := ((Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) n).hasDerivAt
      (Real.cos (2 * u))).comp u
      ((Real.hasDerivAt_cos (2 * u)).comp u (by simpa using (hasDerivAt_id u).const_mul 2))
    exact hd.congr_deriv (by ring)
  have hfn : Polynomial.jacobiWave a b n =
      fun t ↦ (Real.sin t ^ a * Real.cos t ^ b) *
        (Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) n).eval (Real.cos (2 * t)) := by
    ext t; simp [Polynomial.jacobiWave_def, Polynomial.jacobiGround_def]
  rw [hfn, (h1.fun_mul h2).deriv]
  dsimp only
  rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_sub hc, Real.rpow_one, Real.sin_two_mul]
  field_simp [hs.ne', hc.ne']; ring

/-- **Exact Wronskian representation of extended PT I wavefunctions** (`\label{eq:phi-ext}`–
`\label{eq:Q}`): for `u ∈ (0, π/2)` and `g_m^{(A, B)}(cos 2u) ≠ 0`,
`W(φ_m^{type}(u; A', B'), φ_n(u; A', B') | u) / φ_m^{type}(u; A', B')` equals `-2 φ_n^{ext}` for
Types I and II and `-φ_n^{ext}` for Type III. -/
theorem wronskian_ptSeed_ptWave_eq (tp : ExtensionType) (m n : ℕ) (A B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2))
    (hg : (ptDenomPoly tp m A B).eval (Real.cos (2 * u)) ≠ 0) :
    ODE.darbouxTransform (ptSeedWave tp m (ptPartnerA tp A) (ptPartnerB tp B))
        (Polynomial.jacobiWave (ptPartnerA tp A) (ptPartnerB tp B) n) u =
      ptWronskianFactor tp * ptExtWave tp m n A B u := by
  have hs := sin_pos_Ioo hu
  have hc := cos_pos_Ioo hu
  have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hcos2 : Real.cos (2 * u) = Real.cos u ^ 2 - Real.sin u ^ 2 := by
    rw [Real.cos_two_mul]; linear_combination hsc
  have hsin_ne : Real.sin u ≠ 0 := hs.ne'
  have hcos_ne : Real.cos u ≠ 0 := hc.ne'
  cases tp with
  | typeI =>
    have hseed_fn : ptSeedWave .typeI m (ptPartnerA .typeI A) (ptPartnerB .typeI B) =
        Polynomial.jacobiWave (ptPartnerA .typeI A) (1 - ptPartnerB .typeI B) m :=
      funext (ptSeedWave_def _ _ _ _)
    have hseed_ne : ptSeedWave .typeI m (ptPartnerA .typeI A) (ptPartnerB .typeI B) u ≠ 0 := by
      rw [hseed_fn, Polynomial.jacobiWave_def, Polynomial.jacobiGround_def,
        ptPartnerA_def, ptPartnerB_def]
      have hpoly_eq : Polynomial.jacobiPoly ℝ (A - 1 - 1 / 2) (1 - (B + 1) - 1 / 2) m =
          ptDenomPoly .typeI m A B := by
        rw [ptDenomPoly_def]
        exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
      rw [hpoly_eq]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne'
        (Real.rpow_pos_of_pos hc _).ne') hg
    rw [ODE.darbouxTransform_eq_sub hseed_ne, hseed_fn,
      deriv_jacobiWave_eval _ _ _ hu, deriv_jacobiWave_eval _ _ _ hu]
    have hpoly_g : Polynomial.jacobiPoly ℝ (ptPartnerA .typeI A - 1 / 2)
        (1 - ptPartnerB .typeI B - 1 / 2) m = ptDenomPoly .typeI m A B := by
      rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
    have hpoly_g_prev : (ptDenomPoly .typeI m A B).derivative =
        C (((m : ℝ) + A - B - 1) / 2) *
          (if m = 0 then 0 else ptDenomPoly .typeI (m - 1) (A + 1) (B - 1)) := by
      rw [ptDenomPoly_def, derivative_jacobiPoly]
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ptDenomPoly_def]
        congr 2 <;> push_cast <;> ring
    have hpoly_p : Polynomial.jacobiPoly ℝ (ptPartnerA .typeI A - 1 / 2)
        (ptPartnerB .typeI B - 1 / 2) n =
        Polynomial.jacobiPoly ℝ (A - 3 / 2) (B + 1 / 2) n := by
      rw [ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · n) (by ring) (by ring)
    have hpoly_p_deriv : (Polynomial.jacobiPoly ℝ (A - 3 / 2) (B + 1 / 2) n).derivative =
        C (((n : ℝ) + A + B) / 2) *
          (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A - 1 / 2) (B + 3 / 2) (n - 1)) := by
      rw [derivative_jacobiPoly]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        congr 2 <;> push_cast <;> ring
    have hsin_rel : Real.sin u ^ (ptPartnerA .typeI A) =
        Real.sin u ^ A * (Real.sin u)⁻¹ := by
      rw [ptPartnerA_def, Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]
    have hcos_rel : Real.cos u ^ (ptPartnerB .typeI B) =
        Real.cos u ^ B * Real.cos u := by
      rw [ptPartnerB_def, Real.rpow_add_one hcos_ne]
    rw [ptExtWave_def, ptWronskianFactor_def,
      Polynomial.jacobiWave_def, Polynomial.jacobiGround_def, Polynomial.jacobiWave_def,
      Polynomial.jacobiGround_def, Polynomial.jacobiGround_def, xmJacobiPoly_def,
      hpoly_g, hpoly_g_prev, hpoly_p, hpoly_p_deriv]
    dsimp only
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_X]
    rw [hsin_rel, hcos_rel, hcos2, ptPartnerA_def, ptPartnerB_def]
    dsimp only
    have hpow_ne1 : Real.sin u ^ A * (Real.sin u)⁻¹ ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos hs A).ne' (inv_ne_zero hsin_ne)
    have hpow_ne2 : Real.cos u ^ (1 - (B + 1)) ≠ 0 :=
      (Real.rpow_pos_of_pos hc _).ne'
    rw [hcos2] at hg
    set pmVal := (ptDenomPoly .typeI m A B).eval (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pmPrevVal := (if m = 0 then 0 else ptDenomPoly .typeI (m - 1) (A + 1) (B - 1)).eval
      (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pnVal := (jacobiPoly ℝ (A - 3 / 2) (B + 1 / 2) n).eval (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pnPrevVal := (if n = 0 then 0 else jacobiPoly ℝ (A - 1 / 2) (B + 3 / 2) (n - 1)).eval
      (Real.cos u ^ 2 - Real.sin u ^ 2)
    field_simp [hsin_ne, hcos_ne, hg, hpow_ne1, hpow_ne2]
    linear_combination
      (2 * Real.sin u ^ 2 *
        (pmPrevVal * pnVal * (A - B + ↑m - 1) - pmVal * pnPrevVal * (A + B + ↑n))) * hsc
  | typeII =>
    have hseed_fn : ptSeedWave .typeII m (ptPartnerA .typeII A) (ptPartnerB .typeII B) =
        Polynomial.jacobiWave (1 - ptPartnerA .typeII A) (ptPartnerB .typeII B) m :=
      funext (ptSeedWave_def _ _ _ _)
    have hseed_ne : ptSeedWave .typeII m (ptPartnerA .typeII A) (ptPartnerB .typeII B) u ≠ 0 := by
      rw [hseed_fn, Polynomial.jacobiWave_def, Polynomial.jacobiGround_def,
        ptPartnerA_def, ptPartnerB_def]
      have hpoly_eq : Polynomial.jacobiPoly ℝ (1 - (A + 1) - 1 / 2) (B - 1 - 1 / 2) m =
          ptDenomPoly .typeII m A B := by
        rw [ptDenomPoly_def]
        exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
      rw [hpoly_eq]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne'
        (Real.rpow_pos_of_pos hc _).ne') hg
    rw [ODE.darbouxTransform_eq_sub hseed_ne, hseed_fn,
      deriv_jacobiWave_eval _ _ _ hu, deriv_jacobiWave_eval _ _ _ hu]
    have hpoly_g : Polynomial.jacobiPoly ℝ (1 - ptPartnerA .typeII A - 1 / 2)
        (ptPartnerB .typeII B - 1 / 2) m = ptDenomPoly .typeII m A B := by
      rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
    have hpoly_g_prev : (ptDenomPoly .typeII m A B).derivative =
        C (((m : ℝ) - A + B - 1) / 2) *
          (if m = 0 then 0 else ptDenomPoly .typeII (m - 1) (A - 1) (B + 1)) := by
      rw [ptDenomPoly_def, derivative_jacobiPoly]
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ptDenomPoly_def]
        congr 2 <;> push_cast <;> ring
    have hpoly_p : Polynomial.jacobiPoly ℝ (ptPartnerA .typeII A - 1 / 2)
        (ptPartnerB .typeII B - 1 / 2) n =
        Polynomial.jacobiPoly ℝ (A + 1 / 2) (B - 3 / 2) n := by
      rw [ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · n) (by ring) (by ring)
    have hpoly_p_deriv : (Polynomial.jacobiPoly ℝ (A + 1 / 2) (B - 3 / 2) n).derivative =
        C (((n : ℝ) + A + B) / 2) *
          (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A + 3 / 2) (B - 1 / 2) (n - 1)) := by
      rw [derivative_jacobiPoly]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        congr 2 <;> push_cast <;> ring
    have hsin_rel : Real.sin u ^ (ptPartnerA .typeII A) =
        Real.sin u ^ A * Real.sin u := by
      rw [ptPartnerA_def, Real.rpow_add_one hsin_ne]
    have hcos_rel : Real.cos u ^ (ptPartnerB .typeII B) =
        Real.cos u ^ B * (Real.cos u)⁻¹ := by
      rw [ptPartnerB_def, Real.rpow_sub hc, Real.rpow_one, div_eq_mul_inv]
    rw [ptExtWave_def, ptWronskianFactor_def,
      Polynomial.jacobiWave_def, Polynomial.jacobiGround_def, Polynomial.jacobiWave_def,
      Polynomial.jacobiGround_def, Polynomial.jacobiGround_def, xmJacobiPoly_def,
      hpoly_g, hpoly_g_prev, hpoly_p, hpoly_p_deriv]
    dsimp only
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_X]
    rw [hsin_rel, hcos_rel, hcos2, ptPartnerA_def]
    dsimp only
    have hpow_ne1 : Real.sin u ^ (1 - (A + 1)) ≠ 0 :=
      (Real.rpow_pos_of_pos hs _).ne'
    have hpow_ne2 : Real.cos u ^ (ptPartnerB .typeII B) ≠ 0 :=
      (Real.rpow_pos_of_pos hc _).ne'
    rw [hcos_rel] at hpow_ne2
    rw [hcos2] at hg
    set pmVal := (ptDenomPoly .typeII m A B).eval (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pmPrevVal := (if m = 0 then 0 else ptDenomPoly .typeII (m - 1) (A - 1) (B + 1)).eval
      (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pnVal := (jacobiPoly ℝ (A + 1 / 2) (B - 3 / 2) n).eval (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pnPrevVal := (if n = 0 then 0 else jacobiPoly ℝ (A + 3 / 2) (B - 1 / 2) (n - 1)).eval
      (Real.cos u ^ 2 - Real.sin u ^ 2)
    field_simp [hsin_ne, hcos_ne, hg, hpow_ne1, hpow_ne2]
    linear_combination
      (-2 * Real.cos u ^ 2 *
        (pmVal * pnPrevVal * (A + B + ↑n) - pmPrevVal * pnVal * (-A + B + ↑m - 1))) * hsc
  | typeIII =>
    have hseed_fn : ptSeedWave .typeIII m (ptPartnerA .typeIII A) (ptPartnerB .typeIII B) =
        Polynomial.jacobiWave (1 - ptPartnerA .typeIII A) (1 - ptPartnerB .typeIII B) m :=
      funext (ptSeedWave_def _ _ _ _)
    have hseed_ne :
        ptSeedWave .typeIII m (ptPartnerA .typeIII A) (ptPartnerB .typeIII B) u ≠ 0 := by
      rw [hseed_fn, Polynomial.jacobiWave_def, Polynomial.jacobiGround_def,
        ptPartnerA_def, ptPartnerB_def]
      have hpoly_eq : Polynomial.jacobiPoly ℝ (1 - (A + 1) - 1 / 2) (1 - (B + 1) - 1 / 2) m =
          ptDenomPoly .typeIII m A B := by
        rw [ptDenomPoly_def]
        exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
      rw [hpoly_eq]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne'
        (Real.rpow_pos_of_pos hc _).ne') hg
    rw [ODE.darbouxTransform_eq_sub hseed_ne, hseed_fn,
      deriv_jacobiWave_eval _ _ _ hu, deriv_jacobiWave_eval _ _ _ hu]
    have hpoly_g : Polynomial.jacobiPoly ℝ (1 - ptPartnerA .typeIII A - 1 / 2)
        (1 - ptPartnerB .typeIII B - 1 / 2) m = ptDenomPoly .typeIII m A B := by
      rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
    have hpoly_g_prev : (ptDenomPoly .typeIII m A B).derivative =
        C (((m : ℝ) - A - B) / 2) *
          (if m = 0 then 0 else ptDenomPoly .typeIII (m - 1) (A - 1) (B - 1)) := by
      rw [ptDenomPoly_def, derivative_jacobiPoly]
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ptDenomPoly_def]
        congr 2 <;> push_cast <;> ring
    have hpoly_p : Polynomial.jacobiPoly ℝ (ptPartnerA .typeIII A - 1 / 2)
        (ptPartnerB .typeIII B - 1 / 2) n =
        Polynomial.jacobiPoly ℝ (A + 1 / 2) (B + 1 / 2) n := by
      rw [ptPartnerA_def, ptPartnerB_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · n) (by ring) (by ring)
    have hpoly_p_deriv : (Polynomial.jacobiPoly ℝ (A + 1 / 2) (B + 1 / 2) n).derivative =
        C (((n : ℝ) + A + B + 2) / 2) *
          (if n = 0 then 0 else Polynomial.jacobiPoly ℝ (A + 3 / 2) (B + 3 / 2) (n - 1)) := by
      rw [derivative_jacobiPoly]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        congr 2 <;> push_cast <;> ring
    have hsin_rel : Real.sin u ^ (ptPartnerA .typeIII A) =
        Real.sin u ^ A * Real.sin u := by
      rw [ptPartnerA_def, Real.rpow_add_one hsin_ne]
    have hcos_rel : Real.cos u ^ (ptPartnerB .typeIII B) =
        Real.cos u ^ B * Real.cos u := by
      rw [ptPartnerB_def, Real.rpow_add_one hcos_ne]
    rw [ptExtWave_def, ptWronskianFactor_def,
      Polynomial.jacobiWave_def, Polynomial.jacobiGround_def, Polynomial.jacobiWave_def,
      Polynomial.jacobiGround_def, Polynomial.jacobiGround_def, xmJacobiPoly_def,
      hpoly_g, hpoly_g_prev, hpoly_p, hpoly_p_deriv]
    dsimp only
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hsin_rel, hcos_rel, hcos2, Real.rpow_sub hs, Real.rpow_sub hc,
      Real.rpow_one, Real.rpow_one, ptPartnerA_def, ptPartnerB_def]
    dsimp only
    have hpow_ne1 : Real.sin u ^ A ≠ 0 := (Real.rpow_pos_of_pos hs A).ne'
    have hpow_ne2 : Real.cos u ^ B ≠ 0 := (Real.rpow_pos_of_pos hc B).ne'
    rw [hcos2] at hg
    set pmVal := (ptDenomPoly .typeIII m A B).eval (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pmPrevVal := (if m = 0 then 0 else ptDenomPoly .typeIII (m - 1) (A - 1) (B - 1)).eval
      (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pnVal := (jacobiPoly ℝ (A + 1 / 2) (B + 1 / 2) n).eval (Real.cos u ^ 2 - Real.sin u ^ 2)
    set pnPrevVal := (if n = 0 then 0 else jacobiPoly ℝ (A + 3 / 2) (B + 3 / 2) (n - 1)).eval
      (Real.cos u ^ 2 - Real.sin u ^ 2)
    field_simp [hsin_ne, hcos_ne, hg, hpow_ne1, hpow_ne2]
    linear_combination
      ((pmVal * pnPrevVal * (A + B + ↑n + 2) - pmPrevVal * pnVal * (-A - B + ↑m)) *
          (-(Real.sin u ^ 2 + Real.cos u ^ 2 + 1)) +
        pmVal * pnVal * (2 * (A - B))) * hsc

private lemma contDiffAt_poly_eval_pt (p : ℝ[X]) (x : ℝ) :
    ContDiffAt ℝ 2 (fun t ↦ p.eval t) x := by
  have heq : (fun t ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i := by
    ext t; exact Polynomial.eval_eq_sum_range t
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)

private lemma contDiffAt_ptSeedWave (tp : ExtensionType) (m : ℕ) (A B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    ContDiffAt ℝ 2 (ptSeedWave tp m A B) u := by
  have hs := sin_pos_Ioo hu
  have hc := cos_pos_Ioo hu
  have hjac : ∀ a b : ℝ, ContDiffAt ℝ 2 (Polynomial.jacobiWave a b m) u := fun a b ↦ by
    have hfn : Polynomial.jacobiWave a b m = fun t ↦
        (Real.sin t ^ a * Real.cos t ^ b) *
          (Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) m).eval (Real.cos (2 * t)) := by
      ext t; simp [Polynomial.jacobiWave_def, Polynomial.jacobiGround_def]
    rw [hfn]
    exact ((Real.contDiff_sin.contDiffAt.rpow_const_of_ne hs.ne').mul
      (Real.contDiff_cos.contDiffAt.rpow_const_of_ne hc.ne')).mul
      ((contDiffAt_poly_eval_pt _ _).comp u
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt)
  cases tp <;> exact hjac _ _

private lemma contDiffAt_jacobiWave_pt (a b : ℝ) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    ContDiffAt ℝ 2 (Polynomial.jacobiWave a b n) u := by
  have hs := sin_pos_Ioo hu
  have hc := cos_pos_Ioo hu
  have hfn : Polynomial.jacobiWave a b n = fun t ↦
      (Real.sin t ^ a * Real.cos t ^ b) *
        (Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) n).eval (Real.cos (2 * t)) := by
    ext t; simp [Polynomial.jacobiWave_def, Polynomial.jacobiGround_def]
  rw [hfn]
  exact ((Real.contDiff_sin.contDiffAt.rpow_const_of_ne hs.ne').mul
    (Real.contDiff_cos.contDiffAt.rpow_const_of_ne hc.ne')).mul
    ((contDiffAt_poly_eval_pt _ _).comp u
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt)

/-- **Exact Schrödinger eigenvalue equation for extended PT I bound states** (`n ≥ 0`,
Eqs. (3.6)–`\label{eq:phi-ext}`). -/
theorem schrodingerOp_ptExtWave (tp : ExtensionType) (m n : ℕ) (A B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2))
    (hg : (ptDenomPoly tp m A B).eval (Real.cos (2 * u)) ≠ 0) :
    ODE.schrodingerOp (ptExtPotential tp m A B) (ptExtWave tp m n A B) u =
      ptExtEigenvalue tp A B n * ptExtWave tp m n A B u := by
  have hs := sin_pos_Ioo hu
  have hc := cos_pos_Ioo hu
  let A' := ptPartnerA tp A
  let B' := ptPartnerB tp B
  have hseed_ne : ptSeedWave tp m A' B' u ≠ 0 := by
    cases tp with
    | typeI =>
      rw [ptSeedWave_def]; dsimp only
      rw [Polynomial.jacobiWave_def, Polynomial.jacobiGround_def]
      have hP : Polynomial.jacobiPoly ℝ (ptPartnerA .typeI A - 1 / 2)
          (1 - ptPartnerB .typeI B - 1 / 2) m = ptDenomPoly .typeI m A B := by
        rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
        exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
      rw [hP]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne'
        (Real.rpow_pos_of_pos hc _).ne') hg
    | typeII =>
      rw [ptSeedWave_def]; dsimp only
      rw [Polynomial.jacobiWave_def, Polynomial.jacobiGround_def]
      have hP : Polynomial.jacobiPoly ℝ (1 - ptPartnerA .typeII A - 1 / 2)
          (ptPartnerB .typeII B - 1 / 2) m = ptDenomPoly .typeII m A B := by
        rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
        exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
      rw [hP]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne'
        (Real.rpow_pos_of_pos hc _).ne') hg
    | typeIII =>
      rw [ptSeedWave_def]; dsimp only
      rw [Polynomial.jacobiWave_def, Polynomial.jacobiGround_def]
      have hP : Polynomial.jacobiPoly ℝ (1 - ptPartnerA .typeIII A - 1 / 2)
          (1 - ptPartnerB .typeIII B - 1 / 2) m = ptDenomPoly .typeIII m A B := by
        rw [ptDenomPoly_def, ptPartnerA_def, ptPartnerB_def]
        exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
      rw [hP]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne'
        (Real.rpow_pos_of_pos hc _).ne') hg
  have h2 : ∀ᶠ t in 𝓝 u,
      ODE.schrodingerOp (poschlTellerIPotential A' B') (Polynomial.jacobiWave A' B' n) t =
        (A' + B' + 2 * (n : ℝ)) ^ 2 * Polynomial.jacobiWave A' B' n t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ ht ↦ by
      have hpot : poschlTellerIPotential A' B' =
          fun s ↦ Polynomial.jacobiPotential A' B' s + (A' + B') ^ 2 :=
        funext (poschlTellerIPotential_eq_jacobiPotential_add A' B')
      rw [hpot, ODE.schrodingerOp_def, add_mul, ← add_assoc, ← ODE.schrodingerOp_def,
        Polynomial.schrodingerOp_jacobiWave A' B' n ht, Polynomial.jacobiEnergy_def]
      ring
  have hd := ODE.schrodingerOp_darbouxTransform
    (contDiffAt_ptSeedWave tp m A' B' hu) (contDiffAt_jacobiWave_pt A' B' n hu) hseed_ne
    (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ ht ↦ schrodingerOp_ptSeedWave tp m A' B' ht)
    h2
  have hg_ev : ∀ᶠ t in 𝓝 u, (ptDenomPoly tp m A B).eval (Real.cos (2 * t)) ≠ 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (ptDenomPoly tp m A B).eval (Real.cos (2 * t))) u :=
      ContinuousAt.comp (g := fun z ↦ (ptDenomPoly tp m A B).eval z)
        (f := fun t : ℝ ↦ Real.cos (2 * t))
        (contDiffAt_poly_eval_pt _ _).continuousAt
        (Real.continuous_cos.comp (by fun_prop)).continuousAt
    exact hcont.eventually_ne hg
  have htr_ev : ODE.darbouxTransform (ptSeedWave tp m A' B') (Polynomial.jacobiWave A' B' n) =ᶠ[𝓝 u]
      fun t ↦ ptWronskianFactor tp * ptExtWave tp m n A B t := by
    filter_upwards [isOpen_Ioo.mem_nhds hu, hg_ev] with t ht hgt
    exact wronskian_ptSeed_ptWave_eq tp m n A B ht hgt
  dsimp only [A', B'] at hd htr_ev
  rw [ODE.schrodingerOp_congr (darbouxPotential_ptSeedWave_eq tp m A B hu hg) htr_ev,
    ODE.schrodingerOp_smul, htr_ev.self_of_nhds] at hd
  dsimp only at hd
  have hfac : ptWronskianFactor tp ≠ 0 := by
    rw [ptWronskianFactor_def]; cases tp <;> norm_num
  have heig : (ptPartnerA tp A + ptPartnerB tp B + 2 * (n : ℝ)) ^ 2 = ptExtEigenvalue tp A B n := by
    cases tp <;> rw [ptPartnerA_def, ptPartnerB_def, ptExtEigenvalue_def] <;> push_cast <;> ring
  rw [heig, mul_left_comm] at hd
  exact mul_left_cancel₀ hfac hd

/-- **Extra below-spectrum bound state (`n = -m - 1`) for Type III PT I extensions**
(Eq. (3.7) & line 593):
`(-d^2/du^2 + U_{ext}^{(m)}) φ_{-m-1}^{ext} = (A + B - 2m)^2 φ_{-m-1}^{ext}`. -/
theorem schrodingerOp_ptExtGroundIII (m : ℕ) (A B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2))
    (hg : (ptDenomPoly .typeIII m A B).eval (Real.cos (2 * u)) ≠ 0) :
    ODE.schrodingerOp (ptExtPotential .typeIII m A B) (ptExtGroundIII m A B) u =
      ptExtEigenvalue .typeIII A B (-(m : ℤ) - 1) * ptExtGroundIII m A B u := by
  have hs := sin_pos_Ioo hu
  have hc := cos_pos_Ioo hu
  let φ₀ := ptSeedWave .typeIII m (ptPartnerA .typeIII A) (ptPartnerB .typeIII B)
  have hφ₀_cd : ContDiffAt ℝ 2 φ₀ u := contDiffAt_ptSeedWave .typeIII m _ _ hu
  have hφ₀_eq : ∀ t ∈ Set.Ioo 0 (Real.pi / 2), φ₀ t = (ptExtGroundIII m A B t)⁻¹ := fun t ht ↦ by
    have hst := sin_pos_Ioo ht
    have hct := cos_pos_Ioo ht
    dsimp [φ₀]
    rw [ptSeedWave_def]; dsimp only
    rw [ptExtGroundIII_def, Polynomial.jacobiWave_def,
      Polynomial.jacobiGround_def, Polynomial.jacobiGround_def, ptPartnerA_def, ptPartnerB_def]
    dsimp only
    have hP : Polynomial.jacobiPoly ℝ (1 - (A + 1) - 1 / 2) (1 - (B + 1) - 1 / 2) m =
        ptDenomPoly .typeIII m A B := by
      rw [ptDenomPoly_def]
      exact congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) (by ring)
    rw [hP, Real.rpow_sub hst, Real.rpow_sub hct, Real.rpow_add hst, Real.rpow_add hct,
      Real.rpow_one, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hst A).ne',
      (Real.rpow_pos_of_pos hct B).ne', hst.ne', hct.ne']
  have hφ₀_ne : φ₀ u ≠ 0 := by
    rw [hφ₀_eq u hu, ptExtGroundIII_def, Polynomial.jacobiGround_def]
    exact inv_ne_zero (div_ne_zero
      (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne' (Real.rpow_pos_of_pos hc _).ne') hg)
  have hinv_ev : ptExtGroundIII m A B =ᶠ[𝓝 u] fun t ↦ (φ₀ t)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    rw [hφ₀_eq t ht, inv_inv]
  have hd1_ev : deriv (fun t ↦ (φ₀ t)⁻¹) =ᶠ[𝓝 u] fun t ↦ -(deriv φ₀ t / φ₀ t ^ 2) := by
    filter_upwards [eventually_diff_two_ext hφ₀_cd,
      hφ₀_cd.continuousAt.eventually_ne hφ₀_ne] with t hdt hnt
    exact ((hasDerivAt_inv hnt).comp t hdt.hasDerivAt).deriv.trans (by ring)
  have hd2 : deriv (deriv (fun t ↦ (φ₀ t)⁻¹)) u =
      (-deriv (deriv φ₀) u * φ₀ u ^ 2 + 2 * φ₀ u * deriv φ₀ u ^ 2) / φ₀ u ^ 4 := by
    have h1 := ((hasDerivAt_deriv_of_two_ext hφ₀_cd).fun_div
      ((hasDerivAt_of_two_ext hφ₀_cd).pow 2) (pow_ne_zero 2 hφ₀_ne)).neg
    rw [hd1_ev.deriv_eq]
    refine h1.deriv.trans ?_
    simp only [Pi.pow_apply]
    field_simp [hφ₀_ne]; ring
  rw [ODE.schrodingerOp_congr (darbouxPotential_ptSeedWave_eq .typeIII m A B hu hg).symm hinv_ev,
    ODE.schrodingerOp_def, hd2,
    ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs hφ₀_cd hφ₀_ne]
  have heig₀ := schrodingerOp_ptSeedWave .typeIII m (ptPartnerA .typeIII A)
    (ptPartnerB .typeIII B) hu
  rw [ODE.schrodingerOp_def] at heig₀
  have hd2_φ₀ : deriv (deriv φ₀) u =
      (poschlTellerIPotential (ptPartnerA .typeIII A) (ptPartnerB .typeIII B) u -
        ptSeedEnergy .typeIII m (ptPartnerA .typeIII A) (ptPartnerB .typeIII B)) * φ₀ u := by
    dsimp [φ₀] at *; linarith
  rw [hd2_φ₀, hinv_ev.self_of_nhds, ptSeedEnergy_def, ptPartnerA_def, ptPartnerB_def,
    ptExtEigenvalue_def]
  push_cast
  field_simp [hφ₀_ne]; ring
where
  hasDerivAt_of_two_ext {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
      HasDerivAt f (deriv f x) x := (hf.differentiableAt (by norm_num)).hasDerivAt
  hasDerivAt_deriv_of_two_ext {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
      HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  eventually_diff_two_ext {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
      ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)

end Papers.arxiv_2512_16510
