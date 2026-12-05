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

public import Papers.arxiv_2503_00645.SILOObjective
public import PaperLib.Analysis.ODE.LaxPair
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Simple Harmonic Oscillator Lax Pairs and Four-Parameter Reduced Ansatz

Formalization of the simple harmonic oscillator (SHO), standard and two-parameter SHO Lax pair
families, and the four-parameter reduced linear ansatz from Sections 1–2 of Adriazola, Zhu,
Kevrekidis, and Aceves (`arXiv:2503.00645v1`), carried out under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **SHO Hamiltonian and standard Lax pair (`eq:SHO`, `eq:SHOLaxPair`)**: `shoHamiltonian`,
   `IsSHOSolution`, conservation laws, `(shoStandardL, shoStandardP)`, energy identities, and
   trigonometric witnesses.
2. **Two-parameter SHO families (`eq:FirstSHOLax`, `eq:SecondSHOLax`)**: `(shoFirstL, shoFirstP)`
   and `(shoSecondL, shoSecondP)` (with the `b * ω / 2` erratum repair and velocity `p / m`).
3. **Four-parameter reduced ansatz (`eq:SmallSHOEq`, `eq:SmallSHOTrace`)**: `shoFourParamL`,
   `shoFourParamP`, Cramer equivalence, parameter elimination
   `shoFourParam_linear_forces_zeta_zero`, and orthogonal trace simplification
   `trace_shoFourParamL_sq_of_orthogonal`.

## Source correspondence

- `main.tex`, Section 1 (lines 94–108) and Section 2
  (lines 142–228).

## Formalization Notes

- In `eq:SecondSHOLax`, the `(1,0)` entry of `P₂` is printed as `2ω/b` rather than `bω/2` (for
  unit mass `m = 1`; for general mass `m ≠ 0`, `L₂` takes velocity `p / m` as argument).
- In `eq:SmallSHOTrace`, the cross-term `qp` carries a factor of `2` inside `2(...)`.
-/

public section

namespace Papers.arxiv_2503_00645

open scoped Matrix

/-! ### Simple Harmonic Oscillator Hamiltonian and Standard Lax Pair -/

/-- Hamiltonian `H(q, p) = (p^2 / m + m * ω^2 * q^2) / 2` of the simple harmonic oscillator
with mass `m` and angular frequency `ω` (`eq:SHO`). -/
noncomputable def shoHamiltonian (m ω q p : ℝ) : ℝ :=
  (p ^ 2 / m + m * ω ^ 2 * q ^ 2) / 2

/-- Function-level definitional equation for `shoHamiltonian`. -/
theorem shoHamiltonian_def :
    shoHamiltonian = fun m ω q p ↦ (p ^ 2 / m + m * ω ^ 2 * q ^ 2) / 2 := by
  rfl

/-- Pointwise expansion of `shoHamiltonian`. -/
@[simp, grind =]
theorem shoHamiltonian_apply (m ω q p : ℝ) :
    shoHamiltonian m ω q p = (p ^ 2 / m + m * ω ^ 2 * q ^ 2) / 2 := by
  rfl

/-- Hamilton's equations `q'(t) = p(t) / m` and `p'(t) = -m * ω^2 * q(t)` at time `t`
for the simple harmonic oscillator (`eq:SHO`). -/
def IsSHOSolution (m ω : ℝ) (q p : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt q (p t / m) t ∧ HasDerivAt p (-m * ω ^ 2 * q t) t

/-- Function-level definitional equation for `IsSHOSolution`. -/
theorem isSHOSolution_def :
    IsSHOSolution = fun m ω q p t ↦
      HasDerivAt q (p t / m) t ∧ HasDerivAt p (-m * ω ^ 2 * q t) t := by
  rfl

/-- Equivalence expanding `IsSHOSolution` into derivative assertions. -/
@[simp, grind =]
theorem isSHOSolution_iff {m ω : ℝ} {q p : ℝ → ℝ} {t : ℝ} :
    IsSHOSolution m ω q p t ↔
      HasDerivAt q (p t / m) t ∧ HasDerivAt p (-m * ω ^ 2 * q t) t :=
  Iff.rfl

/-- The SHO Hamiltonian has zero time derivative along any solution when `m ≠ 0`. -/
theorem hasDerivAt_shoHamiltonian {m ω : ℝ} (hm : m ≠ 0) {q p : ℝ → ℝ} {t : ℝ}
    (hsol : IsSHOSolution m ω q p t) :
    HasDerivAt (fun s ↦ shoHamiltonian m ω (q s) (p s)) 0 t := by
  rcases hsol with ⟨hq, hp⟩
  have hp2 : HasDerivAt (fun s ↦ p s ^ 2 / m)
      ((2 * p t ^ 1 * (-m * ω ^ 2 * q t)) / m) t :=
    (hp.pow 2).div_const m
  have hq2 : HasDerivAt (fun s ↦ m * ω ^ 2 * q s ^ 2)
      (m * ω ^ 2 * (2 * q t ^ 1 * (p t / m))) t :=
    (hq.pow 2).const_mul (m * ω ^ 2)
  refine ((hp2.add hq2).div_const 2).congr_deriv ?_
  field_simp [hm]
  ring

/-- Conservation of the SHO Hamiltonian along a convex time interval. -/
theorem shoHamiltonian_eq_of_isSHOSolutionOn {m ω : ℝ} (hm : m ≠ 0) {q p : ℝ → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hsol : ∀ t ∈ s, IsSHOSolution m ω q p t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    shoHamiltonian m ω (q t₁) (p t₁) = shoHamiltonian m ω (q t₂) (p t₂) := by
  have hfd : ∀ t ∈ s, HasFDerivWithinAt (fun r ↦ shoHamiltonian m ω (q r) (p r))
      (0 : ℝ →L[ℝ] ℝ) s t := fun t ht ↦ by
    simpa using (hasDerivAt_shoHamiltonian hm (hsol t ht)).hasFDerivAt.hasFDerivWithinAt
  have hle : ‖shoHamiltonian m ω (q t₂) (p t₂) - shoHamiltonian m ω (q t₁) (p t₁)‖ ≤
      0 * ‖t₂ - t₁‖ :=
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd (fun _ _ ↦ by simp) ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- Standard `2×2` Lax operator `L = [[p/m, ω*q], [ω*q, -p/m]]` for the simple harmonic
oscillator (`eq:SHOLaxPair`). -/
noncomputable def shoStandardL (m ω q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.tracelessSymmTwo (p / m) (ω * q)

/-- Function-level definitional equation for `shoStandardL`. -/
theorem shoStandardL_def :
    shoStandardL = fun m ω q p ↦ Matrix.tracelessSymmTwo (p / m) (ω * q) := by
  rfl

/-- Pointwise expansion of `shoStandardL`. -/
@[simp, grind =]
theorem shoStandardL_apply (m ω q p : ℝ) :
    shoStandardL m ω q p = Matrix.tracelessSymmTwo (p / m) (ω * q) := by
  rfl

/-- Standard `2×2` skew-symmetric companion operator `P = [[0, ω/2], [-ω/2, 0]]` for the
simple harmonic oscillator (`eq:SHOLaxPair`). -/
noncomputable def shoStandardP (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.skewTwo (ω / 2)

/-- Function-level definitional equation for `shoStandardP`. -/
theorem shoStandardP_def :
    shoStandardP = fun ω ↦ Matrix.skewTwo (ω / 2) := by
  rfl

/-- Pointwise expansion of `shoStandardP`. -/
@[simp, grind =]
theorem shoStandardP_apply (ω : ℝ) :
    shoStandardP ω = Matrix.skewTwo (ω / 2) := by
  rfl

/-- Any SHO solution with `m ≠ 0` satisfies the Lax pair equation `L'(t) = [L(t), P]` for
`(shoStandardL, shoStandardP)`. -/
theorem isLaxPairAt_shoStandard {m ω : ℝ} (hm : m ≠ 0) {q p : ℝ → ℝ} {t : ℝ}
    (hsol : IsSHOSolution m ω q p t) :
    Matrix.IsLaxPairAt (fun s ↦ shoStandardL m ω (q s) (p s))
      (fun _ ↦ shoStandardP ω) t := by
  rcases hsol with ⟨hq, hp⟩
  rw [shoStandardL_def, shoStandardP_def, Matrix.isLaxPairAt_tracelessSymmTwo_skewTwo_iff]
  refine ⟨(hp.div_const m).congr_deriv ?_, (hq.const_mul ω).congr_deriv ?_⟩
  · field_simp [hm]
  · ring

/-- For `m ≠ 0` and `ω ≠ 0`, the standard Lax pair equation is equivalent to Hamilton's
equations for the simple harmonic oscillator. -/
theorem isLaxPairAt_shoStandard_iff {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
    {q p : ℝ → ℝ} {t : ℝ} :
    Matrix.IsLaxPairAt (fun s ↦ shoStandardL m ω (q s) (p s))
      (fun _ ↦ shoStandardP ω) t ↔ IsSHOSolution m ω q p t := by
  constructor
  · intro hLP
    rw [shoStandardL_def, shoStandardP_def,
      Matrix.isLaxPairAt_tracelessSymmTwo_skewTwo_iff] at hLP
    rcases hLP with ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · have hq := hb.const_mul ω⁻¹
      refine hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
      · dsimp only
        rw [inv_mul_cancel_left₀ hω]
      · field_simp [hω]
    · have hp := ha.mul_const m
      refine hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
      · dsimp only
        rw [div_mul_cancel₀ _ hm]
      · field_simp [hm]
  · exact fun hsol ↦ isLaxPairAt_shoStandard hm hsol

/-- Energy-determinant relation `E = -(m / 2) * det L` for `shoStandardL` (`main.tex:185`). -/
theorem shoEnergy_eq_neg_half_m_det {m : ℝ} (hm : m ≠ 0) (ω q p : ℝ) :
    shoHamiltonian m ω q p = -(m / 2) * (shoStandardL m ω q p).det := by
  simp only [shoHamiltonian_apply, shoStandardL_apply, Matrix.det_tracelessSymmTwo]
  field_simp [hm]

/-- Energy-trace relation `E = (m / 4) * tr(L^2)` for `shoStandardL` (`main.tex:185`). -/
theorem shoEnergy_eq_quarter_m_trace_sq {m : ℝ} (hm : m ≠ 0) (ω q p : ℝ) :
    shoHamiltonian m ω q p = (m / 4) * (shoStandardL m ω q p ^ 2).trace := by
  simp only [shoHamiltonian_apply, shoStandardL_apply, Matrix.trace_tracelessSymmTwo_sq]
  field_simp [hm]
  ring

/-- Energy conservation deduced directly from the quadratic trace first integral of
`shoStandardL` via `Matrix.trace_pow_eq_of_isLaxPairOn`. -/
theorem shoHamiltonian_eq_of_isLaxPairOn {m ω : ℝ} (hm : m ≠ 0) {q p : ℝ → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hsol : ∀ t ∈ s, IsSHOSolution m ω q p t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    shoHamiltonian m ω (q t₁) (p t₁) = shoHamiltonian m ω (q t₂) (p t₂) := by
  have hLP : ∀ t ∈ s, Matrix.IsLaxPairAt (fun r ↦ shoStandardL m ω (q r) (p r))
      (fun _ ↦ shoStandardP ω) t := fun t ht ↦ isLaxPairAt_shoStandard hm (hsol t ht)
  rw [shoEnergy_eq_quarter_m_trace_sq hm, shoEnergy_eq_quarter_m_trace_sq hm,
    Matrix.trace_pow_eq_of_isLaxPairOn hs hLP 2 ht₁ ht₂]

/-- Non-vacuity witness: `q(t) = cos(ω t)`, `p(t) = -m ω sin(ω t)` solves `IsSHOSolution`
for every `m ≠ 0` and `ω : ℝ`. -/
theorem isSHOSolution_cos_sin {m : ℝ} (hm : m ≠ 0) (ω t : ℝ) :
    IsSHOSolution m ω (fun s ↦ Real.cos (ω * s))
      (fun s ↦ -m * ω * Real.sin (ω * s)) t := by
  refine ⟨?_, ?_⟩
  · have hq : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω |>.congr_deriv (by ring))
    refine hq.congr_deriv ?_
    field_simp [hm]
  · have hp : HasDerivAt (fun s ↦ -m * ω * Real.sin (ω * s))
        (-m * ω * (Real.cos (ω * t) * ω)) t :=
      ((Real.hasDerivAt_sin (ω * t)).comp t
        ((hasDerivAt_id t).const_mul ω |>.congr_deriv (by ring))).const_mul (-m * ω)
    refine hp.congr_deriv ?_
    ring

/-- Non-vacuity witness for `isLaxPairAt_shoStandard` along `q(t) = cos(ω t)`,
`p(t) = -m ω sin(ω t)`. -/
theorem isLaxPairAt_shoStandard_cos_sin {m : ℝ} (hm : m ≠ 0) (ω t : ℝ) :
    Matrix.IsLaxPairAt
      (fun s ↦ shoStandardL m ω (Real.cos (ω * s)) (-m * ω * Real.sin (ω * s)))
      (fun _ ↦ shoStandardP ω) t :=
  isLaxPairAt_shoStandard hm (isSHOSolution_cos_sin hm ω t)

/-- Pointwise phase-space identity `{L, H} - [L, P] = 0` for the standard SHO Lax pair on
all of `ℝ^2` (`eq:pointwise_relation`). -/
theorem shoStandard_pointwiseRelation {m : ℝ} (hm : m ≠ 0) (ω q p : ℝ) :
    matrixPoissonBracket1D (Matrix.tracelessSymmTwo 0 ω)
        (Matrix.tracelessSymmTwo (1 / m) 0) (m * ω ^ 2 * q) (p / m) -
      Matrix.adCommutator (shoStandardL m ω q p) (shoStandardP ω) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adCommutator_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.tracelessSymmTwo_zero_zero, Matrix.tracelessSymmTwo_zero_one,
      Matrix.tracelessSymmTwo_one_zero, Matrix.tracelessSymmTwo_one_one,
      Matrix.skewTwo_zero_zero, Matrix.skewTwo_zero_one,
      Matrix.skewTwo_one_zero, Matrix.skewTwo_one_one]
  · field_simp [hm]; ring
  · ring
  · ring
  · field_simp [hm]; ring

/-! ### Two-Parameter SHO Lax Families -/

/-- First 2-parameter SHO Lax operator `L₁ = a * [[p/m, b*ω*q], [ω*q/b, -p/m]]`
(`eq:FirstSHOLax`). -/
noncomputable def shoFirstL (a b m ω q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a * (p / m), a * b * ω * q; a * ω * q / b, -a * (p / m)]

/-- Function-level definitional equation for `shoFirstL`. -/
theorem shoFirstL_def :
    shoFirstL = fun a b m ω q p ↦
      !![a * (p / m), a * b * ω * q; a * ω * q / b, -a * (p / m)] := by
  rfl

/-- `(0, 0)` entry of `shoFirstL`. -/
@[simp, grind =]
theorem shoFirstL_zero_zero (a b m ω q p : ℝ) :
    shoFirstL a b m ω q p 0 0 = a * (p / m) := by
  rfl

/-- `(0, 1)` entry of `shoFirstL`. -/
@[simp, grind =]
theorem shoFirstL_zero_one (a b m ω q p : ℝ) :
    shoFirstL a b m ω q p 0 1 = a * b * ω * q := by
  rfl

/-- `(1, 0)` entry of `shoFirstL`. -/
@[simp, grind =]
theorem shoFirstL_one_zero (a b m ω q p : ℝ) :
    shoFirstL a b m ω q p 1 0 = a * ω * q / b := by
  rfl

/-- `(1, 1)` entry of `shoFirstL`. -/
@[simp, grind =]
theorem shoFirstL_one_one (a b m ω q p : ℝ) :
    shoFirstL a b m ω q p 1 1 = -a * (p / m) := by
  rfl

/-- Companion operator `P₁ = [[0, b*ω/2], [-ω/(2*b), 0]]` for `shoFirstL` (`eq:FirstSHOLax`). -/
noncomputable def shoFirstP (b ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, b * ω / 2; -ω / (2 * b), 0]

/-- Function-level definitional equation for `shoFirstP`. -/
theorem shoFirstP_def :
    shoFirstP = fun b ω ↦ !![0, b * ω / 2; -ω / (2 * b), 0] := by
  rfl

/-- `(0, 0)` entry of `shoFirstP`. -/
@[simp, grind =]
theorem shoFirstP_zero_zero (b ω : ℝ) : shoFirstP b ω 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `shoFirstP`. -/
@[simp, grind =]
theorem shoFirstP_zero_one (b ω : ℝ) : shoFirstP b ω 0 1 = b * ω / 2 := by rfl

/-- `(1, 0)` entry of `shoFirstP`. -/
@[simp, grind =]
theorem shoFirstP_one_zero (b ω : ℝ) : shoFirstP b ω 1 0 = -ω / (2 * b) := by rfl

/-- `(1, 1)` entry of `shoFirstP`. -/
@[simp, grind =]
theorem shoFirstP_one_one (b ω : ℝ) : shoFirstP b ω 1 1 = 0 := by rfl

/-- Verification of the first 2-parameter SHO Lax pair `(shoFirstL, shoFirstP)` for
`b ≠ 0` and `m ≠ 0` (`eq:FirstSHOLax`). -/
theorem isLaxPairAt_shoFirst {a b m ω : ℝ} (hb : b ≠ 0) (hm : m ≠ 0)
    {q p : ℝ → ℝ} {t : ℝ} (hsol : IsSHOSolution m ω q p t) :
    Matrix.IsLaxPairAt (fun s ↦ shoFirstL a b m ω (q s) (p s))
      (fun _ ↦ shoFirstP b ω) t := by
  rcases hsol with ⟨hq, hp⟩
  rw [Matrix.isLaxPairAt_iff, hasEntryDerivAt_fin_two_iff]
  refine ⟨((hp.div_const m).const_mul a).congr_deriv ?_,
    (hq.const_mul (a * b * ω)).congr_deriv ?_,
    ((hq.const_mul (a * ω)).div_const b).congr_deriv ?_,
    ((hp.div_const m).const_mul (-a)).congr_deriv ?_⟩
  · rw [adCommutator_two_zero_zero, shoFirstL_zero_zero, shoFirstL_zero_one, shoFirstL_one_zero,
      shoFirstP_zero_zero, shoFirstP_zero_one, shoFirstP_one_zero]
    field_simp [hb, hm]
    ring
  · rw [adCommutator_two_zero_one, shoFirstL_zero_zero, shoFirstL_zero_one, shoFirstL_one_one,
      shoFirstP_zero_zero, shoFirstP_zero_one, shoFirstP_one_one]
    field_simp [hb, hm]
    ring
  · rw [adCommutator_two_one_zero, shoFirstL_zero_zero, shoFirstL_one_zero, shoFirstL_one_one,
      shoFirstP_zero_zero, shoFirstP_one_zero, shoFirstP_one_one]
    field_simp [hb, hm]
    ring
  · rw [adCommutator_two_one_one, shoFirstL_zero_one, shoFirstL_one_zero, shoFirstL_one_one,
      shoFirstP_zero_one, shoFirstP_one_zero, shoFirstP_one_one]
    field_simp [hb, hm]
    ring

/-- Quadratic trace identity `tr(L₁^2) = (4 * a^2 / m) * H` for the first 2-parameter SHO
Lax family when `b ≠ 0` and `m ≠ 0`. -/
theorem trace_shoFirstL_sq {a b m ω : ℝ} (hb : b ≠ 0) (hm : m ≠ 0) (q p : ℝ) :
    (shoFirstL a b m ω q p ^ 2).trace = (4 * a ^ 2 / m) * shoHamiltonian m ω q p := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    shoFirstL_zero_zero, shoFirstL_zero_one, shoFirstL_one_zero, shoFirstL_one_one,
    shoHamiltonian_apply]
  field_simp [hb, hm]
  ring

/-- Second 2-parameter SHO Lax operator `L₂ = a * [[q, p/(b*ω)], [b*p/ω, -q]]`
(`eq:SecondSHOLax`). -/
noncomputable def shoSecondL (a b ω q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a * q, a * p / (b * ω); a * b * p / ω, -a * q]

/-- Function-level definitional equation for `shoSecondL`. -/
theorem shoSecondL_def :
    shoSecondL = fun a b ω q p ↦ !![a * q, a * p / (b * ω); a * b * p / ω, -a * q] := by
  rfl

/-- `(0, 0)` entry of `shoSecondL`. -/
@[simp, grind =]
theorem shoSecondL_zero_zero (a b ω q p : ℝ) : shoSecondL a b ω q p 0 0 = a * q := by rfl

/-- `(0, 1)` entry of `shoSecondL`. -/
@[simp, grind =]
theorem shoSecondL_zero_one (a b ω q p : ℝ) :
    shoSecondL a b ω q p 0 1 = a * p / (b * ω) := by
  rfl

/-- `(1, 0)` entry of `shoSecondL`. -/
@[simp, grind =]
theorem shoSecondL_one_zero (a b ω q p : ℝ) :
    shoSecondL a b ω q p 1 0 = a * b * p / ω := by
  rfl

/-- `(1, 1)` entry of `shoSecondL`. -/
@[simp, grind =]
theorem shoSecondL_one_one (a b ω q p : ℝ) : shoSecondL a b ω q p 1 1 = -a * q := by rfl

/-- Repaired companion operator `P₂ = [[0, -ω/(2*b)], [b*ω/2, 0]]` for the second
2-parameter SHO Lax family (`eq:SecondSHOLax`). -/
noncomputable def shoSecondP (b ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -ω / (2 * b); b * ω / 2, 0]

/-- Function-level definitional equation for `shoSecondP`. -/
theorem shoSecondP_def :
    shoSecondP = fun b ω ↦ !![0, -ω / (2 * b); b * ω / 2, 0] := by
  rfl

/-- `(0, 0)` entry of `shoSecondP`. -/
@[simp, grind =]
theorem shoSecondP_zero_zero (b ω : ℝ) : shoSecondP b ω 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `shoSecondP`. -/
@[simp, grind =]
theorem shoSecondP_zero_one (b ω : ℝ) : shoSecondP b ω 0 1 = -ω / (2 * b) := by rfl

/-- `(1, 0)` entry of `shoSecondP`. -/
@[simp, grind =]
theorem shoSecondP_one_zero (b ω : ℝ) : shoSecondP b ω 1 0 = b * ω / 2 := by rfl

/-- `(1, 1)` entry of `shoSecondP`. -/
@[simp, grind =]
theorem shoSecondP_one_one (b ω : ℝ) : shoSecondP b ω 1 1 = 0 := by rfl

/-- Verification of the second 2-parameter SHO Lax pair with velocity argument `p / m`
for general mass `m ≠ 0` (`eq:SecondSHOLax`). -/
theorem isLaxPairAt_shoSecond_generalMass {a b m ω : ℝ} (hb : b ≠ 0) (hm : m ≠ 0)
    (hω : ω ≠ 0) {q p : ℝ → ℝ} {t : ℝ} (hsol : IsSHOSolution m ω q p t) :
    Matrix.IsLaxPairAt (fun s ↦ shoSecondL a b ω (q s) (p s / m))
      (fun _ ↦ shoSecondP b ω) t := by
  rcases hsol with ⟨hq, hp⟩
  rw [Matrix.isLaxPairAt_iff, hasEntryDerivAt_fin_two_iff]
  refine ⟨(hq.const_mul a).congr_deriv ?_,
    (((hp.div_const m).const_mul a).div_const (b * ω)).congr_deriv ?_,
    (((hp.div_const m).const_mul (a * b)).div_const ω).congr_deriv ?_,
    (hq.const_mul (-a)).congr_deriv ?_⟩
  · rw [adCommutator_two_zero_zero, shoSecondL_zero_zero, shoSecondL_zero_one,
      shoSecondL_one_zero, shoSecondP_zero_zero, shoSecondP_zero_one, shoSecondP_one_zero]
    field_simp [hb, hm, hω]
    ring
  · rw [adCommutator_two_zero_one, shoSecondL_zero_zero, shoSecondL_zero_one,
      shoSecondL_one_one, shoSecondP_zero_zero, shoSecondP_zero_one, shoSecondP_one_one]
    field_simp [hb, hm, hω]
    ring
  · rw [adCommutator_two_one_zero, shoSecondL_zero_zero, shoSecondL_one_zero,
      shoSecondL_one_one, shoSecondP_zero_zero, shoSecondP_one_zero, shoSecondP_one_one]
    field_simp [hb, hm, hω]
    ring
  · rw [adCommutator_two_one_one, shoSecondL_zero_one, shoSecondL_one_zero,
      shoSecondL_one_one, shoSecondP_zero_one, shoSecondP_one_zero, shoSecondP_one_one]
    field_simp [hb, hm, hω]
    ring

/-- Verification of `(shoSecondL a b ω (q s) (p s), shoSecondP b ω)` for unit mass `m = 1`
(`eq:SecondSHOLax`). -/
theorem isLaxPairAt_shoSecond_unitMass {a b ω : ℝ} (hb : b ≠ 0) (hω : ω ≠ 0)
    {q p : ℝ → ℝ} {t : ℝ} (hsol : IsSHOSolution 1 ω q p t) :
    Matrix.IsLaxPairAt (fun s ↦ shoSecondL a b ω (q s) (p s))
      (fun _ ↦ shoSecondP b ω) t := by
  simpa only [div_one] using
    isLaxPairAt_shoSecond_generalMass (a := a) hb one_ne_zero hω hsol

/-! ### Four-Parameter Reduced Linear SHO Ansatz -/

/-- Four-parameter traceless symmetric linear ansatz `L̃` for the SHO (`Section 2`). -/
def shoFourParamL (ξ₁ ξ₂ ξ₃ ξ₄ q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.tracelessSymmTwo (ξ₁ * q + ξ₃ * p) (ξ₂ * q + ξ₄ * p)

/-- Function-level definitional equation for `shoFourParamL`. -/
theorem shoFourParamL_def :
    shoFourParamL = fun ξ₁ ξ₂ ξ₃ ξ₄ q p ↦
      Matrix.tracelessSymmTwo (ξ₁ * q + ξ₃ * p) (ξ₂ * q + ξ₄ * p) := by
  rfl

/-- Pointwise expansion of `shoFourParamL`. -/
@[simp, grind =]
theorem shoFourParamL_apply (ξ₁ ξ₂ ξ₃ ξ₄ q p : ℝ) :
    shoFourParamL ξ₁ ξ₂ ξ₃ ξ₄ q p =
      Matrix.tracelessSymmTwo (ξ₁ * q + ξ₃ * p) (ξ₂ * q + ξ₄ * p) := by
  rfl

/-- Skew-symmetric linear ansatz `P̃` for the SHO (`Section 2`). -/
def shoFourParamP (ζ₁ ζ₂ ζ₃ q p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.skewTwo (ζ₁ * q + ζ₂ * p + ζ₃)

/-- Function-level definitional equation for `shoFourParamP`. -/
theorem shoFourParamP_def :
    shoFourParamP = fun ζ₁ ζ₂ ζ₃ q p ↦ Matrix.skewTwo (ζ₁ * q + ζ₂ * p + ζ₃) := by
  rfl

/-- Pointwise expansion of `shoFourParamP`. -/
@[simp, grind =]
theorem shoFourParamP_apply (ζ₁ ζ₂ ζ₃ q p : ℝ) :
    shoFourParamP ζ₁ ζ₂ ζ₃ q p = Matrix.skewTwo (ζ₁ * q + ζ₂ * p + ζ₃) := by
  rfl

/-- Exact trace identity for `L̃^2` (`eq:SmallSHOTrace`, including the factor `2` on the
cross-term `(ξ₁*ξ₃ + ξ₂*ξ₄)*q*p`). -/
theorem trace_shoFourParamL_sq (ξ₁ ξ₂ ξ₃ ξ₄ q p : ℝ) :
    (shoFourParamL ξ₁ ξ₂ ξ₃ ξ₄ q p ^ 2).trace =
      2 * ((ξ₁ ^ 2 + ξ₂ ^ 2) * q ^ 2 + (ξ₃ ^ 2 + ξ₄ ^ 2) * p ^ 2 +
        2 * (ξ₁ * ξ₃ + ξ₂ * ξ₄) * q * p) := by
  simp only [shoFourParamL_apply, Matrix.trace_tracelessSymmTwo_sq]
  ring

/-- Equivalence between the Lax equation `L̃'(t) = [L̃(t), P̃(t)]` and the Cramer ODE
system when `ξ₁ * ξ₄ - ξ₂ * ξ₃ ≠ 0` (`eq:SmallSHOEq`). -/
theorem isLaxPairAt_shoFourParam_iff {ξ₁ ξ₂ ξ₃ ξ₄ ζ₁ ζ₂ ζ₃ : ℝ}
    (hdet : ξ₁ * ξ₄ - ξ₂ * ξ₃ ≠ 0) {q p : ℝ → ℝ} {q' p' t : ℝ}
    (hq : HasDerivAt q q' t) (hp : HasDerivAt p p' t) :
    Matrix.IsLaxPairAt (fun s ↦ shoFourParamL ξ₁ ξ₂ ξ₃ ξ₄ (q s) (p s))
      (fun s ↦ shoFourParamP ζ₁ ζ₂ ζ₃ (q s) (p s)) t ↔
      q' = -2 * (ζ₁ * q t + ζ₂ * p t + ζ₃) *
          ((ξ₁ * ξ₃ + ξ₂ * ξ₄) * q t + (ξ₃ ^ 2 + ξ₄ ^ 2) * p t) /
          (ξ₁ * ξ₄ - ξ₂ * ξ₃) ∧
        p' = 2 * (ζ₁ * q t + ζ₂ * p t + ζ₃) *
          ((ξ₁ ^ 2 + ξ₂ ^ 2) * q t + (ξ₁ * ξ₃ + ξ₂ * ξ₄) * p t) /
          (ξ₁ * ξ₄ - ξ₂ * ξ₃) := by
  rw [shoFourParamL_def, shoFourParamP_def, Matrix.isLaxPairAt_tracelessSymmTwo_skewTwo_iff]
  have hd1 : HasDerivAt (fun s ↦ ξ₁ * q s + ξ₃ * p s) (ξ₁ * q' + ξ₃ * p') t :=
    (hq.const_mul ξ₁).add (hp.const_mul ξ₃)
  have hd2 : HasDerivAt (fun s ↦ ξ₂ * q s + ξ₄ * p s) (ξ₂ * q' + ξ₄ * p') t :=
    (hq.const_mul ξ₂).add (hp.const_mul ξ₄)
  constructor
  · rintro ⟨h1, h2⟩
    have he1 : ξ₁ * q' + ξ₃ * p' =
        -2 * (ξ₂ * q t + ξ₄ * p t) * (ζ₁ * q t + ζ₂ * p t + ζ₃) :=
      hd1.unique h1
    have he2 : ξ₂ * q' + ξ₄ * p' =
        2 * (ξ₁ * q t + ξ₃ * p t) * (ζ₁ * q t + ζ₂ * p t + ζ₃) :=
      hd2.unique h2
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hdet]
      linear_combination ξ₄ * he1 - ξ₃ * he2
    · rw [eq_div_iff hdet]
      linear_combination -ξ₂ * he1 + ξ₁ * he2
  · rintro ⟨hq', hp'⟩
    have hq'' : (ξ₁ * ξ₄ - ξ₂ * ξ₃) * q' =
        -2 * (ζ₁ * q t + ζ₂ * p t + ζ₃) *
          ((ξ₁ * ξ₃ + ξ₂ * ξ₄) * q t + (ξ₃ ^ 2 + ξ₄ ^ 2) * p t) := by
      rw [hq', mul_div_cancel₀ _ hdet]
    have hp'' : (ξ₁ * ξ₄ - ξ₂ * ξ₃) * p' =
        2 * (ζ₁ * q t + ζ₂ * p t + ζ₃) *
          ((ξ₁ ^ 2 + ξ₂ ^ 2) * q t + (ξ₁ * ξ₃ + ξ₂ * ξ₄) * p t) := by
      rw [hp', mul_div_cancel₀ _ hdet]
    refine ⟨hd1.congr_deriv ?_, hd2.congr_deriv ?_⟩
    · apply mul_left_cancel₀ hdet
      linear_combination ξ₁ * hq'' + ξ₃ * hp''
    · apply mul_left_cancel₀ hdet
      linear_combination ξ₂ * hq'' + ξ₄ * hp''

/-- Algebraic equivalence between the Cramer `q'` formula and the reciprocal-ratio form
in `eq:SmallSHOEq` when `ξ₃, ξ₄ ≠ 0`, `ξ₁ * ξ₄ - ξ₂ * ξ₃ ≠ 0`, and `ζ₁ = ζ₂ = 0`. -/
theorem shoFourParam_cramer_q_eq_fraction {ξ₁ ξ₂ ξ₃ ξ₄ ζ₃ q p : ℝ}
    (h₃ : ξ₃ ≠ 0) (h₄ : ξ₄ ≠ 0) (hdet : ξ₁ * ξ₄ - ξ₂ * ξ₃ ≠ 0) :
    -2 * ζ₃ * ((ξ₁ * ξ₃ + ξ₂ * ξ₄) * q + (ξ₃ ^ 2 + ξ₄ ^ 2) * p) /
        (ξ₁ * ξ₄ - ξ₂ * ξ₃) =
      2 * ζ₃ * (ξ₂ / ξ₄ - ξ₁ / ξ₃)⁻¹ *
        ((ξ₁ / ξ₄ + ξ₂ / ξ₃) * q + (ξ₃ / ξ₄ + ξ₄ / ξ₃) * p) := by
  have hsub : ξ₂ / ξ₄ - ξ₁ / ξ₃ = -(ξ₁ * ξ₄ - ξ₂ * ξ₃) / (ξ₃ * ξ₄) := by
    field_simp [h₃, h₄]
    ring
  have hneg : -(ξ₁ * ξ₄ - ξ₂ * ξ₃) ≠ 0 := neg_ne_zero.mpr hdet
  rw [hsub]
  field_simp [h₃, h₄, hdet, hneg]

/-- Algebraic equivalence between the Cramer `p'` formula and the reciprocal-ratio form
in `eq:SmallSHOEq` when `ξ₁, ξ₂ ≠ 0`, `ξ₁ * ξ₄ - ξ₂ * ξ₃ ≠ 0`, and `ζ₁ = ζ₂ = 0`. -/
theorem shoFourParam_cramer_p_eq_fraction {ξ₁ ξ₂ ξ₃ ξ₄ ζ₃ q p : ℝ}
    (h₁ : ξ₁ ≠ 0) (h₂ : ξ₂ ≠ 0) (hdet : ξ₁ * ξ₄ - ξ₂ * ξ₃ ≠ 0) :
    2 * ζ₃ * ((ξ₁ ^ 2 + ξ₂ ^ 2) * q + (ξ₁ * ξ₃ + ξ₂ * ξ₄) * p) /
        (ξ₁ * ξ₄ - ξ₂ * ξ₃) =
      2 * ζ₃ * (ξ₄ / ξ₂ - ξ₃ / ξ₁)⁻¹ *
        ((ξ₁ / ξ₂ + ξ₂ / ξ₁) * q + (ξ₃ / ξ₂ + ξ₄ / ξ₁) * p) := by
  have hsub : ξ₄ / ξ₂ - ξ₃ / ξ₁ = (ξ₁ * ξ₄ - ξ₂ * ξ₃) / (ξ₁ * ξ₂) := by
    field_simp [h₁, h₂]
  rw [hsub]
  field_simp [h₁, h₂, hdet]

/-- Parameter elimination for the 4-parameter SHO ansatz: matching the SHO vector field
`(p / m, -m * ω^2 * q)` on all of `ℝ^2` with `ξ₁ * ξ₄ - ξ₂ * ξ₃ ≠ 0`, `m ≠ 0`, and `ω ≠ 0`
forces `ζ₁ = 0`, `ζ₂ = 0`, and the orthogonality condition `ξ₁ * ξ₃ + ξ₂ * ξ₄ = 0`
(`main.tex:228`). -/
theorem shoFourParam_linear_forces_zeta_zero {ξ₁ ξ₂ ξ₃ ξ₄ ζ₁ ζ₂ ζ₃ m ω : ℝ}
    (hdet : ξ₁ * ξ₄ - ξ₂ * ξ₃ ≠ 0) (hm : m ≠ 0) (hω : ω ≠ 0)
    (hcramer : ∀ q p : ℝ,
      p / m = -2 * (ζ₁ * q + ζ₂ * p + ζ₃) *
          ((ξ₁ * ξ₃ + ξ₂ * ξ₄) * q + (ξ₃ ^ 2 + ξ₄ ^ 2) * p) /
          (ξ₁ * ξ₄ - ξ₂ * ξ₃) ∧
        -m * ω ^ 2 * q = 2 * (ζ₁ * q + ζ₂ * p + ζ₃) *
          ((ξ₁ ^ 2 + ξ₂ ^ 2) * q + (ξ₁ * ξ₃ + ξ₂ * ξ₄) * p) /
          (ξ₁ * ξ₄ - ξ₂ * ξ₃)) :
    ζ₁ = 0 ∧ ζ₂ = 0 ∧ ξ₁ * ξ₃ + ξ₂ * ξ₄ = 0 := by
  have hA : ξ₁ ^ 2 + ξ₂ ^ 2 ≠ 0 := by
    intro h0
    have h1 : ξ₁ = 0 := by nlinarith [sq_nonneg ξ₁, sq_nonneg ξ₂]
    have h2 : ξ₂ = 0 := by nlinarith [sq_nonneg ξ₁, sq_nonneg ξ₂]
    apply hdet
    rw [h1, h2]
    ring
  have hC : ξ₃ ^ 2 + ξ₄ ^ 2 ≠ 0 := by
    intro h0
    have h3 : ξ₃ = 0 := by nlinarith [sq_nonneg ξ₃, sq_nonneg ξ₄]
    have h4 : ξ₄ = 0 := by nlinarith [sq_nonneg ξ₃, sq_nonneg ξ₄]
    apply hdet
    rw [h3, h4]
    ring
  have hp1 := (eq_div_iff hdet).mp (hcramer 1 0).2
  have hp1m := (eq_div_iff hdet).mp (hcramer (-1) 0).2
  have h4z1 : 4 * ζ₁ * (ξ₁ ^ 2 + ξ₂ ^ 2) = 0 := by
    linear_combination -(hp1 + hp1m)
  have hζ₁ : ζ₁ = 0 := by
    rcases mul_eq_zero.mp h4z1 with h | h
    · linarith
    · exact absurd h hA
  have hζ₃A : 2 * ζ₃ * (ξ₁ ^ 2 + ξ₂ ^ 2) = -m * ω ^ 2 * (ξ₁ * ξ₄ - ξ₂ * ξ₃) := by
    rw [hζ₁] at hp1
    linarith
  have hζ₃ : ζ₃ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hζ₃A
    have hrhs : -m * ω ^ 2 * (ξ₁ * ξ₄ - ξ₂ * ξ₃) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm) (pow_ne_zero 2 hω)) hdet
    exact hrhs hζ₃A.symm
  have hq10 := (eq_div_iff hdet).mp (hcramer 1 0).1
  rw [hζ₁] at hq10
  simp only [zero_div, mul_zero, add_zero, zero_add, mul_one, zero_mul] at hq10
  have horth_mul : -2 * ζ₃ * (ξ₁ * ξ₃ + ξ₂ * ξ₄) = 0 := by
    linarith
  have horth : ξ₁ * ξ₃ + ξ₂ * ξ₄ = 0 := by
    rcases mul_eq_zero.mp horth_mul with h | h
    · exfalso
      apply hζ₃
      linarith
    · exact h
  have hq01 := (eq_div_iff hdet).mp (hcramer 0 1).1
  have hq01m := (eq_div_iff hdet).mp (hcramer 0 (-1)).1
  have h4z2 : -4 * ζ₂ * (ξ₃ ^ 2 + ξ₄ ^ 2) = 0 := by
    linear_combination -(hq01 + hq01m)
  have hζ₂ : ζ₂ = 0 := by
    rcases mul_eq_zero.mp h4z2 with h | h
    · linarith
    · exact absurd h hC
  exact ⟨hζ₁, hζ₂, horth⟩

/-- Simplified quadratic trace identity under the orthogonality constraint
`ξ₁ * ξ₃ + ξ₂ * ξ₄ = 0` (`eq:SmallSHOTrace`, `main.tex:228`). -/
theorem trace_shoFourParamL_sq_of_orthogonal {ξ₁ ξ₂ ξ₃ ξ₄ : ℝ}
    (horth : ξ₁ * ξ₃ + ξ₂ * ξ₄ = 0) (q p : ℝ) :
    (shoFourParamL ξ₁ ξ₂ ξ₃ ξ₄ q p ^ 2).trace =
      2 * ((ξ₁ ^ 2 + ξ₂ ^ 2) * q ^ 2 + (ξ₃ ^ 2 + ξ₄ ^ 2) * p ^ 2) := by
  rw [trace_shoFourParamL_sq, horth]
  ring

end Papers.arxiv_2503_00645
