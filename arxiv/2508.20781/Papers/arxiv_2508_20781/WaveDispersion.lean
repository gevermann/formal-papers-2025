module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moysey Brio, Jean-Guy Caputo, "Numerical
   analysis of scattering on combinatorial graphs", arXiv:2508.20781 (v1),
   https://arxiv.org/abs/2508.20781v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Wave Equation, Dispersion Relation, and Lead Boundary Conditions

This module formalizes the time-harmonic separation of the discrete graph wave equation, the
1D infinite-chain Helmholtz dispersion relation, and the Dirichlet and Neumann boundary
conditions on semi-infinite leads from Moysey Brio and Jean-Guy Caputo, "Numerical analysis of
scattering on combinatorial graphs" (`arXiv:2508.20781v1`).

## Main declarations

- `Papers.arxiv_2508_20781.dispersionAlpha`: wavenumber-to-phase map `2 * Real.arcsin (k / 2)`,
  with exact values at `0`, `2`, `√3`, positivity/range bounds, and exponential identities.
- `Papers.arxiv_2508_20781.chainHelmholtz`: 1D chain Helmholtz operator, plane-wave
  characteristic equation `chainHelmholtz_planeWave_iff`, `characteristic_eqn_iff_sin_sq`, and
  propagation along the dispersion curve `chainHelmholtz_dispersionAlpha`.
- `Papers.arxiv_2508_20781.harmonicWave`: time-harmonic ansatz `exp (I * k * t) • ψ` and
  equivalence between the forced/unforced graph wave equation and the graph Helmholtz problem
  (`waveEquation_harmonic_iff`, `waveEquation_zero_harmonic_iff`).
- `Papers.arxiv_2508_20781.leadPsi0`, `Papers.arxiv_2508_20781.leadPsi1`: lead interface
  wavefunction values, Dirichlet reflection (`dirichlet_reflection_iff`), sharp Neumann
  reflection (`neumann_reflection_iff`), and counterexample (`neumann_paper_formula_false`) to the
  sign-inverted Neumann reflection formula stated in `bc.tex`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_20781

open scoped Matrix

/-! ## 1D Chain Dispersion Relation -/

/-- Wavenumber-to-phase dispersion relation on a semi-infinite unit-weight chain. -/
noncomputable def dispersionAlpha (k : ℝ) : ℝ :=
  2 * Real.arcsin (k / 2)

/-- Definitional unfolding of `dispersionAlpha`. -/
theorem dispersionAlpha_def :
    dispersionAlpha = fun k ↦ 2 * Real.arcsin (k / 2) := by rfl

/-- Pointwise evaluation of `dispersionAlpha`. -/
theorem dispersionAlpha_apply (k : ℝ) :
    dispersionAlpha k = 2 * Real.arcsin (k / 2) := by rfl

/-- Dispersion phase at zero frequency. -/
@[simp]
theorem dispersionAlpha_zero : dispersionAlpha 0 = 0 := by
  simp [dispersionAlpha_apply]

/-- Dispersion phase at the upper band edge `k = 2`. -/
@[simp]
theorem dispersionAlpha_two : dispersionAlpha 2 = Real.pi := by
  rw [dispersionAlpha_apply]
  norm_num [Real.arcsin_one]
  ring

/-- Dispersion phase at `k = √3`. -/
theorem dispersionAlpha_sqrt_three :
    dispersionAlpha (Real.sqrt 3) = 2 * Real.pi / 3 := by
  rw [dispersionAlpha_apply]
  have hsin : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have harc : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 :=
    Real.arcsin_eq_of_sin_eq hsin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [harc]
  ring

/-- Nonnegativity of `dispersionAlpha` for nonnegative wavenumbers. -/
theorem dispersionAlpha_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ dispersionAlpha k := by
  rw [dispersionAlpha_apply]
  have h : 0 ≤ Real.arcsin (k / 2) := Real.arcsin_nonneg.mpr (by linarith)
  linarith

/-- Upper bound `dispersionAlpha k ≤ π` for `k ≤ 2`. -/
theorem dispersionAlpha_le_pi {k : ℝ} (hk : k ≤ 2) : dispersionAlpha k ≤ Real.pi := by
  rw [dispersionAlpha_apply]
  have h : Real.arcsin (k / 2) ≤ Real.arcsin 1 := Real.monotone_arcsin (by linarith)
  rw [Real.arcsin_one] at h
  linarith

/-- Positivity of `dispersionAlpha` for positive wavenumbers. -/
theorem dispersionAlpha_pos {k : ℝ} (hk : 0 < k) : 0 < dispersionAlpha k := by
  rw [dispersionAlpha_apply]
  have h : 0 < Real.arcsin (k / 2) := Real.arcsin_pos.mpr (by linarith)
  linarith

/-- Strict upper bound `dispersionAlpha k < π` for `k < 2`. -/
theorem dispersionAlpha_lt_pi {k : ℝ} (hk : k < 2) : dispersionAlpha k < Real.pi := by
  rw [dispersionAlpha_apply]
  have h : Real.arcsin (k / 2) < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by linarith)
  linarith

/-- Exact half-angle sine identity `sin (α / 2) = k / 2` in the propagating band `[-2, 2]`. -/
theorem sin_dispersionAlpha_div_two {k : ℝ} (hk0 : -2 ≤ k) (hk2 : k ≤ 2) :
    Real.sin (dispersionAlpha k / 2) = k / 2 := by
  rw [dispersionAlpha_apply, mul_div_cancel_left₀ _ (by norm_num)]
  exact Real.sin_arcsin (by linarith) (by linarith)

/-- Positivity of `sin (dispersionAlpha k)` in the open propagating band `(0, 2)`. -/
theorem sin_dispersionAlpha_pos {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) :
    0 < Real.sin (dispersionAlpha k) :=
  Real.sin_pos_of_pos_of_lt_pi (dispersionAlpha_pos hk0) (dispersionAlpha_lt_pi hk2)

/-- Nonvanishing of `sin (dispersionAlpha k)` in the open propagating band `(0, 2)`. -/
theorem sin_dispersionAlpha_ne_zero {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) :
    Real.sin (dispersionAlpha k) ≠ 0 :=
  (sin_dispersionAlpha_pos hk0 hk2).ne'

/-- Sum of opposing dispersion phase exponentials `e^{i α} + e^{-i α} = 2 - k^2`. -/
theorem cexp_dispersionAlpha_add_neg {k : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) :
    Complex.exp (Complex.I * dispersionAlpha k) +
      Complex.exp (-Complex.I * dispersionAlpha k) = 2 - (k : ℂ) ^ 2 := by
  set α := dispersionAlpha k
  have h1 : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have hα : α = 2 * (α / 2) := by ring
    conv_lhs => rw [hα, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (α / 2)]
  have hsin : Real.sin (α / 2) = k / 2 := sin_dispersionAlpha_div_two (by linarith) hk2
  have hre : 2 * Real.cos α = 2 - k ^ 2 := by
    rw [hcos, hsin]
    ring
  calc
    (Real.cos α : ℂ) + Real.sin α * Complex.I +
        ((Real.cos α : ℂ) + (-Real.sin α : ℝ) * Complex.I)
        = ((2 * Real.cos α : ℝ) : ℂ) := by push_cast; ring
    _ = ((2 - k ^ 2 : ℝ) : ℂ) := by rw [hre]
    _ = 2 - (k : ℂ) ^ 2 := by push_cast; ring

/-- Imaginary part of `e^{-i α}` equals `-sin α`. -/
theorem cexp_neg_dispersionAlpha_im (k : ℝ) :
    (Complex.exp (-Complex.I * dispersionAlpha k)).im = -Real.sin (dispersionAlpha k) := by
  have h : -Complex.I * (dispersionAlpha k : ℂ) = ((-dispersionAlpha k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- Non-triviality `e^{i α} ≠ 1` on `(0, 2]`. -/
theorem cexp_dispersionAlpha_ne_one {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 2) :
    Complex.exp (Complex.I * dispersionAlpha k) ≠ 1 := by
  intro h
  have hneg : Complex.exp (-Complex.I * dispersionAlpha k) = 1 := by
    have h1 : -Complex.I * (dispersionAlpha k : ℂ) = -(Complex.I * dispersionAlpha k) := by ring
    rw [h1, Complex.exp_neg, h, inv_one]
  have hsum := cexp_dispersionAlpha_add_neg hk0.le hk2
  rw [h, hneg] at hsum
  have hk0' : ((k ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    calc
      (k : ℂ) ^ 2 = 2 - (1 + 1) := by rw [hsum]; ring
      _ = 0 := by ring
  have hk0'' : k ^ 2 = 0 := Complex.ofReal_eq_zero.mp hk0'
  nlinarith

/-! ## 1D Chain Helmholtz Operator and Plane-Wave Characteristic Equation -/

/-- Discrete 1D chain Helmholtz operator `-2 ψ_j + ψ_{j-1} + ψ_{j+1} + k^2 ψ_j`. -/
def chainHelmholtz (k : ℝ) (ψ : ℤ → ℂ) (j : ℤ) : ℂ :=
  -2 * ψ j + ψ (j - 1) + ψ (j + 1) + (k : ℂ) ^ 2 * ψ j

/-- Definitional unfolding of `chainHelmholtz`. -/
theorem chainHelmholtz_def :
    chainHelmholtz =
      fun (k : ℝ) (ψ : ℤ → ℂ) (j : ℤ) ↦
        -2 * ψ j + ψ (j - 1) + ψ (j + 1) + (k : ℂ) ^ 2 * ψ j := by rfl

/-- Pointwise evaluation of `chainHelmholtz`. -/
@[simp]
theorem chainHelmholtz_apply (k : ℝ) (ψ : ℤ → ℂ) (j : ℤ) :
    chainHelmholtz k ψ j = -2 * ψ j + ψ (j - 1) + ψ (j + 1) + (k : ℂ) ^ 2 * ψ j := by rfl

/-- Substitution of a plane wave `n ↦ e^{i α n}` yields the chain characteristic equation. -/
theorem chainHelmholtz_planeWave_iff (k α : ℝ) (j : ℤ) :
    chainHelmholtz k (fun n ↦ Complex.exp (Complex.I * α * n)) j = 0 ↔
      -2 + Complex.exp (-Complex.I * α) + Complex.exp (Complex.I * α) + (k : ℂ) ^ 2 = 0 := by
  rw [chainHelmholtz_apply]
  have hm : Complex.exp (Complex.I * α * ((j - 1 : ℤ) : ℂ)) =
      Complex.exp (Complex.I * α * j) * Complex.exp (-Complex.I * α) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hp : Complex.exp (Complex.I * α * ((j + 1 : ℤ) : ℂ)) =
      Complex.exp (Complex.I * α * j) * Complex.exp (Complex.I * α) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hm, hp]
  have hfac :
      -2 * Complex.exp (Complex.I * α * j) +
          Complex.exp (Complex.I * α * j) * Complex.exp (-Complex.I * α) +
          Complex.exp (Complex.I * α * j) * Complex.exp (Complex.I * α) +
          (k : ℂ) ^ 2 * Complex.exp (Complex.I * α * j) =
        Complex.exp (Complex.I * α * j) *
          (-2 + Complex.exp (-Complex.I * α) + Complex.exp (Complex.I * α) + (k : ℂ) ^ 2) := by
    ring
  rw [hfac, mul_eq_zero]
  simp [Complex.exp_ne_zero]

/-- Algebraic equivalence between the exponential characteristic equation and
`sin^2(α/2) = k^2/4`. -/
theorem characteristic_eqn_iff_sin_sq (k α : ℝ) :
    -2 + Complex.exp (-Complex.I * α) + Complex.exp (Complex.I * α) + (k : ℂ) ^ 2 = 0 ↔
      Real.sin (α / 2) ^ 2 = k ^ 2 / 4 := by
  have h1 : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := mul_comm _ _
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have hα : α = 2 * (α / 2) := by ring
    conv_lhs => rw [hα, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq (α / 2)]
  have hlhs :
      -2 + ((Real.cos α : ℂ) + (-Real.sin α : ℝ) * Complex.I) +
          ((Real.cos α : ℂ) + Real.sin α * Complex.I) + (k : ℂ) ^ 2 =
        ((-4 * Real.sin (α / 2) ^ 2 + k ^ 2 : ℝ) : ℂ) := by
    calc
      -2 + ((Real.cos α : ℂ) + (-Real.sin α : ℝ) * Complex.I) +
          ((Real.cos α : ℂ) + Real.sin α * Complex.I) + (k : ℂ) ^ 2
          = ((-2 + 2 * Real.cos α + k ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = ((-4 * Real.sin (α / 2) ^ 2 + k ^ 2 : ℝ) : ℂ) := by
          congr 1
          linarith [hcos]
  rw [hlhs, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- Plane waves at `α = dispersionAlpha k` solve the 1D chain Helmholtz equation on `[0, 2]`. -/
theorem chainHelmholtz_dispersionAlpha {k : ℝ} (hk0 : 0 ≤ k) (hk2 : k ≤ 2) (j : ℤ) :
    chainHelmholtz k (fun n ↦ Complex.exp (Complex.I * dispersionAlpha k * n)) j = 0 := by
  rw [chainHelmholtz_planeWave_iff, characteristic_eqn_iff_sin_sq,
    sin_dispersionAlpha_div_two (by linarith) hk2]
  ring

/-! ## Wave-to-Helmholtz Time-Harmonic Separation -/

/-- Time-harmonic wave `u(t) = e^{i k t} ψ` on a finite vertex set `V`. -/
noncomputable def harmonicWave {V : Type*} (k : ℝ) (ψ : V → ℂ) (t : ℝ) : V → ℂ :=
  Complex.exp (Complex.I * k * t) • ψ

/-- Definitional unfolding of `harmonicWave`. -/
theorem harmonicWave_def {V : Type*} :
    (harmonicWave : ℝ → (V → ℂ) → ℝ → V → ℂ) =
      fun (k : ℝ) (ψ : V → ℂ) (t : ℝ) ↦ Complex.exp (Complex.I * k * t) • ψ := by rfl

/-- Pointwise evaluation of `harmonicWave`. -/
@[simp]
theorem harmonicWave_apply {V : Type*} (k : ℝ) (ψ : V → ℂ) (t : ℝ) :
    harmonicWave k ψ t = Complex.exp (Complex.I * k * t) • ψ := by rfl

/-- Separating time and space turns the forced graph wave equation into the graph Helmholtz
equation. -/
theorem waveEquation_harmonic_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) (ψ F : V → ℂ) (t : ℝ) :
    deriv (deriv (harmonicWave k ψ)) t - (-(G.lapMatrix ℂ)) *ᵥ harmonicWave k ψ t =
        -(Complex.exp (Complex.I * k * t) • F) ↔
      (-(G.lapMatrix ℂ)) *ᵥ ψ + ((k : ℂ) ^ 2) • ψ = F := by
  have hd1 : deriv (harmonicWave k ψ) =
      fun s : ℝ ↦ (Complex.exp (Complex.I * k * s) * (Complex.I * k)) • ψ := by
    funext s
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * k * (r : ℂ)) (Complex.I * k) s := by
      have h1 := (hasDerivAt_id s).ofReal_comp
      simpa [mul_one] using h1.const_mul (Complex.I * (k : ℂ))
    have hderiv : HasDerivAt (harmonicWave k ψ)
        ((Complex.exp (Complex.I * k * s) * (Complex.I * k)) • ψ) s := by
      rw [harmonicWave_def]
      exact hlin.cexp.smul_const ψ
    exact hderiv.deriv
  have hd2 : deriv (deriv (harmonicWave k ψ)) t =
      -(Complex.exp (Complex.I * k * t) • (((k : ℂ) ^ 2) • ψ)) := by
    rw [hd1]
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * k * (s : ℂ)) (Complex.I * k) t := by
      have h1 := (hasDerivAt_id t).ofReal_comp
      simpa [mul_one] using h1.const_mul (Complex.I * (k : ℂ))
    have h2 : HasDerivAt
        (fun s : ℝ ↦ (Complex.exp (Complex.I * k * s) * (Complex.I * k)) • ψ)
        ((Complex.exp (Complex.I * k * t) * (Complex.I * k) * (Complex.I * k)) • ψ) t :=
      (hlin.cexp.mul_const (Complex.I * (k : ℂ))).smul_const ψ
    rw [h2.deriv]
    have hcoeff : Complex.exp (Complex.I * k * t) * (Complex.I * k) * (Complex.I * k) =
        -(Complex.exp (Complex.I * k * t) * (k : ℂ) ^ 2) := by
      calc
        Complex.exp (Complex.I * k * t) * (Complex.I * k) * (Complex.I * k)
            = Complex.exp (Complex.I * k * t) * (Complex.I ^ 2 * (k : ℂ) ^ 2) := by ring
        _ = Complex.exp (Complex.I * k * t) * (-1 * (k : ℂ) ^ 2) := by rw [Complex.I_sq]
        _ = -(Complex.exp (Complex.I * k * t) * (k : ℂ) ^ 2) := by ring
    rw [hcoeff, neg_smul, smul_smul]
  rw [hd2, harmonicWave_apply, Matrix.mulVec_smul]
  set c := Complex.exp (Complex.I * k * t)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hlhs : -(c • ((k : ℂ) ^ 2 • ψ)) - c • ((-(G.lapMatrix ℂ)) *ᵥ ψ) =
      -(c • ((-(G.lapMatrix ℂ)) *ᵥ ψ + ((k : ℂ) ^ 2) • ψ)) := by
    rw [smul_add]
    abel
  rw [hlhs, neg_inj]
  constructor
  · intro h
    ext v
    have hv := congr_fun h v
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    exact mul_left_cancel₀ hc hv
  · intro h
    rw [h]

/-- Unforced time-harmonic separation on a finite graph. -/
theorem waveEquation_zero_harmonic_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) (ψ : V → ℂ) (t : ℝ) :
    deriv (deriv (harmonicWave k ψ)) t - (-(G.lapMatrix ℂ)) *ᵥ harmonicWave k ψ t = 0 ↔
      (-(G.lapMatrix ℂ)) *ᵥ ψ + ((k : ℂ) ^ 2) • ψ = 0 := by
  simpa using waveEquation_harmonic_iff G k ψ 0 t

/-! ## Lead Boundary Conditions -/

/-- Wavefunction at lead interface nodes (`j = 0`): `ψ_0 = a + b`. -/
def leadPsi0 {L : Type*} (a b : L → ℂ) : L → ℂ :=
  a + b

/-- Wavefunction at first interior lead nodes (`j = 1`): `ψ_1 = e^{-i α} a + e^{i α} b`. -/
noncomputable def leadPsi1 {L : Type*} (α : ℝ) (a b : L → ℂ) : L → ℂ :=
  Complex.exp (-Complex.I * α) • a + Complex.exp (Complex.I * α) • b

/-- Definitional unfolding of `leadPsi0`. -/
theorem leadPsi0_def {L : Type*} :
    (leadPsi0 : (L → ℂ) → (L → ℂ) → L → ℂ) = fun a b ↦ a + b := by rfl

/-- Pointwise evaluation of `leadPsi0`. -/
@[simp]
theorem leadPsi0_apply {L : Type*} (a b : L → ℂ) (l : L) :
    leadPsi0 a b l = a l + b l := by rfl

/-- Definitional unfolding of `leadPsi1`. -/
theorem leadPsi1_def {L : Type*} :
    (leadPsi1 : ℝ → (L → ℂ) → (L → ℂ) → L → ℂ) =
      fun (α : ℝ) (a b : L → ℂ) ↦
        Complex.exp (-Complex.I * α) • a + Complex.exp (Complex.I * α) • b := by rfl

/-- Pointwise evaluation of `leadPsi1`. -/
@[simp]
theorem leadPsi1_apply {L : Type*} (α : ℝ) (a b : L → ℂ) (l : L) :
    leadPsi1 α a b l =
      Complex.exp (-Complex.I * α) * a l + Complex.exp (Complex.I * α) * b l := by rfl

/-- Dirichlet boundary condition `ψ_0 = 0` holds iff `b = -a`. -/
theorem dirichlet_reflection_iff {L : Type*} (a b : L → ℂ) :
    leadPsi0 a b = 0 ↔ b = -a := by
  rw [leadPsi0_def]
  constructor
  · intro h
    ext l
    have hl := congr_fun h l
    simp only [Pi.add_apply, Pi.zero_apply] at hl
    simp only [Pi.neg_apply]
    linear_combination hl
  · intro h
    rw [h]
    abel

/-- Neumann boundary condition `ψ_0 = ψ_1` holds iff `b = e^{-i α(k)} a` for `0 < k ≤ 2`. -/
theorem neumann_reflection_iff {L : Type*} {k : ℝ} (hk0 : 0 < k) (hk2 : k ≤ 2)
    (a b : L → ℂ) :
    leadPsi0 a b = leadPsi1 (dispersionAlpha k) a b ↔
      b = Complex.exp (-Complex.I * dispersionAlpha k) • a := by
  set α := dispersionAlpha k
  have hne : 1 - Complex.exp (Complex.I * α) ≠ 0 :=
    sub_ne_zero.mpr (cexp_dispersionAlpha_ne_one hk0 hk2).symm
  have hexp : Complex.exp (-Complex.I * α) * Complex.exp (Complex.I * α) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [leadPsi0_def, leadPsi1_def]
  constructor
  · intro h
    ext l
    have hl := congr_fun h l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢
    have hmul : (1 - Complex.exp (Complex.I * α)) * b l =
        (1 - Complex.exp (Complex.I * α)) * (Complex.exp (-Complex.I * α) * a l) := by
      calc
        (1 - Complex.exp (Complex.I * α)) * b l
            = (a l + b l) - a l - Complex.exp (Complex.I * α) * b l := by ring
        _ = (Complex.exp (-Complex.I * α) * a l + Complex.exp (Complex.I * α) * b l) -
              a l - Complex.exp (Complex.I * α) * b l := by rw [hl]
        _ = (Complex.exp (-Complex.I * α) - 1) * a l := by ring
        _ = (Complex.exp (-Complex.I * α) -
              Complex.exp (-Complex.I * α) * Complex.exp (Complex.I * α)) * a l := by rw [hexp]
        _ = (1 - Complex.exp (Complex.I * α)) * (Complex.exp (-Complex.I * α) * a l) := by ring
    exact mul_left_cancel₀ hne hmul
  · intro h
    rw [h]
    ext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a l + Complex.exp (-Complex.I * α) * a l
          = Complex.exp (-Complex.I * α) * a l +
              (Complex.exp (-Complex.I * α) * Complex.exp (Complex.I * α)) * a l := by
            rw [hexp, one_mul, add_comm]
      _ = Complex.exp (-Complex.I * α) * a l +
            Complex.exp (Complex.I * α) * (Complex.exp (-Complex.I * α) * a l) := by ring

/-- Counterexample refuting the paper's sign-inverted Neumann formula `b = e^{i α(k)} a`. -/
theorem neumann_paper_formula_false :
    ∃ (k : ℝ), k ∈ Set.Ioo 0 2 ∧ ∃ (a : Fin 1 → ℂ),
      leadPsi0 a (Complex.exp (Complex.I * dispersionAlpha k) • a) ≠
        leadPsi1 (dispersionAlpha k) a (Complex.exp (Complex.I * dispersionAlpha k) • a) := by
  refine ⟨1, ⟨by norm_num, by norm_num⟩, fun _ ↦ 1, ?_⟩
  intro h
  have hrefl := (neumann_reflection_iff (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
    (fun _ ↦ 1) (Complex.exp (Complex.I * dispersionAlpha 1) • fun _ ↦ 1)).mp h
  have h0 := congr_fun hrefl 0
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h0
  have him : (Complex.exp (Complex.I * dispersionAlpha 1)).im =
      (Complex.exp (-Complex.I * dispersionAlpha 1)).im := congrArg Complex.im h0
  have hpos :
      (Complex.exp (Complex.I * dispersionAlpha 1)).im = Real.sin (dispersionAlpha 1) := by
    have hmul : Complex.I * (dispersionAlpha 1 : ℂ) = (dispersionAlpha 1 : ℂ) * Complex.I :=
      mul_comm _ _
    rw [hmul, Complex.exp_ofReal_mul_I_im]
  rw [hpos, cexp_neg_dispersionAlpha_im] at him
  have hsin : Real.sin (dispersionAlpha 1) = 0 := by linarith
  exact sin_dispersionAlpha_ne_zero (by norm_num) (by norm_num) hsin

end Papers.arxiv_2508_20781
