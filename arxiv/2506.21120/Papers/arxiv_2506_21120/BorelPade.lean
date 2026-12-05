module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.InnerTransseries
public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation
public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Borel-Padé Conformal Map, Antipodal Late-Order Symmetry, and Stokes Matching

This module formalizes the Borel transforms, antipodal late-order cancellation analysis,
modified half-integer Borel transform, parabolic conformal mapping converting the square-root
branch point into a simple pole, Baker Padé residue extraction, exact Stokes-constant matching
`S₁ = 2π i Λ(μ)`, and disproofs of the source discrepancies in lines 505 and 556 of Section 4 of
Lustri, Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `borelTransformSeries`, `borelTransformSeries_one_eq_borelTransformℂ`: Gamma-weighted Borel
  transform matching `Asymptotics.borelTransformℂ` at `ν₀ = 1` (`\eqref{eq:Borel-sing-simple}`).
- `lateOrder_antipodal_sum`, `lateOrder_antipodal_sum_eq_zero_iff`,
  `line505_antipodal_sign_discrepancy`: antipodal late-order sum identity and proof that even
  `d = ν₀ - ν₁ = 4` forces `S_{1,+} = S_{1,-}`, refuting line 505's printed `S_{1,+} = -S_{1,-}`.
- `halfBorelSeriesPower`, `halfBorelTransformSeries`, `halfBorelTransformSeries_one_neg_three`:
  half-integer Borel transform `\eqref{eq:halfborel}` producing the `ζ^{7/2}` prefactor at
  `ν₀ = 1, ν₁ = -3` (line 523).
- `borelConformalMap`, `conformal_sqrt_branch_to_simple_pole`, `pade_center_sub_im_neg`,
  `conformal_sqrt_branch_at_pade_center`: parabolic conformal map `ζ = A₁ - (ξ - A₁)²`, branch
  selection `√(ζ - A₁) = i(ξ - A₁)` on `(ξ - A₁).im < 0`, verification that the Padé center
  `ξc = A₁ - √A₁` at `A₁ = 2π i` lies in this sector, and conversion of `1 / √(ζ - A₁)` to
  `-i / (ξ - A₁)` (`\eqref{eq:borel-conformal-map}`–`\eqref{eq:simplepole}`, lines 543–554).
- `residue_simple_pole_stokes`, `residue_polynomial_div_simple_root`,
  `residue_bakerPade_at_singularity`, `stokes_constant_from_bakerPade`,
  `line556_printed_sign_discrepancy`: residue extraction from diagonal Baker Padé approximants
  (`PowerSeries.IsBakerPadeApprox`) via `TauCeti.Contour.residue` and refutation of line 556's
  `+` sign against `-(2i Γ(1/2) / a₀^{(1)}) Res`.
- `stokes_constant_matching`: exact Stokes-constant matching `S₁ = 2π i Λ(μ)` (lines 571–575).

## Source correspondence

- `Main_ArXiv.tex`, Section 4 (`\eqref{eq:Borel-sing-simple}`–
  `\eqref{eq:simplepole}`, lines 471–576).

## Formalization notes

- In `Main_ArXiv.tex` line 505, `S_{1,+} = -S_{1,-}` is printed alongside `S_{2,+} = -S_{2,-}`;
  because `ν₀ - ν₁ = 4` is even whereas `ν₀ - ν₂ = 1` is odd, vanishing of `a_{2j+1}^{(0)}` and
  line 508 require `S_{1,+} = S_{1,-}` and `S_{2,+} = -S_{2,-}`.
- In `Main_ArXiv.tex` line 556, the Stokes constant formula writes `+ (2i Γ(1/2) / a₀^{(0)}) Res`
  instead of `-(2i Γ(1/2) / a₀^{(1)}) Res` relative to `\eqref{eq:simplepole}` (line 547, where
  `β₁` is also printed for `ν₁`).
-/

namespace Papers.arxiv_2506_21120

public section

/-- Gamma-weighted Borel transform series `∑_{ℓ=0}^∞ (a_ℓ / Γ(ν₀ + ℓ)) ζ^ℓ`
(`\eqref{eq:Borel-sing-simple}`, line 473). -/
noncomputable def borelTransformSeries (a : ℕ → ℂ) (ν₀ : ℂ) (ζ : ℂ) : ℂ :=
  ∑' l : ℕ, (a l / Complex.Gamma (ν₀ + (l : ℂ))) * ζ ^ l

theorem borelTransformSeries_def (a : ℕ → ℂ) (ν₀ : ℂ) :
    borelTransformSeries a ν₀ =
      fun ζ ↦ ∑' l : ℕ, (a l / Complex.Gamma (ν₀ + (l : ℂ))) * ζ ^ l := by
  ext ζ; rw [borelTransformSeries]

theorem borelTransformSeries_apply (a : ℕ → ℂ) (ν₀ : ℂ) (ζ : ℂ) :
    borelTransformSeries a ν₀ ζ = ∑' l : ℕ, (a l / Complex.Gamma (ν₀ + (l : ℂ))) * ζ ^ l := by
  rw [borelTransformSeries]

/-- At `ν₀ = 1`, `borelTransformSeries a 1 ζ` agrees with `Asymptotics.borelTransformℂ a ζ`. -/
theorem borelTransformSeries_one_eq_borelTransformℂ (a : ℕ → ℂ) (ζ : ℂ) :
    borelTransformSeries a 1 ζ = Asymptotics.borelTransformℂ a ζ := by
  rw [borelTransformSeries_apply, Asymptotics.borelTransformℂ_apply]
  refine tsum_congr fun l ↦ ?_
  have hgam : Complex.Gamma (1 + (l : ℂ)) = (l.factorial : ℂ) := by
    rw [add_comm]
    exact Complex.Gamma_nat_eq_factorial l
  rw [hgam]
  ring

/-- Antipodal late-order contribution identity (clarifying lines 505–509): for antipodal
singulants `A_- = -A_+` (`A_+ ≠ 0`) and parity-symmetric coefficients `a_- k = (-1)^k a_+ k`,
canceling odd `ℓ = 2j + 1` terms and doubling even `ℓ = 2j` terms requires `S_+ = S_-` when
the offset `d = ν₀ - νᵢ` is even (such as `ν₀ - ν₁ = 4`), and `S_+ = -S_-` when `d` is odd
(such as `ν₀ - ν₂ = 1`). -/
theorem lateOrder_antipodal_sum {A Splus Sminus a : ℂ} (hA : A ≠ 0) (d l k : ℕ) :
    (Splus / A ^ (l + d)) * (a * A ^ k) +
      (Sminus / (-A) ^ (l + d)) * (((-1 : ℂ) ^ k * a) * (-A) ^ k) =
      ((Splus + (-1 : ℂ) ^ (l + d) * Sminus) / A ^ (l + d)) * (a * A ^ k) := by
  have hAk : (-A) ^ k = (-1 : ℂ) ^ k * A ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  have hAld : (-A) ^ (l + d) = (-1 : ℂ) ^ (l + d) * A ^ (l + d) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hkk : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul]; exact Even.neg_one_pow ⟨k, by ring⟩
  have hld2 : (-1 : ℂ) ^ (l + d) * (-1 : ℂ) ^ (l + d) = 1 := by
    rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨l + d, by ring⟩
  have hAld_ne : A ^ (l + d) ≠ 0 := pow_ne_zero _ hA
  have hsign_ne : (-1 : ℂ) ^ (l + d) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hAk, hAld]
  field_simp
  calc
    a * (Splus * (-1 : ℂ) ^ (l + d) + Sminus * ((-1 : ℂ) ^ k) ^ 2) =
      a * (Splus * (-1 : ℂ) ^ (l + d) +
        Sminus * ((-1 : ℂ) ^ (l + d) * (-1 : ℂ) ^ (l + d))) := by rw [hkk, hld2]
    _ = a * (-1 : ℂ) ^ (l + d) * (Splus + Sminus * (-1 : ℂ) ^ (l + d)) := by ring

/-- Equivalence for vanishing of the antipodal late-order sum when `A ≠ 0` and `a ≠ 0`
(lines 505–509). -/
theorem lateOrder_antipodal_sum_eq_zero_iff {A Splus Sminus a : ℂ} (hA : A ≠ 0) (ha : a ≠ 0)
    (d l k : ℕ) :
    (Splus / A ^ (l + d)) * (a * A ^ k) +
      (Sminus / (-A) ^ (l + d)) * (((-1 : ℂ) ^ k * a) * (-A) ^ k) = 0 ↔
      Splus + (-1 : ℂ) ^ (l + d) * Sminus = 0 := by
  rw [lateOrder_antipodal_sum hA d l k, mul_eq_zero,
    or_iff_left (mul_ne_zero ha (pow_ne_zero k hA)),
    div_eq_zero_iff, or_iff_left (pow_ne_zero (l + d) hA)]

/-- Refutation of line 505's printed relation `S_{1,+} = -S_{1,-}`: whenever `d = ν₀ - ν₁` is even
(such as `d = 4` for `ν₀ = 1, ν₁ = -3`), `Splus = -Sminus` with `Splus ≠ 0`, `A ≠ 0`, `a ≠ 0`,
and `l` odd (`a_{2j+1}^{(0)} = 0`), the antipodal late-order sum evaluates to
`(2 * Splus / A ^ (l + d)) * (a * A ^ k) ≠ 0` instead of canceling. -/
theorem line505_antipodal_sign_discrepancy {A Splus Sminus a : ℂ} (hA : A ≠ 0) (ha : a ≠ 0)
    {d l : ℕ} (k : ℕ) (hd : Even d) (hl : Odd l) (hS : Splus = -Sminus) (hS_ne : Splus ≠ 0) :
    (Splus / A ^ (l + d)) * (a * A ^ k) +
      (Sminus / (-A) ^ (l + d)) * (((-1 : ℂ) ^ k * a) * (-A) ^ k) =
      (2 * Splus / A ^ (l + d)) * (a * A ^ k) ∧
    (Splus / A ^ (l + d)) * (a * A ^ k) +
      (Sminus / (-A) ^ (l + d)) * (((-1 : ℂ) ^ k * a) * (-A) ^ k) ≠ 0 := by
  have hsign : (-1 : ℂ) ^ (l + d) = -1 := by
    rw [pow_add, hl.neg_one_pow, hd.neg_one_pow, mul_one]
  have hSm : Sminus = -Splus := by linear_combination hS
  have hcomb : Splus + (-1 : ℂ) ^ (l + d) * Sminus = 2 * Splus := by
    rw [hsign, hSm]; ring
  have hsum : (Splus / A ^ (l + d)) * (a * A ^ k) +
      (Sminus / (-A) ^ (l + d)) * (((-1 : ℂ) ^ k * a) * (-A) ^ k) =
      (2 * Splus / A ^ (l + d)) * (a * A ^ k) := by
    rw [lateOrder_antipodal_sum hA d l k, hcomb]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hS_ne) (pow_ne_zero _ hA))
    (mul_ne_zero ha (pow_ne_zero _ hA))

/-- Specialization of `line505_antipodal_sign_discrepancy` to the exact `A_{1,±}` offset
`d = ν₀ - ν₁ = 4` (lines 505, 508). -/
theorem line505_antipodal_sign_discrepancy_four {A Splus Sminus a : ℂ} (hA : A ≠ 0) (ha : a ≠ 0)
    {l : ℕ} (k : ℕ) (hl : Odd l) (hS : Splus = -Sminus) (hS_ne : Splus ≠ 0) :
    (Splus / A ^ (l + 4)) * (a * A ^ k) +
      (Sminus / (-A) ^ (l + 4)) * (((-1 : ℂ) ^ k * a) * (-A) ^ k) =
      (2 * Splus / A ^ (l + 4)) * (a * A ^ k) ∧
    (Splus / A ^ (l + 4)) * (a * A ^ k) +
      (Sminus / (-A) ^ (l + 4)) * (((-1 : ℂ) ^ k * a) * (-A) ^ k) ≠ 0 :=
  line505_antipodal_sign_discrepancy hA ha k ⟨2, rfl⟩ hl hS hS_ne

/-- Analytic power series factor of the half-integer Borel transform
`∑_{ℓ=0}^∞ (a_ℓ / Γ(ℓ + ν₀ - ν₁ + 1/2)) ζ^ℓ` (`\eqref{eq:halfborel}`, line 523). -/
noncomputable def halfBorelSeriesPower (a : ℕ → ℂ) (ν₀ ν₁ ζ : ℂ) : ℂ :=
  ∑' l : ℕ, (a l / Complex.Gamma (ν₀ - ν₁ + 1 / 2 + (l : ℂ))) * ζ ^ l

theorem halfBorelSeriesPower_def (a : ℕ → ℂ) (ν₀ ν₁ : ℂ) :
    halfBorelSeriesPower a ν₀ ν₁ =
      fun ζ ↦ ∑' l : ℕ, (a l / Complex.Gamma (ν₀ - ν₁ + 1 / 2 + (l : ℂ))) * ζ ^ l := by
  ext ζ; rw [halfBorelSeriesPower]

theorem halfBorelSeriesPower_apply (a : ℕ → ℂ) (ν₀ ν₁ ζ : ℂ) :
    halfBorelSeriesPower a ν₀ ν₁ ζ =
      ∑' l : ℕ, (a l / Complex.Gamma (ν₀ - ν₁ + 1 / 2 + (l : ℂ))) * ζ ^ l := by
  rw [halfBorelSeriesPower]

/-- Half-integer Borel transform `ζ^{ν₀ - ν₁ - 1/2} ∑_{ℓ=0}^∞ (a_ℓ / Γ(ℓ + ν₀ - ν₁ + 1/2)) ζ^ℓ`
converting the logarithmic cut into a square-root branch cut (`\eqref{eq:halfborel}`, line 523). -/
noncomputable def halfBorelTransformSeries (a : ℕ → ℂ) (ν₀ ν₁ ζ : ℂ) : ℂ :=
  ζ ^ (ν₀ - ν₁ - 1 / 2) * halfBorelSeriesPower a ν₀ ν₁ ζ

theorem halfBorelTransformSeries_def (a : ℕ → ℂ) (ν₀ ν₁ : ℂ) :
    halfBorelTransformSeries a ν₀ ν₁ =
      fun ζ ↦ ζ ^ (ν₀ - ν₁ - 1 / 2) * halfBorelSeriesPower a ν₀ ν₁ ζ := by
  ext ζ; rw [halfBorelTransformSeries]

theorem halfBorelTransformSeries_apply (a : ℕ → ℂ) (ν₀ ν₁ ζ : ℂ) :
    halfBorelTransformSeries a ν₀ ν₁ ζ =
      ζ ^ (ν₀ - ν₁ - 1 / 2) *
        ∑' l : ℕ, (a l / Complex.Gamma (ν₀ - ν₁ + 1 / 2 + (l : ℂ))) * ζ ^ l := by
  rw [halfBorelTransformSeries, halfBorelSeriesPower_apply]

/-- At `ν₀ = 1` and `ν₁ = -3`, `halfBorelTransformSeries` acquires the `ζ^{7/2}` prefactor matching
`\eqref{eq:halfborel}` (line 523). -/
theorem halfBorelTransformSeries_one_neg_three (a : ℕ → ℂ) (ζ : ℂ) :
    halfBorelTransformSeries a 1 (-3) ζ =
      ζ ^ ((7 / 2 : ℝ) : ℂ) *
        ∑' l : ℕ, (a l / Complex.Gamma ((l : ℂ) + (9 / 2 : ℝ))) * ζ ^ l := by
  rw [halfBorelTransformSeries_apply]
  congr 1
  · congr 1; push_cast; ring
  · refine tsum_congr fun l ↦ ?_
    congr 2; congr 1; push_cast; ring

/-- Parabolic conformal mapping `ζ = A₁ - (ξ - A₁)²` transforming the square-root branch cut
at `ζ = A₁` into a simple pole at `ξ = A₁` (`\eqref{eq:borel-conformal-map}`, line 543). -/
def borelConformalMap (A₁ ξ : ℂ) : ℂ :=
  A₁ - (ξ - A₁) ^ 2

theorem borelConformalMap_def (A₁ : ℂ) :
    borelConformalMap A₁ = fun ξ ↦ A₁ - (ξ - A₁) ^ 2 := by
  ext ξ; rw [borelConformalMap]

theorem borelConformalMap_apply (A₁ ξ : ℂ) :
    borelConformalMap A₁ ξ = A₁ - (ξ - A₁) ^ 2 := by
  rw [borelConformalMap]

theorem borelConformalMap_self (A₁ : ℂ) :
    borelConformalMap A₁ A₁ = A₁ := by
  simp [borelConformalMap_apply]

theorem borelConformalMap_sub_self (A₁ ξ : ℂ) :
    borelConformalMap A₁ ξ - A₁ = -((ξ - A₁) ^ 2) := by
  simp [borelConformalMap_apply]

/-- The Padé expansion center `ξ = A₁ - √A₁` maps to the Borel origin `ζ = 0` (line 554). -/
theorem borelConformalMap_at_sub_sqrt (A₁ : ℂ) :
    borelConformalMap A₁ (A₁ - Complex.sqrt A₁) = 0 := by
  simp only [borelConformalMap_apply, sub_sub_cancel_left, neg_sq, Complex.sq_sqrt, sub_self]

/-- On the sector `(ξ - A₁).im < 0`, the principal square root satisfies
`√(ζ - A₁) = i (ξ - A₁)` under `ζ = borelConformalMap A₁ ξ`, converting the inverse square-root
singularity `-(S₁ / 2) (1 / √(ζ - A₁)) (a₀^{(1)} / Γ(1/2))` into the simple pole
`-(S₁ / (2i)) (a₀^{(1)} / Γ(1/2)) / (ξ - A₁)` (`\eqref{eq:simplepole}`, line 547). -/
theorem conformal_sqrt_branch_to_simple_pole {A₁ ξ S₁ a₀₁ : ℂ} (him : (ξ - A₁).im < 0) :
    Complex.sqrt (borelConformalMap A₁ ξ - A₁) = Complex.I * (ξ - A₁) ∧
      1 / Complex.sqrt (borelConformalMap A₁ ξ - A₁) = -Complex.I / (ξ - A₁) ∧
      -(S₁ / 2) * (1 / Complex.sqrt (borelConformalMap A₁ ξ - A₁)) *
          (a₀₁ / Complex.Gamma (1 / 2)) =
        -(S₁ / (2 * Complex.I)) * (a₀₁ / Complex.Gamma (1 / 2)) / (ξ - A₁) := by
  have hsq : Complex.sqrt (borelConformalMap A₁ ξ - A₁) ^ 2 = (Complex.I * (ξ - A₁)) ^ 2 := by
    rw [Complex.sq_sqrt, borelConformalMap_sub_self, mul_pow, Complex.I_sq]; ring
  have hfac : (Complex.sqrt (borelConformalMap A₁ ξ - A₁) - Complex.I * (ξ - A₁)) *
      (Complex.sqrt (borelConformalMap A₁ ξ - A₁) + Complex.I * (ξ - A₁)) = 0 := by
    linear_combination hsq
  have hre_pos : 0 < (Complex.I * (ξ - A₁)).re := by
    simpa [Complex.mul_re] using neg_pos.mpr him
  have hbranch : Complex.sqrt (borelConformalMap A₁ ξ - A₁) = Complex.I * (ξ - A₁) := by
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hre_eq :
          (Complex.sqrt (borelConformalMap A₁ ξ - A₁)).re = -(Complex.I * (ξ - A₁)).re := by
        have h := congrArg Complex.re (eq_neg_of_add_eq_zero_left hadd)
        simpa using h
      linarith [Complex.sqrt_re_nonneg (borelConformalMap A₁ ξ - A₁)]
  have hxi_ne : ξ - A₁ ≠ 0 := fun h0 ↦ by
    have h0' := congrArg Complex.im h0
    simp only [Complex.zero_im] at h0'
    linarith
  have hinv : 1 / Complex.sqrt (borelConformalMap A₁ ξ - A₁) = -Complex.I / (ξ - A₁) := by
    rw [hbranch]
    field_simp
    rw [Complex.I_sq]
    ring
  refine ⟨hbranch, hinv, ?_⟩
  rw [hinv]
  field_simp
  rw [Complex.I_sq]
  ring

/-- For `A₁ = 2π i`, the Padé expansion center `ξc = A₁ - √A₁` satisfies
`(ξc - A₁).im = -(√(2π i)).im < 0`, placing `ξc` in the branch sector of
`conformal_sqrt_branch_to_simple_pole` (line 554). -/
theorem pade_center_sub_im_neg :
    let A₁ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    let ξc : ℂ := A₁ - Complex.sqrt A₁
    (ξc - A₁).im = -(Complex.sqrt (2 * (Real.pi : ℂ) * Complex.I)).im ∧ (ξc - A₁).im < 0 := by
  intro A₁ ξc
  have him : (ξc - A₁).im = -(Complex.sqrt A₁).im := by
    simp [ξc, sub_sub_cancel_left]
  refine ⟨him, ?_⟩
  have hpi_im : A₁.im = 2 * Real.pi := by
    rw [show A₁ = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by dsimp [A₁]; push_cast; ring]
    simp
  have hA1_im : 0 ≤ A₁.im := by linarith [Real.pi_pos]
  have hsqrt_im_nonneg : 0 ≤ (Complex.sqrt A₁).im := Complex.sqrt_im_nonneg hA1_im
  have hsqrt_im_ne : (Complex.sqrt A₁).im ≠ 0 := by
    intro him0
    have hsq_im := congrArg Complex.im (Complex.sq_sqrt A₁)
    rw [sq, Complex.mul_im, him0] at hsq_im
    simp only [mul_zero, zero_mul, add_zero] at hsq_im
    linarith [Real.pi_pos]
  have hsqrt_im_pos : 0 < (Complex.sqrt A₁).im :=
    lt_of_le_of_ne hsqrt_im_nonneg hsqrt_im_ne.symm
  linarith

/-- Specialization of `conformal_sqrt_branch_to_simple_pole` to `A₁ = 2π i` and the Padé
expansion center `ξc = A₁ - √A₁` (lines 547, 554). -/
theorem conformal_sqrt_branch_at_pade_center (S₁ a₀₁ : ℂ) :
    let A₁ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    let ξc : ℂ := A₁ - Complex.sqrt A₁
    Complex.sqrt (borelConformalMap A₁ ξc - A₁) = Complex.I * (ξc - A₁) ∧
      1 / Complex.sqrt (borelConformalMap A₁ ξc - A₁) = -Complex.I / (ξc - A₁) ∧
      -(S₁ / 2) * (1 / Complex.sqrt (borelConformalMap A₁ ξc - A₁)) *
          (a₀₁ / Complex.Gamma (1 / 2)) =
        -(S₁ / (2 * Complex.I)) * (a₀₁ / Complex.Gamma (1 / 2)) / (ξc - A₁) :=
  conformal_sqrt_branch_to_simple_pole pade_center_sub_im_neg.2

/-- Residue extraction of the Stokes constant `S₁` from the conformally-mapped simple pole
`f(ξ) = g(ξ) - (S₁ / (2i)) (a₀₁ / Γ(1/2)) / (ξ - A₁)` (`\eqref{eq:simplepole}`, lines 547, 556). -/
theorem residue_simple_pole_stokes {f g : ℂ → ℂ} {S₁ a₀₁ A₁ : ℂ}
    (hg : AnalyticAt ℂ g A₁)
    (hf : ∀ᶠ ξ in nhdsWithin A₁ {A₁}ᶜ,
      f ξ = g ξ - (S₁ / (2 * Complex.I)) * (a₀₁ / Complex.Gamma (1 / 2)) / (ξ - A₁)) :
    (2 * Complex.I * Complex.Gamma (1 / 2) / a₀₁) * TauCeti.Contour.residue f A₁ =
      if a₀₁ = 0 then 0 else -S₁ := by
  let c : ℂ := -((S₁ / (2 * Complex.I)) * (a₀₁ / Complex.Gamma (1 / 2)))
  have hres : TauCeti.Contour.residue f A₁ = c := by
    let ha : Fin 1 → ℂ := fun _ ↦ c
    have hf' : ∀ᶠ ξ in nhdsWithin A₁ {A₁}ᶜ,
        f ξ = g ξ + ∑ k : Fin 1, ha k / (ξ - A₁) ^ (k.val + 1) := by
      filter_upwards [hf] with ξ hξ
      rw [hξ]; simp [ha, c]; ring
    exact (TauCeti.Contour.residue_of_laurent_expansion hg hf').trans (by simp [ha])
  rw [hres]
  by_cases ha0 : a₀₁ = 0
  · simp [ha0, c]
  · simp only [ha0, ↓reduceIte, c]
    have hgam : Complex.Gamma (1 / 2 : ℂ) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by norm_num)
    field_simp

/-- Disproof of the sign in line 556 of `Main_ArXiv.tex`: relative to `\eqref{eq:simplepole}`
(line 547), `+ (2i Γ(1/2) / a₀^{(1)}) Res_{ξ=A₁}` evaluates to `-S₁`, disagreeing with
`-(2i Γ(1/2) / a₀^{(1)}) Res_{ξ=A₁} = S₁` whenever `a₀^{(1)} ≠ 0` and `S₁ ≠ 0`. -/
theorem line556_printed_sign_discrepancy {f g : ℂ → ℂ} {S₁ a₀₁ A₁ : ℂ}
    (hg : AnalyticAt ℂ g A₁)
    (hf : ∀ᶠ ξ in nhdsWithin A₁ {A₁}ᶜ,
      f ξ = g ξ - (S₁ / (2 * Complex.I)) * (a₀₁ / Complex.Gamma (1 / 2)) / (ξ - A₁))
    (ha₀₁ : a₀₁ ≠ 0) (hS₁ : S₁ ≠ 0) :
    (2 * Complex.I * Complex.Gamma (1 / 2) / a₀₁) * TauCeti.Contour.residue f A₁ = -S₁ ∧
      -(2 * Complex.I * Complex.Gamma (1 / 2) / a₀₁) * TauCeti.Contour.residue f A₁ = S₁ ∧
      (2 * Complex.I * Complex.Gamma (1 / 2) / a₀₁) * TauCeti.Contour.residue f A₁ ≠ S₁ := by
  have hpos := residue_simple_pole_stokes hg hf
  simp only [ha₀₁, ↓reduceIte] at hpos
  refine ⟨hpos, by rw [neg_mul, hpos, neg_neg], ?_⟩
  rw [hpos]
  intro heq
  apply hS₁
  linear_combination -heq / 2

/-- Residue of a rational function `ξ ↦ P(ξ - ξc) / Q(ξ - ξc)` at a simple root `ξ₀` of `Q`
equals `P(ξ₀) / Q'(ξ₀)` (`TauCeti.Contour.residue`). -/
theorem residue_polynomial_div_simple_root (P Q : Polynomial ℂ) {ξc ξ₀ : ℂ}
    (hroot : Q.IsRoot ξ₀) (hderiv : Q.derivative.eval ξ₀ ≠ 0) :
    TauCeti.Contour.residue (fun ξ : ℂ ↦ P.eval (ξ - ξc) / Q.eval (ξ - ξc)) (ξc + ξ₀) =
      P.eval ξ₀ / Q.derivative.eval ξ₀ := by
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hderiv_eq : Q.derivative.eval ξ₀ = Q₁.eval ξ₀ := by
    have hd : Q.derivative = Q₁ + (Polynomial.X - Polynomial.C ξ₀) * Q₁.derivative := by
      rw [hQ₁, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, add_comm]
    rw [hd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero]
  have hQ₁_ne : Q₁.eval ξ₀ ≠ 0 := hderiv_eq ▸ hderiv
  let g : ℂ → ℂ := fun ξ ↦ P.eval (ξ - ξc) / Q₁.eval (ξ - ξc)
  have hsub_an : AnalyticAt ℂ (fun ξ : ℂ ↦ ξ - ξc) (ξc + ξ₀) :=
    analyticAt_id.sub analyticAt_const
  have hP_an : AnalyticAt ℂ (fun ξ : ℂ ↦ P.eval (ξ - ξc)) (ξc + ξ₀) := by
    simpa [Polynomial.aeval_def] using hsub_an.aeval_polynomial P
  have hQ₁_an : AnalyticAt ℂ (fun ξ : ℂ ↦ Q₁.eval (ξ - ξc)) (ξc + ξ₀) := by
    simpa [Polynomial.aeval_def] using hsub_an.aeval_polynomial Q₁
  have hg_an : AnalyticAt ℂ g (ξc + ξ₀) := by
    refine hP_an.div hQ₁_an ?_
    simpa using hQ₁_ne
  have hfun_eq : (fun ξ : ℂ ↦ P.eval (ξ - ξc) / Q.eval (ξ - ξc)) =
      fun ξ ↦ g ξ / (ξ - (ξc + ξ₀)) := by
    ext ξ
    have hq_eval : Q.eval (ξ - ξc) = (ξ - (ξc + ξ₀)) * Q₁.eval (ξ - ξc) := by
      rw [hQ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hq_eval]
    dsimp [g]
    exact div_mul_eq_div_div_swap _ _ _
  rw [hfun_eq]
  have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0
  simp only [zero_add, pow_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hres
  rw [hres]
  dsimp [g]
  simp [hderiv_eq]

/-- For any Baker Padé approximant `(P, Q)` (`PowerSeries.IsBakerPadeApprox f m n P Q`) centered
at `ξc = A₁ - √A₁`, a simple root of `Q` at `ξ₀ = √A₁` necessarily avoids `0` and has residue
`P(√A₁) / Q'(√A₁)` at `ξ = A₁` (line 556). -/
theorem residue_bakerPade_at_singularity {f : PowerSeries ℂ} {m n : ℕ} {P Q : Polynomial ℂ}
    {A₁ : ℂ} (hPade : PowerSeries.IsBakerPadeApprox f m n P Q)
    (hroot : Q.IsRoot (Complex.sqrt A₁))
    (hderiv : Q.derivative.eval (Complex.sqrt A₁) ≠ 0) :
    Complex.sqrt A₁ ≠ 0 ∧
      TauCeti.Contour.residue
          (fun ξ : ℂ ↦ P.eval (ξ - (A₁ - Complex.sqrt A₁)) /
            Q.eval (ξ - (A₁ - Complex.sqrt A₁))) A₁ =
        P.eval (Complex.sqrt A₁) / Q.derivative.eval (Complex.sqrt A₁) := by
  have hsq_ne : Complex.sqrt A₁ ≠ 0 := by
    intro h0
    have hzero : Q.IsRoot 0 := by rwa [← h0]
    exact hPade.isUnit_eval_zero.ne_zero hzero
  refine ⟨hsq_ne, ?_⟩
  convert residue_polynomial_div_simple_root P Q (ξc := A₁ - Complex.sqrt A₁) hroot hderiv using 2
  ring

/-- Stokes constant extraction from a diagonal `[N/N]` Baker Padé approximant matching the simple
pole residue of `\eqref{eq:simplepole}` (lines 547, 556). -/
theorem stokes_constant_from_bakerPade {f : PowerSeries ℂ} {N : ℕ} {P Q : Polynomial ℂ}
    {A₁ S₁ a₀₁ : ℂ} (hPade : PowerSeries.IsBakerPadeApprox f N N P Q)
    (hroot : Q.IsRoot (Complex.sqrt A₁))
    (hderiv : Q.derivative.eval (Complex.sqrt A₁) ≠ 0) (ha₀₁ : a₀₁ ≠ 0)
    (hpole : P.eval (Complex.sqrt A₁) / Q.derivative.eval (Complex.sqrt A₁) =
      -((S₁ / (2 * Complex.I)) * (a₀₁ / Complex.Gamma (1 / 2)))) :
    -(2 * Complex.I * Complex.Gamma (1 / 2) / a₀₁) *
      TauCeti.Contour.residue
        (fun ξ : ℂ ↦ P.eval (ξ - (A₁ - Complex.sqrt A₁)) /
          Q.eval (ξ - (A₁ - Complex.sqrt A₁))) A₁ = S₁ := by
  rw [(residue_bakerPade_at_singularity hPade hroot hderiv).2, hpole]
  have hgam : Complex.Gamma (1 / 2 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  field_simp

/-- Baker Padé version of `line556_printed_sign_discrepancy`: the `+` sign printed in line 556
yields `-S₁ ≠ S₁` whenever `S₁ ≠ 0`. -/
theorem line556_bakerPade_sign_discrepancy {f : PowerSeries ℂ} {N : ℕ} {P Q : Polynomial ℂ}
    {A₁ S₁ a₀₁ : ℂ} (hPade : PowerSeries.IsBakerPadeApprox f N N P Q)
    (hroot : Q.IsRoot (Complex.sqrt A₁))
    (hderiv : Q.derivative.eval (Complex.sqrt A₁) ≠ 0) (ha₀₁ : a₀₁ ≠ 0) (hS₁ : S₁ ≠ 0)
    (hpole : P.eval (Complex.sqrt A₁) / Q.derivative.eval (Complex.sqrt A₁) =
      -((S₁ / (2 * Complex.I)) * (a₀₁ / Complex.Gamma (1 / 2)))) :
    (2 * Complex.I * Complex.Gamma (1 / 2) / a₀₁) *
      TauCeti.Contour.residue
        (fun ξ : ℂ ↦ P.eval (ξ - (A₁ - Complex.sqrt A₁)) /
          Q.eval (ξ - (A₁ - Complex.sqrt A₁))) A₁ ≠ S₁ := by
  have hcorr := stokes_constant_from_bakerPade hPade hroot hderiv ha₀₁ hpole
  intro hpos
  apply hS₁
  linear_combination -(hcorr + hpos) / 2

/-- Stokes constant matching identity (line 575): for `A₁ = 2π i`, `ν₀ = 1`, `ν₁ = -3`, and
`γ = 4`, equating the inner and outer late-order terms yields `S₁ = 2π i Λ`. -/
theorem stokes_constant_matching (S₁ Λ : ℂ) (j : ℕ) :
    (S₁ * Complex.Gamma (2 * (j : ℂ) + 1 - (-3 : ℂ))) /
        (2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4)) =
      (Λ * Complex.Gamma (2 * (j : ℂ) + 4)) /
        ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4)) ↔
      S₁ = 2 * (Real.pi : ℂ) * Complex.I * Λ := by
  have hexp : (2 * (j : ℂ) + 1 - (-3 : ℂ)) = 2 * (j : ℂ) + 4 := by ring
  rw [hexp]
  have hgam_ne : Complex.Gamma (2 * (j : ℂ) + 4) ≠ 0 := by
    have hnat : (2 * (j : ℂ) + 4) = ((2 * j + 3 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [hnat, Complex.Gamma_nat_eq_factorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpow_ne : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4) ≠ 0 := pow_ne_zero _ hpi_ne
  constructor
  · intro h
    have hmul := congrArg (fun z : ℂ ↦
      z * (2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4))) h
    change S₁ * Complex.Gamma (2 * (j : ℂ) + 4) /
        (2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4)) *
        (2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4)) =
      Λ * Complex.Gamma (2 * (j : ℂ) + 4) / (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4) *
        (2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4)) at hmul
    rw [div_mul_cancel₀ _ (mul_ne_zero hpi_ne hpow_ne)] at hmul
    have hrhs : (Λ * Complex.Gamma (2 * (j : ℂ) + 4)) /
          (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4) *
          (2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * j + 4)) =
        (2 * (Real.pi : ℂ) * Complex.I * Λ) * Complex.Gamma (2 * (j : ℂ) + 4) := by
      field_simp
    rw [hrhs] at hmul
    exact mul_right_cancel₀ hgam_ne hmul
  · rintro rfl
    field_simp

end

end Papers.arxiv_2506_21120
