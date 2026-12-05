module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_16554.Defs

import PaperLib.Analysis.SingularSturmLiouville.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2507_16554.LiouvilleTransform
import Papers.arxiv_2507_16554.SturmLiouvilleBasis

/-!
# Inverse Spherically Symmetric Transmission Eigenvalue Problem via NSBF

This module formalizes the inverse spectral problem methodology for the spherically symmetric
interior transmission eigenvalue problem using Neumann series of Bessel functions (NSBF). It covers:

* Recovery of the transformed Liouville interval length `δ` via the truncated characteristic linear
  system and the discrepancy indicator `ε_{1,N}(δ) = ‖∑ g_m - ∑ s_m‖`.
* Initial value relations for `n(r)^{1/4}`, reconstruction of `n(r(\zeta))^{1/4}` in terms of the
  zeroth NSBF coefficients `g₀(\zeta)` and `s₀(\zeta)`, and Abel-formula algebraic inversion for
  the radial coordinate `r(\zeta)` (including the `n'(1) = 0` specialization).
* Endpoint relations at `\zeta = δ` linking `S(0, δ)`, `\phi(0, δ)`, `g₀(δ)`, and `s₀(δ)`, and
  equivalence with the vanishing of `D_{0,N}(0)`.
* The reduced inverse linear system eliminating `g₀(δ)` and the interior coefficient linear system
  at `0 < \zeta < δ`.

## Main declarations

* `Papers.arxiv_2507_16554.nsbfIndicator1AtDelta`: discrepancy indicator `ε_{1,N}(δ)`.
* `Papers.arxiv_2507_16554.deltaLinearEq`,
  `Papers.arxiv_2507_16554.deltaLinearEq_iff_truncCharFuncD0_eq_zero`: linear system for
  candidate interval length `δ` and equivalence with `D_{0,N}(k) = 0`.
* `Papers.arxiv_2507_16554.invInitN0`, `Papers.arxiv_2507_16554.invInitN1`,
  `Papers.arxiv_2507_16554.hasDerivWithinAt_invInitN1`,
  `Papers.arxiv_2507_16554.hasDerivAt_invInitN1`,
  `Papers.arxiv_2507_16554.abelInversion_radius`,
  `Papers.arxiv_2507_16554.abelInversion_radius_of_invInitN1_eq_zero`: initial data for
  `n(r)^{1/4}` and Abel-formula inversion for `r(\zeta)`.
* `Papers.arxiv_2507_16554.prop_endpoint_S0_phi0`,
  `Papers.arxiv_2507_16554.endpointRelCoefs`,
  `Papers.arxiv_2507_16554.relCoefs_of_auxS_phi`,
  `Papers.arxiv_2507_16554.truncCharFuncD0_zero_eq_zero_iff`: endpoint relations at `\zeta = δ`
  and equivalence with `D_{0,N}(0) = 0`.
* `Papers.arxiv_2507_16554.reducedInverseEq`,
  `Papers.arxiv_2507_16554.reducedInverseEq_iff_truncCharFuncD0_eq_zero`: reduced inverse
  linear system with `g₀(δ)` eliminated.
* `Papers.arxiv_2507_16554.interiorCoeffEq`, `Papers.arxiv_2507_16554.interiorCoeffEq_iff`:
  interior NSBF coefficient linear system at `0 < \zeta < δ`.
* `Papers.arxiv_2507_16554.liouvilleQuarter_eq_slSol`,
  `Papers.arxiv_2507_16554.liouvilleQuarter_eq_nsbfCoeffs`,
  `Papers.arxiv_2507_16554.liouvilleRadius_eq_one_sub_integral_nsbf`,
  `Papers.arxiv_2507_16554.slS_zero_eq_abel_radius`,
  `Papers.arxiv_2507_16554.liouvilleRadius_eq_abelInversion`,
  `Papers.arxiv_2507_16554.slS_zero_delta_eq`,
  `Papers.arxiv_2507_16554.slPhi_zero_delta_eq`,
  `Papers.arxiv_2507_16554.endpointRelCoefs_slCoeffs`: unconditional proofs of the Section 4.2
  recovery, Abel-inversion, and endpoint-compatibility formulas for every
  `IsAdmissibleRefractiveIndex n`.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Section 4.2 (`RemarkEpsilonAtDelta`, `algo_delta`, `eq:MainApprox3`,
  `ivp1`–`eq:-2`, `S3`–`relCoefs`, `NewSystemReduced`, `algo_inv`, and `eq:LAstSystem`).

## Formalization Notes

* Remark `RemarkEpsilonAtDelta` (lines 455–464) defines `ε_{1,N}(δ)` following `IndDirect` / `Eqsn`
  without the alternating sign `(-1)^m`: for true NSBF coefficients
  `(tepCosCoeff n, tepSinCoeff n)`, `ε_{1,N}(δ)` tends to `0` with alternating signs
  (`tendsto_signed_slNsbfIndicator1_zero`), whereas the unsigned indicator fails to vanish as
  `N → ∞` (disproved in `ErrataCounterexamples.lean` for `n(r) = 1 / (2 r + 2048)²`). The sign and
  `n(0)^{-1/4}` prefactor corrections in `charCoeffA` and `charCoeffB` from `Defs.lean` also
  propagate uniformly through `truncCharFuncD0`.
-/

open Complex Finset MeasureTheory Set

namespace Papers.arxiv_2507_16554

public section

/-! ### Recovery of the Liouville Interval Length `δ` -/

/-- Endpoint NSBF discrepancy indicator
`ε_{1,N}(δ) = ‖∑_{m=0}^{N-1} g_m(δ) - ∑_{m=0}^{N-1} s_m(δ)‖` used to select the optimal
truncation order `N` and transformed interval length `δ`. -/
noncomputable def nsbfIndicator1AtDelta (N : ℕ) (g s : ℕ → ℂ) : ℝ :=
  ‖∑ m ∈ Finset.range N, g m - ∑ m ∈ Finset.range N, s m‖

@[simp, grind =]
theorem nsbfIndicator1AtDelta_apply (N : ℕ) (g s : ℕ → ℂ) :
    nsbfIndicator1AtDelta N g s = ‖∑ m ∈ Finset.range N, g m - ∑ m ∈ Finset.range N, s m‖ := by
  simp [nsbfIndicator1AtDelta]

theorem nsbfIndicator1AtDelta_nonneg (N : ℕ) (g s : ℕ → ℂ) :
    0 ≤ nsbfIndicator1AtDelta N g s :=
  norm_nonneg _

theorem nsbfIndicator1AtDelta_zero (g s : ℕ → ℂ) :
    nsbfIndicator1AtDelta 0 g s = 0 := by
  simp [nsbfIndicator1AtDelta]

theorem nsbfIndicator1AtDelta_eq_zero_iff (N : ℕ) (g s : ℕ → ℂ) :
    nsbfIndicator1AtDelta N g s = 0 ↔ ∑ m ∈ Finset.range N, g m = ∑ m ∈ Finset.range N, s m := by
  simp [nsbfIndicator1AtDelta, sub_eq_zero]

/-- Linear algebraic equation at spectral parameter `k` for a candidate transformed interval
length `δCand` and NSBF coefficient sequences `g, s`:
`a(k) ∑_{m=0}^{N-1} g_m j_{2m}(k δCand) + (b(k)/k) ∑_{m=0}^{N-1} s_m j_{2m+1}(k δCand) =
  -a(k) cos(k δCand) - b(k) sin(k δCand) / k`. -/
def deltaLinearEq (n : ℝ → ℝ) (N : ℕ) (δCand : ℝ) (g s : ℕ → ℂ) (k : ℂ) : Prop :=
  charCoeffA n k *
      ∑ m ∈ Finset.range N, g m * Complex.sphericalBesselJ (2 * m) (k * (δCand : ℂ)) +
    (charCoeffB n k / k) *
      ∑ m ∈ Finset.range N, s m * Complex.sphericalBesselJ (2 * m + 1) (k * (δCand : ℂ)) =
  -charCoeffA n k * Complex.cos (k * (δCand : ℂ)) -
    charCoeffB n k * (Complex.sin (k * (δCand : ℂ)) / k)

theorem deltaLinearEq_iff (n : ℝ → ℝ) (N : ℕ) (δCand : ℝ) (g s : ℕ → ℂ) (k : ℂ) :
    deltaLinearEq n N δCand g s k ↔
      charCoeffA n k *
          ∑ m ∈ Finset.range N, g m * Complex.sphericalBesselJ (2 * m) (k * (δCand : ℂ)) +
        (charCoeffB n k / k) *
          ∑ m ∈ Finset.range N, s m * Complex.sphericalBesselJ (2 * m + 1) (k * (δCand : ℂ)) =
      -charCoeffA n k * Complex.cos (k * (δCand : ℂ)) -
        charCoeffB n k * (Complex.sin (k * (δCand : ℂ)) / k) :=
  Iff.rfl

/-- At the true transformed interval length `δ = liouvilleDelta n` and for `k ≠ 0`, the linear
system equation `deltaLinearEq` is equivalent to `D_{0,N}(k) = 0`. -/
theorem deltaLinearEq_iff_truncCharFuncD0_eq_zero {n : ℝ → ℝ} {N : ℕ} {δCand : ℝ}
    (hδ : δCand = liouvilleDelta n) (g s : ℕ → ℂ) {k : ℂ} (hk : k ≠ 0) :
    deltaLinearEq n N δCand g s k ↔ truncCharFuncD0 n N g s k = 0 := by
  subst hδ
  rw [deltaLinearEq_iff, truncCharFuncD0_apply, nsbfPartialPhi_apply,
    nsbfPartialS_of_ne_zero N s hk (liouvilleDelta n), ← sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

/-! ### Initial Values and Recovery of the Refractive Index `n(r)` -/

/-- Initial value `n₀ = n(1)^{1/4}` of `n(r(ζ))^{1/4}` at `ζ = 0` (`r(0) = 1`). -/
noncomputable def invInitN0 (n : ℝ → ℝ) : ℝ :=
  Real.rpow (n 1) (1 / 4 : ℝ)

@[simp, grind =]
theorem invInitN0_apply (n : ℝ → ℝ) :
    invInitN0 n = Real.rpow (n 1) (1 / 4 : ℝ) := by
  simp [invInitN0]

/-- Initial derivative `n₁ = -n'(1) / (4 n(1)^{5/4})` of `n(r(ζ))^{1/4}` at `ζ = 0`, using
the derivative within `[0, 1]`. -/
noncomputable def invInitN1 (n : ℝ → ℝ) : ℝ :=
  -derivWithin n (Icc (0 : ℝ) 1) 1 / (4 * Real.rpow (n 1) (5 / 4 : ℝ))

@[simp, grind =]
theorem invInitN1_apply (n : ℝ → ℝ) :
    invInitN1 n = -derivWithin n (Icc (0 : ℝ) 1) 1 / (4 * Real.rpow (n 1) (5 / 4 : ℝ)) := by
  simp [invInitN1]

theorem invInitN0_pos {n : ℝ → ℝ} (hn1 : 0 < n 1) : 0 < invInitN0 n := by
  rw [invInitN0_apply]
  exact Real.rpow_pos_of_pos hn1 _

theorem invInitN0_ne_zero {n : ℝ → ℝ} (hn1 : 0 < n 1) : invInitN0 n ≠ 0 :=
  (invInitN0_pos hn1).ne'

/-- Interval chain-rule derivation of `invInitN1 n`: if `n(1) > 0`, `n` is differentiable within
`[0, 1]` at `1`, `r` maps `s` into `[0, 1]`, `r 0 = 1`, and `r` has derivative `-1 / √(n 1)` within
`s` at `0`, then `(d/dζ)(n(r(ζ))^{1/4})|_{ζ=0} = invInitN1 n` within `s`. -/
theorem hasDerivWithinAt_invInitN1 {n r : ℝ → ℝ} {s : Set ℝ} (hn1 : 0 < n 1)
    (hnd : HasDerivWithinAt n (derivWithin n (Icc (0 : ℝ) 1) 1) (Icc (0 : ℝ) 1) 1)
    (hr0 : r 0 = 1) (hrs : MapsTo r s (Icc (0 : ℝ) 1))
    (hrd : HasDerivWithinAt r (-1 / Real.sqrt (n 1)) s 0) :
    HasDerivWithinAt (fun ζ ↦ Real.rpow (n (r ζ)) (1 / 4 : ℝ)) (invInitN1 n) s 0 := by
  have hnd' : HasDerivWithinAt n (derivWithin n (Icc (0 : ℝ) 1) 1) (Icc (0 : ℝ) 1) (r 0) := by
    rwa [hr0]
  have hnr : HasDerivWithinAt (fun ζ ↦ n (r ζ))
      (derivWithin n (Icc (0 : ℝ) 1) 1 * (-1 / Real.sqrt (n 1))) s 0 :=
    hnd'.comp 0 hrd hrs
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 4 : ℝ))
      ((1 / 4 : ℝ) * (n 1) ^ ((1 / 4 : ℝ) - 1)) (n (r 0)) := by
    rw [hr0]
    exact Real.hasDerivAt_rpow_const (Or.inl hn1.ne')
  have hcomp : HasDerivWithinAt (fun ζ ↦ Real.rpow (n (r ζ)) (1 / 4 : ℝ))
      (((1 / 4 : ℝ) * (n 1) ^ ((1 / 4 : ℝ) - 1)) *
        (derivWithin n (Icc (0 : ℝ) 1) 1 * (-1 / Real.sqrt (n 1)))) s 0 := by
    simpa [Function.comp_def] using hp.comp_hasDerivWithinAt 0 hnr
  convert hcomp using 1
  have hsqrt : Real.sqrt (n 1) = (n 1) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n 1)
  have hrp1 : (n 1) ^ ((1 / 4 : ℝ) - 1) = ((n 1) ^ (3 / 4 : ℝ))⁻¹ := by
    have hneg : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
    rw [hneg, Real.rpow_neg hn1.le]
  have hrp2 : (n 1) ^ (3 / 4 : ℝ) * (n 1) ^ (1 / 2 : ℝ) = (n 1) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hn1]
    norm_num
  have hrp5_ne : (n 1) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn1 _).ne'
  rw [invInitN1_apply, Real.rpow_eq_pow, hsqrt, hrp1, ← hrp2]
  field_simp

/-- Chain-rule derivation of `invInitN1 n`: if `n(1) > 0`, `n` is differentiable at `1`, and
`r(0) = 1` with `r'(0) = -1 / √(n(1))`, then `(d/dζ)(n(r(ζ))^{1/4})|_{ζ=0} = invInitN1 n`. -/
theorem hasDerivAt_invInitN1 {n r : ℝ → ℝ} (hn1 : 0 < n 1)
    (hnd : HasDerivAt n (deriv n 1) 1) (hr0 : r 0 = 1)
    (hrd : HasDerivAt r (-1 / Real.sqrt (n 1)) 0) :
    HasDerivAt (fun ζ ↦ Real.rpow (n (r ζ)) (1 / 4 : ℝ)) (invInitN1 n) 0 := by
  have hdw : derivWithin n (Icc (0 : ℝ) 1) 1 = deriv n 1 :=
    hnd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  have hnd' : HasDerivAt n (deriv n 1) (r 0) := by rwa [hr0]
  have hnr : HasDerivAt (fun ζ ↦ n (r ζ)) (deriv n 1 * (-1 / Real.sqrt (n 1))) 0 :=
    hnd'.comp 0 hrd
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 4 : ℝ))
      ((1 / 4 : ℝ) * (n 1) ^ ((1 / 4 : ℝ) - 1)) (n (r 0)) := by
    rw [hr0]
    exact Real.hasDerivAt_rpow_const (Or.inl hn1.ne')
  have hcomp : HasDerivAt (fun ζ ↦ Real.rpow (n (r ζ)) (1 / 4 : ℝ))
      (((1 / 4 : ℝ) * (n 1) ^ ((1 / 4 : ℝ) - 1)) *
        (deriv n 1 * (-1 / Real.sqrt (n 1)))) 0 := by
    simpa [Function.comp_def] using hp.comp 0 hnr
  convert hcomp using 1
  have hsqrt : Real.sqrt (n 1) = (n 1) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n 1)
  have hrp1 : (n 1) ^ ((1 / 4 : ℝ) - 1) = ((n 1) ^ (3 / 4 : ℝ))⁻¹ := by
    have hneg : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
    rw [hneg, Real.rpow_neg hn1.le]
  have hrp2 : (n 1) ^ (3 / 4 : ℝ) * (n 1) ^ (1 / 2 : ℝ) = (n 1) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hn1]
    norm_num
  have hrp5_ne : (n 1) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn1 _).ne'
  rw [invInitN1_apply, hdw, Real.rpow_eq_pow, hsqrt, hrp1, ← hrp2]
  field_simp


/-- Representation of `u(ζ) = n₀ φ(0, ζ) + n₁ S(0, ζ)` in terms of the zeroth NSBF coefficients
`g₀(ζ)` and `s₀(ζ)` for `ζ ≠ 0`. -/
theorem recoverRefractiveQuarter_of_slSol (n : ℝ → ℝ) (δ : ℝ) (p : ℝ → ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (invInitN0 n : ℂ) * slPhi δ p 0 ζ + (invInitN1 n : ℂ) * slS δ p 0 ζ =
      (invInitN0 n : ℂ) * (nsbfCoeffG0 δ p ζ + 1) +
        (invInitN1 n : ℂ) * ((nsbfCoeffS0 δ p ζ / 3 + 1) * (ζ : ℂ)) := by
  rw [nsbfCoeffG0_eq δ p ζ, nsbfCoeffS0_eq δ p hζ]

/-- Algebraic rewrite of the reconstructed `n(r(ζ))^{1/4}` expression from `(s₀ / 3 + 1) * ζ`
to `(s₀ + 3) * ζ / 3`. -/
theorem recoverRefractiveQuarter_eq (n : ℝ → ℝ) (g0 s0 : ℂ) (ζ : ℝ) :
    (invInitN0 n : ℂ) * (g0 + 1) + (invInitN1 n : ℂ) * ((s0 / 3 + 1) * (ζ : ℂ)) =
      (invInitN0 n : ℂ) * (g0 + 1) + (invInitN1 n : ℂ) * ((s0 + 3) * (ζ : ℂ) / 3) := by
  ring

/-- Real-valued algebraic rewrite of the reconstructed `n(r(ζ))^{1/4}` expression from
`(s₀ / 3 + 1) * ζ` to `(s₀ + 3) * ζ / 3`. -/
theorem recoverRefractiveQuarter_eq_real (n : ℝ → ℝ) (g0 s0 ζ : ℝ) :
    invInitN0 n * (g0 + 1) + invInitN1 n * ((s0 / 3 + 1) * ζ) =
      invInitN0 n * (g0 + 1) + invInitN1 n * ((s0 + 3) * ζ / 3) := by
  ring

/-- Integral reconstruction formula for `r(ζ)` in terms of `g₀(t)` and `s₀(t)` when
`√(n(r(t))) = (n₀ (g₀(t) + 1) + n₁ (s₀(t)/3 + 1) t)²` on `Set.uIcc 0 ζ`. -/
theorem radiusIntegral_eq_of_recoverRefractiveQuarter (n r g0 s0 : ℝ → ℝ) (ζ : ℝ)
    (hsqrt : ∀ t ∈ Set.uIcc 0 ζ,
      Real.sqrt (n (r t)) =
        (invInitN0 n * (g0 t + 1) + invInitN1 n * ((s0 t / 3 + 1) * t)) ^ 2) :
    1 - ∫ t in (0 : ℝ)..ζ, 1 / Real.sqrt (n (r t)) =
      1 - ∫ t in (0 : ℝ)..ζ,
        1 / (invInitN0 n * (g0 t + 1) + invInitN1 n * ((s0 t / 3 + 1) * t)) ^ 2 := by
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [hsqrt t ht]

/-- Algebraic Abel-formula inversion recovering `r(ζ)` in terms of `g₀(ζ)` and `s₀(ζ)` over any
characteristic-zero field. -/
theorem abelInversion_radius {α : Type*} [Field α] [CharZero α]
    {S0 n0 n1 u r ζ g0 s0 : α}
    (hS1 : S0 = n0 * u * (1 - r))
    (hS2 : S0 = (s0 / 3 + 1) * ζ)
    (hu : u = n0 * (g0 + 1) + n1 * ((s0 / 3 + 1) * ζ))
    (hn0 : n0 ≠ 0)
    (hden : 3 * n0 ^ 2 * (g0 + 1) + n0 * n1 * (s0 + 3) * ζ ≠ 0) :
    r = 1 - (s0 + 3) * ζ / (3 * n0 ^ 2 * (g0 + 1) + n0 * n1 * (s0 + 3) * ζ) := by
  have h3 : (3 : α) ≠ 0 := three_ne_zero
  have h3nu : 3 * (n0 * u) = 3 * n0 ^ 2 * (g0 + 1) + n0 * n1 * (s0 + 3) * ζ := by
    rw [hu]
    field_simp
  have hnu : n0 * u ≠ 0 := by
    intro hzero
    apply hden
    rw [← h3nu, hzero, mul_zero]
  have h1r : n0 * u * (1 - r) = (s0 / 3 + 1) * ζ := hS1.symm.trans hS2
  have h1r' : 1 - r = ((s0 / 3 + 1) * ζ) / (n0 * u) := by
    rw [eq_div_iff hnu, mul_comm]
    exact h1r
  have hfrac : ((s0 / 3 + 1) * ζ) / (n0 * u) =
      (s0 + 3) * ζ / (3 * n0 ^ 2 * (g0 + 1) + n0 * n1 * (s0 + 3) * ζ) := by
    rw [← h3nu, div_eq_div_iff hnu (mul_ne_zero h3 hnu)]
    field_simp
  linear_combination -h1r' - hfrac

/-- Real specialization of `abelInversion_radius` recovering `r(ζ)` from `g₀(ζ)` and `s₀(ζ)`. -/
theorem abelInversion_radius_real {S0 n0 n1 u r ζ g0 s0 : ℝ}
    (hS1 : S0 = n0 * u * (1 - r))
    (hS2 : S0 = (s0 / 3 + 1) * ζ)
    (hu : u = n0 * (g0 + 1) + n1 * ((s0 / 3 + 1) * ζ))
    (hn0 : n0 ≠ 0)
    (hden : 3 * n0 ^ 2 * (g0 + 1) + n0 * n1 * (s0 + 3) * ζ ≠ 0) :
    r = 1 - (s0 + 3) * ζ / (3 * n0 ^ 2 * (g0 + 1) + n0 * n1 * (s0 + 3) * ζ) :=
  abelInversion_radius hS1 hS2 hu hn0 hden

/-- Specialization of `abelInversion_radius` to the boundary-smooth case `n₁ = 0` (`n'(1) = 0`),
yielding `r(ζ) = 1 - (s₀(ζ) + 3) ζ / (3 n₀² (g₀(ζ) + 1))`. -/
theorem abelInversion_radius_of_invInitN1_eq_zero {α : Type*} [Field α] [CharZero α]
    {S0 n0 n1 u r ζ g0 s0 : α}
    (hS1 : S0 = n0 * u * (1 - r))
    (hS2 : S0 = (s0 / 3 + 1) * ζ)
    (hu : u = n0 * (g0 + 1) + n1 * ((s0 / 3 + 1) * ζ))
    (hn0 : n0 ≠ 0)
    (hn1 : n1 = 0)
    (hg0 : g0 + 1 ≠ 0) :
    r = 1 - (s0 + 3) * ζ / (3 * n0 ^ 2 * (g0 + 1)) := by
  have h3 : (3 : α) ≠ 0 := three_ne_zero
  have hden0 : 3 * n0 ^ 2 * (g0 + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hn0)) hg0
  have hden : 3 * n0 ^ 2 * (g0 + 1) + n0 * n1 * (s0 + 3) * ζ ≠ 0 := by
    simpa [hn1] using hden0
  have h := abelInversion_radius hS1 hS2 hu hn0 hden
  simpa [hn1] using h

/-! ### Endpoint Relations at `ζ = δ` and Vanishing at `k = 0` -/

/-- Endpoint algebraic relations at `ζ = δ`: given `S₀ = n₀ n(0)^{1/4}` and
`n(0)^{1/4} = n₀ φ₀ + n₁ S₀` with `n₀ ≠ 0`, deduce both
`φ₀ = n(0)^{1/4} (1 - n₀ n₁) / n₀` and `S₀ (1 - n₀ n₁) = n₀² φ₀`. -/
theorem prop_endpoint_S0_phi0 {α : Type*} [Field α]
    {S0 phi0 n0 n1 n0_quarter : α}
    (hS3 : S0 = n0 * n0_quarter)
    (hMain : n0_quarter = n0 * phi0 + n1 * S0)
    (hn0 : n0 ≠ 0) :
    phi0 = n0_quarter * (1 - n0 * n1) / n0 ∧ S0 * (1 - n0 * n1) = n0 ^ 2 * phi0 := by
  have h1 : n0 * phi0 = n0_quarter * (1 - n0 * n1) := by
    linear_combination -hMain - n1 * hS3
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hn0, mul_comm]
    exact h1
  · linear_combination (1 - n0 * n1) * hS3 - n0 * h1

/-- Linear compatibility relation between the endpoint zeroth NSBF coefficients `g₀(δ)` and
`s₀(δ)`: `g₀(δ) = s₀(δ) (δ (1 - n₀ n₁) / (3 n₀²)) + (δ (1 - n₀ n₁) / n₀²) - 1`. -/
def endpointRelCoefs (n : ℝ → ℝ) (g0 s0 : ℂ) : Prop :=
  let δ : ℂ := (liouvilleDelta n : ℂ)
  let n0 : ℂ := (invInitN0 n : ℂ)
  let n1 : ℂ := (invInitN1 n : ℂ)
  g0 = s0 * (δ * (1 - n0 * n1) / (3 * n0 ^ 2)) + (δ * (1 - n0 * n1) / n0 ^ 2) - 1

theorem endpointRelCoefs_iff (n : ℝ → ℝ) (g0 s0 : ℂ) :
    endpointRelCoefs n g0 s0 ↔
      g0 = s0 * ((liouvilleDelta n : ℂ) * (1 - (invInitN0 n : ℂ) * (invInitN1 n : ℂ)) /
          (3 * (invInitN0 n : ℂ) ^ 2)) +
        ((liouvilleDelta n : ℂ) * (1 - (invInitN0 n : ℂ) * (invInitN1 n : ℂ)) /
          (invInitN0 n : ℂ) ^ 2) - 1 :=
  Iff.rfl

/-- Algebraic derivation of `relCoefs` from `φ₀ = g₀ + 1`, `S₀ = (s₀ / 3 + 1) δ`, and
`S₀ (1 - n₀ n₁) = n₀² φ₀` over any characteristic-zero field. -/
theorem relCoefs_of_auxS_phi_field {α : Type*} [Field α] [CharZero α]
    {phi0 S0 g0 s0 δ n0 n1 : α}
    (hphi : phi0 = g0 + 1)
    (hS : S0 = (s0 / 3 + 1) * δ)
    (hn0 : n0 ≠ 0)
    (hAux : S0 * (1 - n0 * n1) = n0 ^ 2 * phi0) :
    g0 = s0 * (δ * (1 - n0 * n1) / (3 * n0 ^ 2)) + (δ * (1 - n0 * n1) / n0 ^ 2) - 1 := by
  have h3 : (3 : α) ≠ 0 := three_ne_zero
  have hn0sq : n0 ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  have h3n0sq : 3 * n0 ^ 2 ≠ 0 := mul_ne_zero h3 hn0sq
  have hrel : ((s0 / 3 + 1) * δ) * (1 - n0 * n1) = n0 ^ 2 * (g0 + 1) := by
    rw [← hS, ← hphi]
    exact hAux
  have hrel' : g0 + 1 = (((s0 / 3 + 1) * δ) * (1 - n0 * n1)) / n0 ^ 2 := by
    rw [eq_div_iff hn0sq, mul_comm]
    exact hrel.symm
  have hsplit : (((s0 / 3 + 1) * δ) * (1 - n0 * n1)) / n0 ^ 2 =
      s0 * (δ * (1 - n0 * n1) / (3 * n0 ^ 2)) + (δ * (1 - n0 * n1) / n0 ^ 2) := by
    field_simp
  linear_combination hrel' + hsplit

/-- Specialization of `relCoefs_of_auxS_phi_field` to `endpointRelCoefs` in `ℂ`. -/
theorem relCoefs_of_auxS_phi {n : ℝ → ℝ} {phi0 S0 g0 s0 : ℂ}
    (hphi : phi0 = g0 + 1)
    (hS : S0 = (s0 / 3 + 1) * (liouvilleDelta n : ℂ))
    (hn1 : 0 < n 1)
    (hAux : S0 * (1 - (invInitN0 n : ℂ) * (invInitN1 n : ℂ)) = (invInitN0 n : ℂ) ^ 2 * phi0) :
    endpointRelCoefs n g0 s0 := by
  have hn0 : (invInitN0 n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (invInitN0_ne_zero hn1)
  exact relCoefs_of_auxS_phi_field hphi hS hn0 hAux

/-- Evaluation of `φ_N(0, x) = g₀ + 1` for `1 ≤ N`. -/
theorem nsbfPartialPhi_zero_spectral {N : ℕ} (hN : 1 ≤ N) (g : ℕ → ℂ) (x : ℝ) :
    nsbfPartialPhi N g 0 x = g 0 + 1 := by
  rw [nsbfPartialPhi_apply, zero_mul, Complex.cos_zero, Finset.sum_range_eq_add_Ico _ hN]
  have htail : ∑ m ∈ Finset.Ico 1 N, g m * Complex.sphericalBesselJ (2 * m) 0 = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
    rw [hk, Complex.sphericalBesselJ_succ_zero_arg, mul_zero]
  rw [htail, Nat.mul_zero, Complex.sphericalBesselJ_zero_arg, mul_one, add_zero, add_comm]

/-- Evaluation of `S_N(0, x) = (s₀ / 3 + 1) x` for `1 ≤ N`. -/
theorem nsbfPartialS_zero_spectral {N : ℕ} (hN : 1 ≤ N) (s : ℕ → ℂ) (x : ℝ) :
    nsbfPartialS N s 0 x = (s 0 / 3 + 1) * (x : ℂ) := by
  rw [nsbfPartialS_apply, zero_mul, complexSinc_zero, mul_one,
    Finset.sum_range_eq_add_Ico _ hN]
  have htail : ∑ m ∈ Finset.Ico 1 N, s m * sphericalBesselOddKernel m (x : ℂ) 0 = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    rw [sphericalBesselOddKernel_zero_arg, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  rw [htail, sphericalBesselOddKernel_zero_arg, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    add_zero]
  ring

/-- Closed form of the truncated characteristic function at `k = 0` for `1 ≤ N` and `n(1) > 0`:
`D_{0,N}(0) = (n₀² (g₀ + 1) - (1 - n₀ n₁) (s₀ / 3 + 1) δ) / n₀`. -/
theorem truncCharFuncD0_zero_spectral {n : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) (g s : ℕ → ℂ)
    (hn1 : 0 < n 1) :
    truncCharFuncD0 n N g s 0 =
      ((invInitN0 n : ℂ) ^ 2 * (g 0 + 1) -
        (1 - (invInitN0 n : ℂ) * (invInitN1 n : ℂ)) *
          ((s 0 / 3 + 1) * (liouvilleDelta n : ℂ))) / (invInitN0 n : ℂ) := by
  have hn0 : (invInitN0 n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (invInitN0_ne_zero hn1)
  have hn0' : ((Real.rpow (n 1) (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    simpa [invInitN0_apply] using hn0
  have hA : charCoeffA n 0 = (invInitN0 n : ℂ) := by
    rw [charCoeffA_apply, complexSinc_zero, mul_one, invInitN0_apply]
  have hB : charCoeffB n 0 = -(1 - (invInitN0 n : ℂ) * (invInitN1 n : ℂ)) / (invInitN0 n : ℂ) := by
    rw [charCoeffB_apply, Complex.cos_zero, complexSinc_zero, mul_one, invInitN0_apply,
      invInitN1_apply]
    push_cast
    field_simp
    ring
  rw [truncCharFuncD0_apply, hA, hB, nsbfPartialPhi_zero_spectral hN g,
    nsbfPartialS_zero_spectral hN s]
  field_simp
  ring

/-- For `1 ≤ N` and `n(1) > 0`, vanishing of the truncated characteristic function at `k = 0`
(`D_{0,N}(0) = 0`) is equivalent to the coefficient relation `endpointRelCoefs n (g 0) (s 0)`. -/
theorem truncCharFuncD0_zero_eq_zero_iff {n : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) (g s : ℕ → ℂ)
    (hn1 : 0 < n 1) :
    truncCharFuncD0 n N g s 0 = 0 ↔ endpointRelCoefs n (g 0) (s 0) := by
  have hn0 : (invInitN0 n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (invInitN0_ne_zero hn1)
  rw [truncCharFuncD0_zero_spectral hN g s hn1, div_eq_zero_iff, or_iff_left hn0, sub_eq_zero,
    endpointRelCoefs_iff]
  constructor
  · intro h
    have h' : ((s 0 / 3 + 1) * (liouvilleDelta n : ℂ)) *
        (1 - (invInitN0 n : ℂ) * (invInitN1 n : ℂ)) = (invInitN0 n : ℂ) ^ 2 * (g 0 + 1) := by
      linear_combination -h
    exact relCoefs_of_auxS_phi_field rfl rfl hn0 h'
  · intro h
    have hn0sq : (invInitN0 n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hn0
    have h3n0sq : (3 : ℂ) * (invInitN0 n : ℂ) ^ 2 ≠ 0 := mul_ne_zero three_ne_zero hn0sq
    rw [h]
    field_simp
    ring

/-! ### Reduced Inverse Linear System and Interior Coefficient System -/

/-- Reduced inverse linear equation at spectral parameter `k` obtained by eliminating `g₀(δ)`
via `endpointRelCoefs`:
`s₀ ( (b(k)/k) j₁(k δ) + a(k) (δ(1 - n₀ n₁)/(3 n₀²)) j₀(k δ) ) +
  a(k) ∑_{m=1}^{N-1} g_m j_{2m}(k δ) + (b(k)/k) ∑_{m=1}^{N-1} s_m j_{2m+1}(k δ) =
  -a(k) (cos(k δ) + (δ(1 - n₀ n₁)/n₀² - 1) j₀(k δ)) - b(k) sin(k δ) / k`. -/
def reducedInverseEq (n : ℝ → ℝ) (N : ℕ) (g s : ℕ → ℂ) (k : ℂ) : Prop :=
  let δ : ℂ := (liouvilleDelta n : ℂ)
  let n0 : ℂ := (invInitN0 n : ℂ)
  let n1 : ℂ := (invInitN1 n : ℂ)
  s 0 * ((charCoeffB n k / k) * Complex.sphericalBesselJ 1 (k * δ) +
      charCoeffA n k * (δ * (1 - n0 * n1) / (3 * n0 ^ 2)) *
        Complex.sphericalBesselJ 0 (k * δ)) +
    charCoeffA n k * ∑ m ∈ Finset.Ico 1 N, g m * Complex.sphericalBesselJ (2 * m) (k * δ) +
    (charCoeffB n k / k) *
      ∑ m ∈ Finset.Ico 1 N, s m * Complex.sphericalBesselJ (2 * m + 1) (k * δ) =
  -charCoeffA n k *
      (Complex.cos (k * δ) +
        (δ * (1 - n0 * n1) / n0 ^ 2 - 1) * Complex.sphericalBesselJ 0 (k * δ)) -
    charCoeffB n k * (Complex.sin (k * δ) / k)

theorem reducedInverseEq_iff (n : ℝ → ℝ) (N : ℕ) (g s : ℕ → ℂ) (k : ℂ) :
    reducedInverseEq n N g s k ↔
      let δ : ℂ := (liouvilleDelta n : ℂ)
      let n0 : ℂ := (invInitN0 n : ℂ)
      let n1 : ℂ := (invInitN1 n : ℂ)
      s 0 * ((charCoeffB n k / k) * Complex.sphericalBesselJ 1 (k * δ) +
          charCoeffA n k * (δ * (1 - n0 * n1) / (3 * n0 ^ 2)) *
            Complex.sphericalBesselJ 0 (k * δ)) +
        charCoeffA n k * ∑ m ∈ Finset.Ico 1 N, g m * Complex.sphericalBesselJ (2 * m) (k * δ) +
        (charCoeffB n k / k) *
          ∑ m ∈ Finset.Ico 1 N, s m * Complex.sphericalBesselJ (2 * m + 1) (k * δ) =
      -charCoeffA n k *
          (Complex.cos (k * δ) +
            (δ * (1 - n0 * n1) / n0 ^ 2 - 1) * Complex.sphericalBesselJ 0 (k * δ)) -
        charCoeffB n k * (Complex.sin (k * δ) / k) :=
  Iff.rfl

/-- When `1 ≤ N` and `(g 0, s 0)` satisfies `endpointRelCoefs`, `reducedInverseEq` is equivalent
to `deltaLinearEq` at `δ = liouvilleDelta n`. -/
theorem reducedInverseEq_iff_deltaLinearEq {n : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {g s : ℕ → ℂ} (hrel : endpointRelCoefs n (g 0) (s 0)) (k : ℂ) :
    reducedInverseEq n N g s k ↔ deltaLinearEq n N (liouvilleDelta n) g s k := by
  rw [reducedInverseEq_iff, deltaLinearEq_iff,
    Finset.sum_range_eq_add_Ico _ hN, Finset.sum_range_eq_add_Ico _ hN]
  rw [endpointRelCoefs_iff] at hrel
  rw [hrel]
  simp only [Nat.mul_zero, zero_add]
  constructor <;> intro h <;> linear_combination h

/-- When `1 ≤ N`, `k ≠ 0`, and `(g 0, s 0)` satisfies `endpointRelCoefs`, `reducedInverseEq` is
equivalent to `D_{0,N}(k) = 0`. -/
theorem reducedInverseEq_iff_truncCharFuncD0_eq_zero {n : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {g s : ℕ → ℂ} (hrel : endpointRelCoefs n (g 0) (s 0)) {k : ℂ} (hk : k ≠ 0) :
    reducedInverseEq n N g s k ↔ truncCharFuncD0 n N g s k = 0 :=
  (reducedInverseEq_iff_deltaLinearEq hN hrel k).trans
    (deltaLinearEq_iff_truncCharFuncD0_eq_zero rfl g s hk)

/-- Interior linear algebraic equation at `(k, ζ)` for the interior NSBF coefficients
`{t_m(ζ), g_m(ζ), s_m(ζ)}_{m=0}^{N-1}` given endpoint coefficients `gδ, sδ` at `δ`:
`sin(k(ζ - δ))/k - φ_N(k, δ) sin(k ζ)/k + S_N(k, δ) cos(k ζ) =
  -(1/k) ∑ t_m(ζ) j_{2m+1}(k(δ - ζ)) - S_N(k, δ) ∑ g_m(ζ) j_{2m}(k ζ) +
    (φ_N(k, δ)/k) ∑ s_m(ζ) j_{2m+1}(k ζ)`. -/
def interiorCoeffEq (N : ℕ) (δ ζ : ℝ) (gδ sδ tζ gζ sζ : ℕ → ℂ) (k : ℂ) : Prop :=
  Complex.sin (k * ((ζ - δ : ℝ) : ℂ)) / k -
      nsbfPartialPhi N gδ k δ * (Complex.sin (k * (ζ : ℂ)) / k) +
      nsbfPartialS N sδ k δ * Complex.cos (k * (ζ : ℂ)) =
    -(1 / k) *
        ∑ m ∈ Finset.range N,
          tζ m * Complex.sphericalBesselJ (2 * m + 1) (k * ((δ - ζ : ℝ) : ℂ)) -
      nsbfPartialS N sδ k δ *
        ∑ m ∈ Finset.range N, gζ m * Complex.sphericalBesselJ (2 * m) (k * (ζ : ℂ)) +
      (nsbfPartialPhi N gδ k δ / k) *
        ∑ m ∈ Finset.range N, sζ m * Complex.sphericalBesselJ (2 * m + 1) (k * (ζ : ℂ))

/-- For `k ≠ 0`, `interiorCoeffEq` is equivalent to the truncated fundamental-solution identity
`T_N(k, ζ) = φ_N(k, δ) S_N(k, ζ) - φ_N(k, ζ) S_N(k, δ)`. -/
theorem interiorCoeffEq_iff (N : ℕ) (δ ζ : ℝ) (gδ sδ tζ gζ sζ : ℕ → ℂ) {k : ℂ} (hk : k ≠ 0) :
    interiorCoeffEq N δ ζ gδ sδ tζ gζ sζ k ↔
      nsbfPartialT N δ tζ k ζ =
        nsbfPartialPhi N gδ k δ * nsbfPartialS N sζ k ζ -
          nsbfPartialPhi N gζ k ζ * nsbfPartialS N sδ k δ := by
  have hT : nsbfPartialT N δ tζ k ζ =
      Complex.sin (k * ((ζ - δ : ℝ) : ℂ)) / k +
        (1 / k) * ∑ m ∈ Finset.range N,
          tζ m * Complex.sphericalBesselJ (2 * m + 1) (k * ((δ - ζ : ℝ) : ℂ)) := by
    rw [nsbfPartialT_apply]
    simp_rw [sphericalBesselOddKernel_of_ne_zero _ _ hk]
    have hfront : ((ζ - δ : ℝ) : ℂ) * complexSinc (k * ((ζ - δ : ℝ) : ℂ)) =
        Complex.sin (k * ((ζ - δ : ℝ) : ℂ)) / k := by
      by_cases hζδ : ζ = δ
      · subst hζδ
        simp
      · have hne : k * ((ζ - δ : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero hk (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hζδ))
        rw [complexSinc_of_ne_zero hne]
        field_simp
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hζδ))
    rw [hfront, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [interiorCoeffEq, hT, nsbfPartialS_of_ne_zero N sζ hk ζ, nsbfPartialPhi_apply N gζ k ζ,
    ← sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

/-! ### Exact Verification on Uniform Refractive Indices `n(r) = c > 0` -/

theorem liouvilleDelta_const (c : ℝ) :
    liouvilleDelta (fun _ ↦ c) = Real.sqrt c := by
  rw [liouvilleDelta_def, intervalIntegral.integral_const]
  simp

theorem invInitN1_const (c : ℝ) : invInitN1 (fun _ ↦ c) = 0 := by
  have hd : derivWithin (fun _ : ℝ ↦ c) (Icc (0 : ℝ) 1) 1 = 0 :=
    (hasDerivWithinAt_const 1 (Icc (0 : ℝ) 1) c).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  rw [invInitN1_apply, hd]
  simp

theorem abelInversion_const_radius {c ζ : ℝ} (hc : 0 < c) :
    1 - ((0 : ℝ) + 3) * ζ / (3 * invInitN0 (fun _ ↦ c) ^ 2 * ((0 : ℝ) + 1)) =
      1 - ζ / Real.sqrt c := by
  have hsq : invInitN0 (fun _ ↦ c) ^ 2 = Real.sqrt c := by
    rw [invInitN0_apply, Real.rpow_eq_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le]
    norm_num
  rw [hsq]
  have hsqrt_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp
  ring

theorem endpointRelCoefs_const_zero {c : ℝ} (hc : 0 < c) :
    endpointRelCoefs (fun _ ↦ c) 0 0 := by
  rw [endpointRelCoefs_iff, liouvilleDelta_const, invInitN1_const]
  have hsq : invInitN0 (fun _ ↦ c) ^ 2 = Real.sqrt c := by
    rw [invInitN0_apply, Real.rpow_eq_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le]
    norm_num
  have hsqc : (invInitN0 (fun _ ↦ c) : ℂ) ^ 2 = (Real.sqrt c : ℂ) := by
    exact_mod_cast hsq
  have hsqrt_ne : (Real.sqrt c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  rw [hsqc]
  push_cast
  field_simp
  ring

theorem truncCharFuncD0_const_zero {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    truncCharFuncD0 (fun _ ↦ c) N (fun _ ↦ 0) (fun _ ↦ 0) 0 = 0 :=
  (truncCharFuncD0_zero_eq_zero_iff hN (fun _ ↦ 0) (fun _ ↦ 0) hc).mpr
    (endpointRelCoefs_const_zero hc)

/-! ### Analytic Inverse Problem Identities for Admissible Refractive Indices -/

/-- Reality of `slPhi L q 0 x` (`k = 0`) for real-valued `q ∈ L²(0, L)`. -/
theorem slPhi_zero_im_eq_zero {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (slPhi L q 0 x).im = 0 := by
  rw [slPhi_apply, show (0 : ℂ) ^ 2 = ((0 : ℝ) : ℂ) by norm_num]
  exact SingularSturmLiouville.fundC_im_eq_zero hL (memLp_slPrimitive hL hq) hx 0

/-- Reality of `slS L q 0 x` (`k = 0`) for real-valued `q ∈ L²(0, L)`. -/
theorem slS_zero_im_eq_zero {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (slS L q 0 x).im = 0 := by
  rw [slS_apply, show (0 : ℂ) ^ 2 = ((0 : ℝ) : ℂ) by norm_num]
  exact SingularSturmLiouville.fundS_im_eq_zero hL (memLp_slPrimitive hL hq) hx 0

/-- Reality of `nsbfCoeffG0 L q x` for real-valued `q ∈ L²(0, L)`. -/
theorem nsbfCoeffG0_im_eq_zero {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (nsbfCoeffG0 L q x).im = 0 := by
  rw [nsbfCoeffG0_apply]
  simp [slPhi_zero_im_eq_zero hL hq hx]

/-- Reality of `nsbfCoeffS0 L q x` for real-valued `q ∈ L²(0, L)`. -/
theorem nsbfCoeffS0_im_eq_zero {L : ℝ} {q : ℝ → ℝ} (hL : 0 ≤ L)
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (nsbfCoeffS0 L q x).im = 0 := by
  rw [nsbfCoeffS0_apply, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp [Complex.mul_im, slS_zero_im_eq_zero hL hq hx]

/-- Interval derivative of `ζ ↦ n(r(ζ))^{1/4}` within `[0, δ]` at `ζ = 0` equals
`invInitN1 n` (`ivp2`) for every admissible refractive index `n`. -/
theorem hasDerivWithinAt_invInitN1_admissible {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    HasDerivWithinAt (fun ζ ↦ Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ))
      (invInitN1 n) (Icc 0 (liouvilleDelta n)) 0 := by
  have hδ := liouvilleDelta_pos hn
  have hr0 : liouvilleRadius n 0 = 1 := liouvilleRadius_zero hn
  have hmaps : MapsTo (liouvilleRadius n) (Icc 0 (liouvilleDelta n)) (Icc 0 1) :=
    fun _ hζ ↦ liouvilleRadius_mem_Icc hn hζ
  have hrd := hasDerivWithinAt_liouvilleRadius hn ⟨le_rfl, hδ.le⟩
  rw [hr0] at hrd
  exact hasDerivWithinAt_invInitN1 (hn.pos ⟨zero_le_one, le_rfl⟩)
    (hn.hasDerivWithinAt ⟨zero_le_one, le_rfl⟩) hr0 hmaps hrd

/-- Fundamental-solution representation `n(r(ζ))^{1/4} = n₀ φ(0, ζ) + n₁ S(0, ζ)`
(`MainEq_n`) for every admissible refractive index `n` and `ζ ∈ [0, δ]`. -/
theorem liouvilleQuarter_eq_slSol {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Icc 0 (liouvilleDelta n)) :
    ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ) =
      (invInitN0 n : ℂ) * slPhi (liouvilleDelta n) (liouvillePotential n) 0 ζ +
        (invInitN1 n : ℂ) * slS (liouvilleDelta n) (liouvillePotential n) 0 ζ := by
  set δ := liouvilleDelta n
  set p := liouvillePotential n
  have hδ := liouvilleDelta_pos hn
  have hσ := memLp_slPrimitive hδ.le (memLp_liouvillePotential hn)
  have hd_y1 : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℂ))
        (derivWithin (fun _ : ℝ ↦ (1 : ℂ)) (Icc 0 1) r) (Icc 0 1) r := fun r hr ↦ by
    have h0 := hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (1 : ℂ)
    rwa [h0.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
  have hd_y2 : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin (fun _ : ℝ ↦ (1 : ℂ)) (Icc 0 1))
        (-(0 : ℂ) ^ 2 * (n r : ℂ) * 1) (Icc 0 1) r := fun r hr ↦ by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul]
    exact (hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (0 : ℂ)).congr
      (fun t ht ↦ (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : ℂ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht))
      ((hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (1 : ℂ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one r hr))
  have hsol := isSturmLiouvilleSol_liouvillePullback hn hd_y1 hd_y2
  have hlin := SingularSturmLiouville.eq_linear_comb_of_isSturmLiouvilleSol hσ hsol hζ
  have hdw1 : derivWithin (fun _ : ℝ ↦ (1 : ℂ)) (Icc 0 1) 1 = 0 :=
    (hasDerivWithinAt_const 1 (Icc (0 : ℝ) 1) (1 : ℂ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  rw [one_mul, mul_one] at hlin
  rw [liouvilleRadius_zero hn, hdw1, mul_zero, zero_add, slPrimitive_zero,
    Complex.ofReal_zero, zero_mul, sub_zero, ← slPhi_apply, ← slS_apply] at hlin
  simpa [invInitN0_apply, invInitN1_apply, neg_zero] using hlin

/-- Zeroth-NSBF recovery formula `n(r(ζ))^{1/4} = n₀ (g₀(ζ) + 1) + n₁ (s₀(ζ)/3 + 1) ζ`
(`eq:RecoverR`) for every admissible refractive index `n` and `ζ ∈ (0, δ]`. -/
theorem liouvilleQuarter_eq_nsbfCoeffs {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (liouvilleDelta n)) :
    ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ) =
      (invInitN0 n : ℂ) * (nsbfCoeffG0 (liouvilleDelta n) (liouvillePotential n) ζ + 1) +
        (invInitN1 n : ℂ) *
          ((nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) ζ / 3 + 1) * (ζ : ℂ)) := by
  rw [← recoverRefractiveQuarter_of_slSol n (liouvilleDelta n) (liouvillePotential n) hζ.1.ne']
  exact liouvilleQuarter_eq_slSol hn (Ioc_subset_Icc_self hζ)

/-- Real-valued zeroth-NSBF recovery formula `n(r(ζ))^{1/4}` on `ζ ∈ (0, δ]`. -/
theorem liouvilleQuarter_eq_nsbfCoeffs_real {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (liouvilleDelta n)) :
    Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) =
      invInitN0 n * ((nsbfCoeffG0 (liouvilleDelta n) (liouvillePotential n) ζ).re + 1) +
        invInitN1 n *
          (((nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) ζ).re / 3 + 1) * ζ) := by
  have h := congrArg Complex.re (liouvilleQuarter_eq_nsbfCoeffs hn hζ)
  have hδ := liouvilleDelta_pos hn
  have hp := memLp_liouvillePotential hn
  have hζc : ζ ∈ Icc 0 (liouvilleDelta n) := Ioc_subset_Icc_self hζ
  have hgi := nsbfCoeffG0_im_eq_zero hδ.le hp hζc
  have hsi := nsbfCoeffS0_im_eq_zero hδ.le hp hζc
  have h3i : (nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) ζ / 3 + 1).im = 0 := by
    rw [Complex.add_im, Complex.one_im, add_zero, div_eq_mul_inv,
      show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by norm_num]
    simp [Complex.mul_im, hsi]
  have h3r : (nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) ζ / 3 + 1).re =
      (nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) ζ).re / 3 + 1 := by
    rw [Complex.add_re, Complex.one_re, div_eq_mul_inv,
      show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by norm_num]
    simp [Complex.mul_re, div_eq_mul_inv]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, hgi, h3i, h3r, mul_zero, zero_mul, sub_zero,
    add_zero] at h
  exact h

/-- Integral coordinate recovery `r(ζ) = 1 - ∫_0^ζ (1 / √(n(r(t)))) dt` (`eq:ChangeVariable`)
for every admissible refractive index `n` and `ζ ∈ [0, δ]`. -/
theorem liouvilleRadius_eq_one_sub_integral {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Icc 0 (liouvilleDelta n)) :
    liouvilleRadius n ζ = 1 - ∫ t in (0 : ℝ)..ζ, 1 / Real.sqrt (n (liouvilleRadius n t)) := by
  have hsub : Icc 0 ζ ⊆ Icc 0 (liouvilleDelta n) := Icc_subset_Icc_right hζ.2
  have hmaps : MapsTo (liouvilleRadius n) (Icc 0 (liouvilleDelta n)) (Icc 0 1) :=
    fun _ ht ↦ liouvilleRadius_mem_Icc hn ht
  have hsqrt_c : ContinuousOn (fun t : ℝ ↦ -1 / Real.sqrt (n (liouvilleRadius n t)))
      (Icc 0 (liouvilleDelta n)) :=
    continuousOn_const.div
      ((hn.continuousOn.comp (continuousOn_liouvilleRadius hn) hmaps).sqrt)
      fun t ht ↦ (Real.sqrt_pos.mpr (hn.pos (hmaps ht))).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hζ.1
    ((continuousOn_liouvilleRadius hn).mono hsub)
    (fun t ht ↦ (hasDerivWithinAt_liouvilleRadius hn (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hζ.2)))
    ((hsqrt_c.mono hsub).intervalIntegrable_of_Icc hζ.1)
  have hneg : (∫ t in (0 : ℝ)..ζ, -1 / Real.sqrt (n (liouvilleRadius n t))) =
      -(∫ t in (0 : ℝ)..ζ, 1 / Real.sqrt (n (liouvilleRadius n t))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [liouvilleRadius_zero hn, hneg] at hftc
  linarith

/-- Integral coordinate recovery `r(ζ)` in terms of `g₀(t)` and `s₀(t)` (`eq:ChangeVariable`)
for every admissible refractive index `n` and `ζ ∈ [0, δ]`. -/
theorem liouvilleRadius_eq_one_sub_integral_nsbf {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Icc 0 (liouvilleDelta n)) :
    liouvilleRadius n ζ =
      1 - ∫ t in (0 : ℝ)..ζ,
        1 / (invInitN0 n * ((nsbfCoeffG0 (liouvilleDelta n) (liouvillePotential n) t).re + 1) +
          invInitN1 n *
            (((nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) t).re / 3 + 1) * t)) ^ 2 := by
  rw [liouvilleRadius_eq_one_sub_integral hn hζ]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 ht
  have ht_ioc : t ∈ Ioc 0 (liouvilleDelta n) := by
    rw [uIoc_of_le hζ.1] at ht
    exact ⟨ht.1, ht.2.trans hζ.2⟩
  have hnr : 0 < n (liouvilleRadius n t) :=
    hn.pos (liouvilleRadius_mem_Icc hn (Ioc_subset_Icc_self ht_ioc))
  have hsq : Real.sqrt (n (liouvilleRadius n t)) =
      (Real.rpow (n (liouvilleRadius n t)) (1 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnr.le]
    norm_num
  rw [hsq, liouvilleQuarter_eq_nsbfCoeffs_real hn ht_ioc]

/-- Abel-formula identity `S(0, ζ) = n₀ n(r(ζ))^{1/4} (1 - r(ζ))` (`S2`) for every admissible
refractive index `n` and `ζ ∈ [0, δ]`. -/
theorem slS_zero_eq_abel_radius {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Icc 0 (liouvilleDelta n)) :
    slS (liouvilleDelta n) (liouvillePotential n) 0 ζ =
      (invInitN0 n : ℂ) * ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ) *
        ((1 - liouvilleRadius n ζ : ℝ) : ℂ) := by
  set δ := liouvilleDelta n
  set p := liouvillePotential n
  have hδ := liouvilleDelta_pos hn
  have hσ := memLp_slPrimitive hδ.le (memLp_liouvillePotential hn)
  let y : ℝ → ℂ := fun r ↦ ((1 - r : ℝ) : ℂ)
  have hd_y1 : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt y (derivWithin y (Icc 0 1) r) (Icc 0 1) r := fun r hr ↦ by
    have hd : HasDerivWithinAt y (-1 : ℂ) (Icc 0 1) r := by
      simpa [y] using (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)).ofReal_comp
    rwa [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]
  have hdy : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin y (Icc 0 1) r = -1 := fun r hr ↦ by
    have hd : HasDerivWithinAt y (-1 : ℂ) (Icc 0 1) r := by
      simpa [y] using (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)).ofReal_comp
    exact hd.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)
  have hd_y2 : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin y (Icc 0 1)) (-(0 : ℂ) ^ 2 * (n r : ℂ) * y r)
        (Icc 0 1) r := fun r hr ↦ by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul]
    exact (hasDerivWithinAt_const r (Icc (0 : ℝ) 1) (-1 : ℂ)).congr hdy (hdy r hr)
  have hsol := isSturmLiouvilleSol_liouvillePullback hn hd_y1 hd_y2
  have hlin := SingularSturmLiouville.eq_linear_comb_of_isSturmLiouvilleSol hσ hsol hζ
  rw [liouvilleRadius_zero hn, hdy 1 ⟨zero_le_one, le_rfl⟩, slPrimitive_zero,
    Complex.ofReal_zero, zero_mul, sub_zero] at hlin
  simp only [y, sub_self, Complex.ofReal_zero, zero_mul, mul_zero, add_zero, zero_add,
    mul_neg, mul_one, neg_neg, ← slS_apply] at hlin
  have hn1 : 0 < n 1 := hn.pos ⟨zero_le_one, le_rfl⟩
  have hmul : (invInitN0 n : ℂ) * ((Real.rpow (n 1) (-(1 / 4 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [invInitN0_apply]
    exact_mod_cast (by
      simp only [Real.rpow_eq_pow, Real.rpow_neg hn1.le]
      exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hn1 _).ne' :
      Real.rpow (n 1) (1 / 4 : ℝ) * Real.rpow (n 1) (-(1 / 4 : ℝ)) = 1)
  have hlin' := congrArg (fun z : ℂ ↦ (invInitN0 n : ℂ) * z) hlin
  rw [← mul_assoc _ _ (slS δ p 0 ζ), hmul, one_mul] at hlin'
  rw [← hlin']
  push_cast
  ring

/-- Algebraic Abel-formula coordinate inversion `NewChangeVariable` (`eq. 31`) for every
admissible refractive index `n` and `ζ ∈ (0, δ]`. -/
theorem liouvilleRadius_eq_abelInversion {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (liouvilleDelta n)) :
    liouvilleRadius n ζ =
      1 - ((nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) ζ).re + 3) * ζ /
        (3 * invInitN0 n ^ 2 *
            ((nsbfCoeffG0 (liouvilleDelta n) (liouvillePotential n) ζ).re + 1) +
          invInitN0 n * invInitN1 n *
            ((nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) ζ).re + 3) * ζ) := by
  set δ := liouvilleDelta n
  set p := liouvillePotential n
  have hζ_icc : ζ ∈ Icc 0 δ := Ioc_subset_Icc_self hζ
  have hn1 : 0 < n 1 := hn.pos ⟨zero_le_one, le_rfl⟩
  have hnζ : 0 < n (liouvilleRadius n ζ) := hn.pos (liouvilleRadius_mem_Icc hn hζ_icc)
  have hS1 : (slS δ p 0 ζ).re =
      invInitN0 n * Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) *
        (1 - liouvilleRadius n ζ) := by
    have h := congrArg Complex.re (slS_zero_eq_abel_radius hn hζ_icc)
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero] at h
    exact h
  have hS2 : (slS δ p 0 ζ).re = ((nsbfCoeffS0 δ p ζ).re / 3 + 1) * ζ := by
    have h := congrArg Complex.re (nsbfCoeffS0_eq δ p hζ.1.ne')
    rw [div_eq_mul_inv, show (3 : ℂ)⁻¹ = ((3⁻¹ : ℝ) : ℂ) by norm_num] at h
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at h
    simpa only [← div_eq_mul_inv] using h
  have hu := liouvilleQuarter_eq_nsbfCoeffs_real hn hζ
  have hn0 : invInitN0 n ≠ 0 := invInitN0_ne_zero hn1
  have hu_pos : 0 < Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos hnζ _
  have hden : 3 * invInitN0 n ^ 2 * ((nsbfCoeffG0 δ p ζ).re + 1) +
      invInitN0 n * invInitN1 n * ((nsbfCoeffS0 δ p ζ).re + 3) * ζ ≠ 0 := by
    have h3nu : 3 * (invInitN0 n * Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ)) =
        3 * invInitN0 n ^ 2 * ((nsbfCoeffG0 δ p ζ).re + 1) +
          invInitN0 n * invInitN1 n * ((nsbfCoeffS0 δ p ζ).re + 3) * ζ := by
      rw [hu]; ring
    rw [← h3nu]
    exact mul_ne_zero three_ne_zero (mul_ne_zero hn0 hu_pos.ne')
  exact abelInversion_radius_real hS1 hS2 hu hn0 hden

/-- Boundary-smooth (`n'(1) = 0`) specialization `eq:-2` (`eq. 32`) of
`liouvilleRadius_eq_abelInversion` for every admissible refractive index `n` and `ζ ∈ (0, δ]`. -/
theorem liouvilleRadius_eq_abelInversion_of_deriv_one_eq_zero {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) (hdn1 : derivWithin n (Icc (0 : ℝ) 1) 1 = 0)
    {ζ : ℝ} (hζ : ζ ∈ Ioc 0 (liouvilleDelta n)) :
    liouvilleRadius n ζ =
      1 - ((nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) ζ).re + 3) * ζ /
        (3 * invInitN0 n ^ 2 *
          ((nsbfCoeffG0 (liouvilleDelta n) (liouvillePotential n) ζ).re + 1)) := by
  have hn1_zero : invInitN1 n = 0 := by simp [invInitN1_apply, hdn1]
  have h := liouvilleRadius_eq_abelInversion hn hζ
  rw [hn1_zero, mul_zero, zero_mul, zero_mul, add_zero] at h
  exact h

/-- Endpoint identity `S(0, δ) = n₀ n(0)^{1/4}` (`S3`) for every admissible refractive index `n`. -/
theorem slS_zero_delta_eq {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    slS (liouvilleDelta n) (liouvillePotential n) 0 (liouvilleDelta n) =
      (invInitN0 n : ℂ) * ((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ) := by
  have hδ := liouvilleDelta_pos hn
  have h := slS_zero_eq_abel_radius hn ⟨hδ.le, le_rfl⟩
  simpa [liouvilleRadius_delta hn] using h

/-- Endpoint identity `φ(0, δ) = n(0)^{1/4} (1 - n₀ n₁) / n₀` (`AuxPhi`) for every admissible
refractive index `n`. -/
theorem slPhi_zero_delta_eq {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    slPhi (liouvilleDelta n) (liouvillePotential n) 0 (liouvilleDelta n) =
      ((Real.rpow (n 0) (1 / 4 : ℝ) : ℝ) : ℂ) *
        (1 - (invInitN0 n : ℂ) * (invInitN1 n : ℂ)) / (invInitN0 n : ℂ) := by
  have hδ := liouvilleDelta_pos hn
  have hn0 : (invInitN0 n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (invInitN0_ne_zero (hn.pos ⟨zero_le_one, le_rfl⟩))
  have hMain := liouvilleQuarter_eq_slSol hn ⟨hδ.le, le_rfl⟩
  rw [liouvilleRadius_delta hn] at hMain
  exact (prop_endpoint_S0_phi0 (slS_zero_delta_eq hn) hMain hn0).1

/-- Endpoint relation `S(0, δ) (1 - n₀ n₁) = n₀² φ(0, δ)` (`AuxS_Phi`) for every admissible
refractive index `n`. -/
theorem slS_mul_eq_slPhi_delta {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    slS (liouvilleDelta n) (liouvillePotential n) 0 (liouvilleDelta n) *
        (1 - (invInitN0 n : ℂ) * (invInitN1 n : ℂ)) =
      (invInitN0 n : ℂ) ^ 2 *
        slPhi (liouvilleDelta n) (liouvillePotential n) 0 (liouvilleDelta n) := by
  have hδ := liouvilleDelta_pos hn
  have hn0 : (invInitN0 n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (invInitN0_ne_zero (hn.pos ⟨zero_le_one, le_rfl⟩))
  have hMain := liouvilleQuarter_eq_slSol hn ⟨hδ.le, le_rfl⟩
  rw [liouvilleRadius_delta hn] at hMain
  exact (prop_endpoint_S0_phi0 (slS_zero_delta_eq hn) hMain hn0).2

/-- Endpoint NSBF coefficient compatibility `endpointRelCoefs n (g₀(δ)) (s₀(δ))` (`relCoefs`)
for every admissible refractive index `n`. -/
theorem endpointRelCoefs_slCoeffs {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n) :
    endpointRelCoefs n
      (nsbfCoeffG0 (liouvilleDelta n) (liouvillePotential n) (liouvilleDelta n))
      (nsbfCoeffS0 (liouvilleDelta n) (liouvillePotential n) (liouvilleDelta n)) := by
  have hδ := liouvilleDelta_pos hn
  exact relCoefs_of_auxS_phi (nsbfCoeffG0_eq _ _ _) (nsbfCoeffS0_eq _ _ hδ.ne')
    (hn.pos ⟨zero_le_one, le_rfl⟩) (slS_mul_eq_slPhi_delta hn)

end

end Papers.arxiv_2507_16554
