/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuji Nakatsukasa and Lloyd N. Trefethen,
   "Applications of AAA rational approximation", arXiv:2510.16237 (v1),
   https://arxiv.org/abs/2510.16237 (DOI: https://doi.org/10.1017/S0962492925100263). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HermiteRationalIntegral
public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Analysis.Complex.LogarithmicConjugation
public import TauCeti.Analysis.Contour.Cauchy.HomologyFormula

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.NumericalAnalysis.Quadrature.CauchyTransform
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.HomologyCauchy

/-!
# Potential Theory, Quadrature, Logarithmic Conjugation, and Rational Hilbert Transforms

Formalization of Potential Theory, Quadrature, Logarithmic Conjugation, and Rational Hilbert
Transforms in `p.tex` (*Applications of AAA rational approximation*, Nakatsukasa–Trefethen) under
standard Lean axioms:

1. **Rational Hermite contour integral formulas (Section 12, Theorem 12.1)**:
   - Classical `(n + 1)`-point Walsh–Gonchar Hermite formula (`hermiteIntegralNPlusOne`).
   - Stahl's `(2n + 1)`-point squared-denominator Hermite formula for both distinct nodes
     (`hermiteIntegralTwoNPlusOneSimple`) and confluent/repeated nodes
     (`hermiteIntegralTwoNPlusOneConfluent`), its circle specialization
     (`hermiteCircleTwoNPlusOne`), the nontrivial witness `hermiteStahlWitness`, and the
     generalized degree-`n` companion-polynomial extension (`hermiteIntegralCompanionPoly`).
2. **Quadrature via rational approximation of the Cauchy transform (Section 22)**:
   - Interval Cauchy transform `cauchyTransformInterval` and simple-pole rational approximant
     `simplePoleRational`, the Fubini dual contour representation `quadrature_fubini_identity`,
     the residue quadrature formula `quadrature_residue_formula`, and the contour quadrature error
     bounds `quadrature_error_bound` and `quadrature_interval_error_bound`.
3. **Logarithmic conjugation theorem (Section 24, Theorem 24.1)**:
   - Axler's logarithmic conjugation theorem (`logarithmic_conjugation_theorem`), the
     hole-free harmonic-conjugate specialization (`simply_connected_harmonic_conjugate`), and the
     annulus non-vacuity witness (`annulus_logarithmic_conjugation_witness`).
4. **Rational Wiener–Hopf splitting and Hilbert transform symmetry (Section 28)**:
   - Schwarz-reflection symmetry, half-plane analyticity, real-axis evaluation, and both the
     harmonic-conjugate formula `v(t) = 2 Im(rPlus(t))` and its pointwise principal-value Hilbert
     transform `Complex.hilbertTransformPV` (`rational_wienerHopf_real_symmetry`), together with a
     concrete witness (`rational_wienerHopf_witness`).

## Main declarations

* `Papers.arxiv_2510_16237.PotentialAndHarmonic.hermiteIntegralNPlusOne`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.hermiteIntegralTwoNPlusOneSimple`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.hermiteIntegralTwoNPlusOneConfluent`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.hermiteCircleTwoNPlusOne`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.hermiteStahlWitness`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.hermiteIntegralCompanionPoly`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.cauchyTransformInterval`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.simplePoleRational`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.quadrature_residue_formula`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.quadrature_error_bound`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.quadrature_fubini_identity`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.quadrature_interval_error_bound`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.logarithmic_conjugation_theorem`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.simply_connected_harmonic_conjugate`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.annulus_logarithmic_conjugation_witness`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.rational_wienerHopf_real_symmetry`
* `Papers.arxiv_2510_16237.PotentialAndHarmonic.rational_wienerHopf_witness`

## Source correspondence

In `p.tex`:

* Section 12 (`p.tex:2616–2629`): `hermiteIntegralNPlusOne`.
* Section 12, Theorem 12.1 (`p.tex:2804–2823`):
  `hermiteIntegralTwoNPlusOneSimple`, `hermiteIntegralTwoNPlusOneConfluent`,
  `hermiteCircleTwoNPlusOne`, `hermiteStahlWitness`. Note: in `p.tex:2804–2823`, the conclusion
  is asserted "for any `z ∈ Ω`", omitting the non-pole guard `∀ k, z ≠ π k` when a pole `π k`
  lies in `Ω`. See `README.md#formalization-notes`.
* Section 12, companion-polynomial remark (`p.tex:2830–2835`): `hermiteIntegralCompanionPoly`.
* Quadrature (`p.tex:4775–4826`):
  `cauchyTransformInterval`, `simplePoleRational`, `quadrature_fubini_identity`,
  `quadrature_residue_formula`, `quadrature_error_bound`, `quadrature_interval_error_bound`.
* Section 24, Theorem 24.1 (`p.tex:5211–5223`): `logarithmic_conjugation_theorem`,
  `simply_connected_harmonic_conjugate`, `annulus_logarithmic_conjugation_witness`.
* Hilbert transform (`p.tex:6213, 6250–6268`):
  `rational_wienerHopf_real_symmetry`, `rational_wienerHopf_witness`.
-/

public section

open Bornology Complex Filter InnerProductSpace MeasureTheory Metric Polynomial Set
open scoped Interval Real Topology

namespace Papers.arxiv_2510_16237.PotentialAndHarmonic

/-! ### 1. Rational Hermite Contour Integral Formulas -/

section HermiteIntegrals

/-- **Classical `(n + 1)`-point rational Hermite contour integral formula.** For `f` holomorphic on
an open set `U`, a closed piecewise-`C¹` curve `γ` in `U` that is null-homologous in `U`,
pairwise distinct interpolation nodes `ζ : Fin (n + 1) → ℂ` inside `U` enclosed once by `γ`, and a
rational function `p / q` with `p.natDegree ≤ n` interpolating `f` at every `ζ k`, the error
`f z - p.eval z / q.eval z` at any enclosed off-curve point `z ∈ U` with `q.eval z ≠ 0` is given
by the `(2πi)⁻¹`-normalized contour integral with potential
`(Complex.nodalPolyComplex ζ).eval w / q.eval w`. -/
theorem hermiteIntegralNPlusOne {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {ζ : Fin (n + 1) → ℂ} (hζ_inj : Function.Injective ζ) (hζU : ∀ k, ζ k ∈ U)
    {p q : ℂ[X]} (hp : p.natDegree ≤ n)
    (hinterp : ∀ k, f (ζ k) * q.eval (ζ k) = p.eval (ζ k))
    (hwind_ζ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ k) = 1)
    (hoff_ζ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ k)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hqz : q.eval z ≠ 0) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          (((Complex.nodalPolyComplex ζ).eval z / q.eval z) /
            ((Complex.nodalPolyComplex ζ).eval (γ t) / q.eval (γ t)) *
            (f (γ t) / (γ t - z))) :=
  Complex.sub_rational_eq_contourIntegral_hermite_n_plus_one hU hf hγ hγU hclosed hnull
    hζ_inj hζU hp hinterp hwind_ζ hoff_ζ hzU hz_off hwind_z hqz

/-- **Stahl's `(2n + 1)`-point rational Hermite integral formula (distinct nodes).** For `f`
holomorphic on an open set `U`, a closed piecewise-`C¹` curve `γ` in `U` that is null-homologous
in `U`, pairwise distinct interpolation points `ζ : Fin (2 * n + 1) → ℂ` in `U` enclosed once by
`γ`, and `r(w) = p(w) / ∏ k, (w - poles k)` with `p.natDegree ≤ n` interpolating `f` at every
`ζ k`, the error at any enclosed off-curve point `z ∈ U` satisfies the squared-denominator contour
integral formula. Requires the non-pole guard `∀ k, z ≠ poles k` (documented in
`README.md#formalization-notes`,
since if `z = poles k ∈ U` then `r` has a pole at `z`). -/
theorem hermiteIntegralTwoNPlusOneSimple {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {ζ : Fin (2 * n + 1) → ℂ} (hζ_inj : Function.Injective ζ) (hζU : ∀ k, ζ k ∈ U)
    {p : ℂ[X]} (hp : p.natDegree ≤ n) (poles : Fin n → ℂ)
    (hinterp : ∀ k, f (ζ k) * (∏ j : Fin n, (ζ k - poles j)) = p.eval (ζ k))
    (hwind_ζ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ k) = 1)
    (hoff_ζ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ k)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hz_nonpole : ∀ k, z ≠ poles k) :
    f z - p.eval z / (∏ k : Fin n, (z - poles k)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          (((∏ k : Fin (2 * n + 1), (z - ζ k)) / (∏ k : Fin n, (z - poles k) ^ 2)) /
            ((∏ k : Fin (2 * n + 1), (γ t - ζ k)) / (∏ k : Fin n, (γ t - poles k) ^ 2)) *
            (f (γ t) / (γ t - z))) := by
  let q : ℂ[X] := Complex.nodalPolyComplex poles
  have hq_deg : q.natDegree ≤ n := (Complex.natDegree_nodalPolyComplex poles).le
  have hqz : q.eval z ≠ 0 := Complex.nodalPolyComplex_eval_ne_zero hz_nonpole
  have hinterp' : ∀ k, f (ζ k) * q.eval (ζ k) = p.eval (ζ k) := by
    intro k
    simpa only [q, Complex.nodalPolyComplex_eval] using hinterp k
  have hmain := Complex.sub_rational_eq_contourIntegral_hermite_two_n_plus_one hU hf hγ hγU hclosed
    hnull hζ_inj hζU hp hq_deg hinterp' hwind_ζ hoff_ζ hzU hz_off hwind_z hqz
  simpa only [q, Complex.nodalPolyComplex_eval, Finset.prod_pow] using hmain

/-- **Stahl's `(2n + 1)`-point rational Hermite integral formula (confluent nodes and poles).**
Allows arbitrary multiplicities among the `2 * n + 1` interpolation nodes `ζ` and the `n` finite
poles `poles`, encoded via the holomorphic nodal divisibility condition
`f w * ∏ k, (w - poles k) - p.eval w = (∏ k, (w - ζ k)) * h w` on `U`. Requires the non-pole guard
`∀ k, z ≠ poles k` (documented in `README.md#formalization-notes`, since if `z = poles k ∈ U` then
`r` has a pole at
`z`). -/
theorem hermiteIntegralTwoNPlusOneConfluent {U : Set ℂ} (hU : IsOpen U)
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : TauCeti.IsPiecewiseC1On γ a b)
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hclosed : γ a = γ b)
    (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {ζ : Fin (2 * n + 1) → ℂ} {p : ℂ[X]} (hp : p.natDegree ≤ n) (poles : Fin n → ℂ)
    {f : ℂ → ℂ}
    (hfactor : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      ∀ w ∈ U, f w * (∏ k : Fin n, (w - poles k)) - p.eval w =
        (∏ k : Fin (2 * n + 1), (w - ζ k)) * h w)
    (hwind_ζ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ k) = 1)
    (hoff_ζ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ k)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hz_nonpole : ∀ k, z ≠ poles k) :
    f z - p.eval z / (∏ k : Fin n, (z - poles k)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          (((∏ k : Fin (2 * n + 1), (z - ζ k)) / (∏ k : Fin n, (z - poles k) ^ 2)) /
            ((∏ k : Fin (2 * n + 1), (γ t - ζ k)) / (∏ k : Fin n, (γ t - poles k) ^ 2)) *
            (f (γ t) / (γ t - z))) := by
  let q : ℂ[X] := ∏ k : Fin n, (X - C (poles k))
  have hq_eq : q = Complex.nodalPolyComplex poles := (Complex.nodalPolyComplex_def poles).symm
  have hdeg : p.natDegree + q.natDegree ≤ 2 * n := by
    rw [hq_eq, Complex.natDegree_nodalPolyComplex]
    omega
  have hqz : q.eval z ≠ 0 := by
    rw [hq_eq]
    exact Complex.nodalPolyComplex_eval_ne_zero hz_nonpole
  have hfactor' : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      ∀ w ∈ U, f w * q.eval w - p.eval w = (Complex.nodalPolyComplex ζ).eval w * h w := by
    obtain ⟨h, hh_diff, hh_eq⟩ := hfactor
    refine ⟨h, hh_diff, fun w hw ↦ ?_⟩
    simpa only [hq_eq, Complex.nodalPolyComplex_eval] using hh_eq w hw
  have hmain := Complex.sub_rational_eq_contourIntegral_hermiteWeight hU hγ hγU hclosed hnull
    (M := 2 * n) hdeg hwind_ζ hoff_ζ hfactor' hzU hz_off hwind_z hqz hqz
  simpa only [Complex.hermiteWeight_eq_div_sq, hq_eq, Complex.nodalPolyComplex_eval,
    Finset.prod_pow] using hmain

/-- **Circle specialization of Stahl's `(2n + 1)`-point Hermite integral formula.** For `f`
holomorphic on an open neighborhood `U` of `closedBall c R` (`0 < R`), pairwise distinct nodes
`ζ : Fin (2 * n + 1) → ℂ` inside `ball c R`, `p` of degree `≤ n`, poles `poles : Fin n → ℂ` with
`f (ζ k) * ∏ j, (ζ k - poles j) = p.eval (ζ k)`, and `z ∈ ball c R` satisfying
`∀ k, z ≠ poles k`, the error equals the squared-denominator circle integral over `C(c, R)`. -/
theorem hermiteCircleTwoNPlusOne {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ U) {n : ℕ} {ζ : Fin (2 * n + 1) → ℂ}
    (hζ_inj : Function.Injective ζ) (hζ_ball : ∀ k, ζ k ∈ ball c R)
    {p : ℂ[X]} (hp : p.natDegree ≤ n) (poles : Fin n → ℂ)
    (hinterp : ∀ k, f (ζ k) * (∏ j : Fin n, (ζ k - poles j)) = p.eval (ζ k))
    {z : ℂ} (hz_ball : z ∈ ball c R) (hz_nonpole : ∀ k, z ≠ poles k) :
    f z - p.eval z / (∏ k : Fin n, (z - poles k)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(c, R),
          (((∏ k : Fin (2 * n + 1), (z - ζ k)) / (∏ k : Fin n, (z - poles k) ^ 2)) /
            ((∏ k : Fin (2 * n + 1), (w - ζ k)) / (∏ k : Fin n, (w - poles k) ^ 2))) *
            (f w / (w - z)) := by
  let q : ℂ[X] := Complex.nodalPolyComplex poles
  have hq_deg : q.natDegree ≤ n := (Complex.natDegree_nodalPolyComplex poles).le
  have hqz : q.eval z ≠ 0 := Complex.nodalPolyComplex_eval_ne_zero hz_nonpole
  have hinterp' : ∀ k, f (ζ k) * q.eval (ζ k) = p.eval (ζ k) := by
    intro k
    simpa only [q, Complex.nodalPolyComplex_eval] using hinterp k
  have hmain := Complex.sub_rational_eq_circleIntegral_hermite_two_n_plus_one hU hf hR hsub
    hζ_inj hζ_ball hp hq_deg hinterp' hz_ball hqz
  simpa only [q, Complex.nodalPolyComplex_eval, Finset.prod_pow] using hmain

/-- **Nontrivial witness for Stahl's `(2n + 1)`-point Hermite formula (`n = 1`).** For
`f z = (z - 2)⁻²` on `ball 0 (7 / 4)`, nodes `ζ = ![0, 1, -1]` in `ball 0 (3 / 2)`, and
`r(z) = (z + 4) / (-11 * z + 16)`, the error at `z = 1 / 2` is `1 / 63 ≠ 0` and equals the
squared-denominator circle integral over `C(0, 3 / 2)`. -/
theorem hermiteStahlWitness :
    let f : ℂ → ℂ := fun z ↦ ((z - 2) ^ 2)⁻¹
    let ζ : Fin 3 → ℂ := ![0, 1, -1]
    let p : ℂ[X] := X + C 4
    let q : ℂ[X] := C (-11) * X + C 16
    let z : ℂ := 1 / 2
    f z - p.eval z / q.eval z = 1 / 63 ∧
      (1 / 63 : ℂ) ≠ 0 ∧
      f z - p.eval z / q.eval z =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ w in C(0, (3 / 2 : ℝ)),
            (((Complex.nodalPolyComplex ζ).eval z / (q.eval z) ^ 2) /
              ((Complex.nodalPolyComplex ζ).eval w / (q.eval w) ^ 2)) * (f w / (w - z)) :=
  Complex.stahl_two_n_plus_one_witness

/-- **Generalized companion-polynomial `(2n + 1)`-point Hermite integral formula.** The second
denominator factor in Stahl's `(2n + 1)`-point potential does not need to equal `q`: for any
polynomial `q₂ : ℂ[X]` with `q₂.natDegree ≤ n` and `q₂.eval z ≠ 0`, the contour integral formula
holds with generalized Hermite weight `Complex.hermiteWeight ζ q q₂`. -/
theorem hermiteIntegralCompanionPoly {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} {ζ : Fin (2 * n + 1) → ℂ} {p q q₂ : ℂ[X]}
    (hp : p.natDegree ≤ n) (hq₂ : q₂.natDegree ≤ n)
    (hwind_ζ : ∀ k, TauCeti.Contour.windingNumber γ a b (ζ k) = 1)
    (hoff_ζ : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ ζ k)
    (hfactor : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧
      ∀ w ∈ U, f w * q.eval w - p.eval w = (Complex.nodalPolyComplex ζ).eval w * h w)
    {z : ℂ} (hzU : z ∈ U) (hz_off : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hwind_z : TauCeti.Contour.windingNumber γ a b z = 1)
    (hqz : q.eval z ≠ 0) (hq₂z : q₂.eval z ≠ 0) :
    f z - p.eval z / q.eval z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ t in a..b, deriv γ t •
          ((Complex.hermiteWeight ζ q q₂ z / Complex.hermiteWeight ζ q q₂ (γ t)) *
            (f (γ t) / (γ t - z))) :=
  Complex.sub_rational_eq_contourIntegral_hermiteWeight hU hγ hγU hclosed hnull
    (M := 2 * n) (by omega) hwind_ζ hoff_ζ hfactor hzU hz_off hwind_z hqz hq₂z

end HermiteIntegrals

/-! ### 2. Quadrature Formulas via Cauchy Transform Approximation -/

section Quadrature

/-- The **Cauchy transform** of a weight function `w : ℝ → ℂ` over the real interval `[c, d]`:
`C(s) = (2πi)⁻¹ ∫_c^d w(x) / (s - x) dx`. -/
@[nolint defsWithUnderscore]
noncomputable def cauchyTransformInterval (w : ℝ → ℂ) (c d : ℝ) (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ x in c..d, w x / (s - (x : ℂ))

/-- Definitional unfolding of `cauchyTransformInterval`. -/
theorem cauchyTransformInterval_def (w : ℝ → ℂ) (c d : ℝ) (s : ℂ) :
    cauchyTransformInterval w c d s =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ x in c..d, w x / (s - (x : ℂ)) := by
  unfold cauchyTransformInterval; rfl

/-- A **simple-pole rational function** in partial-fraction form:
`r(s) = C₀ + ∑ k, res k / (s - poles k)`. -/
@[nolint defsWithUnderscore]
noncomputable def simplePoleRational {n : ℕ} (C₀ : ℂ) (poles res : Fin n → ℂ) (s : ℂ) : ℂ :=
  C₀ + ∑ k : Fin n, res k / (s - poles k)

/-- Definitional unfolding of `simplePoleRational`. -/
theorem simplePoleRational_def {n : ℕ} (C₀ : ℂ) (poles res : Fin n → ℂ) (s : ℂ) :
    simplePoleRational C₀ poles res s = C₀ + ∑ k : Fin n, res k / (s - poles k) := by
  unfold simplePoleRational; rfl

/-- **Cauchy-transform rational quadrature identity.** If `f` is holomorphic on an open set `U`,
`γ` is a closed piecewise-`C¹` curve in `U` that is null-homologous in `U`, and all poles `poles k`
of `r(s) = C₀ + ∑ k, res k / (s - poles k)` lie off `γ` with winding number `1`, then integrating
`f * r` along `γ` yields the exact residue quadrature rule `2πi ∑ k, res k * f (poles k)`. -/
theorem quadrature_residue_formula {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {n : ℕ} (C₀ : ℂ) (poles res : Fin n → ℂ)
    (hwind : ∀ k, TauCeti.Contour.windingNumber γ a b (poles k) = 1)
    (hpoles_off : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ poles k) :
    ∫ t in a..b, deriv γ t • (f (γ t) * simplePoleRational C₀ poles res (γ t)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ k : Fin n, res k * f (poles k) := by
  have hint_const : IntervalIntegrable (fun t ↦ deriv γ t • (C₀ * f (γ t))) volume a b :=
    hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo (E := ℂ) (s := U)
      ((continuousOn_const (c := C₀)).mul hf.continuousOn) hγU
  have hf_img : ContinuousOn f (γ '' uIcc a b) :=
    hf.continuousOn.mono (image_subset_iff.mpr hγU)
  have hint_pole : ∀ k : Fin n,
      IntervalIntegrable (fun t ↦ deriv γ t • (res k * (f (γ t) / (γ t - poles k))))
        volume a b := by
    intro k
    refine hγ.intervalIntegrable_deriv_smul_comp
      (f := fun w ↦ res k * (f w / (w - poles k))) ?_
    refine continuousOn_const.mul (hf_img.div
      (continuousOn_id.sub continuousOn_const) fun w hw ↦ ?_)
    obtain ⟨t, ht, rfl⟩ := hw
    exact sub_ne_zero.mpr (hpoles_off k t ht)
  have hcongr : EqOn
      (fun t ↦ deriv γ t • (f (γ t) * simplePoleRational C₀ poles res (γ t)))
      (fun t ↦ deriv γ t • (C₀ * f (γ t)) +
        ∑ k : Fin n, deriv γ t • (res k * (f (γ t) / (γ t - poles k)))) (uIcc a b) := by
    intro t _
    simp only [simplePoleRational_def, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  rw [intervalIntegral.integral_congr hcongr]
  have hint_sum : IntervalIntegrable
      (fun t ↦ ∑ k : Fin n, deriv γ t • (res k * (f (γ t) / (γ t - poles k)))) volume a b := by
    convert IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_pole k
    simp
  rw [intervalIntegral.integral_add hint_const hint_sum]
  have hconst_zero : ∫ t in a..b, deriv γ t • (C₀ * f (γ t)) = 0 :=
    TauCeti.Contour.homologyCauchyTheorem hU γ a b hγ hγU hclosed (hf.const_mul C₀) hnull
  rw [hconst_zero, zero_add,
    intervalIntegral.integral_finsetSum fun k _ ↦ hint_pole k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpull :
      (∫ t in a..b, deriv γ t • (res k * (f (γ t) / (γ t - poles k)))) =
        res k * ∫ t in a..b, deriv γ t • (f (γ t) / (γ t - poles k)) := by
    have hrew : (fun t ↦ deriv γ t • (res k * (f (γ t) / (γ t - poles k)))) =
        fun t ↦ res k * (deriv γ t • (f (γ t) / (γ t - poles k))) := by
      ext t
      simp only [smul_eq_mul]
      ring
    rw [hrew, intervalIntegral.integral_const_mul]
  have hcauchy := TauCeti.Contour.cauchyIntegralFormula_nullHomologous hU hf hγ hγU hclosed
    hnull (hpoles_off k)
  rw [hpull, hcauchy, hwind k, mul_one]
  ring

/-- **Contour quadrature error bound.** If `f`, `Cfun`, and `r` are continuous along the trace of
a piecewise-`C¹` curve `γ` on `[a, b]` (`a ≤ b`), with `‖Cfun (γ t) - r (γ t)‖ ≤ ε` and
`‖f (γ t)‖ ≤ M` on `[a, b]`, then the difference between the contour integrals of `f * Cfun` and
`f * r` along `γ` is bounded by `ε * (∫ t in a..b, ‖deriv γ t‖) * M`. -/
theorem quadrature_error_bound {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b)
    {f Cfun r : ℂ → ℂ}
    (hf : ContinuousOn f (γ '' Icc a b))
    (hC : ContinuousOn Cfun (γ '' Icc a b))
    (hr : ContinuousOn r (γ '' Icc a b))
    {ε M : ℝ}
    (hdiff : ∀ t ∈ Icc a b, ‖Cfun (γ t) - r (γ t)‖ ≤ ε)
    (hfM : ∀ t ∈ Icc a b, ‖f (γ t)‖ ≤ M) :
    ‖(∫ t in a..b, deriv γ t • (f (γ t) * Cfun (γ t))) -
        (∫ t in a..b, deriv γ t • (f (γ t) * r (γ t)))‖ ≤
      ε * (∫ t in a..b, ‖deriv γ t‖) * M := by
  have hf_uIcc : ContinuousOn f (γ '' uIcc a b) := by rwa [uIcc_of_le hab]
  have hC_uIcc : ContinuousOn Cfun (γ '' uIcc a b) := by rwa [uIcc_of_le hab]
  have hr_uIcc : ContinuousOn r (γ '' uIcc a b) := by rwa [uIcc_of_le hab]
  have hint_C : IntervalIntegrable (fun t ↦ deriv γ t • (f (γ t) * Cfun (γ t))) volume a b :=
    hγ.intervalIntegrable_deriv_smul_comp (hf_uIcc.mul hC_uIcc)
  have hint_r : IntervalIntegrable (fun t ↦ deriv γ t • (f (γ t) * r (γ t))) volume a b :=
    hγ.intervalIntegrable_deriv_smul_comp (hf_uIcc.mul hr_uIcc)
  have hsub :
      (∫ t in a..b, deriv γ t • (f (γ t) * Cfun (γ t))) -
          (∫ t in a..b, deriv γ t • (f (γ t) * r (γ t))) =
        ∫ t in a..b, deriv γ t • (f (γ t) * (Cfun (γ t) - r (γ t))) := by
    rw [← intervalIntegral.integral_sub hint_C hint_r]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  rw [hsub]
  have hint_diff :
      IntervalIntegrable (fun t ↦ deriv γ t • (f (γ t) * (Cfun (γ t) - r (γ t)))) volume a b :=
    hγ.intervalIntegrable_deriv_smul_comp (hf_uIcc.mul (hC_uIcc.sub hr_uIcc))
  have hnorm_le :
      ‖∫ t in a..b, deriv γ t • (f (γ t) * (Cfun (γ t) - r (γ t)))‖ ≤
        ∫ t in a..b, ‖deriv γ t • (f (γ t) * (Cfun (γ t) - r (γ t)))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have hmono :
      (∫ t in a..b, ‖deriv γ t • (f (γ t) * (Cfun (γ t) - r (γ t)))‖) ≤
        ∫ t in a..b, (ε * M) * ‖deriv γ t‖ := by
    refine intervalIntegral.integral_mono_on hab hint_diff.norm
      (hγ.intervalIntegrable_deriv.norm.const_mul (ε * M)) fun t ht ↦ ?_
    have h0_f : 0 ≤ ‖f (γ t)‖ := norm_nonneg _
    have h0_diff : 0 ≤ ‖Cfun (γ t) - r (γ t)‖ := norm_nonneg _
    rw [smul_eq_mul, norm_mul, norm_mul]
    calc ‖deriv γ t‖ * (‖f (γ t)‖ * ‖Cfun (γ t) - r (γ t)‖)
        ≤ ‖deriv γ t‖ * (M * ε) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul (hfM t ht) (hdiff t ht) h0_diff (h0_f.trans (hfM t ht))
      _ = (ε * M) * ‖deriv γ t‖ := by ring
  rw [intervalIntegral.integral_const_mul] at hmono
  calc ‖∫ t in a..b, deriv γ t • (f (γ t) * (Cfun (γ t) - r (γ t)))‖
      ≤ ∫ t in a..b, ‖deriv γ t • (f (γ t) * (Cfun (γ t) - r (γ t)))‖ := hnorm_le
    _ ≤ (ε * M) * ∫ t in a..b, ‖deriv γ t‖ := hmono
    _ = ε * (∫ t in a..b, ‖deriv γ t‖) * M := by ring

/-- **Fubini dual contour representation for interval quadrature (`p.tex:4780–4787`).**
If `f` is holomorphic on an open set `U`, `γ` is a closed piecewise-`C¹` curve in `U` that is
null-homologous in `U`, `c ≤ d`, `w : ℝ → ℂ` is interval-integrable on `[c, d]`, and `[c, d]`
lies in `U` off `γ` with winding number `1`, then
`∫ x in c..d, w x * f x = ∫ t in a..b, deriv γ t • (f (γ t) * cauchyTransformInterval w c d (γ t))`.
-/
theorem quadrature_fubini_identity {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {c d : ℝ} (hcd : c ≤ d) {w : ℝ → ℂ} (hw : IntervalIntegrable w volume c d)
    (hIcc_U : ∀ x ∈ Icc c d, (x : ℂ) ∈ U)
    (hIcc_off : ∀ x ∈ Icc c d, ∀ t ∈ uIcc a b, γ t ≠ (x : ℂ))
    (hIcc_wind : ∀ x ∈ Icc c d, TauCeti.Contour.windingNumber γ a b (x : ℂ) = 1) :
    ∫ x in c..d, w x * f (x : ℂ) =
      ∫ t in a..b, deriv γ t • (f (γ t) * cauchyTransformInterval w c d (γ t)) := by
  let Γ : TauCeti.Contour.Cycle :=
    FreeAbelianGroup.of (TauCeti.Contour.PiecewiseC1ClosedCurve.of γ hγ hclosed)
  have hΓU : Γ.IsIn U := (TauCeti.Contour.Cycle.isIn_of_raw_iff γ hγ hclosed U).mpr hγU
  have hnull' : Γ.IsNullHomologous U := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro z hz
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw]
    exact (TauCeti.Contour.isNullHomologous_iff.mp hnull) z hz
  have htrace : TauCeti.Contour.Cycle.trace Γ = γ '' uIcc a b :=
    TauCeti.Contour.Cycle.trace_of_raw γ hγ hclosed
  have hIcc_sub : ∀ x ∈ Icc c d, (x : ℂ) ∈ U \ TauCeti.Contour.Cycle.trace Γ := by
    intro x hx
    refine ⟨hIcc_U x hx, ?_⟩
    rw [htrace]
    rintro ⟨t, ht, htx⟩
    exact hIcc_off x hx t ht htx
  have hIcc_wind' : ∀ x ∈ Icc c d, TauCeti.Contour.Cycle.windingNumber (x : ℂ) Γ = 1 := by
    intro x hx
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw]
    exact hIcc_wind x hx
  have hquad := Quadrature.intervalWeightedIntegral_eq_inv_two_pi_I_mul_cycleIntegral hcd hw hU hf
    hΓU hnull' hIcc_sub hIcc_wind'
  rw [Quadrature.intervalWeightedIntegral_def] at hquad
  rw [TauCeti.Contour.Cycle.integral_of_raw] at hquad
  have hleft : (∫ x in c..d, w x * f (x : ℂ)) = ∫ x in c..d, f (x : ℂ) * w x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  rw [hleft, hquad, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [cauchyTransformInterval_def, Quadrature.cauchyTransformInterval_def, smul_eq_mul]
  ring

/-- **End-to-end Cauchy-transform quadrature error bound (`p.tex:4786–4825`).**
Combines `quadrature_fubini_identity`, `quadrature_residue_formula`, and `quadrature_error_bound`:
if `r(s) = C₀ + ∑ k, res k / (s - poles k)` approximates `cauchyTransformInterval w c d` on `γ`
within `ε` and `‖f (γ t)‖ ≤ M` on `[a, b]` (`a ≤ b`), then the error between
`I = ∫_c^d w(x) f(x) dx` and `I_n = 2πi ∑ k, res k * f (poles k)` is at most
`ε * (∫ t in a..b, ‖deriv γ t‖) * M`. -/
theorem quadrature_interval_error_bound {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : TauCeti.IsPiecewiseC1On γ a b) (hγU : ∀ t ∈ uIcc a b, γ t ∈ U)
    (hclosed : γ a = γ b) (hnull : TauCeti.Contour.IsNullHomologous γ a b U)
    {c d : ℝ} (hcd : c ≤ d) {w : ℝ → ℂ} (hw : IntervalIntegrable w volume c d)
    (hIcc_U : ∀ x ∈ Icc c d, (x : ℂ) ∈ U)
    (hIcc_off : ∀ x ∈ Icc c d, ∀ t ∈ uIcc a b, γ t ≠ (x : ℂ))
    (hIcc_wind : ∀ x ∈ Icc c d, TauCeti.Contour.windingNumber γ a b (x : ℂ) = 1)
    {n : ℕ} (C₀ : ℂ) (poles res : Fin n → ℂ)
    (hwind : ∀ k, TauCeti.Contour.windingNumber γ a b (poles k) = 1)
    (hpoles_off : ∀ k, ∀ t ∈ uIcc a b, γ t ≠ poles k)
    {ε M : ℝ}
    (hdiff : ∀ t ∈ Icc a b,
      ‖cauchyTransformInterval w c d (γ t) - simplePoleRational C₀ poles res (γ t)‖ ≤ ε)
    (hfM : ∀ t ∈ Icc a b, ‖f (γ t)‖ ≤ M) :
    ‖(∫ x in c..d, w x * f (x : ℂ)) -
        2 * (Real.pi : ℂ) * Complex.I * ∑ k : Fin n, res k * f (poles k)‖ ≤
      ε * (∫ t in a..b, ‖deriv γ t‖) * M := by
  rw [quadrature_fubini_identity hU hf hγ hγU hclosed hnull hcd hw hIcc_U hIcc_off hIcc_wind,
    ← quadrature_residue_formula hU hf hγ hγU hclosed hnull C₀ poles res hwind hpoles_off]
  have hf_cont : ContinuousOn f (γ '' Icc a b) :=
    hf.continuousOn.mono fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ := hs
      exact hγU t (uIcc_of_le hab ▸ ht)
  have hC_cont : ContinuousOn (cauchyTransformInterval w c d) (γ '' Icc a b) := by
    have hdiff_C : DifferentiableOn ℂ (Quadrature.cauchyTransformInterval c d w)
        ((((↑) : ℝ → ℂ) '' uIcc c d)ᶜ) :=
      Quadrature.differentiableOn_cauchyTransformInterval hw
    have heq : cauchyTransformInterval w c d =
        fun s ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Quadrature.cauchyTransformInterval c d w s :=
      rfl
    rw [heq]
    refine (continuousOn_const.mul hdiff_C.continuousOn).mono ?_
    rintro s ⟨t, ht, rfl⟩ ⟨x, hx, hxt⟩
    exact hIcc_off x (uIcc_of_le hcd ▸ hx) t (uIcc_of_le hab ▸ ht) hxt.symm
  have hr_cont : ContinuousOn (simplePoleRational C₀ poles res) (γ '' Icc a b) := by
    have hr_term : ∀ k : Fin n,
        ContinuousOn (fun s : ℂ ↦ res k / (s - poles k)) (γ '' Icc a b) := fun k ↦
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := hs
        exact sub_ne_zero.mpr (hpoles_off k t (uIcc_of_le hab ▸ ht))
    have hsum_cont : ∀ (S : Finset (Fin n)),
        ContinuousOn (fun s : ℂ ↦ ∑ k ∈ S, res k / (s - poles k)) (γ '' Icc a b) := by
      intro S
      induction S using Finset.induction with
      | empty => simpa using continuousOn_const
      | @insert k S hk ih =>
        have heq_ins : (fun s : ℂ ↦ ∑ j ∈ insert k S, res j / (s - poles j)) =
            fun s : ℂ ↦ res k / (s - poles k) + ∑ j ∈ S, res j / (s - poles j) := by
          ext s; exact Finset.sum_insert hk
        rw [heq_ins]
        exact (hr_term k).add ih
    have heq : simplePoleRational C₀ poles res =
        fun s ↦ C₀ + ∑ k ∈ Finset.univ, res k / (s - poles k) := rfl
    rw [heq]
    exact continuousOn_const.add (hsum_cont Finset.univ)
  exact quadrature_error_bound hab hγ hf_cont hC_cont hr_cont hdiff hfM

end Quadrature

/-! ### 3. Axler's Logarithmic Conjugation Theorem -/

section LogarithmicConjugation

/-- **Axler's logarithmic conjugation theorem.** Let `Ω ⊆ ℂ` be an open set (in particular, any
connected open planar region), let `a : Fin N → ℂ` be points in `Ωᶜ` meeting every bounded
connected component of `Ωᶜ`, and let `u : ℂ → ℝ` be harmonic on `Ω`. Then there exist a
holomorphic function `f : ℂ → ℂ` on `Ω` and real weights `c : Fin N → ℝ` such that
`u z = (f z).re + ∑ j, c j * Real.log ‖z - a j‖` for all `z ∈ Ω`. -/
theorem logarithmic_conjugation_theorem
    {u : ℂ → ℝ} {Ω : Set ℂ} {N : ℕ} {a : Fin N → ℂ}
    (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) (ha : ∀ j, a j ∈ Ωᶜ)
    (hcomp : ∀ w ∈ Ωᶜ, ¬ IsBounded (connectedComponentIn Ωᶜ w) ∨
      ∃ j : Fin N, a j ∈ connectedComponentIn Ωᶜ w) :
    ∃ (f : ℂ → ℂ) (c : Fin N → ℝ), AnalyticOnNhd ℂ f Ω ∧
      ∀ z ∈ Ω, u z = (f z).re + ∑ j : Fin N, c j * Real.log ‖z - a j‖ :=
  Complex.exists_analyticOnNhd_re_add_log_norm_eq hΩ hu ha hcomp

/-- **Harmonic conjugate on planar domains without holes (`N = 0`).** If `Ω ⊆ ℂ` is open and
every connected component of `Ωᶜ` is unbounded (`TauCeti.filledHull Ω ⊆ Ω`), then every
real-valued harmonic function on `Ω` is globally the real part of a holomorphic function on `Ω`. -/
theorem simply_connected_harmonic_conjugate {u : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hUf : TauCeti.filledHull Ω ⊆ Ω) (hu : HarmonicOnNhd u Ω) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Ω ∧ ∀ z ∈ Ω, u z = (f z).re :=
  Complex.exists_analyticOnNhd_re_eq_of_harmonicOnNhd_of_filledHull_subset hΩ hUf hu

/-- **Annulus non-vacuity witness for logarithmic conjugation.** On the annulus
`Ω = {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}`, `0 ∈ Ωᶜ` represents the unique bounded complementary
component, `z ↦ Real.log ‖z‖` is harmonic on `Ω` and is not the real part of any holomorphic
function on `Ω`, yet admits the explicit logarithmic conjugation representation with `f = 0` and
`c 0 = 1`. -/
theorem annulus_logarithmic_conjugation_witness :
    let Ω : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}
    IsOpen Ω ∧
      (0 : ℂ) ∈ Ωᶜ ∧
      (∀ w ∈ Ωᶜ, ¬ IsBounded (connectedComponentIn Ωᶜ w) ∨
        (0 : ℂ) ∈ connectedComponentIn Ωᶜ w) ∧
      HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z‖) Ω ∧
      (¬ ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Ω ∧ ∀ z ∈ Ω, Real.log ‖z‖ = (f z).re) ∧
      (∃ (f : ℂ → ℂ) (c : Fin 1 → ℝ), AnalyticOnNhd ℂ f Ω ∧
        ∀ z ∈ Ω, Real.log ‖z‖ = (f z).re + ∑ j : Fin 1, c j * Real.log ‖z - ![0] j‖) := by
  obtain ⟨hΩ, h0, hcomp, hharm, hno⟩ := Complex.exists_not_re_analyticOnNhd_annulus
  refine ⟨hΩ, h0, hcomp, hharm, hno, fun _ ↦ 0, fun _ ↦ 1, analyticOnNhd_const, fun z _ ↦ ?_⟩
  simp

end LogarithmicConjugation

/-! ### 4. Rational Wiener–Hopf Splitting and Hilbert Transform Symmetry -/

section HilbertTransform

private lemma integrableOn_simplePole_cauchy_set {c p : ℂ} (hp : p.im ≠ 0) (s : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A)
    (hAsub : A ⊆ {s' : ℝ | δ ≤ |s - s'|}) :
    IntegrableOn (fun s' : ℝ ↦ (c / ((s' : ℂ) - p)) / ((s - s' : ℝ) : ℂ)) A := by
  let a : ℂ := (s : ℂ) - p
  have ha_im : a.im ≠ 0 := by simpa [a] using neg_ne_zero.mpr hp
  have hcont : ContinuousOn (fun s' : ℝ ↦ (c / ((s' : ℂ) - p)) / ((s - s' : ℝ) : ℂ)) A := by
    refine (continuousOn_const.div
      (Complex.continuous_ofReal.continuousOn.sub continuousOn_const) fun s' _ ↦ ?_).div
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
      fun s' hs' ↦ Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le (hAsub hs')))
    intro h
    have him := congrArg Complex.im (sub_eq_zero.mp h)
    simp at him
    exact hp him.symm
  let R₀ : ℝ := 2 * ‖a‖ + 1
  let K : ℝ := ‖c‖ * max (4 : ℝ) ((1 + R₀ ^ 2) / (|p.im| * δ))
  have hK_dom : Integrable (fun s' : ℝ ↦ K * (1 + (s' - s) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_right s).const_mul K
  refine hK_dom.integrableOn.mono' (hcont.aestronglyMeasurable hA) ?_
  filter_upwards [ae_restrict_mem hA] with s' hs'
  have hdist : δ ≤ |s' - s| := by simpa [abs_sub_comm] using hAsub hs'
  have hp_le : |p.im| ≤ ‖(s' : ℂ) - p‖ := by
    have h1 := Complex.abs_im_le_norm ((s' : ℂ) - p)
    simpa [abs_neg] using h1
  have hp_pos : 0 < |p.im| := abs_pos.mpr hp
  have hden_pos : 0 < ‖(s' : ℂ) - p‖ * |s' - s| :=
    mul_pos (hp_pos.trans_le hp_le) (hδ.trans_le hdist)
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm s s',
    div_div]
  by_cases hbig : R₀ ≤ |s' - s|
  · have h1le : 1 ≤ |s' - s| := by
      have : (1 : ℝ) ≤ R₀ := by dsimp [R₀]; linarith [norm_nonneg a]
      exact this.trans hbig
    have ha_le : ‖a‖ ≤ |s' - s| / 2 := by
      have : 2 * ‖a‖ ≤ R₀ := by dsimp [R₀]; linarith
      linarith
    have hsub_ge : |s' - s| / 2 ≤ ‖(s' : ℂ) - p‖ := by
      have heq : ((s' : ℂ) - p) = ((s' - s : ℝ) : ℂ) + a := by simp [a]
      have htri : ‖((s' - s : ℝ) : ℂ)‖ - ‖a‖ ≤ ‖(s' : ℂ) - p‖ := by
        rw [heq]
        have hnorm := norm_add_le (((s' - s : ℝ) : ℂ) + a) (-a)
        rw [add_neg_cancel_right, norm_neg] at hnorm
        linarith
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith
    have hmul_ge : (1 + (s' - s) ^ 2) / 4 ≤ ‖(s' : ℂ) - p‖ * |s' - s| := by
      have hsq1 : 1 ≤ (s' - s) ^ 2 := by
        rw [← sq_abs]
        nlinarith [h1le]
      have hsq2 : |s' - s| ^ 2 / 2 ≤ ‖(s' : ℂ) - p‖ * |s' - s| := by
        have := mul_le_mul_of_nonneg_right hsub_ge (abs_nonneg (s' - s))
        linarith
      rw [sq_abs] at hsq2
      linarith
    have hinv_le : (‖(s' : ℂ) - p‖ * |s' - s|)⁻¹ ≤ 4 * (1 + (s' - s) ^ 2)⁻¹ := by
      have h4 : 0 < (1 + (s' - s) ^ 2) / 4 := by positivity
      calc (‖(s' : ℂ) - p‖ * |s' - s|)⁻¹
          ≤ ((1 + (s' - s) ^ 2) / 4)⁻¹ := inv_anti₀ h4 hmul_ge
        _ = 4 * (1 + (s' - s) ^ 2)⁻¹ := by field_simp
    calc ‖c‖ / (‖(s' : ℂ) - p‖ * |s' - s|)
        = ‖c‖ * (‖(s' : ℂ) - p‖ * |s' - s|)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖c‖ * (4 * (1 + (s' - s) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
      _ ≤ K * (1 + (s' - s) ^ 2)⁻¹ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)) (by positivity)
  · push Not at hbig
    have hsq_le : 1 + (s' - s) ^ 2 ≤ 1 + R₀ ^ 2 := by
      rw [← sq_abs (s' - s)]
      have : |s' - s| ^ 2 ≤ R₀ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (s' - s)]) hbig.le
      linarith
    have hmul_ge : |p.im| * δ ≤ ‖(s' : ℂ) - p‖ * |s' - s| :=
      mul_le_mul hp_le hdist hδ.le (hp_pos.le.trans hp_le)
    have hinv_le : (‖(s' : ℂ) - p‖ * |s' - s|)⁻¹ ≤
        ((1 + R₀ ^ 2) / (|p.im| * δ)) * (1 + (s' - s) ^ 2)⁻¹ := by
      have h1 : (‖(s' : ℂ) - p‖ * |s' - s|)⁻¹ ≤ (|p.im| * δ)⁻¹ :=
        inv_anti₀ (mul_pos hp_pos hδ) hmul_ge
      have h2 : 1 ≤ (1 + R₀ ^ 2) * (1 + (s' - s) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact hsq_le
      calc (‖(s' : ℂ) - p‖ * |s' - s|)⁻¹
          ≤ (|p.im| * δ)⁻¹ * 1 := by simpa using h1
        _ ≤ (|p.im| * δ)⁻¹ * ((1 + R₀ ^ 2) * (1 + (s' - s) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((1 + R₀ ^ 2) / (|p.im| * δ)) * (1 + (s' - s) ^ 2)⁻¹ := by ring
    calc ‖c‖ / (‖(s' : ℂ) - p‖ * |s' - s|)
        = ‖c‖ * (‖(s' : ℂ) - p‖ * |s' - s|)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖c‖ * (((1 + R₀ ^ 2) / (|p.im| * δ)) * (1 + (s' - s) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
      _ ≤ K * (1 + (s' - s) ^ 2)⁻¹ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)) (by positivity)

private lemma simplePole_trunc_eq_folded {c p : ℂ} (hp : p.im ≠ 0) (s : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ s' in {s' : ℝ | δ ≤ |s - s'|}, (c / ((s' : ℂ) - p)) / ((s - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, 2 * c / (((s : ℂ) - p) ^ 2 - (t : ℂ) ^ 2) := by
  have hset : {s' : ℝ | δ ≤ |s - s'|} = Iic (s - δ) ∪ Ici (s + δ) := by
    ext s'; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hdisj : Disjoint (Iic (s - δ)) (Ici (s + δ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  rw [hset, setIntegral_union hdisj measurableSet_Ici
    (integrableOn_simplePole_cauchy_set hp s hδ measurableSet_Iic fun _ hx ↦ hset ▸ Or.inl hx)
    (integrableOn_simplePole_cauchy_set hp s hδ measurableSet_Ici fun _ hx ↦ hset ▸ Or.inr hx)]
  have hL : (∫ s' in Iic (s - δ), (c / ((s' : ℂ) - p)) / ((s - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, (c / (((s - t : ℝ) : ℂ) - p)) / (t : ℂ) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ s]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : s - t ∈ Iic (s - δ) ↔ t ∈ Ici δ := by
      simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_sub_cancel]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hR : (∫ s' in Ici (s + δ), (c / ((s' : ℂ) - p)) / ((s - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, -((c / (((s + t : ℝ) : ℂ) - p)) / (t : ℂ)) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_add_left_eq_self (μ := volume) _ s]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : s + t ∈ Ici (s + δ) ↔ t ∈ Ici δ := by
      simp only [mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_add_cancel_left,
        Complex.ofReal_neg, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hintL : IntegrableOn (fun t : ℝ ↦ (c / (((s - t : ℝ) : ℂ) - p)) / (t : ℂ)) (Ici δ) := by
    have hsub : IntegrableOn (fun s' : ℝ ↦ (c / ((s' : ℂ) - p)) / ((s - s' : ℝ) : ℂ))
        (Iic (s - δ)) :=
      integrableOn_simplePole_cauchy_set hp s hδ measurableSet_Iic fun _ hx ↦ hset ▸ Or.inl hx
    rw [← integrable_indicator_iff measurableSet_Ici]
    rw [← integrable_indicator_iff measurableSet_Iic] at hsub
    have hsub' := hsub.comp_sub_left s
    refine hsub'.congr (.of_forall fun t ↦ ?_)
    have hmem : s - t ∈ Iic (s - δ) ↔ t ∈ Ici δ := by
      simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_sub_cancel]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hintR : IntegrableOn (fun t : ℝ ↦ -((c / (((s + t : ℝ) : ℂ) - p)) / (t : ℂ))) (Ici δ) := by
    have hsub : IntegrableOn (fun s' : ℝ ↦ (c / ((s' : ℂ) - p)) / ((s - s' : ℝ) : ℂ))
        (Ici (s + δ)) :=
      integrableOn_simplePole_cauchy_set hp s hδ measurableSet_Ici fun _ hx ↦ hset ▸ Or.inr hx
    rw [← integrable_indicator_iff measurableSet_Ici]
    rw [← integrable_indicator_iff measurableSet_Ici] at hsub
    have hsub' := hsub.comp_add_left s
    refine hsub'.congr (.of_forall fun t ↦ ?_)
    have hmem : s + t ∈ Ici (s + δ) ↔ t ∈ Ici δ := by
      simp only [mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_add_cancel_left,
        Complex.ofReal_neg, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  rw [hL, hR, ← integral_add hintL hintR]
  refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
  have ht_pos : 0 < t := hδ.trans_le ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hne1 : ((s - t : ℝ) : ℂ) - p ≠ 0 := by
    intro h
    have him := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.ofReal_im] at him
    exact hp him.symm
  have hne2 : ((s + t : ℝ) : ℂ) - p ≠ 0 := by
    intro h
    have him := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.ofReal_im] at him
    exact hp him.symm
  have hne3 : ((s : ℂ) - p) ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by
    intro h
    have hfac : (((s : ℂ) - p) - (t : ℂ)) * (((s : ℂ) - p) + (t : ℂ)) = 0 := by
      calc (((s : ℂ) - p) - (t : ℂ)) * (((s : ℂ) - p) + (t : ℂ))
          = ((s : ℂ) - p) ^ 2 - (t : ℂ) ^ 2 := by ring
        _ = 0 := h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hne1 (by push_cast; linear_combination h1)
    · exact hne2 (by push_cast; linear_combination h2)
  push_cast at hne1 hne2 ⊢
  field_simp [ht_ne, hne1, hne2, hne3]
  ring

private lemma integrableOn_folded_quad {a c : ℂ} (ha : a.im ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ 2 * c / (a ^ 2 - (t : ℂ) ^ 2)) (Ioi (0 : ℝ)) := by
  have hne : ∀ t : ℝ, a ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by
    intro t h
    have hfac : (a - (t : ℂ)) * (a + (t : ℂ)) = 0 := by
      calc (a - (t : ℂ)) * (a + (t : ℂ)) = a ^ 2 - (t : ℂ) ^ 2 := by ring
        _ = 0 := h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have him := congrArg Complex.im (sub_eq_zero.mp h1)
      rw [Complex.ofReal_im] at him
      exact ha him
    · have him := congrArg Complex.im (add_eq_zero_iff_eq_neg.mp h2)
      simp only [Complex.neg_im, Complex.ofReal_im, neg_zero] at him
      exact ha him
  have hcont : Continuous (fun t : ℝ ↦ 2 * c / (a ^ 2 - (t : ℂ) ^ 2)) :=
    continuous_const.div (continuous_const.sub (Complex.continuous_ofReal.pow 2)) hne
  let R₀ : ℝ := 2 * ‖a‖ + 1
  have hR₀_pos : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hcont_pos : ContinuousOn (fun t : ℝ ↦ ‖a ^ 2 - (t : ℂ) ^ 2‖) (Icc 0 R₀) :=
    (continuous_const.sub (Complex.continuous_ofReal.pow 2)).norm.continuousOn
  obtain ⟨t₀, _, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hR₀_pos⟩ hcont_pos
  have hm_pos : 0 < ‖a ^ 2 - (t₀ : ℂ) ^ 2‖ := norm_pos_iff.mpr (hne t₀)
  let m₀ : ℝ := ‖a ^ 2 - (t₀ : ℂ) ^ 2‖
  let K : ℝ := 2 * ‖c‖ * max (4 : ℝ) ((1 + R₀ ^ 2) / m₀)
  refine (integrable_inv_one_add_sq.const_mul K).integrableOn.mono'
    (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  by_cases hbig : R₀ ≤ t
  · have h1le : 1 ≤ t := by
      have : (1 : ℝ) ≤ R₀ := by dsimp [R₀]; linarith [norm_nonneg a]
      exact this.trans hbig
    have ha_sq : ‖a‖ ^ 2 ≤ t ^ 2 / 2 := by
      have h1 : 2 * ‖a‖ ≤ t := by dsimp [R₀] at hbig; linarith
      nlinarith [norm_nonneg a]
    have hden_ge : t ^ 2 / 2 ≤ ‖a ^ 2 - (t : ℂ) ^ 2‖ := by
      have htri : ‖(t : ℂ) ^ 2‖ - ‖a ^ 2‖ ≤ ‖a ^ 2 - (t : ℂ) ^ 2‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le ((t : ℂ) ^ 2) (a ^ 2)
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le] at htri
      linarith
    have hmul_ge : (1 + t ^ 2) / 4 ≤ ‖a ^ 2 - (t : ℂ) ^ 2‖ := by
      have h1t : 1 ≤ t ^ 2 := by nlinarith [h1le]
      linarith
    have hinv_le : ‖a ^ 2 - (t : ℂ) ^ 2‖⁻¹ ≤ 4 * (1 + t ^ 2)⁻¹ := by
      have h4 : 0 < (1 + t ^ 2) / 4 := by positivity
      calc ‖a ^ 2 - (t : ℂ) ^ 2‖⁻¹ ≤ ((1 + t ^ 2) / 4)⁻¹ := inv_anti₀ h4 hmul_ge
        _ = 4 * (1 + t ^ 2)⁻¹ := by field_simp
    calc 2 * ‖c‖ / ‖a ^ 2 - (t : ℂ) ^ 2‖
        = 2 * ‖c‖ * ‖a ^ 2 - (t : ℂ) ^ 2‖⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * ‖c‖ * (4 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (2 * ‖c‖ * 4) * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ K * (1 + t ^ 2)⁻¹ := by
          dsimp [K]
          gcongr
          exact le_max_left _ _
  · push Not at hbig
    have ht_mem : t ∈ Icc 0 R₀ := ⟨ht.le, hbig.le⟩
    have hm_le : m₀ ≤ ‖a ^ 2 - (t : ℂ) ^ 2‖ := ht₀_min ht_mem
    have hsq_le : 1 + t ^ 2 ≤ 1 + R₀ ^ 2 := by nlinarith [ht.le, hbig.le]
    have hinv_le : ‖a ^ 2 - (t : ℂ) ^ 2‖⁻¹ ≤ ((1 + R₀ ^ 2) / m₀) * (1 + t ^ 2)⁻¹ := by
      have h1 : ‖a ^ 2 - (t : ℂ) ^ 2‖⁻¹ ≤ m₀⁻¹ := inv_anti₀ hm_pos hm_le
      have h2 : 1 ≤ (1 + R₀ ^ 2) * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact hsq_le
      calc ‖a ^ 2 - (t : ℂ) ^ 2‖⁻¹
          ≤ m₀⁻¹ * 1 := by simpa using h1
        _ ≤ m₀⁻¹ * ((1 + R₀ ^ 2) * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((1 + R₀ ^ 2) / m₀) * (1 + t ^ 2)⁻¹ := by ring
    calc 2 * ‖c‖ / ‖a ^ 2 - (t : ℂ) ^ 2‖
        = 2 * ‖c‖ * ‖a ^ 2 - (t : ℂ) ^ 2‖⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * ‖c‖ * (((1 + R₀ ^ 2) / m₀) * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (2 * ‖c‖ * ((1 + R₀ ^ 2) / m₀)) * (1 + t ^ 2)⁻¹ := by ring
      _ ≤ K * (1 + t ^ 2)⁻¹ := by
          dsimp [K]
          gcongr
          exact le_max_right _ _

private lemma integral_folded_quad_Ioi {a : ℂ} (ha : a.im ≠ 0) :
    ∫ t in Ioi (0 : ℝ), (2 : ℂ) / (a ^ 2 - (t : ℂ) ^ 2) =
      if 0 < a.im then -(Real.pi : ℂ) * Complex.I / a else (Real.pi : ℂ) * Complex.I / a := by
  have ha_ne : a ≠ 0 := fun h ↦ ha (by simp [h])
  have hne_sub : ∀ t : ℝ, a - (t : ℂ) ≠ 0 := fun t h ↦ by
    have him := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.ofReal_im] at him
    exact ha him
  have hne_add : ∀ t : ℝ, a + (t : ℂ) ≠ 0 := fun t h ↦ by
    have him := congrArg Complex.im (add_eq_zero_iff_eq_neg.mp h)
    simp only [Complex.neg_im, Complex.ofReal_im, neg_zero] at him
    exact ha him
  let w : ℝ → ℂ := fun t ↦ (a + (t : ℂ)) / (a - (t : ℂ))
  let F : ℝ → ℂ := fun t ↦ a⁻¹ * Complex.log (w t)
  have hw_im : ∀ t : ℝ, (w t).im = (-2 * t * a.im) / Complex.normSq (a - (t : ℂ)) := by
    intro t
    dsimp [w]
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
      Complex.sub_re, Complex.sub_im, sub_zero]
    ring
  have hw_slit : ∀ t : ℝ, 0 ≤ t → w t ∈ Complex.slitPlane := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have h1 : w 0 = 1 := by simp [w, ha_ne]
      rw [h1]
      exact Complex.one_mem_slitPlane
    · rw [Complex.mem_slitPlane_iff]
      right
      rw [hw_im t]
      have hns : 0 < Complex.normSq (a - (t : ℂ)) := Complex.normSq_pos.mpr (hne_sub t)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht_pos.ne') ha) hns.ne'
  have hF_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt F (2 / (a ^ 2 - (t : ℂ) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ ↦ a + (x : ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add a
    have h2 : HasDerivAt (fun x : ℝ ↦ a - (x : ℂ)) (-1) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_sub a
    have hw_deriv : HasDerivAt w ((1 * (a - (t : ℂ)) - (a + (t : ℂ)) * (-1)) /
        (a - (t : ℂ)) ^ 2) t := h1.div h2 (hne_sub t)
    have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Complex.log (w x))
        ((w t)⁻¹ * ((1 * (a - (t : ℂ)) - (a + (t : ℂ)) * (-1)) / (a - (t : ℂ)) ^ 2)) t :=
      (Complex.hasDerivAt_log (hw_slit t ht)).comp t hw_deriv
    have hF_d := hlog_deriv.const_mul a⁻¹
    convert hF_d using 1
    have hw_ne : w t ≠ 0 := Complex.slitPlane_ne_zero (hw_slit t ht)
    have hne_sq : a ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by
      rw [show a ^ 2 - (t : ℂ) ^ 2 = (a - (t : ℂ)) * (a + (t : ℂ)) by ring]
      exact mul_ne_zero (hne_sub t) (hne_add t)
    dsimp [w]
    field_simp [ha_ne, hne_sub t, hne_add t, hne_sq]
    ring
  have hint_g : IntegrableOn (fun t : ℝ ↦ (2 : ℂ) / (a ^ 2 - (t : ℂ) ^ 2)) (Ioi (0 : ℝ)) := by
    simpa using integrableOn_folded_quad (c := 1) ha
  have htend_int : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (2 : ℂ) / (a ^ 2 - (t : ℂ) ^ 2))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), (2 : ℂ) / (a ^ 2 - (t : ℂ) ^ 2))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_g tendsto_id
  have hF0 : F 0 = 0 := by
    simp [F, w, ha_ne]
  have heq_FR : ∀ᶠ R : ℝ in atTop,
      ∫ t in (0 : ℝ)..R, (2 : ℂ) / (a ^ 2 - (t : ℂ) ^ 2) = F R := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hint_R : IntervalIntegrable (fun t : ℝ ↦ (2 : ℂ) / (a ^ 2 - (t : ℂ) ^ 2)) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint_g.mono_set Ioc_subset_Ioi_self)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hF_deriv t (Set.uIcc_of_le hR ▸ ht).1) hint_R, hF0, sub_zero]
  have htend_F : Tendsto F atTop (𝓝 (if 0 < a.im then -(Real.pi : ℂ) * Complex.I / a
      else (Real.pi : ℂ) * Complex.I / a)) := by
    have h_inv : Tendsto (fun R : ℝ ↦ a / (R : ℂ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ (R : ℂ)⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have : (fun R : ℝ ↦ ‖(R : ℂ)⁻¹‖) = fun R : ℝ ↦ |R|⁻¹ := by
          ext R; simp [Complex.norm_real, Real.norm_eq_abs]
        rw [this]
        exact tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h0
    have h_neg_w : Tendsto (fun R : ℝ ↦ -w R) atTop (𝓝 1) := by
      have hlim : Tendsto (fun R : ℝ ↦ (1 + a / (R : ℂ)) / (1 - a / (R : ℂ))) atTop
          (𝓝 ((1 + 0) / (1 - 0))) :=
        (tendsto_const_nhds.add h_inv).div (tendsto_const_nhds.sub h_inv) (by norm_num)
      rw [show (1 + (0 : ℂ)) / (1 - 0) = 1 by norm_num] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hne_sub' : (R : ℂ) - a ≠ 0 := fun h ↦ hne_sub R (by linear_combination -h)
      dsimp [w]
      field_simp [hR_ne, hne_sub R, hne_sub']
      ring
    have h_log_neg : Tendsto (fun R : ℝ ↦ Complex.log (-w R)) atTop (𝓝 0) := by
      have hc := (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt.tendsto.comp
        h_neg_w
      rw [Complex.log_one] at hc
      exact hc
    have hlog_eq : ∀ᶠ R : ℝ in atTop,
        Complex.log (w R) = Complex.log (-w R) +
          (if 0 < a.im then -(Real.pi : ℂ) * Complex.I else (Real.pi : ℂ) * Complex.I) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hns : 0 < Complex.normSq (a - (R : ℂ)) := Complex.normSq_pos.mpr (hne_sub R)
      by_cases ha_pos : 0 < a.im
      · have hw_neg : (w R).im < 0 := by
          rw [hw_im R]
          exact div_neg_of_neg_of_pos (by nlinarith) hns
        have harg : (-w R).arg = (w R).arg + Real.pi :=
          Complex.arg_neg_eq_arg_add_pi_of_im_neg hw_neg
        simp only [ha_pos, ↓reduceIte]
        rw [Complex.log, Complex.log, norm_neg, harg]
        push_cast
        ring
      · have ha_neg : a.im < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
        have hw_pos : 0 < (w R).im := by
          rw [hw_im R]
          exact div_pos (by nlinarith) hns
        have harg : (-w R).arg = (w R).arg - Real.pi :=
          Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw_pos
        simp only [ha_pos, ↓reduceIte]
        rw [Complex.log, Complex.log, norm_neg, harg]
        push_cast
        ring
    have htend_log : Tendsto (fun R : ℝ ↦ Complex.log (w R)) atTop
        (𝓝 (if 0 < a.im then -(Real.pi : ℂ) * Complex.I else (Real.pi : ℂ) * Complex.I)) := by
      refine Tendsto.congr' (EventuallyEq.symm hlog_eq) ?_
      simpa using h_log_neg.add tendsto_const_nhds
    have hF_lim := htend_log.const_mul a⁻¹
    simpa [F, div_eq_mul_inv, mul_comm] using hF_lim
  exact tendsto_nhds_unique (htend_int.congr' heq_FR) htend_F

private lemma tendsto_simplePole_hilbertTransformPV {c p : ℂ} (hp : p.im ≠ 0) (s : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, (c / ((s' : ℂ) - p)) / ((s - s' : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (if 0 < p.im then Complex.I * (c / ((s : ℂ) - p))
        else -Complex.I * (c / ((s : ℂ) - p)))) := by
  let a : ℂ := (s : ℂ) - p
  have ha_im : a.im ≠ 0 := by simpa [a] using neg_ne_zero.mpr hp
  let g : ℝ → ℂ := fun t ↦ 2 * c / (a ^ 2 - (t : ℂ) ^ 2)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := integrableOn_folded_quad ha_im
  have hlim : Tendsto (fun δ : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ici δ).indicator g t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
      (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ici)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hg.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    exact (indicator_of_mem hδ.2.le g).symm
  have hval : (Real.pi : ℂ)⁻¹ * (∫ t in Ioi (0 : ℝ), g t) =
      if 0 < p.im then Complex.I * (c / a) else -Complex.I * (c / a) := by
    have heq : (∫ t in Ioi (0 : ℝ), g t) =
        c * ∫ t in Ioi (0 : ℝ), (2 : ℂ) / (a ^ 2 - (t : ℂ) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [g]; ring
    rw [heq, integral_folded_quad_Ioi ha_im]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    by_cases hp_pos : 0 < p.im
    · have ha_neg : ¬ 0 < a.im := by
        have : a.im = -p.im := by simp [a]
        linarith
      simp only [hp_pos, ha_neg, ↓reduceIte]
      field_simp [hpi_ne]
    · have hp_neg : p.im < 0 := lt_of_le_of_ne (not_lt.mp hp_pos) hp
      have ha_pos : 0 < a.im := by
        have : a.im = -p.im := by simp [a]
        linarith
      simp only [hp_pos, ha_pos, ↓reduceIte]
      field_simp [hpi_ne]
  rw [← hval]
  refine (hlim.const_mul (Real.pi : ℂ)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hδ)]
  exact congrArg ((Real.pi : ℂ)⁻¹ * ·) (simplePole_trunc_eq_folded hp s hδ).symm

/-- **Rational Wiener–Hopf splitting and Hilbert transform symmetry.** If `r = rPlus + rMinus` is
a partial-fraction splitting with `rPlus(z) = ∑ k, c k / (z - p k)` having all poles `p k` in the
open lower half-plane `(p k).im < 0` and
`rMinus(z) = ∑ k, starRingEnd ℂ (c k) / (z - starRingEnd ℂ (p k))` having the conjugate poles and
residues in the open upper half-plane, then:
1. `rMinus(z) = \overline{rPlus(\bar z)}` and `r(\bar z) = \overline{r(z)}` everywhere on `ℂ`;
2. `rPlus` is holomorphic on the closed upper half-plane `{z | 0 ≤ z.im}` and `rMinus` is
   holomorphic on the closed lower half-plane `{z | z.im ≤ 0}`;
3. On `ℝ`, `rPlus` and `rMinus` have equal real parts and opposite imaginary parts, so
   `r(t) = 2 Re(rPlus(t))` is real-valued, `(rPlus(t) - rMinus(t)) / i = 2 Im(rPlus(t))`, and
   the pointwise principal-value Hilbert transform `Complex.hilbertTransformPV` (`p.tex:6213`) of
   `r` on `ℝ` equals `2 Im(rPlus(s))`. -/
theorem rational_wienerHopf_real_symmetry {n : ℕ} (c p : Fin n → ℂ)
    (hp : ∀ k, (p k).im < 0)
    (r rPlus rMinus : ℂ → ℂ)
    (hrPlus : ∀ z, rPlus z = ∑ k : Fin n, c k / (z - p k))
    (hrMinus : ∀ z, rMinus z = ∑ k : Fin n, starRingEnd ℂ (c k) / (z - starRingEnd ℂ (p k)))
    (hr : ∀ z, r z = rPlus z + rMinus z) :
    (∀ z, rMinus z = starRingEnd ℂ (rPlus (starRingEnd ℂ z))) ∧
    (∀ z, r (starRingEnd ℂ z) = starRingEnd ℂ (r z)) ∧
    (DifferentiableOn ℂ rPlus {z : ℂ | 0 ≤ z.im} ∧
      DifferentiableOn ℂ rMinus {z : ℂ | z.im ≤ 0}) ∧
    (∀ t : ℝ, (rPlus (t : ℂ)).re = (rMinus (t : ℂ)).re ∧
      (rPlus (t : ℂ)).im = -(rMinus (t : ℂ)).im) ∧
    (∀ t : ℝ, r (t : ℂ) = ((2 * (rPlus (t : ℂ)).re : ℝ) : ℂ) ∧
      rPlus (t : ℂ) + rMinus (t : ℂ) = ((2 * (rPlus (t : ℂ)).re : ℝ) : ℂ)) ∧
    (∀ t : ℝ, (rPlus (t : ℂ) - rMinus (t : ℂ)) / Complex.I =
      ((2 * (rPlus (t : ℂ)).im : ℝ) : ℂ)) ∧
    (∀ s : ℝ, Complex.hilbertTransformPV (fun t : ℝ ↦ r (t : ℂ)) s =
      ((2 * (rPlus (s : ℂ)).im : ℝ) : ℂ)) := by
  have hsymm : ∀ z, rMinus z = starRingEnd ℂ (rPlus (starRingEnd ℂ z)) := by
    intro z
    rw [hrMinus z, hrPlus (starRingEnd ℂ z), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_div₀, map_sub, Complex.conj_conj]
  have hr_symm : ∀ z, r (starRingEnd ℂ z) = starRingEnd ℂ (r z) := by
    intro z
    have h1 : rMinus (starRingEnd ℂ z) = starRingEnd ℂ (rPlus z) := by
      simpa only [Complex.conj_conj] using hsymm (starRingEnd ℂ z)
    have h2 : starRingEnd ℂ (rMinus z) = rPlus (starRingEnd ℂ z) := by
      simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) (hsymm z)
    rw [hr (starRingEnd ℂ z), hr z, map_add, h1, h2, add_comm]
  have hrPlus_diff : DifferentiableOn ℂ rPlus {z : ℂ | 0 ≤ z.im} := by
    have heq : rPlus = fun z ↦ ∑ k : Fin n, c k / (z - p k) := funext hrPlus
    rw [heq]
    refine DifferentiableOn.fun_sum fun k _ z hz ↦ ?_
    have hne : z - p k ≠ 0 := by
      intro h
      have him : z.im = (p k).im := congrArg Complex.im (sub_eq_zero.mp h)
      have hz0 : 0 ≤ z.im := hz
      linarith [hp k]
    exact ((differentiableAt_const _).div (differentiableAt_id.sub_const (p k))
      hne).differentiableWithinAt
  have hrMinus_diff : DifferentiableOn ℂ rMinus {z : ℂ | z.im ≤ 0} := by
    have heq : rMinus = fun z ↦ ∑ k : Fin n, starRingEnd ℂ (c k) / (z - starRingEnd ℂ (p k)) :=
      funext hrMinus
    rw [heq]
    refine DifferentiableOn.fun_sum fun k _ z hz ↦ ?_
    have hne : z - starRingEnd ℂ (p k) ≠ 0 := by
      intro h
      have him : z.im = -(p k).im := by
        simpa using congrArg Complex.im (sub_eq_zero.mp h)
      have hz0 : z.im ≤ 0 := hz
      linarith [hp k]
    exact ((differentiableAt_const _).div
      (differentiableAt_id.sub_const (starRingEnd ℂ (p k))) hne).differentiableWithinAt
  have hreal_parts : ∀ t : ℝ,
      (rPlus (t : ℂ)).re = (rMinus (t : ℂ)).re ∧ (rPlus (t : ℂ)).im = -(rMinus (t : ℂ)).im := by
    intro t
    have hconj : rMinus (t : ℂ) = starRingEnd ℂ (rPlus (t : ℂ)) := by
      simpa using hsymm (t : ℂ)
    rw [hconj, Complex.conj_re, Complex.conj_im, neg_neg]
    exact ⟨rfl, rfl⟩
  have hdiv_I : ∀ t : ℝ, (rPlus (t : ℂ) - rMinus (t : ℂ)) / Complex.I =
      ((2 * (rPlus (t : ℂ)).im : ℝ) : ℂ) := by
    intro t
    have ⟨hre, him⟩ := hreal_parts t
    rw [div_eq_iff Complex.I_ne_zero]
    apply Complex.ext <;> simp [hre, him, two_mul]; ring
  refine ⟨hsymm, hr_symm, ⟨hrPlus_diff, hrMinus_diff⟩, hreal_parts, ?_, hdiv_I, ?_⟩
  · intro t
    have ⟨hre, him⟩ := hreal_parts t
    have hsum : rPlus (t : ℂ) + rMinus (t : ℂ) = ((2 * (rPlus (t : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hre, him, two_mul]
    exact ⟨by rw [hr (t : ℂ), hsum], hsum⟩
  · intro s
    rw [Complex.hilbertTransformPV_def]
    have hp_ne : ∀ k : Fin n, (p k).im ≠ 0 := fun k ↦ (hp k).ne
    have hconj_pos : ∀ k : Fin n, 0 < (starRingEnd ℂ (p k)).im := fun k ↦ by
      simpa using neg_pos.mpr (hp k)
    have htend_sum : ∀ {S : Finset (Fin n)} {g : Fin n → ℝ → ℂ} {L : Fin n → ℂ},
        (∀ k ∈ S, Tendsto (g k) (𝓝[>] 0) (𝓝 (L k))) →
        Tendsto (fun δ : ℝ ↦ ∑ k ∈ S, g k δ) (𝓝[>] 0) (𝓝 (∑ k ∈ S, L k)) := by
      intro S g L hS
      induction S using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
      | @insert k S hk ih =>
        have heq : (fun δ : ℝ ↦ ∑ j ∈ insert k S, g j δ) =
            fun δ : ℝ ↦ g k δ + ∑ j ∈ S, g j δ := by
          ext δ; exact Finset.sum_insert hk
        rw [heq, Finset.sum_insert hk]
        exact (hS k (Finset.mem_insert_self k S)).add
          (ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
    have hint_sum : ∀ {S : Finset (Fin n)} {g : Fin n → ℝ → ℂ} {A : Set ℝ},
        (∀ k ∈ S, IntegrableOn (g k) A) →
        IntegrableOn (fun x : ℝ ↦ ∑ k ∈ S, g k x) A ∧
          (∫ x in A, ∑ k ∈ S, g k x) = ∑ k ∈ S, ∫ x in A, g k x := by
      intro S g A hS
      induction S using Finset.induction with
      | empty =>
        refine ⟨by simp only [Finset.sum_empty]; exact integrableOn_zero, by simp⟩
      | @insert k S hk ih =>
        have ih' := ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
        have hk_int := hS k (Finset.mem_insert_self k S)
        have heq : (fun x : ℝ ↦ ∑ j ∈ insert k S, g j x) =
            fun x : ℝ ↦ g k x + ∑ j ∈ S, g j x := by
          ext x; exact Finset.sum_insert hk
        refine ⟨?_, ?_⟩
        · rw [heq]; exact hk_int.add ih'.1
        · rw [heq, integral_add hk_int ih'.1, ih'.2, Finset.sum_insert hk]
    have htend_plus : Tendsto
        (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ s' in {s' : ℝ | δ ≤ |s - s'|},
          rPlus (s' : ℂ) / ((s - s' : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (-Complex.I * rPlus (s : ℂ))) := by
      have hsum : Tendsto
          (fun δ : ℝ ↦ ∑ k : Fin n, (Real.pi : ℂ)⁻¹ *
            ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, (c k / ((s' : ℂ) - p k)) / ((s - s' : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (∑ k : Fin n, -Complex.I * (c k / ((s : ℂ) - p k)))) := by
        refine htend_sum fun k _ ↦ ?_
        have h := tendsto_simplePole_hilbertTransformPV (c := c k) (hp_ne k) s
        have hnot : ¬ (0 : ℝ) < (p k).im := not_lt.mpr (hp k).le
        simp only [hnot, ↓reduceIte] at h
        exact h
      have hlim_eq : (∑ k : Fin n, -Complex.I * (c k / ((s : ℂ) - p k))) =
          -Complex.I * rPlus (s : ℂ) := by
        rw [hrPlus (s : ℂ), Finset.mul_sum]
      rw [hlim_eq] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hmeas : MeasurableSet {s' : ℝ | δ ≤ |s - s'|} :=
        measurableSet_le measurable_const
          (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin n)), IntegrableOn
          (fun s' : ℝ ↦ (c k / ((s' : ℂ) - p k)) / ((s - s' : ℝ) : ℂ)) {s' : ℝ | δ ≤ |s - s'|} :=
        fun k _ ↦ integrableOn_simplePole_cauchy_set (hp_ne k) s hδ hmeas subset_rfl
      have hrPlus_sum : (fun s' : ℝ ↦ rPlus (s' : ℂ) / ((s - s' : ℝ) : ℂ)) =
          fun s' : ℝ ↦ ∑ k : Fin n, (c k / ((s' : ℂ) - p k)) / ((s - s' : ℝ) : ℂ) := by
        ext s'; rw [hrPlus (s' : ℂ), Finset.sum_div]
      rw [hrPlus_sum, (hint_sum hint_k).2, Finset.mul_sum]
    have htend_minus : Tendsto
        (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ s' in {s' : ℝ | δ ≤ |s - s'|},
          rMinus (s' : ℂ) / ((s - s' : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (Complex.I * rMinus (s : ℂ))) := by
      have hsum : Tendsto
          (fun δ : ℝ ↦ ∑ k : Fin n, (Real.pi : ℂ)⁻¹ *
            ∫ s' in {s' : ℝ | δ ≤ |s - s'|},
              (starRingEnd ℂ (c k) / ((s' : ℂ) - starRingEnd ℂ (p k))) / ((s - s' : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (∑ k : Fin n, Complex.I * (starRingEnd ℂ (c k) /
            ((s : ℂ) - starRingEnd ℂ (p k))))) := by
        refine htend_sum fun k _ ↦ ?_
        have h := tendsto_simplePole_hilbertTransformPV (c := starRingEnd ℂ (c k))
          (hconj_pos k).ne' s
        have hpos := hconj_pos k
        simp only [hpos, ↓reduceIte] at h
        exact h
      have hlim_eq : (∑ k : Fin n, Complex.I * (starRingEnd ℂ (c k) /
          ((s : ℂ) - starRingEnd ℂ (p k)))) = Complex.I * rMinus (s : ℂ) := by
        rw [hrMinus (s : ℂ), Finset.mul_sum]
      rw [hlim_eq] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hmeas : MeasurableSet {s' : ℝ | δ ≤ |s - s'|} :=
        measurableSet_le measurable_const
          (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin n)), IntegrableOn
          (fun s' : ℝ ↦ (starRingEnd ℂ (c k) / ((s' : ℂ) - starRingEnd ℂ (p k))) /
            ((s - s' : ℝ) : ℂ)) {s' : ℝ | δ ≤ |s - s'|} :=
        fun k _ ↦ integrableOn_simplePole_cauchy_set (hconj_pos k).ne' s hδ hmeas subset_rfl
      have hrMinus_sum : (fun s' : ℝ ↦ rMinus (s' : ℂ) / ((s - s' : ℝ) : ℂ)) =
          fun s' : ℝ ↦ ∑ k : Fin n,
            (starRingEnd ℂ (c k) / ((s' : ℂ) - starRingEnd ℂ (p k))) / ((s - s' : ℝ) : ℂ) := by
        ext s'; rw [hrMinus (s' : ℂ), Finset.sum_div]
      rw [hrMinus_sum, (hint_sum hint_k).2, Finset.mul_sum]
    have htend_r : Tendsto
        (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ s' in {s' : ℝ | δ ≤ |s - s'|},
          r (s' : ℂ) / ((s - s' : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((rPlus (s : ℂ) - rMinus (s : ℂ)) / Complex.I)) := by
      have hadd := htend_plus.add htend_minus
      have hlim_eq : -Complex.I * rPlus (s : ℂ) + Complex.I * rMinus (s : ℂ) =
          (rPlus (s : ℂ) - rMinus (s : ℂ)) / Complex.I := by
        rw [eq_div_iff Complex.I_ne_zero]
        calc (-Complex.I * rPlus (s : ℂ) + Complex.I * rMinus (s : ℂ)) * Complex.I
            = -(Complex.I * Complex.I) * rPlus (s : ℂ) +
                (Complex.I * Complex.I) * rMinus (s : ℂ) := by ring
          _ = rPlus (s : ℂ) - rMinus (s : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [hlim_eq] at hadd
      refine hadd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hmeas : MeasurableSet {s' : ℝ | δ ≤ |s - s'|} :=
        measurableSet_le measurable_const
          (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      have hint_p : IntegrableOn (fun s' : ℝ ↦ rPlus (s' : ℂ) / ((s - s' : ℝ) : ℂ))
          {s' : ℝ | δ ≤ |s - s'|} := by
        have hrPlus_sum : (fun s' : ℝ ↦ rPlus (s' : ℂ) / ((s - s' : ℝ) : ℂ)) =
            fun s' : ℝ ↦ ∑ k : Fin n, (c k / ((s' : ℂ) - p k)) / ((s - s' : ℝ) : ℂ) := by
          ext s'; rw [hrPlus (s' : ℂ), Finset.sum_div]
        rw [hrPlus_sum]
        exact (hint_sum fun k _ ↦
          integrableOn_simplePole_cauchy_set (hp_ne k) s hδ hmeas subset_rfl).1
      have hint_m : IntegrableOn (fun s' : ℝ ↦ rMinus (s' : ℂ) / ((s - s' : ℝ) : ℂ))
          {s' : ℝ | δ ≤ |s - s'|} := by
        have hrMinus_sum : (fun s' : ℝ ↦ rMinus (s' : ℂ) / ((s - s' : ℝ) : ℂ)) =
            fun s' : ℝ ↦ ∑ k : Fin n,
              (starRingEnd ℂ (c k) / ((s' : ℂ) - starRingEnd ℂ (p k))) / ((s - s' : ℝ) : ℂ) := by
          ext s'; rw [hrMinus (s' : ℂ), Finset.sum_div]
        rw [hrMinus_sum]
        exact (hint_sum fun k _ ↦
          integrableOn_simplePole_cauchy_set (hconj_pos k).ne' s hδ hmeas subset_rfl).1
      have hr_add : (fun s' : ℝ ↦ r (s' : ℂ) / ((s - s' : ℝ) : ℂ)) =
          fun s' : ℝ ↦ rPlus (s' : ℂ) / ((s - s' : ℝ) : ℂ) +
            rMinus (s' : ℂ) / ((s - s' : ℝ) : ℂ) := by
        ext s'; rw [hr (s' : ℂ), add_div]
      rw [hr_add, integral_add hint_p hint_m, mul_add]
    rw [htend_r.limUnder_eq, hdiv_I s]

/-- **Nontrivial witness for rational Wiener–Hopf symmetry.** For `rPlus(z) = (z + i)⁻¹` (pole
`-i` in the lower half-plane) and `rMinus(z) = (z - i)⁻¹`, `r(1) = 1` and at `t = 1` the
principal-value Hilbert transform `Complex.hilbertTransformPV` satisfies
`Complex.hilbertTransformPV (fun t : ℝ ↦ r (t : ℂ)) 1 = (rPlus(1) - rMinus(1)) / i = -1 ≠ 0`. -/
theorem rational_wienerHopf_witness :
    let c : Fin 1 → ℂ := ![1]
    let p : Fin 1 → ℂ := ![-Complex.I]
    let rPlus : ℂ → ℂ := fun z ↦ (z + Complex.I)⁻¹
    let rMinus : ℂ → ℂ := fun z ↦ (z - Complex.I)⁻¹
    let r : ℂ → ℂ := fun z ↦ rPlus z + rMinus z
    (∀ k, (p k).im < 0) ∧
      (∀ z, rPlus z = ∑ k : Fin 1, c k / (z - p k)) ∧
      (∀ z, rMinus z = ∑ k : Fin 1, starRingEnd ℂ (c k) / (z - starRingEnd ℂ (p k))) ∧
      r (1 : ℂ) = 1 ∧
      (rPlus (1 : ℂ) - rMinus (1 : ℂ)) / Complex.I =
        ((2 * (rPlus (1 : ℂ)).im : ℝ) : ℂ) ∧
      Complex.hilbertTransformPV (fun t : ℝ ↦ r (t : ℂ)) 1 = -1 ∧
      (2 * (rPlus (1 : ℂ)).im : ℝ) = -1 := by
  intro c p rPlus rMinus r
  have hp : ∀ k : Fin 1, (p k).im < 0 := fun k ↦ by
    fin_cases k
    simp [p]
  have hrPlus : ∀ z, rPlus z = ∑ k : Fin 1, c k / (z - p k) := fun z ↦ by
    simp [c, p, rPlus, sub_neg_eq_add]
  have hrMinus : ∀ z, rMinus z = ∑ k : Fin 1, starRingEnd ℂ (c k) / (z - starRingEnd ℂ (p k)) :=
    fun z ↦ by simp [c, p, rMinus]
  have hmain := rational_wienerHopf_real_symmetry c p hp r rPlus rMinus hrPlus hrMinus (fun _ ↦ rfl)
  have hsymm := hmain.2.2.2.2.2.1 1
  have hpv := hmain.2.2.2.2.2.2 1
  have hvalPlus : rPlus (1 : ℂ) = 1 / 2 - Complex.I / 2 := by
    dsimp only [rPlus]
    rw [inv_eq_one_div, div_eq_iff (by
      intro h
      have := congrArg Complex.im h
      simp at this)]
    apply Complex.ext <;> simp; norm_num
  have hr1 : r (1 : ℂ) = 1 := by
    have hre := hmain.2.2.2.2.1 1
    simpa [hvalPlus] using hre.1
  have him : (2 * (rPlus (1 : ℂ)).im : ℝ) = -1 := by
    rw [hvalPlus]
    norm_num
  refine ⟨hp, hrPlus, hrMinus, hr1, hsymm, ?_, him⟩
  rw [hpv, show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one, him]
  norm_num

end HilbertTransform

end Papers.arxiv_2510_16237.PotentialAndHarmonic

end
