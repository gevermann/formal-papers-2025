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
public import PaperLib.Analysis.Complex.LogarithmicConjugation
public import TauCeti.Analysis.Contour.Cauchy.HomologyFormula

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
     `simplePoleRational`, the residue quadrature formula `quadrature_residue_formula`, and the
     contour quadrature error bound `quadrature_error_bound`.
3. **Logarithmic conjugation theorem (Section 24, Theorem 24.1)**:
   - Axler's logarithmic conjugation theorem (`logarithmic_conjugation_theorem`), the
     hole-free harmonic-conjugate specialization (`simply_connected_harmonic_conjugate`), and the
     annulus non-vacuity witness (`annulus_logarithmic_conjugation_witness`).
4. **Rational Wiener–Hopf splitting and Hilbert transform symmetry (Section 28)**:
   - Schwarz-reflection symmetry, half-plane analyticity, real-axis evaluation, and the
     harmonic-conjugate formula `v(t) = 2 Im(rPlus(t))` (`rational_wienerHopf_real_symmetry`),
     together with a concrete witness (`rational_wienerHopf_witness`).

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
  `cauchyTransformInterval`, `simplePoleRational`, `quadrature_residue_formula`,
  `quadrature_error_bound`.
* Section 24, Theorem 24.1 (`p.tex:5211–5223`): `logarithmic_conjugation_theorem`,
  `simply_connected_harmonic_conjugate`, `annulus_logarithmic_conjugation_witness`.
* Hilbert transform (`p.tex:6250–6268`):
  `rational_wienerHopf_real_symmetry`, `rational_wienerHopf_witness`.
-/

@[expose] public section

open Bornology Complex InnerProductSpace MeasureTheory Metric Polynomial Set
open scoped Interval Real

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
noncomputable def cauchyTransformInterval (w : ℝ → ℂ) (c d : ℝ) (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ x in c..d, w x / (s - (x : ℂ))

/-- Definitional unfolding of `cauchyTransformInterval`. -/
theorem cauchyTransformInterval_def (w : ℝ → ℂ) (c d : ℝ) (s : ℂ) :
    cauchyTransformInterval w c d s =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ x in c..d, w x / (s - (x : ℂ)) :=
  rfl

/-- A **simple-pole rational function** in partial-fraction form:
`r(s) = C₀ + ∑ k, res k / (s - poles k)`. -/
noncomputable def simplePoleRational {n : ℕ} (C₀ : ℂ) (poles res : Fin n → ℂ) (s : ℂ) : ℂ :=
  C₀ + ∑ k : Fin n, res k / (s - poles k)

/-- Definitional unfolding of `simplePoleRational`. -/
theorem simplePoleRational_def {n : ℕ} (C₀ : ℂ) (poles res : Fin n → ℂ) (s : ℂ) :
    simplePoleRational C₀ poles res s = C₀ + ∑ k : Fin n, res k / (s - poles k) :=
  rfl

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

/-- **Rational Wiener–Hopf splitting and Hilbert transform symmetry.** If `r = rPlus + rMinus` is
a partial-fraction splitting with `rPlus(z) = ∑ k, c k / (z - p k)` having all poles `p k` in the
open lower half-plane `(p k).im < 0` and
`rMinus(z) = ∑ k, starRingEnd ℂ (c k) / (z - starRingEnd ℂ (p k))` having the conjugate poles and
residues in the open upper half-plane, then:
1. `rMinus(z) = \overline{rPlus(\bar z)}` and `r(\bar z) = \overline{r(z)}` everywhere on `ℂ`;
2. `rPlus` is holomorphic on the closed upper half-plane `{z | 0 ≤ z.im}` and `rMinus` is
   holomorphic on the closed lower half-plane `{z | z.im ≤ 0}`;
3. On `ℝ`, `rPlus` and `rMinus` have equal real parts and opposite imaginary parts, so
   `r(t) = 2 Re(rPlus(t))` is real-valued and `(rPlus(t) - rMinus(t)) / i = 2 Im(rPlus(t))`
   recovers the Hilbert transform. -/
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
      ((2 * (rPlus (t : ℂ)).im : ℝ) : ℂ)) := by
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
  refine ⟨hsymm, hr_symm, ⟨hrPlus_diff, hrMinus_diff⟩, hreal_parts, ?_, ?_⟩
  · intro t
    have ⟨hre, him⟩ := hreal_parts t
    have hsum : rPlus (t : ℂ) + rMinus (t : ℂ) = ((2 * (rPlus (t : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hre, him, two_mul]
    exact ⟨by rw [hr (t : ℂ), hsum], hsum⟩
  · intro t
    have ⟨hre, him⟩ := hreal_parts t
    rw [div_eq_iff Complex.I_ne_zero]
    apply Complex.ext <;> simp [hre, him, two_mul]; ring

/-- **Nontrivial witness for rational Wiener–Hopf symmetry.** For `rPlus(z) = (z + i)⁻¹` (pole
`-i` in the lower half-plane) and `rMinus(z) = (z - i)⁻¹`, `r(1) = 1` and at `t = 1` the
Hilbert transform formula `(rPlus(1) - rMinus(1)) / i = 2 Im(rPlus(1)) = -1 ≠ 0` holds. -/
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
  have hsymm := hmain.2.2.2.2.2 1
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
  exact ⟨hp, hrPlus, hrMinus, hr1, hsymm, him⟩

end HilbertTransform

end Papers.arxiv_2510_16237.PotentialAndHarmonic

end
