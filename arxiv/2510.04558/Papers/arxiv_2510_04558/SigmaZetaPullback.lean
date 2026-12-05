module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyoji Saito, "Winding quotients for virtual
   period maps of rank 1", arXiv:2510.04558, https://arxiv.org/abs/2510.04558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_04558/README.md.
-/

public import Papers.arxiv_2510_04558.PeriodEquation
public import Papers.arxiv_2510_04558.WindingProduct
public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.NumberTheory.ModularForms.HeckeTrick

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Pullback Formulas for Weierstrass $\sigma$ and $\zeta$, and Remark 6.3 Identities

This module formalizes Appendix Assertion C (equations (11) and (12), and the oddness remark
following Assertion C) and Remark 6.3(1)–(2) of Kyoji Saito's preprint *Winding quotients for
virtual period maps of rank 1* (`arXiv:2510.04558`, CC0 1.0), together with exact witness
counterexamples for two formula discrepancies in the compiled text.

## Main declarations

* `Papers.arxiv_2510_04558.G2_eq_pi_sq_div_three_mul_E2`,
  `Papers.arxiv_2510_04558.eisensteinE2_line484_counterexample`: normalization relation
  `G2 τ = (π² / 3) E2 τ` and discrepancy witness at `τ = UpperHalfPlane.I` for line 484's
  `1 / π²` prefactor.
* `Papers.arxiv_2510_04558.weierstrassSigma_periodPair_eq`,
  `Papers.arxiv_2510_04558.weierstrassSigma_neg_of_eq12`: Appendix equation (12) expressing
  `τ.periodPair.weierstrassSigma u` via `windingU`, `ModularForm.eta τ`, and `E2 τ`, and
  recovery of oddness `σ(-u, τ) = -σ(u, τ)` from equations (12) and (5).
* `Papers.arxiv_2510_04558.weierstrassZeta_periodPair_eq`,
  `Papers.arxiv_2510_04558.weierstrassZeta_I_half`: Appendix equation (11) expressing
  `τ.periodPair.weierstrassZeta u` on `ℂ \ Λ_τ` via `windingV` and `E2 τ`, and evaluation at
  `τ = i`, `u = 1 / 2`.
* `Papers.arxiv_2510_04558.jacobi_triple_product_windingU`,
  `Papers.arxiv_2510_04558.jacobi_triple_product_tprod`: Remark 6.3(1) Jacobi triple product
  identity in terms of `windingU`.
* `Papers.arxiv_2510_04558.windingVPlus_eq_lambertSeries`,
  `Papers.arxiv_2510_04558.lambertSeries_mul_eq_windingVPlus`,
  `Papers.arxiv_2510_04558.lambert_remark63_counterexample`: Remark 6.3(2) Lambert series
  expansion of `windingVPlus` on `‖w‖ < 1, ‖q‖ < 1` and concrete discrepancy witness at
  `(w, q) = (1 / 2, 1 / 4)` for display line 521.

## Source correspondence

Formalizes Section 6 Remark 6.3(1)–(2) (lines 484, 508–524) and the Appendix Assertion C and
following Note (lines 602–673) of `WindMorphism12_5Final.tex`.

## Formalization Notes

* Line 484 defines `E_2(τ) = (1 / π²) ∑_m (∑_n' 1 / (m τ + n)²)` while citing Zagier p. 19.
  The standard Zagier normalization `EisensteinSeries.E2` carries the prefactor `3 / π²`
  (`(1 / π²) G2 τ = (1 / 3) E2 τ`), verified concretely at `τ = UpperHalfPlane.I` where
  `(1 / π²) G2 i = 1 / π ≠ 3 / π = E2 i` (`eisensteinE2_line484_counterexample`).
* Line 521 (Remark 6.3(2)) displays `∑_{n=0}^∞ w^n q^n / (1 - q^n) = ∑_{n=0}^∞ w q^n / (1 - w q^n)
  = 𝒱(w, q)` on `𝔻_w × 𝔻_q`. Setting aside the singular `n = 0` summand (`1 - q^0 = 0`), the
  series `∑_{n ≥ 1} (w q)^n / (1 - q^n)` equals `𝒱_+(q w, q)` rather than `𝒱_+(w, q)` (the true
  Lambert series for `𝒱_+(w, q)` is `∑_{n ≥ 1} w^n / (1 - q^n)`), and the right-hand side omits
  the `+` subscript from line 518 (`𝒱_+`, not `𝒱`). At `(w, q) = (1 / 2, 1 / 4)`, the displayed
  sum equals `𝒱_+(1 / 8, 1 / 4)` with positive real part, which differs from both
  `𝒱(1 / 2, 1 / 4) = 0` and `𝒱_+(1 / 2, 1 / 4)` (`lambert_remark63_counterexample`).
-/

public section

noncomputable section

open Complex Filter Metric Set Topology UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2510_04558

/-! ### Weight-2 Eisenstein series normalization and line 484 discrepancy -/

/-- Exact relation between `EisensteinSeries.G2` and Zagier's normalized `EisensteinSeries.E2`:
`G2 τ = (π² / 3) * E2 τ` for every `τ ∈ ℍ`. -/
theorem G2_eq_pi_sq_div_three_mul_E2 (τ : ℍ) :
    EisensteinSeries.G2 τ = (π ^ 2 / 3) * EisensteinSeries.E2 τ := by
  rw [← UpperHalfPlane.quasiPeriod_one_eq_G2 τ,
    UpperHalfPlane.quasiPeriod_one_eq_pi_sq_div_three_mul_E2 τ]

/-- Discrepancy witness for line 484 (`E_2(τ) = (1 / π²) ∑_m ∑_n' (m τ + n)^{-2}`): at
`τ = UpperHalfPlane.I`, `(1 / π²) * G2 i = 1 / π`, which differs from Zagier's normalized
`E2 i = 3 / π` by a factor of `3`. -/
theorem eisensteinE2_line484_counterexample :
    (1 / (π : ℂ) ^ 2) * EisensteinSeries.G2 UpperHalfPlane.I = 1 / π ∧
      (1 / (π : ℂ) ^ 2) * EisensteinSeries.G2 UpperHalfPlane.I ≠
        EisensteinSeries.E2 UpperHalfPlane.I := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heq : (1 / (π : ℂ) ^ 2) * EisensteinSeries.G2 UpperHalfPlane.I = 1 / π := by
    rw [EisensteinSeries.G2_I]
    field_simp [hpi]
  refine ⟨heq, ?_⟩
  rw [heq, EisensteinSeries.E2_I]
  intro h
  have h13 : (1 : ℂ) = 3 := by
    have hm := congrArg (· * (π : ℂ)) h
    field_simp [hpi] at hm
    exact hm
  norm_num at h13

/-! ### Appendix Assertion C: Equation (12) for `σ(u, τ)` and oddness -/

/-- **Appendix Equation (12)**: for `τ ∈ ℍ` and `u ∈ ℂ`, with `w = exp(2πi u)` and
`q = monodromyMultiplier τ = exp(2πi τ)`,
`σ_{Λ_τ}(u) = -(2πi)⁻¹ (𝒰(w, q) / η(τ)²) exp((π²/6) E_2(τ) u² - πi u + (πi/6) τ)`. -/
theorem weierstrassSigma_periodPair_eq (τ : ℍ) (u : ℂ) :
    τ.periodPair.weierstrassSigma u =
      -(2 * π * Complex.I)⁻¹ *
        (windingU (cexp (2 * π * Complex.I * u)) (monodromyMultiplier τ) /
          ModularForm.eta τ ^ 2) *
        cexp (π ^ 2 / 6 * EisensteinSeries.E2 τ * u ^ 2 -
          π * Complex.I * u + π * Complex.I / 6 * (τ : ℂ)) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heta : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2
  set P : ℂ := ∏' n : ℕ, (1 - monodromyMultiplier τ ^ (n + 1))
  have heta_eq : ModularForm.eta (τ : ℂ) =
      cexp (2 * π * Complex.I * (τ : ℂ) / 24) * P := by
    simpa [P, monodromyMultiplier_def] using TauCeti.ModularForm.eta_eq_exp_mul_tprod (τ : ℂ)
  have hP : P ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heta_eq
    exact heta heta_eq
  rw [UpperHalfPlane.weierstrassSigma_periodPair_eq, UpperHalfPlane.jacobiOddTheta_eq_qTheta,
    ← monodromyMultiplier_def, ← windingU_def, G2_eq_pi_sq_div_three_mul_E2]
  have heta_cube : ModularForm.eta (τ : ℂ) ^ 3 =
      ModularForm.eta (τ : ℂ) ^ 2 * (cexp (2 * π * Complex.I * (τ : ℂ) / 24) * P) := by
    rw [← heta_eq, pow_succ]
  rw [heta_cube]
  have hexp_mul :
      cexp ((π ^ 2 / 3) * EisensteinSeries.E2 τ / 2 * u ^ 2) *
          cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * u) /
          cexp (2 * π * Complex.I * (τ : ℂ) / 24) =
        cexp (π ^ 2 / 6 * EisensteinSeries.E2 τ * u ^ 2 -
          π * Complex.I * u + π * Complex.I / 6 * (τ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    ring
  set E1 : ℂ := cexp ((π ^ 2 / 3) * EisensteinSeries.E2 τ / 2 * u ^ 2)
  set E2term : ℂ := cexp (π * Complex.I * (τ : ℂ) / 4 - π * Complex.I * u)
  set E3 : ℂ := cexp (2 * π * Complex.I * (τ : ℂ) / 24)
  set U : ℂ := windingU (cexp (2 * π * Complex.I * u)) (monodromyMultiplier τ)
  set Eta2 : ℂ := ModularForm.eta (τ : ℂ) ^ 2
  have hEta2 : Eta2 ≠ 0 := pow_ne_zero 2 heta
  have hE3 : E3 ≠ 0 := Complex.exp_ne_zero _
  calc
    E1 * (-((-Complex.I * E2term * P) * U) / (2 * π * (Eta2 * (E3 * P))))
        = -(2 * π * Complex.I)⁻¹ * (U / Eta2) * (E1 * E2term / E3) *
            (-(Complex.I * Complex.I)) := by
          field_simp [hpi, Complex.I_ne_zero, hEta2, hE3, hP]
    _ = -(2 * π * Complex.I)⁻¹ * (U / Eta2) * (E1 * E2term / E3) := by
          rw [Complex.I_mul_I, neg_neg, mul_one]
    _ = -(2 * π * Complex.I)⁻¹ * (U / Eta2) *
          cexp (π ^ 2 / 6 * EisensteinSeries.E2 τ * u ^ 2 -
            π * Complex.I * u + π * Complex.I / 6 * (τ : ℂ)) := by
          rw [hexp_mul]

/-- Remark following Assertion C (line 673): Equation (12) combined with the involution relation
(5) `𝒰(w, q) = -w 𝒰(w⁻¹, q)` immediately recovers oddness `σ(-u, τ) = -σ(u, τ)`. -/
theorem weierstrassSigma_neg_of_eq12 (τ : ℍ) (u : ℂ) :
    τ.periodPair.weierstrassSigma (-u) = -τ.periodPair.weierstrassSigma u := by
  rw [weierstrassSigma_periodPair_eq τ (-u), weierstrassSigma_periodPair_eq τ u]
  have hw_neg : cexp (2 * π * Complex.I * (-u)) = (cexp (2 * π * Complex.I * u))⁻¹ := by
    rw [mul_neg, Complex.exp_neg]
  have hinv := windingU_eq_neg_mul_inv (q := monodromyMultiplier τ)
    (inv_ne_zero (Complex.exp_ne_zero (2 * π * Complex.I * u))) (norm_monodromyMultiplier_lt_one τ)
  rw [inv_inv] at hinv
  rw [hw_neg, hinv]
  have hexp :
      -(cexp (2 * π * Complex.I * u))⁻¹ *
          cexp (π ^ 2 / 6 * EisensteinSeries.E2 τ * (-u) ^ 2 -
            π * Complex.I * (-u) + π * Complex.I / 6 * (τ : ℂ)) =
        -cexp (π ^ 2 / 6 * EisensteinSeries.E2 τ * u ^ 2 -
          π * Complex.I * u + π * Complex.I / 6 * (τ : ℂ)) := by
    rw [← Complex.exp_neg, neg_mul, ← Complex.exp_add]
    congr 2
    ring
  calc
    -(2 * π * Complex.I)⁻¹ *
        (-(cexp (2 * π * Complex.I * u))⁻¹ *
            windingU (cexp (2 * π * Complex.I * u)) (monodromyMultiplier τ) /
          ModularForm.eta τ ^ 2) *
        cexp (π ^ 2 / 6 * EisensteinSeries.E2 τ * (-u) ^ 2 -
          π * Complex.I * (-u) + π * Complex.I / 6 * (τ : ℂ))
      = -(2 * π * Complex.I)⁻¹ *
          (windingU (cexp (2 * π * Complex.I * u)) (monodromyMultiplier τ) /
            ModularForm.eta τ ^ 2) *
          (-(cexp (2 * π * Complex.I * u))⁻¹ *
            cexp (π ^ 2 / 6 * EisensteinSeries.E2 τ * (-u) ^ 2 -
              π * Complex.I * (-u) + π * Complex.I / 6 * (τ : ℂ))) := by ring
    _ = _ := by rw [hexp]; ring

/-! ### Appendix Assertion C: Equation (11) for `ζ(u, τ)` -/

private lemma one_sub_cexp_mul_monodromy_zpow_ne_zero (τ : ℍ) {u : ℂ}
    (hu : u ∉ τ.periodPair.lattice) (m : ℤ) :
    1 - cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ m ≠ 0 := by
  intro h0
  have h1 : cexp (2 * π * Complex.I * u) * monodromyMultiplier τ ^ m = 1 :=
    (sub_eq_zero.mp h0).symm
  have hexp : cexp (2 * π * Complex.I * (u + (m : ℂ) * (τ : ℂ))) = 1 := by
    rw [mul_add, Complex.exp_add, monodromyMultiplier_def, ← Complex.exp_int_mul] at *
    convert h1 using 2
    congr 1
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hu_eq : u + (m : ℂ) * (τ : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]
    ring
  have hmem : u ∈ τ.periodPair.lattice := by
    rw [PeriodPair.mem_lattice]
    refine ⟨-m, n, ?_⟩
    rw [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    push_cast
    linear_combination -hu_eq
  exact hu hmem

/-- **Appendix Equation (11)**: for `τ ∈ ℍ` and `u ∉ Λ_τ`, with `w = exp(2πi u)` and
`q = monodromyMultiplier τ = exp(2πi τ)`,
`ζ_{Λ_τ}(u) = -2πi 𝒱(w, q) + (π²/3) E_2(τ) u - πi`. -/
theorem weierstrassZeta_periodPair_eq (τ : ℍ) {u : ℂ} (hu : u ∉ τ.periodPair.lattice) :
    τ.periodPair.weierstrassZeta u =
      -2 * π * Complex.I *
          windingV (cexp (2 * π * Complex.I * u)) (monodromyMultiplier τ) +
        π ^ 2 / 3 * EisensteinSeries.E2 τ * u - π * Complex.I := by
  let g : ℂ → ℂ := fun z ↦ cexp (2 * π * Complex.I * z)
  set w : ℂ := g u
  set q : ℂ := monodromyMultiplier τ
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hq0 : q ≠ 0 := monodromyMultiplier_ne_zero τ
  have hq : ‖q‖ < 1 := norm_monodromyMultiplier_lt_one τ
  have hdiv : ∀ m : ℤ, 1 - w * q ^ m ≠ 0 :=
    one_sub_cexp_mul_monodromy_zpow_ne_zero τ hu
  have hU_ne : windingU w q ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := (windingU_eq_zero_iff hw hq0 hq).mp h0
    exact hdiv m hm
  let C : ℂ := -(2 * π * Complex.I)⁻¹ / ModularForm.eta τ ^ 2
  have hC : C ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (inv_ne_zero Complex.two_pi_I_ne_zero))
      (pow_ne_zero 2 (ModularForm.eta_ne_zero τ.2))
  let φ : ℂ → ℂ := fun z ↦
    π ^ 2 / 6 * EisensteinSeries.E2 τ * z ^ 2 - π * Complex.I * z +
      π * Complex.I / 6 * (τ : ℂ)
  have hσ_fun : τ.periodPair.weierstrassSigma =
      fun z : ℂ ↦ C * (windingU (g z) q * cexp (φ z)) := by
    ext z
    rw [weierstrassSigma_periodPair_eq τ z]
    dsimp only [C, g, φ, q]
    ring
  have hU_diff_w : DifferentiableAt ℂ (fun z' : ℂ ↦ windingU z' q) w := by
    have hcomp := (differentiableOn_windingU (w, q)
      ⟨hw, by simpa [Metric.mem_ball] using hq⟩).differentiableAt
      ((isOpen_compl_singleton.prod Metric.isOpen_ball).mem_nhds
        ⟨hw, by simpa [Metric.mem_ball] using hq⟩)
    exact hcomp.comp w ((differentiableAt_id : DifferentiableAt ℂ id w).prodMk
      (differentiableAt_const q))
  have hg_deriv : HasDerivAt g (2 * π * Complex.I * w) u := by
    have hlin : HasDerivAt (fun z : ℂ ↦ 2 * π * Complex.I * z) (2 * π * Complex.I) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * π * Complex.I)
    exact (hlin.cexp).congr_deriv (by dsimp [g, w]; ring)
  have hg_diff : DifferentiableAt ℂ g u := hg_deriv.differentiableAt
  have hUg_diff : DifferentiableAt ℂ (fun z : ℂ ↦ windingU (g z) q) u :=
    (hU_diff_w.comp u hg_diff : DifferentiableAt ℂ ((fun z' : ℂ ↦ windingU z' q) ∘ g) u)
  have hφ_deriv : HasDerivAt φ
      (π ^ 2 / 3 * EisensteinSeries.E2 τ * u - π * Complex.I) u := by
    have h1 : HasDerivAt (fun z : ℂ ↦ π ^ 2 / 6 * EisensteinSeries.E2 τ * z ^ 2)
        (π ^ 2 / 6 * EisensteinSeries.E2 τ * (2 * u)) u := by
      convert (hasDerivAt_pow 2 u).const_mul (π ^ 2 / 6 * EisensteinSeries.E2 τ) using 1
      norm_num
    have h2 : HasDerivAt (fun z : ℂ ↦ π * Complex.I * z) (π * Complex.I) u := by
      simpa using (hasDerivAt_id u).const_mul (π * Complex.I)
    have h3 : HasDerivAt (fun _ : ℂ ↦ π * Complex.I / 6 * (τ : ℂ)) 0 u :=
      hasDerivAt_const u _
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  have hφ_diff : DifferentiableAt ℂ φ u := hφ_deriv.differentiableAt
  have hexp_diff : DifferentiableAt ℂ (fun z : ℂ ↦ cexp (φ z)) u := hφ_diff.cexp
  have hcomp_ld : logDeriv (fun z : ℂ ↦ windingU (g z) q) u =
      logDeriv (fun z' : ℂ ↦ windingU z' q) w * (2 * π * Complex.I * w) := by
    rw [logDeriv_fun_comp (f := fun z' : ℂ ↦ windingU z' q) (g := g) hU_diff_w hg_diff,
      hg_deriv.deriv]
  have hexp_ld : logDeriv (fun z : ℂ ↦ cexp (φ z)) u =
      π ^ 2 / 3 * EisensteinSeries.E2 τ * u - π * Complex.I := by
    rw [logDeriv_fun_comp (f := Complex.exp) (g := φ) Complex.differentiableAt_exp hφ_diff,
      Complex.logDeriv_exp, Pi.one_apply, one_mul, hφ_deriv.deriv]
  rw [← τ.periodPair.hasDerivAt_weierstrassSigma_div hu, ← logDeriv_apply, hσ_fun,
    logDeriv_const_mul u C hC,
    logDeriv_fun_mul (f := fun z : ℂ ↦ windingU (g z) q) (g := fun z : ℂ ↦ cexp (φ z)) u
      hU_ne (Complex.exp_ne_zero _) hUg_diff hexp_diff,
    hcomp_ld, hexp_ld]
  have hV := windingV_eq_neg_mul_logDeriv hw hq0 hq hdiv
  calc
    logDeriv (fun z' : ℂ ↦ windingU z' q) w * (2 * π * Complex.I * w) +
        (π ^ 2 / 3 * EisensteinSeries.E2 τ * u - π * Complex.I)
      = -2 * π * Complex.I * (-w * logDeriv (fun z' : ℂ ↦ windingU z' q) w) +
          π ^ 2 / 3 * EisensteinSeries.E2 τ * u - π * Complex.I := by ring
    _ = -2 * π * Complex.I * windingV w q +
          π ^ 2 / 3 * EisensteinSeries.E2 τ * u - π * Complex.I := by rw [← hV]

/-- Concrete consistency witness for Equation (11) at `τ = UpperHalfPlane.I` and `u = 1 / 2`:
`windingV (-1) (monodromyMultiplier I) = -1 / 2`, so Equation (11) evaluates `ζ_{Λ_i}(1 / 2)`
to `π / 2`, matching `η₂(i) = 2 ζ_{Λ_i}(1 / 2) = π`. -/
theorem weierstrassZeta_I_half :
    UpperHalfPlane.I.periodPair.weierstrassZeta (1 / 2) = π / 2 := by
  have hu : (1 / 2 : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
    simpa [UpperHalfPlane.periodPair_ω₂] using
      UpperHalfPlane.I.periodPair.ω₂_div_two_notMem_lattice
  have hw : cexp (2 * π * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [show 2 * π * Complex.I * (1 / 2 : ℂ) = π * Complex.I by ring, Complex.exp_pi_mul_I]
  have hV : windingV (-1) (monodromyMultiplier UpperHalfPlane.I) = -1 / 2 := by
    have hdiv :
        ∀ m : ℤ, 1 - (-1 : ℂ) * monodromyMultiplier UpperHalfPlane.I ^ m ≠ 0 := fun m ↦ by
      simpa only [hw] using one_sub_cexp_mul_monodromy_zpow_ne_zero UpperHalfPlane.I hu m
    have hadd := windingV_add_inv_add_one (w := (-1 : ℂ))
      (q := monodromyMultiplier UpperHalfPlane.I) (by norm_num) (by norm_num)
      (monodromyMultiplier_ne_zero _) (norm_monodromyMultiplier_lt_one _) hdiv
    rw [inv_neg, inv_one] at hadd
    linear_combination hadd / 2
  rw [weierstrassZeta_periodPair_eq UpperHalfPlane.I hu, hw, hV, EisensteinSeries.E2_I]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### Remark 6.3(1): Jacobi triple product for `𝒰(w, q)` -/

/-- **Remark 6.3(1)**: the function `𝒰(w, q)` gives the double product factor of the Jacobi triple
product identity,
`∑_{m ∈ ℤ} q^{m(m - 1)/2} (-w)^m = (∏_{m ≥ 1} (1 - q^m)) · 𝒰(w, q)` for `‖q‖ < 1` and `w ≠ 0`. -/
theorem jacobi_triple_product_windingU {w q : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    (∑' m : ℤ, q ^ (m * (m - 1) / 2) * (-w) ^ m) =
      (∏' m : ℕ, (1 - q ^ (m + 1))) * windingU w q := by
  have hjtp := QCalculus.tsum_jacobi_triple_product hq hw
  have hsum : (∑' m : ℤ, q ^ (m * (m - 1) / 2) * (-w) ^ m) =
      ∑' m : ℤ, (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * w ^ m := by
    refine tsum_congr fun m ↦ ?_
    rw [neg_eq_neg_one_mul w, mul_zpow]
    ring
  have hqq : TauCeti.qPochhammerInf q q = ∏' m : ℕ, (1 - q ^ (m + 1)) := by
    rw [qPochhammerInf_eq_tprod_nat hq]
    exact tprod_congr fun m ↦ by rw [pow_succ']
  rw [hsum, hjtp, hqq, mul_assoc, windingU_eq_mul hq, windingUPlus_def, windingUMinus_def,
    div_eq_mul_inv, mul_comm q w⁻¹]

/-- Expanded three-product form of Remark 6.3(1):
`∑_{m ∈ ℤ} q^{m(m - 1)/2} (-w)^m =`
`∏_{m ≥ 1} (1 - q^m) · ∏_{m ≥ 0} (1 - w q^m) · ∏_{m ≥ 1} (1 - w⁻¹ q^m)`. -/
theorem jacobi_triple_product_tprod {w q : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    (∑' m : ℤ, q ^ (m * (m - 1) / 2) * (-w) ^ m) =
      (∏' m : ℕ, (1 - q ^ (m + 1))) * (∏' m : ℕ, (1 - w * q ^ m)) *
        (∏' m : ℕ, (1 - w⁻¹ * q ^ (m + 1))) := by
  rw [jacobi_triple_product_windingU hq hw, windingU_eq_mul hq, windingUPlus_def,
    qPochhammerInf_eq_tprod_nat hq, windingUMinus_eq_tprod hq, mul_assoc]

/-! ### Remark 6.3(2): Lambert series for `𝒱_+(w, q)` and line 521 discrepancy -/

private lemma norm_mul_pow_lt_one {w q : ℂ} (hw : ‖w‖ < 1) (hq : ‖q‖ < 1) (m : ℕ) :
    ‖w * q ^ m‖ < 1 := by
  rw [norm_mul, norm_pow]
  calc
    ‖w‖ * ‖q‖ ^ m ≤ ‖w‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg w)
    _ < 1 := by linarith

private lemma summable_lambert_prod {w q : ℂ} (hw : ‖w‖ < 1) (hq : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ+ ↦ w ^ (p.2 : ℕ) * q ^ (p.1 * (p.2 : ℕ)) := by
  have hs1 : Summable fun m : ℕ ↦ ‖‖q‖ ^ m‖ := by
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg q) _)] using
      summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs2 : Summable fun n : ℕ+ ↦ ‖‖w‖ ^ (n : ℕ)‖ := by
    have hbase : Summable fun n : ℕ+ ↦ ‖w‖ ^ (n : ℕ) :=
      (summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective PNat.coe_injective
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _)] using hbase
  have hprod : Summable fun p : ℕ × ℕ+ ↦ ‖q‖ ^ p.1 * ‖w‖ ^ (p.2 : ℕ) :=
    summable_mul_of_summable_norm hs1 hs2
  have hnorm : Summable fun p : ℕ × ℕ+ ↦ ‖w ^ (p.2 : ℕ) * q ^ (p.1 * (p.2 : ℕ))‖ := by
    refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [norm_mul, norm_pow, norm_pow, mul_comm (‖w‖ ^ (p.2 : ℕ))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right p.1 p.2.pos))
      (pow_nonneg (norm_nonneg w) _)
  exact hnorm.of_norm

/-- **Remark 6.3(2)**: on the bidisc `‖w‖ < 1`, `‖q‖ < 1`, `𝒱_+(w, q)` is represented by the
Lambert series `∑_{n ≥ 1} w^n / (1 - q^n)`. -/
theorem windingVPlus_eq_lambertSeries {w q : ℂ} (hw : ‖w‖ < 1) (hq : ‖q‖ < 1) :
    windingVPlus w q = ∑' n : ℕ+, w ^ (n : ℕ) / (1 - q ^ (n : ℕ)) := by
  have hrow : ∀ m : ℕ,
      w * q ^ m / (1 - w * q ^ m) = ∑' n : ℕ+, w ^ (n : ℕ) * q ^ (m * (n : ℕ)) := fun m ↦ by
    have hgeom := (hasSum_geometric_of_norm_lt_one (norm_mul_pow_lt_one hw hq m)).mul_left
      (w * q ^ m)
    have hsum : HasSum (fun k : ℕ ↦ w ^ (k + 1) * q ^ (m * (k + 1)))
        (w * q ^ m / (1 - w * q ^ m)) := by
      refine hgeom.congr_fun fun k ↦ ?_
      rw [← pow_succ', mul_pow, ← pow_mul, mul_comm m (k + 1)]
    rw [← hsum.tsum_eq, ← Equiv.pnatEquivNat.symm.tsum_eq
      (fun n : ℕ+ ↦ w ^ (n : ℕ) * q ^ (m * (n : ℕ)))]
    exact tsum_congr fun k ↦ by simp
  have hcol : ∀ n : ℕ+,
      (∑' m : ℕ, w ^ (n : ℕ) * q ^ (m * (n : ℕ))) = w ^ (n : ℕ) / (1 - q ^ (n : ℕ)) := fun n ↦ by
    have hqn : ‖q ^ (n : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq n.pos.ne'
    have hgeom := (hasSum_geometric_of_norm_lt_one hqn).mul_left (w ^ (n : ℕ))
    rw [← div_eq_mul_inv] at hgeom
    refine (hgeom.congr_fun fun m ↦ ?_).tsum_eq
    rw [← pow_mul, mul_comm (n : ℕ) m]
  have hs := summable_lambert_prod hw hq
  calc
    windingVPlus w q
        = ∑' m : ℕ, w * q ^ m / (1 - w * q ^ m) := windingVPlus_def w q
    _ = ∑' m : ℕ, ∑' n : ℕ+, w ^ (n : ℕ) * q ^ (m * (n : ℕ)) := tsum_congr hrow
    _ = ∑' p : ℕ × ℕ+, w ^ (p.2 : ℕ) * q ^ (p.1 * (p.2 : ℕ)) := hs.tsum_prod.symm
    _ = ∑' p : ℕ+ × ℕ, w ^ (p.1 : ℕ) * q ^ (p.2 * (p.1 : ℕ)) := by
        rw [← (Equiv.prodComm ℕ ℕ+).tsum_eq
          (fun p : ℕ+ × ℕ ↦ w ^ (p.1 : ℕ) * q ^ (p.2 * (p.1 : ℕ)))]
        exact tsum_congr fun p ↦ by simp
    _ = ∑' n : ℕ+, ∑' m : ℕ, w ^ (n : ℕ) * q ^ (m * (n : ℕ)) := hs.prod_symm.tsum_prod
    _ = ∑' n : ℕ+, w ^ (n : ℕ) / (1 - q ^ (n : ℕ)) := tsum_congr hcol

/-- Shifted Lambert series on `‖w‖ < 1`, `‖q‖ < 1`:
`∑_{n ≥ 1} (w q)^n / (1 - q^n) = 𝒱_+(q w, q)`. -/
theorem lambertSeries_mul_eq_windingVPlus {w q : ℂ} (hw : ‖w‖ < 1) (hq : ‖q‖ < 1) :
    (∑' n : ℕ+, (w * q) ^ (n : ℕ) / (1 - q ^ (n : ℕ))) = windingVPlus (q * w) q := by
  have hqw : ‖q * w‖ < 1 := by
    rw [norm_mul]
    calc
      ‖q‖ * ‖w‖ ≤ ‖q‖ * 1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg q)
      _ < 1 := by linarith
  have hcongr : (∑' n : ℕ+, (w * q) ^ (n : ℕ) / (1 - q ^ (n : ℕ))) =
      ∑' n : ℕ+, (q * w) ^ (n : ℕ) / (1 - q ^ (n : ℕ)) :=
    tsum_congr fun n ↦ by rw [mul_comm w q]
  rw [hcongr, ← windingVPlus_eq_lambertSeries hqw hq]

/-- Discrepancy witness for Remark 6.3(2) display (line 521): at `(w, q) = (1 / 2, 1 / 4)`,
the `n = 0` denominator `1 - q ^ 0` vanishes while the positive-index Lambert sum
`∑_{n ≥ 1} w^n q^n / (1 - q^n)` equals `𝒱_+(1 / 8, 1 / 4)`, which differs from both
`𝒱(1 / 2, 1 / 4) = 0` and `𝒱_+(1 / 2, 1 / 4)` (having strictly positive real part strictly less
than `(𝒱_+(1 / 2, 1 / 4)).re`). -/
theorem lambert_remark63_counterexample :
    1 - (1 / 4 : ℂ) ^ 0 = 0 ∧
      (∑' n : ℕ+, (1 / 2 : ℂ) ^ (n : ℕ) * (1 / 4 : ℂ) ^ (n : ℕ) /
        (1 - (1 / 4 : ℂ) ^ (n : ℕ))) = windingVPlus (1 / 8) (1 / 4) ∧
      windingV (1 / 2) (1 / 4) = 0 ∧
      0 < (windingVPlus (1 / 8) (1 / 4)).re ∧
      (windingVPlus (1 / 8) (1 / 4)).re < (windingVPlus (1 / 2) (1 / 4)).re := by
  have hq : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hw : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h18 : (1 / 4 : ℂ) * (1 / 2 : ℂ) = 1 / 8 := by norm_num
  have h0 : 1 - (1 / 4 : ℂ) ^ 0 = 0 := by simp
  have hlam :
      (∑' n : ℕ+, (1 / 2 : ℂ) ^ (n : ℕ) * (1 / 4 : ℂ) ^ (n : ℕ) /
        (1 - (1 / 4 : ℂ) ^ (n : ℕ))) = windingVPlus (1 / 8) (1 / 4) := by
    have hshift := lambertSeries_mul_eq_windingVPlus hw hq
    rw [h18] at hshift
    rw [← hshift]
    exact tsum_congr fun n ↦ by rw [mul_pow]
  have hV_zero : windingV (1 / 2) (1 / 4) = 0 := by
    have hdiv_neg : ∀ m : ℕ, 1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ (-(m + 1 : ℤ)) ≠ 0 := by
      intro m hm
      have hpow : (1 / 4 : ℂ) ^ (-(m + 1 : ℤ)) = (4 : ℂ) ^ (m + 1) := by
        rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          show (1 / 4 : ℂ) = (4 : ℂ)⁻¹ by norm_num, inv_pow, inv_inv]
      have hcoe : 1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ (-(m + 1 : ℤ)) =
          ((1 - (1 / 2 : ℝ) * (4 : ℝ) ^ (m + 1) : ℝ) : ℂ) := by
        rw [hpow]; push_cast; rfl
      have hre := congrArg Complex.re hm
      rw [hcoe, Complex.ofReal_re, Complex.zero_re] at hre
      have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
      linarith
    rw [windingV_def, windingVMinus_eq_tsum_inv (by norm_num) (by norm_num) hq hdiv_neg,
      windingVPlus_def]
    have hneg :
        (∑' m : ℕ, -((1 / 2 : ℂ)⁻¹ * (1 / 4 : ℂ) ^ (m + 1)) /
            (1 - (1 / 2 : ℂ)⁻¹ * (1 / 4 : ℂ) ^ (m + 1))) =
          -∑' m : ℕ, (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ m / (1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ m) := by
      rw [← tsum_neg]
      refine tsum_congr fun m ↦ ?_
      have hterm : (1 / 2 : ℂ)⁻¹ * (1 / 4 : ℂ) ^ (m + 1) = (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ m := by
        rw [pow_succ']
        ring
      rw [hterm, neg_div]
    rw [hneg, add_neg_cancel]
  have hpos : 0 < (windingVPlus (1 / 8) (1 / 4)).re := by
    let a : ℕ → ℝ := fun m ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m / (1 - (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m)
    have ha_nonneg : ∀ m : ℕ, 0 ≤ a m := fun m ↦ by
      have h1 : 0 ≤ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m := by positivity
      have h2 : (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m ≤ 1 / 8 := by
        calc (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ m
            ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
          _ = 1 / 8 := mul_one _
      exact div_nonneg h1 (by linarith)
    have hcoe : ∀ m : ℕ,
        ((a m : ℝ) : ℂ) = (1 / 8 : ℂ) * (1 / 4 : ℂ) ^ m / (1 - (1 / 8 : ℂ) * (1 / 4 : ℂ) ^ m) :=
      fun m ↦ by dsimp [a]; push_cast; rfl
    have hsumC : Summable fun m : ℕ ↦ ((a m : ℝ) : ℂ) := by
      simpa only [hcoe] using summable_windingVPlus (w := (1 / 8 : ℂ)) hq
    have hsumR : Summable a := Complex.summable_ofReal.mp hsumC
    have hre : (windingVPlus (1 / 8) (1 / 4)).re = ∑' m : ℕ, a m := by
      rw [windingVPlus_def, ← tsum_congr hcoe, ← Complex.ofReal_tsum, Complex.ofReal_re]
    have ha0 : a 0 = 1 / 7 := by dsimp [a]; norm_num
    have hle : a 0 ≤ ∑' m : ℕ, a m := hsumR.le_tsum 0 (fun m _ ↦ ha_nonneg m)
    rw [hre]
    exact lt_of_lt_of_le (by rw [ha0]; norm_num) hle
  have hlt : (windingVPlus (1 / 8) (1 / 4)).re < (windingVPlus (1 / 2) (1 / 4)).re := by
    have hdiv_pos : ∀ m : ℕ, 1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ m ≠ 0 := by
      intro m hm
      have hcoe : 1 - (1 / 2 : ℂ) * (1 / 4 : ℂ) ^ m =
          ((1 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m : ℝ) : ℂ) := by
        push_cast; rfl
      have hre := congrArg Complex.re hm
      rw [hcoe, Complex.ofReal_re, Complex.zero_re] at hre
      have hpow : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hsh := windingVPlus_eq_shift_add (w := (1 / 2 : ℂ)) (by norm_num) hq hdiv_pos
    rw [h18, show (1 / 2 : ℂ) / (1 - (1 / 2 : ℂ)) = 1 by norm_num] at hsh
    have hsh_re := congrArg Complex.re hsh
    simp only [Complex.add_re, Complex.one_re] at hsh_re
    linarith
  exact ⟨h0, hlam, hV_zero, hpos, hlt⟩

end Papers.arxiv_2510_04558

end
