module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2510_20065.Basic
public import Papers.arxiv_2510_20065.ExteriorPolygonal
public import Papers.arxiv_2510_20065.PolygonalBlaschke
public import Papers.arxiv_2510_20065.PolygonalCounting
public import Papers.arxiv_2510_20065.PolygonalTransport
public import Papers.arxiv_2510_20065.PolygonalWinding

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Polygonal Conformal Mappings: Example 4.11, Theorem 4.12, Remark 4.13, and Theorem 4.14

This module formalizes Example 4.11, Theorem 4.12, Remark 4.13, and Theorem 4.14 of Hugo Arbeláez,
Martin Chuaqui, Rodrigo Hernández, and Willy Sierra, *On the localization of the poles of the best
Möbius approximations of $f$* (`arXiv:2510.20065v1`), unconditionally on canonical polygonal
conformal mappings.

## Main declarations

* `Papers.«arxiv-2510.20065».crossDomainDeriv`,
  `Papers.«arxiv-2510.20065».example_4_11_cross_repaired`,
  `Papers.«arxiv-2510.20065».example_4_11_cross_surjective`,
  `Papers.«arxiv-2510.20065».example_4_11_cross_bmaPole_surjective`,
  `Papers.«arxiv-2510.20065».example_4_11_typo_counterexample`: repaired cross-domain mapping
  $f'(z) = ((1 - z^4) \sqrt{1 + z^4})^{-1}$ with $P_f(z) = (1 + z^4 + 2z^8)/(z^3 + 3z^7)$ mapping
  $\mathbb{D} \setminus \{z^3 + 3z^7 = 0\}$ onto $\mathbb{C}$, together with the counterexample
  showing that the paper's printed formula $((1 - z)^4 \sqrt{1 + z^4})^{-1}$ yields
  $P_{f_{\mathrm{typo}}}(0) = 1/2 \neq \infty$.
* `Papers.«arxiv-2510.20065».theorem_4_12_boundedPolygon`,
  `Papers.«arxiv-2510.20065».theorem_4_12_unboundedPolygon`,
  `Papers.«arxiv-2510.20065».theorem_4_12_polygonalEnds`: unconditional **Theorem 4.12** for
  conformal bijections `f : ball 0 1 → U` onto bounded polygonal Jordan domains, unbounded polygonal
  Jordan domains with a sector at infinity, and unbounded simply connected polygonal domains with
  polygonal ends, deriving equation (16), the Chuaqui–Duren–Osgood (2014) convex/concave vertex
  counts (`k + 1` convex, `m` concave), and the exact multiplicity-weighted counts of `P_f(z) = b`
  (`k` for `1 < ‖b‖`) and `P_f(z) = a` (`m` for `‖a‖ < 1`).
* `Papers.«arxiv-2510.20065».theorem_4_14_exteriorPolygon`: unconditional **Remark 4.13 and Theorem
  4.14** for conformal bijections `f : ball 0 1 \ {0} → (closure U)ᶜ` with `f(0) = ∞`, deriving
  equation (17), the convex/concave vertex counts (`k + 2` convex, `m` concave), the meromorphic
  extension `bmaPoleExt f = z ^ 3 * B_k / B_m`, and the exact multiplicity-weighted counts of
  `bmaPoleExt f z = b` (`m` for `1 < ‖b‖`) and `bmaPoleExt f z = a` (`k + 3` for **all** `‖a‖ < 1`,
  including `a = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Bornology Complex Filter Function Metric Set Topology
open scoped ComplexConjugate OnePoint Real

/-! ### Example 4.11: Cross-domain conformal mapping and typo counterexample -/

section Example411

/-- Principal holomorphic branch of `√(1 + z ^ 4)` on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
noncomputable def sqrtOnePlusZ4 (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + z ^ 4))

private lemma one_add_pow_four_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ^ 4 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hpow_lt : ‖z ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by norm_num)
  simp only [add_re, one_re]
  linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (z ^ 4))]

private lemma sqrtOnePlusZ4_sq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    sqrtOnePlusZ4 z ^ 2 = 1 + z ^ 4 := by
  rw [sqrtOnePlusZ4, ← Complex.exp_nat_mul,
    show (2 : ℕ) * ((1 / 2 : ℂ) * Complex.log (1 + z ^ 4)) = Complex.log (1 + z ^ 4) by
      push_cast; ring]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (one_add_pow_four_mem_slitPlane hz))

private lemma sqrtOnePlusZ4_ne_zero {z : ℂ} : sqrtOnePlusZ4 z ≠ 0 :=
  Complex.exp_ne_zero _

private lemma one_sub_pow_ne_zero (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hn : n ≠ 0 := by decide) : 1 - z ^ n ≠ 0 := by
  intro h0
  have hpow : ‖z ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) hn
  rw [← sub_eq_zero.mp h0, norm_one] at hpow
  exact lt_irrefl 1 hpow

private lemma hasDerivAt_sqrtOnePlusZ4 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt sqrtOnePlusZ4 (2 * z ^ 3 * (sqrtOnePlusZ4 z)⁻¹) z := by
  have hpoly : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 4) (4 * z ^ 3) z := by
    simpa using ((hasDerivAt_id z).pow 4).const_add (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 + w ^ 4)) (4 * z ^ 3 / (1 + z ^ 4)) z := by
    have hc := (Complex.hasDerivAt_log (one_add_pow_four_mem_slitPlane hz)).comp z hpoly
    exact hc.congr_deriv (by ring)
  have hexp : HasDerivAt sqrtOnePlusZ4
      (sqrtOnePlusZ4 z * ((1 / 2 : ℂ) * (4 * z ^ 3 / (1 + z ^ 4)))) z := by
    have hc := (Complex.hasDerivAt_exp ((1 / 2 : ℂ) * Complex.log (1 + z ^ 4))).comp z
      (hlog.const_mul (1 / 2 : ℂ))
    exact hc.congr_deriv (by dsimp [sqrtOnePlusZ4])
  convert hexp using 1
  rw [← sqrtOnePlusZ4_sq hz]
  field_simp [sqrtOnePlusZ4_ne_zero]
  ring

/-- Derivative `f'(z) = ((1 - z ^ 4) * √(1 + z ^ 4))⁻¹` of the Schwarz–Christoffel conformal
mapping of the unit disk onto a symmetric cross domain (Example 4.11, repaired). -/
noncomputable def crossDomainDeriv (z : ℂ) : ℂ :=
  ((1 - z ^ 4) * sqrtOnePlusZ4 z)⁻¹

/-- Definitional formula for `crossDomainDeriv`. -/
theorem crossDomainDeriv_def :
    crossDomainDeriv = fun z ↦ ((1 - z ^ 4) * sqrtOnePlusZ4 z)⁻¹ :=
  rfl

/-- Pointwise evaluation formula for `crossDomainDeriv`. -/
@[simp, grind =]
theorem crossDomainDeriv_apply (z : ℂ) :
    crossDomainDeriv z = ((1 - z ^ 4) * sqrtOnePlusZ4 z)⁻¹ :=
  rfl

/-- Existence of a locally univalent holomorphic function `f` on `Metric.ball (0 : ℂ) 1` whose
derivative equals `crossDomainDeriv`. -/
theorem exists_crossDomainMap :
    ∃ f : ℂ → ℂ, IsLocallyUnivalentOnDisc f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = crossDomainDeriv z := by
  have hdiff : DifferentiableOn ℂ crossDomainDeriv (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w ^ 4) z).mul
      (hasDerivAt_sqrtOnePlusZ4 hz).differentiableAt).inv
        (mul_ne_zero (one_sub_pow_ne_zero 4 hz) sqrtOnePlusZ4_ne_zero)).differentiableWithinAt
  obtain ⟨f, hf⟩ := hdiff.isExactOn_ball
  refine ⟨f, ⟨fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩,
    fun z hz ↦ (hf z hz).deriv⟩
  rw [(hf z hz).deriv, crossDomainDeriv_apply]
  exact inv_ne_zero (mul_ne_zero (one_sub_pow_ne_zero 4 hz) sqrtOnePlusZ4_ne_zero)

/-- **Example 4.11 (repaired pre-Schwarzian and pole formula)**: for any holomorphic function `f`
on `Metric.ball (0 : ℂ) 1` with `f'(z) = ((1 - z ^ 4) * √(1 + z ^ 4))⁻¹`, `f` is locally
univalent on `Metric.ball (0 : ℂ) 1`, its pre-Schwarzian is `(2 * z ^ 3 + 6 * z ^ 7) / (1 - z ^ 8)`,
and away from `z ^ 3 + 3 * z ^ 7 = 0` its BMA pole function is
`P_f(z) = (1 + z ^ 4 + 2 * z ^ 8) / (z ^ 3 + 3 * z ^ 7)`. -/
theorem example_4_11_cross_repaired {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = crossDomainDeriv z) :
    IsLocallyUnivalentOnDisc f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian f z = (2 * z ^ 3 + 6 * z ^ 7) / (1 - z ^ 8)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        iteratedDeriv 2 f z = 0 ↔ z ^ 3 + 3 * z ^ 7 = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ^ 3 + 3 * z ^ 7 ≠ 0 →
        bmaPole f z = (1 + z ^ 4 + 2 * z ^ 8) / (z ^ 3 + 3 * z ^ 7)) := by
  have hlu : IsLocallyUnivalentOnDisc f := ⟨hf_diff, fun z hz ↦ by
    rw [hf_deriv z hz, crossDomainDeriv_apply]
    exact inv_ne_zero (mul_ne_zero (one_sub_pow_ne_zero 4 hz) sqrtOnePlusZ4_ne_zero)⟩
  have hpre : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      preSchwarzian f z = (2 * z ^ 3 + 6 * z ^ 7) / (1 - z ^ 8) := by
    intro z hz
    have hev : deriv f =ᶠ[𝓝 z] crossDomainDeriv :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, isOpen_ball.mem_nhds hz, hf_deriv⟩
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 4) (-4 * z ^ 3) z := by
      simpa using ((hasDerivAt_id z).pow 4).const_sub (1 : ℂ)
    have hinv : HasDerivAt crossDomainDeriv _ z :=
      (h1.mul (hasDerivAt_sqrtOnePlusZ4 hz)).inv
        (mul_ne_zero (one_sub_pow_ne_zero 4 hz) sqrtOnePlusZ4_ne_zero)
    rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hinv.deriv,
      hf_deriv z hz, crossDomainDeriv_apply]
    dsimp only [Pi.mul_apply]
    field_simp [one_sub_pow_ne_zero 4 hz, sqrtOnePlusZ4_ne_zero, one_sub_pow_ne_zero 8 hz]
    rw [sqrtOnePlusZ4_sq hz]
    ring
  have h2_iff : ∀ z ∈ Metric.ball (0 : ℂ) 1,
       iteratedDeriv 2 f z = 0 ↔ z ^ 3 + 3 * z ^ 7 = 0 := by
    intro z hz
    have hpre_z := hpre z hz
    rw [preSchwarzian_apply, div_eq_iff (hlu.2 z hz)] at hpre_z
    rw [hpre_z, mul_eq_zero, or_iff_left (hlu.2 z hz), div_eq_zero_iff,
      or_iff_left (one_sub_pow_ne_zero 8 hz),
      show 2 * z ^ 3 + 6 * z ^ 7 = 2 * (z ^ 3 + 3 * z ^ 7) by ring, mul_eq_zero]
    simp
  have hpole : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ^ 3 + 3 * z ^ 7 ≠ 0 →
      bmaPole f z = (1 + z ^ 4 + 2 * z ^ 8) / (z ^ 3 + 3 * z ^ 7) := by
    intro z hz hz3
    rw [bmaPole_eq_add_two_div_preSchwarzian, hpre z hz,
      show 2 * z ^ 3 + 6 * z ^ 7 = 2 * (z ^ 3 + 3 * z ^ 7) by ring,
      div_div_eq_mul_div, mul_div_mul_left _ _ two_ne_zero, add_div' _ _ _ hz3]
    congr 1; ring
  exact ⟨hlu, hpre, h2_iff, hpole⟩

/-- **Example 4.11 (surjectivity onto `ℂ`)**: for every `w : ℂ`, there exists `z ∈ Metric.ball 0 1`
with `z ^ 3 + 3 * z ^ 7 ≠ 0` and `(1 + z ^ 4 + 2 * z ^ 8) / (z ^ 3 + 3 * z ^ 7) = w`. -/
theorem example_4_11_cross_surjective (w : ℂ) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1,
      z ^ 3 + 3 * z ^ 7 ≠ 0 ∧ (1 + z ^ 4 + 2 * z ^ 8) / (z ^ 3 + 3 * z ^ 7) = w := by
  let p : Polynomial ℂ :=
    Polynomial.C 2 * Polynomial.X ^ 8 - Polynomial.C (3 * w) * Polynomial.X ^ 7 +
      Polynomial.X ^ 4 - Polynomial.C w * Polynomial.X ^ 3 + 1
  have hdeg_le : p.natDegree ≤ 8 := by dsimp [p]; compute_degree!
  have hcoeff8 : p.coeff 8 = 2 := by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]; norm_num
  have hdeg : p.natDegree = 8 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (by rw [hcoeff8]; norm_num)
  have hlc : p.leadingCoeff = 2 := by rw [Polynomial.leadingCoeff, hdeg, hcoeff8]
  have hp_ne : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hlc]; norm_num)
  have hcoeff0 : p.coeff 0 = 1 := by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]; norm_num
  have hvieta := (IsAlgClosed.splits p).coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [hcoeff0, hdeg, hlc] at hvieta
  have hprod_eq : 2 * p.roots.prod = 1 := by linear_combination -hvieta
  have hnorm_prod : 2 * (p.roots.map norm).prod = 1 := by
    simpa [norm_mul, Multiset.norm_prod] using congrArg norm hprod_eq
  have hex_root : ∃ z₀ ∈ p.roots, ‖z₀‖ < 1 := by
    by_contra hall; push Not at hall
    have hge : 1 ≤ (p.roots.map norm).prod := Multiset.one_le_prod fun r hr ↦ by
      obtain ⟨z₀, hz₀, rfl⟩ := Multiset.mem_map.mp hr; exact hall z₀ hz₀
    linarith
  obtain ⟨z₀, hz₀_mem, hz₀_lt⟩ := hex_root
  have hpoly_val : 2 * z₀ ^ 8 - 3 * w * z₀ ^ 7 + z₀ ^ 4 - w * z₀ ^ 3 + 1 = 0 := by
    simpa [p] using (Polynomial.mem_roots hp_ne).mp hz₀_mem
  have hrel : 1 + z₀ ^ 4 + 2 * z₀ ^ 8 = w * (z₀ ^ 3 + 3 * z₀ ^ 7) := by
    linear_combination hpoly_val
  have hden_ne : z₀ ^ 3 + 3 * z₀ ^ 7 ≠ 0 := by
    intro h0
    have hnum0 : 1 + z₀ ^ 4 + 2 * z₀ ^ 8 = 0 := by rw [hrel, h0, mul_zero]
    rcases mul_eq_zero.mp (show z₀ ^ 3 * (1 + 3 * z₀ ^ 4) = 0 by linear_combination h0) with
      hz3 | h13
    · rw [eq_zero_of_pow_eq_zero hz3] at hnum0; norm_num at hnum0
    · have h3z4 : 3 * z₀ ^ 4 = -1 := eq_neg_of_add_eq_zero_right h13
      have h9 : 9 * (1 + z₀ ^ 4 + 2 * z₀ ^ 8) = 9 + 3 * (3 * z₀ ^ 4) + 2 * (3 * z₀ ^ 4) ^ 2 := by
        ring
      rw [hnum0, mul_zero, h3z4] at h9; norm_num at h9
  exact ⟨z₀, mem_ball_zero_iff.mpr hz₀_lt, hden_ne, by rw [hrel, mul_div_cancel_right₀ _ hden_ne]⟩

/-- **Example 4.11 (BMA pole image equals `ℂ`)**: for any cross-domain mapping `f` on
`Metric.ball (0 : ℂ) 1` with `deriv f = crossDomainDeriv`, `bmaPole f` maps
`Metric.ball (0 : ℂ) 1 \ {z | iteratedDeriv 2 f z = 0}` onto `ℂ`. -/
theorem example_4_11_cross_bmaPole_surjective {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = crossDomainDeriv z) (w : ℂ) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z ≠ 0 ∧ bmaPole f z = w := by
  obtain ⟨_, _, h2_iff, hpole⟩ := example_4_11_cross_repaired hf_diff hf_deriv
  obtain ⟨z, hz, hden, heq⟩ := example_4_11_cross_surjective w
  exact ⟨z, hz, by rwa [ne_eq, h2_iff z hz], (hpole z hz hden).trans heq⟩

/-- The derivative `((1 - z) ^ 4 * √(1 + z ^ 4))⁻¹` printed in Example 4.11 of the paper. -/
noncomputable def crossDomainTypoDeriv (z : ℂ) : ℂ :=
  ((1 - z) ^ 4 * sqrtOnePlusZ4 z)⁻¹

/-- **Erratum counterexample for Example 4.11**: the printed derivative
`f_typo'(z) = ((1 - z) ^ 4 * √(1 + z ^ 4))⁻¹` on `Metric.ball (0 : ℂ) 1` has
`(f_typo'' / f_typo')(z) = 4 / (1 - z) - 2 * z ^ 3 / (1 + z ^ 4)`, so `f_typo''(0) ≠ 0` and
`P_{f_typo}(0) = 1 / 2 ≠ ∞`, contradicting the claimed formula
`P_f(z) = (1 + z ^ 4 + 2 * z ^ 8) / (z ^ 3 + 3 * z ^ 7)`. -/
theorem example_4_11_typo_counterexample :
    ∃ f_typo : ℂ → ℂ, IsLocallyUnivalentOnDisc f_typo ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f_typo z = crossDomainTypoDeriv z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        preSchwarzian f_typo z = 4 / (1 - z) - 2 * z ^ 3 / (1 + z ^ 4)) ∧
      iteratedDeriv 2 f_typo 0 ≠ 0 ∧
      bmaPole f_typo 0 = 1 / 2 ∧
      bmaPoleSphere f_typo 0 = ((1 / 2 : ℂ) : OnePoint ℂ) ∧
      bmaPole f_typo 0 ≠ (1 + (0 : ℂ) ^ 4 + 2 * 0 ^ 8) / (0 ^ 3 + 3 * 0 ^ 7) ∧
      bmaPole f_typo (1 / 2) ≠
        (1 + (1 / 2 : ℂ) ^ 4 + 2 * (1 / 2) ^ 8) / ((1 / 2) ^ 3 + 3 * (1 / 2) ^ 7) := by
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun z hz ↦ by
    simpa using one_sub_pow_ne_zero 1 hz
  have hdiff : DifferentiableOn ℂ crossDomainTypoDeriv (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w) ^ 4) z).mul
      (hasDerivAt_sqrtOnePlusZ4 hz).differentiableAt).inv
        (mul_ne_zero (pow_ne_zero 4 (h1z_ne z hz))
          sqrtOnePlusZ4_ne_zero)).differentiableWithinAt
  obtain ⟨f, hf⟩ := hdiff.isExactOn_ball
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = crossDomainTypoDeriv z :=
    fun z hz ↦ (hf z hz).deriv
  have hlu : IsLocallyUnivalentOnDisc f :=
    ⟨fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ by
      rw [hderiv z hz, crossDomainTypoDeriv]
      exact inv_ne_zero (mul_ne_zero (pow_ne_zero 4 (h1z_ne z hz)) sqrtOnePlusZ4_ne_zero)⟩
  have hpre : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      preSchwarzian f z = 4 / (1 - z) - 2 * z ^ 3 / (1 + z ^ 4) := by
    intro z hz
    have hev : deriv f =ᶠ[𝓝 z] crossDomainTypoDeriv :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, isOpen_ball.mem_nhds hz, hderiv⟩
    have h1 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 4) (-4 * (1 - z) ^ 3) z := by
      have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      convert hsub.pow 4 using 1; ring
    have hinv : HasDerivAt crossDomainTypoDeriv _ z :=
      (h1.mul (hasDerivAt_sqrtOnePlusZ4 hz)).inv
        (mul_ne_zero (pow_ne_zero 4 (h1z_ne z hz)) sqrtOnePlusZ4_ne_zero)
    rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hinv.deriv,
      hderiv z hz, crossDomainTypoDeriv]
    dsimp only [Pi.mul_apply]
    have hsq := sqrtOnePlusZ4_sq hz
    have h1z4 : 1 + z ^ 4 ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 sqrtOnePlusZ4_ne_zero
    field_simp [h1z_ne z hz, sqrtOnePlusZ4_ne_zero, h1z4]
    rw [hsq]; ring
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hpre0 : preSchwarzian f 0 = 4 := by rw [hpre 0 h0_mem]; norm_num
  have h2_0 : iteratedDeriv 2 f 0 ≠ 0 := by
    have hp0 := hpre0
    rw [preSchwarzian_apply, div_eq_iff (hlu.2 0 h0_mem)] at hp0
    rw [hp0]; exact mul_ne_zero (by norm_num) (hlu.2 0 h0_mem)
  have hpole0 : bmaPole f 0 = 1 / 2 := by
    rw [bmaPole_eq_add_two_div_preSchwarzian, hpre0]; norm_num
  have hhalf_mem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have hpole_half : bmaPole f (1 / 2) = 25 / 33 := by
    rw [bmaPole_eq_add_two_div_preSchwarzian, hpre (1 / 2) hhalf_mem]; norm_num
  refine ⟨f, hlu, hderiv, hpre, h2_0, hpole0, ?_, ?_, ?_⟩
  · rw [bmaPoleSphere_of_iteratedDeriv_two_ne_zero h2_0, hpole0]
  · rw [hpole0]; norm_num
  · rw [hpole_half]; norm_num

end Example411

/-! ### Unconditional Theorem 4.12 and Theorem 4.14 on polygonal conformal mappings -/

section PolygonalTheorems

/-- **Theorem 4.12 (bounded polygonal Jordan domain)**:
Let `U` be a bounded polygonal Jordan domain with distinct vertices `v : Fin N → ℂ` and turning
exponents `e : Fin N → ℝ` (`e i ∈ (-1, 1)`), and let `f` be **any** conformal bijection of
`Metric.ball 0 1` onto `U`. Then there exist finite Blaschke products `B_k, B_m` with disjoint
unit-disc zero multisets `A_k, A_m` such that:
* `A_k.card + 1 = #{i | e i < 0}` (strictly convex vertices) and `A_m.card = #{i | 0 < e i}`
  (strictly concave vertices);
* `f` satisfies equation (16): `preSchwarzian f z = 2 * B_k z / (B_m z - z * B_k z)` on `ball 0 1`;
* `bmaPole f z = B_m z / B_k z` away from `{f'' = 0} = {B_k = 0}`;
* **(i)** for every `b : ℂ` with `1 < ‖b‖`, the multiplicity-weighted count of `P_f(z) = b` in
  `{z ∈ ball 0 1 | f''(z) ≠ 0}` equals `A_k.card`;
* **(ii)** for every `a : ℂ` with `‖a‖ < 1`, the multiplicity-weighted count of `P_f(z) = a` in
  `{z ∈ ball 0 1 | f''(z) ≠ 0}` equals `A_m.card`. -/
theorem theorem_4_12_boundedPolygon {N : ℕ} {U : Set ℂ}
    (hUJ : TauCeti.IsJordanDomain U) {v : Fin N → ℂ} (hv : Injective v)
    {e : Fin N → ℝ} (he : ∀ i, e i ∈ Ioo (-1 : ℝ) 1)
    (hside : ∀ y ∈ frontier U, (∀ i, y ≠ v i) → ∃ ρ > 0, ∃ q b : ℂ, b ≠ 0 ∧
      ∀ z ∈ Metric.ball y ρ, (z ∈ U ↔ 0 < ((z - q) / b).im))
    (hcorner : ∀ i, ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ Metric.ball (v i) ρ, z ≠ v i →
      (z ∈ U ↔ |((z - v i) / b).arg| < (e i + 1) * π / 2))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfbij : BijOn f (Metric.ball 0 1) U) :
    ∃ (u_k u_m : Circle) (A_k A_m : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A_k ∧
      Complex.IsUnitDiscBlaschkeZeros A_m ∧
      Disjoint A_k A_m ∧
      A_k.card + 1 = (Finset.univ.filter fun i : Fin N ↦ e i < 0).card ∧
      A_m.card = (Finset.univ.filter fun i : Fin N ↦ 0 < e i).card ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z ≠ 0 ∧
        preSchwarzian f z =
          2 * Complex.blaschkeProduct u_k A_k z /
            (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (iteratedDeriv 2 f z = 0 ↔ Complex.blaschkeProduct u_k A_k z = 0) ∧
        (iteratedDeriv 2 f z = 0 → bmaPoleSphere f z = OnePoint.infty) ∧
        (iteratedDeriv 2 f z ≠ 0 →
          bmaPole f z = Complex.blaschkeProduct u_m A_m z / Complex.blaschkeProduct u_k A_k z ∧
          bmaPoleSphere f z = ((bmaPole f z : ℂ) : OnePoint ℂ))) ∧
      (∀ b : ℂ, 1 < ‖b‖ →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
          analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - b) z) = A_k.card) ∧
      (∀ a : ℂ, ‖a‖ < 1 →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
          analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - a) z) = A_m.card) := by
  have hlu : IsLocallyUnivalentOnDisc f :=
    ⟨hfd, fun z hz ↦ TauCeti.deriv_ne_zero_of_injOn hfd isOpen_ball hfbij.injOn hz⟩
  obtain ⟨hsum, w, hw, hpre⟩ :=
    exists_polygonal_preSchwarzian_boundedPolygon hUJ hv he hside hcorner hfd hfbij
  exact interior_polygonal_bridge hlu hw hsum hpre

/-- **Theorem 4.12 (unbounded polygonal Jordan domain with a sector at infinity)**:
Unconditional Theorem 4.12 for any conformal bijection `f : ball 0 1 → U` onto an unbounded
polygonal Jordan domain `U` in `OnePoint ℂ` (`ĉ`) with finite corners `v : Fin N → ℂ` of angles
`(e i + 1) * π` and a sector of opening `β * π` (`0 < β < 2`, turning exponent `-β - 1 < -1`, hence
a convex corner on `ĉ`) at infinity. -/
theorem theorem_4_12_unboundedPolygon {N : ℕ} {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U)
    (hUJ : TauCeti.IsJordanCurve (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' frontier U)))
    {v : Fin N → ℂ} (hv : Injective v)
    {e : Fin N → ℝ} (he : ∀ i, e i ∈ Ioo (-1 : ℝ) 1)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2)
    (hside : ∀ y ∈ frontier U, (∀ i, y ≠ v i) → ∃ ρ > 0, ∃ q b : ℂ, b ≠ 0 ∧
      ∀ z ∈ Metric.ball y ρ, (z ∈ U ↔ 0 < ((z - q) / b).im))
    (hcorner : ∀ i, ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ Metric.ball (v i) ρ, z ≠ v i →
      (z ∈ U ↔ |((z - v i) / b).arg| < (e i + 1) * π / 2))
    (hinfty : ∃ ρ : ℝ, ∃ c b : ℂ, b ≠ 0 ∧ ∀ z : ℂ, ρ < ‖z - c‖ →
      (z ∈ U ↔ |((z - c) / b).arg| < β * π / 2))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfbij : BijOn f (Metric.ball 0 1) U) :
    ∃ (u_k u_m : Circle) (A_k A_m : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A_k ∧
      Complex.IsUnitDiscBlaschkeZeros A_m ∧
      Disjoint A_k A_m ∧
      A_k.card + 1 =
        (Finset.univ.filter fun o : Option (Fin N) ↦ Option.elim' (-β - 1) e o < 0).card ∧
      A_m.card =
        (Finset.univ.filter fun o : Option (Fin N) ↦ 0 < Option.elim' (-β - 1) e o).card ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z ≠ 0 ∧
        preSchwarzian f z =
          2 * Complex.blaschkeProduct u_k A_k z /
            (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (iteratedDeriv 2 f z = 0 ↔ Complex.blaschkeProduct u_k A_k z = 0) ∧
        (iteratedDeriv 2 f z = 0 → bmaPoleSphere f z = OnePoint.infty) ∧
        (iteratedDeriv 2 f z ≠ 0 →
          bmaPole f z = Complex.blaschkeProduct u_m A_m z / Complex.blaschkeProduct u_k A_k z ∧
          bmaPoleSphere f z = ((bmaPole f z : ℂ) : OnePoint ℂ))) ∧
      (∀ b : ℂ, 1 < ‖b‖ →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
          analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - b) z) = A_k.card) ∧
      (∀ a : ℂ, ‖a‖ < 1 →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
          analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - a) z) = A_m.card) := by
  have hlu : IsLocallyUnivalentOnDisc f :=
    ⟨hfd, fun z hz ↦ TauCeti.deriv_ne_zero_of_injOn hfd isOpen_ball hfbij.injOn hz⟩
  obtain ⟨hsum, w, hw, hpre⟩ := exists_polygonal_preSchwarzian_unboundedPolygon
    hUo hUc hUJ hv he hβ hside hcorner hinfty hfd hfbij
  exact interior_polygonal_bridge hlu hw hsum hpre

/-- **Theorem 4.12 (unbounded polygonal domain with finitely many polygonal ends)**:
Unconditional Theorem 4.12 for any conformal bijection `f : ball 0 1 → U` onto an unbounded simply
connected polygonal domain `U` in `ĉ` whose boundary consists of finitely many line segments, rays,
or lines and whose accesses to infinity are finitely many sector, half-strip, or half-strip-exterior
ends. -/
theorem theorem_4_12_polygonalEnds {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → ℝ) (he : ∀ i, e i ∈ Ioo (-1 : ℝ) 1) (e' : κ → ℝ)
    {U : Set ℂ} (hUo : IsOpen U) (hUs : IsSimplyConnected U) (hUb : ¬IsBounded U)
    {v : ι → ℂ} (hv : Injective v)
    (hside : ∀ w ∈ frontier U, (∀ i, w ≠ v i) → ∃ ρ > 0, ∃ p b : ℂ, b ≠ 0 ∧
      ∀ z ∈ Metric.ball w ρ, (z ∈ U ↔ 0 < ((z - p) / b).im))
    (hcorner : ∀ i, ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ Metric.ball (v i) ρ, z ≠ v i →
      (z ∈ U ↔ |((z - v i) / b).arg| < (e i + 1) * π / 2))
    {σ τ : Type*} [Finite σ] [Finite τ] {x y : σ → ℂ} {o d : τ → ℂ} (hd : ∀ k, d k ≠ 0)
    (hfr : frontier U =
      (⋃ i, segment ℝ (x i) (y i)) ∪ ⋃ k, (fun t : ℝ ↦ o k + (t : ℂ) * d k) '' Ici 0)
    {q : ℂ} (hq : q ∉ closure U)
    {E : κ → Set ℂ} {c b : κ → ℂ} {ρ : κ → ℝ} {R : ℝ} (hb : ∀ k, b k ≠ 0)
    (hE : ∀ k, (e' k ∈ Ioo (-3 : ℝ) (-1) ∧
        E k = {w : ℂ | ρ k < ‖w - c k‖ ∧ |((w - c k) / b k).arg| < (-e' k - 1) * π / 2}) ∨
      (e' k = -1 ∧
        E k = {w : ℂ | ρ k < ((w - c k) / b k).re ∧ ((w - c k) / b k).im ∈ Ioo 0 π}) ∨
      (e' k = -3 ∧ E k = {w : ℂ | ρ k < ‖w - c k‖ ∧
        (((w - c k) / b k).re < 0 ∨ ((w - c k) / b k).im ∉ Icc 0 π)}))
    (hEU : ∀ k, E k ⊆ U) (hUE : ∀ w ∈ U, R < ‖w‖ → ∃ k, w ∈ E k)
    (hEd : Pairwise (Disjoint on E))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfbij : BijOn f (Metric.ball 0 1) U) :
    ∃ (u_k u_m : Circle) (A_k A_m : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A_k ∧
      Complex.IsUnitDiscBlaschkeZeros A_m ∧
      Disjoint A_k A_m ∧
      A_k.card + 1 = (Finset.univ.filter fun s : ι ⊕ κ ↦ Sum.elim e e' s < 0).card ∧
      A_m.card = (Finset.univ.filter fun s : ι ⊕ κ ↦ 0 < Sum.elim e e' s).card ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z ≠ 0 ∧
        preSchwarzian f z =
          2 * Complex.blaschkeProduct u_k A_k z /
            (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (iteratedDeriv 2 f z = 0 ↔ Complex.blaschkeProduct u_k A_k z = 0) ∧
        (iteratedDeriv 2 f z = 0 → bmaPoleSphere f z = OnePoint.infty) ∧
        (iteratedDeriv 2 f z ≠ 0 →
          bmaPole f z = Complex.blaschkeProduct u_m A_m z / Complex.blaschkeProduct u_k A_k z ∧
          bmaPoleSphere f z = ((bmaPole f z : ℂ) : OnePoint ℂ))) ∧
      (∀ b₀ : ℂ, 1 < ‖b₀‖ →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
          analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - b₀) z) = A_k.card) ∧
      (∀ a₀ : ℂ, ‖a₀‖ < 1 →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
          analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - a₀) z) = A_m.card) := by
  have hlu : IsLocallyUnivalentOnDisc f :=
    ⟨hfd, fun z hz ↦ TauCeti.deriv_ne_zero_of_injOn hfd isOpen_ball hfbij.injOn hz⟩
  obtain ⟨hsum, w, hw, hpre⟩ := exists_polygonal_preSchwarzian_polygonalEnds
    e he e' hUo hUs hUb hv hside hcorner hd hfr hq hb hE hEU hUE hEd hfd hfbij
  exact interior_polygonal_bridge hlu hw hsum hpre

/-- **Remark 4.13 and Theorem 4.14 (exterior polygonal conformal mappings)**:
Let `U` be a bounded polygonal Jordan domain with distinct vertices `v : Fin N → ℂ` and interior
turning exponents `e : Fin N → ℝ` (`e i ∈ (-1, 1)`), and let `f` be **any** conformal bijection of
`Metric.ball 0 1 \ {0}` onto the exterior `(closure U)ᶜ` with normalization `f(0) = ∞`
(`Tendsto f (𝓝[≠] 0) (cobounded ℂ)`). Then there exist finite Blaschke products `B_k, B_m` with
disjoint unit-disc zero multisets `A_k, A_m` and `B_m 0 ≠ 0` such that:
* `A_k.card + 2 = #{i | e i < 0}` (strictly convex vertices of `U`) and `A_m.card = #{i | 0 < e i}`
  (strictly concave vertices of `U`);
* `f` satisfies Remark 4.13 / equation (17):
  `z * preSchwarzian f z = 2 * B_m z / (z ^ 2 * B_k z - B_m z)` on `ball 0 1 \ {0}`;
* the canonical meromorphic extension `bmaPoleExt f` (`bmaPoleExt f 0 = 0`, `Tendsto (bmaPole f)
  (𝓝[≠] 0) (𝓝 0)`) satisfies `bmaPoleExt f z = z ^ 3 * B_k z / B_m z` across `ball 0 1` away from
  its pole set `{z ∈ ball 0 1 | bmaPoleSphereExt f z = ∞} = {z ∈ ball 0 1 | B_m z = 0}`;
* **(i)** for every `b : ℂ` with `1 < ‖b‖`, the multiplicity-weighted count of
  `bmaPoleExt f z = b` across `{z ∈ ball 0 1 | bmaPoleSphereExt f z ≠ ∞}` equals `A_m.card`;
* **(ii)** for **every** `a : ℂ` with `‖a‖ < 1` (including `a = 0`, where `0` contributes order
  `3 + A_k.count 0`), the multiplicity-weighted count of `bmaPoleExt f z = a` across
  `{z ∈ ball 0 1 | bmaPoleSphereExt f z ≠ ∞}` equals `A_k.card + 3`. -/
theorem theorem_4_14_exteriorPolygon {N : ℕ} {U : Set ℂ}
    (hUJ : TauCeti.IsJordanDomain U) {v : Fin N → ℂ} (hv : Injective v)
    {e : Fin N → ℝ} (he : ∀ i, e i ∈ Ioo (-1 : ℝ) 1)
    (hside : ∀ y ∈ frontier U, (∀ i, y ≠ v i) → ∃ ρ > 0, ∃ q b : ℂ, b ≠ 0 ∧
      ∀ z ∈ Metric.ball y ρ, (z ∈ U ↔ 0 < ((z - q) / b).im))
    (hcorner : ∀ i, ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ Metric.ball (v i) ρ, z ≠ v i →
      (z ∈ U ↔ |((z - v i) / b).arg| < (e i + 1) * π / 2))
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (Metric.ball 0 1 \ {0}))
    (hfbij : BijOn f (Metric.ball 0 1 \ {0}) (closure U)ᶜ)
    (hfpole : Tendsto f (𝓝[≠] 0) (cobounded ℂ)) :
    ∃ (u_k u_m : Circle) (A_k A_m : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A_k ∧
      Complex.IsUnitDiscBlaschkeZeros A_m ∧
      Disjoint A_k A_m ∧
      Complex.blaschkeProduct u_m A_m 0 ≠ 0 ∧
      A_k.card + 2 = (Finset.univ.filter fun i : Fin N ↦ e i < 0).card ∧
      A_m.card = (Finset.univ.filter fun i : Fin N ↦ 0 < e i).card ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        z * preSchwarzian f z =
          2 * Complex.blaschkeProduct u_m A_m z /
            (z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z)) ∧
      Tendsto (bmaPole f) (𝓝[≠] 0) (𝓝 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (bmaPoleSphereExt f z = OnePoint.infty ↔ Complex.blaschkeProduct u_m A_m z = 0) ∧
        (bmaPoleSphereExt f z ≠ OnePoint.infty →
          bmaPoleExt f z =
            z ^ 3 * Complex.blaschkeProduct u_k A_k z / Complex.blaschkeProduct u_m A_m z ∧
          bmaPoleSphereExt f z = ((bmaPoleExt f z : ℂ) : OnePoint ℂ))) ∧
      (∀ b : ℂ, 1 < ‖b‖ →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | bmaPoleSphereExt f z ≠ OnePoint.infty},
          analyticOrderNatAt (fun ζ ↦ bmaPoleExt f ζ - b) z) = A_m.card) ∧
      (∀ a : ℂ, ‖a‖ < 1 →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | bmaPoleSphereExt f z ≠ OnePoint.infty},
          analyticOrderNatAt (fun ζ ↦ bmaPoleExt f ζ - a) z) = A_k.card + 3) := by
  obtain ⟨w₀, hw₀, hsum_ext, hres_ext, hpre_ext⟩ :=
    exists_exterior_polygonal_preSchwarzian hUJ hv he hside hcorner hfd hfbij hfpole
  obtain ⟨M, w', e', hw', he', hsum', hrec', hpf', _, hcard_neg, hcard_pos⟩ :=
    filter_nonzero_exponents w₀ hw₀ (fun i ↦ -e i)
  rw [hsum_ext] at hsum'
  rw [hres_ext] at hrec'
  obtain ⟨u_k, u_m, A_k, A_m, hAk, hAm, hdisj, hcardM, hBm0, hden_cl, hfac_cl, _, hsph⟩ :=
    exists_blaschkeQuotient_of_exterior_preSchwarzian_sum w' hw' e' he' hsum' hrec'
  obtain ⟨hvc_k, hvc_m⟩ := vertex_counts_of_exterior_blaschkeQuotient w' hw' e' he' hsum'
    hAk hAm hcardM hsph
  have hconv_eq : (Finset.univ.filter fun i : Fin N ↦ 0 < -e i) =
      (Finset.univ.filter fun i : Fin N ↦ e i < 0) := by
    ext i; simp
  have hconc_eq : (Finset.univ.filter fun i : Fin N ↦ -e i < 0) =
      (Finset.univ.filter fun i : Fin N ↦ 0 < e i) := by
    ext i; simp
  have hnot_w' : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ j : Fin M, z ≠ (w' j : ℂ) := fun z hz j heq ↦ by
    have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [heq, Circle.norm_coe] at hn; exact lt_irrefl 1 hn
  have hden_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z ≠ 0 :=
    fun z hz ↦ hden_cl z (ball_subset_closedBall hz) (hnot_w' z hz)
  have hfac_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      z * preSchwarzian f z =
        2 * Complex.blaschkeProduct u_m A_m z /
          (z ^ 2 * Complex.blaschkeProduct u_k A_k z - Complex.blaschkeProduct u_m A_m z) :=
    fun z ⟨hz, hz0⟩ ↦ by
      rw [hpre_ext z ⟨hz, hz0⟩, ← hpf' z]
      exact hfac_cl z (ball_subset_closedBall hz) hz0 (hnot_w' z hz)
  have hfu : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, deriv f z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hfd (isOpen_ball.sdiff isClosed_singleton) hfbij.injOn hz
  obtain ⟨hpt_ext, hlim0⟩ :=
    bmaPoleExt_of_exterior_blaschke hfu hAk hAm hBm0 hden_ball hfac_ball
  let B_k := Complex.blaschkeProduct u_k A_k
  let B_m := Complex.blaschkeProduct u_m A_m
  have hsphere_iff : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (bmaPoleSphereExt f z = OnePoint.infty ↔ B_m z = 0) ∧
      (bmaPoleSphereExt f z ≠ OnePoint.infty →
        bmaPoleExt f z = z ^ 3 * B_k z / B_m z ∧
        bmaPoleSphereExt f z = ((bmaPoleExt f z : ℂ) : OnePoint ℂ)) := fun z hz ↦ by
    have hp := hpt_ext z hz
    have hiff : bmaPoleSphereExt f z = OnePoint.infty ↔ B_m z = 0 :=
      ⟨fun hinf ↦ by
        by_contra hBm_ne
        have hcoe := (hp.2 hBm_ne).2
        rw [hinf] at hcoe
        exact OnePoint.infty_ne_coe _ hcoe,
       fun hBm0_z ↦ (hp.1 hBm0_z).2.2⟩
    exact ⟨hiff, fun hne ↦ hp.2 (mt hiff.mpr hne)⟩
  have hcount_eq : ∀ w : ℂ,
      (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | bmaPoleSphereExt f z ≠ OnePoint.infty},
        analyticOrderNatAt (fun ζ ↦ bmaPoleExt f ζ - w) z) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) 1,
        analyticOrderNatAt (fun ζ ↦ ζ ^ 3 * B_k ζ - w * B_m ζ) z := fun w ↦ by
    have han_k := Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hAk
    have han_m := Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hAm
    have han_num : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ ζ ^ 3 * B_k ζ) (Metric.closedBall 0 1) :=
      (by fun_prop : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ ζ ^ 3) (Metric.closedBall 0 1)).mul han_k
    refine finsum_analyticOrderNatAt_filter_eq (fun z hz hne ↦ ?_) (fun z hz hne ↦ ?_)
    · have hBm_z : B_m z ≠ 0 := mt (hsphere_iff z hz).1.mpr hne
      have hBm_ev : ∀ᶠ ζ in 𝓝 z, B_m ζ ≠ 0 :=
        (han_m z (ball_subset_closedBall hz)).continuousAt.eventually_ne hBm_z
      refine analyticOrderNatAt_quotient_sub (han_num z (ball_subset_closedBall hz))
        (han_m z (ball_subset_closedBall hz)) hBm_z ?_
      filter_upwards [isOpen_ball.mem_nhds hz, hBm_ev] with ζ hζb hBmζ
      exact ((hpt_ext ζ hζb).2 hBmζ).1
    · push Not at hne
      have hBm0_z : B_m z = 0 := (hsphere_iff z hz).1.mp hne
      have hz0 : z ≠ 0 := ((hpt_ext z hz).1 hBm0_z).1
      have hBk_ne : B_k z ≠ 0 := fun hBk0 ↦ Multiset.disjoint_left.mp hdisj
        ((Complex.blaschkeProduct_eq_zero_iff u_k hAk hz).mp hBk0)
        ((Complex.blaschkeProduct_eq_zero_iff u_m hAm hz).mp hBm0_z)
      have han_sub : AnalyticAt ℂ (fun ζ ↦ ζ ^ 3 * B_k ζ - w * B_m ζ) z :=
        (han_num z (ball_subset_closedBall hz)).sub
          (analyticAt_const.mul (han_m z (ball_subset_closedBall hz)))
      have hval_ne : (fun ζ ↦ ζ ^ 3 * B_k ζ - w * B_m ζ) z ≠ 0 := by
        dsimp
        rw [hBm0_z, mul_zero, sub_zero]
        exact mul_ne_zero (pow_ne_zero 3 hz0) hBk_ne
      rw [analyticOrderNatAt, han_sub.analyticOrderAt_eq_zero.mpr hval_ne, ENat.toNat_zero]
  refine ⟨u_k, u_m, A_k, A_m, hAk, hAm, hdisj, hBm0,
    (hvc_k.trans hcard_pos).trans (congrArg Finset.card hconv_eq),
    (hvc_m.trans hcard_neg).trans (congrArg Finset.card hconc_eq),
    hden_ball, hfac_ball, hlim0, hsphere_iff,
    fun b hb ↦ (hcount_eq b).trans (theorem_4_14_i u_k u_m hAk hAm hb),
    fun a ha ↦ (hcount_eq a).trans (theorem_4_14_ii u_k u_m hAk hAm ha)⟩

end PolygonalTheorems

end Papers.arxiv_2510_20065
