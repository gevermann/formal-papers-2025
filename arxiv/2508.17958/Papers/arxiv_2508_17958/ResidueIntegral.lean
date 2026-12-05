module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Passariello, "Stochastic Backscatter
   Model for Unstructured Solvers", arXiv:2508.17958 (v1), https://arxiv.org/abs/2508.17958.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.JordanLemma
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Winding
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Appendix: Contour Integration and Sine-Integral Evaluation

Formalization of the Appendix ("Application of the residue theorem") of
*Stochastic Backscatter Model for Unstructured Solvers* (`arXiv:2508.17958v1`), stated under
standard Lean axioms using `TauCeti.Contour` and Mathlib measure/calculus APIs.

## Main declarations

- `residue_cexp_div_one_add_sq`: residue of `z ↦ exp (i α z) / (1 + z²)` at `z = i` equals
  `exp (-α) / (2 i)`.
- `erratum_max_g_ne_inv_one_add_sq`, `erratum_max_g_witness_two`,
  `norm_one_add_sq_inv_le_sub_one`, `isGreatest_norm_one_add_sq_inv`,
  `isGreatest_norm_one_add_sq_inv_of_lt_one`, `erratum_sSup_g_ne_inv_one_add_sq`:
  counterexample disproof, sharp uniform upper bound, exact `IsGreatest` semicircle maxima, and
  `sSup` refutation for `(1 + z²)⁻¹`.
- `erratum_arc_integral_bound_false`, `norm_arc_integral_le`, `tendsto_arc_integral_zero`:
  counterexample disproof and sharp Jordan-lemma repair `π / (α (R² - 1))` for the semicircular
  arc integral, together with its limit `0` as `R → ∞`.
- `integral_cexp_div_one_add_sq`, `integral_cos_div_one_add_sq`,
  `integral_Ioi_cos_div_one_add_sq`:
  evaluation of `∫_{-∞}^∞ exp (i α u) / (1 + u²) du = π e^{-α}`, its cosine real part, and the
  half-line cosine integral `(π / 2) e^{-α}`.
- `tendsto_integral_mul_sin_div_one_add_sq`, `not_integrableOn_mul_sin_div_one_add_sq`:
  improper integral limit `∫_0^R u sin (α u) / (1 + u²) du → (π / 2) e^{-α}` as `R → ∞` and
  non-integrability of `u sin (α u) / (1 + u²)` on `(0, ∞)`.

## Source correspondence

Compiled source `template_Article.tex` (`arXiv:2508.17958v1`):

- Eq. (39) (`eq:int1`, line 263) & Eq. (45) (line 290): `integral_cexp_div_one_add_sq`.
- Eq. (41) (line 274): `erratum_max_g_ne_inv_one_add_sq`, `erratum_max_g_witness_two`,
  `norm_one_add_sq_inv_le_sub_one`, `isGreatest_norm_one_add_sq_inv`,
  `isGreatest_norm_one_add_sq_inv_of_lt_one`, `erratum_sSup_g_ne_inv_one_add_sq`.
- Eq. (42) (line 278): `erratum_arc_integral_bound_false`, `norm_arc_integral_le`.
- Eq. (43) (line 282): `tendsto_arc_integral_zero`.
- Eq. (44) (line 286): `residue_cexp_div_one_add_sq`.
- Eq. (46) (line 294): `integral_cos_div_one_add_sq`.
- Eq. (47) (line 298): `integral_Ioi_cos_div_one_add_sq`.
- Eq. (35) (`eq:residueint`, line 223) & Eq. (48) (line 302):
  `tendsto_integral_mul_sin_div_one_add_sq`, `not_integrableOn_mul_sin_div_one_add_sq`.

## Formalization notes

See `Papers/arxiv-2508.17958/README.md` (`## Formalization Notes`) for the Appendix Eq. (41)
(line 274) and Eq. (42) (line 278) upper-bound discrepancies, witnessed by
`erratum_max_g_ne_inv_one_add_sq`, `erratum_max_g_witness_two`, `erratum_sSup_g_ne_inv_one_add_sq`,
and `erratum_arc_integral_bound_false`, and repaired by `norm_one_add_sq_inv_le_sub_one` and
`norm_arc_integral_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17958

open Complex Filter MeasureTheory Real Set TauCeti.Contour Topology

/-! ### 1. Residue at `i` and Jordan-Bound Errata / Repairs -/

private lemma one_add_sq_eq_mul (z : ℂ) : 1 + z ^ 2 = (z - Complex.I) * (z + Complex.I) := by
  rw [show (1 : ℂ) = -Complex.I ^ 2 by rw [Complex.I_sq]; norm_num]
  ring

/-- The residue of `z ↦ exp (i α z) / (1 + z²)` at the simple pole `z = i` is
`exp (-α) / (2 i)`. -/
theorem residue_cexp_div_one_add_sq {α : ℝ} :
    TauCeti.Contour.residue
      (fun z : ℂ ↦ Complex.exp (Complex.I * (α : ℂ) * z) / (1 + z ^ 2)) Complex.I =
      Complex.exp (-α) / (2 * Complex.I) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (α : ℂ) * z) / (z + Complex.I)
  have hden : Complex.I + Complex.I ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hg : AnalyticAt ℂ g Complex.I :=
    ((analyticAt_const.mul analyticAt_id).cexp).div (analyticAt_id.add analyticAt_const) hden
  have hg_ne : g Complex.I ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) hden
  have hfg : (fun z : ℂ ↦ Complex.exp (Complex.I * (α : ℂ) * z) / (1 + z ^ 2)) =ᶠ[𝓝[≠] Complex.I]
      fun z ↦ (z - Complex.I) ^ (-1 : ℤ) • g z := by
    have hne : ∀ᶠ z in 𝓝[≠] Complex.I, z ≠ -Complex.I :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith)
    filter_upwards [self_mem_nhdsWithin, hne] with z hz1 hz2
    have hsub : z - Complex.I ≠ 0 := sub_ne_zero.mpr hz1
    have hadd : z + Complex.I ≠ 0 := fun h ↦ hz2 (eq_neg_of_add_eq_zero_left h)
    rw [smul_eq_mul, zpow_neg_one, one_add_sq_eq_mul]
    dsimp only [g]
    field_simp
  rw [TauCeti.Contour.residue_eq_of_order_lt_zero (n := -1) (by norm_num) hg hg_ne hfg]
  have hidx : (-1 - (-1 : ℤ)).toNat = 0 := by norm_num
  rw [hidx, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedDeriv_zero]
  dsimp only [g]
  have hexp : Complex.I * (α : ℂ) * Complex.I = -(α : ℂ) := by
    calc Complex.I * (α : ℂ) * Complex.I = (α : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -(α : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hexp, ← two_mul]

private lemma cexp_pi_div_two_mul_I :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- At `θ = π / 2` on the upper semicircle of radius `R > 0` (`R ≠ 1`), `‖(1 + z²)⁻¹‖` exceeds
`(1 + R²)⁻¹`. -/
theorem erratum_max_g_ne_inv_one_add_sq {R : ℝ} (hR0 : 0 < R) (hR1 : R ≠ 1) :
    ‖(1 + (R * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) ^ 2)⁻¹‖ > (1 + R ^ 2)⁻¹ := by
  rw [cexp_pi_div_two_mul_I]
  have hval : 1 + ((R : ℂ) * Complex.I) ^ 2 = ((1 - R ^ 2 : ℝ) : ℂ) := by
    calc 1 + ((R : ℂ) * Complex.I) ^ 2 = 1 + (R : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((1 - R ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [hval, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < |1 - R ^ 2| := by
    rw [abs_pos, sub_ne_zero]
    intro h
    rcases sq_eq_one_iff.mp h.symm with rfl | rfl
    · exact hR1 rfl
    · linarith
  have hlt : |1 - R ^ 2| < 1 + R ^ 2 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_pos_of_pos hR0]
  exact inv_strictAnti₀ hpos hlt

/-- Explicit numerical witness at `R = 2` for the modulus discrepancy on the semicircle:
`1 / 5 < 1 / 3`. -/
theorem erratum_max_g_witness_two :
    ‖(1 + ((2 : ℂ) * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) ^ 2)⁻¹‖ = (1 / 3 : ℝ) ∧
      ((1 + (2 : ℝ) ^ 2)⁻¹ : ℝ) = 1 / 5 ∧
      ((1 + (2 : ℝ) ^ 2)⁻¹ : ℝ) <
        ‖(1 + ((2 : ℂ) * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) ^ 2)⁻¹‖ := by
  have h1 : ‖(1 + ((2 : ℂ) * Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) ^ 2)⁻¹‖ =
      (1 / 3 : ℝ) := by
    rw [cexp_pi_div_two_mul_I]
    have hval : 1 + ((2 : ℂ) * Complex.I) ^ 2 = ((-3 : ℝ) : ℂ) := by
      calc 1 + ((2 : ℂ) * Complex.I) ^ 2 = 1 + 4 * Complex.I ^ 2 := by ring
        _ = ((-3 : ℝ) : ℂ) := by rw [Complex.I_sq]; norm_num
    rw [hval, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have h2 : ((1 + (2 : ℝ) ^ 2)⁻¹ : ℝ) = 1 / 5 := by norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Sharp uniform upper bound for `‖(1 + z²)⁻¹‖` on the semicircle of radius `R > 1`. -/
theorem norm_one_add_sq_inv_le_sub_one {R θ : ℝ} (hR : 1 < R) :
    ‖(1 + circleMap 0 R θ ^ 2)⁻¹‖ ≤ (R ^ 2 - 1)⁻¹ := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hden_pos : 0 < R ^ 2 - 1 := by nlinarith
  have hnorm_sq : ‖circleMap 0 R θ ^ 2‖ = R ^ 2 := by
    rw [norm_pow, norm_circleMap_zero, abs_of_pos hR0]
  have hlow : R ^ 2 - 1 ≤ ‖1 + circleMap 0 R θ ^ 2‖ := by
    have htri := norm_sub_norm_le (circleMap 0 R θ ^ 2) (-1 : ℂ)
    rw [hnorm_sq, norm_neg, norm_one] at htri
    simpa [sub_neg_eq_add, add_comm] using htri
  rw [norm_inv]
  exact inv_anti₀ hden_pos hlow

private lemma norm_one_add_circleMap_pi_div_two_inv (R : ℝ) :
    ‖(1 + circleMap 0 R (Real.pi / 2) ^ 2)⁻¹‖ = |1 - R ^ 2|⁻¹ := by
  have hcm : circleMap 0 R (Real.pi / 2) = (R : ℂ) * Complex.I := by
    simp only [circleMap, zero_add]
    rw [cexp_pi_div_two_mul_I]
  have hval : 1 + ((R : ℂ) * Complex.I) ^ 2 = ((1 - R ^ 2 : ℝ) : ℂ) := by
    calc 1 + ((R : ℂ) * Complex.I) ^ 2 = 1 + (R : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((1 - R ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [hcm, hval, norm_inv, Complex.norm_real, Real.norm_eq_abs]

/-- Exact maximum `(R² - 1)⁻¹` of `‖(1 + z²)⁻¹‖` on the upper semicircle of radius `R > 1`,
attained at `θ = π / 2`. -/
theorem isGreatest_norm_one_add_sq_inv {R : ℝ} (hR : 1 < R) :
    IsGreatest {r : ℝ | ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖(1 + circleMap 0 R θ ^ 2)⁻¹‖ = r}
      ((R ^ 2 - 1)⁻¹) := by
  refine ⟨⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩, ?_⟩
  · rw [norm_one_add_circleMap_pi_div_two_inv, abs_of_neg (by nlinarith)]
    congr 1
    ring
  · rintro r ⟨θ, _, rfl⟩
    exact norm_one_add_sq_inv_le_sub_one hR

/-- Exact maximum `(1 - R²)⁻¹` of `‖(1 + z²)⁻¹‖` on the upper semicircle of radius `0 < R < 1`,
attained at `θ = π / 2`. -/
theorem isGreatest_norm_one_add_sq_inv_of_lt_one {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    IsGreatest {r : ℝ | ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖(1 + circleMap 0 R θ ^ 2)⁻¹‖ = r}
      ((1 - R ^ 2)⁻¹) := by
  refine ⟨⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩, ?_⟩
  · rw [norm_one_add_circleMap_pi_div_two_inv, abs_of_pos (by nlinarith)]
  · rintro r ⟨θ, _, rfl⟩
    have hden_pos : 0 < 1 - R ^ 2 := by nlinarith
    have hnorm_sq : ‖circleMap 0 R θ ^ 2‖ = R ^ 2 := by
      rw [norm_pow, norm_circleMap_zero, abs_of_pos hR0]
    have hlow : 1 - R ^ 2 ≤ ‖1 + circleMap 0 R θ ^ 2‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-circleMap 0 R θ ^ 2)
      rw [norm_one, norm_neg, hnorm_sq, sub_neg_eq_add] at htri
      exact htri
    rw [norm_inv]
    exact inv_anti₀ hden_pos hlow

/-- For every `R > 0` with `R ≠ 1`, the exact semicircle supremum `M_R` of `‖(1 + z²)⁻¹‖` on
`θ ∈ [0, π]` differs from `(1 + R²)⁻¹` (refuting Appendix `Eq. (41)`). -/
theorem erratum_sSup_g_ne_inv_one_add_sq {R : ℝ} (hR0 : 0 < R) (hR1 : R ≠ 1) :
    sSup {r : ℝ | ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ‖(1 + circleMap 0 R θ ^ 2)⁻¹‖ = r} ≠
      (1 + R ^ 2)⁻¹ := by
  rcases lt_or_gt_of_ne hR1 with hlt | hgt
  · rw [(isGreatest_norm_one_add_sq_inv_of_lt_one hR0 hlt).csSup_eq, ne_eq, inv_inj]
    nlinarith [sq_pos_of_pos hR0]
  · rw [(isGreatest_norm_one_add_sq_inv hgt).csSup_eq, ne_eq, inv_inj]
    linarith

/-- Sharp Jordan-lemma upper bound `π / (α (R² - 1))` for the semicircular arc integral when
`α > 0` and `R > 1`. -/
theorem norm_arc_integral_le {α R : ℝ} (hα : 0 < α) (hR : 1 < R) :
    ‖∫ θ in (0 : ℝ)..Real.pi,
      (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) / (1 + circleMap 0 R θ ^ 2)) *
        deriv (circleMap 0 R) θ‖ ≤ Real.pi / (α * (R ^ 2 - 1)) := by
  have hJ := TauCeti.Contour.norm_integral_semicircle_exp_mul_le
    (f := fun z : ℂ ↦ (1 + z ^ 2)⁻¹) (a := α) (R := R) (M := (R ^ 2 - 1)⁻¹)
    hα (zero_le_one.trans hR.le) (fun θ _ ↦ norm_one_add_sq_inv_le_sub_one hR)
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
      (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) * deriv (circleMap 0 R) θ) •
        (1 + circleMap 0 R θ ^ 2)⁻¹) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) / (1 + circleMap 0 R θ ^ 2)) *
          deriv (circleMap 0 R) θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [smul_eq_mul, div_eq_mul_inv]; ring
  rw [hcongr] at hJ
  exact hJ.trans_eq (by field_simp)

/-- The semicircular arc integral vanishes in norm as `R → ∞` for `α > 0`. -/
theorem tendsto_arc_integral_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun R : ℝ ↦ ‖∫ θ in (0 : ℝ)..Real.pi,
      (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) / (1 + circleMap 0 R θ ^ 2)) *
        deriv (circleMap 0 R) θ‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ ↦ Real.pi / (α * (R ^ 2 - 1))) atTop (𝓝 0) := by
    have hden : Tendsto (fun R : ℝ ↦ α * (R ^ 2 - 1)) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds).const_mul_atTop hα
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul Real.pi
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  exact norm_arc_integral_le hα hR

/-! ### 2. Half-Disc Residue Identity, Counterexample to the Unscaled Bound, and `C(α)` -/

private lemma integral_realSegment_add_arc_eq (α : ℝ) {R : ℝ} (hR : 1 < R) :
    (∫ u in (-R)..R, Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (1 + (u : ℂ) ^ 2)) +
      (∫ θ in (0 : ℝ)..Real.pi,
        (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) / (1 + circleMap 0 R θ ^ 2)) *
          deriv (circleMap 0 R) θ) =
      ((Real.pi * Real.exp (-α) : ℝ) : ℂ) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (α : ℂ) * z) / (1 + z ^ 2)
  let Ω : Set ℂ := {z : ℂ | -1 < z.im}
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hstar : StarConvex ℝ (0 : ℂ) Ω := by
    intro z hz a b ha hb hab
    change -1 < (a • (0 : ℂ) + b • z).im
    rw [smul_zero, zero_add, Complex.smul_im]
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp
    · have hb1 : b ≤ 1 := by linarith
      have hzim : -1 < z.im := hz
      rw [smul_eq_mul]
      nlinarith
  have hopen : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hf : DifferentiableOn ℂ f (Ω \ (↑({Complex.I} : Finset ℂ) : Set ℂ)) := by
    intro z hz
    have him : -1 < z.im := hz.1
    have hneI : z ≠ Complex.I := by simpa using hz.2
    have hneNegI : z ≠ -Complex.I := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hden : 1 + z ^ 2 ≠ 0 := by
      rw [one_add_sq_eq_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hneI) fun h ↦ hneNegI (eq_neg_of_add_eq_zero_left h)
    have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.I * (α : ℂ) * w)) z :=
      (Complex.differentiable_exp.comp (by fun_prop)).differentiableAt
    have hden_diff : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w ^ 2) z := by fun_prop
    exact (hnum.div hden_diff hden).differentiableWithinAt
  have hmero : ∀ s ∈ ({Complex.I} : Finset ℂ), s ∈ Ω → MeromorphicAt f s := by
    intro s _ _
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * (α : ℂ) * z)) s :=
      (analyticAt_const.mul analyticAt_id).cexp
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ 1 + z ^ 2) s := by fun_prop
    exact h1.meromorphicAt.div h2.meromorphicAt
  have hγ := (isPwC1ImmersionOn_halfDiscBoundary hR0).isPiecewiseC1On
  have hγΩ : ∀ t ∈ uIcc (-R) (R + Real.pi), halfDiscBoundary R t ∈ Ω := by
    intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
    change -1 < (halfDiscBoundary R t).im
    linarith [im_halfDiscBoundary_nonneg hR0.le ht.2]
  have hclosed : halfDiscBoundary R (-R) = halfDiscBoundary R (R + Real.pi) :=
    (halfDiscBoundary_left hR0.le).trans (halfDiscBoundary_right R).symm
  have hoff : ∀ t ∈ uIcc (-R) (R + Real.pi),
      halfDiscBoundary R t ∉ (↑({Complex.I} : Finset ℂ) : Set ℂ) := fun t _ ht ↦
    halfDiscBoundary_ne_of_im_pos_of_norm_lt (s := Complex.I)
      (by simp) (by simpa using hR) t (by simpa using ht)
  have hresThm := classicalResidueTheorem_starConvex hstar hopen hf hmero hγ hγΩ hclosed hoff
  have hwind : windingNumber (halfDiscBoundary R) (-R) (R + Real.pi) Complex.I = 1 :=
    windingNumber_halfDiscBoundary_eq_one (by simp) (by simpa using hR)
  rw [Finset.sum_singleton, hwind, one_mul, residue_cexp_div_one_add_sq] at hresThm
  have hrhs : 2 * (Real.pi : ℂ) * Complex.I * (Complex.exp (-α) / (2 * Complex.I)) =
      ((Real.pi * Real.exp (-α) : ℝ) : ℂ) := by
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    push_cast
    field_simp [h2I]
  rw [hrhs] at hresThm
  have hsub1 : uIcc (-R) R ⊆ uIcc (-R) (R + Real.pi) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith [Real.pi_pos])]
    exact Icc_subset_Icc le_rfl (by linarith [Real.pi_pos])
  have hsub2 : uIcc R (R + Real.pi) ⊆ uIcc (-R) (R + Real.pi) := by
    rw [uIcc_of_le (by linarith [Real.pi_pos]), uIcc_of_le (by linarith [Real.pi_pos])]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hcont : ContinuousOn (fun t ↦ f (halfDiscBoundary R t)) (uIcc (-R) (R + Real.pi)) :=
    hf.continuousOn.comp (continuous_halfDiscBoundary R).continuousOn fun t ht ↦
      ⟨hγΩ t ht, hoff t ht⟩
  have hint_full : IntervalIntegrable
      (fun t ↦ f (halfDiscBoundary R t) * deriv (halfDiscBoundary R) t)
      volume (-R) (R + Real.pi) :=
    hγ.intervalIntegrable_deriv.continuousOn_mul hcont
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_full.mono_set hsub1) (hint_full.mono_set hsub2)
  have hlhs_congr : (∫ t in (-R)..(R + Real.pi), deriv (halfDiscBoundary R) t •
      f (halfDiscBoundary R t)) =
      (∫ t in (-R)..(R + Real.pi), f (halfDiscBoundary R t) * deriv (halfDiscBoundary R) t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul, mul_comm]
  have hdiam : (∫ t in (-R)..R, f (halfDiscBoundary R t) * deriv (halfDiscBoundary R) t) =
      ∫ u in (-R)..R, f (u : ℂ) := by
    have hofReal : ∀ t : ℝ, deriv (fun s : ℝ ↦ (s : ℂ)) t = 1 := fun t ↦ by
      simpa using ((hasDerivAt_id t).ofReal_comp).deriv
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton R)] with t ht htu
    rw [uIoc_of_le (by linarith)] at htu
    have htlt : t < R := lt_of_le_of_ne htu.2 (by simpa using ht)
    rw [halfDiscBoundary_of_le htu.2, deriv_halfDiscBoundary_of_lt_radius htlt, hofReal, mul_one]
  rw [hlhs_congr, ← hsplit, hdiam, integral_halfDiscBoundary_arc] at hresThm
  exact hresThm

private lemma integral_inv_one_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in a..b, (1 + u ^ 2)⁻¹ ≤ (b - a) * (1 + a ^ 2)⁻¹ := by
  have hmono : ∀ u ∈ Icc a b, (1 + u ^ 2)⁻¹ ≤ (1 + a ^ 2)⁻¹ := fun u hu ↦
    inv_anti₀ (by positivity) (by linarith [sq_le_sq' (by linarith [hu.1]) hu.1])
  calc ∫ u in a..b, (1 + u ^ 2)⁻¹
      ≤ ∫ _ in a..b, (1 + a ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hab intervalIntegral.intervalIntegrable_inv_one_add_sq
          intervalIntegrable_const hmono
    _ = (b - a) * (1 + a ^ 2)⁻¹ := by simp [intervalIntegral.integral_const, smul_eq_mul]

private lemma norm_cexp_div_one_add_sq (α u : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (1 + (u : ℂ) ^ 2)‖ = (1 + u ^ 2)⁻¹ := by
  have hexp_re : (Complex.I * (α : ℂ) * (u : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  have hden : 1 + (u : ℂ) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, Complex.norm_exp, hexp_re, Real.exp_zero, hden, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + u ^ 2), one_div]

private lemma integrable_cexp_div_one_add_sq (α : ℝ) :
    Integrable (fun u : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (1 + (u : ℂ) ^ 2))
      volume := by
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (1 + (u : ℂ) ^ 2)) := by
    refine Continuous.div (Complex.continuous_exp.comp (by fun_prop)) (by fun_prop) fun u ↦ ?_
    have hden : 1 + (u : ℂ) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hden, Complex.ofReal_ne_zero]
    positivity
  exact integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ (norm_cexp_div_one_add_sq α u).le)

/-- Explicit counterexample at `α = 1 / 100`, `R = 2` refuting the unscaled Jordan bound
`(1 + R²)⁻¹` for the semicircular arc integral. -/
theorem erratum_arc_integral_bound_false :
    ∃ α R : ℝ, 0 < α ∧ 1 < R ∧
      (1 + R ^ 2)⁻¹ < ‖∫ θ in (0 : ℝ)..Real.pi,
        (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) /
          (1 + circleMap 0 R θ ^ 2)) * deriv (circleMap 0 R) θ‖ := by
  refine ⟨1 / 100, 2, by norm_num, by norm_num, ?_⟩
  let α : ℝ := 1 / 100
  let seg := ∫ u in (-2 : ℝ)..2,
    Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (1 + (u : ℂ) ^ 2)
  let arc := ∫ θ in (0 : ℝ)..Real.pi,
    (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 2 θ) /
      (1 + circleMap 0 2 θ ^ 2)) * deriv (circleMap 0 2) θ
  have harc_eq : arc = ((Real.pi * Real.exp (-α) : ℝ) : ℂ) - seg :=
    eq_sub_of_add_eq' (integral_realSegment_add_arc_eq α (R := 2) (by norm_num))
  have hseg_bound : ‖seg‖ ≤ 339 / 130 := by
    have hseg_int : ‖seg‖ ≤ ∫ u in (-2 : ℝ)..2, (1 + u ^ 2)⁻¹ :=
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun u _ ↦ (norm_cexp_div_one_add_sq α u).le)
        intervalIntegral.intervalIntegrable_inv_one_add_sq
    have heven_half : (∫ u in (-2 : ℝ)..0, (1 + u ^ 2)⁻¹) =
        ∫ u in (0 : ℝ)..2, (1 + u ^ 2)⁻¹ := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2)
        (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
      simp only [neg_sq, neg_zero] at h
      exact h.symm
    have hsym : (∫ u in (-2 : ℝ)..2, (1 + u ^ 2)⁻¹) = 2 * ∫ u in (0 : ℝ)..2, (1 + u ^ 2)⁻¹ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := -2) (b := 0))
        (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 0) (b := 2))
      rw [← hsplit, heven_half]; ring
    have h012 : (∫ u in (0 : ℝ)..2, (1 + u ^ 2)⁻¹) =
        (∫ u in (0 : ℝ)..(1 / 2 : ℝ), (1 + u ^ 2)⁻¹) +
          (∫ u in (1 / 2 : ℝ)..1, (1 + u ^ 2)⁻¹) +
          (∫ u in (1 : ℝ)..(3 / 2 : ℝ), (1 + u ^ 2)⁻¹) +
          (∫ u in (3 / 2 : ℝ)..2, (1 + u ^ 2)⁻¹) := by
      have s1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 0) (b := 1 / 2))
        (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 1 / 2) (b := 1))
      have s2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 1) (b := 3 / 2))
        (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 3 / 2) (b := 2))
      have s3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 0) (b := 1))
        (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 1) (b := 2))
      linarith
    have b1 := integral_inv_one_add_sq_le (a := 0) (b := 1 / 2) (by norm_num) (by norm_num)
    have b2 := integral_inv_one_add_sq_le (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    have b3 := integral_inv_one_add_sq_le (a := 1) (b := 3 / 2) (by norm_num) (by norm_num)
    have b4 := integral_inv_one_add_sq_le (a := 3 / 2) (b := 2) (by norm_num) (by norm_num)
    nlinarith
  have hexp : (99 / 100 : ℝ) ≤ Real.exp (-α) := by
    have h := Real.add_one_le_exp (-α)
    dsimp only [α] at h ⊢; linarith
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have htarget_low : ‖((Real.pi * Real.exp (-α) : ℝ) : ℂ)‖ = Real.pi * Real.exp (-α) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le)]
  have htri : ‖((Real.pi * Real.exp (-α) : ℝ) : ℂ)‖ - ‖seg‖ ≤ ‖arc‖ := by
    rw [harc_eq]; exact norm_sub_norm_le _ _
  rw [htarget_low] at htri
  have hprod : (3.14 : ℝ) * (99 / 100) < Real.pi * Real.exp (-α) := by nlinarith
  linarith

/-- Evaluation of `∫_{-∞}^∞ exp (i α u) / (1 + u²) du = π e^{-α}` for `α > 0`. -/
theorem integral_cexp_div_one_add_sq {α : ℝ} (hα : 0 < α) :
    ∫ u : ℝ, Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (1 + (u : ℂ) ^ 2) =
      ((Real.pi * Real.exp (-α) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (1 + (u : ℂ) ^ 2)
  have hseg : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, f u) atTop (𝓝 (∫ u : ℝ, f u)) :=
    intervalIntegral_tendsto_integral (integrable_cexp_div_one_add_sq α)
      tendsto_neg_atTop_atBot tendsto_id
  have harc : Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
      (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) / (1 + circleMap 0 R θ ^ 2)) *
        deriv (circleMap 0 R) θ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_arc_integral_zero hα)
  have hsum : Tendsto (fun R : ℝ ↦ (∫ u in (-R)..R, f u) +
      ∫ θ in (0 : ℝ)..Real.pi,
        (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) / (1 + circleMap 0 R θ ^ 2)) *
          deriv (circleMap 0 R) θ) atTop (𝓝 (∫ u : ℝ, f u)) := by
    simpa using hseg.add harc
  have hconst : Tendsto (fun R : ℝ ↦ (∫ u in (-R)..R, f u) +
      ∫ θ in (0 : ℝ)..Real.pi,
        (Complex.exp (Complex.I * (α : ℂ) * circleMap 0 R θ) / (1 + circleMap 0 R θ ^ 2)) *
          deriv (circleMap 0 R) θ) atTop (𝓝 ((Real.pi * Real.exp (-α) : ℝ) : ℂ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
      exact (integral_realSegment_add_arc_eq α hR).symm)
  exact tendsto_nhds_unique hsum hconst

/-! ### 3. Real Cosine Integrals -/

private lemma integrable_cos_div_one_add_sq (α : ℝ) :
    Integrable (fun u : ℝ ↦ Real.cos (α * u) / (1 + u ^ 2)) volume := by
  have hcont : Continuous (fun u : ℝ ↦ Real.cos (α * u) / (1 + u ^ 2)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div (by fun_prop)
      fun u ↦ ne_of_gt (by positivity : 0 < 1 + u ^ 2)
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + u ^ 2)]
  calc |Real.cos (α * u)| / (1 + u ^ 2) ≤ 1 / (1 + u ^ 2) := by
        gcongr; exact Real.abs_cos_le_one _
    _ = (1 + u ^ 2)⁻¹ := one_div _

/-- Full-line cosine integral `∫_{-∞}^∞ cos (α u) / (1 + u²) du = π e^{-α}` for `α > 0`. -/
theorem integral_cos_div_one_add_sq {α : ℝ} (hα : 0 < α) :
    ∫ u : ℝ, Real.cos (α * u) / (1 + u ^ 2) = Real.pi * Real.exp (-α) := by
  let f : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (1 + (u : ℂ) ^ 2)
  have hre : (fun u : ℝ ↦ (f u).re) = fun u : ℝ ↦ Real.cos (α * u) / (1 + u ^ 2) := by
    ext u
    have hexp : Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) =
        ((Real.cos (α * u) : ℝ) : ℂ) + ((Real.sin (α * u) : ℝ) : ℂ) * Complex.I := by
      rw [show Complex.I * (α : ℂ) * (u : ℂ) = ((α * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hden : 1 + (u : ℂ) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h1 : (((Real.cos (α * u) : ℝ) : ℂ) + ((Real.sin (α * u) : ℝ) : ℂ) * Complex.I) *
        (((1 + u ^ 2)⁻¹ : ℝ) : ℂ) =
        ((Real.cos (α * u) / (1 + u ^ 2) : ℝ) : ℂ) +
          ((Real.sin (α * u) / (1 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [f]
    rw [hexp, hden, div_eq_mul_inv, ← Complex.ofReal_inv, h1]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hir : (∫ u : ℝ, f u).re = ∫ u : ℝ, (f u).re :=
    (integral_re (integrable_cexp_div_one_add_sq α)).symm
  have hval := congrArg Complex.re (integral_cexp_div_one_add_sq hα)
  change (∫ u : ℝ, f u).re = (((Real.pi * Real.exp (-α) : ℝ) : ℂ)).re at hval
  rw [hir, hre, Complex.ofReal_re] at hval
  exact hval

/-- Half-line cosine integral `∫_0^∞ cos (α u) / (1 + u²) du = (π / 2) e^{-α}` for `α > 0`. -/
theorem integral_Ioi_cos_div_one_add_sq {α : ℝ} (hα : 0 < α) :
    ∫ u in Set.Ioi (0 : ℝ), Real.cos (α * u) / (1 + u ^ 2) = Real.pi / 2 * Real.exp (-α) := by
  let g : ℝ → ℝ := fun u ↦ Real.cos (α * u) / (1 + u ^ 2)
  have hg_int : Integrable g volume := integrable_cos_div_one_add_sq α
  have heven : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    dsimp only [g]; rw [mul_neg, Real.cos_neg, neg_sq]
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
  have hsym : (∫ u in Set.Iio (0 : ℝ), g u) = ∫ u in Set.Ioi (0 : ℝ), g u := by
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioi 0)
    rw [hpre] at h1
    simpa only [heven] using h1
  have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) =ᵐ[volume] (Set.univ : Set ℝ) := by
    refine ae_eq_set.mpr ⟨by simp, ?_⟩
    rw [show (Set.univ : Set ℝ) \ (Set.Iio 0 ∪ Set.Ioi 0) = {0} by ext x; simp [le_antisymm_iff]]
    exact Real.volume_singleton
  have hsplit : (∫ u : ℝ, g u) = (∫ u in Set.Iio (0 : ℝ), g u) + ∫ u in Set.Ioi (0 : ℝ), g u := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hae, setIntegral_union
      Set.Ioi_disjoint_Iio_same.symm measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
  have hfull := integral_cos_div_one_add_sq hα
  change (∫ u : ℝ, g u) = Real.pi * Real.exp (-α) at hfull
  change (∫ u in Set.Ioi (0 : ℝ), g u) = Real.pi / 2 * Real.exp (-α)
  linarith

/-! ### 4. Sine-Integral Limit via Parameter Differentiation and Non-Integrability -/

private lemma continuousOn_integral_sin_param {R a b : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..R, u * Real.sin (τ * u) / (1 + u ^ 2)) (Icc a b) :=
  intervalIntegral.continuousOn_integral_upper_of_continuousOn
    (F := fun u τ ↦ u * Real.sin (τ * u) / (1 + u ^ 2)) (A := 0) (B := R) (a := 0)
    (s := fun _ ↦ R)
    (((continuous_fst.mul (Real.continuous_sin.comp (continuous_snd.mul continuous_fst))).div
      (by fun_prop) fun p ↦ ne_of_gt (by positivity : 0 < 1 + p.1 ^ 2)).continuousOn)
    ⟨le_rfl, hR⟩ continuousOn_const fun _ _ ↦ ⟨hR, le_rfl⟩

private lemma hasDerivAt_integral_cos_finite {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.cos (τ * u) / (1 + u ^ 2))
      (-∫ u in (0 : ℝ)..R, u * Real.sin (t * u) / (1 + u ^ 2)) t := by
  let F : ℝ → ℝ → ℝ := fun u τ ↦ Real.cos (τ * u) / (1 + u ^ 2)
  let Ft : ℝ → ℝ → ℝ := fun u τ ↦ -(u * Real.sin (τ * u) / (1 + u ^ 2))
  have hF : ContinuousOn (Function.uncurry F) (Icc 0 R ×ˢ Icc (t - 1) (t + 1)) :=
    ((Real.continuous_cos.comp (continuous_snd.mul continuous_fst)).div (by fun_prop)
      fun p ↦ ne_of_gt (by positivity : 0 < 1 + p.1 ^ 2)).continuousOn
  have hFt : ContinuousOn (Function.uncurry Ft) (Icc 0 R ×ˢ Icc (t - 1) (t + 1)) :=
    (((continuous_fst.mul (Real.continuous_sin.comp (continuous_snd.mul continuous_fst))).div
      (by fun_prop) fun p ↦ ne_of_gt (by positivity : 0 < 1 + p.1 ^ 2)).neg).continuousOn
  have hderiv : ∀ u ∈ Icc 0 R, ∀ τ ∈ Icc (t - 1) (t + 1),
      HasDerivAt (fun s ↦ F u s) (Ft u τ) τ := fun u _ τ _ ↦ by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * u)) (-Real.sin (τ * u) * u) τ := by
      simpa using ((hasDerivAt_id' τ).mul_const u).cos
    exact (hcos.div_const (1 + u ^ 2)).congr_deriv (by dsimp only [Ft]; ring)
  have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
    (A := 0) (B := R) (δ := 1) (a := 0) (t₀ := t) (s := fun _ ↦ R) (s' := 0)
    one_pos hF hFt hderiv ⟨le_rfl, hR⟩ (Eventually.of_forall fun _ ↦ ⟨hR, le_rfl⟩)
    (hasDerivAt_const t R)
  refine hleib.congr_deriv ?_
  simp only [mul_zero, zero_add, Ft]
  rw [intervalIntegral.integral_neg]

private lemma ibp_mul_sin_div_one_add_sq {τ R : ℝ} (hτ : 0 < τ) :
    (∫ u in (0 : ℝ)..R, u * Real.sin (τ * u) / (1 + u ^ 2)) =
      -(R / (1 + R ^ 2)) * (Real.cos (τ * R) / τ) +
        ∫ u in (0 : ℝ)..R, ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ) := by
  let w : ℝ → ℝ := fun u ↦ u / (1 + u ^ 2)
  let w' : ℝ → ℝ := fun u ↦ (1 - u ^ 2) / (1 + u ^ 2) ^ 2
  let v : ℝ → ℝ := fun u ↦ -Real.cos (τ * u) / τ
  let v' : ℝ → ℝ := fun u ↦ Real.sin (τ * u)
  have hw : ∀ u ∈ uIcc 0 R, HasDerivAt w (w' u) u := fun u _ ↦ by
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_id' u).pow 2).const_add 1
    exact ((hasDerivAt_id' u).div hden (by positivity : 1 + u ^ 2 ≠ 0)).congr_deriv (by
      dsimp only [w']; ring)
  have hv : ∀ u ∈ uIcc 0 R, HasDerivAt v (v' u) u := fun u _ ↦ by
    have hcos : HasDerivAt (fun x : ℝ ↦ -Real.cos (τ * x)) (-(-Real.sin (τ * u) * τ)) u := by
      simpa using (((hasDerivAt_id' u).const_mul τ).cos).fun_neg
    exact (hcos.div_const τ).congr_deriv (by dsimp only [v']; field_simp [hτ.ne'])
  have hw' : IntervalIntegrable w' volume 0 R :=
    (Continuous.div (by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2)
      (by fun_prop : Continuous fun u : ℝ ↦ (1 + u ^ 2) ^ 2)
      fun u ↦ ne_of_gt (by positivity : 0 < (1 + u ^ 2) ^ 2)).intervalIntegrable 0 R
  have hv' : IntervalIntegrable v' volume 0 R :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 R
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hv hw' hv'
  have hlhs : (∫ u in (0 : ℝ)..R, w u * v' u) =
      ∫ u in (0 : ℝ)..R, u * Real.sin (τ * u) / (1 + u ^ 2) :=
    intervalIntegral.integral_congr fun u _ ↦ by dsimp only [w, v']; ring
  have hrhs : (∫ u in (0 : ℝ)..R, w' u * v u) =
      -(∫ u in (0 : ℝ)..R, ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [w', v]; ring
  rw [hlhs, hrhs] at hibp
  have hw0 : w 0 = 0 := by simp [w]
  rw [hw0, zero_mul, sub_zero, sub_neg_eq_add] at hibp
  rw [hibp]
  dsimp only [w, v]
  ring

private lemma abs_ibp_kernel_le {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    |((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ)| ≤ τ⁻¹ * (1 + u ^ 2)⁻¹ := by
  have hnum : |1 - u ^ 2| ≤ 1 + u ^ 2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg u]
  have h1 : |1 - u ^ 2| / (1 + u ^ 2) ^ 2 ≤ (1 + u ^ 2)⁻¹ :=
    calc |1 - u ^ 2| / (1 + u ^ 2) ^ 2 ≤ (1 + u ^ 2) / (1 + u ^ 2) ^ 2 := by gcongr
      _ = (1 + u ^ 2)⁻¹ := by
          have hpos : 0 < 1 + u ^ 2 := by positivity
          rw [pow_two (1 + u ^ 2), div_mul_cancel_left₀ hpos.ne']
  simp only [abs_mul, abs_div, abs_of_pos hτ, abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 2)]
  calc |1 - u ^ 2| / (1 + u ^ 2) ^ 2 * (|Real.cos (τ * u)| / τ)
      ≤ (1 + u ^ 2)⁻¹ * (1 / τ) :=
        mul_le_mul h1 (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hτ.le)
          (by positivity) (by positivity)
    _ = τ⁻¹ * (1 + u ^ 2)⁻¹ := by ring

private lemma continuous_ibp_kernel (τ : ℝ) :
    Continuous (fun u : ℝ ↦ ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ)) :=
  (Continuous.div (by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2)
    (by fun_prop : Continuous fun u : ℝ ↦ (1 + u ^ 2) ^ 2)
    fun u ↦ ne_of_gt (by positivity : 0 < (1 + u ^ 2) ^ 2)).mul
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const τ)

private lemma ibp_kernel_integrableOn {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun u : ℝ ↦ ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ))
      (Set.Ioi 0) volume := by
  refine (integrable_inv_one_add_sq.integrableOn.const_mul τ⁻¹).mono'
    (continuous_ibp_kernel τ).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_ibp_kernel_le hτ u

private lemma abs_integral_mul_sin_le {α₀ τ R : ℝ} (hα₀ : 0 < α₀) (hτ : α₀ ≤ τ) (hR : 0 ≤ R) :
    |∫ u in (0 : ℝ)..R, u * Real.sin (τ * u) / (1 + u ^ 2)| ≤
      α₀⁻¹ * (1 / 2 + ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2)⁻¹) := by
  have hτpos : 0 < τ := hα₀.trans_le hτ
  rw [ibp_mul_sin_div_one_add_sq hτpos]
  have hbd1 : |-(R / (1 + R ^ 2)) * (Real.cos (τ * R) / τ)| ≤ α₀⁻¹ * (1 / 2) := by
    have hRle : R / (1 + R ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (R - 1)]
    simp only [abs_mul, abs_neg, abs_div, abs_of_nonneg hR,
      abs_of_pos (by positivity : 0 < 1 + R ^ 2), abs_of_pos hτpos]
    calc (R / (1 + R ^ 2)) * (|Real.cos (τ * R)| / τ)
        ≤ (1 / 2) * (1 / α₀) := by gcongr; exact Real.abs_cos_le_one _
      _ = α₀⁻¹ * (1 / 2) := by ring
  have hnorm : ∫ u in (0 : ℝ)..R, ‖((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ)‖ ≤
      ∫ u in (0 : ℝ)..R, τ⁻¹ * (1 + u ^ 2)⁻¹ :=
    intervalIntegral.integral_mono_on hR
      ((continuous_ibp_kernel τ).norm.intervalIntegrable 0 R)
      (intervalIntegral.intervalIntegrable_inv_one_add_sq.const_mul τ⁻¹)
      fun u _ ↦ by rw [Real.norm_eq_abs]; exact abs_ibp_kernel_le hτpos u
  have hset : ∫ u in (0 : ℝ)..R, (1 + u ^ 2)⁻¹ ≤ ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_of_le hR]
    exact setIntegral_mono_set integrable_inv_one_add_sq.integrableOn
      (Eventually.of_forall fun u ↦ by positivity) Ioc_subset_Ioi_self.eventuallySubset
  have hbd2 : |∫ u in (0 : ℝ)..R, ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ)| ≤
      α₀⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2)⁻¹ :=
    calc |∫ u in (0 : ℝ)..R, ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ)|
        ≤ ∫ u in (0 : ℝ)..R, ‖((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ)‖ :=
          intervalIntegral.abs_integral_le_integral_abs hR
      _ ≤ ∫ u in (0 : ℝ)..R, τ⁻¹ * (1 + u ^ 2)⁻¹ := hnorm
      _ = τ⁻¹ * ∫ u in (0 : ℝ)..R, (1 + u ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ α₀⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2)⁻¹ :=
          mul_le_mul (inv_anti₀ hα₀ hτ) hset
            (intervalIntegral.integral_nonneg hR fun _ _ ↦ by positivity) (by positivity)
  linarith [abs_add_le (-(R / (1 + R ^ 2)) * (Real.cos (τ * R) / τ))
    (∫ u in (0 : ℝ)..R, ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ))]

private lemma tendsto_integral_mul_sin_ibp {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, u * Real.sin (τ * u) / (1 + u ^ 2)) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ),
        ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ))) := by
  have hbd : Tendsto (fun R : ℝ ↦ -(R / (1 + R ^ 2)) * (Real.cos (τ * R) / τ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_inv_atTop_zero.const_mul τ⁻¹)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos hR,
      abs_of_pos (by positivity : 0 < 1 + R ^ 2), abs_of_pos hτ]
    have hRinv : R / (1 + R ^ 2) ≤ R⁻¹ := by
      rw [div_le_iff₀ (by positivity), mul_add, mul_one, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hR.ne', one_mul]
      linarith [inv_pos.mpr hR]
    calc (R / (1 + R ^ 2)) * (|Real.cos (τ * R)| / τ)
        ≤ R⁻¹ * (1 / τ) := mul_le_mul hRinv
          (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hτ.le)
          (by positivity) (by positivity)
      _ = τ⁻¹ * R⁻¹ := by ring
  have hint := intervalIntegral_tendsto_integral_Ioi (a := 0)
    (ibp_kernel_integrableOn hτ) tendsto_id
  simpa only [zero_add] using
    (hbd.add hint).congr fun R ↦ (ibp_mul_sin_div_one_add_sq hτ).symm

/-- Improper sine integral: `∫_0^R u sin (α u) / (1 + u²) du → (π / 2) e^{-α}` as `R → ∞`
for `α > 0`. -/
theorem tendsto_integral_mul_sin_div_one_add_sq {α : ℝ} (hα : 0 < α) :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, u * Real.sin (α * u) / (1 + u ^ 2))
      atTop (𝓝 (Real.pi / 2 * Real.exp (-α))) := by
  let α₀ : ℝ := α / 2
  have hα₀ : 0 < α₀ := half_pos hα
  let S : ℝ → ℝ → ℝ := fun R τ ↦ ∫ u in (0 : ℝ)..R, u * Real.sin (τ * u) / (1 + u ^ 2)
  let S_inf : ℝ → ℝ := fun τ ↦
    ∫ u in Set.Ioi (0 : ℝ), ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) * (Real.cos (τ * u) / τ)
  have hftc_fin : ∀ {R t : ℝ}, 0 ≤ R → α₀ ≤ t →
      (∫ τ in α₀..t, S R τ) =
        (∫ u in (0 : ℝ)..R, Real.cos (α₀ * u) / (1 + u ^ 2)) -
          (∫ u in (0 : ℝ)..R, Real.cos (t * u) / (1 + u ^ 2)) := by
    intro R t hR ht
    have hint_S : IntervalIntegrable (fun τ ↦ -S R τ) volume α₀ t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact (continuousOn_integral_sin_param hR).neg.integrableOn_Icc
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_integral_cos_finite hR τ) hint_S
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hlim_rhs : ∀ {t : ℝ}, α₀ ≤ t → t ≤ α + 1 →
      (∫ τ in α₀..t, S_inf τ) =
        Real.pi / 2 * Real.exp (-α₀) - Real.pi / 2 * Real.exp (-t) := by
    intro t ht1 _
    let M : ℝ := α₀⁻¹ * (1 / 2 + ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2)⁻¹)
    have hlim_int : Tendsto (fun R : ℝ ↦ ∫ τ in α₀..t, S R τ) atTop
        (𝓝 (∫ τ in α₀..t, S_inf τ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
        ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have hcontS : ContinuousOn (fun τ ↦ S R τ) (uIcc α₀ t) := by
          rw [uIcc_of_le ht1]
          exact continuousOn_integral_sin_param hR
        exact (hcontS.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        filter_upwards with τ hτ
        rw [uIoc_of_le ht1] at hτ
        exact abs_integral_mul_sin_le hα₀ hτ.1.le hR
      · filter_upwards with τ hτ
        rw [uIoc_of_le ht1] at hτ
        exact tendsto_integral_mul_sin_ibp (hα₀.trans hτ.1)
    have hcos_lim (γ : ℝ) (hγ : 0 < γ) :
        Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, Real.cos (γ * u) / (1 + u ^ 2)) atTop
          (𝓝 (Real.pi / 2 * Real.exp (-γ))) := by
      rw [← integral_Ioi_cos_div_one_add_sq hγ]
      exact intervalIntegral_tendsto_integral_Ioi 0
        (integrable_cos_div_one_add_sq γ).integrableOn tendsto_id
    have hlim_sub : Tendsto (fun R : ℝ ↦
        (∫ u in (0 : ℝ)..R, Real.cos (α₀ * u) / (1 + u ^ 2)) -
          (∫ u in (0 : ℝ)..R, Real.cos (t * u) / (1 + u ^ 2))) atTop
        (𝓝 (Real.pi / 2 * Real.exp (-α₀) - Real.pi / 2 * Real.exp (-t))) :=
      (hcos_lim α₀ hα₀).sub (hcos_lim t (hα₀.trans_le ht1))
    have hlim_lhs : Tendsto (fun R : ℝ ↦ ∫ τ in α₀..t, S R τ) atTop
        (𝓝 (Real.pi / 2 * Real.exp (-α₀) - Real.pi / 2 * Real.exp (-t))) :=
      hlim_sub.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        exact (hftc_fin hR ht1).symm)
    exact tendsto_nhds_unique hlim_int hlim_lhs
  have hcont_Sinf : ContinuousOn S_inf (Icc α₀ (α + 1)) := by
    refine continuousOn_of_dominated
      (bound := fun u : ℝ ↦ α₀⁻¹ * (1 + u ^ 2)⁻¹) ?_ ?_
      (integrable_inv_one_add_sq.integrableOn.const_mul α₀⁻¹) ?_
    · exact fun τ _ ↦ (continuous_ibp_kernel τ).aestronglyMeasurable
    · intro τ hτ
      filter_upwards with u
      have hτpos : 0 < τ := hα₀.trans_le hτ.1
      rw [Real.norm_eq_abs]
      exact (abs_ibp_kernel_le hτpos u).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hα₀ hτ.1) (by positivity))
    · refine Eventually.of_forall fun u ↦ ContinuousOn.mul continuousOn_const ?_
      exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn.div
        continuousOn_id fun τ hτ ↦ (hα₀.trans_le hτ.1).ne'
  have hmem : Icc α₀ (α + 1) ∈ 𝓝 α := Icc_mem_nhds (by dsimp only [α₀]; linarith) (by linarith)
  have hderiv_int : HasDerivAt (fun t : ℝ ↦ ∫ τ in α₀..t, S_inf τ) (S_inf α) α :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_Sinf.mono (uIcc_subset_Icc ⟨le_rfl, by dsimp only [α₀]; linarith⟩
        ⟨by dsimp only [α₀]; linarith, by linarith⟩)).intervalIntegrable
      ((hcont_Sinf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
        isOpen_Ioo α ⟨by dsimp only [α₀]; linarith, by linarith⟩)
      (hcont_Sinf.continuousAt hmem)
  have hderiv_rhs : HasDerivAt
      (fun t : ℝ ↦ Real.pi / 2 * Real.exp (-α₀) - Real.pi / 2 * Real.exp (-t))
      (Real.pi / 2 * Real.exp (-α)) α := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-α)) α := by
      simpa using (hasDerivAt_id' α).neg.exp
    simpa using ((hexp.const_mul (Real.pi / 2)).const_sub
      (Real.pi / 2 * Real.exp (-α₀))).congr_deriv (by ring)
  have hev : (fun t : ℝ ↦ ∫ τ in α₀..t, S_inf τ) =ᶠ[𝓝 α]
      fun t : ℝ ↦ Real.pi / 2 * Real.exp (-α₀) - Real.pi / 2 * Real.exp (-t) := by
    filter_upwards [hmem] with t ht
    exact hlim_rhs ht.1 ht.2
  have hval : Real.pi / 2 * Real.exp (-α) = S_inf α :=
    (hderiv_rhs.congr_of_eventuallyEq hev).unique hderiv_int
  rw [hval]
  exact tendsto_integral_mul_sin_ibp hα

private lemma sin_ge_half_on_Icc {θ : ℝ} (hθ1 : Real.pi / 6 ≤ θ) (hθ2 : θ ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin θ := by
  rcases le_or_gt θ (Real.pi / 2) with h | h
  · rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], h⟩ hθ1
  · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith⟩ (by linarith)

/-- `u ↦ u sin (α u) / (1 + u²)` is not Lebesgue integrable on `(0, ∞)` for `α > 0`. -/
theorem not_integrableOn_mul_sin_div_one_add_sq {α : ℝ} (hα : 0 < α) :
    ¬ IntegrableOn (fun u : ℝ ↦ u * Real.sin (α * u) / (1 + u ^ 2)) (Set.Ioi 0) volume := by
  intro hf
  have hnorm : IntegrableOn (fun u : ℝ ↦ |u * Real.sin (α * u) / (1 + u ^ 2)|)
      (Set.Ioi 0) volume :=
    hf.norm.congr (Eventually.of_forall fun u ↦ Real.norm_eq_abs _)
  let K : ℕ := Nat.ceil (α / (2 * Real.pi)) + 1
  have hK1 : 1 ≤ 2 * (K : ℝ) * Real.pi / α := by
    have hKpos : α / (2 * Real.pi) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (α / (2 * Real.pi))]
    rw [le_div_iff₀ hα]; rw [div_le_iff₀ (by positivity)] at hKpos; linarith
  let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) * Real.pi + Real.pi / 6) / α
  let b : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) * Real.pi + 5 * Real.pi / 6) / α
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (a k) (b k)
  have hI_sub : ∀ k, K ≤ k → I k ⊆ Set.Ioi 0 := fun k _ u hu ↦
    (show 0 < a k by dsimp only [a]; positivity [Real.pi_pos]).trans hu.1
  have hI_disj : Set.Pairwise (Set.univ : Set ℕ) (fun i j ↦ Disjoint (I i) (I j)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.Ioc_disjoint_Ioc_of_le ?_
      have hij1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      refine div_le_div_of_nonneg_right ?_ hα.le
      nlinarith [Real.pi_pos]
    · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
      have hji1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
      refine div_le_div_of_nonneg_right ?_ hα.le
      nlinarith [Real.pi_pos]
  have hblock : ∀ k, K ≤ k →
      (1 / 12 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
        ∫ u in I k, |u * Real.sin (α * u) / (1 + u ^ 2)| := by
    intro k hk
    have ha_ge : 1 ≤ a k := by
      have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : 2 * (K : ℝ) * Real.pi / α ≤ 2 * (k : ℝ) * Real.pi / α := by gcongr
      have h2 : 2 * (k : ℝ) * Real.pi / α ≤ a k := by
        dsimp only [a]
        rw [add_div]
        linarith [show 0 ≤ Real.pi / 6 / α by positivity [Real.pi_pos]]
      exact hK1.trans (h1.trans h2)
    have hab : a k ≤ b k := by dsimp only [a, b]; gcongr; linarith [Real.pi_pos]
    have hlow : ∀ u ∈ I k, (α / (8 * Real.pi * ((k : ℝ) + 1))) ≤
        |u * Real.sin (α * u) / (1 + u ^ 2)| := by
      intro u hu
      have hu1 : 1 ≤ u := ha_ge.trans hu.1.le
      have hu_pos : 0 < u := zero_lt_one.trans_le hu1
      have hsin_eq : Real.sin (α * u) = Real.sin (α * u - 2 * (k : ℝ) * Real.pi) := by
        calc Real.sin (α * u)
            = Real.sin ((α * u - 2 * (k : ℝ) * Real.pi) + k * (2 * Real.pi)) := by
              congr 1; ring
          _ = Real.sin (α * u - 2 * (k : ℝ) * Real.pi) := Real.sin_periodic.nat_mul k _
      have hθ1 : Real.pi / 6 ≤ α * u - 2 * (k : ℝ) * Real.pi := by
        have := hu.1.le; dsimp only [a] at this; rw [div_le_iff₀ hα] at this; linarith
      have hθ2 : α * u - 2 * (k : ℝ) * Real.pi ≤ 5 * Real.pi / 6 := by
        have := hu.2; dsimp only [b] at this; rw [le_div_iff₀ hα] at this; linarith
      have hsin_ge : 1 / 2 ≤ Real.sin (α * u) := by
        rw [hsin_eq]; exact sin_ge_half_on_Icc hθ1 hθ2
      have h1u2 : 1 + u ^ 2 ≤ 2 * u ^ 2 := by nlinarith
      have hu_le : u ≤ 2 * ((k : ℝ) + 1) * Real.pi / α := by
        have := hu.2; dsimp only [b] at this; refine this.trans ?_; gcongr; linarith [Real.pi_pos]
      have hfrac : u / (1 + u ^ 2) ≥ α / (4 * Real.pi * ((k : ℝ) + 1)) := by
        calc α / (4 * Real.pi * ((k : ℝ) + 1))
            = (2 * (2 * ((k : ℝ) + 1) * Real.pi / α))⁻¹ := by
              field_simp [hα.ne', Real.pi_ne_zero]; ring
          _ ≤ (2 * u)⁻¹ := inv_anti₀ (by positivity) (by linarith)
          _ = u / (2 * u ^ 2) := by field_simp [hu_pos.ne']
          _ ≤ u / (1 + u ^ 2) := by gcongr
      calc α / (8 * Real.pi * ((k : ℝ) + 1))
          = (α / (4 * Real.pi * ((k : ℝ) + 1))) * (1 / 2) := by
            field_simp [hα.ne', Real.pi_ne_zero]; ring
        _ ≤ (u / (1 + u ^ 2)) * Real.sin (α * u) :=
            mul_le_mul hfrac hsin_ge (by positivity) (by positivity)
        _ = u * Real.sin (α * u) / (1 + u ^ 2) := by ring
        _ ≤ |u * Real.sin (α * u) / (1 + u ^ 2)| := le_abs_self _
    have hconst : (∫ _ in I k, (α / (8 * Real.pi * ((k : ℝ) + 1)))) ≤
        ∫ u in I k, |u * Real.sin (α * u) / (1 + u ^ 2)| :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hnorm.mono_set (hI_sub k hk)) measurableSet_Ioc hlow
    have hvol : (volume.real (I k)) = b k - a k := by simp [I, Real.volume_real_Ioc_of_le hab]
    have hlen : b k - a k = 2 * Real.pi / (3 * α) := by dsimp only [a, b]; ring
    rw [setIntegral_const, smul_eq_mul, hvol, hlen] at hconst
    refine hconst.trans_eq' ?_
    field_simp [hα.ne', Real.pi_ne_zero]
    ring
  have hsum_le : ∀ N : ℕ,
      (1 / 12 : ℝ) * (∑ j ∈ Finset.range N, (1 / (((K + j : ℕ) : ℝ) + 1))) ≤
        ∫ u in Set.Ioi (0 : ℝ), |u * Real.sin (α * u) / (1 + u ^ 2)| := by
    intro N
    let t := Finset.Ico K (K + N)
    have ht_sub : (⋃ k ∈ t, I k) ⊆ Set.Ioi 0 := Set.iUnion₂_subset fun k hk ↦
      hI_sub k (Finset.mem_Ico.mp hk).1
    have hbi : (∫ u in ⋃ k ∈ t, I k, |u * Real.sin (α * u) / (1 + u ^ 2)|) =
        ∑ k ∈ t, ∫ u in I k, |u * Real.sin (α * u) / (1 + u ^ 2)| :=
      integral_biUnion_finset t (fun _ _ ↦ measurableSet_Ioc) (hI_disj.mono (by simp))
        fun k hk ↦ hnorm.mono_set (hI_sub k (Finset.mem_Ico.mp hk).1)
    have hle_tot : (∫ u in ⋃ k ∈ t, I k, |u * Real.sin (α * u) / (1 + u ^ 2)|) ≤
        ∫ u in Set.Ioi (0 : ℝ), |u * Real.sin (α * u) / (1 + u ^ 2)| :=
      setIntegral_mono_set hnorm (Eventually.of_forall fun _ ↦ abs_nonneg _) ht_sub.eventuallySubset
    have hsum_shift : (∑ j ∈ Finset.range N, (1 / (((K + j : ℕ) : ℝ) + 1))) =
        ∑ k ∈ t, (1 / ((k : ℝ) + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left, Nat.cast_add]
    rw [hsum_shift, Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum fun k hk ↦ hblock k (Finset.mem_Ico.mp hk).1)
      (hbi ▸ hle_tot)
  have hdiv : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 / (((K + j : ℕ) : ℝ) + 1)))
      atTop atTop := by
    have hnot : ¬ Summable (fun j : ℕ ↦ (1 / (((K + j : ℕ) : ℝ) + 1))) := fun hs ↦
      Real.not_summable_one_div_natCast
        ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ (1 / (n : ℝ)))).mp (by
          simpa [Nat.cast_add] using
            (summable_nat_add_iff K (f := fun n : ℕ ↦ (1 / ((n : ℝ) + 1)))).mp (by
              simpa [Nat.cast_add, add_comm] using hs)))
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ by positivity)).mp hnot
  have hdiv_scaled := hdiv.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 12)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv_scaled.eventually_gt_atTop
    (∫ u in Set.Ioi (0 : ℝ), |u * Real.sin (α * u) / (1 + u ^ 2)|))
  linarith [hN N le_rfl, hsum_le N]

end Papers.arxiv_2508_17958

end
