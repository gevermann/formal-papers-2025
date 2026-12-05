module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19023.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Hom.ContinuousEval
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Smooth Counterexample to the 1D Regional Modulus of Continuity Conjecture

Formalizes Section 3.1 of Andrews and Chen, *Modulus of continuity
for solutions of non-local heat equations* (`arXiv:2507.19023v5`), constructing the smooth
compactly supported mollified box-kernel counterexample strictly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_19023.Regional1DConjectureHyp`,
  `Papers.arxiv_2507_19023.Regional1DModulusConjecture`: 1D regional modulus-of-continuity
  conjecture.
* `Papers.arxiv_2507_19023.boxKernel1D`, `Papers.arxiv_2507_19023.standardMollifier1D`,
  `Papers.arxiv_2507_19023.mollifiedBoxKernel1D`: box kernel, standard smooth mollifier, and
  mollified kernel $\rho_\eta = \rho * \xi_\eta$ (Step 1).
* `Papers.arxiv_2507_19023.regional1DSmoothSol`, `Papers.arxiv_2507_19023.regional1DSmoothPhi`:
  Banach-semigroup solution $u_\eta$ of $(u_\eta)_t = L_I^\eta u_\eta$ with $u_\eta(\cdot,0) =
  r/2$ and comparison function $\varphi_\eta$ (Steps 2–3).
* `Papers.arxiv_2507_19023.regionalDefect1D`,
  `Papers.arxiv_2507_19023.regionalDefect1D_boxKernel1D`,
  `Papers.arxiv_2507_19023.smooth_regional_1d_counterexample`,
  `Papers.arxiv_2507_19023.not_regional1DModulusConjecture`: exact box defect $1/200$,
  mollification stability $|\mathcal D(\rho_\eta) - \mathcal D(\rho)| \le 16\eta$, and smooth
  compactly supported counterexample refuting the 1D regional modulus-of-continuity conjecture.

## Source correspondence

* `main.tex` (Section 3.1, lines 1755–2432):
  * `\label{thm_1d_mod_cont_reg}` — `Regional1DConjectureHyp`, `Regional1DModulusConjecture`,
    `smooth_regional_1d_counterexample`, `not_regional1DModulusConjecture`.
  * `\label{eq:regional_box_kernel}`, `\label{eq:regional_mollifier_L1}` — `boxKernel1D`,
    `mollifiedBoxKernel1D`, `mollifiedBoxKernel1D_sub_boxKernel1D_L1_le`.
  * `\label{eq:regional_mollified_sup_bound}`,
    `\label{eq:regional_strict_monotonicity}` — `abs_regional1DSmoothSol_le`,
    `regional1DSmoothSol_neg`, `regional1DSmoothSol_hasDerivWithinAt_pos`.
  * `\label{eq:regional_positive_defect}`,
    `\label{eq:regional_explicit_eta_choice}` — `regionalDefect1D_boxKernel1D`,
    `abs_regionalDefect1D_mollified_sub_le`, `regionalDefect1D_mollified_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1D Regional Modulus-of-Continuity Conjecture -/

/-- Bundle of all standing and local hypotheses of the 1D regional modulus-of-continuity
conjecture on the compact interval `I = [-D/2, D/2]`. -/
def Regional1DConjectureHyp (D : ℝ) (ρ : ℝ → ℝ) (u φ : ℝ → ℝ → ℝ) : Prop :=
  let I : Set ℝ := Icc (-D / 2) (D / 2)
  0 < D ∧
  IsRadialNonnegAntitoneKernel ρ ∧
  Integrable ρ ∧
  Tendsto ρ (cocompact ℝ) (𝓝 0) ∧
  ContinuousOn (Function.uncurry u) (I ×ˢ Ici 0) ∧
  (∃ M < (1 : ℝ), ∀ x ∈ I, ∀ t ≥ 0, |u x t| ≤ M) ∧
  (∀ x ∈ I, ∀ t > 0, HasDerivAt (u x) (nonlocalOp I ρ (fun z ↦ u z t) x) t) ∧
  ContinuousOn (Function.uncurry φ) (Icc 0 (D / 2) ×ˢ Ici 0) ∧
  (∀ r ≥ 0, ∀ t ≥ 0, 0 ≤ φ r t) ∧
  (∀ t ≥ 0, φ 0 t = 0 ∧ ContinuousWithinAt (fun r ↦ φ r t) (Ici 0) 0 ∧
    ∀ r ∈ Icc 0 (D / 2), ∃ d > 0, HasDerivWithinAt (fun s ↦ φ s t) d (Icc 0 (D / 2)) r) ∧
  IsModulusOfContinuity (fun r ↦ φ r 0) I (fun x ↦ u x 0) ∧
  (∀ r ∈ Ioc 0 (D / 2), ∀ t > 0, ∃ φ_t,
    HasDerivAt (fun τ ↦ φ r τ) φ_t t ∧
      nonlocalOp I ρ (fun z ↦ oddExtension (fun s ↦ φ s t) z) r ≤ φ_t)

/-- Characterization of `Regional1DConjectureHyp`. -/
theorem regional1DConjectureHyp_iff (D : ℝ) (ρ : ℝ → ℝ) (u φ : ℝ → ℝ → ℝ) :
    Regional1DConjectureHyp D ρ u φ ↔
      let I : Set ℝ := Icc (-D / 2) (D / 2)
      0 < D ∧
      IsRadialNonnegAntitoneKernel ρ ∧
      Integrable ρ ∧
      Tendsto ρ (cocompact ℝ) (𝓝 0) ∧
      ContinuousOn (Function.uncurry u) (I ×ˢ Ici 0) ∧
      (∃ M < (1 : ℝ), ∀ x ∈ I, ∀ t ≥ 0, |u x t| ≤ M) ∧
      (∀ x ∈ I, ∀ t > 0, HasDerivAt (u x) (nonlocalOp I ρ (fun z ↦ u z t) x) t) ∧
      ContinuousOn (Function.uncurry φ) (Icc 0 (D / 2) ×ˢ Ici 0) ∧
      (∀ r ≥ 0, ∀ t ≥ 0, 0 ≤ φ r t) ∧
      (∀ t ≥ 0, φ 0 t = 0 ∧ ContinuousWithinAt (fun r ↦ φ r t) (Ici 0) 0 ∧
        ∀ r ∈ Icc 0 (D / 2), ∃ d > 0, HasDerivWithinAt (fun s ↦ φ s t) d (Icc 0 (D / 2)) r) ∧
      IsModulusOfContinuity (fun r ↦ φ r 0) I (fun x ↦ u x 0) ∧
      (∀ r ∈ Ioc 0 (D / 2), ∀ t > 0, ∃ φ_t,
        HasDerivAt (fun τ ↦ φ r τ) φ_t t ∧
          nonlocalOp I ρ (fun z ↦ oddExtension (fun s ↦ φ s t) z) r ≤ φ_t) :=
  Iff.rfl

/-- Universal 1D regional modulus-of-continuity preservation statement for nonlocal heat
equations on compact intervals `I = [-D/2, D/2]`. -/
def Regional1DModulusConjecture : Prop :=
  ∀ D ρ u φ, Regional1DConjectureHyp D ρ u φ →
    ∀ t ≥ 0, IsModulusOfContinuity (fun r ↦ φ r t) (Icc (-D / 2) (D / 2)) (fun x ↦ u x t)

/-- Characterization of `Regional1DModulusConjecture`. -/
theorem regional1DModulusConjecture_iff :
    Regional1DModulusConjecture ↔
      ∀ D ρ u φ, Regional1DConjectureHyp D ρ u φ →
        ∀ t ≥ 0, IsModulusOfContinuity (fun r ↦ φ r t) (Icc (-D / 2) (D / 2)) (fun x ↦ u x t) :=
  Iff.rfl

/-! ### Step 1: Box kernel and smooth mollified kernel (`main.tex:1790-1879`) -/

section Step1MollifiedKernel

private theorem le_abs_of_notMem_Icc {a r : ℝ} (hr : r ∉ Icc (-a) a) : a ≤ |r| := by
  by_contra hlt; exact hr (abs_le.mp (le_of_not_ge hlt))

private theorem integral_neg_symm (f : ℝ → ℝ) :
    (∫ z in (-1 : ℝ)..1, f (-z)) = ∫ z in (-1 : ℝ)..1, f z := by
  have h := intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at h; exact h

private theorem integral_even_bounds {f : ℝ → ℝ} (hf : ∀ z, f (-z) = f z) (a b : ℝ) :
    (∫ z in a..b, f z) = ∫ z in (-b)..(-a), f z :=
  (intervalIntegral.integral_congr fun z _ ↦ (hf z).symm).trans
    (intervalIntegral.integral_comp_neg f)

/-- The 1D box kernel $\rho(r) = \chi_{[-1/2, 1/2]}(r)$. -/
@[expose] def boxKernel1D (r : ℝ) : ℝ := if |r| ≤ 1 / 2 then 1 else 0

/-- Definitional expansion of `boxKernel1D`. -/
theorem boxKernel1D_def (r : ℝ) : boxKernel1D r = if |r| ≤ 1 / 2 then 1 else 0 := rfl

private def rawBump (r : ℝ) : ℝ := expNegInvGlue (1 - r ^ 2)

private theorem contDiff_rawBump : ContDiff ℝ ∞ rawBump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem rawBump_eq_zero_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|) : rawBump r = 0 := by
  refine expNegInvGlue.zero_of_nonpos ?_
  have : (1 : ℝ) ≤ r ^ 2 := by rw [← sq_abs r]; nlinarith
  linarith

private theorem rawBump_integral_pos : 0 < ∫ r : ℝ, rawBump r := by
  have hcs : HasCompactSupport rawBump :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun _ hr ↦ by
        by_contra hnot
        exact hr (rawBump_eq_zero_of_one_le_abs (le_abs_of_notMem_Icc hnot))
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero contDiff_rawBump.continuous
    (contDiff_rawBump.continuous.integrable_of_hasCompactSupport hcs)
    (fun _ ↦ expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 1 -
      0 ^ 2)).ne'

/-- Standard 1D smooth even radially nonincreasing unit-integral mollifier supported in `[-η, η]`.
-/
def standardMollifier1D (η r : ℝ) : ℝ :=
  η⁻¹ * ((∫ s : ℝ, rawBump s)⁻¹ * rawBump (r / η))

private theorem contDiff_standardMollifier1D (η : ℝ) : ContDiff ℝ ∞ (standardMollifier1D η) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_rawBump.comp (contDiff_id.div_const η)))

private theorem standardMollifier1D_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) :
    0 ≤ standardMollifier1D η r :=
  mul_nonneg (inv_nonneg.mpr hη.le)
    (mul_nonneg (inv_nonneg.mpr rawBump_integral_pos.le) (expNegInvGlue.nonneg _))

private theorem standardMollifier1D_neg (η r : ℝ) :
    standardMollifier1D η (-r) = standardMollifier1D η r := by
  simp [standardMollifier1D, rawBump, neg_div]

private theorem standardMollifier1D_antitone_abs {η : ℝ} (hη : 0 < η) {r₁ r₂ : ℝ}
    (h : |r₁| ≤ |r₂|) : standardMollifier1D η r₂ ≤ standardMollifier1D η r₁ := by
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (expNegInvGlue.monotone ?_)
    (inv_nonneg.mpr rawBump_integral_pos.le)) (inv_nonneg.mpr hη.le)
  have hdiv : |r₁ / η| ≤ |r₂ / η| := by
    rw [abs_div, abs_div, abs_of_pos hη]; exact div_le_div_of_nonneg_right h hη.le
  have hsq : (r₁ / η) ^ 2 ≤ (r₂ / η) ^ 2 := by
    rw [← sq_abs (r₁ / η), ← sq_abs (r₂ / η)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  linarith

private theorem standardMollifier1D_eq_zero_of_le_abs {η : ℝ} (hη : 0 < η) {r : ℝ}
    (hr : η ≤ |r|) : standardMollifier1D η r = 0 := by
  have h1 : 1 ≤ |r / η| := by rw [abs_div, abs_of_pos hη]; exact (one_le_div hη).mpr hr
  simp [standardMollifier1D, rawBump_eq_zero_of_one_le_abs h1]

private theorem standardMollifier1D_integrable {η : ℝ} (hη : 0 < η) :
    Integrable (standardMollifier1D η) := by
  have hcs : HasCompactSupport (standardMollifier1D η) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -η) (b := η)) fun _ hr ↦ by
      by_contra hnot
      exact hr (standardMollifier1D_eq_zero_of_le_abs hη (le_abs_of_notMem_Icc hnot))
  exact (contDiff_standardMollifier1D η).continuous.integrable_of_hasCompactSupport hcs

private theorem standardMollifier1D_integral {η : ℝ} (hη : 0 < η) :
    ∫ r : ℝ, standardMollifier1D η r = 1 := by
  have hpull : ∫ r : ℝ, standardMollifier1D η r =
      η⁻¹ * ((∫ s : ℝ, rawBump s)⁻¹ * ∫ r : ℝ, rawBump (r / η)) := by
    simp only [standardMollifier1D, integral_const_mul]
  rw [hpull, Measure.integral_comp_div rawBump η, smul_eq_mul, abs_of_pos hη]
  have hpos := rawBump_integral_pos.ne'
  have hηne := hη.ne'
  field_simp

/-- The smooth mollified box kernel $\rho_\eta(r) = (\rho * \xi_\eta)(r) =
\int_{-1/2}^{1/2} \xi_\eta(r - y)\,dy$ (`main.tex:1801`). -/
@[expose] def mollifiedBoxKernel1D (η r : ℝ) : ℝ :=
  ∫ y in Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), standardMollifier1D η (r - y)

/-- Definitional expansion of `mollifiedBoxKernel1D`. -/
theorem mollifiedBoxKernel1D_def (η r : ℝ) :
    mollifiedBoxKernel1D η r =
      ∫ y in Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), standardMollifier1D η (r - y) := rfl

private theorem mollifiedBoxKernel1D_eq_intervalIntegral (η r : ℝ) :
    mollifiedBoxKernel1D η r = ∫ s in (r - 1 / 2)..(r + 1 / 2), standardMollifier1D η s := by
  rw [mollifiedBoxKernel1D_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hsub := intervalIntegral.integral_comp_sub_left (standardMollifier1D η) r
    (a := (-1 / 2 : ℝ)) (b := 1 / 2)
  have h2 : r - (-1 / 2 : ℝ) = r + 1 / 2 := by ring
  rw [h2] at hsub; exact hsub

private def mollifierPrim (η x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, standardMollifier1D η s

private theorem hasDerivAt_mollifierPrim (η x : ℝ) :
    HasDerivAt (mollifierPrim η) (standardMollifier1D η x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((contDiff_standardMollifier1D η).continuous.intervalIntegrable 0 x)
    ((contDiff_standardMollifier1D η).continuous.stronglyMeasurableAtFilter volume _)
    (contDiff_standardMollifier1D η).continuous.continuousAt

private theorem mollifiedBoxKernel1D_eq_prim_sub (η r : ℝ) :
    mollifiedBoxKernel1D η r = mollifierPrim η (r + 1 / 2) - mollifierPrim η (r - 1 / 2) := by
  rw [mollifiedBoxKernel1D_eq_intervalIntegral, mollifierPrim, mollifierPrim]
  have hc := (contDiff_standardMollifier1D η).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (r - 1 / 2)) (hc.intervalIntegrable (r - 1 / 2) (r + 1 / 2))
  linarith

/-- The mollified box kernel `mollifiedBoxKernel1D η` is $C^\infty$ smooth. -/
theorem contDiff_mollifiedBoxKernel1D (η : ℝ) : ContDiff ℝ ∞ (mollifiedBoxKernel1D η) := by
  have hprim : ContDiff ℝ ∞ (mollifierPrim η) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_mollifierPrim η x).differentiableAt, ?_⟩
    rw [show deriv (mollifierPrim η) = standardMollifier1D η from
      funext fun x ↦ (hasDerivAt_mollifierPrim η x).deriv]
    exact contDiff_standardMollifier1D η
  rw [show mollifiedBoxKernel1D η =
    fun r ↦ mollifierPrim η (r + 1 / 2) - mollifierPrim η (r - 1 / 2)
    from funext (mollifiedBoxKernel1D_eq_prim_sub η)]
  exact (hprim.comp (contDiff_id.add contDiff_const)).sub
    (hprim.comp (contDiff_id.sub contDiff_const))

/-- Derivative formula $\rho_\eta'(r) = \xi_\eta(r + 1/2) - \xi_\eta(r - 1/2)$
(`main.tex:1816`). -/
theorem hasDerivAt_mollifiedBoxKernel1D (η r : ℝ) :
    HasDerivAt (mollifiedBoxKernel1D η)
      (standardMollifier1D η (r + 1 / 2) - standardMollifier1D η (r - 1 / 2)) r := by
  rw [show mollifiedBoxKernel1D η =
    fun x ↦ mollifierPrim η (x + 1 / 2) - mollifierPrim η (x - 1 / 2)
    from funext (mollifiedBoxKernel1D_eq_prim_sub η)]
  have h1 := ((hasDerivAt_mollifierPrim η (r + 1 / 2)).comp r
    ((hasDerivAt_id' r).add_const (1 / 2))).congr_deriv (mul_one _)
  have h2 := ((hasDerivAt_mollifierPrim η (r - 1 / 2)).comp r
    ((hasDerivAt_id' r).sub_const (1 / 2))).congr_deriv (mul_one _)
  exact h1.sub h2

private theorem mollifiedBoxKernel1D_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) :
    0 ≤ mollifiedBoxKernel1D η r :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦ standardMollifier1D_nonneg hη _

private theorem mollifiedBoxKernel1D_le_one {η : ℝ} (hη : 0 < η) (r : ℝ) :
    mollifiedBoxKernel1D η r ≤ 1 := by
  rw [mollifiedBoxKernel1D_eq_intervalIntegral,
    intervalIntegral.integral_of_le (by linarith : r - 1 / 2 ≤ r + 1 / 2)]
  exact (setIntegral_le_integral (standardMollifier1D_integrable hη)
    (Filter.Eventually.of_forall (standardMollifier1D_nonneg hη))).trans_eq
    (standardMollifier1D_integral hη)

private theorem mollifiedBoxKernel1D_neg (η r : ℝ) :
    mollifiedBoxKernel1D η (-r) = mollifiedBoxKernel1D η r := by
  rw [mollifiedBoxKernel1D_eq_intervalIntegral, mollifiedBoxKernel1D_eq_intervalIntegral,
    integral_even_bounds (standardMollifier1D_neg η)]
  congr 1 <;> ring

/-- The mollified box kernel is nonnegative, even, and radially nonincreasing (`main.tex:1805`). -/
theorem mollifiedBoxKernel1D_radial {η : ℝ} (hη : 0 < η) :
    IsRadialNonnegAntitoneKernel (mollifiedBoxKernel1D η) := by
  rw [isRadialNonnegAntitoneKernel_iff]
  refine ⟨mollifiedBoxKernel1D_nonneg hη, fun x y hxy ↦ ?_⟩
  have hant : AntitoneOn (mollifiedBoxKernel1D η) (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (contDiff_mollifiedBoxKernel1D η).continuous.continuousOn
      (fun r _ ↦ (hasDerivAt_mollifiedBoxKernel1D η r).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [interior_Ici] at hr
    have hr0 : 0 < r := hr
    rw [(hasDerivAt_mollifiedBoxKernel1D η r).deriv, sub_nonpos]
    refine standardMollifier1D_antitone_abs hη ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ r + 1 / 2)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have habs : ∀ z, mollifiedBoxKernel1D η z = mollifiedBoxKernel1D η |z| := fun z ↦ by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mollifiedBoxKernel1D_neg]
  rw [habs x, habs y]
  simp only [Real.norm_eq_abs] at hxy
  exact hant (abs_nonneg x) (abs_nonneg y) hxy

private theorem mollifiedBoxKernel1D_eq_zero_of_ge {η : ℝ} (hη : 0 < η) {r : ℝ}
    (hr : 1 / 2 + η ≤ |r|) : mollifiedBoxKernel1D η r = 0 := by
  rw [mollifiedBoxKernel1D_eq_intervalIntegral,
    intervalIntegral.integral_of_le (by linarith : r - 1 / 2 ≤ r + 1 / 2)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
    standardMollifier1D_eq_zero_of_le_abs hη ?_
  rcases le_abs.mp hr with hpos | hneg
  · exact (by linarith [hs.1] : η ≤ s).trans (le_abs_self s)
  · exact (by linarith [hs.2] : η ≤ -s).trans (neg_le_abs s)

private theorem mollifiedBoxKernel1D_eq_one_of_le {η : ℝ} (hη : 0 < η) {r : ℝ}
    (hr : |r| ≤ 1 / 2 - η) : mollifiedBoxKernel1D η r = 1 := by
  rw [mollifiedBoxKernel1D_eq_intervalIntegral,
    intervalIntegral.integral_of_le (by linarith : r - 1 / 2 ≤ r + 1 / 2)]
  trans (∫ s : ℝ, standardMollifier1D η s)
  · rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioc (r - 1 / 2) (r + 1 / 2)
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]; symm
      refine standardMollifier1D_eq_zero_of_le_abs hη ?_
      have habs := abs_le.mp hr
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
      rcases hs with hle | hgt
      · exact (by linarith : η ≤ -s).trans (neg_le_abs s)
      · exact (by linarith : η ≤ s).trans (le_abs_self s)
  · exact standardMollifier1D_integral hη

/-- The mollified box kernel has compact support contained in `[-(1/2 + η), 1/2 + η]`. -/
theorem mollifiedBoxKernel1D_hasCompactSupport {η : ℝ} (hη : 0 < η) :
    HasCompactSupport (mollifiedBoxKernel1D η) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(1 / 2 + η)) (b := 1 / 2 + η)) fun _ hr ↦ by
      by_contra hnot; exact hr (mollifiedBoxKernel1D_eq_zero_of_ge hη (le_abs_of_notMem_Icc hnot))

/-- The mollified box kernel is integrable on `ℝ`. -/
theorem mollifiedBoxKernel1D_integrable {η : ℝ} (hη : 0 < η) :
    Integrable (mollifiedBoxKernel1D η) :=
  (contDiff_mollifiedBoxKernel1D η).continuous.integrable_of_hasCompactSupport
    (mollifiedBoxKernel1D_hasCompactSupport hη)

/-- The mollified box kernel decays to `0` at infinity (`Tendsto ... (cocompact ℝ) (𝓝 0)`). -/
theorem mollifiedBoxKernel1D_tendsto_cocompact {η : ℝ} (hη : 0 < η) :
    Tendsto (mollifiedBoxKernel1D η) (cocompact ℝ) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(isCompact_Icc (a := -(1 / 2 + η)) (b := 1 / 2 + η)).compl_mem_cocompact]
    with r hr
  exact (mollifiedBoxKernel1D_eq_zero_of_ge hη (le_abs_of_notMem_Icc hr)).symm

private theorem boxKernel1D_integrable : Integrable boxKernel1D := by
  have heq : boxKernel1D = (Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) := by
    ext r; simp only [boxKernel1D_def, indicator, mem_Icc, abs_le, Pi.one_apply]
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring]
  rw [heq]
  exact (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- $L^1$ mollification estimate $\|\rho_\eta - \rho\|_{L^1(\mathbb{R})} \le 4\eta$. -/
theorem mollifiedBoxKernel1D_sub_boxKernel1D_L1_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∫ r : ℝ, |mollifiedBoxKernel1D η r - boxKernel1D r| ≤ 4 * η := by
  let S₁ : Set ℝ := Icc (-1 / 2 - η) (-1 / 2 + η)
  let S₂ : Set ℝ := Icc (1 / 2 - η) (1 / 2 + η)
  have hnn : ∀ S : Set ℝ, ∀ r, 0 ≤ S.indicator (1 : ℝ → ℝ) r := fun S r ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) r
  have hle : ∀ r : ℝ, |mollifiedBoxKernel1D η r - boxKernel1D r| ≤
      S₁.indicator (1 : ℝ → ℝ) r + S₂.indicator (1 : ℝ → ℝ) r := fun r ↦ by
    by_cases hsmall : |r| ≤ 1 / 2 - η
    · have hbox : boxKernel1D r = 1 := ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim
      rw [mollifiedBoxKernel1D_eq_one_of_le hη0 hsmall, hbox, sub_self, abs_zero]
      exact add_nonneg (hnn S₁ r) (hnn S₂ r)
    · by_cases hbig : 1 / 2 + η ≤ |r|
      · have hbox : boxKernel1D r = 0 := ite_eq_right_iff.mpr fun h ↦ by linarith
        rw [mollifiedBoxKernel1D_eq_zero_of_ge hη0 hbig, hbox, sub_self, abs_zero]
        exact add_nonneg (hnn S₁ r) (hnn S₂ r)
      · have hdiff : |mollifiedBoxKernel1D η r - boxKernel1D r| ≤ 1 := by
          have := mollifiedBoxKernel1D_nonneg hη0 r; have := mollifiedBoxKernel1D_le_one hη0 r
          rw [boxKernel1D_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        push Not at hsmall hbig
        rcases le_total 0 r with hr0 | hr0
        · rw [abs_of_nonneg hr0] at hsmall hbig
          rw [indicator_of_mem (show r ∈ S₂ from ⟨hsmall.le, hbig.le⟩), Pi.one_apply]
          linarith [hnn S₁ r]
        · rw [abs_of_nonpos hr0] at hsmall hbig
          rw [indicator_of_mem (show r ∈ S₁ from ⟨by linarith, by linarith⟩), Pi.one_apply]
          linarith [hnn S₂ r]
  have hint1 : Integrable (S₁.indicator (1 : ℝ → ℝ)) :=
    (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hint2 : Integrable (S₂.indicator (1 : ℝ → ℝ)) :=
    (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  calc
    ∫ r : ℝ, |mollifiedBoxKernel1D η r - boxKernel1D r|
        ≤ ∫ r : ℝ, (S₁.indicator (1 : ℝ → ℝ) r + S₂.indicator (1 : ℝ → ℝ) r) :=
          integral_mono (((mollifiedBoxKernel1D_integrable hη0).sub boxKernel1D_integrable).norm)
            (hint1.add hint2) hle
    _ = (∫ r : ℝ, S₁.indicator (1 : ℝ → ℝ) r) + ∫ r : ℝ, S₂.indicator (1 : ℝ → ℝ) r :=
          integral_add hint1 hint2
    _ = (volume S₁).toReal + (volume S₂).toReal := by
          rw [integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Icc,
            measureReal_def, measureReal_def]
    _ = 4 * η := by
          simp only [S₁, S₂, Real.volume_Icc]
          rw [show (-1 / 2 + η) - (-1 / 2 - η) = 2 * η by ring,
            show (1 / 2 + η) - (1 / 2 - η) = 2 * η by ring,
            ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * η)]
          ring

end Step1MollifiedKernel

/-! ### Steps 2 & 3: Smooth solution $u_\eta$ and comparison function $\varphi_\eta$
(`main.tex:1880-2222`) -/

section Step2And3Solution

private abbrev CI := C(Icc (-1 : ℝ) 1, ℝ)

private def extI (v : CI) (z : ℝ) : ℝ := v (Set.projIcc (-1) 1 (by norm_num) z)

private theorem continuous_extI (v : CI) : Continuous (extI v) :=
  v.continuous.comp continuous_projIcc

private theorem extI_of_mem (v : CI) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    extI v z = v ⟨z, hz⟩ := by
  simp [extI, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hz]

private theorem norm_extI_le (v : CI) (z : ℝ) : |extI v z| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs, extI] using ContinuousMap.norm_coe_le_norm v _

private theorem abs_intervalIntegral_mul_extI_le {a b : ℝ} (hab : a ≤ b) {c : ℝ → ℝ}
    (hc0 : ∀ z ∈ Ioc a b, 0 ≤ c z) (hc1 : ∀ z ∈ Ioc a b, c z ≤ 1) (v : CI) :
    |∫ z in a..b, c z * extI v z| ≤ (b - a) * ‖v‖ := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := ‖v‖) (f := fun z ↦ c z * extI v z) fun z hz ↦ by
      rw [uIoc_of_le hab] at hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 z hz)]
      exact (mul_le_mul (hc1 z hz) (norm_extI_le v z) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hle
  exact hle

private def qEta (η r : ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - r)

private theorem hasDerivAt_qEta (η r : ℝ) :
    HasDerivAt (qEta η)
      (mollifiedBoxKernel1D η (1 + r) - mollifiedBoxKernel1D η (1 - r)) r := by
  have hc := (contDiff_mollifiedBoxKernel1D η).continuous
  have hfun : qEta η = fun x ↦
      (∫ s in (0 : ℝ)..(1 - x), mollifiedBoxKernel1D η s) -
        ∫ s in (0 : ℝ)..(-1 - x), mollifiedBoxKernel1D η s := by
    ext x
    rw [qEta, intervalIntegral.integral_comp_sub_right (mollifiedBoxKernel1D η) x]
    have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (-1 - x)) (hc.intervalIntegrable (-1 - x) (1 - x))
    linarith
  rw [hfun]
  have hsub_deriv : ∀ c : ℝ,
      HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(c - x), mollifiedBoxKernel1D η s)
        (-mollifiedBoxKernel1D η (c - r)) r := fun c ↦ by
    have ha := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 (c - r)) (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
    have hb : HasDerivAt (fun x : ℝ ↦ c - x) (-1) r := by
      simpa using (hasDerivAt_id' r).const_sub c
    exact (ha.comp r hb).congr_deriv (by ring)
  have heven : mollifiedBoxKernel1D η (-1 - r) = mollifiedBoxKernel1D η (1 + r) := by
    rw [show -1 - r = -(1 + r) by ring, mollifiedBoxKernel1D_neg]
  exact ((hsub_deriv 1).sub (hsub_deriv (-1))).congr_deriv (by rw [heven]; ring)

private theorem qEta_nonneg {η : ℝ} (hη : 0 < η) (r : ℝ) : 0 ≤ qEta η r :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ mollifiedBoxKernel1D_nonneg hη _

private theorem qEta_le_two {η : ℝ} (hη : 0 < η) (r : ℝ) : qEta η r ≤ 2 := by
  have hc := (contDiff_mollifiedBoxKernel1D η).continuous
  calc qEta η r ≤ ∫ _z in (-1 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous fun z ↦ mollifiedBoxKernel1D η (z - r)).intervalIntegrable _ _)
        intervalIntegrable_const fun _ _ ↦ mollifiedBoxKernel1D_le_one hη _
    _ = 2 := by norm_num

private theorem qEta_neg (η r : ℝ) : qEta η (-r) = qEta η r := by
  rw [qEta, qEta, ← integral_neg_symm]
  exact intervalIntegral.integral_congr fun z _ ↦ by
    rw [show -z - -r = -(z - r) by ring, mollifiedBoxKernel1D_neg]

private theorem hasDerivAt_convI (η : ℝ) (v : CI) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - r) * extI v z)
      (-∫ z in (-1 : ℝ)..1,
        (standardMollifier1D η (z - r₀ + 1 / 2) - standardMollifier1D η (z - r₀ - 1 / 2)) *
          extI v z) r₀ := by
  let dρ : ℝ → ℝ := fun x ↦
    standardMollifier1D η (x + 1 / 2) - standardMollifier1D η (x - 1 / 2)
  have hc_mol := (contDiff_standardMollifier1D η).continuous
  have hc_ker := (contDiff_mollifiedBoxKernel1D η).continuous
  have hc_v := continuous_extI v
  have hdρ_cont : Continuous dρ := by fun_prop
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -r₀ - 2 ≤ -r₀ + 2)) hdρ_cont.abs.continuousOn
  have hint_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (-1 : ℝ) 1))
    (F := fun r z ↦ mollifiedBoxKernel1D η (z - r) * extI v z)
    (F' := fun r z ↦ -dρ (z - r) * extI v z)
    (bound := fun _ ↦ |dρ x₀| * ‖v‖)
    (Metric.ball_mem_nhds r₀ zero_lt_one)
    (Filter.Eventually.of_forall fun r ↦
      ((hc_ker.comp (continuous_id.sub continuous_const)).mul hc_v).aestronglyMeasurable)
    (((hc_ker.comp (continuous_id.sub continuous_const)).mul hc_v).integrableOn_Ioc)
    (((hdρ_cont.comp (continuous_id.sub continuous_const)).neg.mul hc_v).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz r hr ↦ by
      have hball : |r - r₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hr
      have hzr : z - r ∈ Icc (-r₀ - 2) (-r₀ + 2) := by
        have := abs_lt.mp hball; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_mul (hx₀ hzr) (norm_extI_le v z) (abs_nonneg _) (abs_nonneg _))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun z _ r _ ↦ by
      have h2 : HasDerivAt (fun x : ℝ ↦ z - x) (-1) r := by
        simpa using (hasDerivAt_id' r).const_sub z
      exact (((hasDerivAt_mollifiedBoxKernel1D η (z - r)).comp r h2).mul_const
        (extI v z)).congr_deriv (by dsimp [dρ]; ring))
  have hdiff := hint_diff.2
  rw [show (fun r ↦ ∫ z in Ioc (-1 : ℝ) 1, mollifiedBoxKernel1D η (z - r) * extI v z) =
      fun r ↦ ∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - r) * extI v z from
        funext fun _ ↦ (intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)).symm,
    show (∫ z in Ioc (-1 : ℝ) 1, -dρ (z - r₀) * extI v z) =
      -∫ z in (-1 : ℝ)..1, dρ (z - r₀) * extI v z by
        rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hdiff
  exact hdiff

private theorem continuous_convI (η : ℝ) (v : CI) :
    Continuous (fun r : ℝ ↦ ∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - r) * extI v z) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_convI η v r).continuousAt

private def K_op {η : ℝ} (hη : 0 < η) : CI →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun r ↦ ∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - (r : ℝ)) * extI v z,
          (continuous_convI η v).comp continuous_subtype_val⟩
      map_add' := fun v w ↦ by
        ext r; have hc := (contDiff_mollifiedBoxKernel1D η).continuous
        have hv := continuous_extI v; have hw := continuous_extI w
        simpa [extI, mul_add] using intervalIntegral.integral_add
          ((by fun_prop : Continuous fun z ↦ mollifiedBoxKernel1D η (z -
            (r : ℝ)) * extI v z).intervalIntegrable (-1) 1)
          ((by fun_prop : Continuous fun z ↦ mollifiedBoxKernel1D η (z -
            (r : ℝ)) * extI w z).intervalIntegrable (-1) 1)
      map_smul' := fun c v ↦ by
        ext r; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by simp [extI]; ring }
    2 fun v ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg v))]
      intro r
      exact (abs_intervalIntegral_mul_extI_le (by norm_num : (-1 : ℝ) ≤ 1)
        (fun _ _ ↦ mollifiedBoxKernel1D_nonneg hη _) (fun _ _ ↦ mollifiedBoxKernel1D_le_one hη _)
        v).trans_eq (by ring)

private def Q_op {η : ℝ} (hη : 0 < η) : CI →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun r ↦ qEta η r * v r,
          ((continuous_iff_continuousAt.mpr fun r ↦
            (hasDerivAt_qEta η r).continuousAt).comp continuous_subtype_val).mul v.continuous⟩
      map_add' := fun _ _ ↦ by ext r; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext r; simp [smul_eq_mul]; ring }
    2 fun v ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg v))]
      intro r
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (qEta_nonneg hη _)]
      exact mul_le_mul (qEta_le_two hη _)
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v r)
        (abs_nonneg _) (by norm_num)

private def L_op {η : ℝ} (hη : 0 < η) : CI →L[ℝ] CI := K_op hη - Q_op hη

private theorem L_op_apply_eq_nonlocalOp {η : ℝ} (hη : 0 < η) (v : CI) (r : Icc (-1 : ℝ) 1) :
    L_op hη v r = nonlocalOp (Icc (-1 : ℝ) 1) (mollifiedBoxKernel1D η) (extI v) r := by
  have hc := (contDiff_mollifiedBoxKernel1D η).continuous
  have hv := continuous_extI v
  change (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - (r : ℝ)) * extI v z) -
      qEta η r * v r = _
  rw [qEta, nonlocalOp_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun z ↦ mollifiedBoxKernel1D η (z -
        (r : ℝ)) * extI v z).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun z ↦ mollifiedBoxKernel1D η (z -
        (r : ℝ)) * v r).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [extI_of_mem v r.2]; ring

private theorem hasDerivAt_exp_apply (A : CI →L[ℝ] CI) (v : CI) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) v) (A (NormedSpace.exp (t • A) v)) t :=
  (ContinuousLinearMap.apply ℝ CI v).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

private theorem exp_sub_Q_eq {η : ℝ} (hη : 0 < η) (A : CI →L[ℝ] CI) (v : CI) (t : ℝ) :
    NormedSpace.exp (t • (A - Q_op hη)) v =
      Real.exp (-2 * t) •
        NormedSpace.exp (t • (A + ((2 : ℝ) • ContinuousLinearMap.id ℝ CI - Q_op hη))) v := by
  let +nondep : NormedAlgebra ℚ (CI →L[ℝ] CI) := .restrictScalars ℚ ℝ _
  let P : CI →L[ℝ] CI := A + ((2 : ℝ) • ContinuousLinearMap.id ℝ CI - Q_op hη)
  have hsplit : t • (A - Q_op hη) = t • P + (-2 * t) • (1 : CI →L[ℝ] CI) := by
    ext w r
    simp only [P, smul_apply, add_apply, sub_apply, one_apply_eq_self, ContinuousLinearMap.coe_id',
      id_eq, ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        smul_eq_mul]
    ring
  rw [hsplit, NormedSpace.exp_add_of_commute
      (((Commute.one_right P).smul_left t).smul_right (-2 * t)),
    mul_apply_eq_comp, NormedSpace.exp_real_smul_one]
  exact map_smul (NormedSpace.exp (t • P)) (Real.exp (-2 * t)) v

private def f₀ : CI := ⟨fun r ↦ (r : ℝ) / 2, continuous_subtype_val.div_const 2⟩

private def u_core {η : ℝ} (hη : 0 < η) (t : ℝ) : CI := NormedSpace.exp (t • L_op hη) f₀

private theorem norm_u_core_le {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) :
    ‖u_core hη t‖ ≤ 1 / 2 := by
  let S : CI →L[ℝ] CI := K_op hη + ((2 : ℝ) • ContinuousLinearMap.id ℝ CI - Q_op hη)
  have hS : ‖S‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg v))]
    intro r
    have hc := (contDiff_mollifiedBoxKernel1D η).continuous
    have hv := continuous_extI v
    have h1 : |∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - (r : ℝ)) * extI v z| ≤
        qEta η r * ‖v‖ := by
      calc _ ≤ ∫ z in (-1 : ℝ)..1, |mollifiedBoxKernel1D η (z - (r : ℝ)) * extI v z| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - (r : ℝ)) * ‖v‖ :=
              intervalIntegral.integral_mono_on (by norm_num)
                ((by fun_prop : Continuous fun z ↦ |mollifiedBoxKernel1D η (z -
                  (r : ℝ)) * extI v z|).intervalIntegrable _ _)
                ((by fun_prop : Continuous fun z ↦ mollifiedBoxKernel1D η (z -
                  (r : ℝ)) * ‖v‖).intervalIntegrable _ _)
                fun z _ ↦ by
                  rw [abs_mul, abs_of_nonneg (mollifiedBoxKernel1D_nonneg hη _)]
                  exact mul_le_mul_of_nonneg_left (norm_extI_le v z)
                    (mollifiedBoxKernel1D_nonneg hη _)
        _ = qEta η r * ‖v‖ := intervalIntegral.integral_mul_const _ _
    have h2 : |(2 - qEta η r) * v r| ≤ (2 - qEta η r) * ‖v‖ := by
      rw [abs_mul, abs_of_nonneg (by linarith [qEta_le_two hη r])]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v r)
        (by linarith [qEta_le_two hη r])
    have happ : S v r =
        (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - (r : ℝ)) * extI v z) +
          (2 - qEta η r) * v r := by
      change K_op hη v r + (2 * v r - qEta η r * v r) = _; dsimp [K_op]; ring
    rw [happ, Real.norm_eq_abs]
    linarith [abs_add_le (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - (r : ℝ)) * extI v z)
      ((2 - qEta η r) * v r)]
  have hf0 : ‖f₀‖ ≤ 1 / 2 := by
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro r; change |(r : ℝ) / 2| ≤ 1 / 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_le.mpr r.2]
  rw [u_core, L_op, exp_sub_Q_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  have hexp : ‖NormedSpace.exp (t • S)‖ ≤ Real.exp (2 * t) := by
    refine (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le S t).trans ?_
    rw [Real.exp_le_exp, Real.norm_eq_abs, abs_of_nonneg ht]; nlinarith
  calc Real.exp (-2 * t) * ‖NormedSpace.exp (t • S) f₀‖
      ≤ Real.exp (-2 * t) * (‖NormedSpace.exp (t • S)‖ * ‖f₀‖) := by
        gcongr; exact (NormedSpace.exp (t • S)).le_opNorm f₀
    _ ≤ Real.exp (-2 * t) * (Real.exp (2 * t) * (1 / 2)) := by gcongr
    _ = 1 / 2 := by rw [← mul_assoc, ← Real.exp_add]; norm_num

/-! #### Spatial derivative semigroup $M_\eta$ and intertwining $L_\eta \circ J = J \circ M_\eta$ -/

private def J_op : CI →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        ⟨fun r ↦ ∫ z in (0 : ℝ)..(r : ℝ), extI h z,
          (intervalIntegral.continuous_primitive
            (fun a b ↦ (continuous_extI h).intervalIntegrable a b) 0).comp
            continuous_subtype_val⟩
      map_add' := fun h₁ h₂ ↦ by
        ext r
        simpa [extI] using intervalIntegral.integral_add
          ((continuous_extI h₁).intervalIntegrable 0 (r : ℝ))
          ((continuous_extI h₂).intervalIntegrable 0 (r : ℝ))
      map_smul' := fun c h ↦ by
        ext r; simp [extI, intervalIntegral.integral_const_mul] }
    1 fun h ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg h)]
      intro r
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (r : ℝ))
        (C := ‖h‖) (f := extI h) fun z _ ↦ by simpa [Real.norm_eq_abs] using norm_extI_le h z
      rw [Real.norm_eq_abs, sub_zero] at hle
      exact hle.trans (by nlinarith [abs_le.mpr r.2, norm_nonneg h])

private def B_val (η : ℝ) (h : CI) (r : ℝ) : ℝ :=
  (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - r) * extI h z) -
    mollifiedBoxKernel1D η (1 + r) * (∫ z in (-1 : ℝ)..r, extI h z) -
    mollifiedBoxKernel1D η (1 - r) * (∫ z in r..1, extI h z)

private theorem B_val_eq_split (η : ℝ) (h : CI) (r : ℝ) :
    B_val η h r =
      (∫ z in (-1 : ℝ)..r,
          (mollifiedBoxKernel1D η (z - r) - mollifiedBoxKernel1D η (1 + r)) * extI h z) +
        ∫ z in r..1,
          (mollifiedBoxKernel1D η (z - r) - mollifiedBoxKernel1D η (1 - r)) * extI h z := by
  have hc := (contDiff_mollifiedBoxKernel1D η).continuous
  have hh := continuous_extI h
  have hf1 : ∀ a b, IntervalIntegrable
      (fun z ↦ mollifiedBoxKernel1D η (z - r) * extI h z) volume a b :=
    fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf1 (-1) r) (hf1 r 1)
  have hrew : ∀ (a b c : ℝ),
      (∫ z in a..b, (mollifiedBoxKernel1D η (z - r) - c) * extI h z) =
        (∫ z in a..b, mollifiedBoxKernel1D η (z - r) * extI h z) - c * ∫ z in a..b, extI h z := by
    intro a b c
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hf1 a b) ((hh.intervalIntegrable a b).const_mul c)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [B_val, ← hsplit, hrew (-1) r _, hrew r 1 _]; ring

private theorem continuous_B_val (η : ℝ) (h : CI) : Continuous (B_val η h) := by
  have hc := (contDiff_mollifiedBoxKernel1D η).continuous
  have hint : ∀ a b, IntervalIntegrable (extI h) volume a b :=
    fun a b ↦ (continuous_extI h).intervalIntegrable a b
  have h1 : Continuous (fun r : ℝ ↦ ∫ z in (-1 : ℝ)..r, extI h z) :=
    intervalIntegral.continuous_primitive hint (-1)
  have h2 : Continuous (fun r : ℝ ↦ ∫ z in r..1, extI h z) := by
    rw [show (fun r : ℝ ↦ ∫ z in r..1, extI h z) =
        fun r ↦ (∫ z in (-1 : ℝ)..1, extI h z) - ∫ z in (-1 : ℝ)..r, extI h z from
      funext fun r ↦ by
        have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hint (-1) r) (hint r 1)
        linarith]
    exact continuous_const.sub h1
  have hconv := continuous_convI η h
  unfold B_val; fun_prop

private theorem B_coeff_nonneg_left {η : ℝ} (hη : 0 < η) {r z : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) r) :
    0 ≤ mollifiedBoxKernel1D η (z - r) - mollifiedBoxKernel1D η (1 + r) :=
  sub_nonneg.mpr ((mollifiedBoxKernel1D_radial hη).antitone_norm (by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith [hz.2]),
      abs_of_nonneg (by linarith [hr.1])]; linarith [hz.1]))

private theorem B_coeff_nonneg_right {η : ℝ} (hη : 0 < η) {r z : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc r 1) :
    0 ≤ mollifiedBoxKernel1D η (z - r) - mollifiedBoxKernel1D η (1 - r) :=
  sub_nonneg.mpr ((mollifiedBoxKernel1D_radial hη).antitone_norm (by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hz.1]),
      abs_of_nonneg (by linarith [hr.2])]; linarith [hz.2]))

private def B_op {η : ℝ} (hη : 0 < η) : CI →L[ℝ] CI :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun r ↦ B_val η h r, (continuous_B_val η h).comp continuous_subtype_val⟩
      map_add' := fun h₁ h₂ ↦ by
        ext r; have hh1 := continuous_extI h₁; have hh2 := continuous_extI h₂
        have hk : K_op hη (h₁ + h₂) r = K_op hη h₁ r + K_op hη h₂ r := by rw [map_add]; rfl
        have hext : extI (h₁ + h₂) = fun z ↦ extI h₁ z + extI h₂ z := rfl
        change K_op hη (h₁ + h₂) r - _ - _ = (K_op hη h₁ r - _ - _) + (K_op hη h₂ r - _ - _)
        rw [hk, hext, intervalIntegral.integral_add (hh1.intervalIntegrable _ _)
            (hh2.intervalIntegrable _ _),
          intervalIntegral.integral_add (hh1.intervalIntegrable _ _) (hh2.intervalIntegrable _ _)]
        ring
      map_smul' := fun c h ↦ by
        ext r
        have hk : K_op hη (c • h) r = c * K_op hη h r := by rw [map_smul]; rfl
        have hext : extI (c • h) = fun z ↦ c * extI h z := rfl
        change K_op hη (c • h) r - _ - _ = c * (K_op hη h r - _ - _)
        rw [hk, hext, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring }
    2 fun h ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg h))]
      intro r
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Real.norm_eq_abs,
        B_val_eq_split]
      have hL := abs_intervalIntegral_mul_extI_le r.2.1
        (fun z hz ↦ B_coeff_nonneg_left hη r.2 ⟨hz.1.le, hz.2⟩)
        (fun z _ ↦ by linarith [mollifiedBoxKernel1D_le_one hη (z - (r : ℝ)),
          mollifiedBoxKernel1D_nonneg hη (1 + (r : ℝ))]) h
      have hR := abs_intervalIntegral_mul_extI_le r.2.2
        (fun z hz ↦ B_coeff_nonneg_right hη r.2 ⟨hz.1.le, hz.2⟩)
        (fun z _ ↦ by linarith [mollifiedBoxKernel1D_le_one hη (z - (r : ℝ)),
          mollifiedBoxKernel1D_nonneg hη (1 - (r : ℝ))]) h
      linarith [abs_add_le
        (∫ z in (-1 : ℝ)..(r : ℝ),
          (mollifiedBoxKernel1D η (z - (r : ℝ)) - mollifiedBoxKernel1D η (1 + (r : ℝ))) * extI h z)
        (∫ z in (r : ℝ)..1,
          (mollifiedBoxKernel1D η (z - (r : ℝ)) - mollifiedBoxKernel1D η (1 - (r : ℝ))) * extI h z)]

private theorem B_op_nonneg {η : ℝ} (hη : 0 < η) {h : CI} (hh : ∀ r, 0 ≤ h r)
    (r : Icc (-1 : ℝ) 1) : 0 ≤ B_op hη h r := by
  change 0 ≤ B_val η h r; rw [B_val_eq_split]
  exact add_nonneg
    (intervalIntegral.integral_nonneg r.2.1 fun _ hz ↦ mul_nonneg (B_coeff_nonneg_left hη r.2 hz)
      (hh _))
    (intervalIntegral.integral_nonneg r.2.2 fun _ hz ↦ mul_nonneg (B_coeff_nonneg_right hη r.2 hz)
      (hh _))

private def M_op {η : ℝ} (hη : 0 < η) : CI →L[ℝ] CI := B_op hη - Q_op hη

private def h₀ : CI := ⟨fun _ ↦ (1 / 2 : ℝ), continuous_const⟩

private def g_core {η : ℝ} (hη : 0 < η) (t : ℝ) : CI := NormedSpace.exp (t • M_op hη) h₀

private def evalAtH0 (r : Icc (-1 : ℝ) 1) : (CI →L[ℝ] CI) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (A h₀) r, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ‖h₀‖ fun A ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have h1 : |(A h₀) r| ≤ ‖A h₀‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (A h₀) r
      exact h1.trans ((A.le_opNorm h₀).trans_eq (mul_comm _ _))

private theorem g_core_nonneg {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) (r : Icc (-1 : ℝ) 1) :
    0 ≤ g_core hη t r := by
  let +nondep : NormedAlgebra ℚ (CI →L[ℝ] CI) := .restrictScalars ℚ ℝ _
  let P : CI →L[ℝ] CI := B_op hη + ((2 : ℝ) • ContinuousLinearMap.id ℝ CI - Q_op hη)
  have hP_nn : ∀ (n : ℕ) (h : CI), (∀ s, 0 ≤ h s) → ∀ s, 0 ≤ ((P ^ n) h) s := by
    intro n; induction n with
    | zero => intro h hh s; rw [pow_zero]; exact hh s
    | succ k ih =>
        intro h hh s; rw [pow_succ, mul_apply_eq_comp]
        refine ih (P h) (fun u ↦ ?_) s
        rw [show P h u = B_op hη h u + (2 - qEta η u) * h u by
          change B_op hη h u + (2 * h u - qEta η u * h u) = _; ring]
        exact add_nonneg (B_op_nonneg hη hh u)
          (mul_nonneg (by linarith [qEta_le_two hη u]) (hh u))
  rw [g_core, M_op, exp_sub_Q_eq, ContinuousMap.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • P) ^ n) (NormedSpace.exp (t • P)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • P)
  refine HasSum.nonneg (fun n ↦ ?_) (hsum.map (evalAtH0 r) (evalAtH0 r).continuous)
  simp only [Function.comp_apply, evalAtH0, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_pow]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg ht n) (hP_nn n h₀ (fun _ ↦ by norm_num [h₀]) r))

private theorem g_core_ge_exp {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : 0 ≤ t) (r : Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) * Real.exp (-qEta η r * t) ≤ g_core hη t r := by
  let evr : CI →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ r
  have hy : ∀ s : ℝ, HasDerivAt (fun τ ↦ g_core hη τ r)
      (B_op hη (g_core hη s) r - qEta η r * g_core hη s r) s := fun s ↦
    (evr.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_apply (M_op hη) h₀ s)).congr_deriv rfl
  have hw : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (qEta η r * τ) * g_core hη τ r)
      (Real.exp (qEta η r * s) * B_op hη (g_core hη s) r) s := fun s ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (qEta η r * τ))
        (Real.exp (qEta η r * s) * qEta η r) s :=
      (by simpa using (hasDerivAt_id' s).const_mul (qEta η r) :
        HasDerivAt (fun τ ↦ qEta η r * τ) (qEta η r) s).exp
    exact (hexp.mul (hy s)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun τ ↦ Real.exp (qEta η r * τ) * g_core hη τ r) (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hw s).continuousAt).continuousOn
      (fun s _ ↦ (hw s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [(hw s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (B_op_nonneg hη (g_core_nonneg hη hs.le) r)
  have h0 : g_core hη 0 r = 1 / 2 := by simp [g_core, h₀]
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp only at hle
  rw [mul_zero, Real.exp_zero, one_mul, h0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-qEta η r * t)).le
  have hcancel : Real.exp (-qEta η r * t) * (Real.exp (qEta η r * t) * g_core hη t r) =
      g_core hη t r := by
    rw [← mul_assoc, ← Real.exp_add, show -qEta η r * t + qEta η r * t = 0 by ring,
      Real.exp_zero, one_mul]
  rw [hcancel, mul_comm] at hmul; exact hmul

private def IsEvenCI (h : CI) : Prop :=
  ∀ r : Icc (-1 : ℝ) 1, h ⟨-(r : ℝ), by linarith [r.2.2], by linarith [r.2.1]⟩ = h r

private theorem extI_neg_of_even {h : CI} (he : IsEvenCI h) (z : ℝ) : extI h (-z) = extI h z := by
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · rw [extI_of_mem h ⟨by linarith [hz.2], by linarith [hz.1]⟩, extI_of_mem h hz]; exact he ⟨z, hz⟩
  · rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with hlt | hgt
    · simp only [extI, Set.projIcc_of_le_left _ hlt.le,
        Set.projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ -z)]
      exact (he ⟨1, by norm_num⟩).symm
    · simp only [extI, Set.projIcc_of_right_le _ hgt.le,
        Set.projIcc_of_le_left _ (by linarith : -z ≤ -1)]
      exact he ⟨1, by norm_num⟩

private theorem isEvenCI_M_op {η : ℝ} (hη : 0 < η) {h : CI} (he : IsEvenCI h) :
    IsEvenCI (M_op hη h) := by
  intro r
  change B_val η h (-(r : ℝ)) - qEta η (-(r : ℝ)) * h ⟨-(r : ℝ), _⟩ =
    B_val η h (r : ℝ) - qEta η (r : ℝ) * h r
  rw [qEta_neg, he r, B_val, B_val]
  have hconv : (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - -(r : ℝ)) * extI h z) =
      ∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - (r : ℝ)) * extI h z := by
    rw [← integral_neg_symm]
    exact intervalIntegral.integral_congr fun z _ ↦ by
      rw [show -z - -(r : ℝ) = -(z - (r : ℝ)) by ring, mollifiedBoxKernel1D_neg,
        extI_neg_of_even he]
  have hleft : (∫ z in (-1 : ℝ)..(-(r : ℝ)), extI h z) = ∫ z in (r : ℝ)..1, extI h z := by
    rw [integral_even_bounds (extI_neg_of_even he)]; congr 1 <;> ring
  have hright : (∫ z in (-(r : ℝ))..1, extI h z) = ∫ z in (-1 : ℝ)..(r : ℝ), extI h z := by
    rw [integral_even_bounds (extI_neg_of_even he)]; congr 1; ring
  rw [hconv, hleft, hright, show (1 : ℝ) + -(r : ℝ) = 1 - (r : ℝ) by ring,
    show (1 : ℝ) - -(r : ℝ) = 1 + (r : ℝ) by ring]
  ring

private theorem isEvenCI_M_op_pow {η : ℝ} (hη : 0 < η) (n : ℕ) {h : CI} (he : IsEvenCI h) :
    IsEvenCI ((M_op hη ^ n) h) := by
  induction n generalizing h with
  | zero => rw [pow_zero]; exact he
  | succ k ih => rw [pow_succ, mul_apply_eq_comp]; exact ih (isEvenCI_M_op hη he)

private theorem isEvenCI_g_core {η : ℝ} (hη : 0 < η) (t : ℝ) : IsEvenCI (g_core hη t) := by
  let +nondep : NormedAlgebra ℚ (CI →L[ℝ] CI) := .restrictScalars ℚ ℝ _
  intro r
  let nr : Icc (-1 : ℝ) 1 := ⟨-(r : ℝ), by linarith [r.2.2], by linarith [r.2.1]⟩
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • M_op hη) ^ n)
      (NormedSpace.exp (t • M_op hη)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • M_op hη)
  refine (hsum.map (evalAtH0 nr) (evalAtH0 nr).continuous).unique
    ((hsum.map (evalAtH0 r) (evalAtH0 r).continuous).congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, evalAtH0, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_pow]
  congr 2
  exact isEvenCI_M_op_pow hη n (fun _ ↦ rfl) r

/-- Key intertwining identity: $L_\eta(J h) = J(M_\eta h)$ for even $h \in C([-1, 1], \mathbb{R})$
(the integration-by-parts step of `main.tex:2017-2100`). -/
private theorem L_op_J_op_eq_J_op_M_op {η : ℝ} (hη : 0 < η) {h : CI} (he : IsEvenCI h) :
    L_op hη (J_op h) = J_op (M_op hη h) := by
  let vtilde : ℝ → ℝ := fun r ↦ ∫ z in (0 : ℝ)..r, extI h z
  have hv_deriv : ∀ r : ℝ, HasDerivAt vtilde (extI h r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right ((continuous_extI h).intervalIntegrable 0 r)
      ((continuous_extI h).stronglyMeasurableAtFilter volume _) (continuous_extI h).continuousAt
  have hv_eq : ∀ z ∈ Icc (-1 : ℝ) 1, extI (J_op h) z = vtilde z := fun z hz ↦ by
    rw [extI_of_mem (J_op h) hz]; rfl
  let F : ℝ → ℝ := fun r ↦
    (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - r) * extI (J_op h) z) - qEta η r * vtilde r
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (B_val η h r - qEta η r * extI h r) r := fun r ↦ by
    have h1 := hasDerivAt_convI η (J_op h) r
    have h2 : HasDerivAt (fun x ↦ qEta η x * vtilde x)
        ((mollifiedBoxKernel1D η (1 + r) - mollifiedBoxKernel1D η (1 - r)) * vtilde r +
          qEta η r * extI h r) r := (hasDerivAt_qEta η r).mul (hv_deriv r)
    have hibp :
        -∫ z in (-1 : ℝ)..1,
            (standardMollifier1D η (z - r + 1 / 2) - standardMollifier1D η (z - r - 1 / 2)) *
              extI (J_op h) z =
          (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - r) * extI h z) -
            mollifiedBoxKernel1D η (1 - r) * vtilde 1 +
            mollifiedBoxKernel1D η (1 + r) * vtilde (-1) := by
      have hcongr :
          (∫ z in (-1 : ℝ)..1,
              (standardMollifier1D η (z - r + 1 / 2) - standardMollifier1D η (z - r - 1 / 2)) *
                extI (J_op h) z) =
            ∫ z in (-1 : ℝ)..1,
              (standardMollifier1D η (z - r + 1 / 2) - standardMollifier1D η (z - r - 1 / 2)) *
                vtilde z :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz; rw [hv_eq z hz]
      rw [hcongr]
      have hc_ker := (contDiff_mollifiedBoxKernel1D η).continuous
      have hc_mol := (contDiff_standardMollifier1D η).continuous
      have hc_h := continuous_extI h
      have hc_vt : Continuous vtilde :=
        intervalIntegral.continuous_primitive (fun a b ↦ hc_h.intervalIntegrable a b) 0
      have hi1 : IntervalIntegrable (fun z ↦ (standardMollifier1D η (z - r + 1 / 2) -
          standardMollifier1D η (z - r - 1 / 2)) * vtilde z) volume (-1) 1 :=
        (by fun_prop : Continuous fun z ↦ (standardMollifier1D η (z - r + 1 / 2) -
          standardMollifier1D η (z - r - 1 / 2)) * vtilde z).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun z ↦ mollifiedBoxKernel1D η (z - r) * extI h z)
          volume (-1) 1 :=
        (by fun_prop : Continuous fun z ↦ mollifiedBoxKernel1D η (z -
          r) * extI h z).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w ↦
          mollifiedBoxKernel1D η (w - r) * vtilde w) (fun z _ ↦ by
        have hker : HasDerivAt (fun w ↦ mollifiedBoxKernel1D η (w - r))
            (standardMollifier1D η (z - r + 1 / 2) - standardMollifier1D η (z - r - 1 / 2)) z := by
          have hc := ((hasDerivAt_mollifiedBoxKernel1D η (z - r)).comp z
            ((hasDerivAt_id' z).sub_const r)).congr_deriv (mul_one _)
          exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        exact hker.mul (hv_deriv z)) (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2,
        show mollifiedBoxKernel1D η (-1 - r) = mollifiedBoxKernel1D η (1 + r) by
          rw [show -1 - r = -(1 + r) by ring, mollifiedBoxKernel1D_neg]] at hftc
      linarith
    have hi : ∀ a b, IntervalIntegrable (extI h) volume a b :=
      fun a b ↦ (continuous_extI h).intervalIntegrable a b
    have hv1 : vtilde 1 - vtilde r = ∫ z in r..1, extI h z := by
      have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hi 0 r) (hi r 1)
      linarith
    have hvm1 : vtilde r - vtilde (-1) = ∫ z in (-1 : ℝ)..r, extI h z := by
      have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hi (-1) 0) (hi 0 r)
      have := intervalIntegral.integral_symm (μ := volume) (f := extI h) (a := (0 : ℝ)) (b := -1)
      dsimp [vtilde]; linarith
    refine ((h1.sub h2).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hibp]; dsimp only [B_val]; rw [← hv1, ← hvm1]; ring
  have hF0 : F 0 = 0 := by
    have hvodd : ∀ z : ℝ, vtilde (-z) = -vtilde z := fun z ↦ by
      dsimp [vtilde]
      rw [integral_even_bounds (extI_neg_of_even he), neg_neg, neg_zero,
        intervalIntegral.integral_symm]
    have hcongr : (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (z - 0) * extI (J_op h) z) =
        ∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η z * vtilde z :=
      intervalIntegral.integral_congr fun z hz ↦ by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz; rw [sub_zero, hv_eq z hz]
    have hneg := integral_neg_symm (fun z ↦ mollifiedBoxKernel1D η z * vtilde z)
    have hneg2 : (∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η (-z) * vtilde (-z)) =
        -(∫ z in (-1 : ℝ)..1, mollifiedBoxKernel1D η z * vtilde z) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun z _ ↦ by
        rw [mollifiedBoxKernel1D_neg, hvodd]; ring
    dsimp [F]; rw [hcongr]
    simp only [vtilde, intervalIntegral.integral_same, mul_zero, sub_zero]; linarith
  ext r
  have hcont : Continuous (fun z ↦ B_val η h z - qEta η z * extI h z) :=
    (continuous_B_val η h).sub
      ((continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_qEta η z).continuousAt).mul
        (continuous_extI h))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ ↦ hF_deriv z) (hcont.intervalIntegrable 0 (r : ℝ))
  rw [hF0, sub_zero] at hftc
  have hrhs : J_op (M_op hη h) r =
      ∫ z in (0 : ℝ)..(r : ℝ), (B_val η h z - qEta η z * extI h z) := by
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    have hzI : z ∈ Icc (-1 : ℝ) 1 := by
      rcases le_total 0 (r : ℝ) with hr0 | hr0
      · rw [uIcc_of_le hr0] at hz; exact ⟨by linarith [hz.1], hz.2.trans r.2.2⟩
      · rw [uIcc_of_ge hr0] at hz; exact ⟨r.2.1.trans hz.1, by linarith [hz.2]⟩
    rw [extI_of_mem (M_op hη h) hzI]
    change B_val η h z - qEta η z * h ⟨z, hzI⟩ = _
    rw [extI_of_mem h hzI]
  exact hftc.symm.trans hrhs.symm

private theorem u_core_eq_J_op_g_core {η : ℝ} (hη : 0 < η) (t : ℝ) :
    u_core hη t = J_op (g_core hη t) := by
  let +nondep : NormedAlgebra ℚ (CI →L[ℝ] CI) := .restrictScalars ℚ ℝ _
  have hpow : ∀ n : ℕ, (L_op hη ^ n) f₀ = J_op ((M_op hη ^ n) h₀) := by
    intro n; induction n with
    | zero =>
        ext r; simp only [pow_zero, one_apply_eq_self]
        change (r : ℝ) / 2 = ∫ _z in (0 : ℝ)..(r : ℝ), (1 / 2 : ℝ)
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    | succ k ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
        exact L_op_J_op_eq_J_op_M_op hη (isEvenCI_M_op_pow hη k fun _ ↦ rfl)
  have hsumL := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • L_op hη)).map
    (ContinuousLinearMap.apply ℝ CI f₀) (ContinuousLinearMap.apply ℝ CI f₀).continuous
  have hsumM := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • M_op hη)).map
    (ContinuousLinearMap.apply ℝ CI h₀) (ContinuousLinearMap.apply ℝ CI h₀).continuous
  refine hsumL.unique ((hsumM.map J_op J_op.continuous).congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, NormedSpace.expSeries_apply_eq, ContinuousLinearMap.apply_apply,
    map_smul, smul_pow]
  rw [hpow n]

/-- Smooth solution $u_\eta(r, t)$ of $(u_\eta)_t = L_I^\eta u_\eta$ on $I = [-1, 1]$ with initial
datum $u_\eta(r, 0) = r / 2$ (extended constantly outside $I$; `main.tex:1888`). -/
def regional1DSmoothSol (η r t : ℝ) : ℝ :=
  if hη : 0 < η then extI (u_core hη t) r else 0

/-- Comparison function $\varphi_\eta(r, t) = u_\eta(\min(r, 1), t)$ for $r \ge 0$
(`main.tex:2145`). -/
def regional1DSmoothPhi (η r t : ℝ) : ℝ :=
  if r ≤ 1 then regional1DSmoothSol η r t else regional1DSmoothSol η 1 t

private theorem regional1DSmoothSol_of_pos {η : ℝ} (hη : 0 < η) (r t : ℝ) :
    regional1DSmoothSol η r t = extI (u_core hη t) r := by
  simp [regional1DSmoothSol, hη]

/-- Initial condition $u_\eta(r, 0) = r / 2$ for $r \in [-1, 1]$. -/
theorem regional1DSmoothSol_zero {η : ℝ} (hη : 0 < η) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    regional1DSmoothSol η r 0 = r / 2 := by
  simp [regional1DSmoothSol_of_pos hη, u_core, extI_of_mem _ hr, f₀]

/-- Evolution equation $(u_\eta)_t(r, t) = (L_I^\eta u_\eta)(r, t)$ for $r \in [-1, 1]$ and
all $t \in \mathbb{R}$. -/
theorem hasDerivAt_regional1DSmoothSol {η : ℝ} (hη : 0 < η) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1)
    (t : ℝ) :
    HasDerivAt (regional1DSmoothSol η r)
      (nonlocalOp (Icc (-1 : ℝ) 1) (mollifiedBoxKernel1D η)
        (fun z ↦ regional1DSmoothSol η z t) r) t := by
  rw [show regional1DSmoothSol η r = fun τ ↦ u_core hη τ ⟨r, hr⟩ from
    funext fun τ ↦ by rw [regional1DSmoothSol_of_pos hη, extI_of_mem _ hr]]
  refine ((ContinuousMap.evalCLM ℝ ⟨r, hr⟩).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_apply (L_op hη) f₀ t)).congr_deriv ?_
  change L_op hη (u_core hη t) ⟨r, hr⟩ = _
  rw [L_op_apply_eq_nonlocalOp,
    show (fun z ↦ regional1DSmoothSol η z t) = extI (u_core hη t) from
      funext fun z ↦ regional1DSmoothSol_of_pos hη z t]

/-- Uniform sup-norm bound $|u_\eta(r, t)| \le 1 / 2 < 1$ for $\eta > 0$, all
$r \in \mathbb{R}$, and $t \ge 0$. -/
theorem abs_regional1DSmoothSol_le {η : ℝ} (hη : 0 < η) {r : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    |regional1DSmoothSol η r t| ≤ 1 / 2 := by
  rw [regional1DSmoothSol_of_pos hη]
  exact (norm_extI_le (u_core hη t) r).trans (norm_u_core_le hη ht)

/-- Oddness preservation $u_\eta(-r, t) = -u_\eta(r, t)$ for $r \in [-1, 1]$. -/
theorem regional1DSmoothSol_neg {η : ℝ} (hη : 0 < η) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    regional1DSmoothSol η (-r) t = -regional1DSmoothSol η r t := by
  have hnr : -r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [regional1DSmoothSol_of_pos hη, regional1DSmoothSol_of_pos hη,
    extI_of_mem _ hnr, extI_of_mem _ hr, u_core_eq_J_op_g_core]
  change (∫ z in (0 : ℝ)..(-r), extI (g_core hη t) z) = -∫ z in (0 : ℝ)..r, extI (g_core hη t) z
  rw [integral_even_bounds (extI_neg_of_even (isEvenCI_g_core hη t)), neg_neg, neg_zero,
    intervalIntegral.integral_symm]

/-- Vanishing at the origin $u_\eta(0, t) = 0$. -/
theorem regional1DSmoothSol_apply_zero {η : ℝ} (hη : 0 < η) (t : ℝ) :
    regional1DSmoothSol η 0 t = 0 := by
  have h := regional1DSmoothSol_neg hη (r := 0) (by norm_num) t
  simp only [neg_zero] at h; linarith

/-- Strict spatial monotonicity: $(u_\eta)_r(r, t) \ge \frac{1}{2} e^{-q_\eta(r) t} > 0$ for
$r \in [-1, 1]$ and $t \ge 0$. -/
theorem regional1DSmoothSol_hasDerivWithinAt_pos {η : ℝ} (hη : 0 < η)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d, (1 / 2 : ℝ) * Real.exp (-(∫ z in Icc (-1 : ℝ) 1, mollifiedBoxKernel1D η (z - r)) * t) ≤ d ∧
      HasDerivWithinAt (fun s ↦ regional1DSmoothSol η s t) d (Icc (-1 : ℝ) 1) r := by
  refine ⟨g_core hη t ⟨r, hr⟩, ?_, ?_⟩
  · rw [show (∫ z in Icc (-1 : ℝ) 1, mollifiedBoxKernel1D η (z - r)) = qEta η r by
      rw [qEta, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Icc_eq_integral_Ioc]]
    exact g_core_ge_exp hη ht ⟨r, hr⟩
  · have hderiv := intervalIntegral.integral_hasDerivAt_right
      ((continuous_extI (g_core hη t)).intervalIntegrable 0 r)
      ((continuous_extI (g_core hη t)).stronglyMeasurableAtFilter volume _)
      (continuous_extI (g_core hη t)).continuousAt
    rw [extI_of_mem _ hr] at hderiv
    refine hderiv.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
    · rw [regional1DSmoothSol_of_pos hη, extI_of_mem _ hs, u_core_eq_J_op_g_core]; rfl
    · rw [regional1DSmoothSol_of_pos hη, extI_of_mem _ hr, u_core_eq_J_op_g_core]; rfl

private theorem continuous_uncurry_regional1DSmoothSol {η : ℝ} (hη : 0 < η) :
    Continuous (Function.uncurry (regional1DSmoothSol η)) := by
  rw [show Function.uncurry (regional1DSmoothSol η) =
      fun p : ℝ × ℝ ↦ u_core hη p.2 (Set.projIcc (-1 : ℝ) 1 (by norm_num) p.1) from
        funext fun ⟨r, t⟩ ↦ regional1DSmoothSol_of_pos hη r t]
  have hcu : Continuous (u_core hη) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_apply (L_op hη) f₀ t).continuousAt
  exact Continuous.eval (hcu.comp continuous_snd) (continuous_projIcc.comp continuous_fst)

private theorem regional1DSmoothSol_nonneg_of_nonneg {η : ℝ} (hη : 0 < η)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ regional1DSmoothSol η r t := by
  rw [regional1DSmoothSol_of_pos hη, extI_of_mem _ ⟨by linarith [hr.1], hr.2⟩,
    u_core_eq_J_op_g_core]
  exact intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ g_core_nonneg hη ht _

/-- For every $\eta > 0$, the pair $(u_\eta, \varphi_\eta)$ satisfies every hypothesis of
`Regional1DConjectureHyp 2 (mollifiedBoxKernel1D η)`. -/
theorem regional1DSmooth_conjectureHyp {η : ℝ} (hη : 0 < η) :
    Regional1DConjectureHyp 2 (mollifiedBoxKernel1D η)
      (regional1DSmoothSol η) (regional1DSmoothPhi η) := by
  have hI : Icc (-(2 : ℝ) / 2) (2 / 2) = Icc (-1 : ℝ) 1 := by norm_num
  have hhalf : (2 : ℝ) / 2 = 1 := by norm_num
  have hcont_phi0 : ∀ t : ℝ, ContinuousWithinAt (fun r ↦ regional1DSmoothPhi η r t) (Ici 0) 0 :=
    fun t ↦ by
      have hcu : Continuous (fun r ↦ regional1DSmoothSol η r t) :=
        (continuous_uncurry_regional1DSmoothSol hη).comp (continuous_id.prodMk continuous_const)
      have hev : (fun r ↦ regional1DSmoothPhi η r t) =ᶠ[𝓝 (0 : ℝ)]
          fun r ↦ regional1DSmoothSol η r t := by
        filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with r hr
        simp [regional1DSmoothPhi, hr.le]
      exact (hcu.continuousAt.congr hev.symm).continuousWithinAt
  have hphi_nn : ∀ r ≥ 0, ∀ t ≥ 0, 0 ≤ regional1DSmoothPhi η r t := fun r hr t ht ↦ by
    rw [regional1DSmoothPhi]; split_ifs with h1
    · exact regional1DSmoothSol_nonneg_of_nonneg hη ⟨hr, h1⟩ ht
    · exact regional1DSmoothSol_nonneg_of_nonneg hη ⟨zero_le_one, le_rfl⟩ ht
  rw [regional1DConjectureHyp_iff]; dsimp only; rw [hI, hhalf]
  refine ⟨by norm_num, mollifiedBoxKernel1D_radial hη, mollifiedBoxKernel1D_integrable hη,
    mollifiedBoxKernel1D_tendsto_cocompact hη,
    (continuous_uncurry_regional1DSmoothSol hη).continuousOn,
    ⟨1 / 2, by norm_num, fun _ _ _ ht ↦ abs_regional1DSmoothSol_le hη ht⟩,
    fun x hx t _ ↦ hasDerivAt_regional1DSmoothSol hη hx t,
    (continuous_uncurry_regional1DSmoothSol hη).continuousOn.congr fun p hp ↦ by
      simp [Function.uncurry, regional1DSmoothPhi, hp.1.2],
    hphi_nn, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨by simp [regional1DSmoothPhi, regional1DSmoothSol_apply_zero hη], hcont_phi0 t,
      fun r hr ↦ ?_⟩
    obtain ⟨d, hd_ge, hd⟩ :=
      regional1DSmoothSol_hasDerivWithinAt_pos hη ⟨by linarith [hr.1], hr.2⟩ ht
    have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
    exact ⟨d, lt_of_lt_of_le (by positivity) hd_ge,
      (hd.mono hsub).congr (fun s hs ↦ by simp [regional1DSmoothPhi, hs.2])
        (by simp [regional1DSmoothPhi, hr.2])⟩
  · rw [isModulusOfContinuity_iff]
    refine ⟨hcont_phi0 0, by simp [regional1DSmoothPhi, regional1DSmoothSol_apply_zero hη],
      fun r hr ↦ hphi_nn r hr 0 le_rfl, fun x hx y hy ↦ ?_⟩
    rw [regional1DSmoothSol_zero hη hx, regional1DSmoothSol_zero hη hy]
    have habs : |y - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    have hdist : ‖y - x‖ / 2 ≤ 1 := by rw [Real.norm_eq_abs]; linarith
    rw [regional1DSmoothPhi, ite_eq_left_iff.mpr fun h ↦ (h hdist).elim,
      regional1DSmoothSol_zero hη ⟨by linarith [norm_nonneg (y - x)], hdist⟩, Real.norm_eq_abs,
      show y / 2 - x / 2 = (y - x) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · intro r hr t _
    refine ⟨nonlocalOp (Icc (-1 : ℝ) 1) (mollifiedBoxKernel1D η)
      (fun z ↦ regional1DSmoothSol η z t) r, ?_, le_of_eq ?_⟩
    · rw [show (fun τ ↦ regional1DSmoothPhi η r τ) = regional1DSmoothSol η r from
        funext fun τ ↦ by simp [regional1DSmoothPhi, hr.2]]
      exact hasDerivAt_regional1DSmoothSol hη ⟨by linarith [hr.1], hr.2⟩ t
    · rw [nonlocalOp_def, nonlocalOp_def]
      refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
      have hodd_z : oddExtension (fun s ↦ regional1DSmoothPhi η s t) z =
          regional1DSmoothSol η z t := by
        rcases le_total 0 z with hz0 | hz0
        · rw [oddExtension_of_nonneg _ hz0, regional1DSmoothPhi,
            ite_eq_left_iff.mpr fun h ↦ (h hz.2).elim]
        · rcases eq_or_lt_of_le hz0 with rfl | hlt
          · simp [regional1DSmoothPhi]
          · rw [oddExtension_of_neg _ hlt, regional1DSmoothPhi,
              ite_eq_left_iff.mpr fun h ↦ (h (by linarith [hz.1])).elim,
              regional1DSmoothSol_neg hη hz, neg_neg]
      have hodd_r : oddExtension (fun s ↦ regional1DSmoothPhi η s t) r =
          regional1DSmoothSol η r t := by
        rw [oddExtension_of_nonneg _ hr.1.le, regional1DSmoothPhi,
          ite_eq_left_iff.mpr fun h ↦ (h hr.2).elim]
      rw [hodd_z, hodd_r]

end Step2And3Solution

/-! ### Step 4: Exact box defect $1/200$ and smooth counterexample (`main.tex:2224-2432`) -/

section Step4Counterexample

/-- The asymmetric defect functional $\mathcal D(\sigma) = L_I^\sigma f(3/5) -
L_I^\sigma f(-4/5) - 2 L_I^\sigma f(7/10)$ for $f(r) = r / 2$ on $I = [-1, 1]$. -/
@[expose] def regionalDefect1D (σ : ℝ → ℝ) : ℝ :=
  nonlocalOp (Icc (-1 : ℝ) 1) σ (fun r ↦ r / 2) (3 / 5) -
    nonlocalOp (Icc (-1 : ℝ) 1) σ (fun r ↦ r / 2) (-4 / 5) -
    2 * nonlocalOp (Icc (-1 : ℝ) 1) σ (fun r ↦ r / 2) (7 / 10)

/-- Definitional expansion of `regionalDefect1D`. -/
theorem regionalDefect1D_def (σ : ℝ → ℝ) :
    regionalDefect1D σ =
      nonlocalOp (Icc (-1 : ℝ) 1) σ (fun r ↦ r / 2) (3 / 5) -
        nonlocalOp (Icc (-1 : ℝ) 1) σ (fun r ↦ r / 2) (-4 / 5) -
        2 * nonlocalOp (Icc (-1 : ℝ) 1) σ (fun r ↦ r / 2) (7 / 10) := rfl

private theorem box_nonlocalOp_linear_eq {p a b : ℝ} (hab : a ≤ b)
    (hset : ∀ z ∈ Icc (-1 : ℝ) 1, |z - p| ≤ 1 / 2 ↔ z ∈ Icc a b)
    (hsub : Icc a b ⊆ Icc (-1 : ℝ) 1) :
    nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) p =
      (b ^ 2 / 4 - p * b / 2) - (a ^ 2 / 4 - p * a / 2) := by
  rw [nonlocalOp_def]
  have hind : ∫ z in Icc (-1 : ℝ) 1, boxKernel1D (z - p) * (z / 2 - p / 2) =
      ∫ z in Icc (-1 : ℝ) 1, (Icc a b).indicator (fun z ↦ z / 2 - p / 2) z := by
    refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
    rw [boxKernel1D_def]
    by_cases hmem : z ∈ Icc a b
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ((hset z hz).mpr hmem)).elim, one_mul,
        indicator_of_mem hmem]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hmem ((hset z hz).mp h)).elim, zero_mul,
        indicator_of_notMem hmem]
  rw [hind, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w : ℝ ↦ w ^ 2 / 4 - p * w / 2)
    (fun z _ ↦ (((hasDerivAt_pow 2 z).div_const 4).congr_deriv (by ring)).sub
      ((((hasDerivAt_id' z).const_mul p).div_const 2).congr_deriv (by ring)))
    ((by fun_prop : Continuous fun z : ℝ ↦ z / 2 - p / 2).intervalIntegrable a b)

/-- Exact box operator value $L_I^\rho f(3/5) = -9/400$. -/
theorem nonlocalOp_boxKernel1D_three_fifths :
    nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) (3 / 5) = -9 / 400 := by
  rw [box_nonlocalOp_linear_eq (a := 1 / 10) (b := 1) (by norm_num)
    (fun z hz ↦ by simp only [mem_Icc, abs_le] at hz ⊢; constructor <;> intro h <;> constructor <;>
      linarith) (fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩)]; norm_num

/-- Exact box operator value $L_I^\rho f(-4/5) = 21/400$. -/
theorem nonlocalOp_boxKernel1D_neg_four_fifths :
    nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) (-4 / 5) = 21 / 400 := by
  rw [box_nonlocalOp_linear_eq (a := -1) (b := -3 / 10) (by norm_num)
    (fun z hz ↦ by simp only [mem_Icc, abs_le] at hz ⊢; constructor <;> intro h <;> constructor <;>
      linarith) (fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩)]; norm_num

/-- Exact box operator value $L_I^\rho f(7/10) = -1/25$. -/
theorem nonlocalOp_boxKernel1D_seven_tenths :
    nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) (7 / 10) = -1 / 25 := by
  rw [box_nonlocalOp_linear_eq (a := 1 / 5) (b := 1) (by norm_num)
    (fun z hz ↦ by simp only [mem_Icc, abs_le] at hz ⊢; constructor <;> intro h <;> constructor <;>
      linarith) (fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩)]; norm_num

/-- Exact positive box defect $\mathcal D(\rho) = 1/200$. -/
theorem regionalDefect1D_boxKernel1D : regionalDefect1D boxKernel1D = 1 / 200 := by
  rw [regionalDefect1D_def, nonlocalOp_boxKernel1D_three_fifths,
    nonlocalOp_boxKernel1D_neg_four_fifths, nonlocalOp_boxKernel1D_seven_tenths]; norm_num

private theorem abs_nonlocalOp_mollified_sub_box_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    |nonlocalOp (Icc (-1 : ℝ) 1) (mollifiedBoxKernel1D η) (fun r ↦ r / 2) p -
        nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) p| ≤ 4 * η := by
  rw [nonlocalOp_def, nonlocalOp_def, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hc := (contDiff_mollifiedBoxKernel1D η).continuous
  have hint1 : IntervalIntegrable (fun z ↦ mollifiedBoxKernel1D η (z - p) * (z / 2 - p / 2))
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun z ↦ boxKernel1D (z - p) * (z / 2 -
    p / 2)) volume (-1) 1 := by
    rw [show (fun z ↦ boxKernel1D (z - p) * (z / 2 - p / 2)) =
        (Icc (p - 1 / 2) (p + 1 / 2)).indicator (fun z ↦ z / 2 - p / 2) by
      ext z; rw [boxKernel1D_def]
      by_cases hmem : z ∈ Icc (p - 1 / 2) (p + 1 / 2)
      · rw [ite_eq_left_iff.mpr fun h ↦
          (h (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)).elim, one_mul,
          indicator_of_mem hmem]
      · rw [ite_eq_right_iff.mpr fun h ↦
          (hmem ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩).elim, zero_mul,
          indicator_of_notMem hmem]]
    exact ((by fun_prop : Continuous fun z : ℝ ↦ z / 2 -
      p / 2).continuousOn.integrableOn_Icc.integrable_indicator
      measurableSet_Icc).intervalIntegrable
  have hint_abs : Integrable (fun s : ℝ ↦ |mollifiedBoxKernel1D η s - boxKernel1D s|) :=
    ((mollifiedBoxKernel1D_integrable hη0).sub boxKernel1D_integrable).norm
  have hint_abs_shift : IntervalIntegrable
      (fun z ↦ |mollifiedBoxKernel1D η (z - p) - boxKernel1D (z - p)|) volume (-1) 1 := by
    simpa [sub_add_cancel] using (hint_abs.intervalIntegrable (a := -1 - p) (b :=
      1 - p)).comp_sub_right p
  have hdiff_int : IntervalIntegrable
      (fun z ↦ (mollifiedBoxKernel1D η (z - p) - boxKernel1D (z - p)) * (z / 2 - p / 2))
      volume (-1) 1 :=
    (hint1.sub hint2).congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp; ring)
  rw [← intervalIntegral.integral_sub hint1 hint2,
    show (fun z ↦ mollifiedBoxKernel1D η (z - p) * (z / 2 - p / 2) -
        boxKernel1D (z - p) * (z / 2 - p / 2)) =
      fun z ↦ (mollifiedBoxKernel1D η (z - p) - boxKernel1D (z - p)) * (z / 2 - p / 2) from
        funext fun _ ↦ by ring]
  calc |∫ z in (-1 : ℝ)..1, (mollifiedBoxKernel1D η (z - p) - boxKernel1D (z - p)) * (z / 2 -
    p / 2)|
      ≤ ∫ z in (-1 : ℝ)..1,
          |(mollifiedBoxKernel1D η (z - p) - boxKernel1D (z - p)) * (z / 2 - p / 2)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ z in (-1 : ℝ)..1, |mollifiedBoxKernel1D η (z - p) - boxKernel1D (z - p)| :=
        intervalIntegral.integral_mono_on (by norm_num) hdiff_int.norm hint_abs_shift fun z hz ↦ by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hz.1, hp.2], by linarith [hz.2, hp.1]⟩ : |z / 2 - p / 2| ≤ 1)
            (abs_nonneg _)).trans_eq (mul_one _)
    _ = ∫ s in (-1 - p)..(1 - p), |mollifiedBoxKernel1D η s - boxKernel1D s| :=
        intervalIntegral.integral_comp_sub_right
          (fun s ↦ |mollifiedBoxKernel1D η s - boxKernel1D s|) p
    _ = ∫ s in Ioc (-1 - p) (1 - p), |mollifiedBoxKernel1D η s - boxKernel1D s| :=
        intervalIntegral.integral_of_le (by linarith)
    _ ≤ ∫ s : ℝ, |mollifiedBoxKernel1D η s - boxKernel1D s| :=
        setIntegral_le_integral hint_abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ ≤ 4 * η := mollifiedBoxKernel1D_sub_boxKernel1D_L1_le hη0 hη1

/-- Mollification defect stability $|\mathcal D(\rho_\eta) - \mathcal D(\rho)| \le 16\eta$. -/
theorem abs_regionalDefect1D_mollified_sub_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    |regionalDefect1D (mollifiedBoxKernel1D η) - regionalDefect1D boxKernel1D| ≤ 16 * η := by
  let d : ℝ → ℝ := fun p ↦ nonlocalOp (Icc (-1 : ℝ) 1) (mollifiedBoxKernel1D η) (fun r ↦ r / 2) p -
    nonlocalOp (Icc (-1 : ℝ) 1) boxKernel1D (fun r ↦ r / 2) p
  have h1 : |d (3 / 5)| ≤ 4 * η := abs_nonlocalOp_mollified_sub_box_le hη0 hη1 (by norm_num)
  have h2 : |d (-4 / 5)| ≤ 4 * η := abs_nonlocalOp_mollified_sub_box_le hη0 hη1 (by norm_num)
  have h3 : |d (7 / 10)| ≤ 4 * η := abs_nonlocalOp_mollified_sub_box_le hη0 hη1 (by norm_num)
  rw [show regionalDefect1D (mollifiedBoxKernel1D η) - regionalDefect1D boxKernel1D =
      d (3 / 5) - d (-4 / 5) - 2 * d (7 / 10) by dsimp [d, regionalDefect1D]; ring]
  have habs3 : |2 * d (7 / 10)| = 2 * |d (7 / 10)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_sub (d (3 / 5) - d (-4 / 5)) (2 * d (7 / 10)), abs_sub (d (3 / 5)) (d (-4 / 5))]

/-- Strict positivity of the mollified defect for $0 < \eta < 1 / 3200$. -/
theorem regionalDefect1D_mollified_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 3200) :
    0 < regionalDefect1D (mollifiedBoxKernel1D η) := by
  have hle := abs_regionalDefect1D_mollified_sub_le hη0 (by linarith)
  rw [regionalDefect1D_boxKernel1D] at hle
  linarith [(abs_le.mp hle).1]

/-- Smooth compactly supported counterexample to the 1D regional modulus-of-continuity
conjecture: for $\eta = 1 / 6400$, $\rho_\eta$ is $C^\infty$ and compactly supported,
$(u_\eta, \varphi_\eta)$ satisfies `Regional1DConjectureHyp 2 ρ_η u_η φ_η`, yet there exists
$t > 0$ with $|u_\eta(3/5, t) - u_\eta(-4/5, t)| > 2 \varphi_\eta(7/10, t)$. -/
theorem smooth_regional_1d_counterexample :
    ∃ (ρ : ℝ → ℝ) (u φ : ℝ → ℝ → ℝ),
      ContDiff ℝ ∞ ρ ∧
      HasCompactSupport ρ ∧
      Regional1DConjectureHyp 2 ρ u φ ∧
      ∃ t > 0, 2 * φ (7 / 10) t < |u (3 / 5) t - u (-4 / 5) t| := by
  let η : ℝ := 1 / 6400
  have hη0 : 0 < η := by norm_num
  refine ⟨mollifiedBoxKernel1D η, regional1DSmoothSol η, regional1DSmoothPhi η,
    contDiff_mollifiedBoxKernel1D η, mollifiedBoxKernel1D_hasCompactSupport hη0,
    regional1DSmooth_conjectureHyp hη0, ?_⟩
  let G : ℝ → ℝ := fun t ↦
    regional1DSmoothSol η (3 / 5) t - regional1DSmoothSol η (-4 / 5) t -
      2 * regional1DSmoothPhi η (7 / 10) t
  have hphi_eq : (fun τ ↦ regional1DSmoothPhi η (7 / 10) τ) = regional1DSmoothSol η (7 / 10) :=
    funext fun τ ↦ by simp [regional1DSmoothPhi, show (7 / 10 : ℝ) ≤ 1 by norm_num]
  have hG0 : G 0 = 0 := by
    dsimp [G]
    rw [congrFun hphi_eq 0,
      regional1DSmoothSol_zero hη0 (by norm_num : (3 / 5 : ℝ) ∈ Icc (-1) 1),
      regional1DSmoothSol_zero hη0 (by norm_num : (-4 / 5 : ℝ) ∈ Icc (-1) 1),
      regional1DSmoothSol_zero hη0 (by norm_num : (7 / 10 : ℝ) ∈ Icc (-1) 1)]
    norm_num
  have hG_deriv : HasDerivAt G (regionalDefect1D (mollifiedBoxKernel1D η)) 0 := by
    have h1 := hasDerivAt_regional1DSmoothSol hη0 (by norm_num : (3 / 5 : ℝ) ∈ Icc (-1) 1) 0
    have h2 := hasDerivAt_regional1DSmoothSol hη0 (by norm_num : (-4 / 5 : ℝ) ∈ Icc (-1) 1) 0
    have h3 : HasDerivAt (fun τ ↦ regional1DSmoothPhi η (7 / 10) τ)
        (nonlocalOp (Icc (-1 : ℝ) 1) (mollifiedBoxKernel1D η)
          (fun z ↦ regional1DSmoothSol η z 0) (7 / 10)) 0 := by
      rw [hphi_eq]
      exact hasDerivAt_regional1DSmoothSol hη0 (by norm_num : (7 / 10 : ℝ) ∈ Icc (-1) 1) 0
    refine ((h1.sub h2).sub (h3.const_mul 2)).congr_deriv ?_
    have hcongr_pt : ∀ p ∈ Icc (-1 : ℝ) 1,
        nonlocalOp (Icc (-1 : ℝ) 1) (mollifiedBoxKernel1D η)
          (fun z ↦ regional1DSmoothSol η z 0) p =
        nonlocalOp (Icc (-1 : ℝ) 1) (mollifiedBoxKernel1D η) (fun r ↦ r / 2) p := fun p hp ↦
      setIntegral_congr_fun measurableSet_Icc fun z hz ↦ by
        dsimp only
        rw [regional1DSmoothSol_zero hη0 hz, regional1DSmoothSol_zero hη0 hp]
    rw [regionalDefect1D_def, hcongr_pt (3 / 5) (by norm_num), hcongr_pt (-4 / 5) (by norm_num),
      hcongr_pt (7 / 10) (by norm_num)]
  have htend : Tendsto (fun t : ℝ ↦ (G t - G 0) / t) (𝓝[>] 0)
      (𝓝 (regionalDefect1D (mollifiedBoxKernel1D η))) := by
    have hs0 := (hasDerivAt_iff_tendsto_slope_zero.mp hG_deriv).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht)
    refine hs0.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  obtain ⟨t, hqt, ht_pos⟩ :=
    ((htend.eventually (Ioi_mem_nhds (regionalDefect1D_mollified_pos hη0 (by norm_num)))).and
      self_mem_nhdsWithin).exists
  rw [hG0, sub_zero, div_pos_iff_of_pos_right ht_pos] at hqt
  refine ⟨t, ht_pos, lt_of_lt_of_le (by dsimp [G] at hqt; linarith) (le_abs_self _)⟩

/-- Refutation of `Regional1DModulusConjecture` under standard Lean axioms. -/
theorem not_regional1DModulusConjecture : ¬ Regional1DModulusConjecture := by
  intro hconj
  obtain ⟨ρ, u, φ, _, _, hhyp, t, ht_pos, hviol⟩ := smooth_regional_1d_counterexample
  have hle := (hconj 2 ρ u φ hhyp t ht_pos.le).2.2.2 (-4 / 5) (by norm_num) (3 / 5) (by norm_num)
  rw [show ‖(3 / 5 : ℝ) - (-4 / 5)‖ / 2 = 7 / 10 by rw [Real.norm_eq_abs]; norm_num] at hle
  linarith

end Step4Counterexample

end Papers.arxiv_2507_19023
