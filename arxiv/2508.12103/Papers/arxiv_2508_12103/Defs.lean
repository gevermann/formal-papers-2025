module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Ian Välimaa, "Sub-Poisson
   distributions: Concentration inequalities, optimal variance proxies, and closure properties",
   arXiv:2508.12103 (Revision 1), https://arxiv.org/abs/2508.12103, DOI:
   https://doi.org/10.1007/s13171-026-00444-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Sub-Poisson Distributions: Definitions, MGF Order, and Optimal Variance Proxies

This module introduces the extended moment-generating function `eMgf`, the MGF stochastic order
`leMgfOrder`, upper/lower/two-sided sub-Poisson distributions (`HasUpperSubPoissonMGF`,
`HasLowerSubPoissonMGF`, `HasSubPoissonMGF`, `IsUpperSubPoisson`, `IsLowerSubPoisson`,
`IsSubPoisson`), optimal variance-proxy functionals in `[0, ∞]` (`optUpperSubPoissonVarProxy`,
`optLowerSubPoissonVarProxy`, `optSubPoissonVarProxy`), Poisson MGF-order equivalences, and the
elementary `bennettPhi`/`cosh` comparison lemma.

## Main declarations

- `Papers.arxiv_2508_12103.bennettPhi_le_bennettPhi_abs`,
  `Papers.arxiv_2508_12103.cosh_sub_one_le_bennettPhi_abs`,
  `Papers.arxiv_2508_12103.bennettPhi_abs_le_two_mul_cosh_sub_one`: auxiliary bounds for
  `ProbabilityTheory.bennettPhi` and `Real.cosh`.
- `Papers.arxiv_2508_12103.eMgf`, `Papers.arxiv_2508_12103.leMgfOrder`: extended MGF in
  `ℝ≥0∞` and the moment-generating-function stochastic order.
- `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF`,
  `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF`,
  `Papers.arxiv_2508_12103.IsUpperSubPoisson`,
  `Papers.arxiv_2508_12103.IsLowerSubPoisson`,
  `Papers.arxiv_2508_12103.IsSubPoisson`: sub-Poisson MGF properties and classes.
- `Papers.arxiv_2508_12103.eRatioSubPoisson`,
  `Papers.arxiv_2508_12103.optUpperSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.optLowerSubPoissonVarProxy`,
  `Papers.arxiv_2508_12103.optSubPoissonVarProxy`: optimal sub-Poisson variance proxies.

## Source correspondence

- `Manuscript-Revision1-arxiv-journal-reference.tex`:
  - Section 2 (`\label{sec:Definitions}`, Eqs. (2.1)–(2.3)): `eMgf`, `leMgfOrder`,
    `HasUpperSubPoissonMGF`, `HasLowerSubPoissonMGF`, `HasSubPoissonMGF`, `IsUpperSubPoisson`,
    `IsLowerSubPoisson`, `IsSubPoisson`, `hasUpperSubPoissonMGF_iff_leMgfOrder_poisson`,
    `hasLowerSubPoissonMGF_iff_leMgfOrder_poisson`, `hasSubPoissonMGF_iff_leMgfOrder_poisson`.
  - Section 2 unnumbered Remark (lines 152–162): `ae_sub_le_of_eMgf_le_bennettPhi_nonpos`.
  - Section 4 (`\label{sec:OptimalVarianceProxies}`, Eqs. (4.1)–(4.2)): `eRatioSubPoisson`,
    `optUpperSubPoissonVarProxy`, `optLowerSubPoissonVarProxy`, `optSubPoissonVarProxy`.
  - Appendix A: `bennettPhi_le_bennettPhi_abs`,
    `cosh_sub_one_le_bennettPhi_abs`, `bennettPhi_abs_le_two_mul_cosh_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_12103

/-! ### Auxiliary inequalities for `bennettPhi` and `cosh` -/

section BennettPhiLemmas

private lemma exp_add_exp_neg_ge_two (x : ℝ) : 2 ≤ Real.exp x + Real.exp (-x) := by
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma exp_sub_exp_neg_sub_two_mul_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x - Real.exp (-x) - 2 * x := by
  let h : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt h (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have hd := (hasDerivAt_neg t).exp
      simpa [mul_neg_one] using hd
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert (h1.sub h2).sub h3 using 1
    ring
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv t).deriv]
    exact sub_nonneg.mpr (exp_add_exp_neg_ge_two t)
  have h0 : h 0 = 0 := by simp [h]
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rwa [h0] at hle

/-- Comparison `bennettPhi x ≤ bennettPhi |x|` on `ℝ`. -/
theorem bennettPhi_le_bennettPhi_abs (x : ℝ) :
    ProbabilityTheory.bennettPhi x ≤ ProbabilityTheory.bennettPhi |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, ProbabilityTheory.bennettPhi_def, ProbabilityTheory.bennettPhi_def]
    have h := exp_sub_exp_neg_sub_two_mul_nonneg (neg_nonneg.mpr hx)
    rw [neg_neg] at h
    linarith

/-- Lower bound `cosh x - 1 ≤ bennettPhi |x|` on `ℝ`. -/
theorem cosh_sub_one_le_bennettPhi_abs (x : ℝ) :
    Real.cosh x - 1 ≤ ProbabilityTheory.bennettPhi |x| := by
  have hcosh : Real.cosh |x| = Real.cosh x := Real.cosh_abs x
  rw [← hcosh, Real.cosh_eq, ProbabilityTheory.bennettPhi_def]
  have h := exp_sub_exp_neg_sub_two_mul_nonneg (abs_nonneg x)
  linarith

/-- Upper bound `bennettPhi |x| ≤ 2 * (cosh x - 1)` on `ℝ`. -/
theorem bennettPhi_abs_le_two_mul_cosh_sub_one (x : ℝ) :
    ProbabilityTheory.bennettPhi |x| ≤ 2 * (Real.cosh x - 1) := by
  have hcosh : Real.cosh |x| = Real.cosh x := Real.cosh_abs x
  rw [← hcosh, Real.cosh_eq, ProbabilityTheory.bennettPhi_def]
  have hexp := Real.add_one_le_exp (-|x|)
  linarith

/-- Quadratic lower bound `x ^ 2 / 2 ≤ bennettPhi x` for `0 ≤ x`. -/
theorem sq_div_two_le_bennettPhi {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 ≤ ProbabilityTheory.bennettPhi x := by
  rw [ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral]
  have hmono : ∫ s in (0 : ℝ)..1, (1 - s) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * x) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hexp : 1 ≤ Real.exp (s * x) := Real.one_le_exp (mul_nonneg hs.1 hx)
    nlinarith
  have hint1 : ∫ s in (0 : ℝ)..1, (1 - s) = (1 / 2 : ℝ) := by
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - s) s := by
      intro s _
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1
        ring
      exact (hasDerivAt_id s).sub hsq
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  rw [hint1] at hmono
  calc
    x ^ 2 / 2 = x ^ 2 * (1 / 2 : ℝ) := by ring
    _ ≤ x ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * x) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg x)

end BennettPhiLemmas

/-! ### Extended MGF and MGF stochastic order -/

section ExtendedMGF

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The extended-real moment-generating function `eMgf X P lam = ∫⁻ ω, ofReal (exp (lam * X ω)) ∂P`
taking values in `[0, ∞]`. -/
noncomputable def eMgf (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂P

/-- Definitional unfolding of `eMgf`. -/
theorem eMgf_def (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    eMgf X P lam = ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * X ω)) ∂P := rfl

@[simp, grind =]
theorem eMgf_zero (X : Ω → ℝ) (P : Measure Ω) : eMgf X P 0 = P Set.univ := by
  simp [eMgf]

@[simp, grind =]
theorem eMgf_zero_fun (P : Measure Ω) (lam : ℝ) : eMgf 0 P lam = P Set.univ := by
  simp [eMgf]

@[simp, grind =]
theorem eMgf_neg (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    eMgf (-X) P lam = eMgf X P (-lam) := by
  simp only [eMgf, Pi.neg_apply, mul_neg, neg_mul]

theorem eMgf_const_mul (a : ℝ) (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    eMgf (fun ω ↦ a * X ω) P lam = eMgf X P (a * lam) := by
  simp only [eMgf]
  congr 1 with ω
  congr 2
  ring

theorem eMgf_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) (lam : ℝ) :
    eMgf X P lam = eMgf Y P lam := by
  refine lintegral_congr_ae ?_
  filter_upwards [hXY] with ω hω
  simp [hω]

theorem eMgf_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω} {Q : Measure Ω'}
    (hXY : IdentDistrib X Y P Q) (lam : ℝ) : eMgf X P lam = eMgf Y Q lam := by
  have h1 : eMgf X P lam = ∫⁻ x, ENNReal.ofReal (Real.exp (lam * x)) ∂(P.map X) := by
    rw [eMgf, lintegral_map' (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
      hXY.aemeasurable_fst]
  have h2 : eMgf Y Q lam = ∫⁻ y, ENNReal.ofReal (Real.exp (lam * y)) ∂(Q.map Y) := by
    rw [eMgf, lintegral_map' (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
      hXY.aemeasurable_snd]
  rw [h1, h2, hXY.map_eq]

theorem eMgf_lt_top_iff_integrable {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P)
    (lam : ℝ) :
    eMgf X P lam < ⊤ ↔ Integrable (fun ω ↦ Real.exp (lam * X ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * X ω)) P :=
    (measurable_exp.comp_aemeasurable (hX.const_mul lam)).aestronglyMeasurable
  rw [eMgf_def, ← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact ⟨fun h ↦ ⟨hmeas, h⟩, fun h ↦ h.hasFiniteIntegral⟩

theorem eMgf_eq_top_iff_not_integrable {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P)
    (lam : ℝ) :
    eMgf X P lam = ⊤ ↔ ¬ Integrable (fun ω ↦ Real.exp (lam * X ω)) P := by
  simpa [← ne_eq, lt_top_iff_ne_top] using (eMgf_lt_top_iff_integrable hX lam).not

theorem eMgf_eq_ofReal_mgf {X : Ω → ℝ} {P : Measure Ω} {lam : ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (lam * X ω)) P) :
    eMgf X P lam = ENNReal.ofReal (mgf X P lam) := by
  rw [eMgf_def, mgf, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

theorem ofReal_mgf_le_eMgf {X : Ω → ℝ} {P : Measure Ω} (lam : ℝ) :
    ENNReal.ofReal (mgf X P lam) ≤ eMgf X P lam := by
  by_cases hint : Integrable (fun ω ↦ Real.exp (lam * X ω)) P
  · exact (eMgf_eq_ofReal_mgf hint).ge
  · rw [mgf_undef hint, ENNReal.ofReal_zero]
    exact zero_le

theorem eMgf_le_ofReal_iff {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) {lam c : ℝ}
    (hc : 0 ≤ c) :
    eMgf X P lam ≤ ENNReal.ofReal c ↔
      Integrable (fun ω ↦ Real.exp (lam * X ω)) P ∧ mgf X P lam ≤ c := by
  constructor
  · intro h
    have hlt : eMgf X P lam < ⊤ := h.trans_lt ENNReal.ofReal_lt_top
    have hint := (eMgf_lt_top_iff_integrable hX lam).mp hlt
    rw [eMgf_eq_ofReal_mgf hint, ENNReal.ofReal_le_ofReal_iff hc] at h
    exact ⟨hint, h⟩
  · rintro ⟨hint, hle⟩
    rw [eMgf_eq_ofReal_mgf hint]
    exact ENNReal.ofReal_le_ofReal hle

theorem one_le_mgf_of_integral_eq_zero {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) (hmean : P[X] = 0) {lam : ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (lam * X ω)) P) :
    1 ≤ mgf X P lam := by
  have hlin : P[fun ω ↦ lam * X ω] = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (hX.const_mul lam) hint
  rw [hlin, Real.exp_zero] at hj
  exact hj

theorem one_le_eMgf_of_integral_eq_zero {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) (hmean : P[X] = 0) (lam : ℝ) :
    1 ≤ eMgf X P lam := by
  by_cases hint : Integrable (fun ω ↦ Real.exp (lam * X ω)) P
  · rw [eMgf_eq_ofReal_mgf hint, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_mgf_of_integral_eq_zero hX hmean hint)
  · rw [(eMgf_eq_top_iff_not_integrable hX.aemeasurable lam).mpr hint]
    exact le_top

/-- Moment-generating-function stochastic order `A ≤_mgf B`: `eMgf A P lam ≤ eMgf B Q lam` for
all `lam ≥ 0`. -/
def leMgfOrder (A : Ω → ℝ) (P : Measure Ω) (B : Ω' → ℝ) (Q : Measure Ω') : Prop :=
  ∀ lam : ℝ, 0 ≤ lam → eMgf A P lam ≤ eMgf B Q lam

/-- Definitional unfolding of `leMgfOrder`. -/
theorem leMgfOrder_def (A : Ω → ℝ) (P : Measure Ω) (B : Ω' → ℝ) (Q : Measure Ω') :
    leMgfOrder A P B Q = ∀ lam : ℝ, 0 ≤ lam → eMgf A P lam ≤ eMgf B Q lam := rfl

@[simp, grind =]
theorem leMgfOrder_iff (A : Ω → ℝ) (P : Measure Ω) (B : Ω' → ℝ) (Q : Measure Ω') :
    leMgfOrder A P B Q ↔ ∀ lam : ℝ, 0 ≤ lam → eMgf A P lam ≤ eMgf B Q lam := Iff.rfl

end ExtendedMGF

/-! ### Sub-Poisson distributions -/

section SubPoissonDefs

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A random variable `X` on `(Ω, P)` has upper sub-Poisson moment-generating function with
variance proxy `v : ℝ≥0` if `X` is integrable and `E[exp (λ (X - E[X]))] ≤ exp (v * φ(λ))` for
all `λ ≥ 0`. -/
structure HasUpperSubPoissonMGF (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) : Prop where
  /-- Integrability of `X` with respect to `P`. -/
  integrable : Integrable X P
  /-- Exponential integrability of `λ (X - E[X])` for all `λ ≥ 0`. -/
  integrable_exp_mul : ∀ lam : ℝ, 0 ≤ lam →
    Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P
  /-- Upper sub-Poisson MGF domination by `exp (v * φ(λ))` for all `λ ≥ 0`. -/
  mgf_le : ∀ lam : ℝ, 0 ≤ lam →
    mgf (fun ω ↦ X ω - P[X]) P lam ≤
      Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)

/-- Characterization of `HasUpperSubPoissonMGF` by its three defining conditions. -/
theorem hasUpperSubPoissonMGF_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω} :
    HasUpperSubPoissonMGF X v P ↔
      Integrable X P ∧
        (∀ lam : ℝ, 0 ≤ lam → Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P) ∧
        (∀ lam : ℝ, 0 ≤ lam → mgf (fun ω ↦ X ω - P[X]) P lam ≤
          Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)) :=
  ⟨fun h ↦ ⟨h.integrable, h.integrable_exp_mul, h.mgf_le⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A random variable `X` has lower sub-Poisson MGF with variance proxy `v` if `-X` has upper
sub-Poisson MGF with variance proxy `v`. -/
def HasLowerSubPoissonMGF (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) : Prop :=
  HasUpperSubPoissonMGF (-X) v P

/-- Definitional unfolding of `HasLowerSubPoissonMGF`. -/
theorem hasLowerSubPoissonMGF_def (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) :
    HasLowerSubPoissonMGF X v P = HasUpperSubPoissonMGF (-X) v P := rfl

@[simp, grind =]
theorem hasLowerSubPoissonMGF_iff (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) :
    HasLowerSubPoissonMGF X v P ↔ HasUpperSubPoissonMGF (-X) v P := Iff.rfl

theorem HasLowerSubPoissonMGF.integrable {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubPoissonMGF X v P) : Integrable X P := by
  simpa using (HasUpperSubPoissonMGF.integrable h).neg

theorem HasLowerSubPoissonMGF.integrable_exp_mul {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubPoissonMGF X v P) {lam : ℝ} (hlam : lam ≤ 0) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P := by
  have hint := HasUpperSubPoissonMGF.integrable_exp_mul h (-lam) (neg_nonneg.mpr hlam)
  refine hint.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add]
  congr 1
  ring

theorem HasLowerSubPoissonMGF.mgf_le {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubPoissonMGF X v P) {lam : ℝ} (hlam : lam ≤ 0) :
    mgf (fun ω ↦ X ω - P[X]) P lam ≤
      Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi (-lam)) := by
  have hle := HasUpperSubPoissonMGF.mgf_le h (-lam) (neg_nonneg.mpr hlam)
  refine Eq.trans_le ?_ hle
  simp only [mgf, Pi.neg_apply, integral_neg]
  congr 1 with ω
  congr 1
  ring

theorem hasLowerSubPoissonMGF_of_nonpos {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : Integrable X P)
    (hint : ∀ lam : ℝ, lam ≤ 0 → Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P)
    (hmgf : ∀ lam : ℝ, lam ≤ 0 →
      mgf (fun ω ↦ X ω - P[X]) P lam ≤
        Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi (-lam))) :
    HasLowerSubPoissonMGF X v P where
  integrable := hX.neg
  integrable_exp_mul lam hlam := by
    have h1 := hint (-lam) (neg_nonpos.mpr hlam)
    refine h1.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.neg_apply, integral_neg]
    congr 1
    ring
  mgf_le lam hlam := by
    have h1 := hmgf (-lam) (neg_nonpos.mpr hlam)
    rw [neg_neg] at h1
    refine Eq.trans_le ?_ h1
    simp only [mgf, Pi.neg_apply, integral_neg]
    congr 1 with ω
    congr 1
    ring

/-- A random variable `X` has sub-Poisson MGF with variance proxy `v` if it has both upper and
lower sub-Poisson MGF with variance proxy `v`. -/
structure HasSubPoissonMGF (X : Ω → ℝ) (v : ℝ≥0) (P : Measure Ω) : Prop where
  /-- Upper sub-Poisson MGF with variance proxy `v`. -/
  upper : HasUpperSubPoissonMGF X v P
  /-- Lower sub-Poisson MGF with variance proxy `v`. -/
  lower : HasLowerSubPoissonMGF X v P

theorem HasSubPoissonMGF.integrable {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasSubPoissonMGF X v P) : Integrable X P :=
  h.upper.integrable

theorem HasSubPoissonMGF.integrable_exp_mul {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasSubPoissonMGF X v P) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P := by
  rcases le_total 0 lam with hlam | hlam
  · exact h.upper.integrable_exp_mul lam hlam
  · exact h.lower.integrable_exp_mul hlam

theorem HasSubPoissonMGF.mgf_le {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasSubPoissonMGF X v P) (lam : ℝ) :
    mgf (fun ω ↦ X ω - P[X]) P lam ≤
      Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi |lam|) := by
  rcases le_total 0 lam with hlam | hlam
  · rw [abs_of_nonneg hlam]
    exact h.upper.mgf_le lam hlam
  · rw [abs_of_nonpos hlam]
    exact h.lower.mgf_le hlam

/-- Equivalence between `HasSubPoissonMGF` and the two-sided bound
`E[exp (λ (X - E[X]))] ≤ exp (v * φ(|λ|))` for all `λ : ℝ`. -/
theorem hasSubPoissonMGF_iff_abs {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω} :
    HasSubPoissonMGF X v P ↔
      Integrable X P ∧
        (∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P) ∧
        (∀ lam : ℝ, mgf (fun ω ↦ X ω - P[X]) P lam ≤
          Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi |lam|)) := by
  refine ⟨fun h ↦ ⟨h.integrable, h.integrable_exp_mul, h.mgf_le⟩, fun ⟨hX, hint, hmgf⟩ ↦ ?_⟩
  refine ⟨⟨hX, fun lam _ ↦ hint lam, fun lam hlam ↦ ?_⟩,
    hasLowerSubPoissonMGF_of_nonpos hX (fun lam _ ↦ hint lam) fun lam hlam ↦ ?_⟩
  · simpa [abs_of_nonneg hlam] using hmgf lam
  · simpa [abs_of_nonpos hlam] using hmgf lam

theorem HasSubPoissonMGF.neg {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (h : HasSubPoissonMGF X v P) : HasSubPoissonMGF (-X) v P where
  upper := h.lower
  lower := by simpa [HasLowerSubPoissonMGF] using h.upper

theorem HasUpperSubPoissonMGF.mono {X : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    (h : HasUpperSubPoissonMGF X v P) (hvw : v ≤ w) : HasUpperSubPoissonMGF X w P where
  integrable := h.integrable
  integrable_exp_mul := h.integrable_exp_mul
  mgf_le lam hlam := (h.mgf_le lam hlam).trans <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right hvw (ProbabilityTheory.bennettPhi_nonneg lam)

theorem HasLowerSubPoissonMGF.mono {X : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    (h : HasLowerSubPoissonMGF X v P) (hvw : v ≤ w) : HasLowerSubPoissonMGF X w P :=
  HasUpperSubPoissonMGF.mono h hvw

theorem HasSubPoissonMGF.mono {X : Ω → ℝ} {v w : ℝ≥0} {P : Measure Ω}
    (h : HasSubPoissonMGF X v P) (hvw : v ≤ w) : HasSubPoissonMGF X w P :=
  ⟨h.upper.mono hvw, h.lower.mono hvw⟩

/-- Equivalence between `HasUpperSubPoissonMGF` and the extended-MGF bound `eMgf ≤ exp (v φ(λ))`
for all `λ ≥ 0`. -/
theorem hasUpperSubPoissonMGF_iff_eMgf_le {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : Integrable X P) :
    HasUpperSubPoissonMGF X v P ↔
      ∀ lam : ℝ, 0 ≤ lam →
        eMgf (fun ω ↦ X ω - P[X]) P lam ≤
          ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)) := by
  have hm : AEMeasurable (fun ω ↦ X ω - P[X]) P := hX.aemeasurable.sub_const _
  refine ⟨fun h lam hlam ↦ ?_, fun h ↦ ⟨hX, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩⟩
  · exact (eMgf_le_ofReal_iff hm (Real.exp_pos _).le).mpr
      ⟨h.integrable_exp_mul lam hlam, h.mgf_le lam hlam⟩
  · exact ((eMgf_le_ofReal_iff hm (Real.exp_pos _).le).mp (h lam hlam)).1
  · exact ((eMgf_le_ofReal_iff hm (Real.exp_pos _).le).mp (h lam hlam)).2

/-- Equivalence between `HasUpperSubPoissonMGF` and MGF-order domination by a centered Poisson
random variable of rate `v`. -/
theorem hasUpperSubPoissonMGF_iff_leMgfOrder_poisson {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : Integrable X P) :
    HasUpperSubPoissonMGF X v P ↔
      leMgfOrder (fun ω ↦ X ω - P[X]) P
        (fun k : ℕ ↦ (k : ℝ) - ∫ m : ℕ, (m : ℝ) ∂poissonMeasure v) (poissonMeasure v) := by
  have hmean : ∫ m : ℕ, (m : ℝ) ∂poissonMeasure v = (v : ℝ) :=
    TauCeti.Probability.integral_natCast_poissonMeasure v
  rw [hasUpperSubPoissonMGF_iff_eMgf_le hX, leMgfOrder_iff]
  refine forall₂_congr fun lam _ ↦ ?_
  have heq : eMgf (fun k : ℕ ↦ (k : ℝ) - ∫ m : ℕ, (m : ℝ) ∂poissonMeasure v)
      (poissonMeasure v) lam =
      ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam)) := by
    simp_rw [hmean]
    rw [eMgf_eq_ofReal_mgf (ProbabilityTheory.integrable_exp_mul_sub_poissonMeasure v lam),
      ProbabilityTheory.mgf_sub_poissonMeasure]
  rw [heq]

/-- Equivalence between `HasLowerSubPoissonMGF` and MGF-order domination of `-(X - E[X])` by a
centered Poisson random variable of rate `v`. -/
theorem hasLowerSubPoissonMGF_iff_leMgfOrder_poisson {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : Integrable X P) :
    HasLowerSubPoissonMGF X v P ↔
      leMgfOrder (fun ω ↦ -(X ω - P[X])) P
        (fun k : ℕ ↦ (k : ℝ) - ∫ m : ℕ, (m : ℝ) ∂poissonMeasure v) (poissonMeasure v) := by
  rw [hasLowerSubPoissonMGF_iff, hasUpperSubPoissonMGF_iff_leMgfOrder_poisson hX.neg]
  simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add]
  refine forall₂_congr fun lam _ ↦ ?_
  have hcongr : (fun ω ↦ -X ω + P[X]) = fun ω ↦ -(X ω - P[X]) := by
    ext ω
    ring
  rw [hcongr]

/-- Equivalence between `HasSubPoissonMGF` and two-sided MGF-order domination of both `X - E[X]`
and `-(X - E[X])` by a centered Poisson random variable of rate `v`. -/
theorem hasSubPoissonMGF_iff_leMgfOrder_poisson {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : Integrable X P) :
    HasSubPoissonMGF X v P ↔
      leMgfOrder (fun ω ↦ X ω - P[X]) P
        (fun k : ℕ ↦ (k : ℝ) - ∫ m : ℕ, (m : ℝ) ∂poissonMeasure v) (poissonMeasure v) ∧
      leMgfOrder (fun ω ↦ -(X ω - P[X])) P
        (fun k : ℕ ↦ (k : ℝ) - ∫ m : ℕ, (m : ℝ) ∂poissonMeasure v) (poissonMeasure v) := by
  constructor
  · rintro ⟨hu, hl⟩
    exact ⟨(hasUpperSubPoissonMGF_iff_leMgfOrder_poisson hX).mp hu,
      (hasLowerSubPoissonMGF_iff_leMgfOrder_poisson hX).mp hl⟩
  · rintro ⟨hu, hl⟩
    exact ⟨(hasUpperSubPoissonMGF_iff_leMgfOrder_poisson hX).mpr hu,
      (hasLowerSubPoissonMGF_iff_leMgfOrder_poisson hX).mpr hl⟩

/-- Replacing `φ(|λ|)` by the asymmetric `φ(λ)` for `λ ≤ 0` forces `X` to be bounded below
almost surely by `E[X] - v`. -/
theorem ae_sub_le_of_eMgf_le_bennettPhi_nonpos {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : AEMeasurable X P)
    (hbound : ∀ lam : ℝ, lam ≤ 0 →
      eMgf (fun ω ↦ X ω - P[X]) P lam ≤
        ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam))) :
    ∀ᵐ ω ∂P, P[X] - (v : ℝ) ≤ X ω := by
  have hset_null : ∀ ε : ℝ, 0 < ε → P {ω | X ω ≤ P[X] - (v : ℝ) - ε} = 0 := by
    intro ε hε
    have hle_exp : ∀ t : ℝ, 0 ≤ t →
        P {ω | X ω ≤ P[X] - (v : ℝ) - ε} ≤ ENNReal.ofReal (Real.exp (-t * ε)) := by
      intro t ht
      have hlam : -t ≤ 0 := neg_nonpos.mpr ht
      have hmarkov : ENNReal.ofReal (Real.exp (t * ((v : ℝ) + ε))) *
          P {ω | X ω ≤ P[X] - (v : ℝ) - ε} ≤ eMgf (fun ω ↦ X ω - P[X]) P (-t) := by
        have hsub : {ω | X ω ≤ P[X] - (v : ℝ) - ε} ⊆
            {ω | ENNReal.ofReal (Real.exp (t * ((v : ℝ) + ε))) ≤
              ENNReal.ofReal (Real.exp ((-t) * (X ω - P[X])))} := by
          intro ω hω
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hω' : X ω ≤ P[X] - (v : ℝ) - ε := hω
          nlinarith
        have hmeas_f : AEMeasurable
            (fun ω ↦ ENNReal.ofReal (Real.exp ((-t) * (X ω - P[X])))) P :=
          ((hX.sub_const _).const_mul (-t)).exp.ennreal_ofReal
        exact (mul_le_mul_right (measure_mono hsub) _).trans
          (mul_meas_ge_le_lintegral₀ hmeas_f _)
      have hchain : ENNReal.ofReal (Real.exp (t * ((v : ℝ) + ε))) *
          P {ω | X ω ≤ P[X] - (v : ℝ) - ε} ≤
          ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi (-t))) :=
        hmarkov.trans (hbound (-t) hlam)
      have hphi_le : ProbabilityTheory.bennettPhi (-t) ≤ t := by
        rw [ProbabilityTheory.bennettPhi_def]
        have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr hlam
        linarith
      have h_rhs : ENNReal.ofReal (Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi (-t))) ≤
          ENNReal.ofReal (Real.exp (t * (v : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hmul : (v : ℝ) * ProbabilityTheory.bennettPhi (-t) ≤ (v : ℝ) * t :=
          mul_le_mul_of_nonneg_left hphi_le v.coe_nonneg
        linarith
      have hmul_le := hchain.trans h_rhs
      have hne0 : ENNReal.ofReal (Real.exp (t * ((v : ℝ) + ε))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hne_top : ENNReal.ofReal (Real.exp (t * ((v : ℝ) + ε))) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdiv : P {ω | X ω ≤ P[X] - (v : ℝ) - ε} ≤
          ENNReal.ofReal (Real.exp (t * (v : ℝ))) /
            ENNReal.ofReal (Real.exp (t * ((v : ℝ) + ε))) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hne_top)).mpr (by rwa [mul_comm])
      refine hdiv.trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2
      ring
    refine le_antisymm ?_ zero_le
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    by_cases hδ_top : δ = ⊤
    · simp [hδ_top]
    · have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
      let t : ℝ := max 0 (-Real.log δ.toReal / ε)
      have ht : 0 ≤ t := le_max_left 0 _
      refine (hle_exp t ht).trans ?_
      rw [← ENNReal.ofReal_toReal hδ_top]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_log hδ_pos]
      refine Real.exp_le_exp.mpr ?_
      have ht_ge : -Real.log δ.toReal / ε ≤ t := le_max_right 0 _
      have hmul : -Real.log δ.toReal ≤ t * ε := (div_le_iff₀ hε).mp ht_ge
      linarith
  have hlt_eq : {ω | ¬ (P[X] - (v : ℝ) ≤ X ω)} =
      ⋃ n : ℕ, {ω | X ω ≤ P[X] - (v : ℝ) - 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [ae_iff, hlt_eq]
  exact measure_iUnion_null fun n ↦ hset_null (1 / ((n : ℝ) + 1)) (by positivity)

theorem HasUpperSubPoissonMGF.congr_ae {X Y : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : HasUpperSubPoissonMGF X v P) (hXY : X =ᵐ[P] Y) :
    HasUpperSubPoissonMGF Y v P := by
  have hintY : Integrable Y P := hX.integrable.congr hXY
  have hmean : P[X] = P[Y] := integral_congr_ae hXY
  refine ⟨hintY, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · refine (hX.integrable_exp_mul lam hlam).congr ?_
    filter_upwards [hXY] with ω hω
    simp [hω, hmean]
  · have hcongr : (fun ω ↦ X ω - P[X]) =ᵐ[P] fun ω ↦ Y ω - P[Y] := by
      filter_upwards [hXY] with ω hω
      simp [hω, hmean]
    rw [← mgf_congr hcongr]
    exact hX.mgf_le lam hlam

theorem HasUpperSubPoissonMGF.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {v : ℝ≥0}
    {P : Measure Ω} {Q : Measure Ω'} (hX : HasUpperSubPoissonMGF X v P)
    (hXY : IdentDistrib X Y P Q) : HasUpperSubPoissonMGF Y v Q := by
  have hintY : Integrable Y Q := (hXY.integrable_iff).mp hX.integrable
  have hmean : P[X] = Q[Y] := hXY.integral_eq
  have hXY_sub : IdentDistrib (fun ω ↦ X ω - P[X]) (fun ω' ↦ Y ω' - Q[Y]) P Q := by
    rw [← hmean]
    exact hXY.sub_const _
  refine ⟨hintY, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hid := hXY_sub.comp (measurable_exp.comp (measurable_id.const_mul lam))
    exact (hid.integrable_iff).mp (hX.integrable_exp_mul lam hlam)
  · rw [← mgf_congr_identDistrib hXY_sub]
    exact hX.mgf_le lam hlam

theorem HasLowerSubPoissonMGF.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {v : ℝ≥0}
    {P : Measure Ω} {Q : Measure Ω'} (hX : HasLowerSubPoissonMGF X v P)
    (hXY : IdentDistrib X Y P Q) : HasLowerSubPoissonMGF Y v Q :=
  HasUpperSubPoissonMGF.congr_identDistrib hX hXY.neg

theorem HasSubPoissonMGF.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {v : ℝ≥0}
    {P : Measure Ω} {Q : Measure Ω'} (hX : HasSubPoissonMGF X v P)
    (hXY : IdentDistrib X Y P Q) : HasSubPoissonMGF Y v Q :=
  ⟨hX.upper.congr_identDistrib hXY, hX.lower.congr_identDistrib hXY⟩

/-- Upper sub-Poisson property: existence of a finite upper sub-Poisson variance proxy. -/
def IsUpperSubPoisson (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ v : ℝ≥0, HasUpperSubPoissonMGF X v P

/-- Lower sub-Poisson property: `-X` is upper sub-Poisson. -/
def IsLowerSubPoisson (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  IsUpperSubPoisson (-X) P

/-- Sub-Poisson property: existence of a finite two-sided sub-Poisson variance proxy. -/
def IsSubPoisson (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ v : ℝ≥0, HasSubPoissonMGF X v P

theorem isUpperSubPoisson_def (X : Ω → ℝ) (P : Measure Ω) :
    IsUpperSubPoisson X P = ∃ v : ℝ≥0, HasUpperSubPoissonMGF X v P := rfl

theorem isLowerSubPoisson_def (X : Ω → ℝ) (P : Measure Ω) :
    IsLowerSubPoisson X P = IsUpperSubPoisson (-X) P := rfl

theorem isSubPoisson_def (X : Ω → ℝ) (P : Measure Ω) :
    IsSubPoisson X P = ∃ v : ℝ≥0, HasSubPoissonMGF X v P := rfl

theorem isUpperSubPoisson_iff {X : Ω → ℝ} {P : Measure Ω} :
    IsUpperSubPoisson X P ↔ ∃ v : ℝ≥0, HasUpperSubPoissonMGF X v P := Iff.rfl

@[simp, grind =]
theorem isLowerSubPoisson_iff {X : Ω → ℝ} {P : Measure Ω} :
    IsLowerSubPoisson X P ↔ IsUpperSubPoisson (-X) P := Iff.rfl

theorem isSubPoisson_iff_isUpperSubPoisson_and_isLowerSubPoisson
    {X : Ω → ℝ} {P : Measure Ω} :
    IsSubPoisson X P ↔ IsUpperSubPoisson X P ∧ IsLowerSubPoisson X P := by
  constructor
  · rintro ⟨v, hu, hl⟩
    exact ⟨⟨v, hu⟩, ⟨v, hl⟩⟩
  · rintro ⟨⟨v, hu⟩, ⟨w, hl⟩⟩
    exact ⟨max v w, hu.mono (le_max_left v w), hl.mono (le_max_right v w)⟩

theorem IsSubPoisson.isUpperSubPoisson {X : Ω → ℝ} {P : Measure Ω} (h : IsSubPoisson X P) :
    IsUpperSubPoisson X P :=
  (isSubPoisson_iff_isUpperSubPoisson_and_isLowerSubPoisson.mp h).1

theorem IsSubPoisson.isLowerSubPoisson {X : Ω → ℝ} {P : Measure Ω} (h : IsSubPoisson X P) :
    IsLowerSubPoisson X P :=
  (isSubPoisson_iff_isUpperSubPoisson_and_isLowerSubPoisson.mp h).2

theorem IsUpperSubPoisson.integrable {X : Ω → ℝ} {P : Measure Ω} (h : IsUpperSubPoisson X P) :
    Integrable X P :=
  let ⟨_, hv⟩ := h
  hv.integrable

theorem IsLowerSubPoisson.integrable {X : Ω → ℝ} {P : Measure Ω} (h : IsLowerSubPoisson X P) :
    Integrable X P := by
  simpa using (isLowerSubPoisson_iff.mp h).integrable.neg

theorem IsSubPoisson.integrable {X : Ω → ℝ} {P : Measure Ω} (h : IsSubPoisson X P) :
    Integrable X P :=
  h.isUpperSubPoisson.integrable

theorem IsUpperSubPoisson.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hX : IsUpperSubPoisson X P) (hXY : IdentDistrib X Y P Q) :
    IsUpperSubPoisson Y Q :=
  let ⟨v, hv⟩ := hX
  ⟨v, hv.congr_identDistrib hXY⟩

theorem IsLowerSubPoisson.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hX : IsLowerSubPoisson X P) (hXY : IdentDistrib X Y P Q) :
    IsLowerSubPoisson Y Q :=
  IsUpperSubPoisson.congr_identDistrib hX hXY.neg

theorem IsSubPoisson.congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hX : IsSubPoisson X P) (hXY : IdentDistrib X Y P Q) :
    IsSubPoisson Y Q :=
  let ⟨v, hv⟩ := hX
  ⟨v, hv.congr_identDistrib hXY⟩

theorem HasLowerSubPoissonMGF.congr_ae {X Y : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : HasLowerSubPoissonMGF X v P) (hXY : X =ᵐ[P] Y) :
    HasLowerSubPoissonMGF Y v P :=
  HasUpperSubPoissonMGF.congr_ae hX hXY.neg

theorem HasSubPoissonMGF.congr_ae {X Y : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    (hX : HasSubPoissonMGF X v P) (hXY : X =ᵐ[P] Y) :
    HasSubPoissonMGF Y v P :=
  ⟨hX.upper.congr_ae hXY, hX.lower.congr_ae hXY⟩

@[simp, grind =]
theorem hasSubPoissonMGF_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω} :
    HasSubPoissonMGF X v P ↔
      HasUpperSubPoissonMGF X v P ∧ HasLowerSubPoissonMGF X v P :=
  ⟨fun h ↦ ⟨h.upper, h.lower⟩, fun ⟨hu, hl⟩ ↦ ⟨hu, hl⟩⟩

theorem hasUpperSubPoissonMGF_add_const_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    HasUpperSubPoissonMGF (fun ω ↦ X ω + c) v P ↔ HasUpperSubPoissonMGF X v P := by
  have hiff : Integrable (fun ω ↦ X ω + c) P ↔ Integrable X P :=
    ⟨fun h ↦ (h.sub (integrable_const c)).congr (ae_of_all _ fun ω ↦ by dsimp; ring),
      fun h ↦ h.add (integrable_const c)⟩
  constructor
  · intro h
    have hX : Integrable X P := hiff.mp h.integrable
    have hsub : ∀ ω : Ω, (X ω + c) - P[fun ω' ↦ X ω' + c] = X ω - P[X] := by
      intro ω
      rw [integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul]
      ring
    refine ⟨hX, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · simpa only [hsub] using h.integrable_exp_mul lam hlam
    · simpa only [hsub] using h.mgf_le lam hlam
  · intro h
    have hsub : ∀ ω : Ω, (X ω + c) - P[fun ω' ↦ X ω' + c] = X ω - P[X] := by
      intro ω
      rw [integral_add h.integrable (integrable_const c), integral_const, probReal_univ, one_smul]
      ring
    refine ⟨hiff.mpr h.integrable, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · simpa only [hsub] using h.integrable_exp_mul lam hlam
    · simpa only [hsub] using h.mgf_le lam hlam

theorem hasLowerSubPoissonMGF_add_const_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    HasLowerSubPoissonMGF (fun ω ↦ X ω + c) v P ↔ HasLowerSubPoissonMGF X v P := by
  have hneg : (-(fun ω ↦ X ω + c)) = fun ω ↦ (-X) ω + (-c) := by
    ext ω
    dsimp
    ring
  rw [hasLowerSubPoissonMGF_iff, hasLowerSubPoissonMGF_iff, hneg]
  exact hasUpperSubPoissonMGF_add_const_iff (-c)

theorem hasSubPoissonMGF_add_const_iff {X : Ω → ℝ} {v : ℝ≥0} {P : Measure Ω}
    [IsProbabilityMeasure P] (c : ℝ) :
    HasSubPoissonMGF (fun ω ↦ X ω + c) v P ↔ HasSubPoissonMGF X v P := by
  simp only [hasSubPoissonMGF_iff, hasUpperSubPoissonMGF_add_const_iff,
    hasLowerSubPoissonMGF_add_const_iff]

end SubPoissonDefs

/-! ### Optimal sub-Poisson variance proxy functionals -/

section OptimalVarProxyDefs

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Pointwise extended ratio `log E[exp (λ (X - E[X]))] / φ(|λ|)` in `[0, ∞]`, mapping
divergent exponential moments to `⊤`. -/
noncomputable def eRatioSubPoisson (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) : ℝ≥0∞ := by
  classical
  exact if eMgf (fun ω ↦ X ω - P[X]) P lam = ⊤ then ⊤
  else ENNReal.ofReal
    (Real.log (eMgf (fun ω ↦ X ω - P[X]) P lam).toReal /
      ProbabilityTheory.bennettPhi |lam|)

/-- Definitional unfolding of `eRatioSubPoisson`. -/
theorem eRatioSubPoisson_def (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    eRatioSubPoisson X P lam =
      if eMgf (fun ω ↦ X ω - P[X]) P lam = ⊤ then ⊤
      else ENNReal.ofReal
        (Real.log (eMgf (fun ω ↦ X ω - P[X]) P lam).toReal /
          ProbabilityTheory.bennettPhi |lam|) := by
  classical
  rfl

theorem eRatioSubPoisson_neg_lam (X : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    eRatioSubPoisson X P (-lam) = eRatioSubPoisson (-X) P lam := by
  have he : eMgf (fun ω ↦ X ω - P[X]) P (-lam) =
      eMgf (fun ω ↦ (-X) ω - P[-X]) P lam := by
    simp only [eMgf_def, Pi.neg_apply, integral_neg]
    congr 1 with ω
    congr 2
    ring
  simp only [eRatioSubPoisson_def, he, abs_neg]

theorem eRatioSubPoisson_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) (lam : ℝ) :
    eRatioSubPoisson X P lam = eRatioSubPoisson Y P lam := by
  have hm : P[X] = P[Y] := integral_congr_ae hXY
  have he : eMgf (fun ω ↦ X ω - P[X]) P lam = eMgf (fun ω ↦ Y ω - P[Y]) P lam :=
    eMgf_congr_ae (hXY.mono fun ω hω ↦ by simp [hω, hm]) lam
  simp only [eRatioSubPoisson_def, he]

theorem eRatioSubPoisson_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) (lam : ℝ) :
    eRatioSubPoisson X P lam = eRatioSubPoisson Y Q lam := by
  have hm : P[X] = Q[Y] := hXY.integral_eq
  have hid : IdentDistrib (fun ω ↦ X ω - P[X]) (fun ω' ↦ Y ω' - Q[Y]) P Q := by
    rw [← hm]
    exact hXY.sub_const _
  simp only [eRatioSubPoisson_def, eMgf_congr_identDistrib hid lam]

theorem eRatioSubPoisson_le_coe_iff {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) {lam : ℝ} (hlam : lam ≠ 0) (v : ℝ≥0) :
    eRatioSubPoisson X P lam ≤ (v : ℝ≥0∞) ↔
      Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P ∧
        mgf (fun ω ↦ X ω - P[X]) P lam ≤
          Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi |lam|) := by
  have hm : AEMeasurable (fun ω ↦ X ω - P[X]) P := hX.aemeasurable.sub_const _
  have hphi_pos : 0 < ProbabilityTheory.bennettPhi |lam| :=
    ProbabilityTheory.bennettPhi_pos (abs_ne_zero.mpr hlam)
  by_cases htop : eMgf (fun ω ↦ X ω - P[X]) P lam = ⊤
  · have hnot : ¬ Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P :=
      (eMgf_eq_top_iff_not_integrable hm lam).mp htop
    simp [eRatioSubPoisson_def, htop, hnot]
  · have hint : Integrable (fun ω ↦ Real.exp (lam * (X ω - P[X]))) P :=
      (eMgf_lt_top_iff_integrable hm lam).mp (lt_top_iff_ne_top.mpr htop)
    have htoReal : (eMgf (fun ω ↦ X ω - P[X]) P lam).toReal =
        mgf (fun ω ↦ X ω - P[X]) P lam := by
      rw [eMgf_eq_ofReal_mgf hint, ENNReal.toReal_ofReal mgf_nonneg]
    have hzero : P[fun ω ↦ X ω - P[X]] = 0 := by
      rw [integral_sub hX (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    have hge1 : 1 ≤ mgf (fun ω ↦ X ω - P[X]) P lam :=
      one_le_mgf_of_integral_eq_zero (hX.sub (integrable_const _)) hzero hint
    have hmgf_pos : 0 < mgf (fun ω ↦ X ω - P[X]) P lam := zero_lt_one.trans_le hge1
    simp only [eRatioSubPoisson_def, htop, ite_false, htoReal, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff v.coe_nonneg, div_le_iff₀ hphi_pos, hint, true_and]
    exact Real.log_le_iff_le_exp hmgf_pos

/-- Optimal upper sub-Poisson variance proxy `σ_{SP+}^2(X)` in `[0, ∞]`. -/
noncomputable def optUpperSubPoissonVarProxy (X : Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ lam : {lam : ℝ // 0 < lam}, eRatioSubPoisson X P lam.1

/-- Optimal lower sub-Poisson variance proxy `σ_{SP-}^2(X) = σ_{SP+}^2(-X)` in `[0, ∞]`. -/
noncomputable def optLowerSubPoissonVarProxy (X : Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  optUpperSubPoissonVarProxy (-X) P

/-- Optimal two-sided sub-Poisson variance proxy `σ_{SP}^2(X)` in `[0, ∞]`. -/
noncomputable def optSubPoissonVarProxy (X : Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ lam : {lam : ℝ // lam ≠ 0}, eRatioSubPoisson X P lam.1

/-- Definitional unfolding of `optUpperSubPoissonVarProxy`. -/
theorem optUpperSubPoissonVarProxy_def (X : Ω → ℝ) (P : Measure Ω) :
    optUpperSubPoissonVarProxy X P =
      ⨆ lam : {lam : ℝ // 0 < lam}, eRatioSubPoisson X P lam.1 := rfl

/-- Definitional unfolding of `optLowerSubPoissonVarProxy`. -/
theorem optLowerSubPoissonVarProxy_def (X : Ω → ℝ) (P : Measure Ω) :
    optLowerSubPoissonVarProxy X P = optUpperSubPoissonVarProxy (-X) P := rfl

/-- Definitional unfolding of `optSubPoissonVarProxy`. -/
theorem optSubPoissonVarProxy_def (X : Ω → ℝ) (P : Measure Ω) :
    optSubPoissonVarProxy X P =
      ⨆ lam : {lam : ℝ // lam ≠ 0}, eRatioSubPoisson X P lam.1 := rfl

@[simp, grind =]
theorem optLowerSubPoissonVarProxy_neg (X : Ω → ℝ) (P : Measure Ω) :
    optLowerSubPoissonVarProxy (-X) P = optUpperSubPoissonVarProxy X P := by
  simp [optLowerSubPoissonVarProxy_def]

@[simp, grind =]
theorem optUpperSubPoissonVarProxy_neg (X : Ω → ℝ) (P : Measure Ω) :
    optUpperSubPoissonVarProxy (-X) P = optLowerSubPoissonVarProxy X P := rfl

/-- The two-sided optimal sub-Poisson variance proxy equals the supremum of the upper and lower
optimal sub-Poisson variance proxies. -/
theorem optSubPoissonVarProxy_eq_sup (X : Ω → ℝ) (P : Measure Ω) :
    optSubPoissonVarProxy X P =
      optUpperSubPoissonVarProxy X P ⊔ optLowerSubPoissonVarProxy X P := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · refine le_sup_of_le_right ?_
      rw [optLowerSubPoissonVarProxy_def, optUpperSubPoissonVarProxy_def]
      have h_eq : eRatioSubPoisson X P lam = eRatioSubPoisson (-X) P (-lam) := by
        simpa using eRatioSubPoisson_neg_lam X P (-lam)
      rw [h_eq]
      exact le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubPoisson (-X) P μ.1)
        ⟨-lam, neg_pos.mpr hneg⟩
    · refine le_sup_of_le_left ?_
      exact le_iSup (fun (μ : {μ : ℝ // 0 < μ}) ↦ eRatioSubPoisson X P μ.1) ⟨lam, hpos⟩
  · refine sup_le ?_ ?_
    · refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
      exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubPoisson X P μ.1) ⟨lam, hlam.ne'⟩
    · refine iSup_le fun ⟨lam, hlam⟩ ↦ ?_
      rw [← eRatioSubPoisson_neg_lam]
      exact le_iSup (fun (μ : {μ : ℝ // μ ≠ 0}) ↦ eRatioSubPoisson X P μ.1)
        ⟨-lam, neg_ne_zero.mpr hlam.ne'⟩

@[simp, grind =]
theorem optSubPoissonVarProxy_neg (X : Ω → ℝ) (P : Measure Ω) :
    optSubPoissonVarProxy (-X) P = optSubPoissonVarProxy X P := by
  rw [optSubPoissonVarProxy_eq_sup, optSubPoissonVarProxy_eq_sup,
    optUpperSubPoissonVarProxy_neg, optLowerSubPoissonVarProxy_neg, sup_comm]

/-- Almost-sure equality preserves `optUpperSubPoissonVarProxy`. -/
theorem optUpperSubPoissonVarProxy_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) :
    optUpperSubPoissonVarProxy X P = optUpperSubPoissonVarProxy Y P := by
  simp only [optUpperSubPoissonVarProxy_def]
  congr 1 with ⟨lam, _⟩
  exact eRatioSubPoisson_congr_ae hXY lam

/-- Almost-sure equality preserves `optLowerSubPoissonVarProxy`. -/
theorem optLowerSubPoissonVarProxy_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) :
    optLowerSubPoissonVarProxy X P = optLowerSubPoissonVarProxy Y P :=
  optUpperSubPoissonVarProxy_congr_ae hXY.neg

/-- Almost-sure equality preserves `optSubPoissonVarProxy`. -/
theorem optSubPoissonVarProxy_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) :
    optSubPoissonVarProxy X P = optSubPoissonVarProxy Y P := by
  rw [optSubPoissonVarProxy_eq_sup, optSubPoissonVarProxy_eq_sup,
    optUpperSubPoissonVarProxy_congr_ae hXY, optLowerSubPoissonVarProxy_congr_ae hXY]

/-- Identical distribution preserves `optUpperSubPoissonVarProxy`. -/
theorem optUpperSubPoissonVarProxy_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) :
    optUpperSubPoissonVarProxy X P = optUpperSubPoissonVarProxy Y Q := by
  simp only [optUpperSubPoissonVarProxy_def]
  congr 1 with ⟨lam, _⟩
  exact eRatioSubPoisson_congr_identDistrib hXY lam

/-- Identical distribution preserves `optLowerSubPoissonVarProxy`. -/
theorem optLowerSubPoissonVarProxy_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) :
    optLowerSubPoissonVarProxy X P = optLowerSubPoissonVarProxy Y Q :=
  optUpperSubPoissonVarProxy_congr_identDistrib hXY.neg

/-- Identical distribution preserves `optSubPoissonVarProxy`. -/
theorem optSubPoissonVarProxy_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω}
    {Q : Measure Ω'} (hXY : IdentDistrib X Y P Q) :
    optSubPoissonVarProxy X P = optSubPoissonVarProxy Y Q := by
  rw [optSubPoissonVarProxy_eq_sup, optSubPoissonVarProxy_eq_sup,
    optUpperSubPoissonVarProxy_congr_identDistrib hXY,
    optLowerSubPoissonVarProxy_congr_identDistrib hXY]

/-- Adding a constant preserves `optUpperSubPoissonVarProxy`. -/
theorem optUpperSubPoissonVarProxy_add_const {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) (c : ℝ) :
    optUpperSubPoissonVarProxy (fun ω ↦ X ω + c) P = optUpperSubPoissonVarProxy X P := by
  have hsub : (fun ω ↦ (X ω + c) - P[fun ω ↦ X ω + c]) = fun ω ↦ X ω - P[X] := by
    ext ω
    rw [integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul]
    ring
  simp only [optUpperSubPoissonVarProxy_def, eRatioSubPoisson_def, hsub]

/-- Adding a constant preserves `optLowerSubPoissonVarProxy`. -/
theorem optLowerSubPoissonVarProxy_add_const {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) (c : ℝ) :
    optLowerSubPoissonVarProxy (fun ω ↦ X ω + c) P = optLowerSubPoissonVarProxy X P := by
  rw [optLowerSubPoissonVarProxy_def, optLowerSubPoissonVarProxy_def]
  have hneg : (-(fun ω ↦ X ω + c)) = fun ω ↦ (-X) ω + (-c) := by
    ext ω
    dsimp
    ring
  rw [hneg]
  exact optUpperSubPoissonVarProxy_add_const hX.neg (-c)

/-- Adding a constant preserves `optSubPoissonVarProxy`. -/
theorem optSubPoissonVarProxy_add_const {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Integrable X P) (c : ℝ) :
    optSubPoissonVarProxy (fun ω ↦ X ω + c) P = optSubPoissonVarProxy X P := by
  rw [optSubPoissonVarProxy_eq_sup, optSubPoissonVarProxy_eq_sup,
    optUpperSubPoissonVarProxy_add_const hX c, optLowerSubPoissonVarProxy_add_const hX c]

end OptimalVarProxyDefs

end Papers.arxiv_2508_12103
