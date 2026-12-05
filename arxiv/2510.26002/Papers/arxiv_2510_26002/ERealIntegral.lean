module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Renyi.Salicru
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.MeanInequalities

/-!
# Conjugate Rényi Exponents and Semi-Bounded Extended-Real Integrals

Conjugate Rényi exponents $\beta = \alpha / (\alpha - 1)$ and $\beta^* = \max(\beta, 2)$,
semi-bounded extended-real integrability (`HasERealIntegral`, `erealIntegral` in `EReal`),
change of measure under `withDensity`, affine transformation laws, and Hölder integrability
criteria for probability densities on probability spaces.

## Main declarations

* `Papers.arxiv_2510_26002.renyiConj`, `Papers.arxiv_2510_26002.renyiConjStar`: conjugate
  exponent $\beta = \alpha / (\alpha - 1)$ and truncated exponent $\beta^* = \max(\beta, 2)$.
* `Papers.arxiv_2510_26002.HasERealIntegral`, `Papers.arxiv_2510_26002.erealIntegral`:
  semi-bounded measurability and extended-real integral in `EReal`, with Bochner, `withDensity`,
  affine, monotonicity, and Hölder APIs.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Sections 2, 4, 6, 9, 10, and 11 (conjugate power notation in Section 2; existence of
  $\int g\,d\nu \in [-\infty, \infty)$ in Sections 4, 6, 9, and 11).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_26002

/-! ### Conjugate Rényi exponents -/

section ConjugateExponents

/-- Conjugate Rényi exponent $\beta = \alpha / (\alpha - 1)$ for $\alpha \in \mathbb{R}$. -/
noncomputable def renyiConj (α : ℝ) : ℝ := α / (α - 1)

/-- Definitional unfolding of `renyiConj`. -/
theorem renyiConj_def (α : ℝ) : renyiConj α = α / (α - 1) := by rfl

/-- Truncated conjugate exponent $\beta^* = \max(\beta, 2)$ for $\alpha \in \mathbb{R}$. -/
noncomputable def renyiConjStar (α : ℝ) : ℝ := max (renyiConj α) 2

/-- Definitional unfolding of `renyiConjStar`. -/
theorem renyiConjStar_def (α : ℝ) : renyiConjStar α = max (renyiConj α) 2 := by rfl

/-- For $1 < \alpha$, the conjugate exponent satisfies $1 < \beta$. -/
theorem one_lt_renyiConj {α : ℝ} (hα : 1 < α) : 1 < renyiConj α := by
  rw [renyiConj_def, one_lt_div (sub_pos.mpr hα)]; linarith

/-- For $1 < \alpha$, the conjugate exponent satisfies $0 < \beta$. -/
theorem renyiConj_pos {α : ℝ} (hα : 1 < α) : 0 < renyiConj α :=
  zero_lt_one.trans (one_lt_renyiConj hα)

/-- Algebraic identity $\beta - 1 = (\alpha - 1)^{-1}$ for $1 < \alpha$. -/
theorem renyiConj_sub_one {α : ℝ} (hα : 1 < α) : renyiConj α - 1 = (α - 1)⁻¹ := by
  have hsub : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [renyiConj_def]; field_simp [hsub]; ring

/-- Algebraic identity $\alpha (\beta - 1) = \beta$ for $1 < \alpha$. -/
theorem mul_renyiConj_sub_one {α : ℝ} (hα : 1 < α) : α * (renyiConj α - 1) = renyiConj α := by
  rw [renyiConj_sub_one hα, renyiConj_def, div_eq_mul_inv]

/-- Reciprocal identity $\alpha^{-1} + \beta^{-1} = 1$ for $1 < \alpha$. -/
theorem inv_add_inv_renyiConj {α : ℝ} (hα : 1 < α) : α⁻¹ + (renyiConj α)⁻¹ = 1 := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hsub : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [renyiConj_def, inv_div]; field_simp [hα0, hsub]; ring

/-- For $1 < \alpha$, the pair $(\alpha, \beta)$ is Hölder conjugate in `ℝ`. -/
theorem holderConjugate_renyiConj {α : ℝ} (hα : 1 < α) :
    Real.HolderConjugate α (renyiConj α) :=
  Real.holderConjugate_iff.mpr ⟨hα, inv_add_inv_renyiConj hα⟩

/-- Involution $\mathrm{renyiConj}(\mathrm{renyiConj}(\alpha)) = \alpha$ for $1 < \alpha$. -/
theorem renyiConj_renyiConj {α : ℝ} (hα : 1 < α) : renyiConj (renyiConj α) = α :=
  ((holderConjugate_renyiConj hα).symm.conjugate_eq).symm

/-- For $1 < \alpha$, we have $2 \le \beta$ if and only if $\alpha \le 2$. -/
theorem two_le_renyiConj_iff {α : ℝ} (hα : 1 < α) : 2 ≤ renyiConj α ↔ α ≤ 2 := by
  rw [renyiConj_def, le_div_iff₀ (sub_pos.mpr hα)]; constructor <;> intro h <;> linarith

/-- For $1 < \alpha$, we have $\beta \le 2$ if and only if $2 \le \alpha$. -/
theorem renyiConj_le_two_iff {α : ℝ} (hα : 1 < α) : renyiConj α ≤ 2 ↔ 2 ≤ α := by
  rw [renyiConj_def, div_le_iff₀ (sub_pos.mpr hα)]; constructor <;> intro h <;> linarith

/-- When $1 < \alpha \le 2$, the truncated exponent equals $\beta$. -/
theorem renyiConjStar_of_le_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) :
    renyiConjStar α = renyiConj α :=
  max_eq_left ((two_le_renyiConj_iff hα).mpr hα2)

/-- When $2 \le \alpha$, the truncated exponent equals $2$. -/
theorem renyiConjStar_of_two_le {α : ℝ} (hα2 : 2 ≤ α) : renyiConjStar α = 2 :=
  max_eq_right ((div_le_iff₀ (sub_pos.mpr (by linarith : 1 < α))).mpr (by linarith))

/-- For $1 < \alpha$, the truncated conjugate exponent satisfies $2 \le \beta^*$. -/
theorem two_le_renyiConjStar {α : ℝ} (hα : 1 < α) : 2 ≤ renyiConjStar α := by
  rcases le_or_gt α 2 with hα2 | hα2
  · rw [renyiConjStar_of_le_two hα hα2]; exact (two_le_renyiConj_iff hα).mpr hα2
  · rw [renyiConjStar_of_two_le hα2.le]

/-- For $1 < \alpha$, the inequality $\beta \le 2\beta^* - 2$ always holds. -/
theorem renyiConj_le_two_mul_renyiConjStar_sub_two {α : ℝ} (hα : 1 < α) :
    renyiConj α ≤ 2 * renyiConjStar α - 2 := by
  rcases le_or_gt α 2 with hα2 | hα2
  · rw [renyiConjStar_of_le_two hα hα2]
    linarith [(two_le_renyiConj_iff hα).mpr hα2]
  · rw [renyiConjStar_of_two_le hα2.le]
    linarith [(renyiConj_le_two_iff hα).mpr hα2.le]

end ConjugateExponents

/-! ### Extended semi-bounded integrals -/

section ERealIntegral

variable {E : Type*} [MeasurableSpace E]

/-- Semi-bounded measurability: $g$ is $\nu$-a.e. measurable and at least one of $g_+, g_-$ has
finite Lebesgue integral. -/
def HasERealIntegral (g : E → ℝ) (ν : Measure E) : Prop :=
  AEMeasurable g ν ∧
    ((∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≠ ∞ ∨ (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞)

/-- Definitional unfolding of `HasERealIntegral`. -/
theorem hasERealIntegral_def (g : E → ℝ) (ν : Measure E) :
    HasERealIntegral g ν ↔ AEMeasurable g ν ∧
      ((∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≠ ∞ ∨ (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞) := by rfl

/-- Simplification characterization of `HasERealIntegral`. -/
@[simp, grind =]
theorem hasERealIntegral_iff {g : E → ℝ} {ν : Measure E} :
    HasERealIntegral g ν ↔ AEMeasurable g ν ∧
      ((∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≠ ∞ ∨ (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞) := by rfl

/-- Extended-real integral $\int g\,d\nu \in [-\infty, +\infty]$ in `EReal`. -/
noncomputable def erealIntegral (g : E → ℝ) (ν : Measure E) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (g x) ∂ν : ℝ≥0∞) : EReal) -
    ((∫⁻ x, ENNReal.ofReal (-g x) ∂ν : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealIntegral`. -/
theorem erealIntegral_def (g : E → ℝ) (ν : Measure E) :
    erealIntegral g ν = ((∫⁻ x, ENNReal.ofReal (g x) ∂ν : ℝ≥0∞) : EReal) -
      ((∫⁻ x, ENNReal.ofReal (-g x) ∂ν : ℝ≥0∞) : EReal) := by rfl

private lemma lintegral_ofReal_lt_top_of_integrable {g : E → ℝ} {ν : Measure E}
    (hg : Integrable g ν) : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) < ∞ :=
  (lintegral_mono fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hg.hasFiniteIntegral

/-- Every function satisfying `HasERealIntegral g ν` is `ν`-a.e. measurable. -/
theorem HasERealIntegral.aemeasurable {g : E → ℝ} {ν : Measure E}
    (hg : HasERealIntegral g ν) : AEMeasurable g ν := hg.1

/-- Every Bochner-integrable real-valued function admits a semi-bounded extended-real integral. -/
theorem hasERealIntegral_of_integrable {g : E → ℝ} {ν : Measure E}
    (hg : Integrable g ν) : HasERealIntegral g ν :=
  ⟨hg.aemeasurable, Or.inl (lintegral_ofReal_lt_top_of_integrable hg).ne⟩

/-- For Bochner-integrable $g$, `erealIntegral g ν` equals the coerced Bochner integral. -/
theorem erealIntegral_of_integrable {g : E → ℝ} {ν : Measure E} (hg : Integrable g ν) :
    erealIntegral g ν = ((∫ x, g x ∂ν : ℝ) : EReal) := by
  have hneg : (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞ :=
    (lintegral_ofReal_lt_top_of_integrable hg.neg).ne
  rw [erealIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, EReal.coe_sub,
    EReal.coe_ennreal_toReal (lintegral_ofReal_lt_top_of_integrable hg).ne,
    EReal.coe_ennreal_toReal hneg]

/-- If $g$ is semi-bounded integrable and `erealIntegral g ν` is finite, then $g$ is
Bochner-integrable. -/
theorem integrable_of_hasERealIntegral_of_ne_bot_of_ne_top {g : E → ℝ} {ν : Measure E}
    (hg : HasERealIntegral g ν) (hbot : erealIntegral g ν ≠ ⊥) (htop : erealIntegral g ν ≠ ⊤) :
    Integrable g ν := by
  have hpos_ne : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≠ ∞ := fun hinf ↦ by
    rcases hg.2 with h1 | h2
    · exact h1 hinf
    · exact htop (by rw [erealIntegral_def, hinf, EReal.coe_ennreal_top,
        EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr h2)])
  have hneg_ne : (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞ := fun hinf ↦
    hbot (by rw [erealIntegral_def, hinf, EReal.coe_ennreal_top, EReal.sub_top])
  refine ⟨hg.1.aestronglyMeasurable, ?_⟩
  have habs : ∀ x : E, ‖g x‖ₑ = ENNReal.ofReal (g x) + ENNReal.ofReal (-g x) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (g x) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  simp_rw [HasFiniteIntegral, habs]
  rw [lintegral_add_left' hg.1.ennreal_ofReal]
  exact ENNReal.add_lt_top.mpr ⟨hpos_ne.lt_top, hneg_ne.lt_top⟩

private lemma erealIntegral_eq_bot_iff {g : E → ℝ} {ν : Measure E} :
    erealIntegral g ν = ⊥ ↔ (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) = ∞ := by
  refine ⟨fun hbot ↦ by_contra fun hfin ↦ ?_, fun hinf ↦ by
    rw [erealIntegral_def, hinf, EReal.coe_ennreal_top, EReal.sub_top]⟩
  rw [erealIntegral_def, sub_eq_add_neg] at hbot
  exact (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ennreal_ne_bot _,
    EReal.neg_eq_bot_iff.not.mpr (EReal.coe_ennreal_eq_top_iff.not.mpr hfin)⟩) hbot

private lemma erealIntegral_eq_top_iff {g : E → ℝ} {ν : Measure E} (hg : HasERealIntegral g ν) :
    erealIntegral g ν = ⊤ ↔ (∫⁻ x, ENNReal.ofReal (g x) ∂ν) = ∞ := by
  refine ⟨fun htop ↦ by_contra fun hfin ↦ ?_, fun hinf ↦ ?_⟩
  · rw [erealIntegral_def, sub_eq_add_neg] at htop
    exact (EReal.add_ne_top (EReal.coe_ennreal_eq_top_iff.not.mpr hfin)
      (EReal.neg_eq_top_iff.not.mpr (EReal.coe_ennreal_ne_bot _))) htop
  · have hneg : (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞ := hg.2.resolve_left (not_not.mpr hinf)
    rw [erealIntegral_def, hinf, EReal.coe_ennreal_top,
      EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg)]

/-- An a.e. nonnegative $\nu$-measurable function has a semi-bounded extended-real integral. -/
theorem hasERealIntegral_of_ae_nonneg {g : E → ℝ} {ν : Measure E}
    (hg_meas : AEMeasurable g ν) (hg : ∀ᵐ x ∂ν, 0 ≤ g x) : HasERealIntegral g ν := by
  refine ⟨hg_meas, Or.inr ?_⟩
  simp [(lintegral_congr_ae (hg.mono fun _ hx ↦
    ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx))).trans lintegral_zero]

/-- For an a.e. nonnegative function, `erealIntegral` equals the coerced Lebesgue integral. -/
theorem erealIntegral_of_ae_nonneg {g : E → ℝ} {ν : Measure E} (hg : ∀ᵐ x ∂ν, 0 ≤ g x) :
    erealIntegral g ν = ((∫⁻ x, ENNReal.ofReal (g x) ∂ν : ℝ≥0∞) : EReal) := by
  rw [erealIntegral_def, (lintegral_congr_ae (hg.mono fun _ hx ↦
    ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx))).trans lintegral_zero,
    EReal.coe_ennreal_zero, sub_zero]

/-- For an a.e. nonpositive function, `erealIntegral` equals minus the negative-part integral. -/
theorem erealIntegral_of_ae_nonpos {g : E → ℝ} {ν : Measure E} (hg : ∀ᵐ x ∂ν, g x ≤ 0) :
    erealIntegral g ν = -((∫⁻ x, ENNReal.ofReal (-g x) ∂ν : ℝ≥0∞) : EReal) := by
  rw [erealIntegral_def, (lintegral_congr_ae (hg.mono fun _ hx ↦
    ENNReal.ofReal_of_nonpos hx)).trans lintegral_zero, EReal.coe_ennreal_zero, zero_sub]

/-- Almost-everywhere congruence for `HasERealIntegral`. -/
theorem hasERealIntegral_congr_ae {g₁ g₂ : E → ℝ} {ν : Measure E} (h : g₁ =ᵐ[ν] g₂) :
    HasERealIntegral g₁ ν ↔ HasERealIntegral g₂ ν := by
  simp [hasERealIntegral_iff, aemeasurable_congr h,
    lintegral_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx),
    lintegral_congr_ae (h.mono fun _ hx ↦ congrArg (fun t ↦ ENNReal.ofReal (-t)) hx)]

/-- Almost-everywhere congruence for `erealIntegral`. -/
theorem erealIntegral_congr_ae {g₁ g₂ : E → ℝ} {ν : Measure E} (h : g₁ =ᵐ[ν] g₂) :
    erealIntegral g₁ ν = erealIntegral g₂ ν := by
  rw [erealIntegral_def, erealIntegral_def,
    lintegral_congr_ae (h.mono fun _ hx ↦ congrArg ENNReal.ofReal hx),
    lintegral_congr_ae (h.mono fun _ hx ↦ congrArg (fun t ↦ ENNReal.ofReal (-t)) hx)]

/-- Monotonicity of `erealIntegral` under $\nu$-a.e. pointwise inequalities. -/
theorem erealIntegral_mono_ae {g₁ g₂ : E → ℝ} {ν : Measure E} (hle : g₁ ≤ᵐ[ν] g₂) :
    erealIntegral g₁ ν ≤ erealIntegral g₂ ν := by
  rw [erealIntegral_def, erealIntegral_def]
  exact EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (hle.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)))
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae (hle.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal (neg_le_neg hx))))

private lemma lintegral_ofReal_add_const_ne_top_iff {g : E → ℝ} {ν : Measure E}
    [IsFiniteMeasure ν] (hg : AEMeasurable g ν) (b : ℝ) :
    (∫⁻ x, ENNReal.ofReal (g x + b) ∂ν) ≠ ∞ ↔ (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≠ ∞ := by
  have hle : ∀ (u : E → ℝ) (c : ℝ), AEMeasurable u ν →
      (∫⁻ x, ENNReal.ofReal (u x) ∂ν) ≠ ∞ → (∫⁻ x, ENNReal.ofReal (u x + c) ∂ν) ≠ ∞ := by
    intro u c hu hfin
    have hmono : (∫⁻ x, ENNReal.ofReal (u x + c) ∂ν) ≤
        (∫⁻ x, ENNReal.ofReal (u x) ∂ν) + ∫⁻ _ : E, ENNReal.ofReal c ∂ν := by
      rw [← lintegral_add_left' hu.ennreal_ofReal]
      exact lintegral_mono fun x ↦ ENNReal.ofReal_add_le
    refine (hmono.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin.lt_top, ?_⟩)).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)
  refine ⟨fun h ↦ ?_, hle g b hg⟩
  simpa using hle (fun x ↦ g x + b) (-b) (hg.add_const b) h

private lemma lintegral_ofReal_const_mul_eq {a : ℝ} (ha : 0 < a) {g : E → ℝ} {ν : Measure E}
    (hg : AEMeasurable g ν) :
    (∫⁻ x, ENNReal.ofReal (a * g x) ∂ν) = ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
  rw [← lintegral_const_mul'' _ hg.ennreal_ofReal]
  exact lintegral_congr fun x ↦ ENNReal.ofReal_mul ha.le

private lemma lintegral_ofReal_const_mul_ne_top_iff {a : ℝ} (ha : 0 < a) {g : E → ℝ} {ν : Measure E}
    (hg : AEMeasurable g ν) :
    (∫⁻ x, ENNReal.ofReal (a * g x) ∂ν) ≠ ∞ ↔ (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≠ ∞ := by
  rw [lintegral_ofReal_const_mul_eq ha hg]
  exact ⟨fun h ↦ (ENNReal.lt_top_of_mul_ne_top_right h (ENNReal.ofReal_pos.mpr ha).ne').ne,
    fun h ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top h⟩

private lemma lintegral_ofReal_neg_mul_ne_top_iff {a : ℝ} (ha : a < 0) {g : E → ℝ} {ν : Measure E}
    (hg : AEMeasurable g ν) :
    (∫⁻ x, ENNReal.ofReal (a * g x) ∂ν) ≠ ∞ ↔ (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞ := by
  simp_rw [show ∀ x, a * g x = (-a) * (-g x) from fun x ↦ by ring]
  exact lintegral_ofReal_const_mul_ne_top_iff (neg_pos.mpr ha) hg.neg

private lemma lintegral_ofReal_affine_pos_ne_top_iff {g : E → ℝ} {ν : Measure E}
    [IsFiniteMeasure ν] (hg : AEMeasurable g ν) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫⁻ x, ENNReal.ofReal (a * g x + b) ∂ν) ≠ ∞ ↔
      if 0 < a then (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≠ ∞
      else (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞ := by
  rw [lintegral_ofReal_add_const_ne_top_iff (hg.const_mul a) b]
  split_ifs with ha_pos
  · exact lintegral_ofReal_const_mul_ne_top_iff ha_pos hg
  · exact lintegral_ofReal_neg_mul_ne_top_iff
      (lt_of_le_of_ne (not_lt.mp ha_pos) ha) hg

private lemma lintegral_ofReal_affine_neg_ne_top_iff {g : E → ℝ} {ν : Measure E}
    [IsFiniteMeasure ν] (hg : AEMeasurable g ν) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫⁻ x, ENNReal.ofReal (-(a * g x + b)) ∂ν) ≠ ∞ ↔
      if 0 < a then (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) ≠ ∞
      else (∫⁻ x, ENNReal.ofReal (g x) ∂ν) ≠ ∞ := by
  simp_rw [show ∀ x, -(a * g x + b) = (-a) * g x + (-b) from fun x ↦ by ring]
  rw [lintegral_ofReal_affine_pos_ne_top_iff hg (neg_ne_zero.mpr ha) (-b)]
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [ite_eq_left (neg_pos.mpr ha_neg), ite_eq_right ha_neg.not_gt]
  · rw [ite_eq_right (neg_neg_of_pos ha_pos).not_gt, ite_eq_left ha_pos]

/-- Affine invariance of `HasERealIntegral` on finite measure spaces: for `a ≠ 0`,
`fun x ↦ a * g x + b` is semi-bounded integrable iff `g` is. -/
theorem hasERealIntegral_affine_iff {g : E → ℝ} {ν : Measure E} [IsFiniteMeasure ν]
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasERealIntegral (fun x ↦ a * g x + b) ν ↔ HasERealIntegral g ν := by
  have hae_meas : AEMeasurable (fun x ↦ a * g x + b) ν ↔ AEMeasurable g ν := by
    refine ⟨fun h ↦ ?_, fun h ↦ (h.const_mul a).add_const b⟩
    refine ((h.sub_const b).const_mul a⁻¹).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ha]
  refine ⟨fun ⟨hm, hor⟩ ↦ ?_, fun ⟨hm, hor⟩ ↦ ?_⟩
  · have hg := hae_meas.mp hm
    refine ⟨hg, ?_⟩
    rw [lintegral_ofReal_affine_pos_ne_top_iff hg ha b,
      lintegral_ofReal_affine_neg_ne_top_iff hg ha b] at hor
    split_ifs at hor with ha_pos
    · exact hor
    · exact hor.symm
  · refine ⟨hae_meas.mpr hm, ?_⟩
    rw [lintegral_ofReal_affine_pos_ne_top_iff hm ha b,
      lintegral_ofReal_affine_neg_ne_top_iff hm ha b]
    split_ifs with ha_pos
    · exact hor
    · exact hor.symm

/-- Affine linearity of `erealIntegral` on a probability space. -/
theorem erealIntegral_affine {g : E → ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hg : HasERealIntegral g ν) (a b : ℝ) :
    erealIntegral (fun x ↦ a * g x + b) ν = (a : EReal) * erealIntegral g ν + (b : EReal) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [erealIntegral_of_integrable (integrable_const b)]
  have hg_aff : HasERealIntegral (fun x ↦ a * g x + b) ν :=
    (hasERealIntegral_affine_iff ha b).mpr hg
  by_cases hbot : erealIntegral g ν = ⊥
  · have hneg_eq : (∫⁻ x, ENNReal.ofReal (-g x) ∂ν) = ∞ := erealIntegral_eq_bot_iff.mp hbot
    rw [hbot]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · have hpos_aff : (∫⁻ x, ENNReal.ofReal (a * g x + b) ∂ν) = ∞ := by
        by_contra hfin
        have h := (lintegral_ofReal_affine_pos_ne_top_iff hg.1 ha b).mp hfin
        rw [ite_eq_right ha_neg.not_gt] at h
        exact h hneg_eq
      rw [erealIntegral_eq_top_iff hg_aff |>.mpr hpos_aff,
        EReal.mul_bot_of_neg (EReal.coe_neg'.mpr ha_neg), EReal.top_add_coe]
    · have hneg_aff : (∫⁻ x, ENNReal.ofReal (-(a * g x + b)) ∂ν) = ∞ := by
        by_contra hfin
        have h := (lintegral_ofReal_affine_neg_ne_top_iff hg.1 ha b).mp hfin
        rw [ite_eq_left ha_pos] at h
        exact h hneg_eq
      rw [erealIntegral_eq_bot_iff.mpr hneg_aff,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr ha_pos), EReal.bot_add]
  · by_cases htop : erealIntegral g ν = ⊤
    · have hpos_eq : (∫⁻ x, ENNReal.ofReal (g x) ∂ν) = ∞ := (erealIntegral_eq_top_iff hg).mp htop
      rw [htop]
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
      · have hneg_aff : (∫⁻ x, ENNReal.ofReal (-(a * g x + b)) ∂ν) = ∞ := by
          by_contra hfin
          have h := (lintegral_ofReal_affine_neg_ne_top_iff hg.1 ha b).mp hfin
          rw [ite_eq_right ha_neg.not_gt] at h
          exact h hpos_eq
        rw [erealIntegral_eq_bot_iff.mpr hneg_aff,
          EReal.mul_top_of_neg (EReal.coe_neg'.mpr ha_neg), EReal.bot_add]
      · have hpos_aff : (∫⁻ x, ENNReal.ofReal (a * g x + b) ∂ν) = ∞ := by
          by_contra hfin
          have h := (lintegral_ofReal_affine_pos_ne_top_iff hg.1 ha b).mp hfin
          rw [ite_eq_left ha_pos] at h
          exact h hpos_eq
        rw [erealIntegral_eq_top_iff hg_aff |>.mpr hpos_aff,
          EReal.mul_top_of_pos (EReal.coe_pos.mpr ha_pos), EReal.top_add_coe]
    · have hint := integrable_of_hasERealIntegral_of_ne_bot_of_ne_top hg hbot htop
      have hint_aff : Integrable (fun x ↦ a * g x + b) ν :=
        (hint.const_mul a).add (integrable_const b)
      rw [erealIntegral_of_integrable hint_aff, erealIntegral_of_integrable hint,
        integral_add (hint.const_mul a) (integrable_const b), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul, ← EReal.coe_mul, ← EReal.coe_add]

private lemma lintegral_ofReal_withDensity_eq {μ : Measure E} {f g : E → ℝ}
    (hf : IsProbDensity μ f) (hg : AEMeasurable g μ) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x))) =
      ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ := by
  refine (lintegral_withDensity_eq_lintegral_mul₀
    (f := fun x ↦ ENNReal.ofReal (f x)) (g := fun x ↦ ENNReal.ofReal (g x))
    hf.aemeasurable.ennreal_ofReal hg.ennreal_ofReal).trans
    (lintegral_congr_ae (hf.ae_nonneg.mono fun x hfx ↦ ?_))
  dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul hfx]

/-- Change of measure for `HasERealIntegral` under `withDensity`. -/
theorem hasERealIntegral_withDensity_iff {μ : Measure E} {f g : E → ℝ}
    (hf : IsProbDensity μ f) (hg : AEMeasurable g μ) :
    HasERealIntegral g (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) ↔
      HasERealIntegral (fun x ↦ f x * g x) μ := by
  have hneg : (∫⁻ x, ENNReal.ofReal (-g x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x))) =
      ∫⁻ x, ENNReal.ofReal (-(f x * g x)) ∂μ := by
    simpa [mul_neg] using lintegral_ofReal_withDensity_eq hf hg.neg
  have hg_wd : AEMeasurable g (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have hfg : AEMeasurable (fun x ↦ f x * g x) μ := hf.aemeasurable.mul hg
  simp [hasERealIntegral_iff, hg_wd, hfg, lintegral_ofReal_withDensity_eq hf hg, hneg]

/-- Change of measure for `erealIntegral` under `withDensity`. -/
theorem erealIntegral_withDensity {μ : Measure E} {f g : E → ℝ}
    (hf : IsProbDensity μ f) (hg : AEMeasurable g μ) :
    erealIntegral g (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      erealIntegral (fun x ↦ f x * g x) μ := by
  have hneg : (∫⁻ x, ENNReal.ofReal (-g x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (f x))) =
      ∫⁻ x, ENNReal.ofReal (-(f x * g x)) ∂μ := by
    simpa [mul_neg] using lintegral_ofReal_withDensity_eq hf hg.neg
  rw [erealIntegral_def, erealIntegral_def, lintegral_ofReal_withDensity_eq hf hg, hneg]

/-- **Hölder integrability for conjugate exponents**: if $1 < \alpha$, $f \in L^\alpha(\mu)$, and
$u \in L^\beta(\mu)$, then $f u$ is $\mu$-integrable. -/
theorem integrable_mul_of_memLp {μ : Measure E} {α : ℝ} (hα : 1 < α) {f u : E → ℝ}
    (hf_lp : MemLp f (ENNReal.ofReal α) μ)
    (hu_lp : MemLp u (ENNReal.ofReal (renyiConj α)) μ) :
    Integrable (fun x ↦ f x * u x) μ := by
  have htriple : ENNReal.HolderConjugate (ENNReal.ofReal α) (ENNReal.ofReal (renyiConj α)) :=
    ⟨by rw [inv_one]; exact (holderConjugate_renyiConj hα).inv_add_inv_ennreal⟩
  exact hf_lp.integrable_mul hu_lp

/-- **Hölder integrability of the positive part**: if $1 < \alpha$, $g_+ \in L^\beta(\mu)$, and
$f \in L^\alpha(\mu)$ is a probability density, then $f g_+$ is $\mu$-integrable. -/
theorem integrable_mul_posPart_of_memLp {μ : Measure E} {α : ℝ} (hα : 1 < α) {f g : E → ℝ}
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    (hf_lp : MemLp f (ENNReal.ofReal α) μ) :
    Integrable (fun x ↦ f x * max (g x) 0) μ :=
  integrable_mul_of_memLp hα hf_lp hg_pos

/-- **Hölder semi-integrability**: if $1 < \alpha$, $g$ is $\mu$-measurable with
$g_+ \in L^\beta(\mu)$, and $f \in L^\alpha(\mu)$ is a probability density, then $f g$ admits a
semi-bounded extended-real integral under $\mu$. -/
theorem hasERealIntegral_mul_of_memLp_posPart {μ : Measure E} {α : ℝ} (hα : 1 < α) {f g : E → ℝ}
    (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    (hf : IsProbDensity μ f) (hf_lp : MemLp f (ENNReal.ofReal α) μ) :
    HasERealIntegral (fun x ↦ f x * g x) μ :=
  ⟨hf.aemeasurable.mul hg_meas, Or.inl <|
    ((lintegral_mono_ae (hf.ae_nonneg.mono fun _ hfx ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hfx))).trans_lt
      (lintegral_ofReal_lt_top_of_integrable
        (integrable_mul_posPart_of_memLp hα hg_pos hf_lp))).ne⟩

/-- If $1 < \alpha$, $g$ is $\mu$-measurable with $g_+ \in L^\beta(\mu)$, $f \in L^\alpha(\mu)$ is
a probability density, and $\int f g\,d\mu \ne -\infty$, then $f g$ is Bochner-integrable. -/
theorem integrable_mul_of_memLp_posPart_of_erealIntegral_ne_bot {μ : Measure E} {α : ℝ}
    (hα : 1 < α) {f g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg_pos : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    (hf : IsProbDensity μ f) (hf_lp : MemLp f (ENNReal.ofReal α) μ)
    (hne_bot : erealIntegral (fun x ↦ f x * g x) μ ≠ ⊥) :
    Integrable (fun x ↦ f x * g x) μ := by
  have hint_pos := integrable_mul_posPart_of_memLp hα hg_pos hf_lp
  have hpos_lt : (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) < ∞ :=
    (lintegral_mono_ae (hf.ae_nonneg.mono fun x hfx ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hfx))).trans_lt
      (lintegral_ofReal_lt_top_of_integrable hint_pos)
  have hneg_ne_top : (∫⁻ x, ENNReal.ofReal (-(f x * g x)) ∂μ) ≠ ∞ := fun htop ↦
    hne_bot (by rw [erealIntegral_def, htop, EReal.coe_ennreal_top, EReal.sub_top])
  refine ⟨(hf.aemeasurable.mul hg_meas).aestronglyMeasurable, ?_⟩
  have habs : ∀ x : E, ‖f x * g x‖ₑ =
      ENNReal.ofReal (f x * g x) + ENNReal.ofReal (-(f x * g x)) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (f x * g x) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  simp_rw [HasFiniteIntegral, habs]
  rw [lintegral_add_left' (f := fun x ↦ ENNReal.ofReal (f x * g x))
    (g := fun x ↦ ENNReal.ofReal (-(f x * g x))) (hf.aemeasurable.mul hg_meas).ennreal_ofReal]
  exact ENNReal.add_lt_top.mpr ⟨hpos_lt, hneg_ne_top.lt_top⟩

/-- For $0 < p$ and $\mu$-a.e. nonnegative $u \in L^p(\mu)$, $u^p$ is $\mu$-integrable. -/
theorem integrable_rpow_of_ae_nonneg_memLp {μ : Measure E} {p : ℝ} (hp : 0 < p)
    {u : E → ℝ} (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x) (hu : MemLp u (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ u x ^ p) μ := by
  have hint := hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  exact hint.congr (hu_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])

/-- For $0 < p$ and $u \in L^p(\mu)$, $|u|^p$ is $\mu$-integrable. -/
theorem integrable_abs_rpow_of_memLp {μ : Measure E} {p : ℝ} (hp : 0 < p)
    {u : E → ℝ} (hu : MemLp u (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ |u x| ^ p) μ := by
  have hint := hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  exact hint.congr (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])

/-- For $0 < p$ and $u \in L^p(\mu)$, `\|u\|_p^p = \int |u|^p d\mu`. -/
theorem eLpNorm_toReal_rpow_eq_integral_abs_rpow {μ : Measure E} {p : ℝ} (hp : 0 < p)
    {u : E → ℝ} (hu : MemLp u (ENNReal.ofReal p) μ) :
    (eLpNorm u (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, |u x| ^ p ∂μ := by
  have hint := integrable_abs_rpow_of_memLp hp hu
  have hnn : ∀ᵐ x ∂μ, 0 ≤ |u x| ^ p :=
    Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have heq : (fun x ↦ ‖u x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (|u x| ^ p) := funext fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div, heq,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    ← Real.rpow_mul (integral_nonneg_of_ae hnn), inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- For $0 < p$ and $\mu$-a.e. nonnegative $u$,
`∫⁻ ‖u x‖ₑ ^ p ∂μ = ∫⁻ ENNReal.ofReal (u x ^ p) ∂μ`. -/
theorem lintegral_enorm_rpow_eq_ofReal_rpow {μ : Measure E} {p : ℝ} (hp : 0 < p)
    {u : E → ℝ} (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x) :
    ∫⁻ x, ‖u x‖ₑ ^ p ∂μ = ∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ :=
  lintegral_congr_ae (hu_nn.mono fun _ hux ↦ by
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hux, ENNReal.ofReal_rpow_of_nonneg hux hp.le])

/-- For $\mu$-a.e. nonnegative $g \in L^p(\mu)$, $g_+ \in L^p(\mu)$. -/
theorem memLp_posPart_of_ae_nonneg {μ : Measure E} {p : ℝ≥0∞} {g : E → ℝ}
    (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x) (hg : MemLp g p μ) :
    MemLp (fun x ↦ max (g x) 0) p μ :=
  (memLp_congr_ae (hg_nonneg.mono fun _ hx ↦ max_eq_left hx)).mpr hg

/-- On a probability space, a probability density $f$ satisfies $1 \le \|f\|_\alpha$ for
$1 < \alpha$. -/
theorem one_le_eLpNorm_of_probDensity {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {f : E → ℝ} (hf : IsProbDensity μ f) :
    (1 : ℝ≥0∞) ≤ eLpNorm f (ENNReal.ofReal α) μ := by
  have hl1 : eLpNorm f 1 μ = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aemeasurable.aestronglyMeasurable]
    have heq : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) :=
      hf.ae_nonneg.mono fun _ hfx ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hfx]
    rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal hf.integrable hf.ae_nonneg,
      hf.integral_eq_one, ENNReal.ofReal_one]
  rw [← hl1]
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hα.le)

/-- For $1 < \alpha$ and a probability density $f$, $f \in L^\alpha(\mu)$ iff
$\int f^\alpha\,d\mu \ne \infty$. -/
theorem memLp_iff_lintegral_rpow_ne_top_of_probDensity {μ : Measure E} {α : ℝ}
    (hα : 1 < α) {f : E → ℝ} (hf : IsProbDensity μ f) :
    MemLp f (ENNReal.ofReal α) μ ↔ (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) ≠ ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top hf.aemeasurable.aestronglyMeasurable,
    ENNReal.toReal_ofReal hα0.le, lt_top_iff_ne_top,
    lintegral_enorm_rpow_eq_ofReal_rpow hα0 hf.ae_nonneg]

end ERealIntegral

end Papers.arxiv_2510_26002
