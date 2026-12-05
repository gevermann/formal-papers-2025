module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir R. Asadi, "Hierarchical Maximum
   Entropy via the Renormalization Group", arXiv:2509.01424 (v1),
   https://arxiv.org/abs/2509.01424. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Papers.arxiv_2509_01424.Preliminaries

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Generalized Renormalization Operator and Variational Identities

This module formalizes the foundational analytic ingredients of Section 6 ("Hierarchical Minimum
Relative Entropy") of Amir R. Asadi, "Hierarchical Maximum Entropy via the Renormalization Group"
(`arXiv:2509.01424v1`) under standard Lean axioms:

1. **Generalized renormalization operator (Definition 9)**: `generalizedRenormZ` and
   `generalizedRenorm`, representing the generalized escort distribution
   $\tilde{q}(x) = p_1(x)^\theta p_2(x)^{1-\theta} / \tilde{Z}$ with normalizing constant
   $\tilde{Z} = H_\theta(Q_1 \Vert Q_2)$, together with positivity, probability-measure, absolute
   continuity, density, and finite discrete counting characterizations
   (`generalizedRenormZ_pos_of_ac`, `isProbabilityMeasure_generalizedRenorm`,
   `generalizedRenorm_ac_right`, `generalizedRenorm_ac_left`, `generalizedRenormZ_withDensity`,
   `generalizedRenorm_withDensity`, `generalizedRenormZ_count`,
   `generalizedRenorm_count_singleton`).
2. **Tilted Rényi / Kullback–Leibler mixture identity (Lemma 15)**: extended-real
   (`tilted_renyi_kl_mixture_ennreal`, `tilted_renyi_kl_mixture_ereal`) and real-valued
   (`tilted_renyi_kl_mixture_real`) identities relating a convex combination of KL divergences
   $\theta D(P \Vert Q_1) + (1-\theta) D(P \Vert Q_2)$ to $D(P \Vert \tilde{Q}) - \log \tilde{Z}$.
3. **Gibbs variational identity for relative entropy (Lemma 16)**: extended-real
   (`gibbs_relative_entropy_ereal`) and real-valued (`gibbs_relative_entropy_real`) identities
   $D(P \Vert Q) + \lambda \mathbb{E}_P[f] = D(P \Vert Q_{\mathrm{tilted}}) - \log Z$.

## Main declarations

- `Papers.arxiv_2509_01424.generalizedRenormZ`,
  `Papers.arxiv_2509_01424.generalizedRenorm`,
  `Papers.arxiv_2509_01424.generalizedRenormZ_pos_of_ac`,
  `Papers.arxiv_2509_01424.isProbabilityMeasure_generalizedRenorm`,
  `Papers.arxiv_2509_01424.generalizedRenorm_ac_right`,
  `Papers.arxiv_2509_01424.generalizedRenorm_ac_left`,
  `Papers.arxiv_2509_01424.generalizedRenormZ_withDensity`,
  `Papers.arxiv_2509_01424.generalizedRenorm_withDensity`,
  `Papers.arxiv_2509_01424.generalizedRenormZ_count`,
  `Papers.arxiv_2509_01424.generalizedRenorm_count_singleton`.
- `Papers.arxiv_2509_01424.tilted_renyi_kl_mixture_ennreal`,
  `Papers.arxiv_2509_01424.tilted_renyi_kl_mixture_ereal`,
  `Papers.arxiv_2509_01424.tilted_renyi_kl_mixture_real`.
- `Papers.arxiv_2509_01424.gibbs_relative_entropy_ereal`,
  `Papers.arxiv_2509_01424.gibbs_relative_entropy_real`.

## Source correspondence

- `\label{sec: relative entropy}`
  (`Hierarchical_Maximum_Entropy.tex`, Definition 9):
  `generalizedRenormZ`, `generalizedRenorm`, `generalizedRenormZ_pos_of_ac`,
  `isProbabilityMeasure_generalizedRenorm`, `generalizedRenorm_ac_right`,
  `generalizedRenorm_ac_left`, `generalizedRenormZ_withDensity`, `generalizedRenorm_withDensity`,
  `generalizedRenormZ_count`, `generalizedRenorm_count_singleton`.
- `\label{lem: Tilted Renyi lemma main}` (Lemma 15): `tilted_renyi_kl_mixture_ennreal`,
  `tilted_renyi_kl_mixture_ereal`, `tilted_renyi_kl_mixture_real`.
- `\label{lem: Gibbs relative entropy}` (Lemma 16): `gibbs_relative_entropy_ereal`,
  `gibbs_relative_entropy_real`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_01424

/-! ### 1. Generalized renormalization operator -/

section GeneralizedRenorm

variable {α : Type*} [MeasurableSpace α]

/-- Normalizing constant `Z̃(Q₁, Q₂; θ)` of the generalized renormalization operator: equal to `1`
for `θ ≤ 0` or `1 ≤ θ`, and to `(InformationTheory.hellingerIntegral θ Q₁ Q₂).toReal` for
`0 < θ < 1`. -/
def generalizedRenormZ (Q₁ Q₂ : Measure α) (θ : ℝ) : ℝ :=
  if θ ≤ 0 then 1
  else if 1 ≤ θ then 1
  else (InformationTheory.hellingerIntegral θ Q₁ Q₂).toReal

/-- Definitional unfolding of `generalizedRenormZ`. -/
theorem generalizedRenormZ_def (Q₁ Q₂ : Measure α) (θ : ℝ) :
    generalizedRenormZ Q₁ Q₂ θ =
      if θ ≤ 0 then 1
      else if 1 ≤ θ then 1
      else (InformationTheory.hellingerIntegral θ Q₁ Q₂).toReal := rfl

/-- For `θ ≤ 0`, `generalizedRenormZ Q₁ Q₂ θ = 1`. -/
theorem generalizedRenormZ_of_le_zero (Q₁ Q₂ : Measure α) {θ : ℝ} (hθ : θ ≤ 0) :
    generalizedRenormZ Q₁ Q₂ θ = 1 := by
  rw [generalizedRenormZ_def, ite_eq_left hθ]

/-- At `θ = 0`, `generalizedRenormZ Q₁ Q₂ 0 = 1`. -/
@[simp, grind =]
theorem generalizedRenormZ_zero (Q₁ Q₂ : Measure α) :
    generalizedRenormZ Q₁ Q₂ 0 = 1 :=
  generalizedRenormZ_of_le_zero Q₁ Q₂ le_rfl

/-- For `1 ≤ θ`, `generalizedRenormZ Q₁ Q₂ θ = 1`. -/
theorem generalizedRenormZ_of_one_le (Q₁ Q₂ : Measure α) {θ : ℝ} (hθ : 1 ≤ θ) :
    generalizedRenormZ Q₁ Q₂ θ = 1 := by
  rw [generalizedRenormZ_def, ite_eq_right (not_le.mpr (zero_lt_one.trans_le hθ)), ite_eq_left hθ]

/-- At `θ = 1`, `generalizedRenormZ Q₁ Q₂ 1 = 1`. -/
@[simp, grind =]
theorem generalizedRenormZ_one (Q₁ Q₂ : Measure α) :
    generalizedRenormZ Q₁ Q₂ 1 = 1 :=
  generalizedRenormZ_of_one_le Q₁ Q₂ le_rfl

/-- For `0 < θ` and `θ < 1`, `generalizedRenormZ Q₁ Q₂ θ` is the real Hellinger integral. -/
theorem generalizedRenormZ_of_pos_of_lt_one (Q₁ Q₂ : Measure α) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    generalizedRenormZ Q₁ Q₂ θ = (InformationTheory.hellingerIntegral θ Q₁ Q₂).toReal := by
  rw [generalizedRenormZ_def, ite_eq_right (not_le.mpr hθ₀), ite_eq_right (not_le.mpr hθ₁)]

/-- `generalizedRenormZ Q₁ Q₂ θ` is always nonnegative. -/
theorem generalizedRenormZ_nonneg (Q₁ Q₂ : Measure α) (θ : ℝ) :
    0 ≤ generalizedRenormZ Q₁ Q₂ θ := by
  rw [generalizedRenormZ_def]
  split_ifs
  · exact zero_le_one
  · exact zero_le_one
  · exact ENNReal.toReal_nonneg

/-- For probability measures `Q₁, Q₂`, `generalizedRenormZ Q₁ Q₂ θ ≤ 1`. -/
theorem generalizedRenormZ_le_one (Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] (θ : ℝ) :
    generalizedRenormZ Q₁ Q₂ θ ≤ 1 := by
  rw [generalizedRenormZ_def]
  split_ifs with h0 h1
  · exact le_rfl
  · exact le_rfl
  · have hlt : θ < 1 := not_le.mp h1
    have hle := InformationTheory.hellingerIntegral_le_one (μ := Q₁) (ν := Q₂) hlt.le
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- Generalized renormalization operator `G(Q₁, Q₂; θ)` (generalized escort distribution):
equals `Q₂` for `θ ≤ 0`, `Q₁` for `1 ≤ θ`, and the normalized geometric interpolation
`H_θ(Q₁ ‖ Q₂)⁻¹ • (dQ₁/d(Q₁+Q₂))^θ (dQ₂/d(Q₁+Q₂))^{1-θ} d(Q₁+Q₂)` for `0 < θ < 1`. -/
def generalizedRenorm (Q₁ Q₂ : Measure α) (θ : ℝ) : Measure α :=
  if θ ≤ 0 then Q₂
  else if 1 ≤ θ then Q₁
  else (InformationTheory.hellingerIntegral θ Q₁ Q₂)⁻¹ •
    (Q₁ + Q₂).withDensity
      (fun x ↦ Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ))

/-- Definitional unfolding of `generalizedRenorm`. -/
theorem generalizedRenorm_def (Q₁ Q₂ : Measure α) (θ : ℝ) :
    generalizedRenorm Q₁ Q₂ θ =
      if θ ≤ 0 then Q₂
      else if 1 ≤ θ then Q₁
      else (InformationTheory.hellingerIntegral θ Q₁ Q₂)⁻¹ •
        (Q₁ + Q₂).withDensity
          (fun x ↦ Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ)) := rfl

/-- For `θ ≤ 0`, `generalizedRenorm Q₁ Q₂ θ = Q₂`. -/
theorem generalizedRenorm_of_le_zero (Q₁ Q₂ : Measure α) {θ : ℝ} (hθ : θ ≤ 0) :
    generalizedRenorm Q₁ Q₂ θ = Q₂ := by
  rw [generalizedRenorm_def, ite_eq_left hθ]

/-- At `θ = 0`, `generalizedRenorm Q₁ Q₂ 0 = Q₂`. -/
@[simp, grind =]
theorem generalizedRenorm_zero (Q₁ Q₂ : Measure α) :
    generalizedRenorm Q₁ Q₂ 0 = Q₂ :=
  generalizedRenorm_of_le_zero Q₁ Q₂ le_rfl

/-- For `1 ≤ θ`, `generalizedRenorm Q₁ Q₂ θ = Q₁`. -/
theorem generalizedRenorm_of_one_le (Q₁ Q₂ : Measure α) {θ : ℝ} (hθ : 1 ≤ θ) :
    generalizedRenorm Q₁ Q₂ θ = Q₁ := by
  rw [generalizedRenorm_def, ite_eq_right (not_le.mpr (zero_lt_one.trans_le hθ)), ite_eq_left hθ]

/-- At `θ = 1`, `generalizedRenorm Q₁ Q₂ 1 = Q₁`. -/
@[simp, grind =]
theorem generalizedRenorm_one (Q₁ Q₂ : Measure α) :
    generalizedRenorm Q₁ Q₂ 1 = Q₁ :=
  generalizedRenorm_of_one_le Q₁ Q₂ le_rfl

/-- For `0 < θ` and `θ < 1`, `generalizedRenorm Q₁ Q₂ θ` unfolds to the normalized geometric
density measure. -/
theorem generalizedRenorm_of_pos_of_lt_one (Q₁ Q₂ : Measure α) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    generalizedRenorm Q₁ Q₂ θ =
      (InformationTheory.hellingerIntegral θ Q₁ Q₂)⁻¹ •
        (Q₁ + Q₂).withDensity
          (fun x ↦ Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ)) := by
  rw [generalizedRenorm_def, ite_eq_right (not_le.mpr hθ₀), ite_eq_right (not_le.mpr hθ₁)]

instance instIsFiniteMeasureGeneralizedRenorm (Q₁ Q₂ : Measure α)
    [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] (θ : ℝ) :
    IsFiniteMeasure (generalizedRenorm Q₁ Q₂ θ) := by
  rw [generalizedRenorm_def]
  split_ifs with h0 h1
  · infer_instance
  · infer_instance
  · constructor
    have hθ₀ : 0 < θ := not_le.mp h0
    have hθ₁ : θ < 1 := not_le.mp h1
    have hνρ : Q₂ ≪ Q₁ + Q₂ := Measure.AbsolutelyContinuous.rfl.add_right' Q₁
    have hH : InformationTheory.hellingerIntegral θ Q₁ Q₂ =
        ∫⁻ x, Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ) ∂(Q₁ + Q₂) :=
      InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul hνρ hθ₀ hθ₁
    rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← hH]
    rcases eq_or_ne (InformationTheory.hellingerIntegral θ Q₁ Q₂) 0 with h0' | h0'
    · simp [h0']
    · rcases eq_or_ne (InformationTheory.hellingerIntegral θ Q₁ Q₂) ⊤ with htop | htop
      · simp [htop]
      · rw [ENNReal.inv_mul_cancel h0' htop]; exact ENNReal.one_lt_top

/-- When `Q₁ ≪ Q₂` for probability measures `Q₁, Q₂` and `0 ≤ θ ≤ 1`, the normalizing constant
`generalizedRenormZ Q₁ Q₂ θ` lies in `(0, 1]`. -/
theorem generalizedRenormZ_pos_of_ac (Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hac : Q₁ ≪ Q₂) :
    0 < generalizedRenormZ Q₁ Q₂ θ ∧ generalizedRenormZ Q₁ Q₂ θ ≤ 1 := by
  refine ⟨?_, generalizedRenormZ_le_one Q₁ Q₂ θ⟩
  rw [generalizedRenormZ_def]
  split_ifs with h0 h1
  · exact zero_lt_one
  · exact zero_lt_one
  · have hne0 : InformationTheory.hellingerIntegral θ Q₁ Q₂ ≠ 0 := by
      intro hzero
      rw [InformationTheory.hellingerIntegral_eq_zero_iff hθ₀ hθ₁] at hzero
      obtain ⟨S, _, hQ₁S, hQ₂Sc⟩ := hzero
      have hQ₁Sc : Q₁ Sᶜ = 0 := hac hQ₂Sc
      have huniv : Q₁ Set.univ = 0 := by
        rw [← Set.union_compl_self S]
        exact measure_union_null hQ₁S hQ₁Sc
      exact one_ne_zero ((measure_univ (μ := Q₁)).symm.trans huniv)
    have hlt_top : InformationTheory.hellingerIntegral θ Q₁ Q₂ < ⊤ :=
      (InformationTheory.hellingerIntegral_le_one hθ₁).trans_lt ENNReal.one_lt_top
    exact ENNReal.toReal_pos hne0 hlt_top.ne

/-- When `0 < generalizedRenormZ Q₁ Q₂ θ`, `generalizedRenorm Q₁ Q₂ θ` is a probability measure. -/
theorem isProbabilityMeasure_generalizedRenorm (Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂] {θ : ℝ}
    (hZ : 0 < generalizedRenormZ Q₁ Q₂ θ) :
    IsProbabilityMeasure (generalizedRenorm Q₁ Q₂ θ) := by
  rw [generalizedRenorm_def]
  split_ifs with h0 h1
  · infer_instance
  · infer_instance
  · constructor
    have hθ₀' : 0 < θ := not_le.mp h0
    have hθ₁' : θ < 1 := not_le.mp h1
    rw [generalizedRenormZ_of_pos_of_lt_one Q₁ Q₂ hθ₀' hθ₁', ENNReal.toReal_pos_iff] at hZ
    have hνρ : Q₂ ≪ Q₁ + Q₂ := Measure.AbsolutelyContinuous.rfl.add_right' Q₁
    have hH : InformationTheory.hellingerIntegral θ Q₁ Q₂ =
        ∫⁻ x, Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ) ∂(Q₁ + Q₂) :=
      InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul hνρ hθ₀' hθ₁'
    rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← hH, ENNReal.inv_mul_cancel hZ.1.ne' hZ.2.ne]

/-- For `0 ≤ θ < 1`, `generalizedRenorm Q₁ Q₂ θ` is absolutely continuous with respect to `Q₂`. -/
theorem generalizedRenorm_ac_right (Q₁ Q₂ : Measure α) [SigmaFinite Q₁] [SigmaFinite Q₂]
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    generalizedRenorm Q₁ Q₂ θ ≪ Q₂ := by
  rcases hθ₀.eq_or_lt with rfl | hθ₀'
  · rw [generalizedRenorm_zero]
  · rw [generalizedRenorm_of_pos_of_lt_one Q₁ Q₂ hθ₀' hθ₁]
    refine Measure.AbsolutelyContinuous.mk fun s hs hQ₂s ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs]
    have hνρ : Q₂ ≪ Q₁ + Q₂ := Measure.AbsolutelyContinuous.rfl.add_right' Q₁
    have hwd : ∫⁻ x in s, Q₂.rnDeriv (Q₁ + Q₂) x ∂(Q₁ + Q₂) = 0 := by
      rw [Measure.setLIntegral_rnDeriv' hνρ hs, hQ₂s]
    have hae : ∀ᵐ x ∂Q₁ + Q₂, x ∈ s → Q₂.rnDeriv (Q₁ + Q₂) x = 0 :=
      (setLIntegral_eq_zero_iff hs (Measure.measurable_rnDeriv Q₂ (Q₁ + Q₂))).mp hwd
    have hf_meas : Measurable
        (fun x ↦ Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ)) :=
      ((Measure.measurable_rnDeriv Q₁ (Q₁ + Q₂)).pow_const θ).mul
        ((Measure.measurable_rnDeriv Q₂ (Q₁ + Q₂)).pow_const (1 - θ))
    have hint0 : ∫⁻ x in s,
        Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ) ∂(Q₁ + Q₂) = 0 := by
      rw [setLIntegral_eq_zero_iff hs hf_meas]
      filter_upwards [hae] with x hx hxs
      simp [hx hxs, ENNReal.zero_rpow_of_pos (sub_pos.mpr hθ₁)]
    rw [hint0, mul_zero]

/-- For `0 < θ ≤ 1`, `generalizedRenorm Q₁ Q₂ θ` is absolutely continuous with respect to `Q₁`. -/
theorem generalizedRenorm_ac_left (Q₁ Q₂ : Measure α) [SigmaFinite Q₁] [SigmaFinite Q₂]
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    generalizedRenorm Q₁ Q₂ θ ≪ Q₁ := by
  rcases hθ₁.eq_or_lt with rfl | hθ₁'
  · rw [generalizedRenorm_one]
  · rw [generalizedRenorm_of_pos_of_lt_one Q₁ Q₂ hθ₀ hθ₁']
    refine Measure.AbsolutelyContinuous.mk fun s hs hQ₁s ↦ ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs]
    have hμρ : Q₁ ≪ Q₁ + Q₂ := Measure.AbsolutelyContinuous.rfl.add_right Q₂
    have hwd : ∫⁻ x in s, Q₁.rnDeriv (Q₁ + Q₂) x ∂(Q₁ + Q₂) = 0 := by
      rw [Measure.setLIntegral_rnDeriv' hμρ hs, hQ₁s]
    have hae : ∀ᵐ x ∂Q₁ + Q₂, x ∈ s → Q₁.rnDeriv (Q₁ + Q₂) x = 0 :=
      (setLIntegral_eq_zero_iff hs (Measure.measurable_rnDeriv Q₁ (Q₁ + Q₂))).mp hwd
    have hf_meas : Measurable
        (fun x ↦ Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ)) :=
      ((Measure.measurable_rnDeriv Q₁ (Q₁ + Q₂)).pow_const θ).mul
        ((Measure.measurable_rnDeriv Q₂ (Q₁ + Q₂)).pow_const (1 - θ))
    have hint0 : ∫⁻ x in s,
        Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ) ∂(Q₁ + Q₂) = 0 := by
      rw [setLIntegral_eq_zero_iff hs hf_meas]
      filter_upwards [hae] with x hx hxs
      simp [hx hxs, ENNReal.zero_rpow_of_pos hθ₀]
    rw [hint0, mul_zero]

/-- When `Q₁ ≪ Q₂` and `0 ≤ θ ≤ 1`, `generalizedRenorm Q₁ Q₂ θ ≪ Q₂` holds across the full closed
interval `[0, 1]`. -/
theorem generalizedRenorm_ac_right_of_ac (Q₁ Q₂ : Measure α) [SigmaFinite Q₁] [SigmaFinite Q₂]
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hac : Q₁ ≪ Q₂) :
    generalizedRenorm Q₁ Q₂ θ ≪ Q₂ := by
  rcases hθ₁.eq_or_lt with rfl | hθ₁'
  · rwa [generalizedRenorm_one]
  · exact generalizedRenorm_ac_right Q₁ Q₂ hθ₀ hθ₁'

private lemma withDensity_rnDeriv_rpow_mul (Q₁ Q₂ m : Measure α)
    [SigmaFinite Q₁] [SigmaFinite Q₂] [SigmaFinite m]
    (h₁ : Q₁ ≪ m) (h₂ : Q₂ ≪ m) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (Q₁ + Q₂).withDensity
        (fun x ↦ Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ)) =
      m.withDensity (fun x ↦ Q₁.rnDeriv m x ^ θ * Q₂.rnDeriv m x ^ (1 - θ)) := by
  let ρ := Q₁ + Q₂
  have hρm : ρ ≪ m := h₁.add_left h₂
  have hQ₁ρ : Q₁ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q₂
  have hQ₂ρ : Q₂ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' Q₁
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  have hf_meas : Measurable (fun x ↦ Q₁.rnDeriv ρ x ^ θ * Q₂.rnDeriv ρ x ^ (1 - θ)) :=
    ((Measure.measurable_rnDeriv Q₁ ρ).pow_const θ).mul
      ((Measure.measurable_rnDeriv Q₂ ρ).pow_const (1 - θ))
  have h1_eq := setLIntegral_withDensity_eq_setLIntegral_mul m
    (Measure.measurable_rnDeriv ρ m) hf_meas hs
  rw [Measure.withDensity_rnDeriv_eq ρ m hρm] at h1_eq
  change ∫⁻ x in s, Q₁.rnDeriv ρ x ^ θ * Q₂.rnDeriv ρ x ^ (1 - θ) ∂ρ = _
  rw [h1_eq]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv hQ₁ρ (κ := m),
    Measure.rnDeriv_mul_rnDeriv hQ₂ρ (κ := m), Measure.rnDeriv_lt_top ρ m] with x hx₁ hx₂ hr _
  simp only [Pi.mul_apply] at hx₁ hx₂ ⊢
  rw [← hx₁, ← hx₂]
  rcases eq_or_ne (ρ.rnDeriv m x) 0 with hr0 | hr0
  · simp [hr0, ENNReal.zero_rpow_of_pos hθ₀, ENNReal.zero_rpow_of_pos (sub_pos.mpr hθ₁)]
  · rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₀.le,
      ENNReal.mul_rpow_of_nonneg _ _ (sub_pos.mpr hθ₁).le]
    calc
      ρ.rnDeriv m x * (Q₁.rnDeriv ρ x ^ θ * Q₂.rnDeriv ρ x ^ (1 - θ))
        = (Q₁.rnDeriv ρ x ^ θ * Q₂.rnDeriv ρ x ^ (1 - θ)) *
            (ρ.rnDeriv m x ^ θ * ρ.rnDeriv m x ^ (1 - θ)) := by
          rw [← ENNReal.rpow_add _ _ hr0 hr.ne, add_sub_cancel, ENNReal.rpow_one, mul_comm]
      _ = (Q₁.rnDeriv ρ x ^ θ * ρ.rnDeriv m x ^ θ) *
            (Q₂.rnDeriv ρ x ^ (1 - θ) * ρ.rnDeriv m x ^ (1 - θ)) := by ac_rfl

private lemma integrable_density_of_isProbabilityMeasure (m : Measure α)
    {p : α → ℝ} (hp_meas : AEMeasurable p m) (hp_nn : 0 ≤ᵐ[m] p)
    [IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (p x))] :
    Integrable p m ∧ ∫ x, p x ∂m = 1 := by
  let Q := m.withDensity fun x ↦ ENNReal.ofReal (p x)
  have hlt : ∫⁻ x, ENNReal.ofReal (p x) ∂m ≠ ∞ := by
    have huniv : ∫⁻ x, ENNReal.ofReal (p x) ∂m = Q Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [huniv, measure_univ]; exact ENNReal.one_ne_top
  have hint : Integrable p m :=
    (lintegral_ofReal_ne_top_iff_integrable hp_meas.aestronglyMeasurable hp_nn).mp hlt
  refine ⟨hint, ?_⟩
  have hreal : Q.real Set.univ = ∫ x, p x ∂m := by
    have h := InformationTheory.weightedMeasure_real_univ hp_nn hint
    rwa [InformationTheory.weightedMeasure_def] at h
  rw [← hreal, probReal_univ]

/-- Density evaluation of `generalizedRenormZ`: when `Q₁` and `Q₂` have densities `p₁, p₂` with
respect to `m` and `0 ≤ θ ≤ 1`, `generalizedRenormZ Q₁ Q₂ θ = ∫ p₁^θ p₂^{1-θ} dm`. -/
theorem generalizedRenormZ_withDensity (m : Measure α) [SigmaFinite m] {p₁ p₂ : α → ℝ}
    (hp₁_meas : AEMeasurable p₁ m) (hp₂_meas : AEMeasurable p₂ m)
    (hp₁_nn : 0 ≤ᵐ[m] p₁) (hp₂_nn : 0 ≤ᵐ[m] p₂)
    [IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (p₁ x))]
    [IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (p₂ x))]
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    generalizedRenormZ (m.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
        (m.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) θ =
      ∫ x, p₁ x ^ θ * p₂ x ^ (1 - θ) ∂m := by
  let Q₁ := m.withDensity fun x ↦ ENNReal.ofReal (p₁ x)
  let Q₂ := m.withDensity fun x ↦ ENNReal.ofReal (p₂ x)
  obtain ⟨hp₁_int, hp₁_one⟩ := integrable_density_of_isProbabilityMeasure m hp₁_meas hp₁_nn
  obtain ⟨hp₂_int, hp₂_one⟩ := integrable_density_of_isProbabilityMeasure m hp₂_meas hp₂_nn
  rcases hθ₀.eq_or_lt with rfl | hθ₀'
  · rw [generalizedRenormZ_zero]
    symm
    refine (integral_congr_ae (ae_of_all m fun x ↦ ?_)).trans hp₂_one
    simp
  rcases hθ₁.eq_or_lt with rfl | hθ₁'
  · rw [generalizedRenormZ_one]
    symm
    refine (integral_congr_ae (ae_of_all m fun x ↦ ?_)).trans hp₁_one
    simp
  rw [generalizedRenormZ_of_pos_of_lt_one Q₁ Q₂ hθ₀' hθ₁',
    InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul (ρ := m)
      (withDensity_absolutelyContinuous m _) hθ₀' hθ₁']
  have hae : (fun x ↦ Q₁.rnDeriv m x ^ θ * Q₂.rnDeriv m x ^ (1 - θ)) =ᵐ[m]
      fun x ↦ ENNReal.ofReal (p₁ x ^ θ * p₂ x ^ (1 - θ)) := by
    filter_upwards [Measure.rnDeriv_withDensity₀ m hp₁_meas.ennreal_ofReal,
      Measure.rnDeriv_withDensity₀ m hp₂_meas.ennreal_ofReal, hp₁_nn, hp₂_nn] with x h₁ h₂ hx₁ hx₂
    rw [h₁, h₂, ENNReal.ofReal_rpow_of_nonneg hx₁ hθ₀'.le,
      ENNReal.ofReal_rpow_of_nonneg hx₂ (sub_pos.mpr hθ₁').le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hx₁ θ)]
  have hprod_nn : 0 ≤ᵐ[m] fun x ↦ p₁ x ^ θ * p₂ x ^ (1 - θ) := by
    filter_upwards [hp₁_nn, hp₂_nn] with x hx₁ hx₂
    exact mul_nonneg (Real.rpow_nonneg hx₁ θ) (Real.rpow_nonneg hx₂ _)
  have hint_prod : Integrable (fun x ↦ p₁ x ^ θ * p₂ x ^ (1 - θ)) m := by
    refine ((hp₁_int.const_mul θ).add (hp₂_int.const_mul (1 - θ))).mono'
      (((hp₁_meas.pow_const θ).mul (hp₂_meas.pow_const (1 - θ))).aestronglyMeasurable) ?_
    filter_upwards [hp₁_nn, hp₂_nn] with x hx₁ hx₂
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx₁ θ) (Real.rpow_nonneg hx₂ _))]
    exact Real.geom_mean_le_arith_mean2_weighted hθ₀'.le (sub_pos.mpr hθ₁').le hx₁ hx₂
      (add_sub_cancel θ 1)
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint_prod hprod_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hprod_nn)]

/-- Density evaluation of `generalizedRenorm`: when `Q₁` and `Q₂` have densities `p₁, p₂` with
respect to `m` and `0 ≤ θ ≤ 1`, `generalizedRenorm Q₁ Q₂ θ` has density
`p₁^θ p₂^{1-θ} / generalizedRenormZ Q₁ Q₂ θ` with respect to `m`. -/
theorem generalizedRenorm_withDensity (m : Measure α) [SigmaFinite m] {p₁ p₂ : α → ℝ}
    (hp₁_meas : AEMeasurable p₁ m) (hp₂_meas : AEMeasurable p₂ m)
    (hp₁_nn : 0 ≤ᵐ[m] p₁) (hp₂_nn : 0 ≤ᵐ[m] p₂)
    [IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (p₁ x))]
    [IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (p₂ x))]
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    generalizedRenorm (m.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
        (m.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) θ =
      m.withDensity (fun x ↦ ENNReal.ofReal (p₁ x ^ θ * p₂ x ^ (1 - θ) /
        generalizedRenormZ (m.withDensity fun x ↦ ENNReal.ofReal (p₁ x))
          (m.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) θ)) := by
  let Q₁ := m.withDensity fun x ↦ ENNReal.ofReal (p₁ x)
  let Q₂ := m.withDensity fun x ↦ ENNReal.ofReal (p₂ x)
  rcases hθ₀.eq_or_lt with rfl | hθ₀'
  · rw [generalizedRenorm_zero, generalizedRenormZ_zero]
    refine withDensity_congr_ae (hp₂_nn.mono fun x _ ↦ ?_)
    simp
  rcases hθ₁.eq_or_lt with rfl | hθ₁'
  · rw [generalizedRenorm_one, generalizedRenormZ_one]
    refine withDensity_congr_ae (hp₁_nn.mono fun x _ ↦ ?_)
    simp
  rw [generalizedRenorm_of_pos_of_lt_one Q₁ Q₂ hθ₀' hθ₁',
    withDensity_rnDeriv_rpow_mul Q₁ Q₂ m (withDensity_absolutelyContinuous m _)
      (withDensity_absolutelyContinuous m _) hθ₀' hθ₁']
  have hae : (fun x ↦ Q₁.rnDeriv m x ^ θ * Q₂.rnDeriv m x ^ (1 - θ)) =ᵐ[m]
      fun x ↦ ENNReal.ofReal (p₁ x ^ θ * p₂ x ^ (1 - θ)) := by
    filter_upwards [Measure.rnDeriv_withDensity₀ m hp₁_meas.ennreal_ofReal,
      Measure.rnDeriv_withDensity₀ m hp₂_meas.ennreal_ofReal, hp₁_nn, hp₂_nn] with x h₁ h₂ hx₁ hx₂
    rw [h₁, h₂, ENNReal.ofReal_rpow_of_nonneg hx₁ hθ₀'.le,
      ENNReal.ofReal_rpow_of_nonneg hx₂ (sub_pos.mpr hθ₁').le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hx₁ θ)]
  rw [withDensity_congr_ae hae]
  have hH_le : InformationTheory.hellingerIntegral θ Q₁ Q₂ ≤ 1 :=
    InformationTheory.hellingerIntegral_le_one hθ₁'.le
  have hH_ne_top : InformationTheory.hellingerIntegral θ Q₁ Q₂ ≠ ⊤ :=
    (hH_le.trans_lt ENNReal.one_lt_top).ne
  set Z := generalizedRenormZ Q₁ Q₂ θ
  have hZ_eq : Z = (InformationTheory.hellingerIntegral θ Q₁ Q₂).toReal :=
    generalizedRenormZ_of_pos_of_lt_one Q₁ Q₂ hθ₀' hθ₁'
  have hH_ofReal : InformationTheory.hellingerIntegral θ Q₁ Q₂ = ENNReal.ofReal Z := by
    rw [hZ_eq, ENNReal.ofReal_toReal hH_ne_top]
  rcases (generalizedRenormZ_nonneg Q₁ Q₂ θ).eq_or_lt with hZ0 | hZpos
  · change 0 = Z at hZ0
    have hH0 : InformationTheory.hellingerIntegral θ Q₁ Q₂ = 0 := by
      rw [hH_ofReal, ← hZ0, ENNReal.ofReal_zero]
    have hwd0 : m.withDensity (fun x ↦ ENNReal.ofReal (p₁ x ^ θ * p₂ x ^ (1 - θ))) = 0 := by
      rw [← Measure.measure_univ_eq_zero, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, ← lintegral_congr_ae hae,
        ← InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul (ρ := m)
          (withDensity_absolutelyContinuous m _) hθ₀' hθ₁', hH0]
    rw [hwd0, smul_zero]
    symm
    refine (withDensity_congr_ae (ae_of_all m fun x ↦ ?_)).trans withDensity_zero
    rw [← hZ0, div_zero, ENNReal.ofReal_zero]
    rfl
  · ext s hs
    have hf_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (p₁ x ^ θ * p₂ x ^ (1 - θ))) m :=
      ((hp₁_meas.pow_const θ).mul (hp₂_meas.pow_const (1 - θ))).ennreal_ofReal
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
      hH_ofReal, ← ENNReal.ofReal_inv_of_pos hZpos, ← lintegral_const_mul'' _ hf_ae.restrict]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), div_eq_inv_mul]

private lemma measurable_of_finite_singleton [Finite α] [MeasurableSingletonClass α]
    (f : α → ℝ) : Measurable f :=
  fun s _ ↦ (Set.to_countable (f ⁻¹' s)).measurableSet

private lemma eq_withDensity_count_real [Finite α] [MeasurableSingletonClass α]
    (Q : Measure α) [IsFiniteMeasure Q] :
    Q = (Measure.count : Measure α).withDensity (fun x ↦ ENNReal.ofReal (Q.real {x})) := by
  ext s _
  rw [← s.toFinite.coe_toFinset, ← sum_measure_singleton (s := s.toFinite.toFinset),
    ← sum_measure_singleton (s := s.toFinite.toFinset)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one, Measure.real, ENNReal.ofReal_toReal (measure_ne_top Q {x})]

/-- Discrete evaluation of `generalizedRenormZ` on a finite measurable singleton space:
for probability measures `Q₁, Q₂` and `0 ≤ θ ≤ 1`,
`generalizedRenormZ Q₁ Q₂ θ = ∑ x, Q₁(x)^θ * Q₂(x)^{1-θ}`. -/
theorem generalizedRenormZ_count [Fintype α] [MeasurableSingletonClass α]
    (Q₁ Q₂ : Measure α) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    generalizedRenormZ Q₁ Q₂ θ =
      ∑ x : α, (Q₁.real {x}) ^ θ * (Q₂.real {x}) ^ (1 - θ) := by
  have hm₁ : AEMeasurable (fun x : α ↦ Q₁.real {x}) Measure.count :=
    (measurable_of_finite_singleton _).aemeasurable
  have hm₂ : AEMeasurable (fun x : α ↦ Q₂.real {x}) Measure.count :=
    (measurable_of_finite_singleton _).aemeasurable
  have hp₁ : IsProbabilityMeasure
      ((Measure.count : Measure α).withDensity fun x ↦ ENNReal.ofReal (Q₁.real {x})) := by
    rwa [← eq_withDensity_count_real Q₁]
  have hp₂ : IsProbabilityMeasure
      ((Measure.count : Measure α).withDensity fun x ↦ ENNReal.ofReal (Q₂.real {x})) := by
    rwa [← eq_withDensity_count_real Q₂]
  conv_lhs => rw [eq_withDensity_count_real Q₁, eq_withDensity_count_real Q₂]
  rw [generalizedRenormZ_withDensity Measure.count hm₁ hm₂
      (ae_of_all _ fun _ ↦ measureReal_nonneg) (ae_of_all _ fun _ ↦ measureReal_nonneg) hθ₀ hθ₁,
    integral_fintype (μ := Measure.count) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Measure.real]

/-- Discrete singleton probability of `generalizedRenorm` on a finite measurable singleton space:
for probability measures `Q₁, Q₂` and `0 ≤ θ ≤ 1`,
`(generalizedRenorm Q₁ Q₂ θ).real {x} = Q₁(x)^θ * Q₂(x)^{1-θ} / generalizedRenormZ Q₁ Q₂ θ`. -/
theorem generalizedRenorm_count_singleton [Finite α] [MeasurableSingletonClass α]
    (Q₁ Q₂ : Measure α) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (x : α) :
    (generalizedRenorm Q₁ Q₂ θ).real {x} =
      ((Q₁.real {x}) ^ θ * (Q₂.real {x}) ^ (1 - θ)) / generalizedRenormZ Q₁ Q₂ θ := by
  have hm₁ : AEMeasurable (fun y : α ↦ Q₁.real {y}) Measure.count :=
    (measurable_of_finite_singleton _).aemeasurable
  have hm₂ : AEMeasurable (fun y : α ↦ Q₂.real {y}) Measure.count :=
    (measurable_of_finite_singleton _).aemeasurable
  have hp₁ : IsProbabilityMeasure
      ((Measure.count : Measure α).withDensity fun y ↦ ENNReal.ofReal (Q₁.real {y})) := by
    rwa [← eq_withDensity_count_real Q₁]
  have hp₂ : IsProbabilityMeasure
      ((Measure.count : Measure α).withDensity fun y ↦ ENNReal.ofReal (Q₂.real {y})) := by
    rwa [← eq_withDensity_count_real Q₂]
  have hwd := generalizedRenorm_withDensity Measure.count hm₁ hm₂
    (ae_of_all _ fun _ ↦ measureReal_nonneg) (ae_of_all _ fun _ ↦ measureReal_nonneg) hθ₀ hθ₁
  rw [← eq_withDensity_count_real Q₁, ← eq_withDensity_count_real Q₂] at hwd
  rw [hwd, Measure.real, withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one,
    ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg measureReal_nonneg _))
      (generalizedRenormZ_nonneg Q₁ Q₂ θ))]

end GeneralizedRenorm

/-! ### 2. Tilted Rényi and Kullback–Leibler mixture identity -/

section TiltedRenyiKL

variable {α : Type*} [MeasurableSpace α]

private lemma one_sub_toReal_rnDeriv_le_llr (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) :
    ∀ᵐ x ∂P, 1 - (Q.rnDeriv P x).toReal ≤ llr P Q x := by
  filter_upwards [Measure.inv_rnDeriv hPQ, Measure.rnDeriv_pos hPQ,
    hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with x hx hpos hlt
  rw [← hx, Pi.inv_apply, ENNReal.toReal_inv, llr_def]
  exact Real.one_sub_inv_le_log_of_pos (ENNReal.toReal_pos hpos.ne' hlt.ne)

private lemma ac_generalizedRenorm_iff (P Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hZ : 0 < generalizedRenormZ Q₁ Q₂ θ) :
    P ≪ generalizedRenorm Q₁ Q₂ θ ↔ P ≪ Q₁ ∧ P ≪ Q₂ := by
  refine ⟨fun h ↦ ⟨h.trans (generalizedRenorm_ac_left Q₁ Q₂ hθ₀ hθ₁.le),
    h.trans (generalizedRenorm_ac_right Q₁ Q₂ hθ₀.le hθ₁)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [generalizedRenorm_of_pos_of_lt_one Q₁ Q₂ hθ₀ hθ₁]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [generalizedRenormZ_of_pos_of_lt_one Q₁ Q₂ hθ₀ hθ₁, ENNReal.toReal_pos_iff] at hZ
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, mul_eq_zero] at h0
  have hint0 : ∫⁻ x in s,
      Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ) ∂(Q₁ + Q₂) = 0 :=
    h0.resolve_left (ENNReal.inv_ne_zero.mpr hZ.2.ne)
  have hae : ∀ᵐ x ∂Q₁ + Q₂, x ∈ s →
      Q₁.rnDeriv (Q₁ + Q₂) x ^ θ * Q₂.rnDeriv (Q₁ + Q₂) x ^ (1 - θ) = 0 :=
    (setLIntegral_eq_zero_iff hs (((Measure.measurable_rnDeriv Q₁ (Q₁ + Q₂)).pow_const θ).mul
      ((Measure.measurable_rnDeriv Q₂ (Q₁ + Q₂)).pow_const (1 - θ)))).mp hint0
  let A₁ := s ∩ {x | Q₁.rnDeriv (Q₁ + Q₂) x = 0}
  let A₂ := s ∩ {x | Q₁.rnDeriv (Q₁ + Q₂) x ≠ 0}
  have hA₁ : MeasurableSet A₁ :=
    hs.inter (measurableSet_eq_fun (Measure.measurable_rnDeriv Q₁ (Q₁ + Q₂)) measurable_const)
  have hA₂ : MeasurableSet A₂ :=
    hs.inter (measurableSet_eq_fun (Measure.measurable_rnDeriv Q₁ (Q₁ + Q₂)) measurable_const).compl
  have hs_union : s = A₁ ∪ A₂ := by
    ext x; simp only [A₁, A₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hx : Q₁.rnDeriv (Q₁ + Q₂) x = 0 <;> simp [hx]
  have hQ₁A₁ : Q₁ A₁ = 0 := by
    rw [← Measure.setLIntegral_rnDeriv' (Measure.AbsolutelyContinuous.rfl.add_right Q₂) hA₁,
      setLIntegral_eq_zero_iff hA₁ (Measure.measurable_rnDeriv Q₁ (Q₁ + Q₂))]
    exact Filter.Eventually.of_forall fun _ hx ↦ hx.2
  have hQ₂A₂ : Q₂ A₂ = 0 := by
    rw [← Measure.setLIntegral_rnDeriv' (Measure.AbsolutelyContinuous.rfl.add_right' Q₁) hA₂,
      setLIntegral_eq_zero_iff hA₂ (Measure.measurable_rnDeriv Q₂ (Q₁ + Q₂))]
    filter_upwards [hae] with x hx ⟨hxs, hx1⟩
    have hprod := hx hxs
    rw [mul_eq_zero, ENNReal.rpow_eq_zero_iff, ENNReal.rpow_eq_zero_iff] at hprod
    rcases hprod with (⟨h0', _⟩ | ⟨_, hneg⟩) | (⟨h0', _⟩ | ⟨_, hneg⟩)
    · exact absurd h0' hx1
    · linarith
    · exact h0'
    · linarith [sub_pos.mpr hθ₁]
  rw [hs_union]
  exact measure_union_null (h₁ hQ₁A₁) (h₂ hQ₂A₂)

private lemma llr_generalizedRenorm_ae (P Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hZ : 0 < generalizedRenormZ Q₁ Q₂ θ)
    (h₁ : P ≪ Q₁) (h₂ : P ≪ Q₂) :
    llr P (generalizedRenorm Q₁ Q₂ θ) =ᵐ[P]
      fun x ↦ θ * llr P Q₁ x + (1 - θ) * llr P Q₂ x + Real.log (generalizedRenormZ Q₁ Q₂ θ) := by
  let ρ := Q₁ + Q₂
  let Qtilde := generalizedRenorm Q₁ Q₂ θ
  let Z := generalizedRenormZ Q₁ Q₂ θ
  have hQ₁ρ : Q₁ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q₂
  have hQ₂ρ : Q₂ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' Q₁
  have hPQtilde : P ≪ Qtilde := (ac_generalizedRenorm_iff P Q₁ Q₂ hθ₀ hθ₁ hZ).mpr ⟨h₁, h₂⟩
  have hQtilderho : Qtilde ≪ ρ := by
    rw [show Qtilde = _ from generalizedRenorm_of_pos_of_lt_one Q₁ Q₂ hθ₀ hθ₁]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  have hZ_eq : Z = (InformationTheory.hellingerIntegral θ Q₁ Q₂).toReal :=
    generalizedRenormZ_of_pos_of_lt_one Q₁ Q₂ hθ₀ hθ₁
  have hH_pos_lt : 0 < InformationTheory.hellingerIntegral θ Q₁ Q₂ ∧
      InformationTheory.hellingerIntegral θ Q₁ Q₂ < ⊤ :=
    ENNReal.toReal_pos_iff.mp (hZ_eq ▸ hZ)
  have hH_ofReal : InformationTheory.hellingerIntegral θ Q₁ Q₂ = ENNReal.ofReal Z := by
    rw [hZ_eq, ENNReal.ofReal_toReal hH_pos_lt.2.ne]
  have hf_meas : Measurable (fun x ↦ Q₁.rnDeriv ρ x ^ θ * Q₂.rnDeriv ρ x ^ (1 - θ)) :=
    ((Measure.measurable_rnDeriv Q₁ ρ).pow_const θ).mul
      ((Measure.measurable_rnDeriv Q₂ ρ).pow_const (1 - θ))
  have hQtilde_eq : Qtilde = ρ.withDensity (fun x ↦
      ENNReal.ofReal Z⁻¹ * (Q₁.rnDeriv ρ x ^ θ * Q₂.rnDeriv ρ x ^ (1 - θ))) := by
    rw [show Qtilde = _ from generalizedRenorm_of_pos_of_lt_one Q₁ Q₂ hθ₀ hθ₁, hH_ofReal,
      ← ENNReal.ofReal_inv_of_pos hZ]
    ext s hs
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
      ← lintegral_const_mul'' _ hf_meas.aemeasurable]
  have hQtilde_rn : Qtilde.rnDeriv ρ =ᵐ[ρ]
      fun x ↦ ENNReal.ofReal Z⁻¹ * (Q₁.rnDeriv ρ x ^ θ * Q₂.rnDeriv ρ x ^ (1 - θ)) := by
    rw [hQtilde_eq]
    exact Measure.rnDeriv_withDensity ρ (measurable_const.mul hf_meas)
  have hq₁_pos : ∀ᵐ x ∂P, 0 < Q₁.rnDeriv ρ x := by
    have hN : Q₁ {x | Q₁.rnDeriv ρ x = 0} = 0 := by
      have hm : MeasurableSet {x | Q₁.rnDeriv ρ x = 0} :=
        measurableSet_eq_fun (Measure.measurable_rnDeriv Q₁ ρ) measurable_const
      rw [← Measure.setLIntegral_rnDeriv' hQ₁ρ hm,
        setLIntegral_eq_zero_iff hm (Measure.measurable_rnDeriv Q₁ ρ)]
      exact Filter.Eventually.of_forall fun _ hx ↦ hx
    have hPN : P {x | Q₁.rnDeriv ρ x = 0} = 0 := h₁ hN
    rw [ae_iff]; simpa [pos_iff_ne_zero] using hPN
  have hq₂_pos : ∀ᵐ x ∂P, 0 < Q₂.rnDeriv ρ x := by
    have hN : Q₂ {x | Q₂.rnDeriv ρ x = 0} = 0 := by
      have hm : MeasurableSet {x | Q₂.rnDeriv ρ x = 0} :=
        measurableSet_eq_fun (Measure.measurable_rnDeriv Q₂ ρ) measurable_const
      rw [← Measure.setLIntegral_rnDeriv' hQ₂ρ hm,
        setLIntegral_eq_zero_iff hm (Measure.measurable_rnDeriv Q₂ ρ)]
      exact Filter.Eventually.of_forall fun _ hx ↦ hx
    have hPN : P {x | Q₂.rnDeriv ρ x = 0} = 0 := h₂ hN
    rw [ae_iff]; simpa [pos_iff_ne_zero] using hPN
  filter_upwards [TauCeti.llr_add_llr h₁ (h₁.trans hQ₁ρ),
    TauCeti.llr_add_llr h₂ (h₂.trans hQ₂ρ),
    TauCeti.llr_add_llr hPQtilde (hPQtilde.trans hQtilderho),
    (h₁.trans hQ₁ρ).ae_le hQtilde_rn,
    hq₁_pos, hq₂_pos,
    (h₁.trans hQ₁ρ).ae_le (Measure.rnDeriv_lt_top Q₁ ρ),
    (h₂.trans hQ₂ρ).ae_le (Measure.rnDeriv_lt_top Q₂ ρ)]
    with x hc₁ hc₂ hctilde hrn hq₁_p hq₂_p hq₁_lt hq₂_lt
  simp only [Pi.add_apply] at hc₁ hc₂ hctilde
  have hr₁_pos : 0 < (Q₁.rnDeriv ρ x).toReal := ENNReal.toReal_pos hq₁_p.ne' hq₁_lt.ne
  have hr₂_pos : 0 < (Q₂.rnDeriv ρ x).toReal := ENNReal.toReal_pos hq₂_p.ne' hq₂_lt.ne
  have hllr_tilde : llr Qtilde ρ x =
      -Real.log Z + θ * llr Q₁ ρ x + (1 - θ) * llr Q₂ ρ x := by
    simp only [llr_def]
    rw [hrn, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      Real.log_mul (inv_pos.mpr hZ).ne'
        (mul_pos (Real.rpow_pos_of_pos hr₁_pos θ) (Real.rpow_pos_of_pos hr₂_pos _)).ne',
      Real.log_inv,
      Real.log_mul (Real.rpow_pos_of_pos hr₁_pos θ).ne' (Real.rpow_pos_of_pos hr₂_pos _).ne',
      Real.log_rpow hr₁_pos, Real.log_rpow hr₂_pos]
    ring
  have h1 : llr P Q₁ x = llr P ρ x - llr Q₁ ρ x := eq_sub_of_add_eq hc₁
  have h2 : llr P Q₂ x = llr P ρ x - llr Q₂ ρ x := eq_sub_of_add_eq hc₂
  have htilde : llr P Qtilde x = llr P ρ x - llr Qtilde ρ x := eq_sub_of_add_eq hctilde
  rw [htilde, hllr_tilde, h1, h2]
  ring

private lemma integrable_llr_generalizedRenorm_iff (P Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hZ : 0 < generalizedRenormZ Q₁ Q₂ θ)
    (h₁ : P ≪ Q₁) (h₂ : P ≪ Q₂) :
    Integrable (llr P (generalizedRenorm Q₁ Q₂ θ)) P ↔
      Integrable (llr P Q₁) P ∧ Integrable (llr P Q₂) P := by
  have hae := llr_generalizedRenorm_ae P Q₁ Q₂ hθ₀ hθ₁ hZ h₁ h₂
  refine ⟨fun hint ↦ ⟨?_, ?_⟩, fun ⟨hint₁, hint₂⟩ ↦ ?_⟩
  · refine TauCeti.integrable_llr_of_ae_le h₁
      (((hint.sub (integrable_const (Real.log (generalizedRenormZ Q₁ Q₂ θ)))).sub
        (((integrable_const (1 : ℝ)).sub
          (Measure.integrable_toReal_rnDeriv (μ := Q₂) (ν := P))).const_mul (1 - θ))).const_mul
        θ⁻¹) ?_
    filter_upwards [hae, one_sub_toReal_rnDeriv_le_llr P Q₂ h₂] with x hx hlow
    have hθ₁_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
    have hle : θ * llr P Q₁ x ≤
        llr P (generalizedRenorm Q₁ Q₂ θ) x - Real.log (generalizedRenormZ Q₁ Q₂ θ) -
          (1 - θ) * (1 - (Q₂.rnDeriv P x).toReal) := by
      have hmul := mul_le_mul_of_nonneg_left hlow hθ₁_pos.le
      linarith
    calc
      llr P Q₁ x = θ⁻¹ * (θ * llr P Q₁ x) := by rw [inv_mul_cancel_left₀ hθ₀.ne']
      _ ≤ θ⁻¹ * (llr P (generalizedRenorm Q₁ Q₂ θ) x -
            Real.log (generalizedRenormZ Q₁ Q₂ θ) -
            (1 - θ) * (1 - (Q₂.rnDeriv P x).toReal)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hθ₀.le)
  · refine TauCeti.integrable_llr_of_ae_le h₂
      (((hint.sub (integrable_const (Real.log (generalizedRenormZ Q₁ Q₂ θ)))).sub
        (((integrable_const (1 : ℝ)).sub
          (Measure.integrable_toReal_rnDeriv (μ := Q₁) (ν := P))).const_mul θ)).const_mul
        (1 - θ)⁻¹) ?_
    filter_upwards [hae, one_sub_toReal_rnDeriv_le_llr P Q₁ h₁] with x hx hlow
    have hθ₁_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
    have hle : (1 - θ) * llr P Q₂ x ≤
        llr P (generalizedRenorm Q₁ Q₂ θ) x - Real.log (generalizedRenormZ Q₁ Q₂ θ) -
          θ * (1 - (Q₁.rnDeriv P x).toReal) := by
      have hmul := mul_le_mul_of_nonneg_left hlow hθ₀.le
      linarith
    calc
      llr P Q₂ x = (1 - θ)⁻¹ * ((1 - θ) * llr P Q₂ x) := by
        rw [inv_mul_cancel_left₀ hθ₁_pos.ne']
      _ ≤ (1 - θ)⁻¹ * (llr P (generalizedRenorm Q₁ Q₂ θ) x -
            Real.log (generalizedRenormZ Q₁ Q₂ θ) -
            θ * (1 - (Q₁.rnDeriv P x).toReal)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hθ₁_pos.le)
  · rw [integrable_congr hae]
    exact ((hint₁.const_mul θ).add (hint₂.const_mul (1 - θ))).add (integrable_const _)

/-- **Tilted Rényi / KL mixture identity (extended nonnegative real form)**: for probability
measures `P, Q₁, Q₂`, `θ ∈ [0, 1]`, and `0 < generalizedRenormZ Q₁ Q₂ θ`,
`θ D(P ‖ Q₁) + (1 - θ) D(P ‖ Q₂) = D(P ‖ G(Q₁, Q₂; θ)) - log Z̃(Q₁, Q₂; θ)`. -/
theorem tilted_renyi_kl_mixture_ennreal (P Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hZ : 0 < generalizedRenormZ Q₁ Q₂ θ) :
    ENNReal.ofReal θ * InformationTheory.klDiv P Q₁ +
        ENNReal.ofReal (1 - θ) * InformationTheory.klDiv P Q₂ =
      InformationTheory.klDiv P (generalizedRenorm Q₁ Q₂ θ) +
        ENNReal.ofReal (-Real.log (generalizedRenormZ Q₁ Q₂ θ)) := by
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · simp [generalizedRenormZ_zero, generalizedRenorm_zero]
  rcases hθ.2.eq_or_lt with rfl | hθ₁
  · simp [generalizedRenormZ_one, generalizedRenorm_one]
  have hθ₁_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hprob : IsProbabilityMeasure (generalizedRenorm Q₁ Q₂ θ) :=
    isProbabilityMeasure_generalizedRenorm Q₁ Q₂ hZ
  have hZ_le_one : generalizedRenormZ Q₁ Q₂ θ ≤ 1 := generalizedRenormZ_le_one Q₁ Q₂ θ
  have hneg_log_nn : 0 ≤ -Real.log (generalizedRenormZ Q₁ Q₂ θ) :=
    neg_nonneg.mpr (Real.log_nonpos hZ.le hZ_le_one)
  by_cases hac : P ≪ Q₁ ∧ P ≪ Q₂
  swap
  · have hnot : ¬ P ≪ generalizedRenorm Q₁ Q₂ θ :=
      fun h ↦ hac ((ac_generalizedRenorm_iff P Q₁ Q₂ hθ₀ hθ₁ hZ).mp h)
    rw [InformationTheory.klDiv_of_not_ac hnot, top_add]
    rcases not_and_or.mp hac with h₁ | h₂
    · rw [InformationTheory.klDiv_of_not_ac h₁,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ₀).ne', top_add]
    · rw [InformationTheory.klDiv_of_not_ac h₂,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ₁_pos).ne', add_top]
  obtain ⟨h₁, h₂⟩ := hac
  have hPQtilde : P ≪ generalizedRenorm Q₁ Q₂ θ :=
    (ac_generalizedRenorm_iff P Q₁ Q₂ hθ₀ hθ₁ hZ).mpr ⟨h₁, h₂⟩
  by_cases hint : Integrable (llr P Q₁) P ∧ Integrable (llr P Q₂) P
  swap
  · have hnot_int : ¬ Integrable (llr P (generalizedRenorm Q₁ Q₂ θ)) P :=
      fun h ↦ hint ((integrable_llr_generalizedRenorm_iff P Q₁ Q₂ hθ₀ hθ₁ hZ h₁ h₂).mp h)
    rw [InformationTheory.klDiv_of_not_integrable hnot_int, top_add]
    rcases not_and_or.mp hint with hi₁ | hi₂
    · rw [InformationTheory.klDiv_of_not_integrable hi₁,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ₀).ne', top_add]
    · rw [InformationTheory.klDiv_of_not_integrable hi₂,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ₁_pos).ne', add_top]
  obtain ⟨hint₁, hint₂⟩ := hint
  have hint_tilde : Integrable (llr P (generalizedRenorm Q₁ Q₂ θ)) P :=
    (integrable_llr_generalizedRenorm_iff P Q₁ Q₂ hθ₀ hθ₁ hZ h₁ h₂).mpr ⟨hint₁, hint₂⟩
  have hnn₁ := InformationTheory.integral_llr_add_sub_measure_univ_nonneg h₁ hint₁
  have hnn₂ := InformationTheory.integral_llr_add_sub_measure_univ_nonneg h₂ hint₂
  have hnnt := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hPQtilde hint_tilde
  simp only [probReal_univ, add_sub_cancel_right] at hnn₁ hnn₂ hnnt
  rw [InformationTheory.klDiv_of_ac_of_integrable h₁ hint₁,
    InformationTheory.klDiv_of_ac_of_integrable h₂ hint₂,
    InformationTheory.klDiv_of_ac_of_integrable hPQtilde hint_tilde]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [← ENNReal.ofReal_mul hθ₀.le, ← ENNReal.ofReal_mul hθ₁_pos.le,
    ← ENNReal.ofReal_add (mul_nonneg hθ₀.le hnn₁) (mul_nonneg hθ₁_pos.le hnn₂),
    ← ENNReal.ofReal_add hnnt hneg_log_nn]
  congr 1
  rw [integral_congr_ae (llr_generalizedRenorm_ae P Q₁ Q₂ hθ₀ hθ₁ hZ h₁ h₂)]
  have hsum : Integrable (fun x ↦ θ * llr P Q₁ x + (1 - θ) * llr P Q₂ x) P :=
    (hint₁.const_mul θ).add (hint₂.const_mul (1 - θ))
  rw [integral_add hsum (integrable_const _), integral_add (hint₁.const_mul θ)
    (hint₂.const_mul (1 - θ)), integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **Tilted Rényi / KL mixture identity (extended real form)**: for probability measures
`P, Q₁, Q₂`, `θ ∈ [0, 1]`, and `0 < generalizedRenormZ Q₁ Q₂ θ`. -/
theorem tilted_renyi_kl_mixture_ereal (P Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hZ : 0 < generalizedRenormZ Q₁ Q₂ θ) :
    ((ENNReal.ofReal θ * InformationTheory.klDiv P Q₁ +
        ENNReal.ofReal (1 - θ) * InformationTheory.klDiv P Q₂ : ℝ≥0∞) : EReal) =
      (InformationTheory.klDiv P (generalizedRenorm Q₁ Q₂ θ) : EReal) -
        ((Real.log (generalizedRenormZ Q₁ Q₂ θ) : ℝ) : EReal) := by
  rw [tilted_renyi_kl_mixture_ennreal P Q₁ Q₂ hθ hZ, EReal.coe_ennreal_add,
    EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr
      (Real.log_nonpos hZ.le (generalizedRenormZ_le_one Q₁ Q₂ θ))), EReal.coe_neg, sub_eq_add_neg]

/-- When `klDiv P Q₁ ≠ ⊤` and `klDiv P Q₂ ≠ ⊤` for probability measures `P, Q₁, Q₂` and
`θ ∈ [0, 1]`, the normalizing constant `generalizedRenormZ Q₁ Q₂ θ` is strictly positive. -/
theorem generalizedRenormZ_pos_of_klDiv_ne_top (P Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : InformationTheory.klDiv P Q₁ ≠ ⊤) (h₂ : InformationTheory.klDiv P Q₂ ≠ ⊤) :
    0 < generalizedRenormZ Q₁ Q₂ θ := by
  have hac₁ : P ≪ Q₁ := (InformationTheory.klDiv_ne_top_iff.mp h₁).1
  have hac₂ : P ≪ Q₂ := (InformationTheory.klDiv_ne_top_iff.mp h₂).1
  rw [generalizedRenormZ_def]
  split_ifs with h0 h1
  · exact zero_lt_one
  · exact zero_lt_one
  · have hne0 : InformationTheory.hellingerIntegral θ Q₁ Q₂ ≠ 0 := by
      intro hzero
      rw [InformationTheory.hellingerIntegral_eq_zero_iff hθ.1 hθ.2] at hzero
      obtain ⟨S, _, hQ₁S, hQ₂Sc⟩ := hzero
      have huniv : P Set.univ = 0 := by
        rw [← Set.union_compl_self S]
        exact measure_union_null (hac₁ hQ₁S) (hac₂ hQ₂Sc)
      exact one_ne_zero ((measure_univ (μ := P)).symm.trans huniv)
    have hlt_top : InformationTheory.hellingerIntegral θ Q₁ Q₂ < ⊤ :=
      (InformationTheory.hellingerIntegral_le_one hθ.2).trans_lt ENNReal.one_lt_top
    exact ENNReal.toReal_pos hne0 hlt_top.ne

/-- When `klDiv P Q₁ ≠ ⊤` and `klDiv P Q₂ ≠ ⊤` for probability measures `P, Q₁, Q₂` and
`θ ∈ [0, 1]`, `klDiv P (generalizedRenorm Q₁ Q₂ θ) ≠ ⊤`. -/
theorem klDiv_generalizedRenorm_ne_top (P Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : InformationTheory.klDiv P Q₁ ≠ ⊤) (h₂ : InformationTheory.klDiv P Q₂ ≠ ⊤) :
    InformationTheory.klDiv P (generalizedRenorm Q₁ Q₂ θ) ≠ ⊤ := by
  have hZ := generalizedRenormZ_pos_of_klDiv_ne_top P Q₁ Q₂ hθ h₁ h₂
  have hid := tilted_renyi_kl_mixture_ennreal P Q₁ Q₂ hθ hZ
  have hlhs_ne : ENNReal.ofReal θ * InformationTheory.klDiv P Q₁ +
      ENNReal.ofReal (1 - θ) * InformationTheory.klDiv P Q₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂⟩
  rw [hid] at hlhs_ne
  exact (ENNReal.add_ne_top.mp hlhs_ne).1

/-- **Tilted Rényi / KL mixture identity (real-valued form)**: when `klDiv P Q₁ ≠ ⊤` and
`klDiv P Q₂ ≠ ⊤` for probability measures `P, Q₁, Q₂` and `θ ∈ [0, 1]`,
`θ * klDivReal P Q₁ + (1 - θ) * klDivReal P Q₂` equals
`klDivReal P (generalizedRenorm Q₁ Q₂ θ) - Real.log (generalizedRenormZ Q₁ Q₂ θ)`. -/
theorem tilted_renyi_kl_mixture_real (P Q₁ Q₂ : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : InformationTheory.klDiv P Q₁ ≠ ⊤) (h₂ : InformationTheory.klDiv P Q₂ ≠ ⊤) :
    θ * klDivReal P Q₁ + (1 - θ) * klDivReal P Q₂ =
      klDivReal P (generalizedRenorm Q₁ Q₂ θ) - Real.log (generalizedRenormZ Q₁ Q₂ θ) := by
  have hZ := generalizedRenormZ_pos_of_klDiv_ne_top P Q₁ Q₂ hθ h₁ h₂
  have htilde_ne := klDiv_generalizedRenorm_ne_top P Q₁ Q₂ hθ h₁ h₂
  have hZ_le_one := generalizedRenormZ_le_one Q₁ Q₂ θ
  have hneg_log_nn : 0 ≤ -Real.log (generalizedRenormZ Q₁ Q₂ θ) :=
    neg_nonneg.mpr (Real.log_nonpos hZ.le hZ_le_one)
  have hid := congrArg ENNReal.toReal (tilted_renyi_kl_mixture_ennreal P Q₁ Q₂ hθ hZ)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hθ.2),
    ENNReal.toReal_add htilde_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hneg_log_nn] at hid
  rw [klDivReal_def, klDivReal_def, klDivReal_def]
  linarith

end TiltedRenyiKL

/-! ### 3. Gibbs variational identity for relative entropy -/

section GibbsRelEntropy

variable {α : Type*} [MeasurableSpace α]

/-- **Gibbs variational identity for relative entropy (extended real form)**: for probability
measures `P, Q`, `f : α → ℝ`, and `lam : ℝ` with `exp (-lam * f)` `Q`-integrable and
`f` `P`-integrable,
`D(P ‖ Q) + lam * E_P[f] = D(P ‖ Q.tilted (-lam * f)) - log ∫ exp(-lam * f) dQ`. -/
theorem gibbs_relative_entropy_ereal (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → ℝ} (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) Q) (hfP : Integrable f P) :
    (InformationTheory.klDiv P Q : EReal) + ((lam * ∫ x, f x ∂P : ℝ) : EReal) =
      (InformationTheory.klDiv P (Q.tilted fun x ↦ -lam * f x) : EReal) -
        ((Real.log (∫ x, Real.exp (-lam * f x) ∂Q) : ℝ) : EReal) := by
  have h1 := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := Q) (μ := P)
    (f := fun x ↦ -lam * f x) hexp (hfP.const_mul (-lam))
  have h2 : (InformationTheory.klDiv P Q : EReal) = TauCeti.boltzmannEntropy Q P :=
    TauCeti.klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)
  rw [probReal_univ, one_mul, integral_const_mul (-lam) f, ← h2] at h1
  by_cases htop : InformationTheory.klDiv P Q = ⊤
  · rw [htop, EReal.coe_ennreal_top] at h1 ⊢
    rw [EReal.top_sub_coe, EReal.top_add_coe,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.top_add_coe, EReal.top_sub_coe] at h1
    rw [h1, EReal.top_add_coe, EReal.top_sub_coe]
  · set r : ℝ := (InformationTheory.klDiv P Q).toReal
    have hr : (InformationTheory.klDiv P Q : EReal) = (r : EReal) :=
      (EReal.coe_ennreal_toReal htop).symm
    rw [hr] at h1 ⊢
    rw [h1]
    simp only [← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring

/-- Finiteness of `klDiv P Q` transfers to `klDiv P (Q.tilted (-lam * f))` under the Gibbs
integrability hypotheses. -/
theorem klDiv_tilted_ne_top_of_klDiv_ne_top (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → ℝ} (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) Q) (hfP : Integrable f P)
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    InformationTheory.klDiv P (Q.tilted fun x ↦ -lam * f x) ≠ ⊤ := by
  have hid := gibbs_relative_entropy_ereal P Q lam hexp hfP
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add] at hid
  intro htop
  rw [htop, EReal.coe_ennreal_top, EReal.top_sub_coe] at hid
  exact EReal.coe_ne_top _ hid

/-- Conversely, finiteness of `klDiv P (Q.tilted (-lam * f))` transfers back to `klDiv P Q` under
the Gibbs integrability hypotheses. -/
theorem klDiv_ne_top_of_klDiv_tilted_ne_top (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → ℝ} (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) Q) (hfP : Integrable f P)
    (hfin : InformationTheory.klDiv P (Q.tilted fun x ↦ -lam * f x) ≠ ⊤) :
    InformationTheory.klDiv P Q ≠ ⊤ := by
  have hid := gibbs_relative_entropy_ereal P Q lam hexp hfP
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_sub] at hid
  intro htop
  rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hid
  exact EReal.coe_ne_top _ hid.symm

/-- **Gibbs variational identity for relative entropy (real-valued form)**: when `klDiv P Q ≠ ⊤`,
`klDivReal P Q + lam * ∫ x, f x ∂P = klDivReal P (Q.tilted (-lam * f)) - log ∫ exp(-lam * f) dQ`. -/
theorem gibbs_relative_entropy_real (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → ℝ} (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) Q) (hfP : Integrable f P)
    (hfin : InformationTheory.klDiv P Q ≠ ⊤) :
    klDivReal P Q + lam * ∫ x, f x ∂P =
      klDivReal P (Q.tilted fun x ↦ -lam * f x) - Real.log (∫ x, Real.exp (-lam * f x) ∂Q) := by
  have hfin' := klDiv_tilted_ne_top_of_klDiv_ne_top P Q lam hexp hfP hfin
  have hid := gibbs_relative_entropy_ereal P Q lam hexp hfP
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_ennreal_toReal hfin',
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hid
  exact hid

end GibbsRelEntropy

end Papers.arxiv_2509_01424

end
