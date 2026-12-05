module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Ceresa Dussel, Julián Fernández
   Bonder, Ariel Salort, "$\Gamma-$convergence of energy functionals in fractional Orlicz spaces
   beyond the $\Delta_2$ condition", arXiv:2502.07568 (v2), https://arxiv.org/abs/2502.07568.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2502_07568.PeridynamicDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Peridynamic Fractional $A$-Energies and Matuszewska Growth at Zero (`arXiv:2502.07568v2`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 4 ("Peridynamic Operator", lines 741–825) and the local $\Delta_2^0$ condition
(Section 2.1, lines 255–258) of Ignacio Ceresa Dussel, Julián Fernández Bonder, and Ariel Salort,
*$\Gamma$-convergence of energy functionals in fractional Orlicz spaces beyond the $\Delta_2$
condition*, `arXiv:2502.07568v2` (`CFBS_arxiv.tex`), on nontrivial
finite-dimensional real inner product spaces `E` equipped with an additive Haar measure `μ` and real
$N$-functions `A : ℝ → ℝ` (`MeasureTheory.IsNFunction`).

## Main declarations

* **Matuszewska characterization**:
  `matuszewskaZero_lt_top_of_satisfiesDelta2Zero`,
  `matuszewskaZero_eq_top_of_not_satisfiesDelta2Zero`,
  `hasRapidDecayAtZero_iff_matuszewskaZero_eq_zero`,
  `matuszewskaZero_of_hasRapidDecayAtZero`.
* **Repaired Section 4 localization limits**:
  `lintegral_ball_linearized_eq`,
  `tendsto_peridynamicNormalizedDensity_of_norm_gradient_lt_one`,
  `tendsto_peridynamicNormalizedDensity_of_one_lt_norm_gradient`,
  `tendsto_linearized_normalized_of_norm_eq_one`.

## Source correspondence

Corresponds to `CFBS_arxiv.tex` (`arXiv:2502.07568v2`):
* Section 2.1, lines 255–258 & Section 4, lines 785–800:
  `matuszewskaZero_lt_top_of_satisfiesDelta2Zero`,
  `matuszewskaZero_eq_top_of_not_satisfiesDelta2Zero`,
  `hasRapidDecayAtZero_iff_matuszewskaZero_eq_zero`,
  `matuszewskaZero_of_hasRapidDecayAtZero`.
* Section 4, lines 775–784 (`\eqref{limit}`): `lintegral_ball_linearized_eq`.
* Section 4, lines 802–825:
  `tendsto_peridynamicNormalizedDensity_of_norm_gradient_lt_one`,
  `tendsto_peridynamicNormalizedDensity_of_one_lt_norm_gradient`,
  `tendsto_linearized_normalized_of_norm_eq_one`.

## Implementation notes

Two statement discrepancies in Section 4 of `arXiv:2502.07568v2` (`CFBS_arxiv.tex`, lines
797–800, 810, and 819–825) are witnessed in
`Papers/arxiv_2502_07568/PeridynamicCounterexamples.lean`: `HasRapidDecayAtZero` replaces
`\eqref{liminf}`, and in the unit-gradient regime `‖gradient u x‖ = 1` the normalized density
converges to `0` rather than `K_n M_0(1) > 0`. See `Papers/arxiv_2502_07568/README.md`
(`## Formalization Notes`).
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_07568

section MatuszewskaCharacterization

private lemma isNFunction_le_of_le {A : ℝ → ℝ} (hA : IsNFunction A) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : A a ≤ A b :=
  hA.strictMonoOn_Ici.monotoneOn ha (ha.trans hab) hab

private lemma isNFunction_pow_two_mul_le_of_delta2Zero {C₀ T₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {A : ℝ → ℝ} (hbound : ∀ t, 0 ≤ t → t ≤ T₀ → A (2 * t) ≤ C₀ * A t) :
    ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → (2 : ℝ) ^ k * t ≤ 2 * T₀ →
      A ((2 : ℝ) ^ k * t) ≤ C₀ ^ k * A t := by
  intro k
  induction k with
  | zero => intro t _ _; simp
  | succ k ih =>
    intro t ht hle
    have hpow : (2 : ℝ) ^ (k + 1) * t = 2 * ((2 : ℝ) ^ k * t) := by ring
    have hstep := hbound ((2 : ℝ) ^ k * t) (by positivity) (by linarith)
    have hrec := ih t ht (by linarith [show 0 ≤ (2 : ℝ) ^ k * t by positivity])
    rw [hpow, pow_succ']
    exact hstep.trans ((mul_le_mul_of_nonneg_left hrec hC₀).trans_eq (by ring))

/-- If an $N$-function `A` satisfies `SatisfiesDelta2Zero A`, then `matuszewskaZero A t < ∞` for
every `t ≥ 0`. -/
theorem matuszewskaZero_lt_top_of_satisfiesDelta2Zero {A : ℝ → ℝ} (hA : IsNFunction A)
    (hΔ : SatisfiesDelta2Zero A) : ∀ t ≥ (0 : ℝ), matuszewskaZero A t < ∞ := by
  obtain ⟨C₀, hC₀, T₀, hT₀, hbound⟩ := satisfiesDelta2Zero_iff.1 hΔ
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_two hC₀
  intro t ht
  rw [matuszewskaZero_def]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ) ≤ (1 : ℝ≥0∞) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hpos : 0 < ENNReal.ofReal (A δ) := ENNReal.ofReal_pos.2 (hA.pos_of_ne_zero hδ.ne')
      rw [ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top), one_mul]
      exact ENNReal.ofReal_le_ofReal
        (isNFunction_le_of_le hA (mul_nonneg ht hδ.le) (mul_le_of_le_one_left hδ.le ht1))
    exact (limsup_le_of_le (by isBoundedDefault) hle).trans_lt ENNReal.one_lt_top
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t one_lt_two
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ) ≤ ENNReal.ofReal (C₀ ^ k) := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hT₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k))]
        with δ hδ
      have hδ_pos : 0 < δ := hδ.1
      have hδ_ub : (2 : ℝ) ^ k * δ ≤ T₀ := by
        have := mul_le_mul_of_nonneg_left hδ.2.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      have h1 : A (t * δ) ≤ A ((2 : ℝ) ^ k * δ) :=
        isNFunction_le_of_le hA (mul_nonneg ht hδ_pos.le)
          (mul_le_mul_of_nonneg_right hk.le hδ_pos.le)
      have h2 := isNFunction_pow_two_mul_le_of_delta2Zero hC₀_pos.le hbound k δ hδ_pos.le
        (by linarith)
      have hpos : 0 < ENNReal.ofReal (A δ) := ENNReal.ofReal_pos.2 (hA.pos_of_ne_zero hδ_pos.ne')
      rw [ENNReal.div_le_iff_le_mul (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul (pow_nonneg hC₀_pos.le k)]
      exact ENNReal.ofReal_le_ofReal (h1.trans h2)
    exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top

/-- If an $N$-function `A` fails `SatisfiesDelta2Zero A`, then `matuszewskaZero A t = ∞` for
every `t > 1`. -/
theorem matuszewskaZero_eq_top_of_not_satisfiesDelta2Zero {A : ℝ → ℝ} (hA : IsNFunction A)
    (hnΔ : ¬ SatisfiesDelta2Zero A) : ∀ t > (1 : ℝ), matuszewskaZero A t = ∞ := by
  intro t ht
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 : ℝ) ht
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk0'; norm_num at hk
  rw [matuszewskaZero_def, eq_top_iff, le_limsup_iff]
  intro b hb
  rcases eq_or_ne b 0 with rfl | hb0
  · refine (eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_).frequently
    have hAt_pos : 0 < ENNReal.ofReal (A (t * δ)) :=
      ENNReal.ofReal_pos.2 (hA.pos_of_ne_zero (mul_pos (zero_lt_one.trans ht) hδ).ne')
    exact ENNReal.div_pos hAt_pos.ne' ENNReal.ofReal_ne_top
  · obtain ⟨B, hB_pos, hB⟩ : ∃ B : ℝ, 0 < B ∧ b < ENNReal.ofReal B := by
      refine ⟨b.toReal + 1, by positivity, ?_⟩
      conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    have hnot : ∀ ε > (0 : ℝ), ∃ u : ℝ, 0 < u ∧ u ≤ ε ∧ max (B ^ k) 2 * A u < A (2 * u) := by
      intro ε hε; by_contra hcon; push Not at hcon
      refine hnΔ (satisfiesDelta2Zero_iff.2 ⟨max (B ^ k) 2, le_max_right _ _, ε, hε, ?_⟩)
      intro u hu0 huε
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · simp [hA.map_zero]
      · exact hcon u hu_pos huε
    rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨u, hu_pos, huε, hu_gt⟩ := hnot (ε / t ^ k) (div_pos hε (by positivity))
    have hprod_gt : B ^ k * A u < A (t ^ k * u) := by
      have hA_mono := isNFunction_le_of_le hA (by positivity)
        (mul_le_mul_of_nonneg_right hk.le hu_pos.le)
      have hB_le := mul_le_mul_of_nonneg_right (le_max_left (B ^ k) 2) (hA.nonneg u)
      linarith
    have hex_step : ∃ i < k, B * A (t ^ i * u) < A (t ^ (i + 1) * u) := by
      by_contra hall; push Not at hall
      have hiter : ∀ m ≤ k, A (t ^ m * u) ≤ B ^ m * A u := fun m ↦ by
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          calc A (t ^ (m + 1) * u) ≤ B * A (t ^ m * u) := hall m (Nat.lt_of_succ_le hm)
            _ ≤ B * (B ^ m * A u) := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) hB_pos.le
            _ = B ^ (m + 1) * A u := by ring
      linarith [hiter k le_rfl]
    obtain ⟨i, hik, hi_gt⟩ := hex_step
    refine ⟨t ^ i * u, hUε ?_, ?_, mul_pos (pow_pos (zero_lt_one.trans ht) i) hu_pos⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (mul_pos (pow_pos (zero_lt_one.trans ht) i) hu_pos)]
      have h2 := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ ht hik) hu_pos
      have h3 := mul_le_mul_of_nonneg_left huε (by positivity : 0 ≤ t ^ k)
      rw [mul_div_cancel₀ _ (by positivity)] at h3
      exact h2.trans_le h3
    · have hpos : 0 < ENNReal.ofReal (A (t ^ i * u)) :=
        ENNReal.ofReal_pos.2 (hA.pos_of_ne_zero (mul_pos (pow_pos (zero_lt_one.trans ht) i)
          hu_pos).ne')
      rw [show t * (t ^ i * u) = t ^ (i + 1) * u by ring]
      have hdiv : ENNReal.ofReal B < ENNReal.ofReal (A (t ^ (i + 1) * u)) /
          ENNReal.ofReal (A (t ^ i * u)) := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top),
          ← ENNReal.ofReal_mul hB_pos.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (hA.pos_of_ne_zero
          (mul_pos (pow_pos (zero_lt_one.trans ht) (i + 1)) hu_pos).ne')).2 hi_gt
      exact hB.trans hdiv

private lemma tendsto_mul_nhdsGT_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun δ : ℝ ↦ t * δ) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ mul_pos ht hδ⟩
  have ht0 : Tendsto (fun δ : ℝ ↦ t * δ) (𝓝[>] 0) (𝓝 (t * 0)) :=
    tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  rwa [mul_zero] at ht0

private lemma isNFunction_ratio_inv_eq {A : ℝ → ℝ} (hA : IsNFunction A) {t δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) :
    (ENNReal.ofReal (A (t⁻¹ * (t * δ))) / ENNReal.ofReal (A (t * δ)))⁻¹ =
      ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ) := by
  have h1 : t⁻¹ * (t * δ) = δ := by field_simp [ht.ne']
  rw [h1, ENNReal.inv_div]
  · exact Or.inl ENNReal.ofReal_ne_top
  · exact Or.inl (ENNReal.ofReal_pos.2 (hA.pos_of_ne_zero (mul_pos ht hδ).ne')).ne'

/-- Equivalence between `HasRapidDecayAtZero A` and vanishing of `matuszewskaZero A t` on
`[0, 1)`. -/
theorem hasRapidDecayAtZero_iff_matuszewskaZero_eq_zero {A : ℝ → ℝ} (hA : IsNFunction A) :
    HasRapidDecayAtZero A ↔ ∀ t ∈ Set.Ico (0 : ℝ) 1, matuszewskaZero A t = 0 := by
  rw [hasRapidDecayAtZero_iff]
  constructor
  · intro hrad t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact matuszewskaZero_zero hA
    · have hcomp : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (A (t⁻¹ * (t * δ))) /
          ENNReal.ofReal (A (t * δ))) (𝓝[>] 0) (𝓝 ∞) :=
        (hrad t⁻¹ ((one_lt_inv₀ ht_pos).2 ht.2)).comp (tendsto_mul_nhdsGT_zero ht_pos)
      have hinv : Tendsto (fun δ : ℝ ↦
          (ENNReal.ofReal (A (t⁻¹ * (t * δ))) / ENNReal.ofReal (A (t * δ)))⁻¹)
          (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
        rw [← ENNReal.inv_top]
        exact tendsto_inv_iff.2 hcomp
      have htend_zero : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (A (t * δ)) / ENNReal.ofReal (A δ))
          (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) :=
        hinv.congr' (Eventually.mono self_mem_nhdsWithin fun _ hδ ↦
          isNFunction_ratio_inv_eq hA ht_pos hδ)
      rw [matuszewskaZero_def]
      exact htend_zero.limsup_eq
  · intro hm t ht
    have hm0 := hm t⁻¹ ⟨(inv_pos.2 (zero_lt_one.trans ht)).le, inv_lt_one_of_one_lt₀ ht⟩
    rw [matuszewskaZero_def] at hm0
    have htend0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (A (t⁻¹ * δ)) / ENNReal.ofReal (A δ))
        (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      exact (eventually_lt_of_limsup_lt (hm0.symm ▸ hε)).mono fun _ hx ↦ hx.le
    have hcomp := htend0.comp (tendsto_mul_nhdsGT_zero (zero_lt_one.trans ht))
    have hinv : Tendsto (fun δ : ℝ ↦
        (ENNReal.ofReal (A (t⁻¹ * (t * δ))) / ENNReal.ofReal (A (t * δ)))⁻¹)
        (𝓝[>] 0) (𝓝 (∞ : ℝ≥0∞)) := by
      rw [← ENNReal.inv_zero]
      exact tendsto_inv_iff.2 hcomp
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact isNFunction_ratio_inv_eq hA (zero_lt_one.trans ht) hδ

/-- Exact trichotomy of `matuszewskaZero A t` for `t ≥ 0` under `HasRapidDecayAtZero A`:
`0` on `[0, 1)`, `1` at `t = 1`, and `∞` on `(1, ∞)`. -/
theorem matuszewskaZero_of_hasRapidDecayAtZero {A : ℝ → ℝ} (hA : IsNFunction A)
    (hrad : HasRapidDecayAtZero A) {t : ℝ} (ht : 0 ≤ t) :
    matuszewskaZero A t = if t < 1 then 0 else if t = 1 then 1 else ∞ := by
  split_ifs with h1 h2
  · exact (hasRapidDecayAtZero_iff_matuszewskaZero_eq_zero hA).1 hrad t ⟨ht, h1⟩
  · subst h2; exact matuszewskaZero_one hA
  · have ht1 : 1 < t := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
    rw [matuszewskaZero_def, (hasRapidDecayAtZero_iff.1 hrad t ht1).limsup_eq]

end MatuszewskaCharacterization

section PeridynamicConvergence

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma lintegral_ball_add_smul {x : E} {δ : ℝ} (hδ : 0 < δ) (F : E → ℝ≥0∞) :
    ∫⁻ y in Metric.ball x δ, F y ∂μ =
      ENNReal.ofReal (δ ^ Module.finrank ℝ E) *
        ∫⁻ w in Metric.ball (0 : E) 1, F (x + δ • w) ∂μ := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 δ hδ.ne')).toMeasurableEquiv.trans
    (Homeomorph.addLeft x).toMeasurableEquiv
  have he_apply : ∀ w : E, e w = x + δ • w := fun _ ↦ rfl
  have he_map : Measure.map e μ = ENNReal.ofReal ((δ ^ Module.finrank ℝ E)⁻¹) • μ := by
    have he_eq : (e : E → E) = (fun y ↦ x + y) ∘ (fun w ↦ δ • w) := rfl
    rw [he_eq, ← Measure.map_map (continuous_const_add x).measurable
        (continuous_const_smul δ).measurable,
      Measure.map_addHaar_smul μ hδ.ne', abs_of_nonneg (inv_nonneg.2 (pow_nonneg hδ.le _)),
      Measure.map_smul _ (continuous_const_add x).aemeasurable, map_add_left_eq_self]
  have he_pre : e ⁻¹' Metric.ball x δ = Metric.ball (0 : E) 1 := by
    ext w
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, he_apply]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_iff_lt_one_right hδ
  have h1 : ∫⁻ w in Metric.ball (0 : E) 1, F (x + δ • w) ∂μ =
      ∫⁻ y in Metric.ball x δ, F y ∂(Measure.map e μ) := by
    change ∫⁻ w in Metric.ball (0 : E) 1, F (e w) ∂μ = _
    rw [e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map, he_pre]
  rw [h1, he_map, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hδ.le _),
    mul_inv_cancel₀ (pow_pos hδ _).ne', ENNReal.ofReal_one, one_mul]

private lemma lintegral_ball_sub_smul {x : E} {δ : ℝ} (hδ : 0 < δ) (F : E → ℝ≥0∞) :
    ∫⁻ y in Metric.ball x δ, F y ∂μ =
      ENNReal.ofReal (δ ^ Module.finrank ℝ E) *
        ∫⁻ w in Metric.ball (0 : E) 1, F (x - δ • w) ∂μ := by
  have he_eq : ∫⁻ w in Metric.ball (0 : E) 1, F (x + δ • w) ∂μ =
      ∫⁻ w in Metric.ball (0 : E) 1, F (x - δ • w) ∂μ := by
    let g : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 (-1 : ℝ) (by norm_num))).toMeasurableEquiv
    have hg_mp : MeasurePreserving g μ μ := by
      refine ⟨g.measurable, ?_⟩
      change Measure.map (fun w : E ↦ (-1 : ℝ) • w) μ = μ
      rw [Measure.map_addHaar_smul μ (by norm_num : (-1 : ℝ) ≠ 0), abs_inv, abs_pow, abs_neg,
        abs_one, one_pow, inv_one, ENNReal.ofReal_one, one_smul]
    have hg_img : g ⁻¹' Metric.ball (0 : E) 1 = Metric.ball (0 : E) 1 := by
      ext w; simp [g]
    rw [← hg_mp.setLIntegral_comp_preimage_emb g.measurableEmbedding, hg_img]
    refine setLIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
    simp [g, smul_neg, sub_eq_add_neg]
  rw [lintegral_ball_add_smul hδ F, he_eq]

/-- Change-of-variables identity `\eqref{limit}` for the linearized peridynamic integral on a ball
`Metric.ball x δ` (`0 < δ`). -/
theorem lintegral_ball_linearized_eq {A : ℝ → ℝ} (hA : IsNFunction A) {s δ : ℝ}
    (hδ : 0 < δ) (x v : E) :
    ∫⁻ y in Metric.ball x δ,
        ENNReal.ofReal (A (|inner ℝ v (x - y)| / ‖x - y‖ ^ s) *
          ‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ =
      ∫⁻ w in Metric.ball (0 : E) 1,
        ENNReal.ofReal (A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) *
          ‖w‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ := by
  rw [lintegral_ball_sub_smul hδ]
  let d : ℕ := Module.finrank ℝ E
  rw [← lintegral_const_mul' (ENNReal.ofReal (δ ^ d)) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
  rw [sub_sub_cancel x (δ • w)]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hA.map_zero]
  · have hnorm_w : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h1 : |inner ℝ v (δ • w)| / ‖δ • w‖ ^ s = δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s := by
      rw [inner_smul_right, abs_mul, abs_of_pos hδ, norm_smul, Real.norm_of_nonneg hδ.le,
        Real.mul_rpow hδ.le hnorm_w.le, Real.rpow_sub hδ, Real.rpow_one]
      field_simp [hδ.ne', (Real.rpow_pos_of_pos hδ s).ne',
        (Real.rpow_pos_of_pos hnorm_w s).ne']
    have h2 : ‖δ • w‖ ^ (-(d : ℝ)) = (δ ^ d)⁻¹ * ‖w‖ ^ (-(d : ℝ)) := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, Real.mul_rpow hδ.le hnorm_w.le,
        Real.rpow_neg hδ.le, Real.rpow_natCast]
    rw [h1, h2, ← ENNReal.ofReal_mul (pow_nonneg hδ.le d)]
    congr 1
    change δ ^ d * (A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) *
      ((δ ^ d)⁻¹ * ‖w‖ ^ (-(d : ℝ)))) =
      A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) * ‖w‖ ^ (-(d : ℝ))
    field_simp [(pow_pos hδ d).ne']

end ChangeOfVariables

section LocalizationLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun δ : ℝ ↦ δ ^ p) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ Real.rpow_pos_of_pos hδ p⟩
  have hcont : ContinuousAt (fun δ : ℝ ↦ δ ^ p) 0 :=
    Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  simpa [Real.zero_rpow hp.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma lintegral_ball_rpow_lt_top [Nontrivial E] {s : ℝ} (hs : s < 1) :
    ∫⁻ w in Metric.ball (0 : E) 1,
      ENNReal.ofReal (‖w‖ ^ (1 - s - (Module.finrank ℝ E : ℝ))) ∂μ < ∞ := by
  let d : ℕ := Module.finrank ℝ E
  have hint : IntegrableOn (fun w : E ↦ ‖w‖ ^ (1 - s - (d : ℝ))) (Metric.ball 0 1) μ := by
    refine integrableOn_ball_of_norm_le_rpow Module.finrank_pos (α := (d : ℝ) - (1 - s)) (C := 1)
      (by linarith) ?_ (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _), one_mul,
      show -((d : ℝ) - (1 - s)) = 1 - s - (d : ℝ) by ring]
  have hfin := hint.hasFiniteIntegral.lt_top
  simp_rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hfin
  exact hfin

/-- **Repaired Section 4 subcritical regime**: if `A` is an $N$-function with
`HasRapidDecayAtZero A`, `s < 1`, and `u : E → ℝ` is differentiable at `x` with
`‖gradient u x‖ < 1`, then `peridynamicNormalizedDensity A μ s δ u x → 0` as `δ → 0⁺`. -/
theorem tendsto_peridynamicNormalizedDensity_of_norm_gradient_lt_one [Nontrivial E] {A : ℝ → ℝ}
    (hA : IsNFunction A) (hrad : HasRapidDecayAtZero A) {s : ℝ} (hs1 : s < 1)
    {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hgrad : ‖gradient u x‖ < 1) :
    Tendsto (fun δ ↦ peridynamicNormalizedDensity A μ s δ u x) (𝓝[>] 0) (𝓝 0) := by
  let θ : ℝ := (‖gradient u x‖ + 1) / 2
  have hθ_gt : ‖gradient u x‖ < θ := by dsimp [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := lt_of_le_of_lt (norm_nonneg _) hθ_gt
  have ho := (hasGradientAt_iff_isLittleO.1 hu.hasGradientAt).bound (sub_pos.2 hθ_gt)
  rw [Metric.eventually_nhds_iff] at ho
  obtain ⟨δ₀, hδ₀, hball_est⟩ := ho
  let C_int : ℝ≥0∞ :=
    ∫⁻ w in Metric.ball (0 : E) 1,
      ENNReal.ofReal (‖w‖ ^ (1 - s - (Module.finrank ℝ E : ℝ))) ∂μ
  have hC_fin : C_int < ∞ := lintegral_ball_rpow_lt_top hs1
  have hratio_zero : Tendsto (fun δ : ℝ ↦
      ENNReal.ofReal (A (θ * δ ^ (1 - s))) / ENNReal.ofReal (A (δ ^ (1 - s))))
      (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
    have hm := (hasRapidDecayAtZero_iff_matuszewskaZero_eq_zero hA).1 hrad θ ⟨hθ_pos.le, hθ_lt⟩
    rw [matuszewskaZero_def] at hm
    have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (A (θ * r)) / ENNReal.ofReal (A r))
        (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      exact (eventually_lt_of_limsup_lt (hm.symm ▸ hη)).mono fun _ hx ↦ hx.le
    exact htend.comp (tendsto_rpow_nhdsGT_zero (sub_pos.2 hs1))
  have hprod_zero : Tendsto (fun δ : ℝ ↦
      (ENNReal.ofReal (A (θ * δ ^ (1 - s))) / ENNReal.ofReal (A (δ ^ (1 - s)))) * C_int)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hratio_zero (Or.inr hC_fin.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_zero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt : δ < δ₀ := hδ.2
  rw [peridynamicNormalizedDensity_def, peridynamicEnergyDensity_def,
    lintegral_ball_add_smul hδ_pos]
  let d : ℕ := Module.finrank ℝ E
  have hr_pos : 0 < δ ^ (1 - s) := Real.rpow_pos_of_pos hδ_pos (1 - s)
  have hAr_pos : 0 < A (δ ^ (1 - s)) := hA.pos_of_ne_zero hr_pos.ne'
  have hinv_ne_top : (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hAr_pos).ne'
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ (ENNReal.ofReal (δ ^ d)),
    mul_assoc]
  rw [← lintegral_const_mul' (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ _ hinv_ne_top]
  rw [← lintegral_const_mul' (ENNReal.ofReal (δ ^ d)) _ ENNReal.ofReal_ne_top]
  rw [← lintegral_const_mul' _ _ (ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 hAr_pos).ne')]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [hA.map_zero]
  · have hw_ball : ‖w‖ < 1 := by simpa using hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hdw_norm : ‖δ • w‖ = δ * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hxy_dist : dist (x + δ • w) x < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, hdw_norm]
      exact (mul_lt_of_lt_one_right hδ_pos hw_ball).trans hδ_lt
    have hdiff_bound : |u x - u (x + δ • w)| ≤ θ * (δ * ‖w‖) := by
      have hbo := hball_est hxy_dist
      rw [add_sub_cancel_left] at hbo
      have htri : ‖u (x + δ • w) - u x‖ ≤
          ‖u (x + δ • w) - u x - inner ℝ (gradient u x) (δ • w)‖ +
            ‖inner ℝ (gradient u x) (δ • w)‖ := by
        calc ‖u (x + δ • w) - u x‖ =
              ‖(u (x + δ • w) - u x - inner ℝ (gradient u x) (δ • w)) +
                inner ℝ (gradient u x) (δ • w)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      have hcs : ‖inner ℝ (gradient u x) (δ • w)‖ ≤ ‖gradient u x‖ * ‖δ • w‖ := by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (gradient u x) (δ • w)
      rw [abs_sub_comm, ← hdw_norm]
      have hsum := htri.trans (add_le_add hbo hcs)
      simpa [Real.norm_eq_abs] using hsum.trans_eq (by ring)
    have hnorm_dw : ‖x - (x + δ • w)‖ = δ * ‖w‖ := by
      rw [sub_add_cancel_left, norm_neg, hdw_norm]
    have harg_le : |u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s ≤
        θ * δ ^ (1 - s) * ‖w‖ ^ (1 - s) := by
      rw [hnorm_dw, div_le_iff₀ (Real.rpow_pos_of_pos (mul_pos hδ_pos hw_pos) s),
        Real.mul_rpow hδ_pos.le hw_pos.le]
      calc |u x - u (x + δ • w)| ≤ θ * (δ * ‖w‖) := hdiff_bound
        _ = θ * δ ^ (1 - s) * ‖w‖ ^ (1 - s) * (δ ^ s * ‖w‖ ^ s) := by
          rw [show θ * δ ^ (1 - s) * ‖w‖ ^ (1 - s) * (δ ^ s * ‖w‖ ^ s) =
              θ * ((δ ^ (1 - s) * δ ^ s) * (‖w‖ ^ (1 - s) * ‖w‖ ^ s)) by ring,
            ← Real.rpow_add hδ_pos, ← Real.rpow_add hw_pos, sub_add_cancel, Real.rpow_one,
            Real.rpow_one]
    have hA_mono : A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) ≤
        ‖w‖ ^ (1 - s) * A (θ * δ ^ (1 - s)) := by
      have h1 := isNFunction_le_of_le hA (by positivity) harg_le
      have hw_rpow_le : ‖w‖ ^ (1 - s) ≤ 1 :=
        Real.rpow_le_one hw_pos.le hw_ball.le (sub_pos.2 hs1).le
      have h2 := hA.le_div_mul_of_le (a := θ * δ ^ (1 - s) * ‖w‖ ^ (1 - s))
        (b := θ * δ ^ (1 - s)) (by positivity) (mul_le_of_le_one_right (by positivity) hw_rpow_le)
        (mul_pos hθ_pos hr_pos)
      rw [show θ * δ ^ (1 - s) * ‖w‖ ^ (1 - s) / (θ * δ ^ (1 - s)) = ‖w‖ ^ (1 - s) by
        field_simp [hθ_pos.ne', hr_pos.ne']] at h2
      exact h1.trans h2
    have hnorm_neg : ‖x - (x + δ • w)‖ ^ (-(d : ℝ)) = (δ ^ d)⁻¹ * ‖w‖ ^ (-(d : ℝ)) := by
      rw [hnorm_dw, Real.mul_rpow hδ_pos.le hw_pos.le, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
    have hreal_bound :
        δ ^ d * ((A (δ ^ (1 - s)))⁻¹ *
          (A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) *
            ‖x - (x + δ • w)‖ ^ (-(d : ℝ)))) ≤
        (A (θ * δ ^ (1 - s)) / A (δ ^ (1 - s))) * ‖w‖ ^ (1 - s - (d : ℝ)) := by
      rw [hnorm_neg]
      have hmul1 :
          δ ^ d * ((A (δ ^ (1 - s)))⁻¹ *
            (A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) *
              ((δ ^ d)⁻¹ * ‖w‖ ^ (-(d : ℝ))))) =
            (A (δ ^ (1 - s)))⁻¹ *
              (A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) * ‖w‖ ^ (-(d : ℝ))) := by
        field_simp [(pow_pos hδ_pos d).ne']
      rw [hmul1]
      have hmul2 : ‖w‖ ^ (1 - s) * A (θ * δ ^ (1 - s)) * ‖w‖ ^ (-(d : ℝ)) =
          A (θ * δ ^ (1 - s)) * ‖w‖ ^ (1 - s - (d : ℝ)) := by
        rw [mul_comm (‖w‖ ^ (1 - s)), mul_assoc, ← Real.rpow_add hw_pos,
          show 1 - s + -(d : ℝ) = 1 - s - (d : ℝ) by ring]
      calc (A (δ ^ (1 - s)))⁻¹ *
            (A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) * ‖w‖ ^ (-(d : ℝ))) ≤
          (A (δ ^ (1 - s)))⁻¹ * (‖w‖ ^ (1 - s) * A (θ * δ ^ (1 - s)) * ‖w‖ ^ (-(d : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_mono
              (Real.rpow_nonneg hw_pos.le _)) (inv_nonneg.2 hAr_pos.le)
        _ = (A (θ * δ ^ (1 - s)) / A (δ ^ (1 - s))) * ‖w‖ ^ (1 - s - (d : ℝ)) := by
          rw [hmul2]; ring
    rw [← ENNReal.ofReal_inv_of_pos hAr_pos, ← ENNReal.ofReal_mul (inv_nonneg.2 hAr_pos.le),
      ← ENNReal.ofReal_mul (pow_nonneg hδ_pos.le d)]
    have hofReal_rhs :
        ENNReal.ofReal ((A (θ * δ ^ (1 - s)) / A (δ ^ (1 - s))) * ‖w‖ ^ (1 - s - (d : ℝ))) =
          (ENNReal.ofReal (A (θ * δ ^ (1 - s))) / ENNReal.ofReal (A (δ ^ (1 - s)))) *
            ENNReal.ofReal (‖w‖ ^ (1 - s - (d : ℝ))) := by
      rw [ENNReal.ofReal_mul (div_nonneg (hA.nonneg _) hAr_pos.le),
        ENNReal.ofReal_div_of_pos hAr_pos]
    rw [← hofReal_rhs]
    exact ENNReal.ofReal_le_ofReal hreal_bound

/-- **Repaired Section 4 supercritical regime**: if `A` is an $N$-function with
`HasRapidDecayAtZero A`, `0 < s < 1`, and `u : E → ℝ` is differentiable at `x` with
`1 < ‖gradient u x‖`, then `peridynamicNormalizedDensity A μ s δ u x → ∞` as `δ → 0⁺`. -/
theorem tendsto_peridynamicNormalizedDensity_of_one_lt_norm_gradient {A : ℝ → ℝ}
    (hA : IsNFunction A) (hrad : HasRapidDecayAtZero A) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hgrad : 1 < ‖gradient u x‖) :
    Tendsto (fun δ ↦ peridynamicNormalizedDensity A μ s δ u x) (𝓝[>] 0) (𝓝 ∞) := by
  let g : E := gradient u x
  have hg_pos : 0 < ‖g‖ := zero_lt_one.trans hgrad
  let e : E := ‖g‖⁻¹ • g
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  have hinner_ge : inner ℝ g e = ‖g‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
      mul_div_cancel_left₀ _ hg_pos.ne']
  let ε : ℝ := (‖g‖ - 1) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let η : ℝ := min (1 / 4) (ε / (2 * ‖g‖))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_le2 : η ≤ ε / (2 * ‖g‖) := min_le_right _ _
  let U : Set E := Metric.ball ((1 - η) • e) η
  have hU_sub : U ⊆ Metric.ball (0 : E) 1 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖w‖ ≤ ‖w - (1 - η) • e‖ + ‖(1 - η) • e‖ := norm_le_norm_sub_add w _
    have hnorm_c : ‖(1 - η) • e‖ = 1 - η := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), he_norm, mul_one]
    linarith
  have hU_pos : 0 < μ U :=
    IsOpen.measure_pos μ Metric.isOpen_ball ⟨(1 - η) • e, Metric.mem_ball_self hη_pos⟩
  have ho := (hasGradientAt_iff_isLittleO.1 hu.hasGradientAt).bound hε
  rw [Metric.eventually_nhds_iff] at ho
  obtain ⟨δ₀, hδ₀, hball_est⟩ := ho
  let θ₁ : ℝ := (1 + ‖g‖) / 2
  have hrad_comp : Tendsto (fun δ : ℝ ↦
      ENNReal.ofReal (A (θ₁ * δ ^ (1 - s))) / ENNReal.ofReal (A (δ ^ (1 - s))))
      (𝓝[>] 0) (𝓝 ∞) :=
    (hasRapidDecayAtZero_iff.1 hrad θ₁ (by dsimp [θ₁]; linarith)).comp
      (tendsto_rpow_nhdsGT_zero (sub_pos.2 hs1))
  have hm_top : Tendsto (fun δ : ℝ ↦
      (ENNReal.ofReal (A (θ₁ * δ ^ (1 - s))) / ENNReal.ofReal (A (δ ^ (1 - s)))) * μ U)
      (𝓝[>] 0) (𝓝 ∞) := by
    have h := ENNReal.Tendsto.mul_const (b := μ U) hrad_comp (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul hU_pos.ne'] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm_top tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ le_top)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt : δ < δ₀ := hδ.2
  rw [peridynamicNormalizedDensity_def, peridynamicEnergyDensity_def,
    lintegral_ball_add_smul hδ_pos]
  let d : ℕ := Module.finrank ℝ E
  have hr_pos : 0 < δ ^ (1 - s) := Real.rpow_pos_of_pos hδ_pos (1 - s)
  have hAr_pos : 0 < A (δ ^ (1 - s)) := hA.pos_of_ne_zero hr_pos.ne'
  have hinv_ne_top : (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hAr_pos).ne'
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ (ENNReal.ofReal (δ ^ d)),
    mul_assoc]
  rw [← lintegral_const_mul' (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ _ hinv_ne_top]
  rw [← lintegral_const_mul' (ENNReal.ofReal (δ ^ d)) _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set hU_sub)
  rw [← setLIntegral_const U
    (ENNReal.ofReal (A (θ₁ * δ ^ (1 - s))) / ENNReal.ofReal (A (δ ^ (1 - s))))]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have hw_lt1 : ‖w‖ < 1 := by simpa using hU_sub hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hw_ge : 1 - 2 * η ≤ ‖w‖ := by
    have htri : ‖(1 - η) • e‖ ≤ ‖(1 - η) • e - w‖ + ‖w‖ := norm_le_norm_sub_add ((1 - η) • e) w
    have hnorm_c : ‖(1 - η) • e‖ = 1 - η := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), he_norm, mul_one]
    rw [norm_sub_rev] at htri
    linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hinner_w : inner ℝ g w ≥ ‖g‖ - 2 * η * ‖g‖ := by
    have hdiff : inner ℝ g (w - (1 - η) • e) ≥ -(‖g‖ * η) := by
      have h1 : |inner ℝ g (w - (1 - η) • e)| ≤ ‖g‖ * η :=
        (abs_real_inner_le_norm g _).trans (mul_le_mul_of_nonneg_left hw.le hg_pos.le)
      linarith [neg_abs_le (inner ℝ g (w - (1 - η) • e))]
    have heq : inner ℝ g w = inner ℝ g (w - (1 - η) • e) + (1 - η) * inner ℝ g e := by
      rw [inner_sub_right, inner_smul_right]; ring
    rw [heq, hinner_ge]; nlinarith
  have h2ηg : 2 * η * ‖g‖ ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_right hη_le2 (by positivity : 0 ≤ 2 * ‖g‖)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    linarith
  have hxy_dist : dist (x + δ • w) x < δ₀ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    exact (mul_lt_of_lt_one_right hδ_pos hw_lt1).trans hδ_lt
  have hbo := hball_est hxy_dist
  have hdw_norm : ‖δ • w‖ = δ * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
  rw [add_sub_cancel_left, inner_smul_right, hdw_norm] at hbo
  have hux_diff : |u x - u (x + δ • w)| ≥ δ * (‖g‖ - 2 * η * ‖g‖ - ε * ‖w‖) := by
    have htri : |u (x + δ • w) - u x| ≥
        δ * inner ℝ g w - ‖u (x + δ • w) - u x - δ * inner ℝ g w‖ := by
      have h1 : δ * inner ℝ g w =
          (u (x + δ • w) - u x) - (u (x + δ • w) - u x - δ * inner ℝ g w) := by ring
      have h2 : δ * inner ℝ g w ≤
          |u (x + δ • w) - u x| + |u (x + δ • w) - u x - δ * inner ℝ g w| := by
        linarith [le_abs_self (u (x + δ • w) - u x),
          neg_abs_le (u (x + δ • w) - u x - δ * inner ℝ g w)]
      simpa [Real.norm_eq_abs] using h2
    rw [abs_sub_comm] at htri
    nlinarith [hδ_pos.le]
  have hcoeff : ‖g‖ - 2 * η * ‖g‖ - ε * ‖w‖ ≥ θ₁ := by
    have hεw : ε * ‖w‖ ≤ ε := mul_le_of_le_one_right hε.le hw_lt1.le
    have hε_eq : ε = (‖g‖ - 1) / 4 := rfl
    have hθ_eq : θ₁ = (1 + ‖g‖) / 2 := rfl
    linarith
  have hux_ge : |u x - u (x + δ • w)| ≥ δ * θ₁ :=
    hux_diff.trans' (mul_le_mul_of_nonneg_left hcoeff hδ_pos.le)
  have hnorm_dw : ‖x - (x + δ • w)‖ = δ * ‖w‖ := by
    rw [sub_add_cancel_left, norm_neg, hdw_norm]
  have harg_ge : θ₁ * δ ^ (1 - s) ≤ |u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s := by
    rw [hnorm_dw, Real.mul_rpow hδ_pos.le hw_pos.le]
    have hw_s_le : ‖w‖ ^ s ≤ 1 := Real.rpow_le_one hw_pos.le hw_lt1.le hs0.le
    rw [le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hδ_pos s) (Real.rpow_pos_of_pos hw_pos s))]
    calc θ₁ * δ ^ (1 - s) * (δ ^ s * ‖w‖ ^ s) =
          θ₁ * (δ ^ (1 - s) * δ ^ s) * ‖w‖ ^ s := by ring
      _ = (δ * θ₁) * ‖w‖ ^ s := by
        rw [← Real.rpow_add hδ_pos, sub_add_cancel, Real.rpow_one]; ring
      _ ≤ (δ * θ₁) * 1 :=
        mul_le_mul_of_nonneg_left hw_s_le (mul_nonneg hδ_pos.le (by dsimp [θ₁]; linarith))
      _ ≤ |u x - u (x + δ • w)| := by linarith
  have hA_le : A (θ₁ * δ ^ (1 - s)) ≤ A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) :=
    isNFunction_le_of_le hA (by dsimp [θ₁]; positivity) harg_ge
  have hnorm_neg : ‖x - (x + δ • w)‖ ^ (-(d : ℝ)) = (δ ^ d)⁻¹ * ‖w‖ ^ (-(d : ℝ)) := by
    rw [hnorm_dw, Real.mul_rpow hδ_pos.le hw_pos.le, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
  have hw_negd : 1 ≤ ‖w‖ ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast, one_le_inv₀ (pow_pos hw_pos d)]
    exact pow_le_one₀ hw_pos.le hw_lt1.le
  have hreal_le : A (θ₁ * δ ^ (1 - s)) / A (δ ^ (1 - s)) ≤
      δ ^ d * ((A (δ ^ (1 - s)))⁻¹ *
        (A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) *
          ‖x - (x + δ • w)‖ ^ (-(d : ℝ)))) := by
    rw [hnorm_neg]
    have hmul1 :
        δ ^ d * ((A (δ ^ (1 - s)))⁻¹ *
          (A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) *
            ((δ ^ d)⁻¹ * ‖w‖ ^ (-(d : ℝ))))) =
          (A (δ ^ (1 - s)))⁻¹ *
            (A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) * ‖w‖ ^ (-(d : ℝ))) := by
      field_simp [(pow_pos hδ_pos d).ne']
    rw [hmul1, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hAr_pos.le)
    calc A (θ₁ * δ ^ (1 - s)) = A (θ₁ * δ ^ (1 - s)) * 1 := (mul_one _).symm
      _ ≤ A (|u x - u (x + δ • w)| / ‖x - (x + δ • w)‖ ^ s) * ‖w‖ ^ (-(d : ℝ)) :=
        mul_le_mul hA_le hw_negd zero_le_one (hA.nonneg _)
  rw [← ENNReal.ofReal_div_of_pos hAr_pos, ← ENNReal.ofReal_inv_of_pos hAr_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hAr_pos.le),
    ← ENNReal.ofReal_mul (pow_nonneg hδ_pos.le d)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Repaired Section 4 critical-gradient limit**: when `‖v‖ = 1`, `IsNFunction A`,
`HasRapidDecayAtZero A`, and `s < 1`, the normalized linearized integral over `Metric.ball 0 1`
converges to `0` as `δ → 0⁺`. -/
theorem tendsto_linearized_normalized_of_norm_eq_one [Nontrivial E] {A : ℝ → ℝ} (hA : IsNFunction A)
    (hrad : HasRapidDecayAtZero A) {s : ℝ} (hs1 : s < 1) {v : E} (hv : ‖v‖ = 1) :
    Tendsto (fun δ ↦ (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ *
      ∫⁻ w in Metric.ball (0 : E) 1,
        ENNReal.ofReal (A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) *
          ‖w‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let d : ℕ := Module.finrank ℝ E
  let F : ℝ → E → ℝ≥0∞ := fun δ w ↦
    (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ *
      ENNReal.ofReal (A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) * ‖w‖ ^ (-(d : ℝ)))
  let bound : E → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖w‖ ^ (1 - s - (d : ℝ)))
  have hinner_meas : Measurable fun w : E ↦ |inner ℝ v w| :=
    ((continuous_const.inner continuous_id).abs).measurable
  have hrewrite : ∀ δ : ℝ, (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ *
      ∫⁻ w in Metric.ball (0 : E) 1,
        ENNReal.ofReal (A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) *
          ‖w‖ ^ (-(d : ℝ))) ∂μ =
      ∫⁻ w in Metric.ball (0 : E) 1, F δ w ∂μ := fun δ ↦ by
    rw [← lintegral_const_mul'']
    exact (ENNReal.measurable_ofReal.comp ((hA.continuous.measurable.comp
      ((measurable_const.mul hinner_meas).div (measurable_norm.pow_const s))).mul
      (measurable_norm.pow_const (-(d : ℝ))))).aemeasurable
  rw [show (fun δ : ℝ ↦ (ENNReal.ofReal (A (δ ^ (1 - s))))⁻¹ *
      ∫⁻ w in Metric.ball (0 : E) 1,
        ENNReal.ofReal (A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) *
          ‖w‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂μ) =
      fun δ ↦ ∫⁻ w in Metric.ball (0 : E) 1, F δ w ∂μ from funext hrewrite]
  have h0_eq : (0 : ℝ≥0∞) = ∫⁻ _ in Metric.ball (0 : E) 1, (0 : ℝ≥0∞) ∂μ := by simp
  rw [h0_eq]
  refine tendsto_lintegral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · filter_upwards with δ
    refine Measurable.const_mul (ENNReal.measurable_ofReal.comp ?_) _
    exact (hA.continuous.measurable.comp ((measurable_const.mul hinner_meas).div
      (measurable_norm.pow_const s))).mul (measurable_norm.pow_const (-(d : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    have hr_pos : 0 < δ ^ (1 - s) := Real.rpow_pos_of_pos hδ_pos (1 - s)
    have hAr_pos : 0 < A (δ ^ (1 - s)) := hA.pos_of_ne_zero hr_pos.ne'
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [F, hA.map_zero]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hw_lt1 : ‖w‖ < 1 := by simpa using hw
      have hcs : |inner ℝ v w| ≤ ‖w‖ := by simpa [hv] using abs_real_inner_le_norm v w
      have harg_le : δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s ≤ δ ^ (1 - s) * ‖w‖ ^ (1 - s) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hw_pos s)]
        calc δ ^ (1 - s) * |inner ℝ v w| ≤ δ ^ (1 - s) * ‖w‖ :=
            mul_le_mul_of_nonneg_left hcs hr_pos.le
          _ = δ ^ (1 - s) * ‖w‖ ^ (1 - s) * ‖w‖ ^ s := by
            rw [mul_assoc, ← Real.rpow_add hw_pos, sub_add_cancel, Real.rpow_one]
      have hA_le : A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) ≤
          ‖w‖ ^ (1 - s) * A (δ ^ (1 - s)) := by
        have h1 := isNFunction_le_of_le hA (by positivity) harg_le
        have hwr_le : ‖w‖ ^ (1 - s) ≤ 1 := Real.rpow_le_one hw_pos.le hw_lt1.le (sub_pos.2 hs1).le
        have h2 := hA.le_div_mul_of_le (a := δ ^ (1 - s) * ‖w‖ ^ (1 - s))
          (b := δ ^ (1 - s)) (by positivity) (mul_le_of_le_one_right hr_pos.le hwr_le) hr_pos
        rw [show δ ^ (1 - s) * ‖w‖ ^ (1 - s) / δ ^ (1 - s) = ‖w‖ ^ (1 - s) by
          field_simp [hr_pos.ne']] at h2
        exact h1.trans h2
      have hreal_le : (A (δ ^ (1 - s)))⁻¹ *
          (A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) * ‖w‖ ^ (-(d : ℝ))) ≤
          ‖w‖ ^ (1 - s - (d : ℝ)) := by
        calc
          (A (δ ^ (1 - s)))⁻¹ *
              (A (δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s) * ‖w‖ ^ (-(d : ℝ))) ≤
            (A (δ ^ (1 - s)))⁻¹ * (‖w‖ ^ (1 - s) * A (δ ^ (1 - s)) * ‖w‖ ^ (-(d : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le
                (Real.rpow_nonneg hw_pos.le _)) (inv_nonneg.2 hAr_pos.le)
          _ = ‖w‖ ^ (1 - s) * ‖w‖ ^ (-(d : ℝ)) := by field_simp [hAr_pos.ne']
          _ = ‖w‖ ^ (1 - s - (d : ℝ)) := by
            rw [← Real.rpow_add hw_pos, show 1 - s + -(d : ℝ) = 1 - s - (d : ℝ) by ring]
      dsimp only [F, bound]
      rw [← ENNReal.ofReal_inv_of_pos hAr_pos, ← ENNReal.ofReal_mul (inv_nonneg.2 hAr_pos.le)]
      exact ENNReal.ofReal_le_ofReal hreal_le
  · exact (lintegral_ball_rpow_lt_top hs1).ne
  · have hne0 : ∀ᵐ w ∂(μ.restrict (Metric.ball (0 : E) 1)), w ≠ 0 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_ball]
      simp
    filter_upwards [ae_restrict_mem measurableSet_ball, hne0] with w hw hw0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hw_lt1 : ‖w‖ < 1 := by simpa using hw
    let θ : ℝ := |inner ℝ v w| / ‖w‖ ^ s
    have hθ_nn : 0 ≤ θ := by positivity
    have hθ_lt1 : θ < 1 := by
      have hcs : |inner ℝ v w| ≤ ‖w‖ := by simpa [hv] using abs_real_inner_le_norm v w
      have h1 : θ ≤ ‖w‖ ^ (1 - s) := by
        dsimp [θ]; rw [div_le_iff₀ (Real.rpow_pos_of_pos hw_pos s)]
        exact hcs.trans_eq (by rw [← Real.rpow_add hw_pos, sub_add_cancel, Real.rpow_one])
      exact h1.trans_lt (Real.rpow_lt_one hw_pos.le hw_lt1 (sub_pos.2 hs1))
    have hm0 := (hasRapidDecayAtZero_iff_matuszewskaZero_eq_zero hA).1 hrad θ ⟨hθ_nn, hθ_lt1⟩
    rw [matuszewskaZero_def] at hm0
    have htend0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (A (θ * r)) / ENNReal.ofReal (A r))
        (𝓝[>] 0) (𝓝 (0 : ℝ≥0∞)) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      exact (eventually_lt_of_limsup_lt (hm0.symm ▸ hη)).mono fun _ hx ↦ hx.le
    have htend_comp := htend0.comp (tendsto_rpow_nhdsGT_zero (sub_pos.2 hs1))
    have htend_mul := ENNReal.Tendsto.mul_const htend_comp
      (Or.inr (ENNReal.ofReal_lt_top (r := ‖w‖ ^ (-(d : ℝ)))).ne)
    rw [zero_mul] at htend_mul
    refine htend_mul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ _
    have hmul : δ ^ (1 - s) * |inner ℝ v w| / ‖w‖ ^ s = θ * δ ^ (1 - s) := by
      dsimp [θ]; ring
    dsimp only [F, Function.comp_apply]
    rw [hmul, ENNReal.ofReal_mul (hA.nonneg _), div_eq_mul_inv,
      mul_comm (ENNReal.ofReal (A (θ * δ ^ (1 - s)))), mul_assoc]

end LocalizationLimits

end PeridynamicConvergence

end Papers.arxiv_2502_07568
