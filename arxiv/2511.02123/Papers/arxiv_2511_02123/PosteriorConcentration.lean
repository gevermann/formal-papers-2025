module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02123.SubgaussianMGF

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unscaled Stepwise Posterior Concentration Inequality

Formalization of the unscaled stepwise posterior concentration inequality combining the
exponential martingale identity, Donsker–Varadhan duality, and the per-step conditional CGF
bound (Appendix C.1, Eqs. (C.1)–(C.4) and lines 700–707) from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.measurable_centeredPotential_slice`: slice measurability of
  `fgtsVaCenteredPotential` on the reward class `ℱ` at any fixed sample point `ω : Ω`.
* `Papers.arxiv_2511_02123.integrable_fgtsVaPosterior_integral`: ambient `P`-integrability
  of bounded jointly measurable posterior expectations `ω ↦ ∫ f, g ω f ∂(fgtsVaPosterior ... t ω)`.
* `Papers.arxiv_2511_02123.expected_posterior_unscaled_le_logPartitionStep`: unscaled stepwise
  posterior expectation bound `E[E_{f ~ p_t}[∑_{s < t} (η_s / 2) LS_s(f) - λ_t FG_t(f)]] ≤ Z_t`.

## Source correspondence

* `camera_ready.tex`:
  * Appendix C.1 (`\label{section:proof_lemmas}`, Eqs. (C.1)–(C.4) and lines 700–707):
    `measurable_centeredPotential_slice`, `integrable_fgtsVaPosterior_integral`,
    `expected_posterior_unscaled_le_logPartitionStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Unscaled Stepwise Posterior Concentration -/

section MainPosteriorInequality

variable {𝒳 𝒜 Ω : Type*}

private lemma exp_sum_range_le_sum_exp_mul {K : ℕ} (hK : 0 < K) (w : ℕ → ℝ) :
    Real.exp (∑ n ∈ Finset.range K, w n) ≤
      ∑ n ∈ Finset.range K, Real.exp ((K : ℝ) * w n) := by
  obtain ⟨n₀, hn₀, hmax⟩ :=
    (Finset.range K).exists_max_image w (Finset.nonempty_range_iff.mpr hK.ne')
  have hsum : ∑ n ∈ Finset.range K, w n ≤ (K : ℝ) * w n₀ :=
    (Finset.sum_le_sum hmax).trans_eq (by simp)
  exact (Real.exp_le_exp.mpr hsum).trans
    (Finset.single_le_sum (f := fun n ↦ Real.exp ((K : ℝ) * w n))
      (fun _ _ ↦ (Real.exp_pos _).le) hn₀)

private lemma sum_fin_eq_sum_range (n : ℕ) (g : ℕ → ℝ) :
    (∑ s : Fin n, g s.1) = ∑ k ∈ Finset.range n, g k :=
  Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ Finset.mem_range.mpr s.2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Slice measurability of `fgtsVaCenteredPotential` on the reward function class `ℱ` at any
fixed sample point `ω : Ω`, assuming joint measurability of coordinate evaluations and action-set
maxima. -/
theorem measurable_centeredPotential_slice
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ] [MeasurableSpace Ω]
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T)
    (hf_prod : ∀ s : Fin t.1, Measurable (fun p : Ω × ℱ ↦
      p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod : Measurable
      (fun p : Ω × ℱ ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (ω : Ω) :
    Measurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) := by
  have heq : fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω = fun f : ℱ ↦
      (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        ((r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
            f.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2 -
          (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω -
            f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω,
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2)) -
      feelGoodCoeff c alpha sigma t.1 *
        (maxActReward (actSet t (x t ω)) f.1 (x t ω) -
          maxActReward (actSet t (x t ω)) f_star.1 (x t ω)) := by
    ext f
    rw [fgtsVaCenteredPotential_def, feelGoodTerm_def]
    simp only [sqLossDiff_def]
  rw [heq]
  have hmk : Measurable (fun f : ℱ ↦ (ω, f)) := measurable_const.prodMk measurable_id
  refine (Finset.measurable_sum Finset.univ fun s _ ↦ ?_).sub ?_
  · have hf_s : Measurable (fun f : ℱ ↦
        f.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) :=
      (hf_prod s).comp hmk
    exact (((measurable_const.sub hf_s).pow_const 2).sub measurable_const).const_mul _
  · exact ((hmax_prod.comp hmk).sub measurable_const).const_mul _

private lemma aemeasurable_centeredPotential_prod [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} {p₀ : Measure ℱ}
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s)
      (sigma s.1 ^ 2) P)
    (t : Fin T)
    (hf_prod : ∀ s : Fin t.1, Measurable (fun p : Ω × ℱ ↦
      p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod : Measurable
      (fun p : Ω × ℱ ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1))) :
    AEMeasurable (fun p : Ω × ℱ ↦
      fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t p.1 p.2) (P.prod p₀) := by
  have heq : (fun p : Ω × ℱ ↦
      fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t p.1 p.2) = fun p ↦
      (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        ((r ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1 -
            p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1,
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)) ^ 2 -
          (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1 -
            f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1,
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)) ^ 2)) -
      feelGoodCoeff c alpha sigma t.1 *
        (maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1) -
          maxActReward (actSet t (x t p.1)) f_star.1 (x t p.1)) := by
    ext p
    rw [fgtsVaCenteredPotential_def, feelGoodTerm_def]
    simp only [sqLossDiff_def]
  rw [heq]
  have hstar_mk : Measurable (fun p : Ω × ℱ ↦ (p.1, f_star)) :=
    measurable_fst.prodMk measurable_const
  refine (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin t.1)) fun s _ ↦ ?_).sub ?_
  · set s' : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
    have hf_star_s : Measurable (fun p : Ω × ℱ ↦ f_star.1 (x s' p.1, a s' p.1)) :=
      (hf_prod s).comp hstar_mk
    have heps_s : AEMeasurable (fun p : Ω × ℱ ↦ eps s' p.1) (P.prod p₀) :=
      (aestronglyMeasurable_of_isCondSubgaussianNoise
        (hsub s')).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hr_s : AEMeasurable (fun p : Ω × ℱ ↦ r s' p.1) (P.prod p₀) := by
      have hr_eq : (fun p : Ω × ℱ ↦ r s' p.1) =
          fun p ↦ f_star.1 (x s' p.1, a s' p.1) + eps s' p.1 := by ext p; exact hr s' p.1
      rw [hr_eq]
      exact hf_star_s.aemeasurable.add heps_s
    exact (((hr_s.sub (hf_prod s).aemeasurable).pow_const 2).sub
      ((hr_s.sub hf_star_s.aemeasurable).pow_const 2)).const_mul _
  · exact ((hmax_prod.sub (hmax_prod.comp hstar_mk)).const_mul _).aemeasurable

/-- `P`-integrability of bounded jointly measurable posterior expectations
`ω ↦ ∫ f : ℱ, g ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)` under conditional
sub-Gaussian noise and nonempty action sets. -/
theorem integrable_fgtsVaPosterior_integral [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s)
      (sigma s.1 ^ 2) P)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hf_prod : ∀ s : Fin t.1, Measurable (fun p : Ω × ℱ ↦
      p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod : Measurable
      (fun p : Ω × ℱ ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    {g : Ω → ℱ → ℝ} (hg_prod : Measurable (fun p : Ω × ℱ ↦ g p.1 p.2))
    {B : ℝ} (hg_bd : ∀ ω f, |g ω f| ≤ B) :
    Integrable (fun ω ↦
      ∫ f : ℱ, g ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) P := by
  have hU_prod := aemeasurable_centeredPotential_prod (P := P) (p₀ := p₀) f_star alpha c sigma
    actSet x a r eps hr G hsub t hf_prod hmax_prod
  have hexpU_prod : AEStronglyMeasurable
      (fun p : Ω × ℱ ↦ Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t
        p.1 p.2)) (P.prod p₀) :=
    (Real.measurable_exp.comp_aemeasurable hU_prod.neg).aestronglyMeasurable
  have hnum_meas : AEStronglyMeasurable (fun ω ↦ ∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) * g ω f ∂p₀) P :=
    (hexpU_prod.mul hg_prod.aestronglyMeasurable).integral_prod_right'
  have hden_meas : AEStronglyMeasurable (fun ω ↦ ∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) P :=
    hexpU_prod.integral_prod_right'
  have hrew : (fun ω ↦ ∫ f : ℱ, g ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) =
      fun ω ↦ (∫ f : ℱ,
        Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) *
          g ω f ∂p₀) /
        (∫ f : ℱ,
          Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) := by
    ext ω
    have hU_ω : AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀ :=
      (measurable_centeredPotential_slice f_star alpha c sigma actSet x a r t
        hf_prod hmax_prod ω).aemeasurable
    rw [fgtsVaPosterior_eq_centered hℱ f_star alpha c sigma actSet x a r t ω (hact_ne ω) hU_ω,
      InformationTheory.integral_expWeightsUpdate]
    simp only [neg_one_mul, smul_eq_mul, div_mul_eq_mul_div, integral_div]
  refine (integrable_const B).mono'
    (hrew ▸ (hnum_meas.aemeasurable.div hden_meas.aemeasurable).aestronglyMeasurable)
    (ae_of_all P fun ω ↦ ?_)
  have hU_ω : AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀ :=
    (measurable_centeredPotential_slice f_star alpha c sigma actSet x a r t
      hf_prod hmax_prod ω).aemeasurable
  have hprob : IsProbabilityMeasure (fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) :=
    isProbabilityMeasure_fgtsVaPosterior hℱ f_star alpha c sigma actSet x a r t ω
      (hact_ne ω) hU_ω
  have hg_ω : Measurable (g ω) := hg_prod.comp (measurable_const.prodMk measurable_id)
  have hg_int : Integrable (g ω) (fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) :=
    (integrable_const B).mono' hg_ω.aestronglyMeasurable
      (ae_of_all _ fun f ↦ by rw [Real.norm_eq_abs]; exact hg_bd ω f)
  calc ‖∫ f : ℱ, g ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)‖
      ≤ ∫ f : ℱ, ‖g ω f‖ ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _f : ℱ, B ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) :=
        integral_mono hg_int.norm (integrable_const B) fun f ↦ by
          rw [Real.norm_eq_abs]; exact hg_bd ω f
    _ = B := by simp

/-- **Unscaled Stepwise Posterior Concentration Inequality**:
under conditional sub-Gaussian noise (`IsCondSubgaussianNoise`) for a `[0, 1]`-bounded reward
class `ℱ`, the expected posterior value of
`∑ s < t, (invVarWeight alpha sigma s / 2) * leastSqErr f f_star (x s) (a s) -
feelGoodCoeff c alpha sigma t * feelGoodTerm (actSet t (x t)) f f_star (x t)`
at round `t` is `P`-integrable and bounded above by `logPartitionStep`. -/
theorem expected_posterior_unscaled_le_logPartitionStep [mΩ : MeasurableSpace Ω]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [MeasurableSpace ℱ]
    {P : Measure Ω} [IsProbabilityMeasure P] {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {alpha : ℝ} (halpha : 0 < alpha) (c : ℝ) {sigma : ℕ → ℝ} {T : ℕ}
    (hsigma_nonneg : ∀ s : Fin T, 0 ≤ sigma s.1)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (r eps : Fin T → Ω → ℝ) (hr : ∀ s : Fin T, ∀ ω, r s ω = f_star.1 (x s ω, a s ω) + eps s ω)
    (G : Fin T → MeasurableSpace Ω) (hG_le : ∀ s : Fin T, G s ≤ mΩ)
    (hG_mono : ∀ s₁ s₂ : Fin T, s₁ ≤ s₂ → G s₁ ≤ G s₂)
    (hf_eval_G : ∀ (s : Fin T) (f : ℱ), StronglyMeasurable[G s] (fun ω ↦ f.1 (x s ω, a s ω)))
    (hr_prev_G : ∀ s₁ s₂ : Fin T, s₁ < s₂ → StronglyMeasurable[G s₂] (r s₁))
    (hsub : ∀ s : Fin T, IsCondSubgaussianNoise (G s) (eps s) (sigma s.1 ^ 2) P)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hf_prod : ∀ s : Fin t.1, Measurable (fun p : Ω × ℱ ↦
      p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_prod : Measurable
      (fun p : Ω × ℱ ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1))) :
    Integrable (fun ω ↦ ∫ f : ℱ,
      ((∑ s : Fin t.1, (invVarWeight alpha sigma s.1 / 2) *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
        feelGoodCoeff c alpha sigma t.1 *
          feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
      ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) P ∧
    (∫ ω, (∫ f : ℱ,
      ((∑ s : Fin t.1, (invVarWeight alpha sigma s.1 / 2) *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
        feelGoodCoeff c alpha sigma t.1 *
          feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω))
      ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω)) ∂P ≤
      logPartitionStep P p₀ f_star alpha c sigma actSet x a r t) := by
  let Φ : Ω → ℱ → ℝ := fun ω f ↦
    (∑ s : Fin t.1, (invVarWeight alpha sigma s.1 / 2) *
      leastSqErr f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
    feelGoodCoeff c alpha sigma t.1 *
      feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)
  let B_Φ : ℝ := (∑ s : Fin t.1, |invVarWeight alpha sigma s.1 / 2|) +
    |feelGoodCoeff c alpha sigma t.1|
  have hΦ_bd : ∀ ω f, |Φ ω f| ≤ B_Φ := fun ω f ↦ by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (leastSqErr_nonneg _ _ _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (leastSqErr_le_one hℱ f.2 f_star.2 _ _)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_feelGoodTerm_le_one (hact_ne ω) hℱ f.2 f_star.2 _)
  have hΦ_prod : Measurable (fun p : Ω × ℱ ↦ Φ p.1 p.2) := by
    have hstar_mk : Measurable (fun p : Ω × ℱ ↦ (p.1, f_star)) :=
      measurable_fst.prodMk measurable_const
    have heq : (fun p : Ω × ℱ ↦ Φ p.1 p.2) = fun p ↦
        (∑ s : Fin t.1, (invVarWeight alpha sigma s.1 / 2) *
          (p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1,
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1) -
            f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1,
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)) ^ 2) -
        feelGoodCoeff c alpha sigma t.1 *
          (maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1) -
            maxActReward (actSet t (x t p.1)) f_star.1 (x t p.1)) := by
      ext p; simp only [Φ, leastSqErr_def, feelGoodTerm_def]
    rw [heq]
    refine (Finset.measurable_sum Finset.univ fun s _ ↦ ?_).sub
      ((hmax_prod.sub (hmax_prod.comp hstar_mk)).const_mul _)
    exact (((hf_prod s).sub ((hf_prod s).comp hstar_mk)).pow_const 2).const_mul _
  have hint_Φ := integrable_fgtsVaPosterior_integral (P := P) (p₀ := p₀) hℱ f_star alpha c sigma
    actSet x a r eps hr G hsub t hact_ne hf_prod hmax_prod hΦ_prod hΦ_bd
  refine ⟨hint_Φ, ?_⟩
  let ψ : Ω → ℱ → ℝ := fun ω f ↦
    ∑ s : Fin t.1, (-invVarWeight alpha sigma s.1 *
      sqLossDiff f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) +
      (invVarWeight alpha sigma s.1 / 2) *
        leastSqErr f.1 f_star.1
          (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
          (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω))
  have hψ_eq_sub : ∀ ω f, -ψ ω f =
      fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f - Φ ω f := by
    intro ω f
    rw [fgtsVaCenteredPotential_def]
    dsimp only [ψ, Φ]
    rw [Finset.sum_add_distrib]
    have hneg : ∑ s : Fin t.1, -invVarWeight alpha sigma s.1 *
        sqLossDiff f.1 f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
          (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) =
        -∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
          sqLossDiff f.1 f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg]
    ring
  -- Step 1: For every fixed f : ℱ, ∫ ω, exp (ψ ω f) ∂P ≤ 1 via exponential martingale and CGF.
  have hexp_ψ_le_one : ∀ f : ℱ, Integrable (fun ω ↦ Real.exp (ψ ω f)) P ∧
      ∫ ω, Real.exp (ψ ω f) ∂P ≤ 1 := by
    intro f
    let G_nat : ℕ → MeasurableSpace Ω := fun n ↦
      if hn : n < t.1 then G ⟨n, Nat.lt_trans hn t.2⟩ else G t
    let F_nat : ℕ → Ω → ℝ := fun n ω ↦
      if hn : n < t.1 then
        invVarWeight alpha sigma n *
          sqLossDiff f.1 f_star.1 (x ⟨n, Nat.lt_trans hn t.2⟩ ω)
            (a ⟨n, Nat.lt_trans hn t.2⟩ ω) (r ⟨n, Nat.lt_trans hn t.2⟩ ω)
      else 0
    have hG_nat_le : ∀ n, G_nat n ≤ mΩ := fun n ↦ by
      dsimp only [G_nat]; split_ifs with hn; exacts [hG_le _, hG_le t]
    have hG_nat_mono : ∀ m n, m ≤ n → G_nat m ≤ G_nat n := fun m n hmn ↦ by
      dsimp only [G_nat]
      split_ifs with hm hn hn
      · exact hG_mono _ _ hmn
      · exact hG_mono ⟨m, Nat.lt_trans hm t.2⟩ t hm.le
      · omega
      · exact le_rfl
    have hF_nat_prev : ∀ m n, m < n → StronglyMeasurable[G_nat n] (F_nat m) :=
      fun m n hmn ↦ by
        by_cases hm : m < t.1
        · set s₁ : Fin T := ⟨m, Nat.lt_trans hm t.2⟩
          have hFm : F_nat m = fun ω ↦ invVarWeight alpha sigma m *
              ((r s₁ ω - f.1 (x s₁ ω, a s₁ ω)) ^ 2 -
                (r s₁ ω - f_star.1 (x s₁ ω, a s₁ ω)) ^ 2) := by
            ext ω; simp [F_nat, hm, s₁, sqLossDiff_def]
          rw [hFm]
          by_cases hn : n < t.1
          · set s₂ : Fin T := ⟨n, Nat.lt_trans hn t.2⟩
            have hGn : G_nat n = G s₂ := by simp [G_nat, hn, s₂]
            rw [hGn]
            have hs12 : s₁ < s₂ := hmn
            have hf1 := (hf_eval_G s₁ f).mono (hG_mono s₁ s₂ hs12.le)
            have hfs := (hf_eval_G s₁ f_star).mono (hG_mono s₁ s₂ hs12.le)
            have hr1 := hr_prev_G s₁ s₂ hs12
            exact (((hr1.sub hf1).pow 2).sub ((hr1.sub hfs).pow 2)).const_mul _
          · have hGn : G_nat n = G t := by simp [G_nat, hn]
            rw [hGn]
            have hs1t : s₁ < t := hm
            have hf1 := (hf_eval_G s₁ f).mono (hG_mono s₁ t hs1t.le)
            have hfs := (hf_eval_G s₁ f_star).mono (hG_mono s₁ t hs1t.le)
            have hr1 := hr_prev_G s₁ t hs1t
            exact (((hr1.sub hf1).pow 2).sub ((hr1.sub hfs).pow 2)).const_mul _
        · have hFm : F_nat m = 0 := by ext ω; simp [F_nat, hm]
          rw [hFm]
          exact stronglyMeasurable_const
    have hcgf_step : ∀ (n : ℕ) (hn : n < t.1),
        let s' : Fin T := ⟨n, Nat.lt_trans hn t.2⟩
        Integrable (fun ω ↦ Real.exp (-F_nat n ω)) P ∧
        (∀ᵐ ω ∂P, Real.exp (-invVarWeight alpha sigma n *
          leastSqErr f.1 f_star.1 (x s' ω) (a s' ω)) ≤
            (P[fun ω' ↦ Real.exp (-F_nat n ω') | G_nat n]) ω) ∧
        (∀ᵐ ω ∂P, Real.log ((P[fun ω' ↦ Real.exp (-F_nat n ω') | G_nat n]) ω) ≤
          -(invVarWeight alpha sigma n / 2) * leastSqErr f.1 f_star.1 (x s' ω) (a s' ω)) := by
      intro n hn
      set s' : Fin T := ⟨n, Nat.lt_trans hn t.2⟩
      have hFn : F_nat n = fun ω ↦ invVarWeight alpha sigma s'.1 *
          sqLossDiff f.1 f_star.1 (x s' ω) (a s' ω) (r s' ω) := by
        ext ω; simp [F_nat, hn, s']
      have hGn : G_nat n = G s' := by simp [G_nat, hn, s']
      rw [hFn, hGn]
      obtain ⟨h1, h2, _⟩ := condExp_exp_neg_scaledLossDiff_le (G s') (hG_le s') hℱ f_star f
        halpha s'.1 (hsigma_nonneg s') (x s') (a s') (r s') (eps s') (hr s') (hf_eval_G s')
        (hsub s')
      obtain ⟨_, h4⟩ := log_condExp_exp_neg_scaledLossDiff_le (G s') (hG_le s') hℱ f_star f
        halpha s'.1 (hsigma_nonneg s') (x s') (a s') (r s') (eps s') (hr s') (hf_eval_G s')
        (hsub s')
      exact ⟨h1, h2, h4⟩
    have hint_exp : ∀ n, Integrable (fun ω ↦ Real.exp (-F_nat n ω)) P := fun n ↦ by
      by_cases hn : n < t.1
      · exact (hcgf_step n hn).1
      · have hFn : F_nat n = 0 := by ext ω; simp [F_nat, hn]
        rw [hFn]; simp
    have hmgf_pos : ∀ n, ∀ᵐ ω ∂P, 0 < (P[fun ω' ↦ Real.exp (-F_nat n ω') | G_nat n]) ω :=
      fun n ↦ by
        by_cases hn : n < t.1
        · filter_upwards [(hcgf_step n hn).2.1] with ω hω
          exact lt_of_lt_of_le (Real.exp_pos _) hω
        · have hFn : (fun ω' ↦ Real.exp (-F_nat n ω')) = fun _ ↦ (1 : ℝ) := by
            ext ω'; simp [F_nat, hn]
          rw [hFn, condExp_const (hG_nat_le n) (1 : ℝ)]
          exact ae_of_all P fun _ ↦ zero_lt_one
    have hxi_aemeas : ∀ n, AEStronglyMeasurable (centeredLogMGF (G_nat n) (F_nat n) P) P :=
      fun n ↦ by
        have hce_meas : AEStronglyMeasurable
            (fun ω ↦ Real.log ((P[fun ω' ↦ Real.exp (-F_nat n ω') | G_nat n]) ω)) P :=
          ((Real.measurable_log.comp
            stronglyMeasurable_condExp.measurable).stronglyMeasurable.mono
              (hG_nat_le n)).aestronglyMeasurable
        by_cases hn : n < t.1
        · set s' : Fin T := ⟨n, Nat.lt_trans hn t.2⟩
          have hFn_meas : AEStronglyMeasurable (F_nat n) P := by
            have hFn : F_nat n = fun ω ↦ invVarWeight alpha sigma n *
                (leastSqErr f.1 f_star.1 (x s' ω) (a s' ω) -
                  2 * eps s' ω * (f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω))) := by
              ext ω
              simp only [F_nat, hn, ↓reduceDIte]
              dsimp only [s']
              rw [hr ⟨n, Nat.lt_trans hn t.2⟩ ω, sqLossDiff_add_noise]
            rw [hFn]
            have hf_m : AEStronglyMeasurable (fun ω ↦ f.1 (x s' ω, a s' ω)) P :=
              ((hf_eval_G s' f).mono (hG_le s')).aestronglyMeasurable
            have hfs_m : AEStronglyMeasurable (fun ω ↦ f_star.1 (x s' ω, a s' ω)) P :=
              ((hf_eval_G s' f_star).mono (hG_le s')).aestronglyMeasurable
            have heps_m := aestronglyMeasurable_of_isCondSubgaussianNoise (hsub s')
            have hls_m : AEStronglyMeasurable
                (fun ω ↦ leastSqErr f.1 f_star.1 (x s' ω) (a s' ω)) P := by
              simp_rw [leastSqErr_def]
              exact (hf_m.sub hfs_m).pow 2
            exact (hls_m.sub ((heps_m.const_mul 2).mul (hf_m.sub hfs_m))).const_mul _
          exact hFn_meas.neg.sub hce_meas
        · have hFn : F_nat n = 0 := by ext ω; simp [F_nat, hn]
          have hzero : AEStronglyMeasurable (fun ω ↦ -F_nat n ω) P := by
            simp only [hFn, Pi.zero_apply, neg_zero]
            exact aestronglyMeasurable_const
          exact hzero.sub hce_meas
    let w_nat : ℕ → Ω → ℝ := fun n ω ↦
      if hn : n < t.1 then
        2 * invVarWeight alpha sigma n *
          (f.1 (x ⟨n, Nat.lt_trans hn t.2⟩ ω, a ⟨n, Nat.lt_trans hn t.2⟩ ω) -
            f_star.1 (x ⟨n, Nat.lt_trans hn t.2⟩ ω, a ⟨n, Nat.lt_trans hn t.2⟩ ω)) *
          eps ⟨n, Nat.lt_trans hn t.2⟩ ω
      else 0
    have hxi_le_w : ∀ n, centeredLogMGF (G_nat n) (F_nat n) P ≤ᵐ[P] w_nat n := fun n ↦ by
      by_cases hn : n < t.1
      · set s' : Fin T := ⟨n, Nat.lt_trans hn t.2⟩
        filter_upwards [(hcgf_step n hn).2.1] with ω hlow
        have hpos : 0 < (P[fun ω' ↦ Real.exp (-F_nat n ω') | G_nat n]) ω :=
          lt_of_lt_of_le (Real.exp_pos _) hlow
        have hlog_ge : -invVarWeight alpha sigma n *
            leastSqErr f.1 f_star.1 (x s' ω) (a s' ω) ≤
              Real.log ((P[fun ω' ↦ Real.exp (-F_nat n ω') | G_nat n]) ω) :=
          (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlow)
        have hFn_val : -F_nat n ω = -invVarWeight alpha sigma n *
            leastSqErr f.1 f_star.1 (x s' ω) (a s' ω) + w_nat n ω := by
          simp only [F_nat, w_nat, hn, ↓reduceDIte, s', hr s' ω, sqLossDiff_add_noise]
          ring
        have hxi_def : centeredLogMGF (G_nat n) (F_nat n) P ω =
            -F_nat n ω - Real.log ((P[fun ω' ↦ Real.exp (-F_nat n ω') | G_nat n]) ω) := rfl
        rw [hxi_def, hFn_val]
        linarith
      · have hFn0 : F_nat n = 0 := by ext ω; simp [F_nat, hn]
        have hwn0 : w_nat n = 0 := by ext ω; simp [w_nat, hn]
        have hexp1 : (fun ω' ↦ Real.exp (-F_nat n ω')) = fun _ ↦ (1 : ℝ) := by
          ext ω'; simp [hFn0]
        refine ae_of_all P fun ω ↦ ?_
        have hxi_def : centeredLogMGF (G_nat n) (F_nat n) P ω =
            -F_nat n ω - Real.log ((P[fun ω' ↦ Real.exp (-F_nat n ω') | G_nat n]) ω) := rfl
        rw [hxi_def, hexp1, condExp_const (hG_nat_le n) (1 : ℝ)]
        simp [hFn0, hwn0]
    have hexp_kw_int : ∀ (K n : ℕ), Integrable (fun ω ↦ Real.exp ((K : ℝ) * w_nat n ω)) P := by
      intro K n
      by_cases hn : n < t.1
      · set s' : Fin T := ⟨n, Nat.lt_trans hn t.2⟩
        let Y_Kn : Ω → ℝ := fun ω ↦ (K : ℝ) * (2 * invVarWeight alpha sigma n *
          (f.1 (x s' ω, a s' ω) - f_star.1 (x s' ω, a s' ω)))
        have hY_meas : StronglyMeasurable[G s'] Y_Kn :=
          (((hf_eval_G s' f).sub (hf_eval_G s' f_star)).const_mul _).const_mul _
        have hY_bd : ∀ ω, |Y_Kn ω| ≤ (K : ℝ) * (2 * |invVarWeight alpha sigma n|) := fun ω ↦ by
          dsimp only [Y_Kn]
          rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
            (abs_sub_le_one_of_mem hℱ f.2 f_star.2 _)) (Nat.cast_nonneg K)
        refine (integrable_exp_mul_of_abs_le (hG_le s') hY_meas hY_bd (hsub s')).congr
          (ae_of_all P fun ω ↦ ?_)
        simp only [w_nat, hn, ↓reduceDIte, Y_Kn, s']
        ring_nf
      · have hwn0 : w_nat n = 0 := by ext ω; simp [w_nat, hn]
        simp [hwn0]
    have hprod_int : ∀ K : ℕ, Integrable
        (fun ω ↦ Real.exp (∑ n ∈ Finset.range K, centeredLogMGF (G_nat n) (F_nat n) P ω)) P := by
      intro K
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp
      · have hmeas_K : AEStronglyMeasurable
            (fun ω ↦ Real.exp (∑ n ∈ Finset.range K, centeredLogMGF (G_nat n) (F_nat n) P ω)) P :=
          Real.continuous_exp.comp_aestronglyMeasurable
            (Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun n _ ↦ hxi_aemeas n)
        have hae_sum : ∀ᵐ ω ∂P, ∑ n ∈ Finset.range K, centeredLogMGF (G_nat n) (F_nat n) P ω ≤
            ∑ n ∈ Finset.range K, w_nat n ω := by
          have hall : ∀ n ∈ Finset.range K,
              ∀ᵐ ω ∂P, centeredLogMGF (G_nat n) (F_nat n) P ω ≤ w_nat n ω :=
            fun n _ ↦ hxi_le_w n
          rw [← Finset.eventually_all] at hall
          filter_upwards [hall] with ω hω
          exact Finset.sum_le_sum hω
        refine (integrable_finsetSum (Finset.range K) fun n _ ↦ hexp_kw_int K n).mono'
          hmeas_K ?_
        filter_upwards [hae_sum] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (Real.exp_le_exp.mpr hω).trans
          (exp_sum_range_le_sum_exp_mul hK fun n ↦ w_nat n ω)
    have hmart_eq := integral_exp_sum_centeredLogMGF_eq_one hG_nat_le hF_nat_prev hG_nat_mono
      hint_exp hmgf_pos hprod_int t.1
    have hψ_le_xi : ∀ᵐ ω ∂P, ψ ω f ≤
        ∑ n ∈ Finset.range t.1, centeredLogMGF (G_nat n) (F_nat n) P ω := by
      have hall : ∀ s : Fin t.1, ∀ᵐ ω ∂P,
          -invVarWeight alpha sigma s.1 * sqLossDiff f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) +
          (invVarWeight alpha sigma s.1 / 2) * leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) ≤
          centeredLogMGF (G_nat s.1) (F_nat s.1) P ω := by
        intro s
        filter_upwards [(hcgf_step s.1 s.2).2.2] with ω hlog
        have hxi_def : centeredLogMGF (G_nat s.1) (F_nat s.1) P ω =
            -F_nat s.1 ω - Real.log ((P[fun ω' ↦ Real.exp (-F_nat s.1 ω') | G_nat s.1]) ω) := rfl
        have hFs : F_nat s.1 ω = invVarWeight alpha sigma s.1 *
            sqLossDiff f.1 f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
              (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) := by
          simp [F_nat, s.2]
        rw [hxi_def, hFs]
        linarith
      rw [← Filter.eventually_all] at hall
      filter_upwards [hall] with ω hω
      calc ψ ω f
          ≤ ∑ s : Fin t.1, centeredLogMGF (G_nat s.1) (F_nat s.1) P ω :=
            Finset.sum_le_sum fun s _ ↦ hω s
        _ = ∑ n ∈ Finset.range t.1, centeredLogMGF (G_nat n) (F_nat n) P ω :=
            sum_fin_eq_sum_range t.1 (fun n ↦ centeredLogMGF (G_nat n) (F_nat n) P ω)
    have hψ_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (ψ ω f)) P := by
      have hψ_neg : ∀ ω, ψ ω f =
          Φ ω f - fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f :=
        fun ω ↦ by linarith [hψ_eq_sub ω f]
      simp_rw [hψ_neg]
      have hmk_f : Measurable (fun ω : Ω ↦ (ω, f)) := measurable_id.prodMk measurable_const
      have hΦ_f : AEStronglyMeasurable (fun ω ↦ Φ ω f) P :=
        (hΦ_prod.comp hmk_f).aestronglyMeasurable
      have hU_f : AEStronglyMeasurable
          (fun ω ↦ fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) P := by
        have heq_U : (fun ω ↦ fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) =
            fun ω ↦ (∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
              (leastSqErr f.1 f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
                  (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) -
                2 * eps ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω *
                  (f.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) -
                    f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω,
                      a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)))) -
              feelGoodCoeff c alpha sigma t.1 *
                feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω) := by
          ext ω
          rw [fgtsVaCenteredPotential_def]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hr _ ω, sqLossDiff_add_noise]
        rw [heq_U]
        have hstar_mk : Measurable (fun ω : Ω ↦ (ω, f_star)) :=
          measurable_id.prodMk measurable_const
        have hfg_m : Measurable
            (fun ω ↦ feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)) := by
          have hfg_eq : (fun ω ↦ feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)) =
              fun ω ↦ maxActReward (actSet t (x t ω)) f.1 (x t ω) -
                maxActReward (actSet t (x t ω)) f_star.1 (x t ω) := by
            ext ω; rw [feelGoodTerm_def]
          rw [hfg_eq]
          exact (hmax_prod.comp hmk_f).sub (hmax_prod.comp hstar_mk)
        refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun s _ ↦ ?_).sub
          (hfg_m.const_mul _).aestronglyMeasurable
        set s' : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
        have hf_s : AEStronglyMeasurable (fun ω ↦ f.1 (x s' ω, a s' ω)) P :=
          ((hf_eval_G s' f).mono (hG_le s')).aestronglyMeasurable
        have hfs_s : AEStronglyMeasurable (fun ω ↦ f_star.1 (x s' ω, a s' ω)) P :=
          ((hf_eval_G s' f_star).mono (hG_le s')).aestronglyMeasurable
        have heps_s := aestronglyMeasurable_of_isCondSubgaussianNoise (hsub s')
        have hls_s : AEStronglyMeasurable
            (fun ω ↦ leastSqErr f.1 f_star.1 (x s' ω) (a s' ω)) P := by
          simp_rw [leastSqErr_def]
          exact (hf_s.sub hfs_s).pow 2
        exact (hls_s.sub ((heps_s.const_mul 2).mul (hf_s.sub hfs_s))).const_mul _
      exact Real.continuous_exp.comp_aestronglyMeasurable (hΦ_f.sub hU_f)
    have hint_ψ : Integrable (fun ω ↦ Real.exp (ψ ω f)) P := by
      refine (hprod_int t.1).mono' hψ_meas ?_
      filter_upwards [hψ_le_xi] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr hω
    refine ⟨hint_ψ, ?_⟩
    refine (integral_mono_ae hint_ψ (hprod_int t.1) ?_).trans_eq hmart_eq
    filter_upwards [hψ_le_xi] with ω hω
    exact Real.exp_le_exp.mpr hω
  -- Step 2: Tonelli + Jensen (log W ω ≤ W ω - 1) on W ω := ∫ f, exp (ψ ω f) ∂p₀.
  let W : Ω → ℝ := fun ω ↦ ∫ f : ℱ, Real.exp (ψ ω f) ∂p₀
  have hU_prod := aemeasurable_centeredPotential_prod (P := P) (p₀ := p₀) f_star alpha c sigma
    actSet x a r eps hr G hsub t hf_prod hmax_prod
  have hψ_prod : AEMeasurable (fun p : Ω × ℱ ↦ ψ p.1 p.2) (P.prod p₀) := by
    have heq : (fun p : Ω × ℱ ↦ ψ p.1 p.2) = fun p ↦
        Φ p.1 p.2 - fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t p.1 p.2 := by
      ext p; linarith [hψ_eq_sub p.1 p.2]
    rw [heq]
    exact hΦ_prod.aemeasurable.sub hU_prod
  have hW_meas : AEStronglyMeasurable W P :=
    ((Real.measurable_exp.comp_aemeasurable
      hψ_prod).aestronglyMeasurable).integral_prod_right'
  let M_U : Ω → ℝ := fun ω ↦ (∑ s : Fin t.1, |invVarWeight alpha sigma s.1| *
    (1 + 2 * |r ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω|)) + |feelGoodCoeff c alpha sigma t.1|
  have hr_int : ∀ s : Fin T, Integrable (r s) P := fun s ↦ by
    have hr_eq : r s = fun ω ↦ f_star.1 (x s ω, a s ω) + eps s ω := funext (hr s)
    rw [hr_eq]
    have hfs_int : Integrable (fun ω ↦ f_star.1 (x s ω, a s ω)) P :=
      (integrable_const 1).mono' (((hf_eval_G s f_star).mono (hG_le s)).aestronglyMeasurable)
        (ae_of_all P fun ω ↦ by
          obtain ⟨h0, h1⟩ := hℱ f_star f_star.2 (x s ω, a s ω)
          rw [Real.norm_of_nonneg h0]; exact h1)
    exact hfs_int.add (condExp_eq_zero_of_isCondSubgaussianNoise (G s) (hG_le s) (hsub s)).1
  have hMU_int : Integrable M_U P :=
    (integrable_finsetSum Finset.univ fun s _ ↦
      ((integrable_const 1).add ((hr_int _).norm.const_mul 2)).const_mul _).add
        (integrable_const _)
  have hψ_slice_meas : ∀ ω, AEMeasurable (ψ ω) p₀ := fun ω ↦ by
    have heq : ψ ω = fun f ↦ Φ ω f -
        fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f := by
      ext f; linarith [hψ_eq_sub ω f]
    rw [heq]
    exact (hΦ_prod.comp (measurable_const.prodMk measurable_id)).aemeasurable.sub
      (measurable_centeredPotential_slice f_star alpha c sigma actSet x a r t
        hf_prod hmax_prod ω).aemeasurable
  have hψ_slice_bd : ∀ ω f, |ψ ω f| ≤ M_U ω + B_Φ := fun ω f ↦ by
    have heq : ψ ω f = Φ ω f -
        fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f := by
      linarith [hψ_eq_sub ω f]
    rw [heq]
    have hU_le := abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet x a r t ω
      (hact_ne ω) f
    linarith [abs_sub (Φ ω f)
      (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f), hΦ_bd ω f]
  have hexp_ψ_p₀_int : ∀ ω, Integrable (fun f ↦ Real.exp (ψ ω f)) p₀ := fun ω ↦ by
    simpa only [one_mul] using InformationTheory.integrable_exp_mul_of_ae_abs_le
      (hψ_slice_meas ω) (ae_of_all p₀ (hψ_slice_bd ω)) 1
  have hW_bounds : ∀ ω, Real.exp (-(M_U ω + B_Φ)) ≤ W ω ∧ W ω ≤ Real.exp (M_U ω + B_Φ) := by
    intro ω
    constructor
    · refine (by simp [measureReal_def] : Real.exp (-(M_U ω + B_Φ)) =
          ∫ _ : ℱ, Real.exp (-(M_U ω + B_Φ)) ∂p₀).trans_le ?_
      exact integral_mono (integrable_const _) (hexp_ψ_p₀_int ω) fun f ↦
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hψ_slice_bd ω f)).1])
    · refine (integral_mono (hexp_ψ_p₀_int ω) (integrable_const _) fun f ↦
        Real.exp_le_exp.mpr (abs_le.mp (hψ_slice_bd ω f)).2).trans_eq (by simp [measureReal_def])
  have hW_nonneg : ∀ ω, 0 ≤ W ω := fun ω ↦ (Real.exp_pos _).le.trans (hW_bounds ω).1
  have hW_lint : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P ≤ 1 := by
    have hofReal_W : ∀ ω, ENNReal.ofReal (W ω) = ∫⁻ f, ENNReal.ofReal (Real.exp (ψ ω f)) ∂p₀ :=
      fun ω ↦ ofReal_integral_eq_lintegral_ofReal (hexp_ψ_p₀_int ω)
        (ae_of_all p₀ fun _ ↦ (Real.exp_pos _).le)
    simp_rw [hofReal_W]
    have hswap := lintegral_lintegral_swap (μ := P) (ν := p₀)
      (f := fun ω f ↦ ENNReal.ofReal (Real.exp (ψ ω f)))
      (ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable hψ_prod))
    rw [hswap]
    have hinner : ∀ f : ℱ, ∫⁻ ω, ENNReal.ofReal (Real.exp (ψ ω f)) ∂P ≤ 1 := fun f ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hexp_ψ_le_one f).1
        (ae_of_all P fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_one.mpr (hexp_ψ_le_one f).2
    calc ∫⁻ f, ∫⁻ ω, ENNReal.ofReal (Real.exp (ψ ω f)) ∂P ∂p₀
        ≤ ∫⁻ _f : ℱ, (1 : ℝ≥0∞) ∂p₀ := lintegral_mono hinner
      _ = 1 := by simp
  have hW_int : Integrable W P :=
    ⟨hW_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all P hW_nonneg)).mpr
      (lt_of_le_of_lt hW_lint ENNReal.one_lt_top)⟩
  have hW_int_le_one : ∫ ω, W ω ∂P ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P hW_nonneg) hW_meas]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hW_lint).trans_eq ENNReal.toReal_one
  have hlogW_int : Integrable (fun ω ↦ Real.log (W ω)) P := by
    refine (hMU_int.add (integrable_const B_Φ)).mono'
      (Real.measurable_log.comp_aemeasurable hW_meas.aemeasurable).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    obtain ⟨hlow, hhigh⟩ := hW_bounds ω
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    exact ⟨(Real.log_exp (-(M_U ω + B_Φ))).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlow),
      (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow) hhigh).trans_eq (Real.log_exp _)⟩
  have hlogW_nonpos : ∫ ω, Real.log (W ω) ∂P ≤ 0 := by
    have hle : ∫ ω, Real.log (W ω) ∂P ≤ ∫ ω, (W ω - 1) ∂P :=
      integral_mono hlogW_int (hW_int.sub (integrable_const 1)) fun ω ↦
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le (Real.exp_pos _) (hW_bounds ω).1)
    rw [integral_sub hW_int (integrable_const 1)] at hle
    simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul] at hle
    linarith
  -- Step 3: Pointwise Donsker–Varadhan cancellation and outer P-integration.
  let Z_part : Ω → ℝ := fun ω ↦ ∫ f : ℱ,
    Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀
  have hZpart_meas : AEStronglyMeasurable Z_part P :=
    ((Real.measurable_exp.comp_aemeasurable hU_prod.neg).aestronglyMeasurable).integral_prod_right'
  have hlogZ_int : Integrable (fun ω ↦ Real.log (Z_part ω)) P := by
    refine hMU_int.mono'
      (Real.measurable_log.comp_aemeasurable hZpart_meas.aemeasurable).aestronglyMeasurable
      (ae_of_all P fun ω ↦ ?_)
    have hU_ω : AEMeasurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) p₀ :=
      (measurable_centeredPotential_slice f_star alpha c sigma actSet x a r t
        hf_prod hmax_prod ω).aemeasurable
    have hexp_int : Integrable
        (fun f ↦
          Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f)) p₀ := by
      simpa only [neg_one_mul] using InformationTheory.integrable_exp_mul_of_ae_abs_le hU_ω
        (ae_of_all p₀ fun f ↦
          abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet x a r t ω
            (hact_ne ω) f) (-1)
    have hlow : Real.exp (-M_U ω) ≤ Z_part ω := by
      refine (by simp [measureReal_def] : Real.exp (-M_U ω) =
          ∫ _ : ℱ, Real.exp (-M_U ω) ∂p₀).trans_le ?_
      exact integral_mono (integrable_const _) hexp_int fun f ↦ Real.exp_le_exp.mpr <| by
        linarith [(abs_le.mp (abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet
          x a r t ω (hact_ne ω) f)).2]
    have hhigh : Z_part ω ≤ Real.exp (M_U ω) := by
      refine (integral_mono hexp_int (integrable_const (Real.exp (M_U ω))) fun f ↦
        Real.exp_le_exp.mpr ?_).trans_eq (by simp [measureReal_def])
      linarith [(abs_le.mp (abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet
        x a r t ω (hact_ne ω) f)).1]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨Real.log_exp (-M_U ω) ▸ Real.log_le_log (Real.exp_pos _) hlow,
      Real.log_exp (M_U ω) ▸ Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hlow) hhigh⟩
  have hpointwise : ∀ ω : Ω,
      ∫ f : ℱ, Φ ω f ∂(fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω) ≤
        -Real.log (Z_part ω) + Real.log (W ω) := by
    intro ω
    set U_ω := fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω
    have hU_meas : AEMeasurable U_ω p₀ :=
      (measurable_centeredPotential_slice f_star alpha c sigma actSet x a r t
        hf_prod hmax_prod ω).aemeasurable
    have hU_bd : ∀ᵐ f ∂p₀, |U_ω f| ≤ M_U ω :=
      ae_of_all p₀ fun f ↦ abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet x a r
        t ω (hact_ne ω) f
    have hpost_eq := fgtsVaPosterior_eq_centered hℱ f_star alpha c sigma actSet x a r t ω
      (hact_ne ω) hU_meas
    rw [hpost_eq]
    set q := expWeightsUpdate p₀ 1 U_ω
    have hprob_q : IsProbabilityMeasure q :=
      InformationTheory.isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hU_meas hU_bd 1
    have hkl_q : klDiv q p₀ ≠ ∞ :=
      InformationTheory.klDiv_expWeightsUpdate_self_ne_top hU_meas hU_bd 1
    have hdv_low := donsker_varadhan_lower_bound (P₀ := p₀) (P := q)
      (U := fun f ↦ -ψ ω f) (hψ_slice_meas ω).neg
      (ae_of_all p₀ fun f ↦ by rw [abs_neg]; exact hψ_slice_bd ω f) hkl_q
    simp only [neg_neg] at hdv_low
    have hdv_eq := donsker_varadhan_attained (P₀ := p₀) (U := U_ω) hU_meas hU_bd
    have hU_q_int : Integrable U_ω q :=
      (integrable_const (M_U ω)).mono'
        (measurable_centeredPotential_slice f_star alpha c sigma actSet x a r t
          hf_prod hmax_prod ω).aestronglyMeasurable
        (ae_of_all q fun f ↦ by
          rw [Real.norm_eq_abs]
          exact abs_fgtsVaCenteredPotential_le hℱ f_star alpha c sigma actSet x a r t ω
            (hact_ne ω) f)
    have hΦ_q_int : Integrable (Φ ω) q :=
      (integrable_const B_Φ).mono'
        (hΦ_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all q fun f ↦ by rw [Real.norm_eq_abs]; exact hΦ_bd ω f)
    have hint_sub : ∫ f : ℱ, (-ψ ω f) ∂q = (∫ f : ℱ, U_ω f ∂q) - ∫ f : ℱ, Φ ω f ∂q := by
      have hfn : (fun f : ℱ ↦ -ψ ω f) = fun f ↦ U_ω f - Φ ω f := funext (hψ_eq_sub ω)
      rw [hfn, integral_sub hU_q_int hΦ_q_int]
    dsimp only [W, Z_part]
    linarith
  have hlogZ_neg : Integrable (fun ω ↦ -Real.log (Z_part ω)) P := hlogZ_int.neg
  have hint_le := integral_mono hint_Φ (hlogZ_neg.add hlogW_int) hpointwise
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hlogZ_neg hlogW_int, integral_neg, ← logPartitionStep_def] at hint_le
  linarith

end MainPosteriorInequality

end Papers.arxiv_2511_02123
