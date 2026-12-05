module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moongyu Jeon, Sangwoo Shin, Dongjae Jeon,
   Albert No, "Information-Theoretic Discrete Diffusion", arXiv:2510.24088 (v1),
   https://arxiv.org/abs/2510.24088v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24088.ConditionalLikelihood
public import Papers.arxiv_2510_24088.InformationMDSE
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Coupled Log-Likelihood Ratios, Non-Vacuity Witnesses, and Errata Counterexamples

This module formalizes Section 4.3 and Appendix D.3 of *Information-Theoretic Discrete Diffusion*
(`arXiv:2510.24088v1`), together with concrete non-degenerate domain witnesses for both the general
CTMC (`InformationMDSE`) and absorbing masked (`MaskedDiffusion` / `ConditionalLikelihood`)
theorems, and genuine-carrier counterexamples for the two typographical discrepancies documented in
`README.md#formalization-notes`:

* Coupled unconditional and conditional time-free log-likelihood ratio identities
  (`logLikelihoodRatio_timeFree`, `condLogLikelihoodRatio_timeFree`).
* `twoStateFlipRate`, `twoStateFlipKernel`, `twoStatePriorPMF`, and `witness_twoStateCTMC_iMDSE`:
  a concrete 2-state symmetric CTMC on `Fin 2` with non-uniform initial distribution `(1/3, 2/3)`
  converging to the uniform stationary distribution `(1/2, 1/2)`, jointly satisfying all hypotheses
  of `pointwise_iMDSE`, `marginal_iMDSE`, `nll_decomposition_iMDSE_finite`,
  `nll_decomposition_iMDSE_infinite_Ioi`, and `nll_decomposition_iMDSE_infinite`.
* `binaryTwoTokenPMF`, `witness_binaryTwoToken_nonvacuous`, and `binaryTwoTokenPMF_not_product`:
  a genuinely non-product 2-token distribution on `Fin 2 → Bool` jointly satisfying all hypotheses
  of the absorbing, time-free, conditional, and coupled-ratio theorems.
* `counterexample_pointwiseEquivalence_sigmaBar` and `counterexample_subseqLemma_cleanIndicator`:
  genuine-carrier counterexamples witnessing items 1 and 2 of `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2510_24088.logLikelihoodRatio_timeFree`,
  `Papers.arxiv_2510_24088.condLogLikelihoodRatio_timeFree`
* `Papers.arxiv_2510_24088.twoStateFlipRate`, `Papers.arxiv_2510_24088.twoStateFlipKernel`,
  `Papers.arxiv_2510_24088.twoStatePriorPMF`,
  `Papers.arxiv_2510_24088.witness_twoStateCTMC_iMDSE`
* `Papers.arxiv_2510_24088.binaryTwoTokenPMF`,
  `Papers.arxiv_2510_24088.witness_binaryTwoToken_nonvacuous`,
  `Papers.arxiv_2510_24088.binaryTwoTokenPMF_not_product`
* `Papers.arxiv_2510_24088.counterexample_pointwiseEquivalence_sigmaBar`,
  `Papers.arxiv_2510_24088.counterexample_subseqLemma_cleanIndicator`

## Source correspondence

* Section 4.3 (`eq:ratio`) and Appendix D.3 (`app:exp_variance`) in
  `main.tex`.

## Formalization Notes

* `counterexample_pointwiseEquivalence_sigmaBar` witnesses item 1 (`σ̄(t)` vs. `σ(t)` in Lemma
  `lemma pointwise equivalence` at `main.tex:565` vs. `main.tex:1036`), and
  `counterexample_subseqLemma_cleanIndicator` witnesses item 2 (`1[x_0^i = [M]]` vs.
  `1[x_λ^i = [M]]` in Lemma C.1 of Appendix C.5 at `main.tex:1083`); see
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2510_24088

section CoupledLikelihoodRatios

/-- **Coupled Unconditional Log-Likelihood Ratio**:
Using a shared mask subset `I ~ timeFreeMaskPMF hL`,
`log (p₀(y₀) / p₀(x₀)) = H_L * 𝔼_{p(I)} [∑_{i ∉ I} log (p₀(y₀^i | y₀^I) / p₀(x₀^i | x₀^I))]`. -/
theorem logLikelihoodRatio_timeFree {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ} (hL : 0 < L)
    (p₀ : PMF (Fin L → A)) (x₀ y₀ : Fin L → A)
    (hx₀ : 0 < (p₀ x₀).toReal) (hy₀ : 0 < (p₀ y₀).toReal) :
    Real.log ((p₀ y₀).toReal / (p₀ x₀).toReal) =
      (harmonic L : ℝ) * ∑ I : Finset (Fin L),
        (timeFreeMaskPMF hL I).toReal *
          ∑ i ∈ Finset.univ \ I,
            Real.log (condTokenProb p₀ (maskOnSet y₀ I) i (y₀ i) /
              condTokenProb p₀ (maskOnSet x₀ I) i (x₀ i)) := by
  have hx_tf := nll_timeFree hL p₀ x₀ hx₀
  have hy_tf := nll_timeFree hL p₀ y₀ hy₀
  have hlog_lhs : Real.log ((p₀ y₀).toReal / (p₀ x₀).toReal) =
      (- Real.log (p₀ x₀).toReal) - (- Real.log (p₀ y₀).toReal) := by
    rw [Real.log_div hy₀.ne' hx₀.ne']
    ring
  rw [hlog_lhs, hx_tf, hy_tf, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hI : I = Finset.univ
  · subst hI
    simp
  · have hsub_sum : (timeFreeMaskPMF hL I).toReal *
        (∑ i ∈ Finset.univ \ I, Real.log (1 / condTokenProb p₀ (maskOnSet x₀ I) i (x₀ i))) -
        (timeFreeMaskPMF hL I).toReal *
        (∑ i ∈ Finset.univ \ I, Real.log (1 / condTokenProb p₀ (maskOnSet y₀ I) i (y₀ i))) =
        (timeFreeMaskPMF hL I).toReal *
        ∑ i ∈ Finset.univ \ I,
          (Real.log (1 / condTokenProb p₀ (maskOnSet x₀ I) i (x₀ i)) -
            Real.log (1 / condTokenProb p₀ (maskOnSet y₀ I) i (y₀ i))) := by
      rw [← mul_sub, Finset.sum_sub_distrib]
    rw [hsub_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmatch_x : matchesUnmasked (maskOnSet x₀ I) x₀ :=
      (matchesUnmasked_maskOnSet x₀ x₀ I).mpr fun _ _ ↦ rfl
    have hmatch_y : matchesUnmasked (maskOnSet y₀ I) y₀ :=
      (matchesUnmasked_maskOnSet y₀ y₀ I).mpr fun _ _ ↦ rfl
    have hpx_pos : 0 < condTokenProb p₀ (maskOnSet x₀ I) i (x₀ i) := by
      rw [condTokenProb_def]
      refine div_pos ?_ ?_
      · exact lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_x, rfl⟩))
      · exact lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_x⟩))
    have hpy_pos : 0 < condTokenProb p₀ (maskOnSet y₀ I) i (y₀ i) := by
      rw [condTokenProb_def]
      refine div_pos ?_ ?_
      · exact lt_of_lt_of_le hy₀ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_y, rfl⟩))
      · exact lt_of_lt_of_le hy₀ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_y⟩))
    rw [one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_div hpy_pos.ne' hpx_pos.ne']
    ring

/-- **Coupled Conditional Log-Likelihood Ratio**:
For prompt `x₀^{I₂}` and two positive-probability completions `x₀^{I₁}, y₀^{I₁}` agreeing on `I₂`,
`log (p₀(y₀^{I₁} | x₀^{I₂}) / p₀(x₀^{I₁} | x₀^{I₂})) =
  H_{|I₁|} * 𝔼_{p(J)}
    [∑_{i ∈ I₁ \ J} log (p₀(y₀^i | y₀^{J ∪ I₂}) / p₀(x₀^i | x₀^{J ∪ I₂}))]`. -/
theorem condLogLikelihoodRatio_timeFree {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ y₀ : Fin L → A) (I₁ I₂ : Finset (Fin L))
    (hI₁ : I₁.Nonempty)
    (hagree : restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂)
    (hctx : 0 < (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal)
    (hx₀ : 0 < condSubseqProb p₀ x₀ I₁ I₂)
    (hy₀ : 0 < condSubseqProb p₀ y₀ I₁ I₂) :
    Real.log (condSubseqProb p₀ y₀ I₁ I₂ / condSubseqProb p₀ x₀ I₁ I₂) =
      (harmonic I₁.card : ℝ) * ∑ J : Finset (Fin I₁.card),
        (timeFreeMaskPMF (Finset.card_pos.mpr hI₁) J).toReal *
          ∑ i ∈ Finset.univ \ J,
            Real.log (
              condTokenProb p₀
                (maskOnSet y₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
                (I₁.orderEmbOfFin rfl i) (y₀ (I₁.orderEmbOfFin rfl i)) /
              condTokenProb p₀
                (maskOnSet x₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
                (I₁.orderEmbOfFin rfl i) (x₀ (I₁.orderEmbOfFin rfl i))) := by
  have hx_tf := nll_conditional_timeFree p₀ x₀ I₁ I₂ hI₁ hctx hx₀
  have hctx_y : 0 < (subseqMarginal p₀ I₂ (restrictSubseq y₀ I₂)).toReal := by
    rwa [hagree]
  have hy_tf := nll_conditional_timeFree p₀ y₀ I₁ I₂ hI₁ hctx_y hy₀
  have hlog_lhs : Real.log (condSubseqProb p₀ y₀ I₁ I₂ / condSubseqProb p₀ x₀ I₁ I₂) =
      (- Real.log (condSubseqProb p₀ x₀ I₁ I₂)) - (- Real.log (condSubseqProb p₀ y₀ I₁ I₂)) := by
    rw [Real.log_div hy₀.ne' hx₀.ne']
    ring
  rw [hlog_lhs, hx_tf, hy_tf, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases hJ : J = Finset.univ
  · subst hJ
    simp
  · have hsub_sum : (timeFreeMaskPMF (Finset.card_pos.mpr hI₁) J).toReal *
        (∑ i ∈ Finset.univ \ J, Real.log (1 / condTokenProb p₀
          (maskOnSet x₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
          (I₁.orderEmbOfFin rfl i) (x₀ (I₁.orderEmbOfFin rfl i)))) -
        (timeFreeMaskPMF (Finset.card_pos.mpr hI₁) J).toReal *
        (∑ i ∈ Finset.univ \ J, Real.log (1 / condTokenProb p₀
          (maskOnSet y₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
          (I₁.orderEmbOfFin rfl i) (y₀ (I₁.orderEmbOfFin rfl i)))) =
        (timeFreeMaskPMF (Finset.card_pos.mpr hI₁) J).toReal *
        ∑ i ∈ Finset.univ \ J,
          (Real.log (1 / condTokenProb p₀
            (maskOnSet x₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
            (I₁.orderEmbOfFin rfl i) (x₀ (I₁.orderEmbOfFin rfl i))) -
          Real.log (1 / condTokenProb p₀
            (maskOnSet y₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
            (I₁.orderEmbOfFin rfl i) (y₀ (I₁.orderEmbOfFin rfl i)))) := by
      rw [← mul_sub, Finset.sum_sub_distrib]
    rw [hsub_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpx_pos : 0 < condTokenProb p₀
        (maskOnSet x₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
        (I₁.orderEmbOfFin rfl i) (x₀ (I₁.orderEmbOfFin rfl i)) := by
      rw [← condTokenProb_condSubseqPMF_eq p₀ x₀ I₁ I₂ hctx J i]
      have hx₀_pmf : 0 < (condSubseqPMF p₀ x₀ I₁ I₂ hctx (restrictSubseq x₀ I₁)).toReal := by
        rwa [condSubseqPMF_eval_self]
      have hmatch_x : matchesUnmasked (maskOnSet (restrictSubseq x₀ I₁) J)
          (restrictSubseq x₀ I₁) :=
        (matchesUnmasked_maskOnSet _ _ _).mpr fun _ _ ↦ rfl
      rw [condTokenProb_def]
      refine div_pos ?_ ?_
      · exact lt_of_lt_of_le hx₀_pmf (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_x, rfl⟩))
      · exact lt_of_lt_of_le hx₀_pmf (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_x⟩))
    have hpy_pos : 0 < condTokenProb p₀
        (maskOnSet y₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
        (I₁.orderEmbOfFin rfl i) (y₀ (I₁.orderEmbOfFin rfl i)) := by
      rw [← condTokenProb_condSubseqPMF_eq p₀ y₀ I₁ I₂ hctx_y J i]
      have hy₀_pmf : 0 < (condSubseqPMF p₀ y₀ I₁ I₂ hctx_y (restrictSubseq y₀ I₁)).toReal := by
        rwa [condSubseqPMF_eval_self]
      have hmatch_y : matchesUnmasked (maskOnSet (restrictSubseq y₀ I₁) J)
          (restrictSubseq y₀ I₁) :=
        (matchesUnmasked_maskOnSet _ _ _).mpr fun _ _ ↦ rfl
      rw [condTokenProb_def]
      refine div_pos ?_ ?_
      · exact lt_of_lt_of_le hy₀_pmf (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_y, rfl⟩))
      · exact lt_of_lt_of_le hy₀_pmf (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_y⟩))
    rw [one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_div hpy_pos.ne' hpx_pos.ne']
    ring

end CoupledLikelihoodRatios

section ConcreteWitnesses

/-- Symmetric 2-state CTMC generator on `Fin 2` with unit flip rate `Q(y, x) = 1` for `y ≠ x` and
`Q(x, x) = -1`. -/
def twoStateFlipRate (_t : ℝ) (y x : Fin 2) : ℝ :=
  if y = x then -1 else 1

/-- Transition kernel `p_{t|0}(· | x₀)` of the symmetric 2-state flip CTMC: `PMF.pure x₀` for
`t ≤ 0`, and `((1 + exp(-2t))/2, (1 - exp(-2t))/2)` for `t > 0`. -/
noncomputable def twoStateFlipKernel (x₀ : Fin 2) (t : ℝ) : PMF (Fin 2) :=
  if ht : 0 < t then
    PMF.ofFintype (fun x : Fin 2 ↦
      ENNReal.ofReal (if x = x₀ then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2))
      (by
        have hexp_le : Real.exp (-2 * t) ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith
        have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
        have hnn : ∀ x : Fin 2,
            0 ≤ (if x = x₀ then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2) := by
          intro x; split_ifs <;> linarith
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), Fin.sum_univ_two]
        fin_cases x₀ <;> simp <;> ring_nf)
  else
    PMF.pure x₀

private lemma twoStateFlipKernel_toReal_nonneg_time (x₀ x : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    (twoStateFlipKernel x₀ t x).toReal =
      if x = x₀ then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2 := by
  unfold twoStateFlipKernel
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp only [lt_self_iff_false, ↓reduceDIte, PMF.pure_apply, mul_zero, Real.exp_zero]
    split_ifs <;> norm_num
  · simp only [htpos, ↓reduceDIte, PMF.ofFintype_apply]
    have hexp_le : Real.exp (-2 * t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    exact ENNReal.toReal_ofReal (by split_ifs <;> linarith)

/-- Non-uniform initial distribution on `Fin 2` putting weight `1/3` on `0` and `2/3` on `1`. -/
noncomputable def twoStatePriorPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun x : Fin 2 ↦ if x = 0 then ENNReal.ofReal (1 / 3) else ENNReal.ofReal (2 / 3))
    (by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, h10]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Concrete non-vacuity witness for the general CTMC I-MDSE theory: `twoStateFlipRate`,
`twoStateFlipKernel`, and `twoStatePriorPMF` jointly satisfy all hypotheses of
`nll_decomposition_iMDSE_infinite_Ioi` and `nll_decomposition_iMDSE_infinite` (and hence also
`pointwise_iMDSE`, `marginal_iMDSE`, and `nll_decomposition_iMDSE_finite`) with stationary limit
`PMF.uniformFintype (Fin 2)`. -/
theorem witness_twoStateCTMC_iMDSE :
    IsCTMCGenerator twoStateFlipRate ∧
    0 < (twoStatePriorPMF 0).toReal ∧
    (∀ x₀', twoStateFlipKernel x₀' 0 = PMF.pure x₀') ∧
    (∀ x₀' x : Fin 2,
      ContinuousWithinAt (fun t ↦ (twoStateFlipKernel x₀' t x).toReal) (Set.Ici 0) 0) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : Fin 2,
      0 < (twoStatePriorPMF x₀').toReal → 0 < (twoStateFlipKernel x₀' t x).toReal) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : Fin 2,
      HasDerivAt (fun τ ↦ (twoStateFlipKernel x₀' τ x).toReal)
        (∑ y : Fin 2, twoStateFlipRate t x y * (twoStateFlipKernel x₀' t y).toReal) t) ∧
    (∀ x₀' x : Fin 2, Tendsto (fun T ↦ (twoStateFlipKernel x₀' T x).toReal)
      atTop (𝓝 ((PMF.uniformFintype (Fin 2)) x).toReal)) ∧
    (- Real.log (twoStatePriorPMF 0).toReal =
      ∫ t in Set.Ioi (0 : ℝ),
        pointwiseMDSE twoStateFlipRate twoStatePriorPMF twoStateFlipKernel 0 t) := by
  have hQ : IsCTMCGenerator twoStateFlipRate := by
    rw [isCTMCGenerator_iff]
    refine ⟨fun t x y hxy ↦ ?_, fun t x ↦ ?_⟩
    · simp [twoStateFlipRate, hxy]
    · rw [Fin.sum_univ_two]
      fin_cases x <;> simp [twoStateFlipRate]
  have hp0 : 0 < (twoStatePriorPMF 0).toReal := by
    simp only [twoStatePriorPMF, PMF.ofFintype_apply, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h0 : ∀ x₀', twoStateFlipKernel x₀' 0 = PMF.pure x₀' := fun x₀' ↦ by
    simp [twoStateFlipKernel]
  let f : Fin 2 → Fin 2 → ℝ → ℝ := fun x₀' x τ ↦
    if x = x₀' then (1 + Real.exp (-2 * τ)) / 2 else (1 - Real.exp (-2 * τ)) / 2
  have hf_cont : ∀ x₀' x : Fin 2, Continuous (f x₀' x) := fun x₀' x ↦ by
    dsimp only [f]
    split_ifs
    · exact (continuous_const.add (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).div_const 2
    · exact (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).div_const 2
  have hcont0 : ∀ x₀' x : Fin 2,
      ContinuousWithinAt (fun t ↦ (twoStateFlipKernel x₀' t x).toReal) (Set.Ici 0) 0 := by
    intro x₀' x
    refine (hf_cont x₀' x).continuousAt.continuousWithinAt.congr
      (fun t ht ↦ twoStateFlipKernel_toReal_nonneg_time x₀' x ht)
      (twoStateFlipKernel_toReal_nonneg_time x₀' x le_rfl)
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : Fin 2,
      0 < (twoStatePriorPMF x₀').toReal → 0 < (twoStateFlipKernel x₀' t x).toReal := by
    intro t ht x₀' x _
    have ht0 : 0 < t := ht
    rw [twoStateFlipKernel_toReal_nonneg_time x₀' x ht0.le]
    have hexp_lt : Real.exp (-2 * t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    split_ifs <;> linarith
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : Fin 2,
      HasDerivAt (fun τ ↦ (twoStateFlipKernel x₀' τ x).toReal)
        (∑ y : Fin 2, twoStateFlipRate t x y * (twoStateFlipKernel x₀' t y).toReal) t := by
    intro t ht x₀' x
    have ht0 : 0 < t := ht
    have hev : (fun τ ↦ (twoStateFlipKernel x₀' τ x).toReal) =ᶠ[𝓝 t] f x₀' x := by
      filter_upwards [Ioi_mem_nhds ht0] with τ hτ
      exact twoStateFlipKernel_toReal_nonneg_time x₀' x (Set.mem_Ioi.mp hτ).le
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ)) (Real.exp (-2 * t) * (-2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2)).exp
    have hf_d : HasDerivAt (f x₀' x)
        (if x = x₀' then - Real.exp (-2 * t) else Real.exp (-2 * t)) t := by
      dsimp only [f]
      split_ifs
      · convert ((hasDerivAt_const t (1 : ℝ)).add hexp_d).div_const 2 using 1; ring
      · convert ((hasDerivAt_const t (1 : ℝ)).sub hexp_d).div_const 2 using 1; ring
    have hrhs : ∑ y : Fin 2, twoStateFlipRate t x y * (twoStateFlipKernel x₀' t y).toReal =
        if x = x₀' then - Real.exp (-2 * t) else Real.exp (-2 * t) := by
      rw [Fin.sum_univ_two, twoStateFlipKernel_toReal_nonneg_time x₀' 0 ht0.le,
        twoStateFlipKernel_toReal_nonneg_time x₀' 1 ht0.le]
      fin_cases x₀' <;> fin_cases x <;> simp [twoStateFlipRate] <;> ring
    rw [hrhs]
    exact hf_d.congr_of_eventuallyEq hev
  have hπ : ∀ x₀' x : Fin 2, Tendsto (fun T ↦ (twoStateFlipKernel x₀' T x).toReal)
      atTop (𝓝 ((PMF.uniformFintype (Fin 2)) x).toReal) := by
    intro x₀' x
    have hunif : ((PMF.uniformFintype (Fin 2)) x).toReal = 1 / 2 := by
      rw [PMF.uniformFintype_apply, Fintype.card_fin]
      norm_num
    rw [hunif]
    have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-2 * T)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)).congr
        fun T ↦ by simp
    have hf_lim : Tendsto (f x₀' x) atTop (𝓝 (1 / 2)) := by
      dsimp only [f]
      split_ifs
      · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp0).div_const (2 : ℝ)
      · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div_const (2 : ℝ)
    refine hf_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (twoStateFlipKernel_toReal_nonneg_time x₀' x hT).symm
  exact ⟨hQ, hp0, h0, hcont0, hpos, hderiv, hπ,
    nll_decomposition_iMDSE_infinite_Ioi hQ twoStatePriorPMF (PMF.uniformFintype (Fin 2))
      twoStateFlipKernel hp0 h0 hcont0 hpos hderiv hπ⟩

/-- Non-degenerate 2-token binary data distribution (`Fin 2 → Bool`) putting weight `1/2` on
`(false, true)`, `1/3` on `(true, true)`, and `1/6` on `(false, false)` — non-product and
strictly positive on three of four configurations, witnessing joint inhabitance of the absorbing
I-MDCE, time-free, conditional, and coupled-ratio theorem hypotheses. -/
noncomputable def binaryTwoTokenPMF : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun x ↦
    if x = ![false, true] then ENNReal.ofReal (1 / 2)
    else if x = ![true, true] then ENNReal.ofReal (1 / 3)
    else if x = ![false, false] then ENNReal.ofReal (1 / 6)
    else 0)
    (by
      have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![false, false], ![false, true], ![true, false], ![true, true]} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1
        · left; ext i; fin_cases i <;> assumption
        · right; left; ext i; fin_cases i <;> assumption
        · right; right; left; ext i; fin_cases i <;> assumption
        · right; right; right; ext i; fin_cases i <;> assumption
      have hne_ff_ft : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by
        intro h; exact Bool.false_ne_true (congrFun h 1)
      have hne_ff_tf : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by
        intro h; exact Bool.false_ne_true (congrFun h 0)
      have hne_ff_tt : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by
        intro h; exact Bool.false_ne_true (congrFun h 0)
      have hne_ft_tf : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by
        intro h; exact Bool.false_ne_true (congrFun h 0)
      have hne_ft_tt : (![false, true] : Fin 2 → Bool) ≠ ![true, true] := by
        intro h; exact Bool.false_ne_true (congrFun h 0)
      have hne_tf_tt : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by
        intro h; exact Bool.false_ne_true (congrFun h 1)
      rw [huniv, Finset.sum_insert (by simp [hne_ff_ft, hne_ff_tf, hne_ff_tt]),
        Finset.sum_insert (by simp [hne_ft_tf, hne_ft_tt]),
        Finset.sum_insert (by simp [hne_tf_tt]), Finset.sum_singleton]
      simp only [hne_ff_ft, hne_ff_tt, hne_tf_tt, hne_ft_tt.symm, hne_ff_tf.symm,
        hne_ft_tf.symm, ↓reduceIte, zero_add]
      rw [← add_assoc, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Non-vacuity witness showing the hypotheses of `nll_timeFree`, `nll_conditional`,
`nll_conditional_timeFree`, and `condLogLikelihoodRatio_timeFree` are jointly inhabited on the
non-product distribution `binaryTwoTokenPMF` (with prompt coordinate `{1}` fixed to `true` and
distinct completions `(false, true)` vs `(true, true)`). -/
theorem witness_binaryTwoToken_nonvacuous :
    0 < (binaryTwoTokenPMF ![false, true]).toReal ∧
    0 < (binaryTwoTokenPMF ![true, true]).toReal ∧
    Disjoint ({0} : Finset (Fin 2)) {1} ∧
    ({0} : Finset (Fin 2)).Nonempty ∧
    restrictSubseq (![true, true] : Fin 2 → Bool) {1} =
      restrictSubseq (![false, true] : Fin 2 → Bool) {1} ∧
    0 < (subseqMarginal binaryTwoTokenPMF {1}
      (restrictSubseq (![false, true] : Fin 2 → Bool) {1})).toReal ∧
    0 < condSubseqProb binaryTwoTokenPMF ![false, true] {0} {1} ∧
    0 < condSubseqProb binaryTwoTokenPMF ![true, true] {0} {1} := by
  have hx : 0 < (binaryTwoTokenPMF ![false, true]).toReal := by
    simp only [binaryTwoTokenPMF, PMF.ofFintype_apply, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hy : 0 < (binaryTwoTokenPMF ![true, true]).toReal := by
    have hne : (![true, true] : Fin 2 → Bool) ≠ ![false, true] := by
      intro h; exact Bool.false_ne_true (congrFun h 0).symm
    simp only [binaryTwoTokenPMF, PMF.ofFintype_apply, hne, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hagree : restrictSubseq (![true, true] : Fin 2 → Bool) {1} =
      restrictSubseq (![false, true] : Fin 2 → Bool) {1} := by
    rw [restrictSubseq_eq_iff]
    intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    rfl
  have hctx : 0 < (subseqMarginal binaryTwoTokenPMF {1}
      (restrictSubseq (![false, true] : Fin 2 → Bool) {1})).toReal := by
    rw [subseqMarginal_apply]
    refine lt_of_lt_of_le hx (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) ?_)
    simp
  have hx_cond : 0 < condSubseqProb binaryTwoTokenPMF ![false, true] {0} {1} := by
    rw [condSubseqProb_def, ← subseqMarginal_apply, ← subseqMarginal_apply]
    refine div_pos ?_ hctx
    rw [subseqMarginal_apply]
    refine lt_of_lt_of_le hx (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) ?_)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  have hy_cond : 0 < condSubseqProb binaryTwoTokenPMF ![true, true] {0} {1} := by
    rw [condSubseqProb_def, ← subseqMarginal_apply, ← subseqMarginal_apply]
    refine div_pos ?_ ?_
    · rw [subseqMarginal_apply]
      refine lt_of_lt_of_le hy (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) ?_)
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
    · rw [restrictSubseq_eq_iff] at hagree
      rw [subseqMarginal_apply]
      have heq : (∑ y₀ : Fin 2 → Bool with
          restrictSubseq y₀ {1} = restrictSubseq (![true, true] : Fin 2 → Bool) {1},
          (binaryTwoTokenPMF y₀).toReal) =
          (subseqMarginal binaryTwoTokenPMF {1}
            (restrictSubseq (![false, true] : Fin 2 → Bool) {1})).toReal := by
        rw [subseqMarginal_apply]
        congr 1
        ext y₀
        simp [restrictSubseq_eq_iff, hagree 1 (Finset.mem_singleton_self 1)]
      rwa [heq]
  exact ⟨hx, hy, by simp, ⟨0, Finset.mem_singleton_self 0⟩, hagree, hctx, hx_cond, hy_cond⟩

private lemma binaryTwoToken_subseqMarginal_zero_false :
    (subseqMarginal binaryTwoTokenPMF {0}
      (restrictSubseq (![false, false] : Fin 2 → Bool) {0})).toReal = 2 / 3 := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1
    · left; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> assumption
    · right; right; left; ext i; fin_cases i <;> assumption
    · right; right; right; ext i; fin_cases i <;> assumption
  have hne_ff_ft : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h; exact Bool.false_ne_true (congrFun h 1)
  have hne_ff_tt : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by
    intro h; exact Bool.false_ne_true (congrFun h 0)
  have hff : (binaryTwoTokenPMF ![false, false]).toReal = 1 / 6 := by
    simp only [binaryTwoTokenPMF, PMF.ofFintype_apply, hne_ff_ft, hne_ff_tt, ↓reduceIte]
    exact ENNReal.toReal_ofReal (by norm_num)
  have hft : (binaryTwoTokenPMF ![false, true]).toReal = 1 / 2 := by
    simp only [binaryTwoTokenPMF, PMF.ofFintype_apply, ↓reduceIte]
    exact ENNReal.toReal_ofReal (by norm_num)
  rw [subseqMarginal_apply]
  have hflt : (Finset.univ.filter fun x₀ : Fin 2 → Bool ↦
      restrictSubseq x₀ {0} = restrictSubseq (![false, false] : Fin 2 → Bool) {0}) =
      {![false, false], ![false, true]} := by
    ext x₀
    simp only [Finset.mem_filter, huniv, Finset.mem_insert, Finset.mem_singleton,
      restrictSubseq_eq_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; exact Bool.false_ne_true (h 0 rfl).symm
      · exfalso; exact Bool.false_ne_true (h 0 rfl).symm
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, fun i hi ↦ by subst hi; rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), fun i hi ↦ by subst hi; rfl⟩
  rw [hflt, Finset.sum_pair hne_ff_ft, hff, hft]
  norm_num

/-- `binaryTwoTokenPMF` is genuinely non-product: `p₀(false, false) = 1/6` differs from the product
of its marginals `p₀(x₀ 0 = false) * p₀(x₀ 1 = false) = (2/3) * (1/6) = 1/9`. -/
theorem binaryTwoTokenPMF_not_product :
    (binaryTwoTokenPMF ![false, false]).toReal ≠
      (subseqMarginal binaryTwoTokenPMF {0}
        (restrictSubseq (![false, false] : Fin 2 → Bool) {0})).toReal *
      (subseqMarginal binaryTwoTokenPMF {1}
        (restrictSubseq (![false, false] : Fin 2 → Bool) {1})).toReal := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1
    · left; ext i; fin_cases i <;> assumption
    · right; left; ext i; fin_cases i <;> assumption
    · right; right; left; ext i; fin_cases i <;> assumption
    · right; right; right; ext i; fin_cases i <;> assumption
  have hne_ff_ft : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h; exact Bool.false_ne_true (congrFun h 1)
  have hne_ff_tf : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by
    intro h; exact Bool.false_ne_true (congrFun h 0)
  have hne_ff_tt : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by
    intro h; exact Bool.false_ne_true (congrFun h 0)
  have hne_ft_tf : (![false, true] : Fin 2 → Bool) ≠ ![true, false] := by
    intro h; exact Bool.false_ne_true (congrFun h 0)
  have hne_tf_tt : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by
    intro h; exact Bool.false_ne_true (congrFun h 1)
  have hff : (binaryTwoTokenPMF ![false, false]).toReal = 1 / 6 := by
    simp only [binaryTwoTokenPMF, PMF.ofFintype_apply, hne_ff_ft, hne_ff_tt, ↓reduceIte]
    exact ENNReal.toReal_ofReal (by norm_num)
  have htf : (binaryTwoTokenPMF ![true, false]).toReal = 0 := by
    simp [binaryTwoTokenPMF, PMF.ofFintype_apply, hne_ft_tf.symm, hne_tf_tt, hne_ff_tf.symm]
  have hm1 : (subseqMarginal binaryTwoTokenPMF {1}
      (restrictSubseq (![false, false] : Fin 2 → Bool) {1})).toReal = 1 / 6 := by
    rw [subseqMarginal_apply]
    have hflt : (Finset.univ.filter fun x₀ : Fin 2 → Bool ↦
        restrictSubseq x₀ {1} = restrictSubseq (![false, false] : Fin 2 → Bool) {1}) =
        {![false, false], ![true, false]} := by
      ext x₀
      simp only [Finset.mem_filter, huniv, Finset.mem_insert, Finset.mem_singleton,
        restrictSubseq_eq_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · exact Or.inl rfl
        · exfalso; exact Bool.false_ne_true (h 1 rfl).symm
        · exact Or.inr rfl
        · exfalso; exact Bool.false_ne_true (h 1 rfl).symm
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, fun i hi ↦ by subst hi; rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), fun i hi ↦ by subst hi; rfl⟩
    rw [hflt, Finset.sum_pair hne_ff_tf, hff, htf]
    norm_num
  rw [hff, binaryTwoToken_subseqMarginal_zero_false, hm1]
  norm_num

/-- Genuine-carrier counterexample showing that replacing the instantaneous rate `σ(t)` with the
cumulative schedule `σ̄(t) = ∫₀^t σ(s) ds` falsifies the pointwise DSE–DCE proportionality under
`σ(t) = 1 + 2 * t`, `σ̄(t) = t + t ^ 2` at `t = 1` (`σ̄(1) = 2 ≠ 3 = σ(1)`) on
`binaryTwoTokenPMF`. -/
theorem counterexample_pointwiseEquivalence_sigmaBar :
    let σ : ℝ → ℝ := fun t ↦ 1 + 2 * t
    let σbar : ℝ → ℝ := fun t ↦ t + t ^ 2
    let lam : ℝ := 1 - Real.exp (-σbar 1)
    let x₀ : Fin 2 → Bool := ![false, true]
    let x : Fin 2 → Option Bool := maskOnSet x₀ {1}
    let c : (Fin 2 → Option Bool) → Fin 2 → Bool → ℝ := optimalCondPredictor binaryTwoTokenPMF
    (∀ t ≥ 0, 0 < σ t) ∧
    σbar 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt σbar (σ t) t) ∧
    matchesUnmasked x x₀ ∧
    (∀ i ∈ maskedSet x, ∀ a : Bool, 0 < c x i a) ∧
    (∀ i ∈ maskedSet x, ∑ a : Bool, c x i a = 1) ∧
    ∃ (h0 : 0 < lam) (h1 : lam < 1),
      pointwiseAbsorbingDSE σ lam h0.le h1.le x₀ x 1 (scoreFromPredictor lam c) ≠
        σbar 1 * ((1 - lam) / lam) * pointwiseDCE x₀ x c := by
  intro σ σbar lam x₀ x c
  have hw := witness_binaryTwoToken_nonvacuous
  have hmatch : matchesUnmasked x x₀ :=
    (matchesUnmasked_maskOnSet x₀ x₀ {1}).mpr fun _ _ ↦ rfl
  have hmask_x : maskedSet x = {0} := by
    ext i
    rw [maskedSet_maskOnSet]
    fin_cases i <;> simp
  have hx_den_pos : 0 < ∑ y₀ : Fin 2 → Bool with matchesUnmasked x y₀,
      (binaryTwoTokenPMF y₀).toReal :=
    lt_of_lt_of_le hw.1 (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch⟩))
  have hc_pos : ∀ i ∈ maskedSet x, ∀ a : Bool, 0 < c x i a := by
    intro i hi a
    rw [hmask_x, Finset.mem_singleton] at hi
    subst hi
    dsimp only [c]
    rw [optimalCondPredictor_def, condTokenProb_def]
    refine div_pos ?_ hx_den_pos
    cases a
    · exact lt_of_lt_of_le hw.1 (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch, rfl⟩))
    · have hmatch_tt : matchesUnmasked x ![true, true] := by
        rw [matchesUnmasked_maskOnSet]
        intro j hj
        rw [Finset.mem_singleton.mp hj]
        rfl
      exact lt_of_lt_of_le hw.2.1 (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_tt, rfl⟩))
  have hsum1 : ∀ i ∈ maskedSet x, ∑ a : Bool, c x i a = 1 := fun i _ ↦ by
    dsimp only [c]
    simp_rw [optimalCondPredictor_def]
    exact sum_condTokenProb_eq_one binaryTwoTokenPMF x i hx_den_pos
  refine ⟨fun t ht ↦ by linarith, by simp [σbar], ?_, hmatch, hc_pos, hsum1, ?_⟩
  · intro t
    have hd1 : HasDerivAt (fun τ : ℝ ↦ τ) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    convert hd1.add hd2 using 1
  · have h0 : 0 < lam := by
      have hpos : (0 : ℝ) < σbar 1 := by norm_num [σbar]
      simpa [lam, sub_pos, Real.exp_lt_one_iff, neg_lt_zero] using hpos
    have h1 : lam < 1 := by
      simp [lam, Real.exp_pos]
    refine ⟨h0, h1, fun heq ↦ ?_⟩
    have htrue := pointwiseDSE_eq_pointwiseDCE σ h0 h1 x₀ x 1 hmatch c hc_pos hsum1
    rw [htrue] at heq
    have hc0_lt_one : c x 0 false < 1 := by
      have h1_sum : c x 0 true + c x 0 false = 1 := by
        simpa [Fintype.sum_bool] using hsum1 0 (by simp [hmask_x])
      have htrue_pos : 0 < c x 0 true := hc_pos 0 (by simp [hmask_x]) true
      linarith
    have hc0_pos : 0 < c x 0 false := hc_pos 0 (by simp [hmask_x]) false
    have hdce_pos : 0 < pointwiseDCE x₀ x c := by
      rw [pointwiseDCE_def, hmask_x, Finset.sum_singleton]
      have hx00 : x₀ 0 = false := rfl
      rw [hx00]
      exact Real.log_pos ((one_lt_div hc0_pos).mpr hc0_lt_one)
    have hratio_pos : 0 < (1 - lam) / lam := div_pos (sub_pos.mpr h1) h0
    have hmul_ne : ((1 - lam) / lam) * pointwiseDCE x₀ x c ≠ 0 :=
      (mul_pos hratio_pos hdce_pos).ne'
    have hσ_eq : σ 1 = σbar 1 := by
      apply mul_right_cancel₀ hmul_ne
      linarith
    norm_num [σ, σbar] at hσ_eq

/-- Genuine-carrier counterexample showing that replacing the noisy-state mask indicator
`i ∈ maskedSet x` (`x^i_λ = [M]`) with the clean-state mask indicator
`i ∈ maskedSet (embedClean (restrictSubseq x₀ I))` (`x^i_0 = [M]`) collapses the restricted
subsequence integral to `0`, whereas `-log p₀(x₀^I) = -log(2/3) > 0` on `binaryTwoTokenPMF` at
`x₀ = ![false, true]` and nonempty `I = {0}`. -/
theorem counterexample_subseqLemma_cleanIndicator :
    let p₀ : PMF (Fin 2 → Bool) := binaryTwoTokenPMF
    let x₀ : Fin 2 → Bool := ![false, true]
    let I : Finset (Fin 2) := {0}
    I.Nonempty ∧
    0 < (subseqMarginal p₀ I (restrictSubseq x₀ I)).toReal ∧
    - Real.log (subseqMarginal p₀ I (restrictSubseq x₀ I)).toReal ≠
      ∫ lam in (0 : ℝ)..1,
        if h : 0 ≤ lam ∧ lam ≤ 1 then
          (1 / lam) * ∑ x : Fin I.card → Option Bool,
            (absorbingSeqKernel lam h.1 h.2 (restrictSubseq x₀ I) x).toReal *
              ∑ i ∈ maskedSet (embedClean (restrictSubseq x₀ I)),
                Real.log (1 / condTokenProb (subseqMarginal p₀ I) x i (restrictSubseq x₀ I i))
        else 0 := by
  intro p₀ x₀ I
  have heq_sub : restrictSubseq x₀ I = restrictSubseq (![false, false] : Fin 2 → Bool) {0} := by
    rw [restrictSubseq_eq_iff]
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    rfl
  have hm : (subseqMarginal p₀ I (restrictSubseq x₀ I)).toReal = 2 / 3 := by
    dsimp only [p₀, I]
    rw [heq_sub]
    exact binaryTwoToken_subseqMarginal_zero_false
  refine ⟨⟨0, Finset.mem_singleton_self 0⟩, by linarith, ?_⟩
  have hrhs0 : (∫ lam in (0 : ℝ)..1,
      if h : 0 ≤ lam ∧ lam ≤ 1 then
        (1 / lam) * ∑ x : Fin I.card → Option Bool,
          (absorbingSeqKernel lam h.1 h.2 (restrictSubseq x₀ I) x).toReal *
            ∑ i ∈ maskedSet (embedClean (restrictSubseq x₀ I)),
              Real.log (1 / condTokenProb (subseqMarginal p₀ I) x i (restrictSubseq x₀ I i))
      else 0) = 0 := by
    simp [maskedSet_embedClean]
  rw [hm, hrhs0]
  have hlog_neg : Real.log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

end ConcreteWitnesses

end Papers.arxiv_2510_24088
