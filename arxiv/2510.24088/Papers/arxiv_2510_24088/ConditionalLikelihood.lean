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

public import Papers.arxiv_2510_24088.TimeFreeLikelihood

import Mathlib.Data.Finset.Sort

/-!
# Conditional Likelihood Estimation via I-MDCE

This module formalizes Section 4.2 and Appendix C.5 of *Information-Theoretic Discrete Diffusion*
(`arXiv:2510.24088v1`):

* Conditioning a sequence distribution on an arbitrary discrete observation `Y = y`
  (`condGivenPMF`, `condTokenProbGiven`, `condTokenProb_condGivenPMF_eq`, and
  `nll_conditioned_arbitrary`), proving Lemma C.2 of Appendix C.5 in full generality.
* Subsequence restriction `restrictSubseq`, subsequence marginal `subseqMarginal`, conditional
  subsequence probability `condSubseqProb`, and conditional subsequence distribution
  `condSubseqPMF`.
* Restricted-subsequence I-MDCE decomposition (`nll_subseq_iMDCE`), conditioned subsequence I-MDCE
  decomposition (`nll_conditioned_iMDCE`), conditional likelihood (`nll_conditional`), and
  time-free conditional likelihood (`nll_conditional_timeFree`).

## Main declarations

* `Papers.arxiv_2510_24088.condGivenPMF`, `Papers.arxiv_2510_24088.condTokenProbGiven`,
  `Papers.arxiv_2510_24088.condTokenProb_condGivenPMF_eq`,
  `Papers.arxiv_2510_24088.nll_conditioned_arbitrary`
* `Papers.arxiv_2510_24088.restrictSubseq`, `Papers.arxiv_2510_24088.subseqMarginal`,
  `Papers.arxiv_2510_24088.condSubseqProb`, `Papers.arxiv_2510_24088.condSubseqPMF`
* `Papers.arxiv_2510_24088.nll_subseq_iMDCE`, `Papers.arxiv_2510_24088.nll_conditioned_iMDCE`,
  `Papers.arxiv_2510_24088.nll_conditional`, `Papers.arxiv_2510_24088.nll_conditional_timeFree`

## Source correspondence

* Section 4.2 (`theorem NLL conditional`, `corollary NLL conditional time-free`) and Appendix C.5
  (`proof theorem NLL conditional`) in `main.tex`.

## Formalization Notes

* See `README.md#formalization-notes` item 2 regarding the indicator subscript typo
  `1[x_0^i = [M]]` vs. `1[x_λ^i = [M]]` in Lemma C.1 of Appendix C.5 (`main.tex:1083`),
  repaired in `nll_subseq_iMDCE` and witnessed by `counterexample_subseqLemma_cleanIndicator` in
  `Papers/arxiv_2510_24088/LikelihoodRatio.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2510_24088

section ArbitraryConditioning

private lemma pmf_map_snd_toReal {α β : Type*} [Fintype α] [Finite β]
    (p : PMF (α × β)) (y : β) :
    (p.map Prod.snd y).toReal = ∑ x : α, (p (x, y)).toReal := by
  classical
  have : Fintype β := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hinner : ∀ x : α,
      (∑ y' : β, @ite ℝ≥0∞ (y = y') (Classical.propDecidable _) (p (x, y')) 0) = p (x, y) := by
    intro x
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'
      simp [hy'.symm]
    · simp
  simp_rw [hinner]
  exact ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top (x, y)

/-- Conditional clean-sequence distribution `q(x₀) = p(x₀ | Y = y)` derived from a joint discrete
distribution `pJoint : PMF ((Fin L → A) × Y)` at an observation `y : Y` of positive marginal
probability. -/
noncomputable def condGivenPMF {A Y : Type*} [Fintype A] [Finite Y] {L : ℕ}
    (pJoint : PMF ((Fin L → A) × Y)) (y : Y)
    (hy : 0 < (pJoint.map Prod.snd y).toReal) : PMF (Fin L → A) :=
  PMF.ofFintype (fun x₀ : Fin L → A ↦
    ENNReal.ofReal ((pJoint (x₀, y)).toReal / (pJoint.map Prod.snd y).toReal))
    (by
      have hnn : ∀ x₀ : Fin L → A,
          0 ≤ (pJoint (x₀, y)).toReal / (pJoint.map Prod.snd y).toReal := fun _ ↦
        div_nonneg ENNReal.toReal_nonneg hy.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x₀ _ ↦ hnn x₀), ← Finset.sum_div,
        ← pmf_map_snd_toReal pJoint y, div_self hy.ne', ENNReal.ofReal_one])

@[simp]
theorem condGivenPMF_apply {A Y : Type*} [Fintype A] [Finite Y] {L : ℕ}
    (pJoint : PMF ((Fin L → A) × Y)) (y : Y)
    (hy : 0 < (pJoint.map Prod.snd y).toReal) (x₀ : Fin L → A) :
    (condGivenPMF pJoint y hy x₀).toReal =
      (pJoint (x₀, y)).toReal / (pJoint.map Prod.snd y).toReal := by
  rw [condGivenPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hy.le)

/-- Single-token conditional probability `p(x̂^i = a | x^{UM}, Y = y)` given both the unmasked
tokens of `x` and the external discrete condition `Y = y`. -/
noncomputable def condTokenProbGiven {A Y : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (pJoint : PMF ((Fin L → A) × Y)) (y : Y)
    (x : Fin L → Option A) (i : Fin L) (a : A) : ℝ :=
  (∑ x₀ : Fin L → A with matchesUnmasked x x₀ ∧ x₀ i = a, (pJoint (x₀, y)).toReal) /
    (∑ x₀ : Fin L → A with matchesUnmasked x x₀, (pJoint (x₀, y)).toReal)

theorem condTokenProbGiven_def {A Y : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (pJoint : PMF ((Fin L → A) × Y)) (y : Y)
    (x : Fin L → Option A) (i : Fin L) (a : A) :
    condTokenProbGiven pJoint y x i a =
      (∑ x₀ : Fin L → A with matchesUnmasked x x₀ ∧ x₀ i = a, (pJoint (x₀, y)).toReal) /
        (∑ x₀ : Fin L → A with matchesUnmasked x x₀, (pJoint (x₀, y)).toReal) := by
  unfold condTokenProbGiven
  rfl

/-- Bayes cancellation `q(x̂^i = a | x^{UM}) = p(x̂^i = a | x^{UM}, Y = y)` for
`q = condGivenPMF pJoint y hy`. -/
theorem condTokenProb_condGivenPMF_eq {A Y : Type*} [Fintype A] [DecidableEq A] [Finite Y]
    {L : ℕ} (pJoint : PMF ((Fin L → A) × Y)) (y : Y)
    (hy : 0 < (pJoint.map Prod.snd y).toReal)
    (x : Fin L → Option A) (i : Fin L) (a : A) :
    condTokenProb (condGivenPMF pJoint y hy) x i a = condTokenProbGiven pJoint y x i a := by
  rw [condTokenProb_def, condTokenProbGiven_def]
  simp_rw [condGivenPMF_apply]
  rw [← Finset.sum_div, ← Finset.sum_div, div_div_div_cancel_right₀ hy.ne']

/-- **Arbitrary-Conditioning NLL Decomposition via I-MDCE**:
Under any discrete condition `Y = y` with `p(Y = y) > 0` and `p(x₀ | y) > 0`,
`-log p(x₀ | y) = ∫₀^1 (1/λ) 𝔼_{p_{λ|0}(x_λ | x₀)}
  [∑_{i : x_λ^i = [M]} log(1 / p(x₀^i | x_λ^{UM}, y))] dλ`. -/
theorem nll_conditioned_arbitrary {A Y : Type*} [Fintype A] [DecidableEq A] [Finite Y] {L : ℕ}
    (pJoint : PMF ((Fin L → A) × Y)) (y : Y)
    (hy : 0 < (pJoint.map Prod.snd y).toReal)
    (x₀ : Fin L → A) (hx₀ : 0 < (condGivenPMF pJoint y hy x₀).toReal) :
    - Real.log (condGivenPMF pJoint y hy x₀).toReal =
      ∫ lam in (0 : ℝ)..1,
        if h : 0 ≤ lam ∧ lam ≤ 1 then
          (1 / lam) * ∑ x : Fin L → Option A,
            (absorbingSeqKernel lam h.1 h.2 x₀ x).toReal *
              ∑ i ∈ maskedSet x, Real.log (1 / condTokenProbGiven pJoint y x i (x₀ i))
        else 0 := by
  rw [nll_decomposition_iMDCE_full (condGivenPMF pJoint y hy) x₀ hx₀]
  refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  split_ifs with h01
  · congr 1
    rw [pointwiseMDCE_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [pointwiseDCE_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [optimalCondPredictor_def, condTokenProb_condGivenPMF_eq]
  · rfl

end ArbitraryConditioning

section SubsequenceConditioning

/-- Subsequence restriction `x^{I}` of `x : Fin L → α` to `I : Finset (Fin L)`, indexed via the
canonical order embedding `I.orderEmbOfFin rfl : Fin I.card ↪o Fin L`. -/
def restrictSubseq {α : Type*} {L : ℕ} (x : Fin L → α) (I : Finset (Fin L)) :
    Fin I.card → α :=
  fun k ↦ x (I.orderEmbOfFin rfl k)

/-- Marginal distribution `p₀^{I}` on subsequences indexed by `I : Finset (Fin L)`. -/
noncomputable def subseqMarginal {A : Type*} {L : ℕ}
    (p₀ : PMF (Fin L → A)) (I : Finset (Fin L)) : PMF (Fin I.card → A) :=
  p₀.map (fun x ↦ restrictSubseq x I)

@[simp]
theorem subseqMarginal_apply {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (I : Finset (Fin L)) (z : Fin I.card → A) :
    (subseqMarginal p₀ I z).toReal =
      ∑ x₀ : Fin L → A with restrictSubseq x₀ I = z, (p₀ x₀).toReal := by
  rw [subseqMarginal, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x₀ _ ↦ by split_ifs <;> simp [p₀.apply_ne_top]]
  have hterm : ∀ x₀ : Fin L → A,
      (@ite ℝ≥0∞ (z = restrictSubseq x₀ I) (Classical.propDecidable _) (p₀ x₀) 0).toReal =
      if restrictSubseq x₀ I = z then (p₀ x₀).toReal else 0 := by
    intro x₀
    by_cases hx : restrictSubseq x₀ I = z
    · simp [hx]
    · have hne : z ≠ restrictSubseq x₀ I := Ne.symm hx
      simp [hx, hne]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Two sequences have equal `restrictSubseq` on `I` iff they agree at every coordinate `i ∈ I`. -/
lemma restrictSubseq_eq_iff {α : Type*} {L : ℕ} (x y : Fin L → α) (I : Finset (Fin L)) :
    restrictSubseq x I = restrictSubseq y I ↔ ∀ i ∈ I, x i = y i := by
  constructor
  · intro h i hi
    have hmem : i ∈ Set.range (I.orderEmbOfFin rfl) := by
      simp [Finset.range_orderEmbOfFin, hi]
    rcases hmem with ⟨k, hk⟩
    have hv := congrFun h k
    simpa [restrictSubseq, hk] using hv
  · intro h
    ext k
    exact h (I.orderEmbOfFin rfl k) (Finset.orderEmbOfFin_mem I rfl k)

/-- `matchesUnmasked (maskOnSet x₀ I) y₀` holds iff `y₀` and `x₀` agree on `I`. -/
lemma matchesUnmasked_maskOnSet_iff_restrict {A : Type*} {L : ℕ}
    (x₀ y₀ : Fin L → A) (I : Finset (Fin L)) :
    matchesUnmasked (maskOnSet x₀ I) y₀ ↔ restrictSubseq y₀ I = restrictSubseq x₀ I := by
  rw [matchesUnmasked_maskOnSet, restrictSubseq_eq_iff]

/-- Conditional probability `p₀(x₀^{I₁} | x₀^{I₂})` of target subsequence `I₁` given context
subsequence `I₂`. -/
noncomputable def condSubseqProb {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L)) : ℝ :=
  (∑ y₀ : Fin L → A with restrictSubseq y₀ (I₁ ∪ I₂) = restrictSubseq x₀ (I₁ ∪ I₂),
    (p₀ y₀).toReal) /
  (∑ y₀ : Fin L → A with restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂, (p₀ y₀).toReal)

theorem condSubseqProb_def {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L)) :
    condSubseqProb p₀ x₀ I₁ I₂ =
      (∑ y₀ : Fin L → A with restrictSubseq y₀ (I₁ ∪ I₂) = restrictSubseq x₀ (I₁ ∪ I₂),
        (p₀ y₀).toReal) /
      (∑ y₀ : Fin L → A with restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂, (p₀ y₀).toReal) := by
  unfold condSubseqProb
  rfl

/-- Conditional clean-data distribution `q(·) = p₀(· | x₀^{I₂})` over target coordinates
`Fin I₁.card` conditioned on the fixed context values `x₀^{I₂}`. -/
noncomputable def condSubseqPMF {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L))
    (hctx : 0 < (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal) :
    PMF (Fin I₁.card → A) :=
  PMF.ofFintype (fun z : Fin I₁.card → A ↦
    ENNReal.ofReal (
      (∑ y₀ : Fin L → A with
        restrictSubseq y₀ I₁ = z ∧ restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂, (p₀ y₀).toReal) /
      (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal))
    (by
      have hnum_nonneg : ∀ z : Fin I₁.card → A,
          0 ≤ (∑ y₀ : Fin L → A with
            restrictSubseq y₀ I₁ = z ∧ restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂,
              (p₀ y₀).toReal) /
            (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal := fun z ↦
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hctx.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnum_nonneg z), ← Finset.sum_div]
      have hfib : (∑ z : Fin I₁.card → A,
          ∑ y₀ : Fin L → A with
            restrictSubseq y₀ I₁ = z ∧ restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂,
              (p₀ y₀).toReal) =
          (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal := by
        rw [subseqMarginal_apply]
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun y₀ : Fin L → A ↦
            restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂)
          (t := Finset.univ) (f := fun y₀ ↦ (p₀ y₀).toReal)
          (g := fun y₀ : Fin L → A ↦ restrictSubseq y₀ I₁) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        congr 1
        ext y₀
        simp [and_comm]
      rw [hfib, div_self hctx.ne', ENNReal.ofReal_one])

@[simp]
theorem condSubseqPMF_apply {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L))
    (hctx : 0 < (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal)
    (z : Fin I₁.card → A) :
    (condSubseqPMF p₀ x₀ I₁ I₂ hctx z).toReal =
      (∑ y₀ : Fin L → A with
        restrictSubseq y₀ I₁ = z ∧ restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂, (p₀ y₀).toReal) /
      (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal := by
  rw [condSubseqPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hctx.le)

/-- Evaluating `condSubseqPMF` at `restrictSubseq x₀ I₁` yields `condSubseqProb p₀ x₀ I₁ I₂`. -/
lemma condSubseqPMF_eval_self {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L))
    (hctx : 0 < (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal) :
    (condSubseqPMF p₀ x₀ I₁ I₂ hctx (restrictSubseq x₀ I₁)).toReal =
      condSubseqProb p₀ x₀ I₁ I₂ := by
  rw [condSubseqPMF_apply, condSubseqProb, subseqMarginal_apply]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext y₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictSubseq_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact h1 i hi1
    · exact h2 i hi2
  · intro hun
    exact ⟨fun i hi ↦ hun i (Finset.mem_union_left I₂ hi),
      fun i hi ↦ hun i (Finset.mem_union_right I₁ hi)⟩

/-- **Restricted-Subsequence NLL Decomposition**:
Applying masked diffusion on a target subset `I₁ ⊆ Finset.univ`,
`-log p₀(x₀^{I₁}) = ∫₀^1 (1/λ) mdce^{I₁}(x₀^{I₁}, λ) dλ`
(where `mdce^{I₁}` sums over masked positions `i ∈ maskedSet x` of the noisy subsequence `x`). -/
theorem nll_subseq_iMDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ : Finset (Fin L))
    (hx₁ : 0 < (subseqMarginal p₀ I₁ (restrictSubseq x₀ I₁)).toReal) :
    - Real.log (subseqMarginal p₀ I₁ (restrictSubseq x₀ I₁)).toReal =
      ∫ lam in (0 : ℝ)..1,
        if h : 0 ≤ lam ∧ lam ≤ 1 then
          (1 / lam) * pointwiseMDCE (subseqMarginal p₀ I₁) lam h.1 h.2 (restrictSubseq x₀ I₁)
        else 0 :=
  nll_decomposition_iMDCE_full (subseqMarginal p₀ I₁) (restrictSubseq x₀ I₁) hx₁

/-- **Conditioned Subsequence NLL Decomposition**:
For the auxiliary conditioning distribution `q(·) = condSubseqPMF p₀ x₀ I₁ I₂ hctx`,
`-log q(z) = ∫₀^1 (1/λ) mdce_q(z, λ) dλ`. -/
theorem nll_conditioned_iMDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L))
    (hctx : 0 < (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal)
    (hx₀ : 0 < (condSubseqPMF p₀ x₀ I₁ I₂ hctx (restrictSubseq x₀ I₁)).toReal) :
    - Real.log (condSubseqPMF p₀ x₀ I₁ I₂ hctx (restrictSubseq x₀ I₁)).toReal =
      ∫ lam in (0 : ℝ)..1,
        if h : 0 ≤ lam ∧ lam ≤ 1 then
          (1 / lam) *
            pointwiseMDCE (condSubseqPMF p₀ x₀ I₁ I₂ hctx) lam h.1 h.2 (restrictSubseq x₀ I₁)
        else 0 :=
  nll_decomposition_iMDCE_full (condSubseqPMF p₀ x₀ I₁ I₂ hctx) (restrictSubseq x₀ I₁) hx₀

/-- Bayes cancellation identity matching single-token conditional probabilities of `condSubseqPMF`
on `I₁` with joint conditioning on `(x_λ^{I₁})^{UM} ∪ I₂` under `p₀`. -/
lemma condTokenProb_condSubseqPMF_eq {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L))
    (hctx : 0 < (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal)
    (J : Finset (Fin I₁.card)) (k : Fin I₁.card) :
    let J' : Finset (Fin L) := J.image (fun m ↦ I₁.orderEmbOfFin rfl m)
    condTokenProb (condSubseqPMF p₀ x₀ I₁ I₂ hctx) (maskOnSet (restrictSubseq x₀ I₁) J) k
      (restrictSubseq x₀ I₁ k) =
      condTokenProb p₀ (maskOnSet x₀ (J' ∪ I₂)) (I₁.orderEmbOfFin rfl k)
        (x₀ (I₁.orderEmbOfFin rfl k)) := by
  intro J'
  rw [condTokenProb_def, condTokenProb_def]
  have hmatch_iff : ∀ y₀ : Fin L → A,
      matchesUnmasked (maskOnSet x₀ (J' ∪ I₂)) y₀ ↔
        matchesUnmasked (maskOnSet (restrictSubseq x₀ I₁) J) (restrictSubseq y₀ I₁) ∧
        restrictSubseq y₀ I₂ = restrictSubseq x₀ I₂ := by
    intro y₀
    rw [matchesUnmasked_maskOnSet, matchesUnmasked_maskOnSet, restrictSubseq_eq_iff]
    constructor
    · intro h
      refine ⟨fun m hm ↦ ?_, fun i hi ↦ h i (Finset.mem_union_right J' hi)⟩
      exact h (I₁.orderEmbOfFin rfl m)
        (Finset.mem_union_left I₂ (Finset.mem_image_of_mem _ hm))
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_union.mp hi with hiJ | hiI₂
      · rcases Finset.mem_image.mp hiJ with ⟨m, hmJ, rfl⟩
        exact h1 m hmJ
      · exact h2 i hiI₂
  have hsum_num : (∑ z : Fin I₁.card → A with
        matchesUnmasked (maskOnSet (restrictSubseq x₀ I₁) J) z ∧ z k = restrictSubseq x₀ I₁ k,
        (condSubseqPMF p₀ x₀ I₁ I₂ hctx z).toReal) =
      (∑ y₀ : Fin L → A with
        matchesUnmasked (maskOnSet x₀ (J' ∪ I₂)) y₀ ∧
          y₀ (I₁.orderEmbOfFin rfl k) = x₀ (I₁.orderEmbOfFin rfl k),
        (p₀ y₀).toReal) / (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal := by
    simp_rw [condSubseqPMF_apply]
    rw [← Finset.sum_div]
    congr 1
    let S := Finset.univ.filter fun y₀ : Fin L → A ↦
      matchesUnmasked (maskOnSet x₀ (J' ∪ I₂)) y₀ ∧
        y₀ (I₁.orderEmbOfFin rfl k) = x₀ (I₁.orderEmbOfFin rfl k)
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ.filter
        fun z : Fin I₁.card → A ↦
          matchesUnmasked (maskOnSet (restrictSubseq x₀ I₁) J) z ∧ z k = restrictSubseq x₀ I₁ k)
      (f := fun y₀ ↦ (p₀ y₀).toReal) (g := fun y₀ ↦ restrictSubseq y₀ I₁)]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hz ⊢
      constructor
      · rintro ⟨h1, h2⟩
        have hz1 : matchesUnmasked (maskOnSet (restrictSubseq x₀ I₁) J)
            (restrictSubseq y₀ I₁) := by
          rw [h1]; exact hz.1
        have hyk : y₀ (I₁.orderEmbOfFin rfl k) = x₀ (I₁.orderEmbOfFin rfl k) := by
          have hk := congrFun h1 k
          simpa [restrictSubseq] using hk.trans hz.2
        exact ⟨⟨(hmatch_iff y₀).mpr ⟨hz1, h2⟩, hyk⟩, h1⟩
      · rintro ⟨⟨hm, _⟩, h1⟩
        exact ⟨h1, ((hmatch_iff y₀).mp hm).2⟩
    · intro y₀ hy₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy₀ ⊢
      exact ⟨((hmatch_iff y₀).mp hy₀.1).1, hy₀.2⟩
  have hsum_den : (∑ z : Fin I₁.card → A with
        matchesUnmasked (maskOnSet (restrictSubseq x₀ I₁) J) z,
        (condSubseqPMF p₀ x₀ I₁ I₂ hctx z).toReal) =
      (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ (J' ∪ I₂)) y₀,
        (p₀ y₀).toReal) / (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal := by
    simp_rw [condSubseqPMF_apply]
    rw [← Finset.sum_div]
    congr 1
    let S := Finset.univ.filter fun y₀ : Fin L → A ↦
      matchesUnmasked (maskOnSet x₀ (J' ∪ I₂)) y₀
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ.filter
        fun z : Fin I₁.card → A ↦
          matchesUnmasked (maskOnSet (restrictSubseq x₀ I₁) J) z)
      (f := fun y₀ ↦ (p₀ y₀).toReal) (g := fun y₀ ↦ restrictSubseq y₀ I₁)]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hz ⊢
      constructor
      · rintro ⟨h1, h2⟩
        have hz1 : matchesUnmasked (maskOnSet (restrictSubseq x₀ I₁) J)
            (restrictSubseq y₀ I₁) := by
          rw [h1]; exact hz
        exact ⟨(hmatch_iff y₀).mpr ⟨hz1, h2⟩, h1⟩
      · rintro ⟨hm, h1⟩
        exact ⟨h1, ((hmatch_iff y₀).mp hm).2⟩
    · intro y₀ hy₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy₀ ⊢
      exact ((hmatch_iff y₀).mp hy₀).1
  rw [hsum_num, hsum_den, div_div_div_cancel_right₀ hctx.ne']

/-- **Conditional Likelihood via I-MDCE**:
For index sets `I₁, I₂ ⊆ Finset.univ` (extending the disjoint-index setting to arbitrary `I₁, I₂`),
`-log p₀(x₀^{I₁} | x₀^{I₂}) =
  ∫₀^1 (1/λ) 𝔼_{p_{λ|0}(x_λ^{I₁} | x₀^{I₁})}
    [∑_{i ∈ I₁} 1[x_λ^i = [M]] log(1 / p₀(x₀^i | (x_λ^{I₁})^{UM}, x₀^{I₂}))] dλ`. -/
theorem nll_conditional {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L))
    (hctx : 0 < (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal)
    (hx₀ : 0 < condSubseqProb p₀ x₀ I₁ I₂) :
    - Real.log (condSubseqProb p₀ x₀ I₁ I₂) =
      ∫ lam in (0 : ℝ)..1,
        if h : 0 ≤ lam ∧ lam ≤ 1 then
          (1 / lam) * ∑ x : Fin I₁.card → Option A,
            (absorbingSeqKernel lam h.1 h.2 (restrictSubseq x₀ I₁) x).toReal *
              ∑ i ∈ maskedSet x,
                Real.log (1 / condTokenProb p₀
                  (maskOnSet x₀ ((unmaskedSet x).image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪
                    I₂))
                  (I₁.orderEmbOfFin rfl i) (x₀ (I₁.orderEmbOfFin rfl i)))
        else 0 := by
  have hx₀' : 0 < (condSubseqPMF p₀ x₀ I₁ I₂ hctx (restrictSubseq x₀ I₁)).toReal := by
    rwa [condSubseqPMF_eval_self]
  have hcond := nll_conditioned_iMDCE p₀ x₀ I₁ I₂ hctx hx₀'
  rw [condSubseqPMF_eval_self] at hcond
  rw [hcond]
  refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  split_ifs with h01
  · congr 1
    rw [pointwiseMDCE_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hmatch : matchesUnmasked x (restrictSubseq x₀ I₁)
    · congr 1
      rw [pointwiseDCE_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hx_eq : x = maskOnSet (restrictSubseq x₀ I₁) (unmaskedSet x) := by
        ext m
        rcases (matchesUnmasked_iff x (restrictSubseq x₀ I₁)).mp hmatch m with hnone | hsome
        · have hm : m ∉ unmaskedSet x := by simp [hnone]
          simp [hm, hnone]
        · have hm : m ∈ unmaskedSet x := by simp [hsome]
          rw [maskOnSet_apply, ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), hsome]
      rw [optimalCondPredictor_def]
      conv_lhs => rw [hx_eq]
      exact congrArg (fun p ↦ Real.log (1 / p))
        (condTokenProb_condSubseqPMF_eq p₀ x₀ I₁ I₂ hctx (unmaskedSet x) k)
    · rw [absorbingSeqKernel_eq_zero_of_not_matches h01.1 h01.2 hmatch, zero_mul, zero_mul]
  · rfl

/-- **Time-Free Conditional Likelihood via I-MDCE**:
For `I₁, I₂ ⊆ Finset.univ` with `I₁.Nonempty` (including all disjoint pairs `(I₁, I₂)`),
`-log p₀(x₀^{I₁} | x₀^{I₂}) =
  H_{|I₁|} * 𝔼_{p(J)} [∑_{i ∈ I₁ \ J} log (1 / p₀(x₀^i | x₀^{J ∪ I₂}))]`. -/
theorem nll_conditional_timeFree {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (I₁ I₂ : Finset (Fin L))
    (hI₁ : I₁.Nonempty)
    (hctx : 0 < (subseqMarginal p₀ I₂ (restrictSubseq x₀ I₂)).toReal)
    (hx₀ : 0 < condSubseqProb p₀ x₀ I₁ I₂) :
    - Real.log (condSubseqProb p₀ x₀ I₁ I₂) =
      (harmonic I₁.card : ℝ) * ∑ J : Finset (Fin I₁.card),
        (timeFreeMaskPMF (Finset.card_pos.mpr hI₁) J).toReal *
          ∑ i ∈ Finset.univ \ J,
            Real.log (1 / condTokenProb p₀
              (maskOnSet x₀ (J.image (fun m ↦ I₁.orderEmbOfFin rfl m) ∪ I₂))
              (I₁.orderEmbOfFin rfl i) (x₀ (I₁.orderEmbOfFin rfl i))) := by
  have hx₀' : 0 < (condSubseqPMF p₀ x₀ I₁ I₂ hctx (restrictSubseq x₀ I₁)).toReal := by
    rwa [condSubseqPMF_eval_self]
  have htf := nll_timeFree (Finset.card_pos.mpr hI₁) (condSubseqPMF p₀ x₀ I₁ I₂ hctx)
    (restrictSubseq x₀ I₁) hx₀'
  rw [condSubseqPMF_eval_self] at htf
  rw [htf]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [condTokenProb_condSubseqPMF_eq p₀ x₀ I₁ I₂ hctx J k]

end SubsequenceConditioning

end Papers.arxiv_2510_24088
