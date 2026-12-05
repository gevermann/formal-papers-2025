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

public import Papers.arxiv_2510_24088.MaskedEquivalence

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Information-Minimum Denoising Cross-Entropy (I-MDCE) for Masked Diffusion

This module formalizes DCE optimality, the pointwise and marginal minimum denoising cross-entropy
(MDCE) objectives, the pointwise and marginal I-MDCE derivative identities, and the finite-horizon
and full-noise NLL decompositions via I-MDCE (Section 3.2: Theorems `theorem DCE optimum`,
Corollaries `corollary I-MDCE` and `corollary NLL DCE` of *Information-Theoretic Discrete
Diffusion*, `arXiv:2510.24088v1`).

## Main declarations

* `Papers.arxiv_2510_24088.optimalCondPredictor`,
  `Papers.arxiv_2510_24088.pointwiseMDCE`, `Papers.arxiv_2510_24088.marginalMDCE`:
  optimal conditional predictor `c^⋆(x)_{i, a} = p₀(x̂^i = a | x^{UM})` and MDCE losses.
* `Papers.arxiv_2510_24088.expectedDCE_optimalCondPredictor_le`,
  `Papers.arxiv_2510_24088.expectedDCE_eq_marginalMDCE_iff`: DCE optimality and exact `argmin`
  uniqueness characterization.
* `Papers.arxiv_2510_24088.pointwise_iMDCE`, `Papers.arxiv_2510_24088.marginal_iMDCE`:
  pointwise and marginal I-MDCE relations.
* `Papers.arxiv_2510_24088.pointwiseMDCE_div_eq_poly`,
  `Papers.arxiv_2510_24088.intervalIntegrable_pointwiseMDCE_div`: polynomial decomposition and
  interval integrability of `(1 / λ) mdce(x₀, λ)`.
* `Papers.arxiv_2510_24088.nll_decomposition_iMDCE_finite`,
  `Papers.arxiv_2510_24088.nll_decomposition_iMDCE_full`: finite-horizon and full-noise NLL
  decompositions.

## Source correspondence

* Section 3.2 (`subsec:I-MDCE`), Theorem `theorem DCE optimum`, Corollaries `corollary I-MDCE` and
  `corollary NLL DCE` in `main.tex`.

## Formalization Notes

* None in this module; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2510_24088

section OptimalityAndIMDCE

/-- Optimal conditional token predictor `c^⋆(x)_{i, a} = p₀(x̂^i = a | x^{UM})`. -/
noncomputable def optimalCondPredictor {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x : Fin L → Option A) (i : Fin L) (a : A) : ℝ :=
  condTokenProb p₀ x i a

theorem optimalCondPredictor_def {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x : Fin L → Option A) (i : Fin L) (a : A) :
    optimalCondPredictor p₀ x i a = condTokenProb p₀ x i a := by
  unfold optimalCondPredictor
  rfl

/-- Pointwise minimum denoising cross-entropy `mdce(x₀, λ)`. -/
noncomputable def pointwiseMDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x₀ : Fin L → A) : ℝ :=
  ∑ x : Fin L → Option A,
    (absorbingSeqKernel lam h0 h1 x₀ x).toReal * pointwiseDCE x₀ x (optimalCondPredictor p₀)

theorem pointwiseMDCE_def {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x₀ : Fin L → A) :
    pointwiseMDCE p₀ lam h0 h1 x₀ =
      ∑ x : Fin L → Option A,
        (absorbingSeqKernel lam h0 h1 x₀ x).toReal *
          pointwiseDCE x₀ x (optimalCondPredictor p₀) := by
  unfold pointwiseMDCE
  rfl

/-- Marginal minimum denoising cross-entropy `mdce(λ)`. -/
noncomputable def marginalMDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : ℝ :=
  ∑ x₀ : Fin L → A, (p₀ x₀).toReal * pointwiseMDCE p₀ lam h0 h1 x₀

private lemma expectedDCE_eq_sum_maskedMarg {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (pred : (Fin L → Option A) → Fin L → A → ℝ) :
    ∑ x₀ : Fin L → A, (p₀ x₀).toReal *
      ∑ x : Fin L → Option A,
        (absorbingSeqKernel lam h0 h1 x₀ x).toReal * pointwiseDCE x₀ x pred =
    ∑ x : Fin L → Option A,
      (maskedMarg p₀ lam h0 h1 x).toReal *
        ∑ i ∈ maskedSet x, ∑ a : A, condTokenProb p₀ x i a * Real.log (1 / pred x i a) := by
  have houter : (∑ x₀ : Fin L → A, (p₀ x₀).toReal *
      ∑ x : Fin L → Option A,
        (absorbingSeqKernel lam h0 h1 x₀ x).toReal * pointwiseDCE x₀ x pred) =
      ∑ x : Fin L → Option A, ∑ i ∈ maskedSet x, ∑ x₀ : Fin L → A,
        if matchesUnmasked x x₀ then
          (p₀ x₀).toReal * (lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card) *
            Real.log (1 / pred x i (x₀ i))
        else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpoint : ∀ x₀ : Fin L → A,
        (p₀ x₀).toReal *
          ((absorbingSeqKernel lam h0 h1 x₀ x).toReal * pointwiseDCE x₀ x pred) =
        ∑ i ∈ maskedSet x,
          if matchesUnmasked x x₀ then
            (p₀ x₀).toReal * (lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card) *
              Real.log (1 / pred x i (x₀ i))
          else 0 := by
      intro x₀
      rw [pointwiseDCE_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [absorbingSeqKernel_apply, absorbingSeqProb_def]
      split_ifs <;> simp [mul_assoc]
    simp_rw [hpoint]
    rw [Finset.sum_comm]
  rw [houter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx_pos : (∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal) = 0
  · have hpm0 : (maskedMarg p₀ lam h0 h1 x).toReal = 0 := by
      rw [maskedMarg_apply, hx_pos, mul_zero]
    rw [hpm0, zero_mul]
    refine Finset.sum_eq_zero fun x₀ _ ↦ ?_
    split_ifs with hm
    · have hx₀0 : (p₀ x₀).toReal = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) |>.mp
          hx_pos x₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      simp [hx₀0]
    · rfl
  · have hpart : (∑ x₀ : Fin L → A,
        if matchesUnmasked x x₀ then
          (p₀ x₀).toReal * (lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card) *
            Real.log (1 / pred x i (x₀ i))
        else 0) =
        ∑ a : A, ∑ x₀ ∈ Finset.univ.filter (fun x₀ ↦ matchesUnmasked x x₀ ∧ x₀ i = a),
          (p₀ x₀).toReal * (lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card) *
            Real.log (1 / pred x i a) := by
      have hfib : (∑ x₀ : Fin L → A,
          if matchesUnmasked x x₀ then
            (p₀ x₀).toReal * (lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card) *
              Real.log (1 / pred x i (x₀ i))
          else 0) =
          ∑ x₀ ∈ Finset.univ.filter (matchesUnmasked x),
            (p₀ x₀).toReal * (lam ^ (maskedSet x).card * (1 - lam) ^ (unmaskedSet x).card) *
              Real.log (1 / pred x i (x₀ i)) := by
        simp [Finset.sum_ite, Finset.sum_const_zero]
      rw [hfib, ← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (matchesUnmasked x)) (t := Finset.univ)
        (g := fun x₀ : Fin L → A ↦ x₀ i) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hflt : (Finset.univ.filter (matchesUnmasked x)).filter (fun x₀ ↦ x₀ i = a) =
          Finset.univ.filter (fun x₀ ↦ matchesUnmasked x x₀ ∧ x₀ i = a) := by
        ext x₀; simp [and_comm]
      rw [hflt]
      refine Finset.sum_congr rfl fun x₀ hx₀ ↦ ?_
      rw [(Finset.mem_filter.mp hx₀).2.2]
    rw [hpart, maskedMarg_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, condTokenProb_def]
    field_simp [hx_pos]

private lemma expectedDCE_sub_marginalMDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {c : (Fin L → Option A) → Fin L → A → ℝ}
    (hsum1 : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∑ a : A, c x i a = 1) :
    (∑ x₀ : Fin L → A, (p₀ x₀).toReal *
      ∑ x : Fin L → Option A,
        (absorbingSeqKernel lam h0 h1 x₀ x).toReal * pointwiseDCE x₀ x c) -
      marginalMDCE p₀ lam h0 h1 =
    ∑ x : Fin L → Option A, (maskedMarg p₀ lam h0 h1 x).toReal *
      ∑ i ∈ maskedSet x, ∑ a : A,
        (c x i a - condTokenProb p₀ x i a * Real.log (c x i a) +
          klPotential (condTokenProb p₀ x i a)) := by
  unfold marginalMDCE pointwiseMDCE
  rw [expectedDCE_eq_sum_maskedMarg p₀ h0 h1 c,
    expectedDCE_eq_sum_maskedMarg p₀ h0 h1 (optimalCondPredictor p₀),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hmx : (maskedMarg p₀ lam h0 h1 x).toReal = 0
  · simp [hmx]
  · have hmx_pos : 0 < (maskedMarg p₀ lam h0 h1 x).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hmx)
    have hx_pos : 0 < ∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal := by
      by_contra hnp
      have hz : ∑ x₀ : Fin L → A with matchesUnmasked x x₀, (p₀ x₀).toReal = 0 :=
        le_antisymm (not_lt.mp hnp) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      rw [maskedMarg_apply, hz, mul_zero] at hmx_pos
      exact lt_irrefl 0 hmx_pos
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpt : ∀ a : A,
        c x i a - condTokenProb p₀ x i a * Real.log (c x i a) +
          klPotential (condTokenProb p₀ x i a) =
        (c x i a - condTokenProb p₀ x i a) +
          (condTokenProb p₀ x i a * Real.log (1 / c x i a) -
            condTokenProb p₀ x i a * Real.log (1 / optimalCondPredictor p₀ x i a)) := by
      intro a
      rw [klPotential_def, optimalCondPredictor_def, one_div, one_div, Real.log_inv, Real.log_inv]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1 x i hi,
      sum_condTokenProb_eq_one p₀ x i hx_pos, sub_self, zero_add]

/-- **DCE Optimality**:
for any `λ ∈ [0, 1]`, the data-induced conditional predictor `c^⋆ = optimalCondPredictor p₀`
minimizes the expected DCE loss `𝔼_{p(x₀, x_λ)}[ℓ_DCE(x₀, x_λ, c)]` over all positive normalized
conditional predictors `c`. -/
theorem expectedDCE_optimalCondPredictor_le {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {c : (Fin L → Option A) → Fin L → A → ℝ}
    (hc : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∀ a : A, 0 < c x i a)
    (hsum1 : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∑ a : A, c x i a = 1) :
    marginalMDCE p₀ lam h0 h1 ≤
      ∑ x₀ : Fin L → A, (p₀ x₀).toReal *
        ∑ x : Fin L → Option A,
          (absorbingSeqKernel lam h0 h1 x₀ x).toReal * pointwiseDCE x₀ x c := by
  have hdiff := expectedDCE_sub_marginalMDCE p₀ h0 h1 hsum1
  have hnonneg : 0 ≤ ∑ x : Fin L → Option A, (maskedMarg p₀ lam h0 h1 x).toReal *
      ∑ i ∈ maskedSet x, ∑ a : A,
        (c x i a - condTokenProb p₀ x i a * Real.log (c x i a) +
          klPotential (condTokenProb p₀ x i a)) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
      Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun a _ ↦
        bregmanScalar_nonneg (hc x i hi a) (condTokenProb_nonneg p₀ x i a)
  linarith

/-- **DCE Optimality Uniqueness (`argmin` characterization)**:
for `λ ∈ [0, 1]` and any positive normalized conditional predictor `c`,
`𝔼_{p(x₀, x_λ)}[ℓ_DCE(x₀, x_λ, c)] = mdce(λ)` if and only if `c(x)_{i, a} = c^⋆(x)_{i, a}` on
every masked state `x` with `p_λ(x) > 0`, masked index `i ∈ maskedSet x`, and token `a : A`. -/
theorem expectedDCE_eq_marginalMDCE_iff {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {c : (Fin L → Option A) → Fin L → A → ℝ}
    (hc : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∀ a : A, 0 < c x i a)
    (hsum1 : ∀ x : Fin L → Option A, ∀ i ∈ maskedSet x, ∑ a : A, c x i a = 1) :
    (∑ x₀ : Fin L → A, (p₀ x₀).toReal *
      ∑ x : Fin L → Option A,
        (absorbingSeqKernel lam h0 h1 x₀ x).toReal * pointwiseDCE x₀ x c) =
      marginalMDCE p₀ lam h0 h1 ↔
    ∀ x : Fin L → Option A, 0 < (maskedMarg p₀ lam h0 h1 x).toReal →
      ∀ i ∈ maskedSet x, ∀ a : A, c x i a = optimalCondPredictor p₀ x i a := by
  have hdiff := expectedDCE_sub_marginalMDCE p₀ h0 h1 hsum1
  have h_eq : ((∑ x₀ : Fin L → A, (p₀ x₀).toReal *
      ∑ x : Fin L → Option A,
        (absorbingSeqKernel lam h0 h1 x₀ x).toReal * pointwiseDCE x₀ x c) =
      marginalMDCE p₀ lam h0 h1) ↔
      (∑ x : Fin L → Option A, (maskedMarg p₀ lam h0 h1 x).toReal *
        ∑ i ∈ maskedSet x, ∑ a : A,
          (c x i a - condTokenProb p₀ x i a * Real.log (c x i a) +
            klPotential (condTokenProb p₀ x i a)) = 0) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h_eq, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun a _ ↦
      bregmanScalar_nonneg (hc x i hi a) (condTokenProb_nonneg p₀ x i a)]
  constructor
  · intro hall x hx_pos i hi a
    have hxi := hall x (Finset.mem_univ x)
    rcases mul_eq_zero.mp hxi with h0x | hsum_i
    · exact (hx_pos.ne' h0x).elim
    · have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ Finset.sum_nonneg fun b _ ↦
        bregmanScalar_nonneg (hc x j hj b) (condTokenProb_nonneg p₀ x j b)).mp hsum_i i hi
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        bregmanScalar_nonneg (hc x i hi b) (condTokenProb_nonneg p₀ x i b)).mp hi0 a
          (Finset.mem_univ a)
      rw [optimalCondPredictor_def]
      exact (bregmanScalar_eq_zero_iff (hc x i hi a) (condTokenProb_nonneg p₀ x i a)).mp ha0
  · intro hopt x _
    by_cases hmx : (maskedMarg p₀ lam h0 h1 x).toReal = 0
    · simp [hmx]
    · have hx_pos : 0 < (maskedMarg p₀ lam h0 h1 x).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hmx)
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi ↦
        Finset.sum_eq_zero fun a _ ↦ ?_)
      refine (bregmanScalar_eq_zero_iff (hc x i hi a) (condTokenProb_nonneg p₀ x i a)).mpr ?_
      rw [hopt x hx_pos i hi a, optimalCondPredictor_def]

private lemma klDiv_absorbing_eq_sum {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    [MeasurableSpace (Fin L → Option A)] [MeasurableSingletonClass (Fin L → Option A)]
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (hx₀ : 0 < (p₀ x₀).toReal)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (klDiv (absorbingSeqKernel r hr0.le hr1.le x₀).toMeasure
      (maskedMarg p₀ r hr0.le hr1.le).toMeasure).toReal =
      ∑ I : Finset (Fin L),
        r ^ (L - I.card) * (1 - r) ^ I.card *
          (- Real.log (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀,
            (p₀ y₀).toReal)) := by
  have hdom : ∀ x : Fin L → Option A,
      (maskedMarg p₀ r hr0.le hr1.le x).toReal = 0 →
      (absorbingSeqKernel r hr0.le hr1.le x₀ x).toReal = 0 := by
    intro x hmx
    by_cases hmatch : matchesUnmasked x x₀
    · rw [maskedMarg_apply] at hmx
      have hpow_ne : r ^ (maskedSet x).card * (1 - r) ^ (unmaskedSet x).card ≠ 0 :=
        (mul_pos (pow_pos hr0 _) (pow_pos (sub_pos.mpr hr1) _)).ne'
      have hsum0 : (∑ y₀ : Fin L → A with matchesUnmasked x y₀, (p₀ y₀).toReal) = 0 :=
        (mul_eq_zero.mp hmx).resolve_left hpow_ne
      have hx₀0 : (p₀ x₀).toReal = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) |>.mp
          hsum0 x₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch⟩)
      exact (hx₀.ne' hx₀0).elim
    · exact absorbingSeqKernel_eq_zero_of_not_matches hr0.le hr1.le hmatch
  rw [klDiv_pmf_toReal (absorbingSeqKernel r hr0.le hr1.le x₀)
    (maskedMarg p₀ r hr0.le hr1.le) hdom]
  let S : Finset (Fin L → Option A) :=
    (Finset.univ : Finset (Finset (Fin L))).image (maskOnSet x₀)
  have hsupp : ∀ x : Fin L → Option A, x ∉ S →
      (absorbingSeqKernel r hr0.le hr1.le x₀ x).toReal *
        Real.log ((absorbingSeqKernel r hr0.le hr1.le x₀ x).toReal /
          (maskedMarg p₀ r hr0.le hr1.le x).toReal) = 0 := by
    intro x hx
    have heq : (absorbingSeqKernel r hr0.le hr1.le x₀ x).toReal = 0 := by
      rw [absorbingSeqKernel_apply]
      apply absorbingSeqProb_eq_zero_of_ne
      intro heq
      apply hx
      rw [heq]
      exact Finset.mem_image_of_mem (maskOnSet x₀) (Finset.mem_univ (unmaskedSet x))
    rw [heq, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hsupp x hx,
    Finset.sum_image (fun I _ J _ h ↦ maskOnSet_inj x₀ h)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [absorbingSeqKernel_apply, absorbingSeqProb_maskOnSet, maskedMarg_apply,
    maskedSet_maskOnSet, unmaskedSet_maskOnSet, Finset.card_sdiff]
  simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hpow_ne : r ^ (L - I.card) * (1 - r) ^ I.card ≠ 0 :=
    (mul_pos (pow_pos hr0 _) (pow_pos (sub_pos.mpr hr1) _)).ne'
  have hdiv_eq : r ^ (L - I.card) * (1 - r) ^ I.card /
      (r ^ (L - I.card) * (1 - r) ^ I.card *
        ∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀, (p₀ y₀).toReal) =
      1 / ∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀, (p₀ y₀).toReal := by
    field_simp
  rw [hdiv_eq, one_div, Real.log_inv]

/-- Explicit derivative of the `r`-polynomial `∑ I, r^(L-|I|)(1-r)^|I| (-log p₀(x₀^I))` equals
`-(1/r) * mdce(x₀, r)` for `r ∈ (0, 1)`. -/
private lemma hasDerivAt_klDiv_absorbing_sum {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (hx₀ : 0 < (p₀ x₀).toReal)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    HasDerivAt (fun r ↦ ∑ I : Finset (Fin L),
      r ^ (L - I.card) * (1 - r) ^ I.card *
        (- Real.log (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀, (p₀ y₀).toReal)))
      (- (1 / lam) * pointwiseMDCE p₀ lam h0.le h1.le x₀) lam := by
  let w : Finset (Fin L) → ℝ := fun I ↦
    - Real.log (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀, (p₀ y₀).toReal)
  have hderiv_term : ∀ I : Finset (Fin L), HasDerivAt
      (fun r ↦ r ^ (L - I.card) * (1 - r) ^ I.card * w I)
      ((((L - I.card : ℕ) : ℝ) * lam ^ (L - I.card - 1) * (1 - lam) ^ I.card -
        (I.card : ℝ) * lam ^ (L - I.card) * (1 - lam) ^ (I.card - 1)) * w I) lam := by
    intro I
    have hpow1 : HasDerivAt (fun r : ℝ ↦ r ^ (L - I.card))
        (((L - I.card : ℕ) : ℝ) * lam ^ (L - I.card - 1)) lam := by
      simpa using (hasDerivAt_pow (L - I.card) lam)
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) lam := by
      simpa using (hasDerivAt_id lam).const_sub 1
    have hpow2 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ I.card)
        ((I.card : ℝ) * (1 - lam) ^ (I.card - 1) * (-1)) lam := by
      have hcomp := (hasDerivAt_pow I.card (1 - lam)).comp lam hsub
      simpa [Function.comp_def] using hcomp
    have hmul := (hpow1.mul hpow2).mul_const (w I)
    convert hmul using 1
    ring
  have htot := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset (Fin L))))
    fun I _ ↦ hderiv_term I
  convert htot using 1
  have hmdce_sum : - (1 / lam) * pointwiseMDCE p₀ lam h0.le h1.le x₀ =
      ∑ I : Finset (Fin L), ∑ i ∈ Finset.univ \ I,
        (- (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * (w (insert i I) - w I)) := by
    unfold pointwiseMDCE
    let S : Finset (Fin L → Option A) :=
      (Finset.univ : Finset (Finset (Fin L))).image (maskOnSet x₀)
    have hsupp : ∀ x : Fin L → Option A, x ∉ S →
        (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal *
          pointwiseDCE x₀ x (optimalCondPredictor p₀) = 0 := by
      intro x hx
      rw [absorbingSeqKernel_apply]
      have h0p : absorbingSeqProb lam x₀ x = 0 := by
        apply absorbingSeqProb_eq_zero_of_ne
        intro heq
        apply hx
        rw [heq]
        exact Finset.mem_image_of_mem (maskOnSet x₀) (Finset.mem_univ (unmaskedSet x))
      rw [h0p, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hsupp x hx,
      Finset.sum_image (fun I _ J _ h ↦ maskOnSet_inj x₀ h)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [absorbingSeqKernel_apply, absorbingSeqProb_maskOnSet, pointwiseDCE_def]
    unfold optimalCondPredictor
    rw [maskedSet_maskOnSet, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_not : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hlt : I.card < L := by
      have hsub : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
        fun h ↦ by subst h; simp at hi_not⟩
      simpa [Fintype.card_fin] using Finset.card_lt_card hsub
    have hpow_split : lam ^ (L - I.card) = lam ^ (L - I.card - 1) * lam := by
      have hpos := Nat.sub_pos_of_lt hlt
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    have hcond_eq : condTokenProb p₀ (maskOnSet x₀ I) i (x₀ i) =
        (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ (insert i I)) y₀, (p₀ y₀).toReal) /
          (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀, (p₀ y₀).toReal) := by
      rw [condTokenProb_def]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, matchesUnmasked_maskOnSet]
      constructor
      · intro h j hj
        rcases Finset.mem_insert.mp hj with rfl | hjI
        · exact h.2
        · exact h.1 j hjI
      · intro h
        exact ⟨fun j hj ↦ h j (Finset.mem_insert_of_mem hj), h i (Finset.mem_insert_self i I)⟩
    have hmatch_I : matchesUnmasked (maskOnSet x₀ I) x₀ :=
      (matchesUnmasked_maskOnSet x₀ x₀ I).mpr fun _ _ ↦ rfl
    have hmatch_ins : matchesUnmasked (maskOnSet x₀ (insert i I)) x₀ :=
      (matchesUnmasked_maskOnSet x₀ x₀ (insert i I)).mpr fun _ _ ↦ rfl
    have hden_pos : 0 < ∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀, (p₀ y₀).toReal :=
      lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_I⟩))
    have hnum_pos : 0 <
        ∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ (insert i I)) y₀, (p₀ y₀).toReal :=
      lt_of_lt_of_le hx₀ (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch_ins⟩))
    have hlog_eq : Real.log (1 / condTokenProb p₀ (maskOnSet x₀ I) i (x₀ i)) =
        w (insert i I) - w I := by
      rw [hcond_eq, one_div, Real.log_inv, Real.log_div hnum_pos.ne' hden_pos.ne']
      simp only [w]
      ring
    rw [hlog_eq, hpow_split]
    have hlam_ne : lam ≠ 0 := h0.ne'
    field_simp
  rw [hmdce_sum]
  have hsplit : (∑ I : Finset (Fin L), ∑ i ∈ Finset.univ \ I,
      (- (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * (w (insert i I) - w I))) =
      (∑ I : Finset (Fin L),
        ((Finset.univ \ I).card : ℝ) * (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * w I) -
      ∑ J : Finset (Fin L), ∑ i ∈ J,
        (lam ^ (L - (J.erase i).card - 1) * (1 - lam) ^ (J.erase i).card) * w J := by
    have hrew : ∀ I : Finset (Fin L), ∑ i ∈ Finset.univ \ I,
        (- (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * (w (insert i I) - w I)) =
        ((Finset.univ \ I).card : ℝ) * (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * w I -
          ∑ i ∈ Finset.univ \ I,
            (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * w (insert i I) := by
      intro I
      have hterm_eq : ∀ i ∈ Finset.univ \ I,
          (- (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * (w (insert i I) - w I)) =
          (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * w I -
            (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * w (insert i I) :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    simp_rw [hrew, Finset.sum_sub_distrib]
    congr 1
    have hsig1 : ∑ x : Finset (Fin L), ∑ i ∈ Finset.univ \ x,
        lam ^ (L - x.card - 1) * (1 - lam) ^ x.card * w (insert i x) =
        ∑ p ∈ (Finset.univ : Finset (Finset (Fin L))).sigma (fun I ↦ Finset.univ \ I),
          (lam ^ (L - p.1.card - 1) * (1 - lam) ^ p.1.card) * w (insert p.2 p.1) :=
      Finset.sum_sigma' (Finset.univ : Finset (Finset (Fin L))) (fun I ↦ Finset.univ \ I)
        (fun I i ↦ (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) * w (insert i I))
    have hsig2 : ∑ J : Finset (Fin L), ∑ i ∈ J,
        lam ^ (L - (J.erase i).card - 1) * (1 - lam) ^ (J.erase i).card * w J =
        ∑ p ∈ (Finset.univ : Finset (Finset (Fin L))).sigma (fun J ↦ J),
          (lam ^ (L - (p.1.erase p.2).card - 1) * (1 - lam) ^ (p.1.erase p.2).card) * w p.1 :=
      Finset.sum_sigma' (Finset.univ : Finset (Finset (Fin L))) (fun J ↦ J)
        (fun J i ↦ (lam ^ (L - (J.erase i).card - 1) * (1 - lam) ^ (J.erase i).card) * w J)
    rw [hsig1, hsig2]
    refine Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨I, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_sdiff] at hp ⊢
      exact Finset.mem_insert_self i I
    · intro ⟨I, i⟩ hp ⟨I', i'⟩ hp' heq
      have hp_not : i ∉ I := by
        simpa [Finset.mem_sigma, Finset.mem_sdiff] using hp
      have hp'_not : i' ∉ I' := by
        simpa [Finset.mem_sigma, Finset.mem_sdiff] using hp'
      have hi_eq : i = i' := congrArg Sigma.snd heq
      subst hi_eq
      have hI_eq : insert i I = insert i I' := congrArg Sigma.fst heq
      have hI : I = I' := by
        calc
          I = (insert i I).erase i := (Finset.erase_insert hp_not).symm
          _ = (insert i I').erase i := by rw [hI_eq]
          _ = I' := Finset.erase_insert hp'_not
      subst hI
      rfl
    · intro ⟨J, i⟩ hj
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hj
      refine ⟨⟨J.erase i, i⟩, ?_, ?_⟩
      · simp [hj]
      · simp [Finset.insert_erase hj]
    · intro ⟨I, i⟩ hp
      have hp_not : i ∉ I := by
        simpa [Finset.mem_sigma, Finset.mem_sdiff] using hp
      rw [Finset.erase_insert hp_not]
  rw [hsplit, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hcard_sdiff : (Finset.univ \ I).card = L - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcard_sdiff]
  have hsum_er : (∑ i ∈ I, (lam ^ (L - (I.erase i).card - 1) *
      (1 - lam) ^ (I.erase i).card) * w I) =
      (I.card : ℝ) * lam ^ (L - I.card) * (1 - lam) ^ (I.card - 1) * w I := by
    have hpt : ∀ i ∈ I, (lam ^ (L - (I.erase i).card - 1) *
        (1 - lam) ^ (I.erase i).card) * w I =
        (lam ^ (L - I.card) * (1 - lam) ^ (I.card - 1)) * w I := by
      intro i hi
      have hcard_er : (I.erase i).card = I.card - 1 := Finset.card_erase_of_mem hi
      have hle : I.card ≤ L := (Finset.card_le_univ I).trans_eq (Fintype.card_fin L)
      have hposI : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
      have hexp : L - (I.card - 1) - 1 = L - I.card := by omega
      rw [hcard_er, hexp]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_er]
  ring

/-- **Pointwise I-MDCE Relation**:
`d/dλ D_KL(p_{λ|0}(·|x₀) ‖ p_λ) = -(1 / λ) mdce(x₀, λ)` for `λ ∈ (0, 1)`. -/
theorem pointwise_iMDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    [MeasurableSpace (Fin L → Option A)] [MeasurableSingletonClass (Fin L → Option A)]
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (hx₀ : 0 < (p₀ x₀).toReal)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    HasDerivAt (fun r ↦
      if hr : 0 ≤ r ∧ r ≤ 1 then
        (klDiv (absorbingSeqKernel r hr.1 hr.2 x₀).toMeasure
          (maskedMarg p₀ r hr.1 hr.2).toMeasure).toReal
      else 0) (- (1 / lam) * pointwiseMDCE p₀ lam h0.le h1.le x₀) lam := by
  have hderiv := hasDerivAt_klDiv_absorbing_sum p₀ x₀ hx₀ h0 h1
  have hev : ∀ᶠ r in 𝓝 lam,
      (if hr : 0 ≤ r ∧ r ≤ 1 then
        (klDiv (absorbingSeqKernel r hr.1 hr.2 x₀).toMeasure
          (maskedMarg p₀ r hr.1 hr.2).toMeasure).toReal
      else 0) =
      ∑ I : Finset (Fin L), r ^ (L - I.card) * (1 - r) ^ I.card *
        (- Real.log (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀,
          (p₀ y₀).toReal)) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 lam := isOpen_Ioo.mem_nhds ⟨h0, h1⟩
    filter_upwards [hmem] with r hr
    have hr01 : 0 ≤ r ∧ r ≤ 1 := ⟨hr.1.le, hr.2.le⟩
    split_ifs
    exact klDiv_absorbing_eq_sum p₀ x₀ hx₀ hr.1 hr.2
  exact hderiv.congr_of_eventuallyEq hev

/-- **Marginal I-MDCE Relation**:
`d/dλ I(x₀; x_λ) = -(1 / λ) mdce(λ)` for `λ ∈ (0, 1)`. -/
theorem marginal_iMDCE {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    [MeasurableSpace (Fin L → A)] [MeasurableSingletonClass (Fin L → A)]
    [MeasurableSpace (Fin L → Option A)] [MeasurableSingletonClass (Fin L → Option A)]
    (p₀ : PMF (Fin L → A)) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    HasDerivAt (fun r ↦
      if hr : 0 ≤ r ∧ r ≤ 1 then
        (mutualInfo (jointPMF p₀ (fun x₀ ↦ absorbingSeqKernel r hr.1 hr.2 x₀)).toMeasure).toReal
      else 0) (- (1 / lam) * marginalMDCE p₀ lam h0.le h1.le) lam := by
  have hfun : ∀ r : ℝ,
      (if hr : 0 ≤ r ∧ r ≤ 1 then
        (mutualInfo (jointPMF p₀ (fun x₀ ↦ absorbingSeqKernel r hr.1 hr.2 x₀)).toMeasure).toReal
      else 0) =
      ∑ x₀ : Fin L → A, (p₀ x₀).toReal *
        (if hr : 0 ≤ r ∧ r ≤ 1 then
          (klDiv (absorbingSeqKernel r hr.1 hr.2 x₀).toMeasure
            (maskedMarg p₀ r hr.1 hr.2).toMeasure).toReal
        else 0) := by
    intro r
    split_ifs with hr
    · rw [mutualInfo_jointPMF_toReal p₀ (fun x₀ ↦ absorbingSeqKernel r hr.1 hr.2 x₀),
        ← maskedMarg_eq_bind p₀ r hr.1 hr.2]
    · simp
  simp_rw [hfun]
  have hsum : HasDerivAt
      (fun r ↦ ∑ x₀ : Fin L → A, (p₀ x₀).toReal *
        (if hr : 0 ≤ r ∧ r ≤ 1 then
          (klDiv (absorbingSeqKernel r hr.1 hr.2 x₀).toMeasure
            (maskedMarg p₀ r hr.1 hr.2).toMeasure).toReal
        else 0))
      (∑ x₀ : Fin L → A, (p₀ x₀).toReal * (- (1 / lam) * pointwiseMDCE p₀ lam h0.le h1.le x₀))
      lam := by
    refine HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin L → A))) fun x₀ _ ↦ ?_
    by_cases hx₀ : (p₀ x₀).toReal = 0
    · simp only [hx₀, zero_mul]
      exact hasDerivAt_const lam 0
    · have hx₀_pos : 0 < (p₀ x₀).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx₀)
      exact (pointwise_iMDCE p₀ x₀ hx₀_pos h0 h1).const_mul (p₀ x₀).toReal
  convert hsum using 1
  unfold marginalMDCE
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  ring

private lemma klDiv_absorbing_zero {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    [MeasurableSpace (Fin L → Option A)] [MeasurableSingletonClass (Fin L → Option A)]
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (hx₀ : 0 < (p₀ x₀).toReal) :
    (klDiv (absorbingSeqKernel 0 le_rfl zero_le_one x₀).toMeasure
      (maskedMarg p₀ 0 le_rfl zero_le_one).toMeasure).toReal = - Real.log (p₀ x₀).toReal := by
  rw [absorbingSeqKernel_zero, maskedMarg_zero]
  have hmap_embed : ∀ z : Fin L → A,
      (PMF.map embedClean p₀ (embedClean z)).toReal = (p₀ z).toReal := by
    intro z
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single z]
    · simp
    · intro a _ haz
      simp [embedClean_injective.eq_iff, haz.symm]
    · simp
  have hdom : ∀ y : Fin L → Option A,
      (PMF.map embedClean p₀ y).toReal = 0 → (PMF.pure (embedClean x₀) y).toReal = 0 := by
    intro y hy
    by_cases hy0 : y = embedClean x₀
    · subst hy0
      rw [hmap_embed] at hy
      exact (hx₀.ne' hy).elim
    · simp [PMF.pure_apply, hy0]
  rw [klDiv_pmf_toReal (PMF.pure (embedClean x₀)) (PMF.map embedClean p₀) hdom,
    Finset.sum_eq_single (embedClean x₀)]
  · have hpure : (PMF.pure (embedClean x₀) (embedClean x₀)).toReal = 1 := by simp
    rw [hpure, one_mul, one_div, hmap_embed x₀, Real.log_inv]
  · intro y _ hy
    simp [PMF.pure_apply, hy]
  · simp

private lemma klDiv_absorbing_one {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    [MeasurableSpace (Fin L → Option A)]
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) :
    (klDiv (absorbingSeqKernel 1 zero_le_one le_rfl x₀).toMeasure
      (maskedMarg p₀ 1 zero_le_one le_rfl).toMeasure).toReal = 0 := by
  rw [absorbingSeqKernel_one, maskedMarg_one, klDiv_self, ENNReal.toReal_zero]

/-- Polynomial expansion of `(1 / λ) mdce(x₀, λ)` over proper unmasked index subsets. -/
theorem pointwiseMDCE_div_eq_poly {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) :
    ∀ lam : ℝ, (h0 : 0 < lam) → (h1 : lam < 1) →
      (1 / lam) * pointwiseMDCE p₀ lam h0.le h1.le x₀ =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
        (lam ^ (L - I.card - 1) * (1 - lam) ^ I.card) *
          pointwiseDCE x₀ (maskOnSet x₀ I) (optimalCondPredictor p₀) := by
  intro lam h0 h1
  unfold pointwiseMDCE
  have heq : (1 / lam) * ∑ x : Fin L → Option A,
      (absorbingSeqKernel lam h0.le h1.le x₀ x).toReal *
        pointwiseDCE x₀ x (optimalCondPredictor p₀) =
      (1 / lam) * ∑ x : Fin L → Option A,
        absorbingSeqProb lam x₀ x * pointwiseDCE x₀ x (optimalCondPredictor p₀) := by
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [absorbingSeqKernel_apply]
  rw [heq]
  exact totalDCEProb_integrand_eq_poly x₀ (optimalCondPredictor p₀) lam h0.ne'

/-- For any `Λ ∈ [0, 1]`, `(1 / λ) mdce(x₀, λ)` is `IntervalIntegrable` on `0..Λ`
(guarding `∫ lam in 0..Λ` against totalized non-integrable fallback). -/
theorem intervalIntegrable_pointwiseMDCE_div {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) :
    IntervalIntegrable (fun lam : ℝ ↦
      if h : 0 ≤ lam ∧ lam ≤ 1 then (1 / lam) * pointwiseMDCE p₀ lam h.1 h.2 x₀ else 0)
      volume 0 Λ := by
  simpa only [pointwiseMDCE_def] using
    intervalIntegrable_totalDCE hΛ0 hΛ1 x₀ (optimalCondPredictor p₀)

/-- **Finite-Horizon NLL Decomposition via I-MDCE**:
For any `Λ ∈ [0, 1]`,
`-log p₀(x₀) = ∫₀^Λ (1/λ) mdce(x₀, λ) dλ + D_KL(p_{Λ|0}(·|x₀) ‖ p_Λ)`. -/
theorem nll_decomposition_iMDCE_finite {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    [MeasurableSpace (Fin L → Option A)] [MeasurableSingletonClass (Fin L → Option A)]
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (hx₀ : 0 < (p₀ x₀).toReal)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1) :
    - Real.log (p₀ x₀).toReal =
      (∫ lam in (0 : ℝ)..Λ,
        if h : 0 ≤ lam ∧ lam ≤ 1 then (1 / lam) * pointwiseMDCE p₀ lam h.1 h.2 x₀ else 0) +
      (klDiv (absorbingSeqKernel Λ hΛ0 hΛ1 x₀).toMeasure
        (maskedMarg p₀ Λ hΛ0 hΛ1).toMeasure).toReal := by
  let G : ℝ → ℝ := fun r ↦
    ∑ I : Finset (Fin L), r ^ (L - I.card) * (1 - r) ^ I.card *
      (- Real.log (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ I) y₀, (p₀ y₀).toReal))
  let P : ℝ → ℝ := fun r ↦
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin L))).erase Finset.univ,
      (r ^ (L - I.card - 1) * (1 - r) ^ I.card) *
        pointwiseDCE x₀ (maskOnSet x₀ I) (optimalCondPredictor p₀)
  have hG_cont : Continuous G := by
    refine continuous_finsetSum _ fun I _ ↦ ?_
    exact ((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).mul continuous_const
  have hP_cont : Continuous P := by
    refine continuous_finsetSum _ fun I _ ↦ ?_
    exact ((continuous_pow _).mul ((continuous_const.sub continuous_id).pow _)).mul continuous_const
  have hG_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) Λ, HasDerivAt G (- P r) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := lt_of_lt_of_le hr.2 hΛ1
    have hd := hasDerivAt_klDiv_absorbing_sum p₀ x₀ hx₀ hr0 hr1
    have hPr : - P r = - (1 / r) * pointwiseMDCE p₀ r hr0.le hr1.le x₀ := by
      have hp := pointwiseMDCE_div_eq_poly p₀ x₀ r hr0 hr1
      dsimp only [P]
      rw [← hp]
      ring
    rwa [hPr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΛ0 hG_cont.continuousOn
    hG_deriv (hP_cont.neg.intervalIntegrable 0 Λ)
  rw [intervalIntegral.integral_neg] at hftc
  have hG0 : G 0 = - Real.log (p₀ x₀).toReal := by
    dsimp only [G]
    rw [Finset.sum_eq_single Finset.univ]
    · simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, sub_zero, one_pow,
        mul_one, one_mul]
      have huniq : (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ Finset.univ) y₀,
          (p₀ y₀).toReal) = (p₀ x₀).toReal := by
        refine Finset.sum_eq_single x₀ ?_ ?_
        · intro y₀ hy₀ hne
          exfalso
          apply hne
          ext i
          exact (matchesUnmasked_maskOnSet x₀ y₀ Finset.univ).mp
            (Finset.mem_filter.mp hy₀).2 i (Finset.mem_univ i)
        · intro hnot
          exfalso
          apply hnot
          simp [matchesUnmasked_maskOnSet]
      rw [huniq]
    · intro I _ hI
      have hlt : I.card < L := by
        have hsub : I ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hI⟩
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub
      have hne0 : L - I.card ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
      simp [zero_pow hne0]
    · simp
  have hG1 : G 1 = 0 := by
    dsimp only [G]
    rw [Finset.sum_eq_single (∅ : Finset (Fin L))]
    · have hsum1 : (∑ y₀ : Fin L → A with matchesUnmasked (maskOnSet x₀ ∅) y₀, (p₀ y₀).toReal) =
          1 := by
        have hflt : Finset.univ.filter (matchesUnmasked (maskOnSet x₀ ∅)) = Finset.univ := by
          ext y₀
          simp [matchesUnmasked_maskOnSet]
        rw [hflt]
        have hts : ∑ y₀ : Fin L → A, p₀ y₀ = 1 := by
          simpa [tsum_fintype] using p₀.tsum_coe
        have hsum_eq : (∑ y₀ : Fin L → A, (p₀ y₀).toReal) =
            (∑ y₀ : Fin L → A, p₀ y₀).toReal :=
          (ENNReal.toReal_sum fun y₀ _ ↦ p₀.apply_ne_top y₀).symm
        rw [hsum_eq, hts, ENNReal.toReal_one]
      simp only [Finset.card_empty, Nat.sub_zero, one_pow, sub_self, pow_zero, mul_one]
      rw [hsum1, Real.log_one, neg_zero, mul_zero]
    · intro I _ hI
      have hne : I.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
      simp [zero_pow hne]
    · simp
  have hGΛ : G Λ = (klDiv (absorbingSeqKernel Λ hΛ0 hΛ1 x₀).toMeasure
      (maskedMarg p₀ Λ hΛ0 hΛ1).toMeasure).toReal := by
    rcases eq_or_lt_of_le hΛ0 with rfl | hΛ_pos
    · rw [hG0, klDiv_absorbing_zero p₀ x₀ hx₀]
    · rcases eq_or_lt_of_le hΛ1 with rfl | hΛ_lt1
      · rw [hG1, klDiv_absorbing_one p₀ x₀]
      · exact (klDiv_absorbing_eq_sum p₀ x₀ hx₀ hΛ_pos hΛ_lt1).symm
  have hint_eq : (∫ lam in (0 : ℝ)..Λ, P lam) =
      ∫ lam in (0 : ℝ)..Λ,
        if h : 0 ≤ lam ∧ lam ≤ 1 then (1 / lam) * pointwiseMDCE p₀ lam h.1 h.2 x₀ else 0 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne0 : ∀ᵐ (z : ℝ) ∂volume, z ≠ 0 := mem_ae_iff.mpr (by simp)
    have hne1 : ∀ᵐ (z : ℝ) ∂volume, z ≠ 1 := mem_ae_iff.mpr (by simp)
    filter_upwards [hne0, hne1] with lam hlam0 hlam1 hmem
    rw [Set.uIoc_of_le hΛ0] at hmem
    have h0' : 0 < lam := lt_of_le_of_ne hmem.1.le hlam0.symm
    have h1' : lam < 1 := lt_of_le_of_ne (hmem.2.trans hΛ1) hlam1
    have hr01 : 0 ≤ lam ∧ lam ≤ 1 := ⟨h0'.le, h1'.le⟩
    split_ifs
    exact (pointwiseMDCE_div_eq_poly p₀ x₀ lam h0' h1').symm
  rw [← hint_eq]
  linarith

/-- **Full-Noise NLL Decomposition via I-MDCE**:
At `Λ = 1`, the prior KL divergence vanishes and
`-log p₀(x₀) = ∫₀^1 (1/λ) mdce(x₀, λ) dλ`. -/
theorem nll_decomposition_iMDCE_full {A : Type*} [Fintype A] [DecidableEq A] {L : ℕ}
    (p₀ : PMF (Fin L → A)) (x₀ : Fin L → A) (hx₀ : 0 < (p₀ x₀).toReal) :
    - Real.log (p₀ x₀).toReal =
      ∫ lam in (0 : ℝ)..1,
        if h : 0 ≤ lam ∧ lam ≤ 1 then (1 / lam) * pointwiseMDCE p₀ lam h.1 h.2 x₀ else 0 := by
  let _ : MeasurableSpace (Fin L → Option A) := ⊤
  have _ : MeasurableSingletonClass (Fin L → Option A) := ⟨fun _ ↦ trivial⟩
  have hfin := nll_decomposition_iMDCE_finite p₀ x₀ hx₀ zero_le_one le_rfl
  rw [klDiv_absorbing_one p₀ x₀, add_zero] at hfin
  exact hfin

end OptimalityAndIMDCE

end Papers.arxiv_2510_24088
