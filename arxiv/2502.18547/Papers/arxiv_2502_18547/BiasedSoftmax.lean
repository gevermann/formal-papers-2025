module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Chun Chang, Isao Echizen,
   "Steganography Beyond Space-Time with Chain of Multimodal AI", arXiv:2502.18547,
   https://arxiv.org/abs/2502.18547, DOI: https://doi.org/10.1038/s41598-025-97238-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2502_18547.Defs

import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biased Softmax Encoding, Amplification, and Secrecy Deviation (`arXiv:2502.18547`)

Exact mathematical analysis of the keyword-biased language-model sampling distribution defined in
Eqs. (4)–(6) (`main.tex:170-185`) of Chang and Echizen (`arXiv:2502.18547`), proved under standard
Lean axioms on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers.

## Main results

- `Papers.arxiv_2502_18547.keywordMass_eq`: exact exponential-tilting closed form
  `P_α(W) = e^α P_0(W) / (e^α P_0(W) + 1 - P_0(W))`.
- `Papers.arxiv_2502_18547.keywordMass_odds_eq`: exact odds-ratio amplification by `e^α`.
- `Papers.arxiv_2502_18547.biasedSoftmax_gt_unbiased_of_mem` and
  `biasedSoftmax_lt_unbiased_of_notMem`: strict token-level probability amplification on `W` and
  suppression on `Wᶜ` for `α > 0`.
- `Papers.arxiv_2502_18547.keywordMass_strictMono_bias` and `tendsto_keywordMass_atTop`: strict
  monotonicity of keyword mass in `α` and saturation `P_α(W) → 1` as `α → ∞`.
- `Papers.arxiv_2502_18547.biasedSoftmax_div_of_mem` and `biasedSoftmax_div_of_notMem`: exact
  within-partition conditional ratio invariance (preserving relative synonym likelihoods within `W`,
  `main.tex:185`).
- `Papers.arxiv_2502_18547.toReal_klDiv_biasedSoftmaxPMF`, `toReal_klDiv_biasedSoftmaxPMF_le`,
  `dist_biasedSoftmaxPMF_eq`, and `dist_biasedSoftmaxPMF_le_sqrt_half_bias`: exact KL divergence
  and total-variation secrecy deviation between biased and unbiased distributions (`main.tex:126`).
-/

public section

namespace Papers.arxiv_2502_18547

open scoped unitInterval Cslib.Probability.PMF
open Filter

section PartitionAndTilting

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

omit [DecidableEq V] in
private lemma sum_exp_pos (z : V → ℝ) : 0 < ∑ v : V, Real.exp (z v) :=
  Finset.sum_pos (fun v _ ↦ Real.exp_pos (z v)) Finset.univ_nonempty

private lemma tiltDenom_pos (z : V → ℝ) (W : Finset V) (α : ℝ) :
    0 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) := by
  have h0 : 0 ≤ keywordMass z W 0 := keywordMass_nonneg z W 0
  have h1 : keywordMass z W 0 ≤ 1 := keywordMass_le_one z W 0
  by_cases hpos : 0 < keywordMass z W 0
  · have h1' : 0 ≤ 1 - keywordMass z W 0 := sub_nonneg.mpr h1
    have h2 : 0 < Real.exp α * keywordMass z W 0 := mul_pos (Real.exp_pos α) hpos
    linarith
  · have hzero : keywordMass z W 0 = 0 := le_antisymm (not_lt.mp hpos) h0
    simp [hzero]

/-- Partition function factorization for biased logits (Eqs. (5)–(6)):
`∑_v exp(z'_v) = (∑_v exp(z_v)) * (e^α P_0(W) + (1 - P_0(W)))`. -/
theorem sum_exp_biasedLogit_eq (z : V → ℝ) (W : Finset V) (α : ℝ) :
    ∑ v : V, Real.exp (biasedLogit z W α v) =
      (∑ v : V, Real.exp (z v)) *
        (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
  have hZpos : 0 < ∑ v : V, Real.exp (z v) := sum_exp_pos z
  have hZne : (∑ v : V, Real.exp (z v)) ≠ 0 := hZpos.ne'
  have hW : ∑ v ∈ W, Real.exp (z v) = (∑ v : V, Real.exp (z v)) * keywordMass z W 0 := by
    rw [keywordMass_eq_sum]
    have hsum : ∑ w ∈ W, biasedSoftmax z W 0 w =
        (∑ w ∈ W, Real.exp (z w)) / (∑ v : V, Real.exp (z v)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [biasedSoftmax_eq_exp_div, biasedLogit_zero]
    rw [hsum, mul_div_cancel₀ _ hZne]
  have hWc : ∑ v ∈ Wᶜ, Real.exp (z v) =
      (∑ v : V, Real.exp (z v)) * (1 - keywordMass z W 0) := by
    have htot := Finset.sum_add_sum_compl W (fun v : V ↦ Real.exp (z v))
    linarith
  rw [← Finset.sum_add_sum_compl W (fun v : V ↦ Real.exp (biasedLogit z W α v))]
  have h1 : ∑ v ∈ W, Real.exp (biasedLogit z W α v) =
      Real.exp α * ∑ v ∈ W, Real.exp (z v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [biasedLogit_of_mem z α hv, Real.exp_add, mul_comm]
  have h2 : ∑ v ∈ Wᶜ, Real.exp (biasedLogit z W α v) = ∑ v ∈ Wᶜ, Real.exp (z v) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [biasedLogit_of_notMem z α (Finset.mem_compl.mp hv)]
  rw [h1, h2, hW, hWc]
  ring

/-- Pointwise tilting formula for a keyword token `w ∈ W` (Eqs. (5)–(6)). -/
theorem biasedSoftmax_of_mem (z : V → ℝ) {W : Finset V} (α : ℝ) {w : V} (hw : w ∈ W) :
    biasedSoftmax z W α w =
      Real.exp α * biasedSoftmax z W 0 w /
        (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
  have hZne : (∑ v : V, Real.exp (z v)) ≠ 0 := (sum_exp_pos z).ne'
  have hDne : (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) ≠ 0 :=
    (tiltDenom_pos z W α).ne'
  rw [biasedSoftmax_eq_exp_div, biasedLogit_of_mem z α hw, Real.exp_add,
    sum_exp_biasedLogit_eq, biasedSoftmax_eq_exp_div, biasedLogit_zero]
  field_simp [hZne, hDne]

/-- Pointwise tilting formula for a non-keyword token `w ∉ W` (Eqs. (5)–(6)). -/
theorem biasedSoftmax_of_notMem (z : V → ℝ) {W : Finset V} (α : ℝ) {w : V} (hw : w ∉ W) :
    biasedSoftmax z W α w =
      biasedSoftmax z W 0 w /
        (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
  have hZne : (∑ v : V, Real.exp (z v)) ≠ 0 := (sum_exp_pos z).ne'
  have hDne : (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) ≠ 0 :=
    (tiltDenom_pos z W α).ne'
  rw [biasedSoftmax_eq_exp_div, biasedLogit_of_notMem z α hw,
    sum_exp_biasedLogit_eq, biasedSoftmax_eq_exp_div, biasedLogit_zero]
  field_simp [hZne, hDne]

/-- Exact closed-form keyword probability under bias `α` (Eqs. (5)–(6)):
`P_α(W) = e^α P_0(W) / (e^α P_0(W) + (1 - P_0(W)))`. -/
theorem keywordMass_eq (z : V → ℝ) (W : Finset V) (α : ℝ) :
    keywordMass z W α =
      Real.exp α * keywordMass z W 0 /
        (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
  rw [keywordMass_eq_sum]
  have hcongr : ∑ w ∈ W, biasedSoftmax z W α w =
      ∑ w ∈ W, Real.exp α * biasedSoftmax z W 0 w /
        (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) :=
    Finset.sum_congr rfl fun w hw ↦ biasedSoftmax_of_mem z α hw
  rw [hcongr, ← Finset.sum_div, ← Finset.mul_sum, ← keywordMass_eq_sum]

/-- Exact closed-form non-keyword probability under bias `α`. -/
theorem one_sub_keywordMass_eq (z : V → ℝ) (W : Finset V) (α : ℝ) :
    1 - keywordMass z W α =
      (1 - keywordMass z W 0) /
        (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
  have hDne : (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) ≠ 0 :=
    (tiltDenom_pos z W α).ne'
  rw [keywordMass_eq]
  field_simp [hDne]
  ring

/-- Exact odds-ratio amplification: biasing logits by `α` multiplies the keyword odds
`P(W) / (1 - P(W))` by `exp α`. -/
theorem keywordMass_odds_eq (z : V → ℝ) {W : Finset V} (hW : W ≠ Finset.univ) (α : ℝ) :
    keywordMass z W α / (1 - keywordMass z W α) =
      Real.exp α * (keywordMass z W 0 / (1 - keywordMass z W 0)) := by
  have hDne : (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) ≠ 0 :=
    (tiltDenom_pos z W α).ne'
  have hlt : keywordMass z W 0 < 1 := (keywordMass_lt_one_iff z W 0).mpr hW
  have h1ne : 1 - keywordMass z W 0 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [one_sub_keywordMass_eq z W α, keywordMass_eq z W α]
  field_simp [hDne, h1ne]

/-- For a proper nonempty keyword set `W` and positive bias `α > 0`, every keyword token's
sampling probability strictly increases. -/
theorem biasedSoftmax_gt_unbiased_of_mem (z : V → ℝ) {W : Finset V}
    (hWne : W ≠ Finset.univ) {α : ℝ} (hα : 0 < α) {w : V} (hw : w ∈ W) :
    biasedSoftmax z W 0 w < biasedSoftmax z W α w := by
  rw [biasedSoftmax_of_mem z α hw]
  have hp0 : 0 < biasedSoftmax z W 0 w := biasedSoftmax_pos z W 0 w
  have hDpos : 0 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W α
  have hlt1 : keywordMass z W 0 < 1 := (keywordMass_lt_one_iff z W 0).mpr hWne
  have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hDlt : Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) < Real.exp α := by
    nlinarith
  rw [lt_div_iff₀ hDpos]
  nlinarith

/-- For a nonempty keyword set `W` and positive bias `α > 0`, every non-keyword token's
sampling probability strictly decreases. -/
theorem biasedSoftmax_lt_unbiased_of_notMem (z : V → ℝ) {W : Finset V}
    (hW : W.Nonempty) {α : ℝ} (hα : 0 < α) {w : V} (hw : w ∉ W) :
    biasedSoftmax z W α w < biasedSoftmax z W 0 w := by
  rw [biasedSoftmax_of_notMem z α hw]
  have hp0 : 0 < biasedSoftmax z W 0 w := biasedSoftmax_pos z W 0 w
  have hDpos : 0 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W α
  have hP0pos : 0 < keywordMass z W 0 := (keywordMass_pos_iff z W 0).mpr hW
  have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hDgt : 1 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) := by
    nlinarith
  rw [div_lt_iff₀ hDpos]
  nlinarith

/-- Nonnegative bias never decreases a keyword token's probability. -/
theorem biasedSoftmax_ge_unbiased_of_mem (z : V → ℝ) {W : Finset V}
    {α : ℝ} (hα : 0 ≤ α) {w : V} (hw : w ∈ W) :
    biasedSoftmax z W 0 w ≤ biasedSoftmax z W α w := by
  rw [biasedSoftmax_of_mem z α hw]
  have hp0 : 0 ≤ biasedSoftmax z W 0 w := biasedSoftmax_nonneg z W 0 w
  have hDpos : 0 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W α
  have hle1 : keywordMass z W 0 ≤ 1 := keywordMass_le_one z W 0
  have hexp : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hDle : Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) ≤ Real.exp α := by
    nlinarith
  rw [le_div_iff₀ hDpos]
  nlinarith

/-- Nonnegative bias never increases a non-keyword token's probability. -/
theorem biasedSoftmax_le_unbiased_of_notMem (z : V → ℝ) {W : Finset V}
    {α : ℝ} (hα : 0 ≤ α) {w : V} (hw : w ∉ W) :
    biasedSoftmax z W α w ≤ biasedSoftmax z W 0 w := by
  rw [biasedSoftmax_of_notMem z α hw]
  have hp0 : 0 ≤ biasedSoftmax z W 0 w := biasedSoftmax_nonneg z W 0 w
  have hDpos : 0 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W α
  have hP0 : 0 ≤ keywordMass z W 0 := keywordMass_nonneg z W 0
  have hexp : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hDge : 1 ≤ Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) := by
    nlinarith
  rw [div_le_iff₀ hDpos]
  nlinarith

/-- Total keyword mass is monotone in the bias strength `α`. -/
theorem keywordMass_mono_bias (z : V → ℝ) (W : Finset V) :
    Monotone (fun α ↦ keywordMass z W α) := by
  intro α β hαβ
  dsimp only
  rw [keywordMass_eq z W α, keywordMass_eq z W β]
  have hDa : 0 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W α
  have hDb : 0 < Real.exp β * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W β
  have hP0 : 0 ≤ keywordMass z W 0 := keywordMass_nonneg z W 0
  have hP1 : 0 ≤ 1 - keywordMass z W 0 := sub_nonneg.mpr (keywordMass_le_one z W 0)
  have hexp : Real.exp α ≤ Real.exp β := Real.exp_le_exp.mpr hαβ
  rw [div_le_div_iff₀ hDa hDb]
  have hdiff :
      Real.exp β * keywordMass z W 0 *
          (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) -
        Real.exp α * keywordMass z W 0 *
          (Real.exp β * keywordMass z W 0 + (1 - keywordMass z W 0)) =
        (Real.exp β - Real.exp α) * keywordMass z W 0 * (1 - keywordMass z W 0) := by
    ring
  have hnonneg :
      0 ≤ (Real.exp β - Real.exp α) * keywordMass z W 0 * (1 - keywordMass z W 0) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hexp) hP0) hP1
  linarith

/-- For a proper nonempty keyword set `W`, total keyword mass is strictly increasing in `α`. -/
theorem keywordMass_strictMono_bias (z : V → ℝ) {W : Finset V}
    (hW : W.Nonempty) (hWne : W ≠ Finset.univ) :
    StrictMono (fun α ↦ keywordMass z W α) := by
  intro α β hαβ
  dsimp only
  rw [keywordMass_eq z W α, keywordMass_eq z W β]
  have hDa : 0 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W α
  have hDb : 0 < Real.exp β * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W β
  have hP0 : 0 < keywordMass z W 0 := (keywordMass_pos_iff z W 0).mpr hW
  have hP1 : 0 < 1 - keywordMass z W 0 :=
    sub_pos.mpr ((keywordMass_lt_one_iff z W 0).mpr hWne)
  have hexp : Real.exp α < Real.exp β := Real.exp_lt_exp.mpr hαβ
  rw [div_lt_div_iff₀ hDa hDb]
  have hdiff :
      Real.exp β * keywordMass z W 0 *
          (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) -
        Real.exp α * keywordMass z W 0 *
          (Real.exp β * keywordMass z W 0 + (1 - keywordMass z W 0)) =
        (Real.exp β - Real.exp α) * keywordMass z W 0 * (1 - keywordMass z W 0) := by
    ring
  have hpos :
      0 < (Real.exp β - Real.exp α) * keywordMass z W 0 * (1 - keywordMass z W 0) :=
    mul_pos (mul_pos (sub_pos.mpr hexp) hP0) hP1
  linarith

/-- Positive bias strictly amplifies the total keyword sampling probability when `∅ ⊂ W ⊂ V`. -/
theorem keywordMass_gt_unbiased (z : V → ℝ) {W : Finset V}
    (hW : W.Nonempty) (hWne : W ≠ Finset.univ) {α : ℝ} (hα : 0 < α) :
    keywordMass z W 0 < keywordMass z W α :=
  keywordMass_strictMono_bias z hW hWne hα

/-- As the bias strength `α → +∞`, the keyword probability saturates to `1` whenever `W` is
nonempty. -/
theorem tendsto_keywordMass_atTop (z : V → ℝ) {W : Finset V} (hW : W.Nonempty) :
    Tendsto (fun α ↦ keywordMass z W α) atTop (nhds 1) := by
  have hP0pos : 0 < keywordMass z W 0 := (keywordMass_pos_iff z W 0).mpr hW
  have heq : (fun α ↦ keywordMass z W α) =
      fun α ↦ keywordMass z W 0 / (keywordMass z W 0 +
        (1 - keywordMass z W 0) * Real.exp (-α)) := by
    ext α
    rw [keywordMass_eq z W α]
    have hexp : Real.exp α ≠ 0 := (Real.exp_pos α).ne'
    have hD1 : Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) ≠ 0 :=
      (tiltDenom_pos z W α).ne'
    have hD2 : keywordMass z W 0 + (1 - keywordMass z W 0) * Real.exp (-α) ≠ 0 := by
      have h1 : 0 ≤ (1 - keywordMass z W 0) * Real.exp (-α) :=
        mul_nonneg (sub_nonneg.mpr (keywordMass_le_one z W 0)) (Real.exp_pos _).le
      linarith
    rw [Real.exp_neg]
    field_simp [hexp, hD1, hD2]
  rw [heq]
  have h0 : Tendsto (fun α : ℝ ↦ Real.exp (-α)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hden : Tendsto (fun α : ℝ ↦ keywordMass z W 0 + (1 - keywordMass z W 0) * Real.exp (-α))
      atTop (nhds (keywordMass z W 0 + (1 - keywordMass z W 0) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  have hdiv : Tendsto
      (fun α : ℝ ↦ keywordMass z W 0 /
        (keywordMass z W 0 + (1 - keywordMass z W 0) * Real.exp (-α)))
      atTop (nhds (keywordMass z W 0 / (keywordMass z W 0 + (1 - keywordMass z W 0) * 0))) :=
    tendsto_const_nhds.div hden (by simpa using hP0pos.ne')
  simpa [div_self hP0pos.ne'] using hdiv

/-! ### Within-Partition Conditional Ratio Invariance & Uniform-Logit Specialization -/

/-- Within the keyword set `W`, relative token probabilities are completely invariant to `α`:
`p_α(w₁) / p_α(w₂) = p_0(w₁) / p_0(w₂) = exp(z w₁ - z w₂)` (`main.tex:185`). -/
theorem biasedSoftmax_div_of_mem (z : V → ℝ) {W : Finset V} (α : ℝ)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    biasedSoftmax z W α w₁ / biasedSoftmax z W α w₂ = Real.exp (z w₁ - z w₂) := by
  have hZne : (∑ v : V, Real.exp (biasedLogit z W α v)) ≠ 0 :=
    (sum_exp_pos (biasedLogit z W α)).ne'
  rw [biasedSoftmax_eq_exp_div, biasedSoftmax_eq_exp_div,
    biasedLogit_of_mem z α hw₁, biasedLogit_of_mem z α hw₂,
    div_div_div_cancel_right₀ hZne, ← Real.exp_sub]
  congr 1
  ring

/-- Within the non-keyword set `Wᶜ`, relative token probabilities are completely invariant to `α`:
`p_α(w₁) / p_α(w₂) = exp(z w₁ - z w₂)`. -/
theorem biasedSoftmax_div_of_notMem (z : V → ℝ) {W : Finset V} (α : ℝ)
    {w₁ w₂ : V} (hw₁ : w₁ ∉ W) (hw₂ : w₂ ∉ W) :
    biasedSoftmax z W α w₁ / biasedSoftmax z W α w₂ = Real.exp (z w₁ - z w₂) := by
  have hZne : (∑ v : V, Real.exp (biasedLogit z W α v)) ≠ 0 :=
    (sum_exp_pos (biasedLogit z W α)).ne'
  rw [biasedSoftmax_eq_exp_div, biasedSoftmax_eq_exp_div,
    biasedLogit_of_notMem z α hw₁, biasedLogit_of_notMem z α hw₂,
    div_div_div_cancel_right₀ hZne, ← Real.exp_sub]

/-- Across the keyword boundary (`w₁ ∈ W`, `w₂ ∉ W`), the relative probability ratio scales by
exactly `exp α`. -/
theorem biasedSoftmax_div_of_mem_notMem (z : V → ℝ) {W : Finset V} (α : ℝ)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∉ W) :
    biasedSoftmax z W α w₁ / biasedSoftmax z W α w₂ =
      Real.exp α * (biasedSoftmax z W 0 w₁ / biasedSoftmax z W 0 w₂) := by
  have hDne : (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) ≠ 0 :=
    (tiltDenom_pos z W α).ne'
  rw [biasedSoftmax_of_mem z α hw₁, biasedSoftmax_of_notMem z α hw₂,
    div_div_div_cancel_right₀ hDne, mul_div_assoc]

/-- Under constant (uniform) logits, the unbiased keyword mass equals the selection ratio
`δ = |W| / |V|` (Eq. (4), `main.tex:172`). -/
theorem keywordMass_const_zero (c : ℝ) (W : Finset V) :
    keywordMass (fun _ : V ↦ c) W 0 = (keywordRatio W : ℝ) := by
  rw [keywordMass_eq_sum, keywordRatio_coe]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := V)
  have hexp : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  have hterm : ∀ w : V, biasedSoftmax (fun _ : V ↦ c) W 0 w = (Fintype.card V : ℝ)⁻¹ := by
    intro w
    rw [biasedSoftmax_eq_exp_div, biasedLogit_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hexp, hcard]
  simp [hterm, div_eq_mul_inv]

/-- Under constant logits and bias `α`, the keyword probability equals
`e^α δ / (e^α δ + (1 - δ))`. -/
theorem keywordMass_const (c : ℝ) (W : Finset V) (α : ℝ) :
    keywordMass (fun _ : V ↦ c) W α =
      Real.exp α * (keywordRatio W : ℝ) /
        (Real.exp α * (keywordRatio W : ℝ) + (1 - (keywordRatio W : ℝ))) := by
  rw [keywordMass_eq, keywordMass_const_zero]

/-! ### Secrecy: Exact KL Divergence & Total Variation Distance (`main.tex:126, 316-318`) -/

/-- Exact KL divergence between the biased and unbiased softmax distributions (`main.tex:126`):
`D_KL(P_α ‖ P_0) = α P_α(W) - log(e^α P_0(W) + (1 - P_0(W)))`. -/
theorem toReal_klDiv_biasedSoftmaxPMF [MeasurableSpace V] [MeasurableSingletonClass V]
    (z : V → ℝ) (W : Finset V) (α : ℝ) :
    (InformationTheory.klDiv (biasedSoftmaxPMF z W α).toMeasure
        (biasedSoftmaxPMF z W 0).toMeasure).toReal =
      α * keywordMass z W α -
        Real.log (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
  have hsupp : (biasedSoftmaxPMF z W α).support ⊆ (biasedSoftmaxPMF z W 0).support := by
    intro w _
    exact mem_support_biasedSoftmaxPMF z W 0 w
  rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp]
  have hDpos : 0 < Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) :=
    tiltDenom_pos z W α
  rw [← Finset.sum_add_sum_compl W]
  have hW : ∑ w ∈ W,
      (biasedSoftmaxPMF z W α w).toReal *
        Real.log ((biasedSoftmaxPMF z W α w).toReal / (biasedSoftmaxPMF z W 0 w).toReal) =
      keywordMass z W α *
        (α - Real.log (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0))) := by
    rw [keywordMass_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [biasedSoftmaxPMF_toReal, biasedSoftmaxPMF_toReal, biasedSoftmax_of_mem z α hw]
    have hp0 : biasedSoftmax z W 0 w ≠ 0 := (biasedSoftmax_pos z W 0 w).ne'
    have hratio :
        Real.exp α * biasedSoftmax z W 0 w /
            (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) /
          biasedSoftmax z W 0 w =
          Real.exp α / (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
      field_simp [hp0, hDpos.ne']
    rw [hratio, Real.log_div (Real.exp_pos α).ne' hDpos.ne', Real.log_exp]
  have hWc : ∑ w ∈ Wᶜ,
      (biasedSoftmaxPMF z W α w).toReal *
        Real.log ((biasedSoftmaxPMF z W α w).toReal / (biasedSoftmaxPMF z W 0 w).toReal) =
      (1 - keywordMass z W α) *
        (-Real.log (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0))) := by
    rw [← sum_compl_biasedSoftmax z W α, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [biasedSoftmaxPMF_toReal, biasedSoftmaxPMF_toReal,
      biasedSoftmax_of_notMem z α (Finset.mem_compl.mp hw)]
    have hp0 : biasedSoftmax z W 0 w ≠ 0 := (biasedSoftmax_pos z W 0 w).ne'
    have hratio :
        biasedSoftmax z W 0 w / (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) /
          biasedSoftmax z W 0 w =
          1 / (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
      field_simp [hp0, hDpos.ne']
    rw [hratio, Real.log_div one_ne_zero hDpos.ne', Real.log_one, zero_sub]
  rw [hW, hWc]
  ring

/-- Upper bound on per-token KL divergence: for `α ≥ 0`, `D_KL(P_α ‖ P_0) ≤ α`. -/
theorem toReal_klDiv_biasedSoftmaxPMF_le [MeasurableSpace V] [MeasurableSingletonClass V]
    (z : V → ℝ) (W : Finset V) {α : ℝ} (hα : 0 ≤ α) :
    (InformationTheory.klDiv (biasedSoftmaxPMF z W α).toMeasure
        (biasedSoftmaxPMF z W 0).toMeasure).toReal ≤ α := by
  rw [toReal_klDiv_biasedSoftmaxPMF]
  have hP0 : 0 ≤ keywordMass z W 0 := keywordMass_nonneg z W 0
  have hPα : keywordMass z W α ≤ 1 := keywordMass_le_one z W α
  have hDge : 1 ≤ Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0) := by
    have hexp : 1 ≤ Real.exp α := Real.one_le_exp hα
    nlinarith
  have hlog : 0 ≤ Real.log (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) :=
    Real.log_nonneg hDge
  nlinarith

/-- Exact total-variation statistical distance between the biased and unbiased softmax
distributions for `α ≥ 0`: `TV(P_α, P_0) = P_α(W) - P_0(W)`. -/
theorem dist_biasedSoftmaxPMF_eq (z : V → ℝ) (W : Finset V) {α : ℝ} (hα : 0 ≤ α) :
    dist (biasedSoftmaxPMF z W α) (biasedSoftmaxPMF z W 0) =
      keywordMass z W α - keywordMass z W 0 := by
  rw [Cslib.Probability.PMF.dist_eq]
  rw [← Finset.sum_add_sum_compl W]
  have hW : ∑ w ∈ W, |(biasedSoftmaxPMF z W α w).toReal - (biasedSoftmaxPMF z W 0 w).toReal| =
      keywordMass z W α - keywordMass z W 0 := by
    calc
      ∑ w ∈ W, |(biasedSoftmaxPMF z W α w).toReal - (biasedSoftmaxPMF z W 0 w).toReal| =
          ∑ w ∈ W, (biasedSoftmax z W α w - biasedSoftmax z W 0 w) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [biasedSoftmaxPMF_toReal, biasedSoftmaxPMF_toReal,
          abs_of_nonneg (sub_nonneg.mpr (biasedSoftmax_ge_unbiased_of_mem z hα hw))]
      _ = keywordMass z W α - keywordMass z W 0 := by
        rw [Finset.sum_sub_distrib, ← keywordMass_eq_sum, ← keywordMass_eq_sum]
  have hWc : ∑ w ∈ Wᶜ, |(biasedSoftmaxPMF z W α w).toReal - (biasedSoftmaxPMF z W 0 w).toReal| =
      keywordMass z W α - keywordMass z W 0 := by
    calc
      ∑ w ∈ Wᶜ, |(biasedSoftmaxPMF z W α w).toReal - (biasedSoftmaxPMF z W 0 w).toReal| =
          ∑ w ∈ Wᶜ, (biasedSoftmax z W 0 w - biasedSoftmax z W α w) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [biasedSoftmaxPMF_toReal, biasedSoftmaxPMF_toReal,
          abs_of_nonpos (sub_nonpos.mpr
            (biasedSoftmax_le_unbiased_of_notMem z hα (Finset.mem_compl.mp hw))), neg_sub]
      _ = (1 - keywordMass z W 0) - (1 - keywordMass z W α) := by
        rw [Finset.sum_sub_distrib, sum_compl_biasedSoftmax, sum_compl_biasedSoftmax]
      _ = keywordMass z W α - keywordMass z W 0 := by ring
  rw [hW, hWc]
  ring

/-- Exact algebraic closed form of the total-variation secrecy deviation in terms of `α` and
`P_0(W)`: `TV(P_α, P_0) = (e^α - 1) P_0(W) (1 - P_0(W)) / (e^α P_0(W) + (1 - P_0(W)))`. -/
theorem dist_biasedSoftmaxPMF_closed_form (z : V → ℝ) (W : Finset V) {α : ℝ} (hα : 0 ≤ α) :
    dist (biasedSoftmaxPMF z W α) (biasedSoftmaxPMF z W 0) =
      (Real.exp α - 1) * keywordMass z W 0 * (1 - keywordMass z W 0) /
        (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) := by
  rw [dist_biasedSoftmaxPMF_eq z W hα, keywordMass_eq z W α]
  have hDne : (Real.exp α * keywordMass z W 0 + (1 - keywordMass z W 0)) ≠ 0 :=
    (tiltDenom_pos z W α).ne'
  field_simp [hDne]
  ring

/-- Pinsker secrecy bound: the total-variation distance between biased and unbiased token
distributions is bounded by `√(α / 2)` for `α ≥ 0`. -/
theorem dist_biasedSoftmaxPMF_le_sqrt_half_bias [MeasurableSpace V] [MeasurableSingletonClass V]
    (z : V → ℝ) (W : Finset V) {α : ℝ} (hα : 0 ≤ α) :
    dist (biasedSoftmaxPMF z W α) (biasedSoftmaxPMF z W 0) ≤ Real.sqrt (α / 2) := by
  have hsupp : (biasedSoftmaxPMF z W α).support ⊆ (biasedSoftmaxPMF z W 0).support := by
    intro w _
    exact mem_support_biasedSoftmaxPMF z W 0 w
  calc
    dist (biasedSoftmaxPMF z W α) (biasedSoftmaxPMF z W 0) ≤
        Real.sqrt ((InformationTheory.klDiv (biasedSoftmaxPMF z W α).toMeasure
          (biasedSoftmaxPMF z W 0).toMeasure).toReal / 2) :=
      Cslib.Probability.PMF.dist_le_sqrt_toReal_klDiv_div_two hsupp
    _ ≤ Real.sqrt (α / 2) := by
      gcongr
      exact toReal_klDiv_biasedSoftmaxPMF_le z W hα

end PartitionAndTilting

end Papers.arxiv_2502_18547

end
