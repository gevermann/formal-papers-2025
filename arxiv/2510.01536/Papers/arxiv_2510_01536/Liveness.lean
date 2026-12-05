module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Heydari, Alysson Bessani, Kartik
   Nayak, "QScale: Probabilistic Chained Consensus for Moderate-Scale Systems",
   arXiv:2510.01536, https://arxiv.org/abs/2510.01536. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01536.Chernoff
public import Papers.arxiv_2510_01536.PartialSyncSafety
public import Papers.arxiv_2510_01536.Propagation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Liveness Analysis of QScale under Synchrony and Partial Synchrony

This module formalizes Appendix G of `arXiv:2510.01536` (`main.tex:1438-1655`) and the
asymptotic probability-`1` liveness guarantee of Section 1 (`main.tex:172, 334`):

* **Lemma 4 (`lem:percentage:0`, `main.tex:1441-1464`)** and **Corollary 2 (`cor:percentage:0`,
  `main.tex:1466-1472`)**: lower bounds on the number of correct processes in the leader's
  first-layer random sample (`lem_percentage_0`, `cor_percentage_0`).
* **Lemma 5 (`thm:percentage`, `main.tex:1474-1537`)**: two-layer sampling bound
  `lem_percentage` (with the proof's exact threshold `a < 1 - (1 - pSample)^m` and
  `δ = 1 - a * |C| / μ`), the repaired closed-form sufficient condition
  `lem_percentage_exp_sufficient` (`a < 1 - exp(-(1 - φ) * |C| * pSample^2)`), and
  `lem_percentage_exp_direction_counterexample` witnessing the reversed inequality direction at
  `main.tex:1516`.
* **Corollary 3 (`cor:percentage`, `main.tex:1539-1560`)**: exact paper bound `cor_percentage`
  (`1 - 13 / |C| - 8 / (|C| * pSample)` for `0.6321 * |C|` candidates whenever `|C| > n / 2` and
  `pSample ≥ 2 / √n`), proved unconditionally using `chernoff_lower_tail` and
  `hoeffding_lower_tail`.
* **Lemma 6 (`lem:qc`, `main.tex:1562-1604`)** and **Corollary 4 (`cor_liveness_5`,
  `main.tex:1606-1617`)**: quorum-certificate formation bounds (`lem_qc_max`, `lem_qc`,
  `cor_liveness_5_max`, `cor_liveness_5`), paired with `lem_qc_negative_product_counterexample`.
* **Theorem 5 (Liveness, `main.tex:1619-1655`)**:
  - `thm_liveness_literal_factors_incompatible`, `thm_liveness_literal_counterexample_even`, and
    `thm_liveness_literal_counterexample_all_kappa` disprove the unclamped literal RHS of
    `main.tex:1622-1627` (whose three factors can never simultaneously be nonnegative, causing the
    RHS to exceed `1`).
  - `thm_liveness_clamped`, `thm_liveness_exact_prop` (using `thm_all_receive_exact`'s strictly
    positive matrix formula `I_1 T^3 I_n`), and `thm_liveness_general_chi_rounds` prove the sharp
    repaired `κ`-epoch commitment bounds.
  - `thm_asymptotic_liveness_prob_one` proves that across `M` independent disjoint honest-leader
    windows of length `κ + 2`, the probability of committing at least one block converges to `1`
    as `M → ∞`.

## Main definitions

* `Papers.arxiv_2510_01536.firstLayerSample`,
  `Papers.arxiv_2510_01536.secondLayerCandidates`,
  `Papers.arxiv_2510_01536.twoLayerCandidates`,
  `Papers.arxiv_2510_01536.epochVoteCount`: genuine two-layer sampling and voting `PMF`s.
* `Papers.arxiv_2510_01536.livenessEpochSuccess`,
  `Papers.arxiv_2510_01536.livenessMultiEpochDist`: `κ`-epoch liveness execution `PMF`.

## Main results

* `Papers.arxiv_2510_01536.lem_percentage_0`, `Papers.arxiv_2510_01536.cor_percentage_0`.
* `Papers.arxiv_2510_01536.lem_percentage`, `Papers.arxiv_2510_01536.cor_percentage`.
* `Papers.arxiv_2510_01536.lem_qc`, `Papers.arxiv_2510_01536.cor_liveness_5`.
* `Papers.arxiv_2510_01536.thm_liveness_literal_factors_incompatible`,
  `Papers.arxiv_2510_01536.thm_liveness_literal_counterexample_even`,
  `Papers.arxiv_2510_01536.thm_liveness_literal_counterexample_all_kappa`.
* `Papers.arxiv_2510_01536.thm_liveness_clamped`,
  `Papers.arxiv_2510_01536.thm_liveness_exact_prop`,
  `Papers.arxiv_2510_01536.thm_asymptotic_liveness_prob_one`.
-/

public section

namespace Papers.arxiv_2510_01536

open scoped unitInterval ENNReal

/-! ### Two-Layer Random Sampling and Voting Distributions -/

/-- First-layer random sample of correct processes drawn independently from `C` with probability
`pSample` (`main.tex:375-376, 1446-1448`). -/
noncomputable def firstLayerSample {P : Type*}
    (C : Finset P) (pSample : I) : PMF (Finset P) :=
  (bernoulliProduct C pSample).map fun ω =>
    (Finset.univ.filter fun i : C => ω i = true).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Second-layer candidate set: each `i ∈ C₁` independently samples each `j ∈ C` with probability
`pSample`, and `j ∈ C` becomes a candidate if selected by at least one `i ∈ C₁`
(`main.tex:1485-1488`). -/
noncomputable def secondLayerCandidates {P : Type*}
    (C C₁ : Finset P) (pSample : I) : PMF (Finset P) :=
  (bernoulliProduct (C₁ × C) pSample).map fun ω =>
    (Finset.univ.filter fun j : C => ∃ i : C₁, ω (i, j) = true).map
      ⟨Subtype.val, Subtype.val_injective⟩

/-- Combined two-layer candidate set distribution (`main.tex:1480-1488`). -/
noncomputable def twoLayerCandidates {P : Type*}
    (C : Finset P) (pSample : I) : PMF (Finset P) :=
  (firstLayerSample C pSample).bind fun C₁ => secondLayerCandidates C C₁ pSample

/-- Number of votes cast by correct candidates for an honest leader's valid proposal
(`main.tex:1572-1576`). -/
noncomputable def epochVoteCount {P : Type*}
    (C : Finset P) (pSample pVote : I) : PMF ℕ :=
  (twoLayerCandidates C pSample).bind fun C₂ =>
    (bernoulliProduct C₂ pVote).map bernoulliCount

/-- Structural reduction of `secondLayerCandidates`: given `C₁`, each correct process `j ∈ C`
independently becomes a candidate with probability `1 - (1 - pSample)^|C₁|`. -/
theorem secondLayerCandidates_eq_map {P : Type*}
    (C C₁ : Finset P) (pSample : I) :
    secondLayerCandidates C C₁ pSample =
      (bernoulliProduct C (receiveProb pSample C₁.card)).map fun hit =>
        (Finset.univ.filter fun j : C => hit j = true).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  have hcard : Fintype.card C₁ = C₁.card := Fintype.card_coe C₁
  unfold secondLayerCandidates
  have hcomp :
      (fun ω : C₁ × C → Bool =>
          (Finset.univ.filter fun j : C => ∃ i : C₁, ω (i, j) = true).map
            ⟨Subtype.val, Subtype.val_injective⟩) =
        (fun (hit : C → Bool) =>
            (Finset.univ.filter fun j : C => hit j = true).map
              ⟨Subtype.val, Subtype.val_injective⟩) ∘
          (fun (g : C → C₁ → Bool) (j : C) => decide (∃ i : C₁, g j i = true)) ∘
          (fun (ω : C₁ × C → Bool) (j : C) (i : C₁) => ω (i, j)) := by
    funext ω
    ext x
    simp
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, bernoulliProduct_prod_curry]
  have hpi_map :
      (Cslib.Probability.PMF.pi fun _ : C => bernoulliProduct C₁ pSample).map
          (fun (g : C → C₁ → Bool) (j : C) => decide (∃ i : C₁, g j i = true)) =
        Cslib.Probability.PMF.pi
          (fun _ : C => (bernoulliProduct C₁ pSample).map
            fun ω : C₁ → Bool => decide (∃ i : C₁, ω i = true)) :=
    (Cslib.Probability.PMF.pi_map (p := fun _ : C => bernoulliProduct C₁ pSample)
      (f := fun (_ : C) (ω : C₁ → Bool) => decide (∃ i : C₁, ω i = true))).symm
  rw [hpi_map]
  simp only [bernoulliProduct_anyTrue_eq_coin, hcard]
  rw [← bernoulliProduct_eq_pi]

/-! ### Lemma 4 (`lem:percentage:0`) and Corollary 2 (`cor:percentage:0`) -/

/-- Exponential first-layer tail bound (`main.tex:1455-1457`):
`Pr(|C₁| < (1 - φ) * |C| * pSample) ≤ exp (-(φ^2 * |C| * pSample / 2))`. -/
theorem lem_percentage_0_exp {P : Type*}
    (C : Finset P) (pSample : I) {φ : ℝ} (hφ : 0 ≤ φ) :
    ((firstLayerSample C pSample).toOuterMeasure
        {C₁ | (C₁.card : ℝ) < (1 - φ) * (C.card : ℝ) * (pSample : ℝ)}).toReal ≤
      Real.exp (-(φ ^ 2 * ((C.card : ℝ) * (pSample : ℝ)) / 2)) := by
  unfold firstLayerSample
  rw [PMF.toOuterMeasure_map_apply]
  have hsub :
      (fun ω : C → Bool =>
          (Finset.univ.filter fun i : C => ω i = true).map ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹'
        {C₁ | (C₁.card : ℝ) < (1 - φ) * (C.card : ℝ) * (pSample : ℝ)} ⊆
      {ω : C → Bool | (bernoulliCount ω : ℝ) ≤ (1 - φ) * ((C.card : ℝ) * (pSample : ℝ))} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.card_map,
      ← bernoulliCount_eq_card_filter] at hω
    simp only [Set.mem_ofPred_eq]
    linarith
  have hmono :
      ((bernoulliProduct C pSample).toOuterMeasure
          ((fun ω : C → Bool =>
              (Finset.univ.filter fun i : C => ω i = true).map
                ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹'
            {C₁ | (C₁.card : ℝ) < (1 - φ) * (C.card : ℝ) * (pSample : ℝ)})).toReal ≤
        ((bernoulliProduct C pSample).toOuterMeasure
          {ω : C → Bool |
            (bernoulliCount ω : ℝ) ≤ (1 - φ) * ((C.card : ℝ) * (pSample : ℝ))}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  refine hmono.trans (chernoff_lower_tail pSample ?_ hφ)
  rw [Fintype.card_coe]

/-- **Lemma 4 (`lem:percentage:0`, `main.tex:1441-1464`)**:
in a random sample where each process is included independently with probability `pSample`,
at least `(1 - φ) * |C| * pSample` correct processes are included with probability at least
`1 - 2 / (φ^2 * |C| * pSample)` (where `|C| = (1 - ε) * n` and `φ ∈ (0, 1)`). -/
theorem lem_percentage_0 {P : Type*}
    {C : Finset P} (hC : 0 < C.card) {pSample : I} (hpPos : 0 < (pSample : ℝ))
    {φ : ℝ} (hφ0 : 0 < φ) :
    1 - 2 / (φ ^ 2 * (C.card : ℝ) * (pSample : ℝ)) ≤
      ((firstLayerSample C pSample).toOuterMeasure
        {C₁ | (1 - φ) * (C.card : ℝ) * (pSample : ℝ) ≤ (C₁.card : ℝ)}).toReal := by
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (firstLayerSample C pSample)
    {C₁ : Finset P | (1 - φ) * (C.card : ℝ) * (pSample : ℝ) ≤ (C₁.card : ℝ)}
  have hcompl_eq :
      ({C₁ : Finset P | (1 - φ) * (C.card : ℝ) * (pSample : ℝ) ≤ (C₁.card : ℝ)}ᶜ) =
        {C₁ : Finset P | (C₁.card : ℝ) < (1 - φ) * (C.card : ℝ) * (pSample : ℝ)} := by
    ext C₁
    simp [not_le]
  rw [hcompl_eq] at hcomp
  have hexp := lem_percentage_0_exp C pSample hφ0.le
  have hCR : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC
  have hxPos : 0 < φ ^ 2 * ((C.card : ℝ) * (pSample : ℝ)) / 2 := by positivity
  have hinv := (exp_neg_lt_inv hxPos).le
  have halg :
      1 / (φ ^ 2 * ((C.card : ℝ) * (pSample : ℝ)) / 2) =
        2 / (φ ^ 2 * (C.card : ℝ) * (pSample : ℝ)) := by
    field_simp
  linarith

/-- **Corollary 2 (`cor:percentage:0`, `main.tex:1466-1472`)**:
specializing `lem_percentage_0` to `φ = 1 / 2`, at least `|C| * pSample / 2` correct processes
are included with probability at least `1 - 8 / (|C| * pSample)`. -/
theorem cor_percentage_0 {P : Type*}
    {C : Finset P} (hC : 0 < C.card) {pSample : I} (hpPos : 0 < (pSample : ℝ)) :
    1 - 8 / ((C.card : ℝ) * (pSample : ℝ)) ≤
      ((firstLayerSample C pSample).toOuterMeasure
        {C₁ | (C.card : ℝ) * (pSample : ℝ) / 2 ≤ (C₁.card : ℝ)}).toReal := by
  have h := lem_percentage_0 hC hpPos (φ := (1 / 2 : ℝ)) (by norm_num)
  have h1 :
      2 / ((1 / 2 : ℝ) ^ 2 * (C.card : ℝ) * (pSample : ℝ)) =
        8 / ((C.card : ℝ) * (pSample : ℝ)) := by ring
  have h2 :
      {C₁ : Finset P | (1 - (1 / 2 : ℝ)) * (C.card : ℝ) * (pSample : ℝ) ≤ (C₁.card : ℝ)} =
        {C₁ : Finset P | (C.card : ℝ) * (pSample : ℝ) / 2 ≤ (C₁.card : ℝ)} := by
    ext C₁
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hh <;> linarith
  rw [h1, h2] at h
  exact h

/-! ### Lemma 5 (`thm:percentage`, `main.tex:1474-1537`) -/

private theorem one_sub_rpow_le_receiveProb {p : I} {m : ℝ} {k : ℕ}
    (hmPos : 0 < m) (hmk : m ≤ (k : ℝ)) :
    1 - (1 - (p : ℝ)) ^ m ≤ ((receiveProb p k : I) : ℝ) := by
  rw [receiveProb_coe]
  have hle : (1 - (p : ℝ)) ^ k ≤ (1 - (p : ℝ)) ^ m := by
    rcases eq_or_lt_of_le p.2.2 with hp1 | hp1
    · have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        simp at hmk
        linarith
      rw [hp1, sub_self, zero_pow (by omega), Real.zero_rpow hmPos.ne']
    · have h1pPos : 0 < 1 - (p : ℝ) := by linarith
      have h1pLe : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 p.2.1
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge h1pPos h1pLe hmk
  linarith

/-- **Lemma 5 (`thm:percentage`, `main.tex:1474-1537`, proof hypotheses `main.tex:1495-1509`)**:
for a correct leader, letting `m = (1 - φ) * |C| * pSample` (`φ ∈ (0, 1)`),
`μ = |C| * (1 - (1 - pSample)^m)`, `0 < a < 1 - (1 - pSample)^m`, and `δ = 1 - a * |C| / μ`,
at least an `a`-fraction of correct processes become candidates with probability at least
`1 - 2 / (a * δ^2 * |C|) - 2 / (φ^2 * |C| * pSample)`. -/
theorem lem_percentage {P : Type*} [Finite P]
    {C : Finset P} (hC : 0 < C.card) {pSample : I} (hpPos : 0 < (pSample : ℝ))
    {φ a : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1) (ha0 : 0 < a)
    (haLt : a < 1 - (1 - (pSample : ℝ)) ^ ((1 - φ) * (C.card : ℝ) * (pSample : ℝ))) :
    let m : ℝ := (1 - φ) * (C.card : ℝ) * (pSample : ℝ)
    let μ : ℝ := (C.card : ℝ) * (1 - (1 - (pSample : ℝ)) ^ m)
    let δ : ℝ := 1 - a * (C.card : ℝ) / μ
    1 - 2 / (a * δ ^ 2 * (C.card : ℝ)) - 2 / (φ ^ 2 * (C.card : ℝ) * (pSample : ℝ)) ≤
      ((twoLayerCandidates C pSample).toOuterMeasure
        {C₂ | a * (C.card : ℝ) ≤ (C₂.card : ℝ)}).toReal := by
  let _ := Fintype.ofFinite P
  dsimp only
  let m : ℝ := (1 - φ) * (C.card : ℝ) * (pSample : ℝ)
  let μ : ℝ := (C.card : ℝ) * (1 - (1 - (pSample : ℝ)) ^ m)
  let δ : ℝ := 1 - a * (C.card : ℝ) / μ
  have hCR : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC
  have hmPos : 0 < m := by
    have : 0 < 1 - φ := by linarith
    positivity
  have hqPos : 0 < 1 - (1 - (pSample : ℝ)) ^ m := lt_trans ha0 haLt
  have hμPos : 0 < μ := mul_pos hCR hqPos
  have haμ : a * (C.card : ℝ) < μ := by
    calc a * (C.card : ℝ) = (C.card : ℝ) * a := mul_comm _ _
      _ < (C.card : ℝ) * (1 - (1 - (pSample : ℝ)) ^ m) := mul_lt_mul_of_pos_left haLt hCR
  have hδ0 : 0 < δ := by
    simp only [δ, sub_pos]
    exact (div_lt_one hμPos).mpr haμ
  have hδeq : (1 - δ) * μ = a * (C.card : ℝ) := by
    simp only [δ]
    field_simp [hμPos.ne']
    ring
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (twoLayerCandidates C pSample) {C₂ : Finset P | a * (C.card : ℝ) ≤ (C₂.card : ℝ)}
  have hcompl_eq :
      ({C₂ : Finset P | a * (C.card : ℝ) ≤ (C₂.card : ℝ)}ᶜ) =
        {C₂ : Finset P | (C₂.card : ℝ) < a * (C.card : ℝ)} := by
    ext C₂; simp [not_le]
  rw [hcompl_eq] at hcomp
  let pre : Set (Finset P) := {C₁ | m ≤ (C₁.card : ℝ)}
  have hstep :
      ∀ C₁ ∈ (firstLayerSample C pSample).support, C₁ ∈ pre →
        ((secondLayerCandidates C C₁ pSample).toOuterMeasure
          {C₂ | (C₂.card : ℝ) < a * (C.card : ℝ)}).toReal ≤
          2 / (a * δ ^ 2 * (C.card : ℝ)) := by
    intro C₁ _ hC₁
    rw [secondLayerCandidates_eq_map, PMF.toOuterMeasure_map_apply]
    have hmean : μ ≤ (Fintype.card C : ℝ) * ((receiveProb pSample C₁.card : I) : ℝ) := by
      rw [Fintype.card_coe]
      exact mul_le_mul_of_nonneg_left (one_sub_rpow_le_receiveProb hmPos hC₁) hCR.le
    have hsub :
        (fun hit : C → Bool =>
            (Finset.univ.filter fun j : C => hit j = true).map
              ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹'
          {C₂ | (C₂.card : ℝ) < a * (C.card : ℝ)} ⊆
        {hit : C → Bool | (bernoulliCount hit : ℝ) ≤ (1 - δ) * μ} := by
      intro hit hhit
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.card_map,
        ← bernoulliCount_eq_card_filter] at hhit
      simp only [Set.mem_ofPred_eq, hδeq]
      exact hhit.le
    have hmono :
        ((bernoulliProduct C (receiveProb pSample C₁.card)).toOuterMeasure
            ((fun hit : C → Bool =>
                (Finset.univ.filter fun j : C => hit j = true).map
                  ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹'
              {C₂ | (C₂.card : ℝ) < a * (C.card : ℝ)})).toReal ≤
          ((bernoulliProduct C (receiveProb pSample C₁.card)).toOuterMeasure
            {hit : C → Bool | (bernoulliCount hit : ℝ) ≤ (1 - δ) * μ}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)
    refine hmono.trans ((chernoff_lower_tail (receiveProb pSample C₁.card) hmean hδ0.le).trans ?_)
    have hxPos : 0 < δ ^ 2 * μ / 2 := by positivity
    have hinv := (exp_neg_lt_inv hxPos).le
    have h1 : 1 / (δ ^ 2 * μ / 2) = 2 / (δ ^ 2 * μ) := by field_simp
    have h2 : 2 / (δ ^ 2 * μ) ≤ 2 / (a * δ ^ 2 * (C.card : ℝ)) := by
      have hdenPos : 0 < a * δ ^ 2 * (C.card : ℝ) := by positivity
      have hdenLe : a * δ ^ 2 * (C.card : ℝ) ≤ δ ^ 2 * μ := by
        calc a * δ ^ 2 * (C.card : ℝ) = δ ^ 2 * (a * (C.card : ℝ)) := by ring
          _ ≤ δ ^ 2 * μ := mul_le_mul_of_nonneg_left haμ.le (sq_nonneg δ)
      exact div_le_div_of_nonneg_left (by norm_num) hdenPos hdenLe
    linarith
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (firstLayerSample C pSample) (fun C₁ => secondLayerCandidates C C₁ pSample)
    pre {C₂ | (C₂.card : ℝ) < a * (C.card : ℝ)} (by positivity) hstep
  have hpre_compl :
      ((firstLayerSample C pSample).toOuterMeasure preᶜ).toReal ≤
        2 / (φ ^ 2 * (C.card : ℝ) * (pSample : ℝ)) := by
    have h1 := lem_percentage_0 hC hpPos hφ0
    have h2 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (firstLayerSample C pSample) pre
    linarith
  unfold twoLayerCandidates at hcomp ⊢
  linarith

/-- Repaired closed-form sufficient condition for `lem_percentage`:
`a < 1 - exp (-(1 - φ) * |C| * pSample^2)` implies `a < 1 - (1 - pSample)^m` (since
`1 - p ≤ exp (-p)`), correcting the reversed denominator `1 - pSample` at `main.tex:1477, 1516`. -/
theorem lem_percentage_exp_sufficient {pSample : I} {m : ℝ} (hm : 0 ≤ m) :
    1 - Real.exp (-(m * (pSample : ℝ))) ≤ 1 - (1 - (pSample : ℝ)) ^ m := by
  have hle : (1 - (pSample : ℝ)) ^ m ≤ Real.exp (-(m * (pSample : ℝ))) := by
    rcases eq_or_lt_of_le pSample.2.2 with hp1 | hp1
    · rcases eq_or_lt_of_le hm with rfl | hmPos
      · simp
      · rw [hp1, sub_self, Real.zero_rpow hmPos.ne']
        exact (Real.exp_pos _).le
    · have h1pPos : 0 < 1 - (pSample : ℝ) := by linarith
      have hlog : Real.log (1 - (pSample : ℝ)) ≤ -(pSample : ℝ) := by
        have h := Real.log_le_sub_one_of_pos h1pPos
        linarith
      rw [Real.rpow_def_of_pos h1pPos]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hlog hm
      linarith
  linarith

/-- **Counterexample to the reversed exponential bound direction at `main.tex:1516`**:
for `p = 1 / 2` and `m = 1`, `1 - (1 - p)^m = 1 / 2 < 1 - exp (-m * p / (1 - p)) = 1 - exp (-1)`,
so `a < 1 - exp (-m * p / (1 - p))` does NOT imply `a < 1 - (1 - p)^m`. -/
theorem lem_percentage_exp_direction_counterexample :
    1 - (1 - (1 / 2 : ℝ)) ^ (1 : ℝ) <
      1 - Real.exp (-((1 : ℝ) * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)))) := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  norm_num
  linarith [hinv]

/-! ### Corollary 3 (`cor:percentage`, `main.tex:1539-1560`) -/

private theorem exp_neg_1392_lt : Real.exp (-(1392 / 1000 : ℝ)) < 2488 / 10000 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (1392 / 1000 : ℝ)) (by norm_num) 7
  have hnum :
      (402 / 100 : ℝ) <
        ∑ i ∈ Finset.range 7, (1392 / 1000 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp : (402 / 100 : ℝ) < Real.exp (1392 / 1000 : ℝ) := lt_of_lt_of_le hnum hsum
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp (1392 / 1000 : ℝ) := Real.exp_pos _
  rw [inv_lt_comm₀ hpos (by norm_num)]
  linarith

/-- **Corollary 3 (`cor:percentage`, `main.tex:1539-1560`, exact paper statement)**:
suppose `|C| > n / 2` (i.e. `ε < 1 / 2` with `|C| = (1 - ε) * n`) and `2 / √n ≤ pSample`.
Then at least a `0.6321`-fraction of correct processes become candidates to vote for a correct
leader's proposal with probability at least `1 - 13 / |C| - 8 / (|C| * pSample)`.

Proved unconditionally via `φ = 38 / 125`, first-layer Chernoff (`lem_percentage_0_exp`),
second-layer Hoeffding (`hoeffding_lower_tail`), and `exp (-u) ≤ 1 / (e * u)`. -/
theorem cor_percentage {P : Type*} [Fintype P]
    {C : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ))
    {pSample : I} (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ)) :
    1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ)) ≤
      ((twoLayerCandidates C pSample).toOuterMeasure
        {C₂ | (6321 / 10000 : ℝ) * (C.card : ℝ) ≤ (C₂.card : ℝ)}).toReal := by
  have hnPos : (0 : ℝ) < (Fintype.card P : ℝ) := by exact_mod_cast hn
  have hCPos : (0 : ℝ) < (C.card : ℝ) := by linarith
  have hsqrtPos : 0 < Real.sqrt (Fintype.card P : ℝ) := Real.sqrt_pos.mpr hnPos
  have hpPos : 0 < (pSample : ℝ) := lt_of_lt_of_le (by positivity) hp
  let φ : ℝ := 38 / 125
  have hφ0 : 0 < φ := by norm_num [φ]
  have hφ1 : φ < 1 := by norm_num [φ]
  let m : ℝ := (1 - φ) * (C.card : ℝ) * (pSample : ℝ)
  have hmPos : 0 < m := by
    have : 0 < 1 - φ := by norm_num [φ]
    positivity
  -- Step 1: c * pSample^2 > 2, hence m * pSample > 1.392.
  have hcp2 : (2 : ℝ) < (C.card : ℝ) * (pSample : ℝ) ^ 2 := by
    have hp2 : (4 : ℝ) / (Fintype.card P : ℝ) ≤ (pSample : ℝ) ^ 2 := by
      have hsq : (2 / Real.sqrt (Fintype.card P : ℝ)) ^ 2 ≤ (pSample : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp 2
      rw [div_pow, Real.sq_sqrt hnPos.le] at hsq
      norm_num at hsq
      exact hsq
    calc (2 : ℝ) = ((Fintype.card P : ℝ) / 2) * (4 / (Fintype.card P : ℝ)) := by
          field_simp [hnPos.ne']
          ring
      _ < (C.card : ℝ) * (4 / (Fintype.card P : ℝ)) :=
          mul_lt_mul_of_pos_right hC (by positivity)
      _ ≤ (C.card : ℝ) * (pSample : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hp2 hCPos.le
  have hmp : (1392 / 1000 : ℝ) < m * (pSample : ℝ) := by
    have heq : m * (pSample : ℝ) = (1 - φ) * ((C.card : ℝ) * (pSample : ℝ) ^ 2) := by
      simp only [m]; ring
    rw [heq]
    norm_num [φ]
    linarith
  -- Step 2: q_m = 1 - (1 - p)^m > 0.7512, so gap γ := 0.1191 satisfies 0.6321 ≤ q_m - γ.
  let γ : ℝ := 1191 / 10000
  have hq_gt : (7512 / 10000 : ℝ) < 1 - (1 - (pSample : ℝ)) ^ m := by
    have h1 := lem_percentage_exp_sufficient (pSample := pSample) hmPos.le
    have h2 : Real.exp (-(m * (pSample : ℝ))) < Real.exp (-(1392 / 1000 : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith [exp_neg_1392_lt]
  -- Step 3: Complement decomposition via toOuterMeasure_bind_failure_toReal_le.
  have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (twoLayerCandidates C pSample)
    {C₂ : Finset P | (6321 / 10000 : ℝ) * (C.card : ℝ) ≤ (C₂.card : ℝ)}
  have hcompl_eq :
      ({C₂ : Finset P | (6321 / 10000 : ℝ) * (C.card : ℝ) ≤ (C₂.card : ℝ)}ᶜ) =
        {C₂ : Finset P | (C₂.card : ℝ) < (6321 / 10000 : ℝ) * (C.card : ℝ)} := by
    ext C₂; simp [not_le]
  rw [hcompl_eq] at hcomp
  let pre : Set (Finset P) := {C₁ | m ≤ (C₁.card : ℝ)}
  have hstep :
      ∀ C₁ ∈ (firstLayerSample C pSample).support, C₁ ∈ pre →
        ((secondLayerCandidates C C₁ pSample).toOuterMeasure
          {C₂ | (C₂.card : ℝ) < (6321 / 10000 : ℝ) * (C.card : ℝ)}).toReal ≤
          13 / (C.card : ℝ) := by
    intro C₁ _ hC₁
    rw [secondLayerCandidates_eq_map, PMF.toOuterMeasure_map_apply]
    have hqC₁ : (6321 / 10000 : ℝ) ≤ ((receiveProb pSample C₁.card : I) : ℝ) - γ := by
      have hle := one_sub_rpow_le_receiveProb (p := pSample) hmPos hC₁
      dsimp only [γ]
      linarith [hq_gt, hle]
    have hsub :
        (fun hit : C → Bool =>
            (Finset.univ.filter fun j : C => hit j = true).map
              ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹'
          {C₂ | (C₂.card : ℝ) < (6321 / 10000 : ℝ) * (C.card : ℝ)} ⊆
        {hit : C → Bool |
          (bernoulliCount hit : ℝ) ≤
            (Fintype.card C : ℝ) * (((receiveProb pSample C₁.card : I) : ℝ) - γ)} := by
      intro hit hhit
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.card_map,
        ← bernoulliCount_eq_card_filter] at hhit
      simp only [Set.mem_ofPred_eq, Fintype.card_coe]
      have hmul : (6321 / 10000 : ℝ) * (C.card : ℝ) ≤
          (C.card : ℝ) * (((receiveProb pSample C₁.card : I) : ℝ) - γ) := by
        rw [mul_comm (6321 / 10000 : ℝ)]
        exact mul_le_mul_of_nonneg_left hqC₁ hCPos.le
      exact hhit.le.trans hmul
    have hmono :
        ((bernoulliProduct C (receiveProb pSample C₁.card)).toOuterMeasure
            ((fun hit : C → Bool =>
                (Finset.univ.filter fun j : C => hit j = true).map
                  ⟨Subtype.val, Subtype.val_injective⟩) ⁻¹'
              {C₂ | (C₂.card : ℝ) < (6321 / 10000 : ℝ) * (C.card : ℝ)})).toReal ≤
          ((bernoulliProduct C (receiveProb pSample C₁.card)).toOuterMeasure
            {hit : C → Bool |
              (bernoulliCount hit : ℝ) ≤
                (Fintype.card C : ℝ) * (((receiveProb pSample C₁.card : I) : ℝ) - γ)}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)
    refine hmono.trans
      ((hoeffding_lower_tail (receiveProb pSample C₁.card) (by positivity)).trans ?_)
    rw [Fintype.card_coe]
    have hneg : -2 * (C.card : ℝ) * γ ^ 2 = -(2 * (C.card : ℝ) * γ ^ 2) := by ring
    rw [hneg]
    have hxPos : 0 < 2 * (C.card : ℝ) * γ ^ 2 := by positivity
    refine (exp_neg_le_inv_e_mul hxPos).trans ?_
    have he := Real.exp_one_gt_d9
    have hconst : (1 : ℝ) ≤ 13 * (Real.exp 1 * (2 * γ ^ 2)) := by
      norm_num [γ]
      linarith
    rw [div_le_div_iff₀ (by positivity) hCPos]
    nlinarith
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (firstLayerSample C pSample) (fun C₁ => secondLayerCandidates C C₁ pSample)
    pre {C₂ | (C₂.card : ℝ) < (6321 / 10000 : ℝ) * (C.card : ℝ)} (by positivity) hstep
  -- Step 4: First-layer failure bound via exp (-u) ≤ 1 / (e * u) at φ = 38 / 125.
  have hpre_compl :
      ((firstLayerSample C pSample).toOuterMeasure preᶜ).toReal ≤
        8 / ((C.card : ℝ) * (pSample : ℝ)) := by
    have hceq : preᶜ = {C₁ : Finset P | (C₁.card : ℝ) < m} := by ext C₁; simp [pre, not_le]
    rw [hceq]
    refine (lem_percentage_0_exp C pSample hφ0.le).trans ?_
    have hxPos : 0 < φ ^ 2 * ((C.card : ℝ) * (pSample : ℝ)) / 2 := by positivity
    refine (exp_neg_le_inv_e_mul hxPos).trans ?_
    have he := Real.exp_one_gt_d9
    have hconst : (1 : ℝ) ≤ 8 * (Real.exp 1 * (φ ^ 2 / 2)) := by
      norm_num [φ]
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul :
        Real.exp 1 * (φ ^ 2 * ((C.card : ℝ) * (pSample : ℝ)) / 2) =
          (Real.exp 1 * (φ ^ 2 / 2)) * ((C.card : ℝ) * (pSample : ℝ)) := by ring
    rw [hmul]
    nlinarith [mul_pos hCPos hpPos]
  unfold twoLayerCandidates at hcomp ⊢
  linarith

/-! ### Lemma 6 (`lem:qc`) and Corollary 4 (`cor_liveness_5`) -/

/-- Unconditional clamped form of **Lemma 6 (`lem:qc`, `main.tex:1562-1604`)**:
with `μ = 0.6321 * |C| * pVote`, `q < μ`, and `θ = 1 - q / μ`, the leader of epoch `e` receives
at least `q` votes with probability at least
`max 0 (1 - 13 / |C| - 8 / (|C| * pSample)) * max 0 (1 - 2 / (θ^2 * μ))`. -/
theorem lem_qc_max {P : Type*} [Fintype P]
    {C : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ))
    {pSample pVote : I} (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ))
    {q : ℝ} (hq : q < (6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)) :
    let μ : ℝ := (6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)
    let θ : ℝ := 1 - q / μ
    max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
      max 0 (1 - 2 / (θ ^ 2 * μ)) ≤
      ((epochVoteCount C pSample pVote).toOuterMeasure {v | q ≤ (v : ℝ)}).toReal := by
  dsimp only
  let μ : ℝ := (6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)
  let θ : ℝ := 1 - q / μ
  have hnPos : (0 : ℝ) < (Fintype.card P : ℝ) := by exact_mod_cast hn
  have hCPos : (0 : ℝ) < (C.card : ℝ) := by linarith
  have hμPos : 0 < μ := by positivity
  have hθPos : 0 < θ := by
    simp only [θ, sub_pos]
    exact (div_lt_one hμPos).mpr hq
  have hθeq : (1 - θ) * μ = q := by
    simp only [θ]
    field_simp [hμPos.ne']
    ring
  let pre : Set (Finset P) := {C₂ | (6321 / 10000 : ℝ) * (C.card : ℝ) ≤ (C₂.card : ℝ)}
  have hpre :
      max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) ≤
        ((twoLayerCandidates C pSample).toOuterMeasure pre).toReal :=
    max_le ENNReal.toReal_nonneg (cor_percentage hn hC hp)
  have hstep :
      ∀ C₂ ∈ (twoLayerCandidates C pSample).support, C₂ ∈ pre →
        max 0 (1 - 2 / (θ ^ 2 * μ)) ≤
          (((bernoulliProduct C₂ pVote).map bernoulliCount).toOuterMeasure
            {v | q ≤ (v : ℝ)}).toReal := by
    intro C₂ _ hC₂
    refine max_le ENNReal.toReal_nonneg ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (bernoulliProduct C₂ pVote) (bernoulliCount ⁻¹' {v | q ≤ (v : ℝ)})
    have hmean : μ ≤ (Fintype.card C₂ : ℝ) * (pVote : ℝ) := by
      rw [Fintype.card_coe]
      exact mul_le_mul_of_nonneg_right hC₂ pVote.2.1
    have hsub :
        (bernoulliCount ⁻¹' {v : ℕ | q ≤ (v : ℝ)})ᶜ ⊆
          {ω : C₂ → Bool | (bernoulliCount ω : ℝ) ≤ (1 - θ) * μ} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hω
      simp only [Set.mem_ofPred_eq, hθeq]
      exact hω.le
    have hfail :
        ((bernoulliProduct C₂ pVote).toOuterMeasure
            ((bernoulliCount ⁻¹' {v : ℕ | q ≤ (v : ℝ)})ᶜ)).toReal ≤
          Real.exp (-(θ ^ 2 * μ / 2)) :=
      (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)).trans (chernoff_lower_tail pVote hmean hθPos.le)
    have hinv := (exp_neg_lt_inv (show 0 < θ ^ 2 * μ / 2 by positivity)).le
    have halg : 1 / (θ ^ 2 * μ / 2) = 2 / (θ ^ 2 * μ) := by field_simp
    linarith
  unfold epochVoteCount
  exact Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
    (twoLayerCandidates C pSample) (fun C₂ => (bernoulliProduct C₂ pVote).map bernoulliCount)
    pre {v | q ≤ (v : ℝ)} (le_max_left 0 _) hpre hstep

/-- **Lemma 6 (`lem:qc`, `main.tex:1562-1604`)**:
when at least one of the two factors is nonnegative, the exact product bound of `main.tex:1566`
holds without clamping. -/
theorem lem_qc {P : Type*} [Fintype P]
    {C : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ))
    {pSample pVote : I} (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ))
    {q : ℝ} (hq : q < (6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ))
    (hnonneg :
      0 ≤ 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ)) ∨
      0 ≤ 1 - 2 / ((1 - q / ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ))) ^ 2 *
        ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)))) :
    let μ : ℝ := (6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)
    let θ : ℝ := 1 - q / μ
    (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
      (1 - 2 / (θ ^ 2 * μ)) ≤
      ((epochVoteCount C pSample pVote).toOuterMeasure {v | q ≤ (v : ℝ)}).toReal := by
  dsimp only
  have hmax := lem_qc_max hn hC hp hpVotePos hq
  dsimp only at hmax
  set s₁ := 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))
  set s₂ := 1 - 2 / ((1 - q / ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ))) ^ 2 *
    ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)))
  have hle : s₁ * s₂ ≤ max 0 s₁ * max 0 s₂ := by
    rcases hnonneg with hs₁ | hs₂
    · rw [max_eq_right hs₁]
      exact mul_le_mul_of_nonneg_left (le_max_right 0 s₂) hs₁
    · rw [max_eq_right hs₂]
      exact mul_le_mul_of_nonneg_right (le_max_right 0 s₁) hs₂
  exact hle.trans hmax

/-- **Counterexample showing why nonnegativity is necessary in `lem_qc`** (`main.tex:1566`):
when `|C| = 20`, `pSample = 1 / 2`, `pVote = 1 / 10`, `q = 1`, both factors are negative, so
their unclamped product exceeds `1` (`> 15`), strictly above every probability. -/
theorem lem_qc_negative_product_counterexample :
    let c : ℝ := 20
    let pSample : ℝ := 1 / 2
    let pVote : ℝ := 1 / 10
    let q : ℝ := 1
    let μ : ℝ := (6321 / 10000 : ℝ) * c * pVote
    let θ : ℝ := 1 - q / μ
    q < μ ∧ 1 < (1 - 13 / c - 8 / (c * pSample)) * (1 - 2 / (θ ^ 2 * μ)) := by
  dsimp only
  constructor <;> norm_num

/-- Unconditional clamped form of **Corollary 4 (`cor_liveness_5`, `main.tex:1606-1617`)** at
`q = 0.31605 * |C| * pVote` (`= μ / 2`, `θ = 1 / 2`). -/
theorem cor_liveness_5_max {P : Type*} [Fintype P]
    {C : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ))
    {pSample pVote : I} (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ)) :
    max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
      max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) ≤
      ((epochVoteCount C pSample pVote).toOuterMeasure
        {v | (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) ≤ (v : ℝ)}).toReal := by
  have hnPos : (0 : ℝ) < (Fintype.card P : ℝ) := by exact_mod_cast hn
  have hCPos : (0 : ℝ) < (C.card : ℝ) := by linarith
  have hq :
      (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) <
        (6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) := by
    nlinarith [mul_pos hCPos hpVotePos]
  have hlem := lem_qc_max hn hC hp hpVotePos hq
  dsimp only at hlem
  have hθ :
      1 - (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) /
        ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)) = 1 / 2 := by
    have hcp : (C.card : ℝ) * (pVote : ℝ) ≠ 0 := (mul_pos hCPos hpVotePos).ne'
    field_simp [hcp]
    norm_num
  rw [hθ] at hlem
  have hfactor :
      1 - 13 / ((C.card : ℝ) * (pVote : ℝ)) ≤
        1 - 2 / ((1 / 2 : ℝ) ^ 2 * ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ))) := by
    have hcpPos : 0 < (C.card : ℝ) * (pVote : ℝ) := mul_pos hCPos hpVotePos
    have hfrac :
        2 / ((1 / 2 : ℝ) ^ 2 * ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ))) =
          (80000 / 6321 : ℝ) / ((C.card : ℝ) * (pVote : ℝ)) := by
      field_simp [hcpPos.ne']
      ring
    rw [hfrac]
    have h13 : (80000 / 6321 : ℝ) ≤ 13 := by norm_num
    have hdiv := div_le_div_of_nonneg_right h13 hcpPos.le
    linarith
  have hmax_le :
      max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) ≤
        max 0 (1 - 2 / ((1 / 2 : ℝ) ^ 2 * ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)))) :=
    max_le_max_left 0 hfactor
  calc max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
          max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ)))
      = max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
          max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) := mul_comm _ _
    _ ≤ max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
          max 0 (1 - 2 / ((1 / 2 : ℝ) ^ 2 *
            ((6321 / 10000 : ℝ) * (C.card : ℝ) * (pVote : ℝ)))) :=
        mul_le_mul_of_nonneg_left hmax_le (le_max_left 0 _)
    _ ≤ _ := hlem

/-- **Corollary 4 (`cor_liveness_5`, `main.tex:1606-1617`)**:
exact product form of `cor_liveness_5` under nonnegativity of at least one factor. -/
theorem cor_liveness_5 {P : Type*} [Fintype P]
    {C : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ))
    {pSample pVote : I} (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ))
    (hnonneg :
      0 ≤ 1 - 13 / ((C.card : ℝ) * (pVote : ℝ)) ∨
      0 ≤ 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) :
    (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
      (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) ≤
      ((epochVoteCount C pSample pVote).toOuterMeasure
        {v | (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) ≤ (v : ℝ)}).toReal := by
  have hmax := cor_liveness_5_max hn hC hp hpVotePos
  set s₁ := 1 - 13 / ((C.card : ℝ) * (pVote : ℝ))
  set s₂ := 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))
  have hle : s₁ * s₂ ≤ max 0 s₁ * max 0 s₂ := by
    rcases hnonneg with hs₁ | hs₂
    · rw [max_eq_right hs₁]
      exact mul_le_mul_of_nonneg_left (le_max_right 0 s₂) hs₁
    · rw [max_eq_right hs₂]
      exact mul_le_mul_of_nonneg_right (le_max_right 0 s₁) hs₂
  exact hle.trans hmax

/-! ### Theorem 5 (Liveness, `main.tex:1619-1655`): Disproofs of Unclamped Literal Formula -/

/-- The literal unclamped expression from Theorem 5 (`main.tex:1622-1627`). -/
noncomputable def literalLivenessBound (n κ : ℕ) (ε pSample pVote pProp : ℝ) : ℝ :=
  ((1 - 13 / ((1 - ε) * (n : ℝ) * pVote)) *
    (1 - 13 / ((1 - ε) * (n : ℝ)) - 8 / ((1 - ε) * (n : ℝ) * pSample)) *
    (1 - ((n - 1 : ℕ) : ℝ) / (3 * pProp))) ^ κ

/-- **Structural incompatibility of the three unclamped factors in Theorem 5
(`main.tex:1622-1627`)**:
no valid system parameters (`n ≥ 1`, `ε ∈ [0, 1)`, `pSample, pVote, pProp ∈ (0, 1]`) can make all
three factors simultaneously nonnegative (`Factor 2 ≥ 0` forces `n ≥ 21`, while `Factor 3 ≥ 0`
forces `n ≤ 4`). -/
theorem thm_liveness_literal_factors_incompatible {n : ℕ} (hn : 1 ≤ n)
    {ε pSample pVote pProp : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hpS0 : 0 < pSample) (hpS1 : pSample ≤ 1)
    (hpP0 : 0 < pProp) (hpP1 : pProp ≤ 1) :
    ¬ (0 ≤ 1 - 13 / ((1 - ε) * (n : ℝ) * pVote) ∧
       0 ≤ 1 - 13 / ((1 - ε) * (n : ℝ)) - 8 / ((1 - ε) * (n : ℝ) * pSample) ∧
       0 ≤ 1 - ((n - 1 : ℕ) : ℝ) / (3 * pProp)) := by
  rintro ⟨_, h2, h3⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1εPos : 0 < 1 - ε := by linarith
  have hcPos : 0 < (1 - ε) * (n : ℝ) := mul_pos h1εPos hnPos
  have h8 : 8 / ((1 - ε) * (n : ℝ)) ≤ 8 / ((1 - ε) * (n : ℝ) * pSample) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have h21 : (21 : ℝ) ≤ (1 - ε) * (n : ℝ) := by
    have hsum : 21 / ((1 - ε) * (n : ℝ)) ≤ 1 := by
      have : 13 / ((1 - ε) * (n : ℝ)) + 8 / ((1 - ε) * (n : ℝ)) =
          21 / ((1 - ε) * (n : ℝ)) := by ring
      linarith
    exact (div_le_one hcPos).mp hsum
  have hn21 : (21 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn4 : ((n - 1 : ℕ) : ℝ) ≤ 3 := by
    have hdiv : ((n - 1 : ℕ) : ℝ) / (3 * pProp) ≤ 1 := by linarith
    have hle := (div_le_one (show 0 < 3 * pProp by positivity)).mp hdiv
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  linarith

/-- **Counterexample to the literal unclamped Theorem 5 (`main.tex:1619-1628`) at `κ = 2`**:
for valid parameters `n = 100`, `ε = 0`, `pSample = pVote = pProp = 1 / 2` (satisfying
`pSample ≥ 2 / √100`), the literal RHS equals `(-34.151)^2 > 1166 > 1`, exceeding every
probability. -/
theorem thm_liveness_literal_counterexample_even :
    2 / Real.sqrt (100 : ℝ) ≤ (1 / 2 : ℝ) ∧
    1 < literalLivenessBound 100 2 0 (1 / 2) (1 / 2) (1 / 2) := by
  constructor
  · have hsqrt : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  · unfold literalLivenessBound
    norm_num

/-- **Counterexample to the literal unclamped Theorem 5 (`main.tex:1619-1628`) for EVERY `κ ≥ 1`**:
for `n = 3`, `ε = 0`, `pSample = pVote = pProp = 1` (with `2 / √3 > 1`, or simply `pSample = 1`),
the literal product is `(-10 / 3) * (-6) * (1 / 3) = 20 / 3 > 1`, so for every `κ ≥ 1` the literal
RHS equals `(20 / 3)^κ > 1`, exceeding every probability. -/
theorem thm_liveness_literal_counterexample_all_kappa {κ : ℕ} (hκ : 1 ≤ κ) :
    1 < literalLivenessBound 3 κ 0 1 1 1 := by
  unfold literalLivenessBound
  have hbase :
      (1 - 13 / ((1 - (0 : ℝ)) * ((3 : ℕ) : ℝ) * 1)) *
        (1 - 13 / ((1 - (0 : ℝ)) * ((3 : ℕ) : ℝ)) - 8 / ((1 - (0 : ℝ)) * ((3 : ℕ) : ℝ) * 1)) *
        (1 - ((3 - 1 : ℕ) : ℝ) / (3 * 1)) = 20 / 3 := by
    norm_num
  rw [hbase]
  exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 20 / 3) (by omega)

/-! ### Repaired `κ`-Epoch Liveness Theorems and Asymptotic Probability-`1` Liveness -/

/-- One epoch of liveness progress: independent `r`-round propagation from initial holder set
`H₀` succeeds (`H = Finset.univ`) AND honest-leader certification collects at least
`q = 0.31605 * |C| * pVote` votes (`main.tex:1630-1647`). -/
noncomputable def livenessEpochSuccess {P : Type*} [Fintype P] [DecidableEq P]
    (C H₀ : Finset P) (r : ℕ) (pSample pVote pProp : I) : PMF Bool :=
  ((propMarkovChain pProp ^ r) H₀).bind fun H =>
    (epochVoteCount C pSample pVote).map fun v : ℕ =>
      decide (H = Finset.univ ∧ (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) ≤ (v : ℝ))

/-- `κ` consecutive independent liveness epochs (`main.tex:1619-1654`), built via
`Cslib.Probability.PMF.pi`. -/
noncomputable def livenessMultiEpochDist {P : Type*} [Fintype P] [DecidableEq P]
    (κ : ℕ) (C H₀ : Finset P) (r : ℕ) (pSample pVote pProp : I) :
    PMF (Fin κ → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin κ => livenessEpochSuccess C H₀ r pSample pVote pProp

/-- Exact factorization of one epoch's liveness success probability into propagation probability
times quorum-certificate formation probability. -/
theorem livenessEpochSuccess_prob_eq_mul {P : Type*} [Fintype P] [DecidableEq P]
    (C H₀ : Finset P) (r : ℕ) (pSample pVote pProp : I) :
    ((livenessEpochSuccess C H₀ r pSample pVote pProp).toOuterMeasure {true}).toReal =
      (((propMarkovChain pProp ^ r) H₀).toOuterMeasure {H | H = Finset.univ}).toReal *
        ((epochVoteCount C pSample pVote).toOuterMeasure
          {v | (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) ≤ (v : ℝ)}).toReal := by
  classical
  unfold livenessEpochSuccess
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  trans ∑ H : Finset P,
      (if H ∈ {H : Finset P | H = Finset.univ} then
          (((propMarkovChain pProp ^ r) H₀) H).toReal else 0) *
        ((epochVoteCount C pSample pVote).toOuterMeasure
          {v | (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) ≤ (v : ℝ)}).toReal
  · refine Finset.sum_congr rfl fun H _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hH : H = Finset.univ
    · have hmem : H ∈ {H : Finset P | H = Finset.univ} := hH
      rw [ite_eq_left hmem]
      have hpre :
          (fun v : ℕ => decide (H = Finset.univ ∧
              (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) ≤ (v : ℝ))) ⁻¹' {true} =
            {v : ℕ | (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) ≤ (v : ℝ)} := by
        ext v; simp [hH]
      rw [hpre]
    · have hmem : H ∉ {H : Finset P | H = Finset.univ} := hH
      rw [ite_eq_right hmem, zero_mul]
      have hempty :
          (fun v : ℕ => decide (H = Finset.univ ∧
              (31605 / 100000 : ℝ) * (C.card : ℝ) * (pVote : ℝ) ≤ (v : ℝ))) ⁻¹' {true} = ∅ := by
        ext v; simp [hH]
      rw [hempty]
      simp
  · rw [← Finset.sum_mul]
    congr 1
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun H _ => ?_
    split_ifs <;> rfl

/-- **Repaired Theorem 5 (clamped closed-form bound, `main.tex:1619-1655`)**:
across `κ` epochs (each propagating for `3` rounds from `H₀` with `|H₀| ≥ 1`), committing a block
succeeds with probability at least the `κ`-th power of the clamped product of the three bounds. -/
theorem thm_liveness_clamped {P : Type*} [Fintype P] [DecidableEq P]
    {C H₀ : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ)) (hH₀ : 1 ≤ H₀.card)
    {pSample pVote pProp : I}
    (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ)) (hpPropPos : 0 < (pProp : ℝ)) (κ : ℕ) :
    (max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
      max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
      max 0 (1 - ((Fintype.card P - 1 : ℕ) : ℝ) / (3 * (pProp : ℝ)))) ^ κ ≤
      ((livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp).toOuterMeasure
        {ω | ∀ m : Fin κ, ω m = true}).toReal := by
  have hev :
      {ω : Fin κ → Bool | ∀ m : Fin κ, ω m = true} =
        {ω | ∀ m : Fin κ, ω m ∈ ({true} : Set Bool)} := by
    ext ω; simp
  unfold livenessMultiEpochDist
  rw [hev, toOuterMeasure_pi_piSet_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 :
      max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
        max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
        max 0 (1 - ((Fintype.card P - 1 : ℕ) : ℝ) / (3 * (pProp : ℝ))) ≤
      ((livenessEpochSuccess C H₀ 3 pSample pVote pProp).toOuterMeasure {true}).toReal := by
    rw [livenessEpochSuccess_prob_eq_mul]
    have hqc := cor_liveness_5_max hn hC hp hpVotePos
    have hprop :
        max 0 (1 - ((Fintype.card P - 1 : ℕ) : ℝ) / (3 * (pProp : ℝ))) ≤
          (((propMarkovChain pProp ^ 3) H₀).toOuterMeasure {H | H = Finset.univ}).toReal := by
      refine max_le ENNReal.toReal_nonneg ?_
      have hall := thm_all_receive (k := 3) hpPropPos (by norm_num) hH₀
      have hnum : ((Fintype.card P - H₀.card : ℕ) : ℝ) ≤ ((Fintype.card P - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_left hH₀ (Fintype.card P)
      have hdenPos : 0 < 3 * (pProp : ℝ) := by positivity
      have hdenLe : 3 * (pProp : ℝ) ≤ (3 : ℝ) * (H₀.card : ℝ) * (pProp : ℝ) := by
        have hH₀R : (1 : ℝ) ≤ (H₀.card : ℝ) := by exact_mod_cast hH₀
        nlinarith
      have hdiv := div_le_div₀ (Nat.cast_nonneg _) hnum hdenPos hdenLe
      push_cast at hall
      linarith [hall.1, hall.2]
    have hcomm :
        max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
          max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
          max 0 (1 - ((Fintype.card P - 1 : ℕ) : ℝ) / (3 * (pProp : ℝ))) =
        max 0 (1 - ((Fintype.card P - 1 : ℕ) : ℝ) / (3 * (pProp : ℝ))) *
          (max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
            max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ)))) := by ring
    rw [hcomm]
    exact mul_le_mul hprop hqc (mul_nonneg (le_max_left 0 _) (le_max_left 0 _))
      ENNReal.toReal_nonneg
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (le_max_left 0 _) (le_max_left 0 _))
    (le_max_left 0 _)) h1 κ

/-- **Repaired Theorem 5 with exact Markov propagation (`main.tex:1078, 1619-1655`)**:
replacing the negative closed-form propagation bound with the exact matrix formula `I_χ T^3 I_n`
from Theorem 2 (`thm_all_receive_exact`, matching Section D Discussion `main.tex:1078`) yields a
non-trivial, strictly positive `κ`-epoch commitment lower bound. -/
theorem thm_liveness_exact_prop {P : Type*} [Fintype P] [DecidableEq P]
    {C H₀ : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ)) (hH₀ : 1 ≤ H₀.card)
    {pSample pVote pProp : I}
    (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ)) (κ : ℕ) :
    let exactProp :=
      dotProduct (basisVec (Fintype.card P) ⟨H₀.card - 1, card_sub_one_lt hH₀⟩)
        ((propagationTransitionMatrix (Fintype.card P) pProp ^ 3).mulVec
          (basisVec (Fintype.card P)
            ⟨Fintype.card P - 1, Nat.sub_lt hn Nat.one_pos⟩))
    (max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
      max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
      exactProp) ^ κ ≤
      ((livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp).toOuterMeasure
        {ω | ∀ m : Fin κ, ω m = true}).toReal := by
  dsimp only
  have hev :
      {ω : Fin κ → Bool | ∀ m : Fin κ, ω m = true} =
        {ω | ∀ m : Fin κ, ω m ∈ ({true} : Set Bool)} := by
    ext ω; simp
  unfold livenessMultiEpochDist
  rw [hev, toOuterMeasure_pi_piSet_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hexact := thm_all_receive_exact pProp 3 H₀ hH₀
  have h1 :
      max 0 (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
        max 0 (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
        dotProduct (basisVec (Fintype.card P) ⟨H₀.card - 1, card_sub_one_lt hH₀⟩)
          ((propagationTransitionMatrix (Fintype.card P) pProp ^ 3).mulVec
            (basisVec (Fintype.card P)
              ⟨Fintype.card P - 1, Nat.sub_lt hn Nat.one_pos⟩)) ≤
      ((livenessEpochSuccess C H₀ 3 pSample pVote pProp).toOuterMeasure {true}).toReal := by
    rw [livenessEpochSuccess_prob_eq_mul, ← hexact, mul_comm]
    exact mul_le_mul_of_nonneg_left (cor_liveness_5_max hn hC hp hpVotePos)
      ENNReal.toReal_nonneg
  have hprop0 :
      0 ≤ dotProduct (basisVec (Fintype.card P) ⟨H₀.card - 1, card_sub_one_lt hH₀⟩)
        ((propagationTransitionMatrix (Fintype.card P) pProp ^ 3).mulVec
          (basisVec (Fintype.card P)
            ⟨Fintype.card P - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
    rw [← hexact]
    exact ENNReal.toReal_nonneg
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (le_max_left 0 _) (le_max_left 0 _)) hprop0) h1 κ

/-- Unclamped closed-form Theorem 5 for general initial holder size `χ = H₀.card` and propagation
round budget `r ≥ 1`, whenever all three closed-form factors are nonnegative. -/
theorem thm_liveness_general_chi_rounds {P : Type*} [Fintype P] [DecidableEq P]
    {C H₀ : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ)) (hH₀ : 1 ≤ H₀.card)
    {r : ℕ} (hr : 1 ≤ r)
    {pSample pVote pProp : I}
    (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ)) (hpPropPos : 0 < (pProp : ℝ))
    (hs₁ : 0 ≤ 1 - 13 / ((C.card : ℝ) * (pVote : ℝ)))
    (hs₂ : 0 ≤ 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ)))
    (hs₃ : 0 ≤ 1 - ((Fintype.card P - H₀.card : ℕ) : ℝ) /
      ((r : ℝ) * (H₀.card : ℝ) * (pProp : ℝ)))
    (κ : ℕ) :
    ((1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
      (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
      (1 - ((Fintype.card P - H₀.card : ℕ) : ℝ) /
        ((r : ℝ) * (H₀.card : ℝ) * (pProp : ℝ)))) ^ κ ≤
      ((livenessMultiEpochDist κ C H₀ r pSample pVote pProp).toOuterMeasure
        {ω | ∀ m : Fin κ, ω m = true}).toReal := by
  have hev :
      {ω : Fin κ → Bool | ∀ m : Fin κ, ω m = true} =
        {ω | ∀ m : Fin κ, ω m ∈ ({true} : Set Bool)} := by
    ext ω; simp
  unfold livenessMultiEpochDist
  rw [hev, toOuterMeasure_pi_piSet_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 :
      (1 - 13 / ((C.card : ℝ) * (pVote : ℝ))) *
        (1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ))) *
        (1 - ((Fintype.card P - H₀.card : ℕ) : ℝ) /
          ((r : ℝ) * (H₀.card : ℝ) * (pProp : ℝ))) ≤
      ((livenessEpochSuccess C H₀ r pSample pVote pProp).toOuterMeasure {true}).toReal := by
    rw [livenessEpochSuccess_prob_eq_mul, mul_comm]
    have hqc := cor_liveness_5 hn hC hp hpVotePos (Or.inl hs₁)
    have hall := thm_all_receive hpPropPos hr hH₀
    exact mul_le_mul (hall.1.trans hall.2) hqc (mul_nonneg hs₁ hs₂) ENNReal.toReal_nonneg
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hs₁ hs₂) hs₃) h1 κ

/-- **Asymptotic liveness with probability `1`** (`main.tex:172, 334`):
when the single-window `κ`-epoch commitment probability is strictly positive (guaranteed by
`thm_liveness_exact_prop` + `propagation_all_receive_pos` whenever the two QC factors are positive
and `pProp > 0`), across `M` independent disjoint honest-leader windows of length `κ + 2`, the
probability of committing at least one block is at least `1 - (1 - pCommit)^M` and converges to
`1` as `M → ∞`. -/
theorem thm_asymptotic_liveness_prob_one {P : Type*} [Fintype P] [DecidableEq P]
    {C H₀ : Finset P} (hn : 0 < Fintype.card P)
    (hC : (Fintype.card P : ℝ) / 2 < (C.card : ℝ)) (hH₀ : 1 ≤ H₀.card)
    {pSample pVote pProp : I}
    (hp : 2 / Real.sqrt (Fintype.card P : ℝ) ≤ (pSample : ℝ))
    (hpVotePos : 0 < (pVote : ℝ)) (hpPropPos : 0 < (pProp : ℝ))
    (hs₁ : 0 < 1 - 13 / ((C.card : ℝ) * (pVote : ℝ)))
    (hs₂ : 0 < 1 - 13 / (C.card : ℝ) - 8 / ((C.card : ℝ) * (pSample : ℝ)))
    (κ : ℕ) :
    let windowProb : ℝ :=
      ((livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp).toOuterMeasure
        {ω | ∀ m : Fin κ, ω m = true}).toReal
    0 < windowProb ∧
    (∀ M : ℕ,
      1 - (1 - windowProb) ^ M ≤
        ((Cslib.Probability.PMF.pi fun _ : Fin M =>
            livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp).toOuterMeasure
          {W | ∃ w : Fin M, ∀ m : Fin κ, W w m = true}).toReal) ∧
    Filter.Tendsto
      (fun M : ℕ =>
        ((Cslib.Probability.PMF.pi fun _ : Fin M =>
            livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp).toOuterMeasure
          {W | ∃ w : Fin M, ∀ m : Fin κ, W w m = true}).toReal)
      Filter.atTop (nhds 1) := by
  dsimp only
  let Wdist := livenessMultiEpochDist κ C H₀ 3 pSample pVote pProp
  let good : Set (Fin κ → Bool) := {ω | ∀ m : Fin κ, ω m = true}
  let pWin : ℝ := (Wdist.toOuterMeasure good).toReal
  have hpWinPos : 0 < pWin := by
    have hpropPos := propagation_all_receive_pos hpPropPos (k := 3) (by norm_num) hH₀
    have hexact := thm_all_receive_exact pProp 3 H₀ hH₀
    have hthm := thm_liveness_exact_prop (pProp := pProp) hn hC hH₀ hp hpVotePos κ
    dsimp only at hthm
    rw [← hexact] at hthm
    rw [max_eq_right hs₁.le, max_eq_right hs₂.le] at hthm
    exact lt_of_lt_of_le (pow_pos (mul_pos (mul_pos hs₁ hs₂) hpropPos) κ) hthm
  have hpWinLe1 : pWin ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
  have hlower :
      ∀ M : ℕ,
        1 - (1 - pWin) ^ M ≤
          ((Cslib.Probability.PMF.pi fun _ : Fin M => Wdist).toOuterMeasure
            {W | ∃ w : Fin M, W w ∈ good}).toReal := by
    intro M
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.pi fun _ : Fin M => Wdist)
      {W : Fin M → Fin κ → Bool | ∃ w : Fin M, W w ∈ good}
    have hceq :
        ({W : Fin M → Fin κ → Bool | ∃ w : Fin M, W w ∈ good}ᶜ) =
          {W : Fin M → Fin κ → Bool | ∀ w : Fin M, W w ∈ goodᶜ} := by
      ext W
      simp
    rw [hceq, toOuterMeasure_pi_piSet_toReal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hcomp
    have hgc := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl Wdist good
    have hgeq : (Wdist.toOuterMeasure goodᶜ).toReal = 1 - pWin := by linarith
    rw [hgeq] at hcomp
    linarith
  refine ⟨hpWinPos, hlower, ?_⟩
  have hupper :
      ∀ M : ℕ,
        ((Cslib.Probability.PMF.pi fun _ : Fin M => Wdist).toOuterMeasure
          {W | ∃ w : Fin M, W w ∈ good}).toReal ≤ 1 := fun M =>
    (ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
  have htend0 : Filter.Tendsto (fun M : ℕ => (1 - pWin) ^ M) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have htend1 : Filter.Tendsto (fun M : ℕ => 1 - (1 - pWin) ^ M) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend1 tendsto_const_nhds hlower hupper

end Papers.arxiv_2510_01536
