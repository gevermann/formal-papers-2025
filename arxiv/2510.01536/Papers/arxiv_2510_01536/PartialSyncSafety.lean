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
public import Papers.arxiv_2510_01536.Protocol
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safety Analysis of QScale under Partial Synchrony

This module formalizes Appendix E of `arXiv:2510.01536` (`main.tex:1080-1336`):

* **Lemma 1 (`lem_psync_safety_1`, `main.tex:1095-1135`)**: `lem_psync_safety_1` bounds the
  certification probability when at most `(n + f) / 2` processes are candidates, under the sharp
  repaired inequality `0 ≤ δ ≤ 2 * q / ((n + f) * pVote) - 1`. Theorem
  `lem_psync_safety_1_literal_counterexample` refutes the reversed inequality
  `δ ≥ 2 * q / ((n + f) * pVote) - 1` printed at `main.tex:1102, 1126`.
* **Lemma 2 (`lem_psync_safety_2`, `main.tex:1137-1195`)**: `cond_inter_union_le` and
  `lem_psync_safety_2` prove the factor-`2` conditional bound for two candidate sets given
  `|C₁| ≤ (n + f) / 2 ∨ |C₂| ≤ (n + f) / 2`, together with
  `lem_psync_safety_2_literal_counterexample`.
* **Theorem 3 (`thm_psync_safety`, `main.tex:1197-1327`)**: `thm_psync_safety` proves the
  `2 ^ (κ - 1) * exp(...) ^ (κ - 1)` bound across `κ - 1` independent aligned pairs, and
  `thm_psync_safety_of_conflicting_chains` wires this directly to the deterministic quorum
  intersection and locking invariant of `Protocol.psync_conflicting_chains_small_candidate_pairs`.
* **Corollary 1 (`cor_psync_safety`, `main.tex:1329-1336`)**: `cor_psync_safety` establishes the
  asymptotic `exp (-c * (κ - 1) * (log n)^d)` decay under constant slack `δ₀ > 0` and
  `pVote ≥ c₀ * (log n)^d / n`, paired with `cor_psync_safety_zero_slack_counterexample`.

## Main definitions

* `Papers.arxiv_2510_01536.psyncSafetyBound`: single-epoch Chernoff bound
  `exp (-(δ^2 * (n + f) * pVote / (2 * (2 + δ))))`.
* `Papers.arxiv_2510_01536.DualVoteOutcome`: outcome `(C₁, C₂, X₁, X₂)` with bounded counts
  in `Fin (|P| + 1)`.
* `Papers.arxiv_2510_01536.dualVoteDist`: joint distribution of a pair of candidate sets and
  their independent vote counts.
* `Papers.arxiv_2510_01536.multiPairDualVoteDist`: product distribution over `κ - 1`
  independent aligned candidate-set pairs.

## Main results

* `Papers.arxiv_2510_01536.lem_psync_safety_1`,
  `Papers.arxiv_2510_01536.lem_psync_safety_1_literal_counterexample`.
* `Papers.arxiv_2510_01536.lem_psync_safety_2`,
  `Papers.arxiv_2510_01536.lem_psync_safety_2_literal_counterexample`.
* `Papers.arxiv_2510_01536.thm_psync_safety`,
  `Papers.arxiv_2510_01536.thm_psync_safety_of_conflicting_chains`.
* `Papers.arxiv_2510_01536.cor_psync_safety`,
  `Papers.arxiv_2510_01536.cor_psync_safety_zero_slack_counterexample`.
-/

public section

namespace Papers.arxiv_2510_01536

open scoped unitInterval ENNReal

/-! ### Single-Epoch Chernoff Bound and Lemma 1 (`lem_psync_safety_1`) -/

/-- The single-epoch Chernoff upper bound `exp (-(δ^2 * (n + f) * pVote / (2 * (2 + δ))))`
from Appendix E (`main.tex:1098-1100`). -/
noncomputable def psyncSafetyBound (n f : ℕ) (pVote δ : ℝ) : ℝ :=
  Real.exp (-(δ ^ 2 * ((n + f : ℕ) : ℝ) * pVote / (2 * (2 + δ))))

/-- `psyncSafetyBound` is strictly positive. -/
theorem psyncSafetyBound_pos (n f : ℕ) (pVote δ : ℝ) :
    0 < psyncSafetyBound n f pVote δ := by
  unfold psyncSafetyBound
  exact Real.exp_pos _

/-- **Lemma 1 (`lem_psync_safety_1`, `main.tex:1095-1135`, sharp repaired `δ` bound)**:
if at most `(n + f) / 2` processes are candidates to vote for a block, and
`0 ≤ δ ≤ 2 * q / ((n + f) * pVote) - 1`, then a quorum certificate of at least `q` votes is formed
with probability at most `exp (-(δ^2 * (n + f) * pVote / (2 * (2 + δ))))`. -/
theorem lem_psync_safety_1 {P : Type*} [Fintype P] (C : Finset P)
    {f : ℕ} (pVote : I) {q δ : ℝ}
    (hC : (C.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)
    (hμPos : 0 < ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ))
    (hδ0 : 0 ≤ δ)
    (hδLe : δ ≤ 2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1) :
    ((bernoulliProduct C pVote).toOuterMeasure
        {ω | q ≤ (bernoulliCount ω : ℝ)}).toReal ≤
      psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ := by
  let μ : ℝ := ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ) / 2
  have hmean : (Fintype.card C : ℝ) * (pVote : ℝ) ≤ μ := by
    rw [Fintype.card_coe]
    calc (C.card : ℝ) * (pVote : ℝ)
        ≤ (((Fintype.card P + f : ℕ) : ℝ) / 2) * (pVote : ℝ) :=
          mul_le_mul_of_nonneg_right hC pVote.2.1
      _ = μ := by ring
  have hq : (1 + δ) * μ ≤ q := by
    have h1 : 1 + δ ≤ 2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hμPos.le
    rw [div_mul_cancel₀ _ hμPos.ne'] at h2
    linarith [show (1 + δ) * (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) =
      2 * ((1 + δ) * μ) by simp only [μ]; ring]
  have hmono :
      ((bernoulliProduct C pVote).toOuterMeasure {ω | q ≤ (bernoulliCount ω : ℝ)}).toReal ≤
        ((bernoulliProduct C pVote).toOuterMeasure
          {ω | (1 + δ) * μ ≤ (bernoulliCount ω : ℝ)}).toReal := by
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    exact MeasureTheory.measure_mono fun ω hω => hq.trans hω
  refine hmono.trans ((chernoff_upper_tail pVote hmean hδ0).trans ?_)
  unfold psyncSafetyBound
  refine le_of_eq (congrArg Real.exp ?_)
  have h2δ : (2 + δ : ℝ) ≠ 0 := by linarith
  simp only [μ]
  field_simp [h2δ]

/-- Specialization of `lem_psync_safety_1` at exact `δ = 2 * q / ((n + f) * pVote) - 1`. -/
theorem lem_psync_safety_1_exact {P : Type*} [Fintype P] (C : Finset P)
    {f : ℕ} (pVote : I) {q : ℝ}
    (hC : (C.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)
    (hμPos : 0 < ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ))
    (hq : ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ) / 2 ≤ q) :
    ((bernoulliProduct C pVote).toOuterMeasure
        {ω | q ≤ (bernoulliCount ω : ℝ)}).toReal ≤
      psyncSafetyBound (Fintype.card P) f (pVote : ℝ)
        (2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1) := by
  have hδ0 : 0 ≤ 2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1 := by
    rw [sub_nonneg, one_le_div hμPos]
    linarith
  exact lem_psync_safety_1 C pVote hC hμPos hδ0 le_rfl

/-- **Counterexample to the literal inequality `δ ≥ 2 * q / ((n + f) * pVote) - 1`** printed in
`lem_psync_safety_1` (`main.tex:1102, 1126`):
for `P = Fin 4`, `f = 0`, `C = {0, 1}` (`|C| = (4 + 0) / 2 = 2`), `q = 2`, `pVote = 1 / 2`, and
`δ = 10 ≥ 2 * 2 / (4 * (1 / 2)) - 1 = 1`, the exact certification probability is `1 / 4`, which
strictly exceeds `exp (-(10^2 * 4 * (1/2) / (2 * (2 + 10)))) = exp (-25 / 3)`. -/
theorem lem_psync_safety_1_literal_counterexample :
    let C : Finset (Fin 4) := {0, 1}
    let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let q : ℝ := 2
    let δ : ℝ := 10
    (C.card : ℝ) ≤ ((Fintype.card (Fin 4) + 0 : ℕ) : ℝ) / 2 ∧
    2 * q / (((Fintype.card (Fin 4) + 0 : ℕ) : ℝ) * (pVote : ℝ)) - 1 ≤ δ ∧
    psyncSafetyBound (Fintype.card (Fin 4)) 0 (pVote : ℝ) δ <
      ((bernoulliProduct C pVote).toOuterMeasure {ω | q ≤ (bernoulliCount ω : ℝ)}).toReal := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  let C : Finset (Fin 4) := {0, 1}
  let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hcnt : bernoulliCount (fun _ : C => true) = 2 := by
    rw [bernoulliCount_eq_card_filter]
    decide
  have hcard : Fintype.card C = 2 := by decide
  have hprob :
      (1 / 4 : ℝ) ≤
        ((bernoulliProduct C pVote).toOuterMeasure
          {ω | (2 : ℝ) ≤ (bernoulliCount ω : ℝ)}).toReal := by
    have hmem : (fun _ : C => true) ∈ {ω : C → Bool | (2 : ℝ) ≤ (bernoulliCount ω : ℝ)} := by
      simp only [Set.mem_ofPred_eq, hcnt]
      norm_num
    have hsing :
        ((bernoulliProduct C pVote) (fun _ => true)).toReal ≤
          ((bernoulliProduct C pVote).toOuterMeasure
            {ω | (2 : ℝ) ≤ (bernoulliCount ω : ℝ)}).toReal := by
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      have h1 : (bernoulliProduct C pVote) (fun _ => true) =
          (bernoulliProduct C pVote).toOuterMeasure {fun _ => true} := by simp
      rw [h1]
      exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hmem)
    have hmass : (1 / 4 : ℝ) = ((bernoulliProduct C pVote) (fun _ => true)).toReal := by
      rw [bernoulliProduct_apply_toReal, hcnt, hcard]
      norm_num [pVote]
    exact hmass.le.trans hsing
  have hexp : psyncSafetyBound (Fintype.card (Fin 4)) 0 (1 / 2 : ℝ) 10 < 1 / 4 := by
    unfold psyncSafetyBound
    have hval :
        -((10 : ℝ) ^ 2 * ((Fintype.card (Fin 4) + 0 : ℕ) : ℝ) * (1 / 2 : ℝ) /
            (2 * (2 + 10))) = -(25 / 3 : ℝ) := by
      norm_num
    rw [hval]
    have hinv := exp_neg_lt_inv (show (0 : ℝ) < 25 / 3 by norm_num)
    linarith
  exact hexp.trans_le hprob

/-! ### Conditional Union Lemma and Lemma 2 (`lem_psync_safety_2`) -/

/-- General discrete conditional probability inequality from the proof of `lem_psync_safety_2`
(`main.tex:1157-1192`): if `Pr(A ∩ C) ≤ b * Pr(C)` and `Pr(B ∩ D) ≤ b * Pr(D)` with `0 ≤ b` and
`Pr(C ∪ D) > 0`, then `Pr(A ∩ B | C ∪ D) ≤ 2 * b`. -/
theorem cond_inter_union_le {α : Type*} (μ : PMF α) (A B C D : Set α) {b : ℝ}
    (hb : 0 ≤ b)
    (hCD : 0 < (μ.toOuterMeasure (C ∪ D)).toReal)
    (hAC : (μ.toOuterMeasure (A ∩ C)).toReal ≤ b * (μ.toOuterMeasure C).toReal)
    (hBD : (μ.toOuterMeasure (B ∩ D)).toReal ≤ b * (μ.toOuterMeasure D).toReal) :
    (μ.toOuterMeasure (A ∩ B ∩ (C ∪ D))).toReal / (μ.toOuterMeasure (C ∪ D)).toReal ≤ 2 * b := by
  have hsub : A ∩ B ∩ (C ∪ D) ⊆ (A ∩ C) ∪ (B ∩ D) := by
    rintro x ⟨⟨hxA, hxB⟩, hxC | hxD⟩
    · exact Or.inl ⟨hxA, hxC⟩
    · exact Or.inr ⟨hxB, hxD⟩
  have hnum :
      (μ.toOuterMeasure (A ∩ B ∩ (C ∪ D))).toReal ≤
        (μ.toOuterMeasure (A ∩ C)).toReal + (μ.toOuterMeasure (B ∩ D)).toReal := by
    have h1 : μ.toOuterMeasure (A ∩ B ∩ (C ∪ D)) ≤
        μ.toOuterMeasure (A ∩ C) + μ.toOuterMeasure (B ∩ D) :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
    exact ENNReal.toReal_le_add h1
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
  have hC : (μ.toOuterMeasure C).toReal ≤ (μ.toOuterMeasure (C ∪ D)).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.measure_mono Set.subset_union_left)
  have hD : (μ.toOuterMeasure D).toReal ≤ (μ.toOuterMeasure (C ∪ D)).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
      (MeasureTheory.measure_mono Set.subset_union_right)
  rw [div_le_iff₀ hCD]
  nlinarith

/-- Finite outcome carrier for a pair of candidate sets and their bounded vote counts
`(C₁, C₂, X₁, X₂)` where `X₁, X₂ ≤ |P|`. -/
abbrev DualVoteOutcome (P : Type*) [Fintype P] : Type _ :=
  Finset P × Finset P × Fin (Fintype.card P + 1) × Fin (Fintype.card P + 1)

private def boundedCount {P : Type*} [Fintype P] {C : Finset P} (ω : C → Bool) :
    Fin (Fintype.card P + 1) :=
  ⟨bernoulliCount ω, by
    rw [bernoulliCount_eq_card_filter]
    have h1 : (Finset.univ.filter fun i : C => ω i = true).card ≤ Fintype.card C :=
      Finset.card_le_univ _
    have h2 : C.card ≤ Fintype.card P := Finset.card_le_univ C
    rw [Fintype.card_coe] at h1
    omega⟩

/-- Joint distribution of a random pair of candidate sets `(C₁, C₂)` drawn from `candDist`
followed by independent vote draws on `C₁` and `C₂` with probability `pVote`. -/
noncomputable def dualVoteDist {P : Type*} [Fintype P]
    (candDist : PMF (Finset P × Finset P)) (pVote : I) :
    PMF (DualVoteOutcome P) :=
  candDist.bind fun pair =>
    (bernoulliProduct pair.1 pVote).bind fun ω₁ =>
      (bernoulliProduct pair.2 pVote).map fun ω₂ =>
        (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)

/-- Marginal probability of an event depending only on `(C₁, C₂)` under `dualVoteDist`. -/
theorem dualVoteDist_cand_prob {P : Type*} [Fintype P]
    (candDist : PMF (Finset P × Finset P)) (pVote : I)
    (E : Set (Finset P × Finset P)) :
    ((dualVoteDist candDist pVote).toOuterMeasure
        {x | (x.1, x.2.1) ∈ E}).toReal =
      (candDist.toOuterMeasure E).toReal := by
  classical
  unfold dualVoteDist
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun pair _ => ?_
  let inner : PMF (DualVoteOutcome P) :=
    (bernoulliProduct pair.1 pVote).bind fun ω₁ =>
      (bernoulliProduct pair.2 pVote).map fun ω₂ =>
        (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)
  have hinner :
      (inner.toOuterMeasure {x | (x.1, x.2.1) ∈ E}).toReal = if pair ∈ E then 1 else 0 := by
    by_cases hmem : pair ∈ E
    · simp only [hmem, ↓reduceIte]
      have hsub : inner.toOuterMeasure {x | (x.1, x.2.1) ∈ E} = 1 := by
        rw [PMF.toOuterMeasure_apply]
        have hpt :
            ∀ x : DualVoteOutcome P,
              ({x : DualVoteOutcome P | (x.1, x.2.1) ∈ E}.indicator inner) x = inner x := by
          intro x
          by_cases hx : x ∈ {x : DualVoteOutcome P | (x.1, x.2.1) ∈ E}
          · exact Set.indicator_of_mem hx _
          · rw [Set.indicator_of_notMem hx]
            symm
            rw [PMF.apply_eq_zero_iff]
            intro hsupp
            rw [PMF.mem_support_bind_iff] at hsupp
            rcases hsupp with ⟨ω₁, _, hsupp2⟩
            rw [PMF.mem_support_map_iff] at hsupp2
            rcases hsupp2 with ⟨ω₂, _, rfl⟩
            exact hx hmem
        simp_rw [hpt]
        exact inner.tsum_coe
      rw [hsub, ENNReal.toReal_one]
    · simp only [hmem, ↓reduceIte]
      have hzero : inner.toOuterMeasure {x | (x.1, x.2.1) ∈ E} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro x
        by_cases hx : x ∈ {x : DualVoteOutcome P | (x.1, x.2.1) ∈ E}
        · rw [Set.indicator_of_mem hx, PMF.apply_eq_zero_iff]
          intro hsupp
          rw [PMF.mem_support_bind_iff] at hsupp
          rcases hsupp with ⟨ω₁, _, hsupp2⟩
          rw [PMF.mem_support_map_iff] at hsupp2
          rcases hsupp2 with ⟨ω₂, _, rfl⟩
          exact hmem hx
        · exact Set.indicator_of_notMem hx _
      rw [hzero, ENNReal.toReal_zero]
  change (candDist pair).toReal * (inner.toOuterMeasure {x | (x.1, x.2.1) ∈ E}).toReal = _
  rw [hinner]
  split_ifs <;> ring

private theorem dualVoteDist_fst_inter_le {P : Type*} [Fintype P]
    (candDist : PMF (Finset P × Finset P)) {f : ℕ} (pVote : I) {q δ : ℝ}
    (hμPos : 0 < ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ))
    (hδ0 : 0 ≤ δ)
    (hδLe : δ ≤ 2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1) :
    ((dualVoteDist candDist pVote).toOuterMeasure
        ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩
          {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal ≤
      psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ *
        ((dualVoteDist candDist pVote).toOuterMeasure
          {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}).toReal := by
  classical
  let E : Set (Finset P × Finset P) :=
    {pair | (pair.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}
  have hRHS :
      ((dualVoteDist candDist pVote).toOuterMeasure
          {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}).toReal =
        (candDist.toOuterMeasure E).toReal :=
    dualVoteDist_cand_prob candDist pVote E
  rw [hRHS, Cslib.Probability.PMF.toOuterMeasure_apply_toReal candDist E, Finset.mul_sum]
  unfold dualVoteDist
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_le_sum fun pair _ => ?_
  by_cases hC : (pair.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2
  · have hmem : pair ∈ E := hC
    simp only [hmem, ↓reduceIte]
    have hinner :
        (((bernoulliProduct pair.1 pVote).bind fun ω₁ =>
            (bernoulliProduct pair.2 pVote).map fun ω₂ =>
              (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
          ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩
            {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal ≤
        ((bernoulliProduct pair.1 pVote).toOuterMeasure
          {ω₁ | q ≤ (bernoulliCount ω₁ : ℝ)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_le_sum fun ω₁ _ => ?_
      by_cases hq : q ≤ (bernoulliCount ω₁ : ℝ)
      · simp only [Set.mem_ofPred_eq, hq, ↓reduceIte]
        have hle1 :
            (((bernoulliProduct pair.2 pVote).map fun ω₂ =>
                (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
              ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩
                {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top
            (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
        calc ((bernoulliProduct pair.1 pVote) ω₁).toReal * _
            ≤ ((bernoulliProduct pair.1 pVote) ω₁).toReal * 1 :=
              mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
          _ = ((bernoulliProduct pair.1 pVote) ω₁).toReal := mul_one _
      · simp only [Set.mem_ofPred_eq, hq, ↓reduceIte]
        have hz :
            (((bernoulliProduct pair.2 pVote).map fun ω₂ =>
                (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
              ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩
                {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal = 0 := by
          rw [PMF.toOuterMeasure_map_apply]
          have hempty :
              (fun ω₂ : pair.2 → Bool => (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)) ⁻¹'
                ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩
                  {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}) = ∅ := by
            ext ω₂
            simp [boundedCount, hq]
          rw [hempty]
          simp
        rw [hz, mul_zero]
    have hbound := lem_psync_safety_1 pair.1 pVote hC hμPos hδ0 hδLe
    have hmul := mul_le_mul_of_nonneg_left (hinner.trans hbound)
      (ENNReal.toReal_nonneg (a := candDist pair))
    linarith
  · have hmem : pair ∉ E := hC
    simp only [hmem, ↓reduceIte, mul_zero]
    have hz :
        (((bernoulliProduct pair.1 pVote).bind fun ω₁ =>
            (bernoulliProduct pair.2 pVote).map fun ω₂ =>
              (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
          ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩
            {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      refine Finset.sum_eq_zero fun ω₁ _ => ?_
      have hz2 :
          (((bernoulliProduct pair.2 pVote).map fun ω₂ =>
              (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
            ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩
              {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal = 0 := by
        rw [PMF.toOuterMeasure_map_apply]
        have hempty :
            (fun ω₂ : pair.2 → Bool => (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)) ⁻¹'
              ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩
                {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}) = ∅ := by
          ext ω₂
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          exact fun h => hC h.2
        rw [hempty]
        simp
      rw [hz2, mul_zero]
    rw [hz, mul_zero]

private theorem dualVoteDist_snd_inter_le {P : Type*} [Fintype P]
    (candDist : PMF (Finset P × Finset P)) {f : ℕ} (pVote : I) {q δ : ℝ}
    (hμPos : 0 < ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ))
    (hδ0 : 0 ≤ δ)
    (hδLe : δ ≤ 2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1) :
    ((dualVoteDist candDist pVote).toOuterMeasure
        ({x | q ≤ (x.2.2.2.1 : ℝ)} ∩
          {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal ≤
      psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ *
        ((dualVoteDist candDist pVote).toOuterMeasure
          {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}).toReal := by
  classical
  let E : Set (Finset P × Finset P) :=
    {pair | (pair.2.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}
  have hRHS :
      ((dualVoteDist candDist pVote).toOuterMeasure
          {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}).toReal =
        (candDist.toOuterMeasure E).toReal :=
    dualVoteDist_cand_prob candDist pVote E
  rw [hRHS, Cslib.Probability.PMF.toOuterMeasure_apply_toReal candDist E, Finset.mul_sum]
  unfold dualVoteDist
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  refine Finset.sum_le_sum fun pair _ => ?_
  by_cases hC : (pair.2.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2
  · have hmem : pair ∈ E := hC
    simp only [hmem, ↓reduceIte]
    have hinner :
        (((bernoulliProduct pair.1 pVote).bind fun ω₁ =>
            (bernoulliProduct pair.2 pVote).map fun ω₂ =>
              (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
          ({x | q ≤ (x.2.2.2.1 : ℝ)} ∩
            {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal ≤
        ((bernoulliProduct pair.2 pVote).toOuterMeasure
          {ω₂ | q ≤ (bernoulliCount ω₂ : ℝ)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      have htot :
          (∑ ω₁ : pair.1 → Bool, ((bernoulliProduct pair.1 pVote) ω₁).toReal) = 1 := by
        rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
        have h1 : (∑ ω₁ : pair.1 → Bool, (bernoulliProduct pair.1 pVote) ω₁) = 1 := by
          simpa only [tsum_fintype] using (bernoulliProduct pair.1 pVote).tsum_coe
        rw [h1, ENNReal.toReal_one]
      apply le_of_eq
      calc ∑ ω₁ : pair.1 → Bool,
              ((bernoulliProduct pair.1 pVote) ω₁).toReal *
                (((bernoulliProduct pair.2 pVote).map fun ω₂ =>
                  (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
                  ({x | q ≤ (x.2.2.2.1 : ℝ)} ∩
                    {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal
          = ∑ ω₁ : pair.1 → Bool,
              ((bernoulliProduct pair.1 pVote) ω₁).toReal *
                ((bernoulliProduct pair.2 pVote).toOuterMeasure
                  {ω₂ | q ≤ (bernoulliCount ω₂ : ℝ)}).toReal := by
            refine Finset.sum_congr rfl fun ω₁ _ => ?_
            congr 1
            rw [PMF.toOuterMeasure_map_apply]
            have hev :
                (fun ω₂ : pair.2 → Bool =>
                    (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)) ⁻¹'
                  ({x | q ≤ (x.2.2.2.1 : ℝ)} ∩
                    {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}) =
                {ω₂ | q ≤ (bernoulliCount ω₂ : ℝ)} := by
              ext ω₂
              simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, boundedCount]
              exact ⟨fun h => h.1, fun h => ⟨h, hC⟩⟩
            rw [hev]
        _ = (∑ ω₁ : pair.1 → Bool, ((bernoulliProduct pair.1 pVote) ω₁).toReal) *
              ((bernoulliProduct pair.2 pVote).toOuterMeasure
                {ω₂ | q ≤ (bernoulliCount ω₂ : ℝ)}).toReal := (Finset.sum_mul _ _ _).symm
        _ = ((bernoulliProduct pair.2 pVote).toOuterMeasure
              {ω₂ | q ≤ (bernoulliCount ω₂ : ℝ)}).toReal := by rw [htot, one_mul]
    have hbound := lem_psync_safety_1 pair.2 pVote hC hμPos hδ0 hδLe
    have hmul := mul_le_mul_of_nonneg_left (hinner.trans hbound)
      (ENNReal.toReal_nonneg (a := candDist pair))
    linarith
  · have hmem : pair ∉ E := hC
    simp only [hmem, ↓reduceIte, mul_zero]
    have hz :
        (((bernoulliProduct pair.1 pVote).bind fun ω₁ =>
            (bernoulliProduct pair.2 pVote).map fun ω₂ =>
              (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
          ({x | q ≤ (x.2.2.2.1 : ℝ)} ∩
            {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
      refine Finset.sum_eq_zero fun ω₁ _ => ?_
      have hz2 :
          (((bernoulliProduct pair.2 pVote).map fun ω₂ =>
              (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)).toOuterMeasure
            ({x | q ≤ (x.2.2.2.1 : ℝ)} ∩
              {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal = 0 := by
        rw [PMF.toOuterMeasure_map_apply]
        have hempty :
            (fun ω₂ : pair.2 → Bool => (pair.1, pair.2, boundedCount ω₁, boundedCount ω₂)) ⁻¹'
              ({x | q ≤ (x.2.2.2.1 : ℝ)} ∩
                {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}) = ∅ := by
          ext ω₂
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          exact fun h => hC h.2
        rw [hempty]
        simp
      rw [hz2, mul_zero]
    rw [hz, mul_zero]

/-- **Lemma 2 (`lem_psync_safety_2`, `main.tex:1137-1195`, sharp repaired `δ` bound)**:
conditioned on at least one of the two candidate sets `(C₁, C₂)` having size at most `(n + f) / 2`
(assumed to have positive probability), both blocks receive quorum certificates (at least `q`
votes each) with conditional probability at most
`2 * exp (-(δ^2 * (n + f) * pVote / (2 * (2 + δ))))`. -/
theorem lem_psync_safety_2 {P : Type*} [Fintype P]
    (candDist : PMF (Finset P × Finset P)) {f : ℕ} (pVote : I) {q δ : ℝ}
    (hμPos : 0 < ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ))
    (hδ0 : 0 ≤ δ)
    (hδLe : δ ≤ 2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1)
    (hCD :
      0 < ((dualVoteDist candDist pVote).toOuterMeasure
        ({x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2} ∪
          {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal) :
    ((dualVoteDist candDist pVote).toOuterMeasure
        ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩ {x | q ≤ (x.2.2.2.1 : ℝ)} ∩
          ({x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2} ∪
            {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}))).toReal /
      ((dualVoteDist candDist pVote).toOuterMeasure
        ({x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2} ∪
          {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal ≤
      2 * psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ :=
  cond_inter_union_le (dualVoteDist candDist pVote)
    {x | q ≤ (x.2.2.1.1 : ℝ)} {x | q ≤ (x.2.2.2.1 : ℝ)}
    {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}
    {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}
    (psyncSafetyBound_pos _ _ _ _).le hCD
    (dualVoteDist_fst_inter_le candDist pVote hμPos hδ0 hδLe)
    (dualVoteDist_snd_inter_le candDist pVote hμPos hδ0 hδLe)

/-- **Counterexample to the literal inequality `δ ≥ 2 * q / ((n + f) * pVote) - 1`** in
`lem_psync_safety_2` (`main.tex:1143, 1194`):
for `P = Fin 4`, `f = 0`, deterministic `C₁ = C₂ = {0, 1}`, `q = 2`, `pVote = 1 / 2`, and `δ = 10`,
both blocks are certified with exact probability `1 / 16`, exceeding `2 * exp (-25 / 3)`. -/
theorem lem_psync_safety_2_literal_counterexample :
    let C : Finset (Fin 4) := {0, 1}
    let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let q : ℝ := 2
    let δ : ℝ := 10
    2 * q / (((Fintype.card (Fin 4) + 0 : ℕ) : ℝ) * (pVote : ℝ)) - 1 ≤ δ ∧
    2 * psyncSafetyBound (Fintype.card (Fin 4)) 0 (pVote : ℝ) δ <
      ((dualVoteDist (PMF.pure (C, C)) pVote).toOuterMeasure
        ({x | q ≤ (x.2.2.1.1 : ℝ)} ∩ {x | q ≤ (x.2.2.2.1 : ℝ)})).toReal := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  let C : Finset (Fin 4) := {0, 1}
  let pVote : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let twoFin : Fin (Fintype.card (Fin 4) + 1) := ⟨2, by decide⟩
  have hcnt : bernoulliCount (fun _ : C => true) = 2 := by
    rw [bernoulliCount_eq_card_filter]
    decide
  have hbc : boundedCount (fun _ : C => true) = twoFin := Fin.ext hcnt
  have hcard : Fintype.card C = 2 := by decide
  have hprob :
      (1 / 16 : ℝ) ≤
        ((dualVoteDist (PMF.pure (C, C)) pVote).toOuterMeasure
          ({x | (2 : ℝ) ≤ (x.2.2.1.1 : ℝ)} ∩ {x | (2 : ℝ) ≤ (x.2.2.2.1 : ℝ)})).toReal := by
    have hpt :
        ((dualVoteDist (PMF.pure (C, C)) pVote) (C, C, twoFin, twoFin)).toReal ≤
          ((dualVoteDist (PMF.pure (C, C)) pVote).toOuterMeasure
            ({x | (2 : ℝ) ≤ (x.2.2.1.1 : ℝ)} ∩ {x | (2 : ℝ) ≤ (x.2.2.2.1 : ℝ)})).toReal := by
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      have h1 :
          (dualVoteDist (PMF.pure (C, C)) pVote) (C, C, twoFin, twoFin) =
            (dualVoteDist (PMF.pure (C, C)) pVote).toOuterMeasure {(C, C, twoFin, twoFin)} := by
        simp
      rw [h1]
      exact MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr (by simp [twoFin]))
    have hmass :
        (1 / 16 : ℝ) ≤ ((dualVoteDist (PMF.pure (C, C)) pVote) (C, C, twoFin, twoFin)).toReal := by
      have h1 :
          ((bernoulliProduct C pVote) (fun _ => true) *
            (bernoulliProduct C pVote) (fun _ => true)) ≤
          (dualVoteDist (PMF.pure (C, C)) pVote) (C, C, twoFin, twoFin) := by
        unfold dualVoteDist
        rw [PMF.pure_bind, PMF.bind_apply]
        have hterm := le_tsum
          (f := fun ω₁ : C → Bool => (bernoulliProduct C pVote) ω₁ *
            ((bernoulliProduct C pVote).map fun ω₂ =>
              (C, C, boundedCount ω₁, boundedCount ω₂)) (C, C, twoFin, twoFin))
          (fun _ : C => true)
        refine le_trans ?_ hterm
        gcongr
        rw [PMF.map_apply]
        have hterm2 := le_tsum
          (f := fun ω₂ : C → Bool => if (C, C, twoFin, twoFin) =
              (C, C, boundedCount (fun _ : C => true), boundedCount ω₂)
            then (bernoulliProduct C pVote) ω₂ else 0)
          (fun _ : C => true)
        simpa [hbc] using hterm2
      have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1
      rw [ENNReal.toReal_mul, bernoulliProduct_apply_toReal, hcnt, hcard] at hreal
      norm_num [pVote] at hreal
      exact hreal
    exact hmass.trans hpt
  have hexp : 2 * psyncSafetyBound (Fintype.card (Fin 4)) 0 (1 / 2 : ℝ) 10 < 1 / 16 := by
    unfold psyncSafetyBound
    have hval :
        -((10 : ℝ) ^ 2 * ((Fintype.card (Fin 4) + 0 : ℕ) : ℝ) * (1 / 2 : ℝ) /
            (2 * (2 + 10))) = -(25 / 3 : ℝ) := by
      norm_num
    rw [hval, Real.exp_neg]
    have h3 : (32 : ℝ) < Real.exp (25 / 3 : ℝ) := by
      have h4 : (6 : ℝ) < Real.exp (25 / 6 : ℝ) := by
        have hhalf : (3 : ℝ) < Real.exp (25 / 12 : ℝ) := by
          linarith [Real.add_one_le_exp (25 / 12 : ℝ)]
        have hsq2 : Real.exp (25 / 6 : ℝ) = Real.exp (25 / 12 : ℝ) * Real.exp (25 / 12 : ℝ) := by
          rw [← Real.exp_add]; ring_nf
        nlinarith
      have hsq : Real.exp (25 / 3 : ℝ) = Real.exp (25 / 6 : ℝ) * Real.exp (25 / 6 : ℝ) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
    have hpos : (0 : ℝ) < Real.exp (25 / 3 : ℝ) := Real.exp_pos _
    have hinv : (Real.exp (25 / 3 : ℝ))⁻¹ < 1 / 32 := by
      rw [inv_lt_iff_one_lt_mul₀ hpos]
      linarith
    linarith
  exact hexp.trans_le hprob

/-! ### Theorem 3 (`thm_psync_safety`, `main.tex:1197-1327`) -/

/-- Coordinatewise product event probability under `Cslib.Probability.PMF.pi`. -/
theorem toOuterMeasure_pi_piSet_toReal {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (E : ∀ i, Set (α i)) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | ∀ i, ω i ∈ E i}).toReal =
      ∏ i : ι, ((p i).toOuterMeasure (E i)).toReal := by
  classical
  let (i : ι) := Fintype.ofFinite (α i)
  simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hall : ∀ i, ω i ∈ E i
  · have hmem : ω ∈ {ω : ∀ i, α i | ∀ i, ω i ∈ E i} := hall
    rw [ite_eq_left hmem, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [ite_eq_left (hall i)]
  · have hmem : ω ∉ {ω : ∀ i, α i | ∀ i, ω i ∈ E i} := hall
    rw [ite_eq_right hmem]
    push Not at hall
    rcases hall with ⟨i, hi⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Product distribution over `κ - 1` independent aligned pairs of candidate sets and vote counts
(`main.tex:1233-1326`), built via `Cslib.Probability.PMF.pi`. -/
noncomputable def multiPairDualVoteDist {P : Type*} [Fintype P] (κ : ℕ)
    (candDists : Fin (κ - 1) → PMF (Finset P × Finset P)) (pVote : I) :
    PMF (Fin (κ - 1) → DualVoteOutcome P) :=
  Cslib.Probability.PMF.pi fun m => dualVoteDist (candDists m) pVote

/-- **Theorem 3 (`thm_psync_safety`, `main.tex:1197-1327`, sharp repaired `δ` bound)**:
for `κ ≥ 2` and `κ - 1` independent aligned pairs of conflicting blocks, conditioned on the
quorum-intersection / locking invariant `∀ m, |C₁ m| ≤ (n + f) / 2 ∨ |C₂ m| ≤ (n + f) / 2`
(assumed to have positive probability), all `κ - 1` pairs form dual quorum certificates with
conditional probability at most
`2 ^ (κ - 1) * (exp (-(δ^2 * (n + f) * pVote / (2 * (2 + δ))))) ^ (κ - 1)`. -/
theorem thm_psync_safety {P : Type*} [Fintype P] {f κ : ℕ}
    (candDists : Fin (κ - 1) → PMF (Finset P × Finset P))
    (pVote : I) {q δ : ℝ}
    (hμPos : 0 < ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ))
    (hδ0 : 0 ≤ δ)
    (hδLe : δ ≤ 2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1)
    (hCondPos :
      ∀ m : Fin (κ - 1),
        0 < ((dualVoteDist (candDists m) pVote).toOuterMeasure
          ({x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2} ∪
            {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal) :
    ((multiPairDualVoteDist κ candDists pVote).toOuterMeasure
        {ω | ∀ m : Fin (κ - 1),
          q ≤ ((ω m).2.2.1.1 : ℝ) ∧ q ≤ ((ω m).2.2.2.1 : ℝ) ∧
          (((ω m).1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
            ((ω m).2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)}).toReal /
      ((multiPairDualVoteDist κ candDists pVote).toOuterMeasure
        {ω | ∀ m : Fin (κ - 1),
          (((ω m).1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
            ((ω m).2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)}).toReal ≤
      (2 : ℝ) ^ (κ - 1) * (psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ) ^ (κ - 1) := by
  let A : Set (DualVoteOutcome P) := {x | q ≤ (x.2.2.1.1 : ℝ)}
  let B : Set (DualVoteOutcome P) := {x | q ≤ (x.2.2.2.1 : ℝ)}
  let C : Set (DualVoteOutcome P) :=
    {x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}
  let D : Set (DualVoteOutcome P) :=
    {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}
  unfold multiPairDualVoteDist
  have hnum_eq :
      {ω : Fin (κ - 1) → DualVoteOutcome P | ∀ m : Fin (κ - 1),
          q ≤ ((ω m).2.2.1.1 : ℝ) ∧ q ≤ ((ω m).2.2.2.1 : ℝ) ∧
          (((ω m).1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
            ((ω m).2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)} =
      {ω | ∀ m : Fin (κ - 1), ω m ∈ A ∩ B ∩ (C ∪ D)} := by
    ext ω
    simp [A, B, C, D, and_assoc]
  have hden_eq :
      {ω : Fin (κ - 1) → DualVoteOutcome P | ∀ m : Fin (κ - 1),
          (((ω m).1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
            ((ω m).2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)} =
      {ω | ∀ m : Fin (κ - 1), ω m ∈ C ∪ D} := by
    ext ω
    simp [C, D]
  rw [hnum_eq, hden_eq, toOuterMeasure_pi_piSet_toReal, toOuterMeasure_pi_piSet_toReal,
    ← Finset.prod_div_distrib]
  calc ∏ m : Fin (κ - 1),
          ((dualVoteDist (candDists m) pVote).toOuterMeasure (A ∩ B ∩ (C ∪ D))).toReal /
            ((dualVoteDist (candDists m) pVote).toOuterMeasure (C ∪ D)).toReal
      ≤ ∏ _m : Fin (κ - 1), (2 * psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ) := by
        refine Finset.prod_le_prod₀ (fun m _ => div_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg) fun m _ => ?_
        exact lem_psync_safety_2 (candDists m) pVote hμPos hδ0 hδLe (hCondPos m)
    _ = (2 * psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ) ^ (κ - 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 : ℝ) ^ (κ - 1) * (psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ) ^ (κ - 1) :=
        mul_pow _ _ _

/-- End-to-end Partial-Synchrony Safety theorem connecting the deterministic protocol invariants
(`Protocol.psync_conflicting_chains_small_candidate_pairs`) to `thm_psync_safety`:
for any two conflicting `κ`-block chains (`κ ≥ 2`) under collision-resistant `H` and
`HonestVotingDiscipline`, there exist `κ - 1` aligned pairs whose unconditional dual-QC
probability is bounded by `2 ^ (κ - 1) * (psyncSafetyBound n f pVote δ) ^ (κ - 1)`. -/
theorem thm_psync_safety_of_conflicting_chains {P Tx Hash : Type*} [Fintype P]
    {H : Block Tx Hash → Hash} (hH : Function.Injective H)
    {F : Finset P} {f κ : ℕ} (hF : F.card ≤ f)
    {chain₁ chain₂ : List (Block Tx Hash)}
    (hconf : ConflictingCertifiedChains H κ chain₁ chain₂)
    {voters : Block Tx Hash → Finset P}
    (hdisc : HonestVotingDiscipline H F voters)
    (pVote : I) {q δ : ℝ}
    (hμPos : 0 < ((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ))
    (hδ0 : 0 ≤ δ)
    (hδLe : δ ≤ 2 * q / (((Fintype.card P + f : ℕ) : ℝ) * (pVote : ℝ)) - 1) :
    ∃ (idx₁ idx₂ : Fin (κ - 1) → ℕ)
      (h₁ : ∀ m, idx₁ m < chain₁.length) (h₂ : ∀ m, idx₂ m < chain₂.length),
      StrictMono idx₁ ∧ StrictMono idx₂ ∧
      let candDists : Fin (κ - 1) → PMF (Finset P × Finset P) :=
        fun m => PMF.pure (voters (chain₁[idx₁ m]'(h₁ m)), voters (chain₂[idx₂ m]'(h₂ m)))
      ((multiPairDualVoteDist κ candDists pVote).toOuterMeasure
        {ω | ∀ m : Fin (κ - 1), q ≤ ((ω m).2.2.1.1 : ℝ) ∧ q ≤ ((ω m).2.2.2.1 : ℝ)}).toReal ≤
      (2 : ℝ) ^ (κ - 1) * (psyncSafetyBound (Fintype.card P) f (pVote : ℝ) δ) ^ (κ - 1) := by
  obtain ⟨idx₁, idx₂, hst₁, hst₂, h₁, h₂, hpairs⟩ :=
    psync_conflicting_chains_small_candidate_pairs hH hF hconf hdisc
  refine ⟨idx₁, idx₂, h₁, h₂, hst₁, hst₂, ?_⟩
  dsimp only
  let candDists : Fin (κ - 1) → PMF (Finset P × Finset P) :=
    fun m => PMF.pure (voters (chain₁[idx₁ m]'(h₁ m)), voters (chain₂[idx₂ m]'(h₂ m)))
  have hhalf :
      ∀ m : Fin (κ - 1),
        ((voters (chain₁[idx₁ m]'(h₁ m))).card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
        ((voters (chain₂[idx₂ m]'(h₂ m))).card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 := by
    intro m
    rcases (hpairs m (h₁ m) (h₂ m)).2 with hle | hle
    · left
      have hR : (2 : ℝ) * ((voters (chain₁[idx₁ m]'(h₁ m))).card : ℝ) ≤
          ((Fintype.card P + f : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    · right
      have hR : (2 : ℝ) * ((voters (chain₂[idx₂ m]'(h₂ m))).card : ℝ) ≤
          ((Fintype.card P + f : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
  have hCondOne :
      ∀ m : Fin (κ - 1),
        ((dualVoteDist (candDists m) pVote).toOuterMeasure
          ({x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2} ∪
            {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})).toReal = 1 := by
    intro m
    let E : Set (Finset P × Finset P) :=
      {pair | (pair.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
        (pair.2.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}
    have hE := dualVoteDist_cand_prob (candDists m) pVote E
    have hev :
        ({x : DualVoteOutcome P |
            (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2} ∪
          {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2}) =
        {x | (x.1, x.2.1) ∈ E} := by
      ext x; simp [E]
    rw [hev, hE]
    have hmem : (voters (chain₁[idx₁ m]'(h₁ m)), voters (chain₂[idx₂ m]'(h₂ m))) ∈ E := hhalf m
    simp only [candDists, PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_one]
  have hthm := thm_psync_safety candDists pVote hμPos hδ0 hδLe
    (fun m => by rw [hCondOne m]; norm_num)
  have hdenOne :
      ((multiPairDualVoteDist κ candDists pVote).toOuterMeasure
        {ω | ∀ m : Fin (κ - 1),
          (((ω m).1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
            ((ω m).2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)}).toReal = 1 := by
    unfold multiPairDualVoteDist
    have hev :
        {ω : Fin (κ - 1) → DualVoteOutcome P | ∀ m : Fin (κ - 1),
            (((ω m).1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
              ((ω m).2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)} =
        {ω | ∀ m : Fin (κ - 1), ω m ∈
          ({x | (x.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2} ∪
            {x | (x.2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2})} := by
      ext ω; simp
    rw [hev, toOuterMeasure_pi_piSet_toReal]
    exact Finset.prod_eq_one fun m _ => hCondOne m
  rw [hdenOne, div_one] at hthm
  refine le_trans ?_ hthm
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun ω => ?_
  by_cases hsupp : ω ∈ (multiPairDualVoteDist κ candDists pVote).support
  · have hmatch :
        ∀ m : Fin (κ - 1),
          (((ω m).1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
            ((ω m).2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2) := by
      intro m
      unfold multiPairDualVoteDist at hsupp
      rw [Cslib.Probability.PMF.mem_support_pi_iff] at hsupp
      have hm := hsupp m
      unfold dualVoteDist at hm
      dsimp only [candDists] at hm
      rw [PMF.pure_bind, PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨ω₁, _, hm2⟩
      rw [PMF.mem_support_map_iff] at hm2
      rcases hm2 with ⟨ω₂, _, heq⟩
      rw [← heq]
      exact hhalf m
    by_cases hq : ω ∈ {ω : Fin (κ - 1) → DualVoteOutcome P |
        ∀ m : Fin (κ - 1), q ≤ ((ω m).2.2.1.1 : ℝ) ∧ q ≤ ((ω m).2.2.2.1 : ℝ)}
    · have hq' : ω ∈ {ω : Fin (κ - 1) → DualVoteOutcome P |
          ∀ m : Fin (κ - 1), q ≤ ((ω m).2.2.1.1 : ℝ) ∧ q ≤ ((ω m).2.2.2.1 : ℝ) ∧
            (((ω m).1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2 ∨
              ((ω m).2.1.card : ℝ) ≤ ((Fintype.card P + f : ℕ) : ℝ) / 2)} :=
        fun m => ⟨(hq m).1, (hq m).2, hmatch m⟩
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq']
    · rw [Set.indicator_of_notMem hq]
      exact bot_le
  · have hz : (multiPairDualVoteDist κ candDists pVote) ω = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr hsupp
    refine (Set.indicator_apply_le fun _ => le_rfl).trans ?_
    rw [hz]
    exact bot_le

/-! ### Corollary 1 (`cor_psync_safety`, `main.tex:1329-1336`) -/

/-- **Corollary 1 (`cor_psync_safety`, `main.tex:1329-1336`)**:
with constant slack `δ₀ > 0` (so `q ≥ (1 + δ₀) * (n + f) * pVote / 2`), `κ ≥ 2`, and
`pVote ≥ c₀ * (Real.log n)^d / n` (`c₀ > 0`, `n ≥ 1`), once `n` is large enough that
`Real.log 2 ≤ δ₀^2 * c₀ * (Real.log n)^d / (4 * (2 + δ₀))`, the partial-synchrony safety
violation bound decays exponentially as `exp (-c * (κ - 1) * (Real.log n)^d)` with explicit
constant `c = δ₀^2 * c₀ / (4 * (2 + δ₀)) > 0`. -/
theorem cor_psync_safety {n f κ d : ℕ} (hn : 1 ≤ n)
    {pVote δ₀ c₀ : ℝ} (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀)
    (hpV : c₀ * (Real.log (n : ℝ)) ^ d / (n : ℝ) ≤ pVote)
    (hlarge : Real.log 2 ≤ δ₀ ^ 2 * c₀ * (Real.log (n : ℝ)) ^ d / (4 * (2 + δ₀))) :
    (2 : ℝ) ^ (κ - 1) * (psyncSafetyBound n f pVote δ₀) ^ (κ - 1) ≤
      Real.exp (-(δ₀ ^ 2 * c₀ / (4 * (2 + δ₀)) *
        ((κ - 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ d)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hnf : (n : ℝ) ≤ ((n + f : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) f]
  have hnp : c₀ * (Real.log (n : ℝ)) ^ d ≤ ((n + f : ℕ) : ℝ) * pVote := by
    have hp0 : 0 ≤ pVote := le_trans (by positivity) hpV
    calc c₀ * (Real.log (n : ℝ)) ^ d
        = (n : ℝ) * (c₀ * (Real.log (n : ℝ)) ^ d / (n : ℝ)) := by field_simp [hnPos.ne']
      _ ≤ (n : ℝ) * pVote := mul_le_mul_of_nonneg_left hpV hnPos.le
      _ ≤ ((n + f : ℕ) : ℝ) * pVote := mul_le_mul_of_nonneg_right hnf hp0
  have hdenPos : 0 < 2 * (2 + δ₀) := by linarith
  have hexp_step :
      Real.log 2 - δ₀ ^ 2 * ((n + f : ℕ) : ℝ) * pVote / (2 * (2 + δ₀)) ≤
        -(δ₀ ^ 2 * c₀ / (4 * (2 + δ₀)) * (Real.log (n : ℝ)) ^ d) := by
    have hmul :
        δ₀ ^ 2 * (c₀ * (Real.log (n : ℝ)) ^ d) / (2 * (2 + δ₀)) ≤
          δ₀ ^ 2 * ((n + f : ℕ) : ℝ) * pVote / (2 * (2 + δ₀)) := by
      rw [mul_assoc (δ₀ ^ 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnp (sq_nonneg δ₀)) hdenPos.le
    have hhalf :
        δ₀ ^ 2 * (c₀ * (Real.log (n : ℝ)) ^ d) / (2 * (2 + δ₀)) =
          2 * (δ₀ ^ 2 * c₀ * (Real.log (n : ℝ)) ^ d / (4 * (2 + δ₀))) := by
      field_simp [hdenPos.ne']
      ring
    have hrhs :
        δ₀ ^ 2 * c₀ / (4 * (2 + δ₀)) * (Real.log (n : ℝ)) ^ d =
          δ₀ ^ 2 * c₀ * (Real.log (n : ℝ)) ^ d / (4 * (2 + δ₀)) := by ring
    linarith
  have hlhs :
      (2 : ℝ) ^ (κ - 1) * (psyncSafetyBound n f pVote δ₀) ^ (κ - 1) =
        Real.exp (((κ - 1 : ℕ) : ℝ) *
          (Real.log 2 - δ₀ ^ 2 * ((n + f : ℕ) : ℝ) * pVote / (2 * (2 + δ₀)))) := by
    unfold psyncSafetyBound
    rw [← mul_pow, show (2 : ℝ) * Real.exp (-(δ₀ ^ 2 * ((n + f : ℕ) : ℝ) * pVote /
        (2 * (2 + δ₀)))) =
      Real.exp (Real.log 2 - δ₀ ^ 2 * ((n + f : ℕ) : ℝ) * pVote / (2 * (2 + δ₀))) by
        rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg, ← div_eq_mul_inv],
      ← Real.exp_nat_mul]
  rw [hlhs]
  refine Real.exp_le_exp.mpr ?_
  calc ((κ - 1 : ℕ) : ℝ) *
        (Real.log 2 - δ₀ ^ 2 * ((n + f : ℕ) : ℝ) * pVote / (2 * (2 + δ₀)))
      ≤ ((κ - 1 : ℕ) : ℝ) * (-(δ₀ ^ 2 * c₀ / (4 * (2 + δ₀)) * (Real.log (n : ℝ)) ^ d)) :=
        mul_le_mul_of_nonneg_left hexp_step (Nat.cast_nonneg _)
    _ = -(δ₀ ^ 2 * c₀ / (4 * (2 + δ₀)) * ((κ - 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ d) := by ring

/-- Boundary sharpness witness for `cor_psync_safety`: when `q = (n + f) * pVote / 2` (so `δ = 0`),
the bound in `thm_psync_safety` equals `2 ^ (κ - 1) ≥ 2` for every `κ ≥ 2` and does not decay. -/
theorem cor_psync_safety_zero_slack_counterexample {n f κ : ℕ} (hκ : 2 ≤ κ) (pVote : ℝ) :
    (2 : ℝ) ^ (κ - 1) * (psyncSafetyBound n f pVote 0) ^ (κ - 1) = (2 : ℝ) ^ (κ - 1) ∧
    (2 : ℝ) ≤ (2 : ℝ) ^ (κ - 1) := by
  unfold psyncSafetyBound
  simp only [sq, zero_mul, zero_div, neg_zero, Real.exp_zero, one_pow, mul_one, true_and]
  have h1 : 1 ≤ κ - 1 := by omega
  calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ (κ - 1) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) h1

end Papers.arxiv_2510_01536
