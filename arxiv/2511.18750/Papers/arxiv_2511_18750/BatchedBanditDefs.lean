module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.BanditProcess
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Two-Epoch Batched Bandit Definitions and Measurability (Appendix B)

This module defines the two-epoch, two-armed batched bandit sequential action process `batchedAct`
and the three batched policies studied in Appendix B (`append-instab-non-norm`,
`main.tex:1634-1698`) of `arXiv:2511.18750v1`: `ε`-greedy Explore-Then-Commit (`etcProb2`),
batched UCB (`batchedUCBIndex`, `batchedUCBProb2`), and clipped batched Thompson sampling
(`thompsonPostMean`, `thompsonPostVar`, `thompsonPostDiffProb`, `thompsonProb2`), together with
pull-count decompositions and measurability lemmas.

## Main declarations

* `Papers.«arxiv-2511.18750».batchedAct`, `Papers.«arxiv-2511.18750».pullCount_batchedAct_total`,
  `Papers.«arxiv-2511.18750».pullCount_batchedAct_one_eq`,
  `Papers.«arxiv-2511.18750».measurable_batchedAct`.
* `Papers.«arxiv-2511.18750».etcProb2`, `Papers.«arxiv-2511.18750».measurable_etcProb2`.
* `Papers.«arxiv-2511.18750».batchedUCBIndex`, `Papers.«arxiv-2511.18750».batchedUCBProb2`,
  `Papers.«arxiv-2511.18750».measurable_batchedUCBProb2`.
* `Papers.«arxiv-2511.18750».thompsonPostDiffProb`,
  `Papers.«arxiv-2511.18750».thompsonPostDiffProb_eq_cdf`,
  `Papers.«arxiv-2511.18750».thompsonProb2`, `Papers.«arxiv-2511.18750».measurable_thompsonProb2`.

## Source correspondence

* Two-epoch setup (`main.tex:1634-1653`, `eqn-armpull-decom`, `eqn-armpull-epoch2`):
  `batchedAct`, `pullCount_batchedAct_total`.
* `ε`-greedy ETC, Thompson sampling, batched UCB (`main.tex:1655-1698`): `etcProb2`,
  `thompsonPostDiffProb`, `thompsonProb2`, `batchedUCBIndex`, `batchedUCBProb2`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18750

section BatchedBanditDefs

variable {Ω : Type*}

/-- Two-epoch batched bandit action sequence (`main.tex:1634-1653`): for rounds `t < T / 2`,
pulls arm according to `ep1Act t`; for `T / 2 ≤ t < T`, pulls `0` iff `U (t - T / 2) ≤ p2 T`.
-/
noncomputable def batchedAct (p2 : ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (U : ℕ → Ω → ℝ)
    (T t : ℕ) (ω : Ω) : Fin 2 :=
  if t < T / 2 then ep1Act t ω else if U (t - T / 2) ω ≤ p2 T ω then 0 else 1

theorem batchedAct_def (p2 : ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (U : ℕ → Ω → ℝ)
    (T t : ℕ) (ω : Ω) :
    batchedAct p2 ep1Act U T t ω =
      if t < T / 2 then ep1Act t ω else if U (t - T / 2) ω ≤ p2 T ω then 0 else 1 := by rfl

@[simp]
theorem batchedAct_of_lt (p2 : ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (U : ℕ → Ω → ℝ)
    {T t : ℕ} (ht : t < T / 2) (ω : Ω) :
    batchedAct p2 ep1Act U T t ω = ep1Act t ω := by simp [batchedAct_def, ht]

@[simp]
theorem batchedAct_of_le (p2 : ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (U : ℕ → Ω → ℝ)
    {T t : ℕ} (ht : T / 2 ≤ t) (ω : Ω) :
    batchedAct p2 ep1Act U T t ω = if U (t - T / 2) ω ≤ p2 T ω then 0 else 1 := by
  simp [batchedAct_def, not_lt_of_ge ht]

theorem pullCount_batchedAct_of_le (p2 : ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (U : ℕ → Ω → ℝ)
    (a : Fin 2) {T t : ℕ} (ht : t ≤ T / 2) (ω : Ω) :
    pullCount (batchedAct p2 ep1Act U T) a t ω = pullCount ep1Act a t ω := by
  classical
  simp only [pullCount_def]
  congr 1
  refine Finset.filter_congr fun s hs ↦ ?_
  rw [batchedAct_of_lt _ _ _ (lt_of_lt_of_le (Finset.mem_range.mp hs) ht)]

theorem empMean_batchedAct_epoch1 (tape : Fin 2 → ℕ → Ω → ℝ) (p2 : ℕ → Ω → ℝ)
    (ep1Act : ℕ → Ω → Fin 2) (U : ℕ → Ω → ℝ) (a : Fin 2) (T : ℕ) (ω : Ω) :
    empMean tape (batchedAct p2 ep1Act U T) a (T / 2) ω = empMean tape ep1Act a (T / 2) ω := by
  simp only [empMean_def, pullCount_batchedAct_of_le _ _ _ _ le_rfl]

/-- Total pull count decomposition for arm `0` across both epochs (`eqn-armpull-decom`). -/
theorem pullCount_batchedAct_total (p2 : ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (U : ℕ → Ω → ℝ)
    (T : ℕ) (ω : Ω) :
    pullCount (batchedAct p2 ep1Act U T) 0 T ω =
      pullCount ep1Act 0 (T / 2) ω +
        ∑ j ∈ Finset.range (T - T / 2), if U j ω ≤ p2 T ω then 1 else 0 := by
  classical
  have h1 : pullCount (batchedAct p2 ep1Act U T) 0 T ω =
      ((Finset.range (T / 2)).filter fun s ↦ batchedAct p2 ep1Act U T s ω = 0).card +
        ((Finset.Ico (T / 2) T).filter fun s ↦ batchedAct p2 ep1Act U T s ω = 0).card := by
    simp only [pullCount_def]
    rw [Finset.range_eq_Ico,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.div_le_self T 2),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 (T / 2) T)),
      ← Finset.range_eq_Ico]
  have h2 : ((Finset.range (T / 2)).filter fun s ↦ batchedAct p2 ep1Act U T s ω = 0).card =
      pullCount ep1Act 0 (T / 2) ω := by
    simpa only [pullCount_def] using pullCount_batchedAct_of_le p2 ep1Act U 0 le_rfl ω
  have h3 : ((Finset.Ico (T / 2) T).filter fun s ↦ batchedAct p2 ep1Act U T s ω = 0).card =
      ∑ j ∈ Finset.range (T - T / 2), if U j ω ≤ p2 T ω then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_bij (fun s _ ↦ s - T / 2)
      (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hs; omega))
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by rw [Finset.mem_Ico] at hs₁ hs₂; omega)
      (fun j hj ↦ ⟨T / 2 + j,
        Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun s hs ↦ ?_)
    rw [Finset.mem_Ico] at hs
    rw [batchedAct_of_le _ _ _ hs.1]
    by_cases hU : U (s - T / 2) ω ≤ p2 T ω <;> simp [hU]
  rw [h1, h2, h3]

theorem pullCount_batchedAct_one_eq (p2 : ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (U : ℕ → Ω → ℝ)
    (T : ℕ) (ω : Ω) :
    pullCount (batchedAct p2 ep1Act U T) 1 T ω =
      T - pullCount (batchedAct p2 ep1Act U T) 0 T ω := by
  have hsum := sum_pullCount (batchedAct p2 ep1Act U T) T ω
  rw [Fin.sum_univ_two] at hsum; omega

theorem measurable_batchedAct [MeasurableSpace Ω] {p2 : ℕ → Ω → ℝ}
    {ep1Act : ℕ → Ω → Fin 2} {U : ℕ → Ω → ℝ}
    (hp2 : ∀ T, Measurable (p2 T)) (hep1 : ∀ s, Measurable (ep1Act s))
    (hU : ∀ j, Measurable (U j)) (T t : ℕ) :
    Measurable (batchedAct p2 ep1Act U T t) := by
  by_cases ht : t < T / 2
  · simpa only [show batchedAct p2 ep1Act U T t = ep1Act t from
      funext (batchedAct_of_lt p2 ep1Act U ht)] using hep1 t
  · rw [show batchedAct p2 ep1Act U T t =
        fun ω ↦ if U (t - T / 2) ω ≤ p2 T ω then (0 : Fin 2) else 1 from
      funext (batchedAct_of_le p2 ep1Act U (not_lt.mp ht))]
    exact Measurable.ite (measurableSet_le (hU (t - T / 2)) (hp2 T))
      measurable_const measurable_const

/-- Epoch-2 arm-0 selection probability for `ε`-greedy Explore-Then-Commit
(`main.tex:1659-1664`). -/
noncomputable def etcProb2 (eps : ℝ) (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (ω : Ω) : ℝ :=
  if empMean tape ep1Act 1 (T / 2) ω < empMean tape ep1Act 0 (T / 2) ω then
    1 - eps / 2
  else eps / 2

theorem etcProb2_def (eps : ℝ) (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (ω : Ω) :
    etcProb2 eps tape ep1Act T ω =
      if empMean tape ep1Act 1 (T / 2) ω < empMean tape ep1Act 0 (T / 2) ω then
        1 - eps / 2
      else eps / 2 := by rfl

theorem etcProb2_mem_Icc {eps : ℝ} (h0 : 0 ≤ eps) (h2 : eps ≤ 2)
    (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (ω : Ω) :
    etcProb2 eps tape ep1Act T ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [etcProb2_def]; split_ifs <;> constructor <;> linarith

/-- Batched UCB index after Epoch 1 (`main.tex:1687`):
`U_a(T / 2) = μ̂_{a, T/2} + √(log(T / 2) / n_{a, T/2})`. -/
noncomputable def batchedUCBIndex (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (a : Fin 2) (ω : Ω) : ℝ :=
  empMean tape ep1Act a (T / 2) ω +
    √(Real.log ((T / 2 : ℕ) : ℝ) / (pullCount ep1Act a (T / 2) ω : ℝ))

theorem batchedUCBIndex_def (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (a : Fin 2) (ω : Ω) :
    batchedUCBIndex tape ep1Act T a ω =
      empMean tape ep1Act a (T / 2) ω +
        √(Real.log ((T / 2 : ℕ) : ℝ) / (pullCount ep1Act a (T / 2) ω : ℝ)) := by rfl

/-- Epoch-2 arm-0 selection probability for batched UCB (`main.tex:1692-1696`). -/
noncomputable def batchedUCBProb2 (piMax : ℝ) (tape : Fin 2 → ℕ → Ω → ℝ)
    (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (ω : Ω) : ℝ :=
  if batchedUCBIndex tape ep1Act T 1 ω < batchedUCBIndex tape ep1Act T 0 ω then
    piMax
  else 1 - piMax

theorem batchedUCBProb2_def (piMax : ℝ) (tape : Fin 2 → ℕ → Ω → ℝ)
    (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (ω : Ω) :
    batchedUCBProb2 piMax tape ep1Act T ω =
      if batchedUCBIndex tape ep1Act T 1 ω < batchedUCBIndex tape ep1Act T 0 ω then
        piMax
      else 1 - piMax := by rfl

theorem batchedUCBProb2_mem_Icc {piMax : ℝ} (h0 : 0 ≤ piMax) (h1 : piMax ≤ 1)
    (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (ω : Ω) :
    batchedUCBProb2 piMax tape ep1Act T ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [batchedUCBProb2_def]; split_ifs <;> constructor <;> linarith

/-- Normal-Normal conjugate posterior mean `(n_a * μ̂_a) / (n_a + 1)` under `N(0, 1)` prior and
unit-variance observations (`main.tex:1671`). -/
noncomputable def thompsonPostMean (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (a : Fin 2) (ω : Ω) : ℝ :=
  (pullCount ep1Act a (T / 2) ω : ℝ) * empMean tape ep1Act a (T / 2) ω /
    ((pullCount ep1Act a (T / 2) ω : ℝ) + 1)

theorem thompsonPostMean_def (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (a : Fin 2) (ω : Ω) :
    thompsonPostMean tape ep1Act T a ω =
      (pullCount ep1Act a (T / 2) ω : ℝ) * empMean tape ep1Act a (T / 2) ω /
        ((pullCount ep1Act a (T / 2) ω : ℝ) + 1) := by rfl

/-- Normal-Normal conjugate posterior variance `1 / (n_a + 1)` (`main.tex:1671`). -/
noncomputable def thompsonPostVar (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (a : Fin 2) (ω : Ω) : ℝ≥0 :=
  ⟨((pullCount ep1Act a (T / 2) ω : ℝ) + 1)⁻¹, by positivity⟩

theorem thompsonPostVar_coe (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (a : Fin 2) (ω : Ω) :
    (thompsonPostVar ep1Act T a ω : ℝ) = ((pullCount ep1Act a (T / 2) ω : ℝ) + 1)⁻¹ := by rfl

/-- Conditional posterior superiority probability `P(β̃₀ > β̃₁ | ℋ_{T/2})` computed under the
product of the two independent Normal posteriors (`main.tex:1671-1679`). -/
noncomputable def thompsonPostDiffProb (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (ω : Ω) : ℝ :=
  ((gaussianReal (thompsonPostMean tape ep1Act T 0 ω) (thompsonPostVar ep1Act T 0 ω)).prod
    (gaussianReal (thompsonPostMean tape ep1Act T 1 ω) (thompsonPostVar ep1Act T 1 ω))).real
    {p : ℝ × ℝ | p.2 < p.1}

theorem thompsonPostDiffProb_def (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (ω : Ω) :
    thompsonPostDiffProb tape ep1Act T ω =
      ((gaussianReal (thompsonPostMean tape ep1Act T 0 ω) (thompsonPostVar ep1Act T 0 ω)).prod
        (gaussianReal (thompsonPostMean tape ep1Act T 1 ω)
          (thompsonPostVar ep1Act T 1 ω))).real
        {p : ℝ × ℝ | p.2 < p.1} := by rfl

theorem thompsonPostDiffProb_eq_cdf (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2)
    (T : ℕ) (ω : Ω) :
    thompsonPostDiffProb tape ep1Act T ω =
      cdf (gaussianReal 0 1)
        ((thompsonPostMean tape ep1Act T 0 ω - thompsonPostMean tape ep1Act T 1 ω) /
          √((thompsonPostVar ep1Act T 0 ω : ℝ) + (thompsonPostVar ep1Act T 1 ω : ℝ))) := by
  let m0 := thompsonPostMean tape ep1Act T 0 ω
  let m1 := thompsonPostMean tape ep1Act T 1 ω
  let v0 := thompsonPostVar ep1Act T 0 ω
  let v1 := thompsonPostVar ep1Act T 1 ω
  let μp : Measure (ℝ × ℝ) := (gaussianReal m0 v0).prod (gaussianReal m1 v1)
  have hInd : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ -p.2) μp :=
    (ProbabilityTheory.indepFun_prod measurable_id measurable_id).comp
      measurable_id measurable_neg
  have h1 : HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal m0 v0) μp :=
    ⟨measurable_fst.aemeasurable, by simp [μp]⟩
  have h2 : HasLaw (fun p : ℝ × ℝ ↦ -p.2) (gaussianReal (-m1) v1) μp :=
    gaussianReal_neg ⟨measurable_snd.aemeasurable, by simp [μp]⟩
  have hdiff : μp.map (fun p : ℝ × ℝ ↦ p.1 - p.2) = gaussianReal (m0 - m1) (v0 + v1) := by
    have heq : (fun p : ℝ × ℝ ↦ p.1 - p.2) = (fun p : ℝ × ℝ ↦ p.1) + (fun p : ℝ × ℝ ↦ -p.2) := by
      ext p; simp [sub_eq_add_neg]
    rw [heq, gaussianReal_add_gaussianReal_of_indepFun hInd h1 h2, ← sub_eq_add_neg]
  have hpre : {p : ℝ × ℝ | p.2 < p.1} = (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Ioi 0 := by
    ext p; simp [sub_pos]
  have hvpos : v0 + v1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    simp only [NNReal.coe_add, v0, v1, thompsonPostVar_coe]
    positivity
  rw [thompsonPostDiffProb_def, hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    hdiff, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ hvpos 0, sub_zero]
  rfl

/-- Epoch-2 arm-0 selection probability for clipped batched Thompson sampling
(`main.tex:1673-1679`). -/
noncomputable def thompsonProb2 (piMin piMax : ℝ) (tape : Fin 2 → ℕ → Ω → ℝ)
    (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (ω : Ω) : ℝ :=
  let p := thompsonPostDiffProb tape ep1Act T ω
  if piMax ≤ p then piMax else if piMin < p then p else piMin

theorem thompsonProb2_def (piMin piMax : ℝ) (tape : Fin 2 → ℕ → Ω → ℝ)
    (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (ω : Ω) :
    thompsonProb2 piMin piMax tape ep1Act T ω =
      let p := thompsonPostDiffProb tape ep1Act T ω
      if piMax ≤ p then piMax else if piMin < p then p else piMin := by rfl

theorem thompsonProb2_eq_max_min {piMin piMax : ℝ} (hle : piMin ≤ piMax)
    (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (ω : Ω) :
    thompsonProb2 piMin piMax tape ep1Act T ω =
      max piMin (min piMax (thompsonPostDiffProb tape ep1Act T ω)) := by
  rw [thompsonProb2_def]; dsimp only
  split_ifs with h1 h2
  · rw [min_eq_left h1, max_eq_right hle]
  · rw [min_eq_right (le_of_not_ge h1), max_eq_right h2.le]
  · rw [min_eq_right (le_of_not_ge h1), max_eq_left (not_lt.mp h2)]

theorem thompsonProb2_mem_Icc {piMin piMax : ℝ} (h0 : 0 ≤ piMin) (hle : piMin ≤ piMax)
    (h1 : piMax ≤ 1) (tape : Fin 2 → ℕ → Ω → ℝ) (ep1Act : ℕ → Ω → Fin 2) (T : ℕ) (ω : Ω) :
    thompsonProb2 piMin piMax tape ep1Act T ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [thompsonProb2_eq_max_min hle]; constructor
  · exact le_max_of_le_left h0
  · exact max_le (hle.trans h1) (le_trans (min_le_left _ _) h1)

theorem measurable_pullCount_cast [MeasurableSpace Ω] {act : ℕ → Ω → Fin 2}
    (hact : ∀ s, Measurable (act s)) (a : Fin 2) (t : ℕ) :
    Measurable fun ω ↦ (pullCount act a t ω : ℝ) :=
  measurable_from_top.comp (measurable_pullCount act t (fun s _ ↦ hact s) a)

theorem measurable_empMean [MeasurableSpace Ω] {tape : Fin 2 → ℕ → Ω → ℝ}
    {act : ℕ → Ω → Fin 2} (htape : ∀ a j, Measurable (tape a j))
    (hact : ∀ s, Measurable (act s)) (a : Fin 2) (t : ℕ) :
    Measurable (empMean tape act a t) := by
  classical
  have hsum : Measurable fun ω ↦ ∑ s ∈ Finset.range t,
      (if act s ω = a then obsReward tape act s ω else 0) :=
    Finset.measurable_fun_sum _ fun s _ ↦ Measurable.ite
      ((measurableSet_singleton a).preimage (hact s))
      (measurable_obsReward htape s (fun r _ ↦ hact r)) measurable_const
  rw [show empMean tape act a t = fun ω ↦ (pullCount act a t ω : ℝ)⁻¹ *
      ∑ s ∈ Finset.range t, (if act s ω = a then obsReward tape act s ω else 0) from
    funext (empMean_eq_sum_div tape act a t)]
  exact (measurable_pullCount_cast hact a t).inv.mul hsum

theorem measurable_etcProb2 [MeasurableSpace Ω] (eps : ℝ) {tape : Fin 2 → ℕ → Ω → ℝ}
    {ep1Act : ℕ → Ω → Fin 2} (htape : ∀ a j, Measurable (tape a j))
    (hep1 : ∀ s, Measurable (ep1Act s)) (T : ℕ) :
    Measurable (etcProb2 eps tape ep1Act T) :=
  Measurable.ite
    (measurableSet_lt (measurable_empMean htape hep1 1 (T / 2))
      (measurable_empMean htape hep1 0 (T / 2)))
    measurable_const measurable_const

theorem measurable_batchedUCBIndex [MeasurableSpace Ω] {tape : Fin 2 → ℕ → Ω → ℝ}
    {ep1Act : ℕ → Ω → Fin 2} (htape : ∀ a j, Measurable (tape a j))
    (hep1 : ∀ s, Measurable (ep1Act s)) (T : ℕ) (a : Fin 2) :
    Measurable (batchedUCBIndex tape ep1Act T a) :=
  (measurable_empMean htape hep1 a (T / 2)).add
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.div (measurable_pullCount_cast hep1 a (T / 2))))

theorem measurable_batchedUCBProb2 [MeasurableSpace Ω] (piMax : ℝ)
    {tape : Fin 2 → ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2}
    (htape : ∀ a j, Measurable (tape a j)) (hep1 : ∀ s, Measurable (ep1Act s)) (T : ℕ) :
    Measurable (batchedUCBProb2 piMax tape ep1Act T) :=
  Measurable.ite
    (measurableSet_lt (measurable_batchedUCBIndex htape hep1 T 1)
      (measurable_batchedUCBIndex htape hep1 T 0))
    measurable_const measurable_const

theorem measurable_thompsonPostDiffProb [MeasurableSpace Ω] {tape : Fin 2 → ℕ → Ω → ℝ}
    {ep1Act : ℕ → Ω → Fin 2} (htape : ∀ a j, Measurable (tape a j))
    (hep1 : ∀ s, Measurable (ep1Act s)) (T : ℕ) :
    Measurable (thompsonPostDiffProb tape ep1Act T) := by
  have hm : ∀ a, Measurable (thompsonPostMean tape ep1Act T a) := fun a ↦
    ((measurable_pullCount_cast hep1 a (T / 2)).mul
      (measurable_empMean htape hep1 a (T / 2))).div
      ((measurable_pullCount_cast hep1 a (T / 2)).add measurable_const)
  have hv : ∀ a, Measurable fun ω ↦ (thompsonPostVar ep1Act T a ω : ℝ) := fun a ↦
    ((measurable_pullCount_cast hep1 a (T / 2)).add measurable_const).inv
  rw [show thompsonPostDiffProb tape ep1Act T = fun ω ↦ cdf (gaussianReal 0 1)
      ((thompsonPostMean tape ep1Act T 0 ω - thompsonPostMean tape ep1Act T 1 ω) /
        √((thompsonPostVar ep1Act T 0 ω : ℝ) + (thompsonPostVar ep1Act T 1 ω : ℝ))) from
    funext (thompsonPostDiffProb_eq_cdf tape ep1Act T)]
  exact (monotone_cdf (gaussianReal 0 1)).measurable.comp
    (((hm 0).sub (hm 1)).div (Real.continuous_sqrt.measurable.comp ((hv 0).add (hv 1))))

theorem measurable_thompsonProb2 [MeasurableSpace Ω] (piMin piMax : ℝ)
    {tape : Fin 2 → ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2}
    (htape : ∀ a j, Measurable (tape a j)) (hep1 : ∀ s, Measurable (ep1Act s)) (T : ℕ) :
    Measurable (thompsonProb2 piMin piMax tape ep1Act T) :=
  have hp := measurable_thompsonPostDiffProb htape hep1 T
  Measurable.ite (measurableSet_le measurable_const hp) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hp) hp measurable_const)

end BatchedBanditDefs

end Papers.arxiv_2511_18750
