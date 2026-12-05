module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinki Pradhan, Sampriti Roy, "Distribution
   Testing Meets Sum Estimation", arXiv:2504.15153, https://arxiv.org/abs/2504.15153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Papers.arxiv_2504_15153.Defs
public import Papers.arxiv_2504_15153.Preliminaries
public import Papers.arxiv_2504_15153.UniformityTesting

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Monotone and Unimodal Sum Estimation — Refutations and Repairs

Formalization of Section 3 (`main.tex:240-307`) of `arXiv:2504.15153`:

1. **Algorithm 2 (`alg:summono`, `main.tex:240-271`) and Theorem 5 (`thm: sum mono`,
   `main.tex:272-286`) — Case-2 Refutation (`SOURCE_REFUTED`)**:
   - The main estimator of Algorithm 2 averages `X_t = w(i_t) * 1_{i_t ∉ J}` over weighted
     samples `i_t ~ D`. Its true expectation is `(∑_{i ∉ J} w(i)^2) / W` (rather than
     `W(J')^2 / W` as written in `main.tex:278-279`), and deterministically `W_hat ≤ w(0)`.
   - `not_alg2Charitable_spec` and `not_alg2Literal_spec` prove under standard Lean axioms that
     for every `ε ∈ (0, 1/4]` and all `T, m₁, m₂ ≥ 1`, there is a concrete non-degenerate
     monotonically non-increasing strictly positive universe on which Algorithm 2 (even under
     the charitable `if J = ∅` control flow and even relaxing `(1 - ε) W` to `(1 + ε) W`)
     succeeds with probability at most `1/7 < 2/3` (`0` under literal control flow).
   - `not_alg2_literal_upper_constant` shows that even on a constant universe (`J = ∅`), the
     `If J = ∅` branch outputs `W > (1 - ε) W`, violating the literal upper bound in `main.tex:273`.
   - `birgeSumEstimate_approx` proves a repaired non-adaptive monotone sum estimator using one
     uniform conditional sample per Birgé interval (`O((1/ε) log(nε))` queries, zero weighted
     queries), achieving `(1 - ε) W ≤ W_hat ≤ (1 + ε) W` with probability `1`.

2. **Remark (`main.tex:288-290`)**:
   - `totalWeight_eq_mul_of_antitone_endpoints_eq` proves `w(0) = w(n-1) → W = n * w(0)`.
   - `not_empty_reject_implies_uniform` refutes the claim that `J = ∅` implies each `D_{I_j}` is
     uniform over `I_j`.

3. **Subsection 3.1 (`thm: sum unimodal`, `main.tex:293-307`)**:
   - `not_eval_findMin_unimodal_sublinear` refutes the `O(log n)` adaptive `EVAL`-query
     minimum-finding claim on non-strict unimodal universes (any deterministic adaptive `EVAL`
     decision tree of depth `< n - 1` fails on a flat-plateau unimodal universe).
   - `findMinStrictUnimodal_spec` / `findMinStrictUnimodal_depth` and
     `birgeUnimodalSumEstimate_approx` prove the repaired strictly unimodal binary search in
     `≤ 2 * (Nat.log 2 n + 1)` adaptive `EVAL` queries and the repaired Birgé strictly unimodal
     sum estimator.
-/

public section

namespace Papers.arxiv_2504_15153

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Algorithm 2 (`alg:summono`, `main.tex:240-271`) -/

/-- Main estimator formula of Algorithm 2 (`main.tex:257-264`): averages `w(s_t)` over sampled
indices `s_t` whose interval is not in the rejected set `J`. -/
public noncomputable def alg2MainEstimate {n T : ℕ} (w : Fin n → ℝ)
    (P : IntervalPartition n) (J : Finset (Fin P.numIntervals)) (s : Fin T → Fin n) : ℝ :=
  (∑ t : Fin T, if P.intervalOf (s t) ∈ J then 0 else w (s t)) / (T : ℝ)

/-- Deterministic upper bound on Algorithm 2's main estimator: for any antitone nonnegative
weight vector `w`, any partition `P`, any rejected set `J`, and any `T ≥ 1`,
`alg2MainEstimate w P J s ≤ w 0`. -/
public theorem alg2MainEstimate_le_first {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hanti : Antitone w)
    (P : IntervalPartition n) (J : Finset (Fin P.numIntervals)) (s : Fin T → Fin n) :
    alg2MainEstimate w P J s ≤ w ⟨0, hn⟩ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  unfold alg2MainEstimate
  rw [div_le_iff₀ hT_pos]
  calc
    (∑ t : Fin T, if P.intervalOf (s t) ∈ J then 0 else w (s t))
      ≤ ∑ _t : Fin T, w ⟨0, hn⟩ := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases h : P.intervalOf (s t) ∈ J
        · simp [h, hw ⟨0, hn⟩]
        · simp only [h, ↓reduceIte]
          exact hanti (Nat.zero_le (s t).1)
    _ = (T : ℝ) * w ⟨0, hn⟩ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = w ⟨0, hn⟩ * (T : ℝ) := mul_comm _ _

/-- True expectation of Algorithm 2's main estimator for a fixed rejected set `J` under weighted
i.i.d. sampling from `weightPMF w`: it equals `(∑_{i ∉ J} w(i)^2) / W`, not `W(J')^2 / W`
(`main.tex:278-279`). -/
public theorem alg2MainEstimate_expectation {n T : ℕ} (hT : 0 < T) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (P : IntervalPartition n)
    (J : Finset (Fin P.numIntervals)) :
    ∑ s : Fin T → Fin n,
        ((iid (weightPMF w hw hW) T) s).toReal * alg2MainEstimate w P J s =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => P.intervalOf i ∉ J), w i ^ 2) /
        totalWeight w := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let f : Fin n → ℝ := fun i => if P.intervalOf i ∈ J then 0 else w i
  have hterm :
      ∀ t : Fin T,
        ∑ s : Fin T → Fin n, ((iid (weightPMF w hw hW) T) s).toReal * f (s t) =
          ∑ i : Fin n, ((weightPMF w hw hW) i).toReal * f i := by
    intro t
    have hmap : ((iid (weightPMF w hw hW) T).map (fun s => s t)) = weightPMF w hw hW :=
      iid_map_eval (weightPMF w hw hW) t
    calc
      ∑ s : Fin T → Fin n, ((iid (weightPMF w hw hW) T) s).toReal * f (s t)
        = ∑ i : Fin n, (((iid (weightPMF w hw hW) T).map (fun s => s t)) i).toReal * f i := by
          rw [sum_map_mul]
      _ = ∑ i : Fin n, ((weightPMF w hw hW) i).toReal * f i := by rw [hmap]
  calc
    ∑ s : Fin T → Fin n, ((iid (weightPMF w hw hW) T) s).toReal * alg2MainEstimate w P J s
      = (∑ s : Fin T → Fin n,
          ∑ t : Fin T, ((iid (weightPMF w hw hW) T) s).toReal * f (s t)) / (T : ℝ) := by
          unfold alg2MainEstimate
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_div_assoc, Finset.mul_sum]
    _ = (∑ t : Fin T,
          ∑ s : Fin T → Fin n, ((iid (weightPMF w hw hW) T) s).toReal * f (s t)) / (T : ℝ) := by
          rw [Finset.sum_comm]
    _ = (∑ _t : Fin T, ∑ i : Fin n, ((weightPMF w hw hW) i).toReal * f i) / (T : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun t _ => hterm t
    _ = ∑ i : Fin n, ((weightPMF w hw hW) i).toReal * f i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hT_pos.ne']
    _ = ∑ i : Fin n, if P.intervalOf i ∉ J then w i ^ 2 / totalWeight w else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [weightPMF_apply_toReal hw hW i]
          by_cases h : P.intervalOf i ∈ J
          · simp [f, h]
          · simp only [f, h, ↓reduceIte, not_false_eq_true]
            ring
    _ = (∑ i ∈ Finset.univ.filter (fun i : Fin n => P.intervalOf i ∉ J), w i ^ 2) /
          totalWeight w := by
          rw [← Finset.sum_filter, ← Finset.sum_div]

/-- Stage 1 of Algorithm 2 (`main.tex:248-253`): runs Algorithm 1 independently on each interval
`P.interval j` of a strictly positive weight vector `w`. -/
public noncomputable def alg2Stage1PMF {n : ℕ} (w : Fin n → ℝ) (hwpos : ∀ i, 0 < w i)
    (P : IntervalPartition n) (ε : ℝ) (m₁ m₂ : ℕ) : PMF (Fin P.numIntervals → Bool) :=
  piFin fun j =>
    uniformityTestPMF w (P.interval j)
      (fun i _ => (hwpos i).le)
      (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j))
      ε m₁ m₂

/-- Rejected interval set `J` produced from the Boolean outcomes of Stage 1. -/
public def alg2RejectedSet {ℓ : ℕ} (res : Fin ℓ → Bool) : Finset (Fin ℓ) :=
  Finset.univ.filter fun j => res j = false

/-- Stage 3 fallback of Algorithm 2 when `J = ∅` (`main.tex:265-269`). -/
public noncomputable def alg2EmptyFallbackPMF {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (P : IntervalPartition n) : PMF ℝ := by
  classical
  exact if w ⟨0, hn⟩ = w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then
    PMF.pure ((n : ℝ) * w ⟨0, hn⟩)
  else
    (piFin fun j => uniformSubsetPMF (P.interval j) (P.interval_nonempty j)).map fun xs =>
      ∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (xs j)

/-- Output distribution of Algorithm 2 under the literal line order of `alg:summono`
(`main.tex:264` returns `alg2MainEstimate` directly before the `If J = ∅` block). -/
public noncomputable def alg2LiteralPMF {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hwpos : ∀ i, 0 < w i) (P : IntervalPartition n) (ε : ℝ) (m₁ m₂ T : ℕ) : PMF ℝ :=
  have hW : 0 < totalWeight w :=
    Finset.sum_pos (fun i _ => hwpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  (alg2Stage1PMF w hwpos P ε m₁ m₂).bind fun res =>
    (iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun s =>
      alg2MainEstimate w P (alg2RejectedSet res) s

/-- Output distribution of Algorithm 2 under the charitable line order where the `If J = ∅`
fallback (`main.tex:265-269`) is checked before returning `alg2MainEstimate`. -/
public noncomputable def alg2CharitablePMF {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (hwpos : ∀ i, 0 < w i) (P : IntervalPartition n) (ε : ℝ) (m₁ m₂ T : ℕ) : PMF ℝ :=
  have hW : 0 < totalWeight w :=
    Finset.sum_pos (fun i _ => hwpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  (alg2Stage1PMF w hwpos P ε m₁ m₂).bind fun res =>
    let J := alg2RejectedSet res
    if J = ∅ then
      alg2EmptyFallbackPMF hn w P
    else
      (iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun s =>
        alg2MainEstimate w P J s

/-- Oblivious partition parameter `ε₁ = ε * (1 - √(1 - ε))` specified in Algorithm 2
(`main.tex:238,243`). -/
public noncomputable def alg2BirgeParam (ε : ℝ) : ℝ :=
  ε * (1 - Real.sqrt (1 - ε))

private lemma alg2BirgeParam_pos {ε : ℝ} (hε0 : 0 < ε) :
    0 < alg2BirgeParam ε := by
  unfold alg2BirgeParam
  have hsq : Real.sqrt (1 - ε) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  exact mul_pos hε0 (by linarith)

/-! ### Case-2 Refutation of Theorem 5 (`thm: sum mono`, `main.tex:272-286`) -/

/-- **Case-2 Refutation of Theorem 5 (`thm: sum mono`, `main.tex:272-286`)**:
For every `ε ∈ (0, 1/4]`, there exists a concrete non-degenerate monotonically non-increasing
strictly positive weighted universe `(n, w)` (with `w(0) ≠ w(n - 1)` and Birgé partition
`P = birgePartition n (alg2BirgeParam ε / 2)`) such that for EVERY choice of sample counts
`m₁ ≥ 1`, `m₂ ≥ 1`, `T ≥ 1`:
1. Under the **charitable** Algorithm 2 (`alg2CharitablePMF`), even relaxing the upper bound
   from `(1 - ε) W` to `(1 + ε) W`, the probability that the returned estimate `W_hat` lies in
   `[(1 - 2ε) W, (1 + ε) W]` is at most `1/7 < 2/3`.
2. Under the **literal** Algorithm 2 (`alg2LiteralPMF`), this probability is `0 < 2/3`. -/
public theorem not_alg2_spec {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ) (hwpos : ∀ i, 0 < w i),
      Antitone w ∧
      w ⟨0, hn⟩ ≠ w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧
      ∀ {m₁ m₂ T : ℕ}, 0 < m₁ → 0 < m₂ → 0 < T →
        let P := birgePartition n (alg2BirgeParam ε / 2)
        let Good : Set ℝ :=
          {W_hat | (1 - 2 * ε) * totalWeight w ≤ W_hat ∧ W_hat ≤ (1 + ε) * totalWeight w}
        ((alg2CharitablePMF hn w hwpos P ε m₁ m₂ T).toOuterMeasure Good).toReal ≤ 1 / 7 ∧
        ((alg2LiteralPMF hn w hwpos P ε m₁ m₂ T).toOuterMeasure Good).toReal = 0 := by
  have hη : 0 < alg2BirgeParam ε / 2 := half_pos (alg2BirgeParam_pos hε0)
  rcases birgePartition_exists_large_interval hη 10 with ⟨n, j₀, hn, hs10, htail⟩
  let P := birgePartition n (alg2BirgeParam ε / 2)
  change 10 ≤ (P.interval j₀).card at hs10
  change 100 * (P.interval j₀).card ≤ n - P.bounds (j₀.1 + 1) at htail
  set s := (P.interval j₀).card
  have hs_pos : 0 < s := by omega
  have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hs10_r : (10 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs10
  let w : Fin n → ℝ := fun i => if i.1 ≤ P.bounds j₀.1 then 20 * (s : ℝ) else 1
  have hwpos : ∀ i, 0 < w i := by
    intro i
    by_cases h : i.1 ≤ P.bounds j₀.1 <;> simp only [w, h, ↓reduceIte] <;> linarith
  have hanti : Antitone w := by
    intro a b hab
    by_cases ha : a.1 ≤ P.bounds j₀.1
    · by_cases hb : b.1 ≤ P.bounds j₀.1
      · simp [w, ha, hb]
      · simp only [w, ha, hb, ↓reduceIte]; linarith
    · have hb : ¬ b.1 ≤ P.bounds j₀.1 := fun hb => ha (le_trans hab hb)
      simp [w, ha, hb]
  -- Total weight is at least `100 * s` (from the trailing elements past interval `j₀`).
  have hW_ge : 100 * (s : ℝ) ≤ totalWeight w := by
    let Tail : Finset (Fin n) := Finset.univ.filter fun i : Fin n => P.bounds (j₀.1 + 1) ≤ i.1
    have hcard_tail : Tail.card = n - P.bounds (j₀.1 + 1) := by
      have hbij : Tail.card = (Finset.Ico (P.bounds (j₀.1 + 1)) n).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico]
          exact ⟨(Finset.mem_filter.mp hi).2, i.2⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    have htail_ge : 100 * s ≤ Tail.card := by omega
    calc
      100 * (s : ℝ) ≤ (Tail.card : ℝ) := by exact_mod_cast htail_ge
      _ = ∑ _i ∈ Tail, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Tail, w i := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases h : i.1 ≤ P.bounds j₀.1 <;> simp only [w, h, ↓reduceIte] <;> linarith
      _ ≤ totalWeight w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => (hwpos i).le
  have hw0 : w ⟨0, hn⟩ = 20 * (s : ℝ) := by
    simp [w]
  have hwn : w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1 := by
    have hlt : P.bounds j₀.1 < n - 1 := by
      have hst := P.bounds_step j₀.1 j₀.2
      omega
    have hnot : ¬ (n - 1 ≤ P.bounds j₀.1) := by omega
    simp [w, hnot]
  have hneq : w ⟨0, hn⟩ ≠ w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    rw [hw0, hwn]
    linarith
  have hw0_lt_lb : w ⟨0, hn⟩ < (1 - 2 * ε) * totalWeight w := by
    rw [hw0]
    nlinarith
  refine ⟨n, hn, w, hwpos, hanti, hneq, ?_⟩
  intro m₁ m₂ T hm₁ hm₂ hT P' Good
  change ((alg2CharitablePMF hn w hwpos P ε m₁ m₂ T).toOuterMeasure Good).toReal ≤ 1 / 7 ∧
    ((alg2LiteralPMF hn w hwpos P ε m₁ m₂ T).toOuterMeasure Good).toReal = 0
  have hW : 0 < totalWeight w :=
    Finset.sum_pos (fun i _ => hwpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  -- For EVERY `J` and EVERY `s`, `alg2MainEstimate w P J s ∉ Good`.
  have hmain_not_good :
      ∀ (J : Finset (Fin P.numIntervals)) (samp : Fin T → Fin n),
        alg2MainEstimate w P J samp ∉ Good := by
    intro J samp hmem
    have hle := alg2MainEstimate_le_first hn hT (fun i => (hwpos i).le) hanti P J samp
    linarith [hmem.1]
  have hmain_zero :
      ∀ J : Finset (Fin P.numIntervals),
        (((iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun samp =>
          alg2MainEstimate w P J samp).toOuterMeasure Good) = 0 := by
    intro J
    rw [PMF.toOuterMeasure_map_apply]
    have hempty :
        (fun samp : Fin T → Fin n => alg2MainEstimate w P J samp) ⁻¹' Good = ∅ := by
      ext samp
      simp [hmain_not_good J samp]
    rw [hempty]
    simp
  -- On interval `j₀`, Algorithm 1 rejects with probability at least `6/7`.
  have hrej_j₀ :
      (6 : ℝ) / 7 ≤
        (uniformityTestPMF w (P.interval j₀)
          (fun i _ => (hwpos i).le)
          (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j₀))
          ε m₁ m₂ false).toReal := by
    set S₀ := P.interval j₀
    have hS₀ : 0 < subsetWeight w S₀ :=
      Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j₀)
    set μ₁ := condWeightPMF w S₀ (fun i _ => (hwpos i).le) hS₀
    set μ₂ := uniformSubsetPMF S₀ (nonempty_of_subsetWeight_pos hS₀)
    set a₀ := P.leftElem j₀
    have ha₀_mem : a₀ ∈ S₀ := P.leftElem_mem_interval j₀
    have hwa₀ : w a₀ = 20 * (s : ℝ) := by
      have hv : a₀.1 = P.bounds j₀.1 := P.leftElem_val j₀
      simp [w, hv]
    have hw_other : ∀ i ∈ S₀, i ≠ a₀ → w i = 1 := by
      intro i hi hne
      have hge := P.leftElem_le_of_mem hi
      have hlt : a₀.1 < i.1 := lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm))
      have hv : a₀.1 = P.bounds j₀.1 := P.leftElem_val j₀
      have hnot : ¬ (i.1 ≤ P.bounds j₀.1) := by omega
      simp [w, hnot]
    have hWS₀ : subsetWeight w S₀ = 20 * (s : ℝ) + ((s : ℝ) - 1) := by
      have hsplit : subsetWeight w S₀ = w a₀ + ∑ i ∈ S₀.erase a₀, w i :=
        (Finset.add_sum_erase S₀ w ha₀_mem).symm
      rw [hsplit, hwa₀]
      have hsum1 : ∑ i ∈ S₀.erase a₀, w i = ((s : ℝ) - 1) := by
        calc
          ∑ i ∈ S₀.erase a₀, w i = ∑ _i ∈ S₀.erase a₀, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi =>
              hw_other i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
          _ = ((S₀.erase a₀).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ((s - 1 : ℕ) : ℝ) := by rw [Finset.card_erase_of_mem ha₀_mem]
          _ = (s : ℝ) - 1 := by rw [Nat.cast_sub hs_pos, Nat.cast_one]
      rw [hsum1]
    -- Event `E₁ = {t₁ | t₁ ⟨0, hm₁⟩ = a₀}` has probability `20s / (21s - 1) ≥ 20/21`.
    -- Event `E₂ = {t₂ | t₂ ⟨0, hm₂⟩ ∈ S₀.erase a₀}` has probability `(s - 1) / s ≥ 9/10`.
    let E₁ : Set (Fin m₁ → Fin n) := {t₁ | t₁ ⟨0, hm₁⟩ = a₀}
    let E₂ : Set (Fin m₂ → Fin n) :=
      {t₂ | t₂ ⟨0, hm₂⟩ ∈ ((S₀.erase a₀ : Finset (Fin n)) : Set (Fin n))}
    have hprob_ge :
        ((iid μ₁ m₁).toOuterMeasure E₁).toReal * ((iid μ₂ m₂).toOuterMeasure E₂).toReal ≤
          (uniformityTestPMF w S₀ (fun i _ => (hwpos i).le) hS₀ ε m₁ m₂ false).toReal := by
      refine uniformityTestPMF_reject_ge_mul (fun i _ => (hwpos i).le) hS₀ ε m₁ m₂ E₁ E₂ ?_
      intro t₁ ht₁ t₂ ht₂
      rw [uniformityTestAccepts_eq_false_iff]
      refine ⟨⟨0, hm₁⟩, ⟨0, hm₂⟩, ?_⟩
      rw [ht₁, hwa₀]
      have hmem : t₂ ⟨0, hm₂⟩ ∈ S₀.erase a₀ := ht₂
      rw [hw_other _ (Finset.mem_of_mem_erase hmem) (Finset.ne_of_mem_erase hmem)]
      linarith
    have hE₁_ge : (20 : ℝ) / 21 ≤ ((iid μ₁ m₁).toOuterMeasure E₁).toReal := by
      have heval :
          (iid μ₁ m₁).toOuterMeasure E₁ = μ₁.toOuterMeasure {a₀} := by
        simpa [E₁] using toOuterMeasure_iid_eval μ₁ ⟨0, hm₁⟩ ({a₀} : Set (Fin n))
      rw [heval]
      have hs_set : ({a₀} : Set (Fin n)) = (({a₀} : Finset (Fin n)) : Set (Fin n)) := by simp
      rw [hs_set, toOuterMeasure_finset_toReal, Finset.sum_singleton,
        condWeightPMF_apply_toReal _ hS₀ a₀]
      simp only [ha₀_mem, ↓reduceIte, hwa₀, hWS₀]
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hE₂_ge : (9 : ℝ) / 10 ≤ ((iid μ₂ m₂).toOuterMeasure E₂).toReal := by
      have heval :
          (iid μ₂ m₂).toOuterMeasure E₂ =
            μ₂.toOuterMeasure ((S₀.erase a₀ : Finset (Fin n)) : Set (Fin n)) := by
        simpa [E₂] using toOuterMeasure_iid_eval μ₂ ⟨0, hm₂⟩
          ((S₀.erase a₀ : Finset (Fin n)) : Set (Fin n))
      rw [heval, uniformSubsetPMF_toOuterMeasure_finset_toReal,
        Finset.inter_eq_left.mpr (Finset.erase_subset a₀ S₀),
        Finset.card_erase_of_mem ha₀_mem, Nat.cast_sub hs_pos, Nat.cast_one]
      rw [le_div_iff₀ hs_pos_r]
      linarith
    have hprod : (6 : ℝ) / 7 ≤ ((iid μ₁ m₁).toOuterMeasure E₁).toReal *
        ((iid μ₂ m₂).toOuterMeasure E₂).toReal := by
      nlinarith
    exact le_trans hprod hprob_ge
  -- Conclude both the charitable and literal refutation bounds.
  constructor
  · -- Charitable bound: `Pr[Good] ≤ Pr[res j₀ ≠ false] ≤ 1/7`.
    have hbind_eq :
        ((alg2CharitablePMF hn w hwpos P ε m₁ m₂ T).toOuterMeasure Good).toReal =
          ∑ res : Fin P.numIntervals → Bool,
            ((alg2Stage1PMF w hwpos P ε m₁ m₂) res).toReal *
              ((if alg2RejectedSet res = ∅ then alg2EmptyFallbackPMF hn w P
                else (iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun samp =>
                  alg2MainEstimate w P (alg2RejectedSet res) samp).toOuterMeasure Good).toReal := by
      unfold alg2CharitablePMF
      have henn :
          (((alg2Stage1PMF w hwpos P ε m₁ m₂).bind fun res =>
              if alg2RejectedSet res = ∅ then alg2EmptyFallbackPMF hn w P
              else (iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun samp =>
                alg2MainEstimate w P (alg2RejectedSet res) samp).toOuterMeasure Good) =
          ∑ res : Fin P.numIntervals → Bool,
            (alg2Stage1PMF w hwpos P ε m₁ m₂) res *
              (if alg2RejectedSet res = ∅ then alg2EmptyFallbackPMF hn w P
               else (iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun samp =>
                 alg2MainEstimate w P (alg2RejectedSet res) samp).toOuterMeasure Good := by
        rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      rw [henn, ENNReal.toReal_sum (fun res _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _))]
      refine Finset.sum_congr rfl fun res _ => ENNReal.toReal_mul
    rw [hbind_eq]
    have hle_true :
        (∑ res : Fin P.numIntervals → Bool,
          ((alg2Stage1PMF w hwpos P ε m₁ m₂) res).toReal *
            ((if alg2RejectedSet res = ∅ then alg2EmptyFallbackPMF hn w P
              else (iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun samp =>
                alg2MainEstimate w P (alg2RejectedSet res) samp).toOuterMeasure Good).toReal) ≤
        ((alg2Stage1PMF w hwpos P ε m₁ m₂).toOuterMeasure
          {res : Fin P.numIntervals → Bool | res j₀ = true}).toReal := by
      rw [toOuterMeasure_apply_toReal]
      refine Finset.sum_le_sum fun res _ => ?_
      by_cases hres : res j₀ = true
      · simp only [Set.mem_ofPred_eq, hres, ↓reduceIte]
        have hle1 : ((if alg2RejectedSet res = ∅ then alg2EmptyFallbackPMF hn w P
              else (iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun samp =>
                alg2MainEstimate w P (alg2RejectedSet res) samp).toOuterMeasure Good).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using toOuterMeasure_le_one _ _)
        nlinarith [ENNReal.toReal_nonneg (a := (alg2Stage1PMF w hwpos P ε m₁ m₂) res)]
      · have hfalse : res j₀ = false := Bool.eq_false_iff.mpr hres
        have hne : alg2RejectedSet res ≠ ∅ := by
          intro hempty
          have hmem : j₀ ∈ alg2RejectedSet res :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty _ hmem
        simp [Set.mem_ofPred_eq, hres, hne, hmain_zero]
    have htrue_prob :
        ((alg2Stage1PMF w hwpos P ε m₁ m₂).toOuterMeasure
          {res : Fin P.numIntervals → Bool | res j₀ = true}).toReal ≤ 1 / 7 := by
      have hmap :
          ((alg2Stage1PMF w hwpos P ε m₁ m₂).map (fun res => res j₀)) =
            uniformityTestPMF w (P.interval j₀)
              (fun i _ => (hwpos i).le)
              (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j₀))
              ε m₁ m₂ :=
        piFin_map_eval _ j₀
      have hmeas :
          ((alg2Stage1PMF w hwpos P ε m₁ m₂).toOuterMeasure
            {res : Fin P.numIntervals → Bool | res j₀ = true}).toReal =
          (((alg2Stage1PMF w hwpos P ε m₁ m₂).map (fun res => res j₀)) true).toReal := by
        have hpre :
            {res : Fin P.numIntervals → Bool | res j₀ = true} =
              (fun res : Fin P.numIntervals → Bool => res j₀) ⁻¹' {true} := rfl
        rw [hpre, ← PMF.toOuterMeasure_map_apply]
        have hs_set : ({true} : Set Bool) = (({true} : Finset Bool) : Set Bool) := by simp
        rw [hs_set, toOuterMeasure_finset_toReal, Finset.sum_singleton]
      rw [hmeas, hmap]
      have hsum_bool :
          (uniformityTestPMF w (P.interval j₀) (fun i _ => (hwpos i).le)
              (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j₀)) ε m₁ m₂ true).toReal +
            (uniformityTestPMF w (P.interval j₀) (fun i _ => (hwpos i).le)
              (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j₀)) ε m₁ m₂ false).toReal =
          1 := by
        have htot := sum_toReal (uniformityTestPMF w (P.interval j₀) (fun i _ => (hwpos i).le)
          (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j₀)) ε m₁ m₂)
        rw [Fintype.sum_bool] at htot
        exact htot
      linarith
    exact le_trans hle_true htrue_prob
  · -- Literal bound: `Pr[Good] = 0`.
    unfold alg2LiteralPMF
    have henn :
        (((alg2Stage1PMF w hwpos P ε m₁ m₂).bind fun res =>
            (iid (weightPMF w (fun i => (hwpos i).le) hW) T).map fun samp =>
              alg2MainEstimate w P (alg2RejectedSet res) samp).toOuterMeasure Good) = 0 := by
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun res _ => ?_
      rw [hmain_zero, mul_zero]
    rw [henn, ENNReal.toReal_zero]

/-- On a constant weight universe `w _ = 1` (`J = ∅` with probability `1`), the `If J = ∅`
branch of Algorithm 2 outputs `W`, violating the literal upper bound `W_hat ≤ (1 - ε) W` of
Theorem 5 (`main.tex:273`). -/
public theorem not_alg2_literal_upper_constant {n m₁ m₂ T : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε0 : 0 < ε) (P : IntervalPartition n) :
    let w : Fin n → ℝ := fun _ => 1
    let hwpos : ∀ i, 0 < w i := fun _ => zero_lt_one
    ((alg2CharitablePMF hn w hwpos P ε m₁ m₂ T).toOuterMeasure
      {W_hat | W_hat ≤ (1 - ε) * totalWeight w}).toReal = 0 := by
  intro w hwpos
  have hW_eq : totalWeight w = (n : ℝ) := by simp [w]
  have hstage1 : alg2Stage1PMF w hwpos P ε m₁ m₂ = PMF.pure (fun _ => true) := by
    ext res
    unfold alg2Stage1PMF
    rw [piFin_apply]
    have heach : ∀ j : Fin P.numIntervals,
        uniformityTestPMF w (P.interval j) (fun i _ => (hwpos i).le)
          (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j)) ε m₁ m₂ =
          PMF.pure true := by
      intro j
      have hunif :
          condWeightPMF w (P.interval j) (fun i _ => (hwpos i).le)
            (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j)) =
          uniformSubsetPMF (P.interval j) (P.interval_nonempty j) := by
        ext i
        have h1 :
            (condWeightPMF w (P.interval j) (fun i _ => (hwpos i).le)
              (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j)) i).toReal =
            (uniformSubsetPMF (P.interval j) (P.interval_nonempty j) i).toReal := by
          rw [condWeightPMF_apply_toReal, uniformSubsetPMF_apply_toReal]
          by_cases hi : i ∈ P.interval j
          · simp [w, hi]
          · simp [hi]
        exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h1
      have htrue := uniformityTest_accept_of_uniform (fun i _ => (hwpos i).le)
        (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j)) hε0.le m₁ m₂ hunif
      ext b
      cases b with
      | true =>
        rw [PMF.pure_apply_self]
        exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mp
          (by simpa using htrue)
      | false =>
        have hsum := sum_toReal (uniformityTestPMF w (P.interval j) (fun i _ => (hwpos i).le)
          (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j)) ε m₁ m₂)
        rw [Fintype.sum_bool, htrue] at hsum
        have hf0 : (uniformityTestPMF w (P.interval j) (fun i _ => (hwpos i).le)
          (Finset.sum_pos (fun i _ => hwpos i) (P.interval_nonempty j)) ε m₁ m₂ false).toReal = 0 :=
          by linarith
        rw [PMF.pure_apply]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (ENNReal.toReal_eq_zero_iff _).mp hf0 |>.resolve_right (PMF.apply_ne_top _ _)
    simp_rw [heach, PMF.pure_apply]
    by_cases h : res = fun _ => true
    · subst h; simp
    · have hex : ∃ j, res j ≠ true := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      simp only [h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  have hpure : alg2CharitablePMF hn w hwpos P ε m₁ m₂ T = PMF.pure (totalWeight w) := by
    unfold alg2CharitablePMF
    rw [hstage1, PMF.pure_bind]
    have hempty : alg2RejectedSet (fun _ : Fin P.numIntervals => true) = ∅ := by
      ext j; simp [alg2RejectedSet]
    simp only [hempty, ↓reduceIte, alg2EmptyFallbackPMF, w, mul_one, hW_eq]
  rw [hpure]
  have hn_pos : (0 : ℝ) < totalWeight w := by rw [hW_eq]; exact_mod_cast hn
  have hnot : totalWeight w ∉ {W_hat | W_hat ≤ (1 - ε) * totalWeight w} := by
    simp only [Set.mem_ofPred_eq, not_le]
    nlinarith
  have hzero :
      (PMF.pure (totalWeight w)).toOuterMeasure {W_hat | W_hat ≤ (1 - ε) * totalWeight w} = 0 := by
    rw [toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_eq_zero_iff.mpr fun x => ?_
    by_cases hx : x = totalWeight w
    · subst hx; simp [Set.indicator_of_notMem hnot]
    · simp [PMF.pure_apply, hx]
  rw [hzero, ENNReal.toReal_zero]

/-- Standing-hypothesis non-vacuity witness for Theorem 5 (`thm: sum mono`, `main.tex:272-274`):
all standing and local hypotheses are jointly satisfied on a non-degenerate monotonically
non-increasing strictly positive universe with a nontrivial Birgé partition. -/
public theorem sumMono_hypotheses_nonvacuous :
    ∃ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      (∀ i, 0 < w i) ∧
      Antitone w ∧
      w ⟨0, hn⟩ ≠ w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧
      2 ≤ ((birgePartition n (alg2BirgeParam ε / 2)).numIntervals) := by
  have hη : 0 < alg2BirgeParam (1 / 4) / 2 := half_pos (alg2BirgeParam_pos (by norm_num))
  rcases birgePartition_exists_large_interval hη 10 with ⟨n, j₀, hn, hs10, htail⟩
  let P := birgePartition n (alg2BirgeParam (1 / 4) / 2)
  change 10 ≤ (P.interval j₀).card at hs10
  change 100 * (P.interval j₀).card ≤ n - P.bounds (j₀.1 + 1) at htail
  refine ⟨n, hn, fun i => if i.1 = 0 then 2 else 1, 1 / 4, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i; by_cases h : i.1 = 0 <;> simp [h]
  · intro a b hab
    by_cases ha : a.1 = 0
    · by_cases hb : b.1 = 0 <;> simp [ha, hb]
    · have hb : b.1 ≠ 0 := by omega
      simp [ha, hb]
  · have hn2 : 2 ≤ n := by
      have hcard : (P.interval j₀).card ≤ n := by
        simpa using Finset.card_le_univ (P.interval j₀)
      omega
    have hne : n - 1 ≠ 0 := by omega
    simp [hne]
  · have hlt : P.bounds (j₀.1 + 1) < n := by omega
    have hne : j₀.1 + 1 < P.numIntervals := by
      by_contra hge
      push Not at hge
      have heq := P.bounds_ge (j₀.1 + 1) hge
      omega
    change 2 ≤ P.numIntervals
    omega

/-! ### Remark (`main.tex:288-290`) -/

/-- First claim of Remark (`main.tex:289`): if `w` is monotonically non-increasing and
`w(0) = w(n - 1)`, then all weights are equal and `W = n * w(0)`. -/
public theorem totalWeight_eq_mul_of_antitone_endpoints_eq {n : ℕ} (hn : 0 < n)
    {w : Fin n → ℝ} (hanti : Antitone w)
    (heq : w ⟨0, hn⟩ = w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    totalWeight w = (n : ℝ) * w ⟨0, hn⟩ := by
  have hall : ∀ i : Fin n, w i = w ⟨0, hn⟩ := by
    intro i
    have h1 : w i ≤ w ⟨0, hn⟩ := hanti (Nat.zero_le i.1)
    have h2 : w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ w i :=
      hanti (show i ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from Nat.le_sub_one_of_lt i.2)
    linarith
  calc
    totalWeight w = ∑ _i : Fin n, w ⟨0, hn⟩ := Finset.sum_congr rfl fun i _ => hall i
    _ = (n : ℝ) * w ⟨0, hn⟩ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Refutation of the second claim in Remark (`main.tex:289`): having `J = ∅` with probability `1`
does NOT imply that the conditional distribution on an interval `S` is uniform, nor that
`|S| * w(i) = W(S)` for a sampled point `i ∈ S`. -/
public theorem not_empty_reject_implies_uniform {ε : ℝ} (hε0 : 0 < ε) (m₁ m₂ : ℕ) :
    let w : Fin 2 → ℝ := ![1 + ε / 4, 1]
    let hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
      intro i _; fin_cases i <;> simp [w]; linarith
    let hS : 0 < subsetWeight w Finset.univ := by
      simp only [subsetWeight_univ, w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    Antitone w ∧
    (uniformityTestPMF w Finset.univ hw hS ε m₁ m₂ true).toReal = 1 ∧
    condWeightPMF w Finset.univ hw hS ≠ uniformSubsetPMF Finset.univ Finset.univ_nonempty ∧
    (2 : ℝ) * w 0 ≠ totalWeight w := by
  intro w hw hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [w]; linarith
  · refine uniformityTestPMF_accept_eq_one_of_forall hw hS ε m₁ m₂ ?_
    intro i _ j _
    fin_cases i <;> fin_cases j <;> simp [w] <;> nlinarith
  · intro hEq
    have h0 := congrArg (fun μ => (μ 0).toReal) hEq
    rw [condWeightPMF_apply_toReal hw hS 0, uniformSubsetPMF_apply_toReal] at h0
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
      subsetWeight_univ, w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0
    have hden : (0 : ℝ) < (1 + ε / 4) + 1 := by linarith
    have hcross := (div_eq_div_iff hden.ne' (by norm_num : (2 : ℝ) ≠ 0)).mp h0
    linarith
  · simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith

/-! ### Repaired Monotone Sum Estimator via Birgé Partitioning -/

/-- Repaired non-adaptive monotone sum estimator: draws one uniform conditional sample `x_j`
from each interval `P.interval j` and returns `∑ j, |I_j| * w(x_j)`. -/
public noncomputable def birgeSumEstimatePMF {n : ℕ} (w : Fin n → ℝ)
    (P : IntervalPartition n) : PMF ℝ :=
  (piFin fun j => uniformSubsetPMF (P.interval j) (P.interval_nonempty j)).map fun xs =>
    ∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (xs j)

/-- Deterministic `(1 ± ε)` approximation guarantee of the repaired Birgé monotone sum estimator
using `P = birgePartition n (ε / 6)`: requires `≤ (12 / ε) * log (n * ε / 3 + 1) + 1`
non-adaptive uniform conditional samples (zero weighted samples) and returns `W_hat` satisfying
`(1 - ε) * W ≤ W_hat ≤ (1 + ε) * W` with probability `1`. -/
public theorem birgeSumEstimate_approx {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hanti : Antitone w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := birgePartition n (ε / 6)
    ((P.numIntervals : ℝ) ≤ (12 / ε) * Real.log ((n : ℝ) * ε / 3 + 1) + 1) ∧
    ((birgeSumEstimatePMF w P).toOuterMeasure
      {W_hat | (1 - ε) * totalWeight w ≤ W_hat ∧ W_hat ≤ (1 + ε) * totalWeight w}).toReal = 1 := by
  intro P
  have hη0 : 0 < ε / 6 := by linarith
  have hη1 : ε / 6 ≤ 1 / 2 := by linarith
  constructor
  · have h := birgePartition_numIntervals_le n hη0 (by linarith)
    have h1 : 2 / (ε / 6) = 12 / ε := by field_simp; ring
    have h2 : 2 * (n : ℝ) * (ε / 6) + 1 = (n : ℝ) * ε / 3 + 1 := by ring
    rwa [h1, h2] at h
  · have hosc := birgePartition_oscillation_le hw hanti hη0 hη1
    have hosc_eq : 6 * (ε / 6) * totalWeight w = ε * totalWeight w := by ring
    rw [hosc_eq] at hosc
    set Good : Set ℝ :=
      {W_hat | (1 - ε) * totalWeight w ≤ W_hat ∧ W_hat ≤ (1 + ε) * totalWeight w}
    have hsupp :
        ∀ xs ∈ (piFin fun j => uniformSubsetPMF (P.interval j) (P.interval_nonempty j)).support,
          (∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (xs j)) ∈ Good := by
      intro xs hxs
      rw [mem_support_piFin_iff] at hxs
      have hmem : ∀ j : Fin P.numIntervals, xs j ∈ P.interval j := fun j =>
        (mem_support_uniformOfFinset_iff (P.interval_nonempty j) (xs j)).mp (hxs j)
      have hW_split : totalWeight w = ∑ j : Fin P.numIntervals, subsetWeight w (P.interval j) :=
        P.sum_eq_sum_intervals w
      have hlow : ∀ j : Fin P.numIntervals,
          ((P.interval j).card : ℝ) * w (P.rightElem j) ≤ subsetWeight w (P.interval j) := by
        intro j
        calc
          ((P.interval j).card : ℝ) * w (P.rightElem j)
            = ∑ _i ∈ P.interval j, w (P.rightElem j) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ P.interval j, w i :=
              Finset.sum_le_sum fun i hi => hanti (P.le_rightElem_of_mem hi)
      have hhigh : ∀ j : Fin P.numIntervals,
          subsetWeight w (P.interval j) ≤ ((P.interval j).card : ℝ) * w (P.leftElem j) := by
        intro j
        calc
          ∑ i ∈ P.interval j, w i
            ≤ ∑ _i ∈ P.interval j, w (P.leftElem j) :=
              Finset.sum_le_sum fun i hi => hanti (P.leftElem_le_of_mem hi)
          _ = ((P.interval j).card : ℝ) * w (P.leftElem j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hxs_ge : ∀ j : Fin P.numIntervals,
          ((P.interval j).card : ℝ) * w (P.rightElem j) ≤
            ((P.interval j).card : ℝ) * w (xs j) := fun j =>
        mul_le_mul_of_nonneg_left (hanti (P.le_rightElem_of_mem (hmem j))) (Nat.cast_nonneg _)
      have hxs_le : ∀ j : Fin P.numIntervals,
          ((P.interval j).card : ℝ) * w (xs j) ≤
            ((P.interval j).card : ℝ) * w (P.leftElem j) := fun j =>
        mul_le_mul_of_nonneg_left (hanti (P.leftElem_le_of_mem (hmem j))) (Nat.cast_nonneg _)
      have hdiff_sum :
          (∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (P.leftElem j)) -
            (∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (P.rightElem j)) ≤
          ε * totalWeight w := by
        rw [← Finset.sum_sub_distrib]
        have hrew :
            (∑ j : Fin P.numIntervals,
              (((P.interval j).card : ℝ) * w (P.leftElem j) -
                ((P.interval j).card : ℝ) * w (P.rightElem j))) =
            ∑ j : Fin P.numIntervals,
              ((P.interval j).card : ℝ) * (w (P.leftElem j) - w (P.rightElem j)) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        exact hosc
      have hsum_low : (∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (P.rightElem j)) ≤
          totalWeight w := by
        rw [hW_split]; exact Finset.sum_le_sum fun j _ => hlow j
      have hsum_high : totalWeight w ≤
          ∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (P.leftElem j) := by
        rw [hW_split]; exact Finset.sum_le_sum fun j _ => hhigh j
      have hsum_xs_ge :
          (∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (P.rightElem j)) ≤
            ∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (xs j) :=
        Finset.sum_le_sum fun j _ => hxs_ge j
      have hsum_xs_le :
          (∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (xs j)) ≤
            ∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (P.leftElem j) :=
        Finset.sum_le_sum fun j _ => hxs_le j
      exact ⟨by linarith, by linarith⟩
    have hcompl0 : (birgeSumEstimatePMF w P).toOuterMeasure Goodᶜ = 0 := by
      unfold birgeSumEstimatePMF
      rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_eq_zero_iff.mpr fun xs => ?_
      by_cases hxs :
          xs ∈ (piFin fun j => uniformSubsetPMF (P.interval j) (P.interval_nonempty j)).support
      · have hnot :
            xs ∉ (fun xs => ∑ j : Fin P.numIntervals, ((P.interval j).card : ℝ) * w (xs j)) ⁻¹'
              Goodᶜ := by
          simp [hsupp xs hxs]
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · have h0 :
            (piFin fun j => uniformSubsetPMF (P.interval j) (P.interval_nonempty j)) xs = 0 := by
          rwa [PMF.mem_support_iff, not_not] at hxs
        simp [h0]
    have hadd := toOuterMeasure_toReal_add_compl (birgeSumEstimatePMF w P) Good
    rw [hcompl0, ENNReal.toReal_zero, add_zero] at hadd
    exact hadd

/-! ### Subsection 3.1: Unimodal Minimum-Finding Refutation & Strictly-Unimodal Repair -/

/-- Adaptive deterministic `EVAL`-query decision tree returning an index in `Fin n`. -/
public inductive EvalDecisionTree (n : ℕ) : Type
  /-- Terminate and return an index `idx : Fin n`. -/
  | done (idx : Fin n) : EvalDecisionTree n
  /-- Query the weight `w(i)` and branch adaptively on the returned value. -/
  | query (i : Fin n) (next : ℝ → EvalDecisionTree n) : EvalDecisionTree n

namespace EvalDecisionTree

/-- Execute an `EVAL` decision tree on a weight oracle `w : Fin n → ℝ`. -/
public def eval {n : ℕ} : EvalDecisionTree n → (Fin n → ℝ) → Fin n
  | .done idx, _ => idx
  | .query i next, w => (next (w i)).eval w

/-- Set of indices queried by `T` during its execution on oracle `w`. -/
public def queried {n : ℕ} : EvalDecisionTree n → (Fin n → ℝ) → Finset (Fin n)
  | .done _, _ => ∅
  | .query i next, w => insert i ((next (w i)).queried w)

/-- Number of `EVAL` queries made by `T` on oracle `w`. -/
public def queryCount {n : ℕ} : EvalDecisionTree n → (Fin n → ℝ) → ℕ
  | .done _, _ => 0
  | .query i next, w => 1 + (next (w i)).queryCount w

/-- The number of distinct queried indices is at most `queryCount`. -/
public theorem card_queried_le_queryCount {n : ℕ} (T : EvalDecisionTree n) (w : Fin n → ℝ) :
    (T.queried w).card ≤ T.queryCount w := by
  induction T with
  | done _ => simp [queried, queryCount]
  | query i next ih =>
    simp only [queried, queryCount]
    have h1 := Finset.card_insert_le i ((next (w i)).queried w)
    have h2 := ih (w i)
    omega

/-- Two oracles agreeing on all indices queried by `T` produce the same output. -/
public theorem eval_eq_of_eq_on_queried {n : ℕ} (T : EvalDecisionTree n) {w₁ w₂ : Fin n → ℝ}
    (h : ∀ i ∈ T.queried w₁, w₁ i = w₂ i) : T.eval w₁ = T.eval w₂ := by
  induction T with
  | done _ => rfl
  | query i next ih =>
    have hi : w₁ i = w₂ i := h i (Finset.mem_insert_self i _)
    simp only [eval, ← hi]
    exact ih (w₁ i) fun j hj => h j (Finset.mem_insert_of_mem hj)

end EvalDecisionTree

/-- **Case-2 Refutation of the `O(log n)` `EVAL` minimum-finding claim (`main.tex:297,306-307`)
on non-strict unimodal universes**: for every `n ≥ 2` and every deterministic adaptive `EVAL`
decision tree `T` making fewer than `n - 1` queries on the constant weight oracle `w ≡ 2`,
there exists a strictly positive unimodal weight vector `w : Fin n → ℝ` (decreasing up to a
unique valley `k`, then increasing) such that `T.eval w` fails to return the minimum index. -/
public theorem not_eval_findMin_unimodal_sublinear {n : ℕ} (hn : 2 ≤ n)
    (T : EvalDecisionTree n) (hq : T.queryCount (fun _ => (2 : ℝ)) < n - 1) :
    ∃ (w : Fin n → ℝ),
      (∀ i, 0 < w i) ∧ IsUnimodal w ∧ ∃ k : Fin n, w k < w (T.eval w) := by
  classical
  set w₀ : Fin n → ℝ := fun _ => 2
  set Q := T.queried w₀
  set i₀ := T.eval w₀
  have hcardQ : (insert i₀ Q).card < n := by
    have h1 := Finset.card_insert_le i₀ Q
    have h2 : Q.card ≤ T.queryCount w₀ := T.card_queried_le_queryCount w₀
    omega
  have hex : ∃ k : Fin n, k ∉ insert i₀ Q := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ insert i₀ Q := fun k _ => hall k
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases hex with ⟨k, hk⟩
  have hkne : k ≠ i₀ := fun h => hk (by simp [h])
  have hkQ : k ∉ Q := fun h => hk (Finset.mem_insert_of_mem h)
  let w : Fin n → ℝ := fun i => if i = k then 1 else 2
  refine ⟨w, ?_, ?_, k, ?_⟩
  · intro i; by_cases h : i = k <;> simp [w, h]
  · rw [isUnimodal_iff]
    refine ⟨k, ?_, ?_⟩
    · intro a b hab hbk
      by_cases ha : a = k
      · have hb : b = k := le_antisymm hbk (ha ▸ hab)
        simp [w, ha, hb]
      · by_cases hb : b = k <;> simp [w, ha, hb]
    · intro a b hka hab
      by_cases hb : b = k
      · have ha : a = k := le_antisymm (hb ▸ hab) hka
        simp [w, ha, hb]
      · by_cases ha : a = k <;> simp [w, ha, hb]
  · have heval : T.eval w₀ = T.eval w := by
      refine T.eval_eq_of_eq_on_queried fun j hj => ?_
      have hjne : j ≠ k := fun h => hkQ (h ▸ hj)
      simp [w₀, w, hjne]
    rw [← heval]
    have hne : T.eval w₀ ≠ k := Ne.symm hkne
    simp [w, hne]

/-- Binary-search `EVAL` decision tree on an index subinterval `[lo, hi] ⊆ Fin n`. -/
private noncomputable def binarySearchTree {n : ℕ} (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < n) :
    EvalDecisionTree n :=
  if h : lo = hi then
    .done ⟨lo, lt_of_le_of_lt hlo hhi⟩
  else
    let mid := (lo + hi) / 2
    have hmid_lt : mid < hi := by omega
    have hmid1_le : mid + 1 ≤ hi := by omega
    .query ⟨mid, lt_trans hmid_lt hhi⟩ fun wmid =>
      .query ⟨mid + 1, lt_of_le_of_lt hmid1_le hhi⟩ fun wmid1 =>
        if wmid < wmid1 then
          binarySearchTree lo mid (by omega) (lt_trans hmid_lt hhi)
        else
          binarySearchTree (mid + 1) hi hmid1_le hhi
termination_by hi - lo

/-- Adaptive binary search `EVAL` decision tree for finding the unique minimum index of a
strictly unimodal weight vector on `Fin n` (`n ≥ 1`). -/
public noncomputable def findMinStrictUnimodal (n : ℕ) (hn : 0 < n) : EvalDecisionTree n :=
  binarySearchTree 0 (n - 1) (Nat.zero_le _) (Nat.sub_lt hn Nat.one_pos)

private lemma binarySearchTree_spec {n : ℕ} (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < n)
    {w : Fin n → ℝ} {m : Fin n}
    (hdec : ∀ i j : Fin n, i < j → j ≤ m → w j < w i)
    (hinc : ∀ i j : Fin n, m ≤ i → i < j → w i < w j)
    (hmlo : lo ≤ m.1) (hmhi : m.1 ≤ hi) :
    (binarySearchTree lo hi hlo hhi).eval w = m := by
  unfold binarySearchTree
  split_ifs with h
  · simp only [EvalDecisionTree.eval]
    ext
    dsimp
    omega
  · set mid := (lo + hi) / 2
    have hmid_lt : mid < hi := by omega
    have hmid1_le : mid + 1 ≤ hi := by omega
    simp only [EvalDecisionTree.eval]
    split_ifs with hcmp
    · have hm_le : m.1 ≤ mid := by
        by_contra hgt
        push Not at hgt
        have hlt : w ⟨mid + 1, lt_of_le_of_lt hmid1_le hhi⟩ <
            w ⟨mid, lt_trans hmid_lt hhi⟩ :=
          hdec ⟨mid, lt_trans hmid_lt hhi⟩ ⟨mid + 1, lt_of_le_of_lt hmid1_le hhi⟩
            (by change mid < mid + 1; omega) (by change mid + 1 ≤ m.1; omega)
        linarith
      exact binarySearchTree_spec lo mid (by omega) (lt_trans hmid_lt hhi)
        hdec hinc hmlo hm_le
    · have hle_m : mid + 1 ≤ m.1 := by
        by_contra hlt
        push Not at hlt
        have hgt : w ⟨mid, lt_trans hmid_lt hhi⟩ <
            w ⟨mid + 1, lt_of_le_of_lt hmid1_le hhi⟩ :=
          hinc ⟨mid, lt_trans hmid_lt hhi⟩ ⟨mid + 1, lt_of_le_of_lt hmid1_le hhi⟩
            (by change m.1 ≤ mid; omega) (by change mid < mid + 1; omega)
        linarith
      exact binarySearchTree_spec (mid + 1) hi hmid1_le hhi hdec hinc hle_m hmhi
termination_by hi - lo

private lemma binarySearchTree_queryCount_le {n : ℕ} (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < n)
    (w : Fin n → ℝ) :
    (binarySearchTree lo hi hlo hhi).queryCount w ≤ 2 * Nat.clog 2 (hi - lo + 1) := by
  unfold binarySearchTree
  split_ifs with h
  · simp [EvalDecisionTree.queryCount]
  · set mid := (lo + hi) / 2
    have hmid_lt : mid < hi := by omega
    have hmid1_le : mid + 1 ≤ hi := by omega
    simp only [EvalDecisionTree.queryCount]
    have hpos : 1 < hi - lo + 1 := by omega
    have hclog_step : Nat.clog 2 (hi - lo + 1) = Nat.clog 2 ((hi - lo + 1 + 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by norm_num) hpos
    split_ifs with hcmp
    · have ih := binarySearchTree_queryCount_le lo mid (by omega) (lt_trans hmid_lt hhi) w
      have hlen : mid - lo + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
      have hmono : Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 ((hi - lo + 1 + 1) / 2) :=
        Nat.clog_mono_right 2 hlen
      change 1 + (1 + (binarySearchTree lo mid (by omega) (lt_trans hmid_lt hhi)).queryCount w) ≤ _
      omega
    · have ih := binarySearchTree_queryCount_le (mid + 1) hi hmid1_le hhi w
      have hlen : hi - (mid + 1) + 1 ≤ (hi - lo + 1 + 1) / 2 := by omega
      have hmono : Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 ((hi - lo + 1 + 1) / 2) :=
        Nat.clog_mono_right 2 hlen
      change 1 + (1 + (binarySearchTree (mid + 1) hi hmid1_le hhi).queryCount w) ≤ _
      omega
termination_by hi - lo

/-- Correctness and `O(log n)` query complexity of `findMinStrictUnimodal` on strictly unimodal
weight vectors (`main.tex:297,306-307`, repaired to strict unimodality). -/
public theorem findMinStrictUnimodal_spec {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (huni : IsStrictUnimodal w) :
    (∀ i : Fin n, w ((findMinStrictUnimodal n hn).eval w) ≤ w i) ∧
    (findMinStrictUnimodal n hn).queryCount w ≤ 2 * (Nat.log 2 n + 1) := by
  rw [isStrictUnimodal_iff] at huni
  rcases huni with ⟨m, hdec, hinc⟩
  have heval : (findMinStrictUnimodal n hn).eval w = m :=
    binarySearchTree_spec 0 (n - 1) (Nat.zero_le _) (Nat.sub_lt hn Nat.one_pos)
      hdec hinc (Nat.zero_le _) (Nat.le_sub_one_of_lt m.2)
  constructor
  · intro i
    rw [heval]
    rcases lt_trichotomy i m with hlt | rfl | hgt
    · exact (hdec i m hlt le_rfl).le
    · exact le_rfl
    · exact (hinc m i le_rfl hgt).le
  · have hq := binarySearchTree_queryCount_le 0 (n - 1) (Nat.zero_le _)
      (Nat.sub_lt hn Nat.one_pos) w
    have hsub : n - 1 - 0 + 1 = n := by omega
    rw [hsub] at hq
    have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_pow_succ_log_self (by norm_num) n).le
    change (binarySearchTree 0 (n - 1) _ _).queryCount w ≤ _
    omega

private noncomputable def birgeSplitPMF {n : ℕ} (w : Fin n → ℝ) (ε : ℝ) (m : Fin n) : PMF ℝ :=
  let n₁ := m.1 + 1
  let n₂ := n - n₁
  let w₁ : Fin n₁ → ℝ := fun i => w ⟨i.1, by omega⟩
  let w₂ : Fin n₂ → ℝ := fun i => w ⟨n₁ + i.1, by omega⟩
  let P₁ := birgePartition n₁ (ε / 6)
  let P₂ := (birgePartition n₂ (ε / 6)).reverse
  (birgeSumEstimatePMF w₁ P₁).bind fun W₁ =>
    (birgeSumEstimatePMF w₂ P₂).map fun W₂ => W₁ + W₂

/-- Repaired Birgé sum estimator for a strictly unimodal universe: locates the valley `m` via
`findMinStrictUnimodal` in `≤ 2 * (Nat.log 2 n + 1)` adaptive `EVAL` queries, then applies the
Birgé one-sample-per-interval estimator to the non-increasing left half `[0, m]` and the
reversed non-decreasing right half `[m + 1, n)`. -/
public noncomputable def birgeUnimodalSumEstimatePMF {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (ε : ℝ) : PMF ℝ :=
  birgeSplitPMF w ε ((findMinStrictUnimodal n hn).eval w)

private lemma birgeSumEstimatePMF_reverse {n : ℕ} (w : Fin n → ℝ) (P : IntervalPartition n) :
    birgeSumEstimatePMF w P.reverse =
      birgeSumEstimatePMF (fun i => w i.rev) P := by
  rcases P with ⟨k, bounds, h0, hge, hstep⟩
  let P : IntervalPartition n := ⟨k, bounds, h0, hge, hstep⟩
  change birgeSumEstimatePMF w P.reverse = birgeSumEstimatePMF (fun i => w i.rev) P
  unfold birgeSumEstimatePMF
  let e : (Fin k → Fin n) ≃ (Fin k → Fin n) :=
    { toFun := fun xs j => (xs j.rev).rev
      invFun := fun ys j => (ys j.rev).rev
      left_inv := fun xs => by funext j; simp [Fin.rev_rev]
      right_inv := fun ys => by funext j; simp [Fin.rev_rev] }
  have hpi :
      (piFin fun j : Fin k =>
        uniformSubsetPMF (P.reverse.interval j) (P.reverse.interval_nonempty j)) =
      (piFin fun j : Fin k =>
        uniformSubsetPMF (P.interval j) (P.interval_nonempty j)).map e := by
    ext ys
    rw [map_equiv_apply, piFin_apply, piFin_apply]
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hrev : P.reverse.interval j.rev = (P.interval j).map Fin.revPerm.toEmbedding :=
      P.reverse_interval_rev j
    simp only [uniformOfFinset_apply, Fin.revPerm_apply, e, Equiv.coe_fn_symm_mk,
      hrev, Finset.mem_map, Finset.card_map, Equiv.coe_toEmbedding]
    have hiff : (∃ a ∈ P.interval j, a.rev = ys j.rev) ↔ (ys j.rev).rev ∈ P.interval j := by
      constructor
      · rintro ⟨a, ha, heq⟩
        rw [← heq, Fin.rev_rev]
        exact ha
      · intro h
        exact ⟨(ys j.rev).rev, h, Fin.rev_rev _⟩
    by_cases h : (ys j.rev).rev ∈ P.interval j
    · simp [h, hiff.mpr h]
    · simp [h, show ¬ ∃ a ∈ P.interval j, a.rev = ys j.rev by rwa [hiff]]
  change (piFin fun j : Fin k =>
      uniformSubsetPMF (P.reverse.interval j) (P.reverse.interval_nonempty j)).map
        (fun xs => ∑ j : Fin k, ((P.reverse.interval j).card : ℝ) * w (xs j)) =
    (piFin fun j : Fin k =>
      uniformSubsetPMF (P.interval j) (P.interval_nonempty j)).map
        (fun xs => ∑ j : Fin k, ((P.interval j).card : ℝ) * w (xs j).rev)
  rw [hpi, PMF.map_comp]
  congr 1
  funext xs
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrev : P.reverse.interval j.rev = (P.interval j).map Fin.revPerm.toEmbedding :=
    P.reverse_interval_rev j
  rw [Fin.revPerm_apply, hrev, Finset.card_map, Fin.rev_rev]

/-- Repaired Theorem 6 (`thm: sum unimodal`, `main.tex:305-307`, under strict unimodality):
combines `O(log n)` adaptive `EVAL` queries (`findMinStrictUnimodal`) with `O((1/ε) log(nε))`
non-adaptive uniform conditional samples to produce an estimate `W_hat` satisfying
`(1 - ε) W ≤ W_hat ≤ (1 + ε) W` with probability `1`. -/
public theorem birgeUnimodalSumEstimate_approx {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (huni : IsStrictUnimodal w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((findMinStrictUnimodal n hn).queryCount w ≤ 2 * (Nat.log 2 n + 1)) ∧
    ((birgeUnimodalSumEstimatePMF hn w ε).toOuterMeasure
      {W_hat | (1 - ε) * totalWeight w ≤ W_hat ∧ W_hat ≤ (1 + ε) * totalWeight w}).toReal = 1 := by
  have hfind := findMinStrictUnimodal_spec hn huni
  refine ⟨hfind.2, ?_⟩
  rw [isStrictUnimodal_iff] at huni
  rcases huni with ⟨m, hdec, hinc⟩
  have hm_eq : (findMinStrictUnimodal n hn).eval w = m :=
    binarySearchTree_spec 0 (n - 1) (Nat.zero_le _) (Nat.sub_lt hn Nat.one_pos)
      hdec hinc (Nat.zero_le _) (Nat.le_sub_one_of_lt m.2)
  set n₁ := m.1 + 1
  set n₂ := n - n₁
  let w₁ : Fin n₁ → ℝ := fun i => w ⟨i.1, by omega⟩
  let w₂ : Fin n₂ → ℝ := fun i => w ⟨n₁ + i.1, by omega⟩
  have hw₁ : ∀ i, 0 ≤ w₁ i := fun i => hw _
  have hw₂ : ∀ i, 0 ≤ w₂ i := fun i => hw _
  have hanti₁ : Antitone w₁ := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hdec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hlt (by change b.1 ≤ m.1; omega)).le
  have hmono₂ : Monotone w₂ := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hinc ⟨n₁ + a.1, by omega⟩ ⟨n₁ + b.1, by omega⟩
        (by change m.1 ≤ n₁ + a.1; omega) (by change n₁ + a.1 < n₁ + b.1; omega)).le
  -- Total weight splits as `totalWeight w = totalWeight w₁ + totalWeight w₂`.
  have hW_split : totalWeight w = totalWeight w₁ + totalWeight w₂ := by
    change (∑ i : Fin n, w i) = (∑ i : Fin n₁, w₁ i) + ∑ i : Fin n₂, w₂ i
    have hsplit_eq : n = n₁ + n₂ := by omega
    let e : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
      finSumFinEquiv.trans (finCongr hsplit_eq.symm)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
  -- Left half estimate lies in `[(1 - ε) W₁, (1 + ε) W₁]` with probability `1`.
  have h1 := (birgeSumEstimate_approx hw₁ hanti₁ hε0 hε1).2
  -- Right half estimate on `P₂.reverse` equals left-style estimate on `w₂ ∘ Fin.rev`.
  let w₂rev : Fin n₂ → ℝ := fun i => w₂ i.rev
  have hw₂rev : ∀ i, 0 ≤ w₂rev i := fun i => hw₂ i.rev
  have hanti₂ : Antitone w₂rev := fun a b hab => hmono₂ (Fin.rev_le_rev.mpr hab)
  have hW₂_eq : totalWeight w₂rev = totalWeight w₂ := by
    simpa [w₂rev] using Equiv.sum_comp Fin.revPerm w₂
  have h2_rev :
      birgeSumEstimatePMF w₂ (birgePartition n₂ (ε / 6)).reverse =
        birgeSumEstimatePMF w₂rev (birgePartition n₂ (ε / 6)) :=
    birgeSumEstimatePMF_reverse w₂ (birgePartition n₂ (ε / 6))
  have h2_prob :
      ((birgeSumEstimatePMF w₂ (birgePartition n₂ (ε / 6)).reverse).toOuterMeasure
        {W₂ | (1 - ε) * totalWeight w₂ ≤ W₂ ∧ W₂ ≤ (1 + ε) * totalWeight w₂}).toReal = 1 := by
    rw [h2_rev, ← hW₂_eq]
    exact (birgeSumEstimate_approx hw₂rev hanti₂ hε0 hε1).2
  -- Combine both probability-1 events under `bind` and `map`.
  set μ₁ := birgeSumEstimatePMF w₁ (birgePartition n₁ (ε / 6))
  set μ₂ := birgeSumEstimatePMF w₂ (birgePartition n₂ (ε / 6)).reverse
  set G₁ : Set ℝ := {x | (1 - ε) * totalWeight w₁ ≤ x ∧ x ≤ (1 + ε) * totalWeight w₁}
  set G₂ : Set ℝ := {y | (1 - ε) * totalWeight w₂ ≤ y ∧ y ≤ (1 + ε) * totalWeight w₂}
  set G : Set ℝ := {z | (1 - ε) * totalWeight w ≤ z ∧ z ≤ (1 + ε) * totalWeight w}
  have hcompl₁ : μ₁.toOuterMeasure G₁ᶜ = 0 := by
    have hadd := toOuterMeasure_toReal_add_compl μ₁ G₁
    have h0 : (μ₁.toOuterMeasure G₁ᶜ).toReal = 0 := by linarith
    by_contra hne
    have hpos : 0 < (μ₁.toOuterMeasure G₁ᶜ).toReal :=
      ENNReal.toReal_pos hne (toOuterMeasure_ne_top _ _)
    linarith
  have hcompl₂ : μ₂.toOuterMeasure G₂ᶜ = 0 := by
    have hadd := toOuterMeasure_toReal_add_compl μ₂ G₂
    have h0 : (μ₂.toOuterMeasure G₂ᶜ).toReal = 0 := by linarith
    by_contra hne
    have hpos : 0 < (μ₂.toOuterMeasure G₂ᶜ).toReal :=
      ENNReal.toReal_pos hne (toOuterMeasure_ne_top _ _)
    linarith
  have hsupp₁ : ∀ x ∈ μ₁.support, x ∈ G₁ := by
    intro x hx
    by_contra hnot
    have hle : μ₁ x ≤ μ₁.toOuterMeasure G₁ᶜ := by
      rw [toOuterMeasure_eq_tsum_mul_indicator]
      have hterm := le_tsum (f := fun a => μ₁ a * G₁ᶜ.indicator 1 a) x
      have hmem : x ∈ G₁ᶜ := hnot
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one] at hterm
      exact hterm
    rw [hcompl₁, nonpos_iff_eq_zero] at hle
    exact hx hle
  have hsupp₂ : ∀ y ∈ μ₂.support, y ∈ G₂ := by
    intro y hy
    by_contra hnot
    have hle : μ₂ y ≤ μ₂.toOuterMeasure G₂ᶜ := by
      rw [toOuterMeasure_eq_tsum_mul_indicator]
      have hterm := le_tsum (f := fun a => μ₂ a * G₂ᶜ.indicator 1 a) y
      have hmem : y ∈ G₂ᶜ := hnot
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one] at hterm
      exact hterm
    rw [hcompl₂, nonpos_iff_eq_zero] at hle
    exact hy hle
  have hres_eq : birgeUnimodalSumEstimatePMF hn w ε =
      μ₁.bind fun W₁ => μ₂.map fun W₂ => W₁ + W₂ :=
    congrArg (birgeSplitPMF w ε) hm_eq
  rw [hres_eq]
  have hcompl_tot : (μ₁.bind fun W₁ => μ₂.map fun W₂ => W₁ + W₂).toOuterMeasure Gᶜ = 0 := by
    rw [PMF.toOuterMeasure_bind_apply]
    refine tsum_eq_zero_iff.mpr fun x => ?_
    by_cases hx : x ∈ μ₁.support
    · have hxG := hsupp₁ x hx
      have hinner : (μ₂.map fun y => x + y).toOuterMeasure Gᶜ = 0 := by
        rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_eq_zero_iff.mpr fun y => ?_
        by_cases hy : y ∈ μ₂.support
        · have hyG := hsupp₂ y hy
          have hmemG : x + y ∈ G := by
            simp only [G, Set.mem_ofPred_eq, hW_split]
            constructor <;> linarith [hxG.1, hxG.2, hyG.1, hyG.2]
          have hnotmem : y ∉ (fun y => x + y) ⁻¹' Gᶜ := by
            simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
            exact hmemG
          rw [Set.indicator_of_notMem hnotmem, mul_zero]
        · have hy0 : μ₂ y = 0 := by rwa [PMF.mem_support_iff, not_not] at hy
          simp [hy0]
      rw [hinner, mul_zero]
    · have hx0 : μ₁ x = 0 := by rwa [PMF.mem_support_iff, not_not] at hx
      simp [hx0]
  have hadd := toOuterMeasure_toReal_add_compl (μ₁.bind fun W₁ => μ₂.map fun W₂ => W₁ + W₂) G
  rw [hcompl_tot, ENNReal.toReal_zero, add_zero] at hadd
  exact hadd

end Papers.arxiv_2504_15153
