module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.Theorem1FreshSeries
public import Papers.arxiv_2501_13086.Theorem1K2Finite

import Mathlib.Tactic.FinCases
import Papers.arxiv_2501_13086.Theorem1FreshTrieKernel

/-!
# Uniformized Rate Invariance and Certified Forward Hop-Count Radix Trie on `triLeafGraph`

This module establishes the discrete uniformized rate-scale invariance laws and the exact $m = 6$
forward fresh-timestamp ($\lambda_e = \infty$) hop-count coefficient on `triLeafGraph` for
`arXiv:2501.13086v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Scale invariance of uniformized jump-chain coefficients**:
   - `forwardDiscreteQualityCoeff_rate_indep`, `revCutDiscreteCoeff_rate_indep`.
2. **Explicit 12-edge uniformization encoding of `triLeafGraph`**:
   - `tlEdge`, `tlEdgeEquiv`, `tlWeight`, `tlEdgeRate_div_total`, and elementwise evaluation lemmas.
3. **Canonicalized forward state machine and certified radix trie DP**:
   - `forwardDiscreteQualityCoeff_triLeaf_six`: exact hop-count distribution of the forward
     fresh-timestamp process at vertex `1` after $6$ uniformized jumps, verified via a certified
     depth-indexed integer radix trie dynamic program.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

/-! ### 1. Rate-Scale Invariance of Discrete Uniformized Coefficients -/

section RateInvariance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} [NeZero k]

omit [DecidableEq V] in
private lemma fwdEdgeRate_eq_mul_one (rate : ℝ) (e : FwdEdge G) :
    fwdEdgeRate G rate e = rate * fwdEdgeRate G 1 e := by
  rw [fwdEdgeRate_eq_auxEdgeRate, fwdEdgeRate_eq_auxEdgeRate]
  simpa using auxEdgeRate_mul G rate 1 (fwdToAux G e)

omit [DecidableEq V] in
private lemma fwdTotalRate_eq_mul_one (rate : ℝ) :
    fwdTotalRate G rate = rate * fwdTotalRate G 1 := by
  rw [fwdTotalRate_def, fwdTotalRate_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ fwdEdgeRate_eq_mul_one G rate e

private lemma cutTotalRate_eq_mul_one (rate : ℝ) (S : Finset V) :
    cutTotalRate G rate S = rate * cutTotalRate G 1 S := by
  rw [cutTotalRate_def, cutTotalRate_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simpa using auxEdgeRate_mul G rate 1 e

/-- The discrete forward jump-chain coefficients are independent of `rate > 0`. -/
theorem forwardDiscreteQualityCoeff_rate_indep {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (i : V) (q : Option (Fin k)) (m : ℕ) :
    forwardDiscreteQualityCoeff G rate M i q m = forwardDiscreteQualityCoeff G 1 M i q m := by
  rw [forwardDiscreteQualityCoeff_def, forwardDiscreteQualityCoeff_def,
    discreteJumpCoeff_def, discreteJumpCoeff_def]
  refine Finset.sum_congr rfl fun es _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← fwdTotalRate_def, ← fwdTotalRate_def, fwdEdgeRate_eq_mul_one G rate,
    fwdTotalRate_eq_mul_one G rate, mul_div_mul_left _ _ hrate.ne']

/-- The discrete reversed boundary-cut coefficients are independent of `rate > 0`. -/
theorem revCutDiscreteCoeff_rate_indep {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (S : Finset V) (h0 : V → ℕ) (s : Fin k) (m : ℕ) :
    revCutDiscreteCoeff G rate M S h0 s m = revCutDiscreteCoeff G 1 M S h0 s m := by
  induction m generalizing S h0 with
  | zero => simp
  | succ m ih =>
    rw [revCutDiscreteCoeff_succ, revCutDiscreteCoeff_succ]
    have hstay :
        (fwdTotalRate G rate - cutTotalRate G rate S) / fwdTotalRate G rate =
          (fwdTotalRate G 1 - cutTotalRate G 1 S) / fwdTotalRate G 1 := by
      rw [fwdTotalRate_eq_mul_one G rate, cutTotalRate_eq_mul_one G rate, ← mul_sub,
        mul_div_mul_left _ _ hrate.ne']
    rw [hstay, ih S h0]
    congr 1
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    have hrat : auxEdgeRate G rate e₀ / fwdTotalRate G rate =
        auxEdgeRate G 1 e₀ / fwdTotalRate G 1 := by
      have ha : auxEdgeRate G rate e₀ = rate * auxEdgeRate G 1 e₀ := by
        simpa using auxEdgeRate_mul G rate 1 e₀
      rw [ha, fwdTotalRate_eq_mul_one G rate, mul_div_mul_left _ _ hrate.ne']
    rw [hrat]
    cases e₀.val.2 with
    | none => rfl
    | some v => dsimp only; rw [ih (insert v S)]

end RateInvariance

/-! ### 2. Explicit 12-Edge Encoding of `triLeafGraph` -/

section TriLeafComputation

private abbrev TL : SimpleGraph (Fin 4) := triLeafGraph

private lemma tlAdj01 : TL.Adj 0 1 := by decide
private lemma tlAdj02 : TL.Adj 0 2 := by decide
private lemma tlAdj03 : TL.Adj 0 3 := by decide
private lemma tlAdj10 : TL.Adj 1 0 := by decide
private lemma tlAdj12 : TL.Adj 1 2 := by decide
private lemma tlAdj20 : TL.Adj 2 0 := by decide
private lemma tlAdj21 : TL.Adj 2 1 := by decide
private lemma tlAdj30 : TL.Adj 3 0 := by decide

/-- Enumeration of the 12 directed forward channels on `triLeafGraph`. -/
def tlEdge : Fin 12 → FwdEdge triLeafGraph
  | ⟨0, _⟩ => FwdEdge.fromSource TL 0
  | ⟨1, _⟩ => FwdEdge.fromSource TL 1
  | ⟨2, _⟩ => FwdEdge.fromSource TL 2
  | ⟨3, _⟩ => FwdEdge.fromSource TL 3
  | ⟨4, _⟩ => FwdEdge.internal tlAdj01
  | ⟨5, _⟩ => FwdEdge.internal tlAdj02
  | ⟨6, _⟩ => FwdEdge.internal tlAdj03
  | ⟨7, _⟩ => FwdEdge.internal tlAdj10
  | ⟨8, _⟩ => FwdEdge.internal tlAdj12
  | ⟨9, _⟩ => FwdEdge.internal tlAdj20
  | ⟨10, _⟩ => FwdEdge.internal tlAdj21
  | ⟨11, _⟩ => FwdEdge.internal tlAdj30

private def tlEdgeInv (e : FwdEdge TL) : Fin 12 :=
  match e.val with
  | (none, some ⟨0, _⟩) => 0
  | (none, some ⟨1, _⟩) => 1
  | (none, some ⟨2, _⟩) => 2
  | (none, some ⟨3, _⟩) => 3
  | (some ⟨0, _⟩, some ⟨1, _⟩) => 4
  | (some ⟨0, _⟩, some ⟨2, _⟩) => 5
  | (some ⟨0, _⟩, some ⟨3, _⟩) => 6
  | (some ⟨1, _⟩, some ⟨0, _⟩) => 7
  | (some ⟨1, _⟩, some ⟨2, _⟩) => 8
  | (some ⟨2, _⟩, some ⟨0, _⟩) => 9
  | (some ⟨2, _⟩, some ⟨1, _⟩) => 10
  | (some ⟨3, _⟩, some ⟨0, _⟩) => 11
  | _ => 0

/-- Explicit bijection `Fin 12 ≃ FwdEdge triLeafGraph`. -/
def tlEdgeEquiv : Fin 12 ≃ FwdEdge triLeafGraph where
  toFun := tlEdge
  invFun := tlEdgeInv
  left_inv idx := by fin_cases idx <;> rfl
  right_inv e := by
    rcases e with ⟨⟨x, y⟩, hxy⟩
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hxy
      | some v => fin_cases v <;> rfl
    | some u =>
      cases y with
      | none => exact False.elim hxy
      | some v =>
        fin_cases u <;> fin_cases v <;>
          first | rfl | exact False.elim ((by decide : ¬ TL.Adj _ _) hxy)

lemma tlEdgeEquiv_apply (idx : Fin 12) : tlEdgeEquiv idx = tlEdge idx := by
  unfold tlEdgeEquiv; rfl

lemma tlEdge_0 : tlEdge 0 = FwdEdge.fromSource triLeafGraph 0 := by unfold tlEdge; rfl
lemma tlEdge_1 : tlEdge 1 = FwdEdge.fromSource triLeafGraph 1 := by unfold tlEdge; rfl
lemma tlEdge_2 : tlEdge 2 = FwdEdge.fromSource triLeafGraph 2 := by unfold tlEdge; rfl
lemma tlEdge_3 : tlEdge 3 = FwdEdge.fromSource triLeafGraph 3 := by unfold tlEdge; rfl
lemma tlEdge_4 (h : triLeafGraph.Adj 0 1) : tlEdge 4 = FwdEdge.internal h := by
  unfold tlEdge; rfl
lemma tlEdge_5 (h : triLeafGraph.Adj 0 2) : tlEdge 5 = FwdEdge.internal h := by
  unfold tlEdge; rfl
lemma tlEdge_6 (h : triLeafGraph.Adj 0 3) : tlEdge 6 = FwdEdge.internal h := by
  unfold tlEdge; rfl
lemma tlEdge_7 (h : triLeafGraph.Adj 1 0) : tlEdge 7 = FwdEdge.internal h := by
  unfold tlEdge; rfl
lemma tlEdge_8 (h : triLeafGraph.Adj 1 2) : tlEdge 8 = FwdEdge.internal h := by
  unfold tlEdge; rfl
lemma tlEdge_9 (h : triLeafGraph.Adj 2 0) : tlEdge 9 = FwdEdge.internal h := by
  unfold tlEdge; rfl
lemma tlEdge_10 (h : triLeafGraph.Adj 2 1) : tlEdge 10 = FwdEdge.internal h := by
  unfold tlEdge; rfl
lemma tlEdge_11 (h : triLeafGraph.Adj 3 0) : tlEdge 11 = FwdEdge.internal h := by
  unfold tlEdge; rfl

/-- Integer uniformized jump weights (`60 * rate / 5`) for the 12 forward channels of
`triLeafGraph`. -/
def tlWeight : Fin 12 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 6
  | ⟨9, _⟩ => 6
  | ⟨10, _⟩ => 6
  | ⟨11, _⟩ => 12

lemma tlWeight_0 : tlWeight 0 = 3 := by unfold tlWeight; rfl
lemma tlWeight_1 : tlWeight 1 = 3 := by unfold tlWeight; rfl
lemma tlWeight_2 : tlWeight 2 = 3 := by unfold tlWeight; rfl
lemma tlWeight_3 : tlWeight 3 = 3 := by unfold tlWeight; rfl
lemma tlWeight_4 : tlWeight 4 = 4 := by unfold tlWeight; rfl
lemma tlWeight_5 : tlWeight 5 = 4 := by unfold tlWeight; rfl
lemma tlWeight_6 : tlWeight 6 = 4 := by unfold tlWeight; rfl
lemma tlWeight_7 : tlWeight 7 = 6 := by unfold tlWeight; rfl
lemma tlWeight_8 : tlWeight 8 = 6 := by unfold tlWeight; rfl
lemma tlWeight_9 : tlWeight 9 = 6 := by unfold tlWeight; rfl
lemma tlWeight_10 : tlWeight 10 = 6 := by unfold tlWeight; rfl
lemma tlWeight_11 : tlWeight 11 = 12 := by unfold tlWeight; rfl

private lemma tlTotalRate_one : fwdTotalRate TL 1 = 5 := by
  rw [fwdTotalRate_eq_of_connected TL connected_triLeafGraph 1]
  norm_num

private lemma tlDeg0 : TL.degree 0 = 3 := triLeafGraph_degree_zero
private lemma tlDeg1 : TL.degree 1 = 2 := by decide
private lemma tlDeg2 : TL.degree 2 = 2 := by decide
private lemma tlDeg3 : TL.degree 3 = 1 := triLeafGraph_degree_three

/-- Exact rational uniformization probability `tlWeight idx / 60` for each directed channel on
`triLeafGraph`. -/
lemma tlEdgeRate_div_total (idx : Fin 12) :
    fwdEdgeRate triLeafGraph 1 (tlEdge idx) / fwdTotalRate triLeafGraph 1 =
      (tlWeight idx : ℝ) / 60 := by
  change fwdEdgeRate TL 1 (tlEdge idx) / fwdTotalRate TL 1 = (tlWeight idx : ℝ) / 60
  rw [tlTotalRate_one]
  fin_cases idx <;>
    simp [tlEdge, tlWeight, fwdEdgeRate_fromSource, fwdEdgeRate_internal,
      tlDeg0, tlDeg1, tlDeg2, tlDeg3] <;>
    norm_num

/-! ### 3. Canonicalized Forward State Machine & Certified Radix Trie DP -/

private structure StateEquiv (B : ℝ) (st : Fin 4 → FreshNodeState) (cs : CState) : Prop where
  ts_nn : ∀ v, 0 ≤ (st v).1
  ts_le : ∀ v, (st v).1 ≤ B
  cs_lt5 : ∀ v, cs.ts v < 5
  hop_eq : ∀ v, (st v).2 = cs.hop v
  zero_iff : ∀ v, (st v).1 = 0 ↔ cs.ts v = 0
  lt_iff : ∀ u v, (st u).1 < (st v).1 ↔ cs.ts u < cs.ts v

private lemma stateEquiv_init : StateEquiv 0 freshInit initCState where
  ts_nn _ := le_rfl
  ts_le _ := le_rfl
  cs_lt5 v := by rw [initCState_def, CState.ts_def]; fin_cases v <;> decide
  hop_eq v := by rw [initCState_def, CState.hop_def]; fin_cases v <;> rfl
  zero_iff v := by fin_cases v <;> simp [freshInit_apply, CState.ts_def, initCState_def]
  lt_iff u v := by
    fin_cases u <;> fin_cases v <;> simp [freshInit_apply, CState.ts_def, initCState_def]

private lemma stateEquiv_of_canon {B : ℝ} {st : Fin 4 → FreshNodeState} {cs : CState}
    (hts_nn : ∀ v, 0 ≤ (st v).1) (hts_le : ∀ v, (st v).1 ≤ B)
    (hhop : ∀ v, (st v).2 = cs.hop v)
    (hzero : ∀ v, (st v).1 = 0 ↔ cs.ts v = 0)
    (hlt : ∀ u v, (st u).1 < (st v).1 ↔ cs.ts u < cs.ts v) :
    StateEquiv B st (canonState cs) where
  ts_nn := hts_nn
  ts_le := hts_le
  cs_lt5 v := by rw [canonState_ts_apply]; exact rank4_lt_five _ _ _ _ _ (cstate_ts_mem cs v)
  hop_eq v := by rw [canonState_hop_apply]; exact hhop v
  zero_iff v := by
    rw [canonState_ts_apply, rank4_eq_zero_iff]; exact hzero v
  lt_iff u v := by
    rw [canonState_ts_apply, canonState_ts_apply,
      rank4_lt_iff _ _ _ _ _ _ (cstate_ts_mem cs u) (cstate_ts_mem cs v)]
    exact hlt u v

private lemma stateEquiv_step_fromSource {B : ℝ} {τ : ℝ≥0} (hBτ : B < (τ : ℝ))
    (hBnn : 0 ≤ B) {st : Fin 4 → FreshNodeState} {cs : CState}
    (heq : StateEquiv B st cs) (v : Fin 4) {raw : CState}
    (hraw_ts : ∀ w, raw.ts w = if w = v then 5 else cs.ts w)
    (hraw_hop : ∀ w, raw.hop w = if w = v then 1 else cs.hop w) :
    StateEquiv (τ : ℝ) (freshStep TL st (τ, FwdEdge.fromSource TL v)) (canonState raw) := by
  have hτ_pos : 0 < (τ : ℝ) := lt_of_le_of_lt hBnn hBτ
  have hlt_v : (st v).1 < (τ : ℝ) := lt_of_le_of_lt (heq.ts_le v) hBτ
  rw [freshStep_fromSource, ite_eq_left hlt_v]
  refine stateEquiv_of_canon (fun w ↦ ?_) (fun w ↦ ?_) (fun w ↦ ?_) (fun w ↦ ?_) (fun u w ↦ ?_)
  · by_cases hw : w = v
    · subst hw; simp [hτ_pos.le]
    · rw [Function.update_of_ne hw]; exact heq.ts_nn w
  · by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw]; exact (heq.ts_le w).trans hBτ.le
  · by_cases hw : w = v
    · subst hw; simp [hraw_hop]
    · rw [Function.update_of_ne hw, hraw_hop, ite_eq_right hw]; exact heq.hop_eq w
  · by_cases hw : w = v
    · subst hw; simp [hraw_ts, hτ_pos.ne']
    · rw [Function.update_of_ne hw, hraw_ts, ite_eq_right hw]; exact heq.zero_iff w
  · by_cases huv : u = v <;> by_cases hwv : w = v
    · subst huv; subst hwv; simp [hraw_ts]
    · subst huv
      rw [Function.update_self, Function.update_of_ne hwv, hraw_ts, hraw_ts,
        ite_eq_left rfl, ite_eq_right hwv]
      have h1 : ¬ (τ : ℝ) < (st w).1 := not_lt.mpr ((heq.ts_le w).trans hBτ.le)
      have h2 : ¬ 5 < cs.ts w := not_lt.mpr (heq.cs_lt5 w).le
      simp [h1, h2]
    · subst hwv
      rw [Function.update_of_ne huv, Function.update_self, hraw_ts, hraw_ts,
        ite_eq_right huv, ite_eq_left rfl]
      have h1 : (st u).1 < (τ : ℝ) := lt_of_le_of_lt (heq.ts_le u) hBτ
      have h2 : cs.ts u < 5 := heq.cs_lt5 u
      simp [h1, h2]
    · rw [Function.update_of_ne huv, Function.update_of_ne hwv, hraw_ts, hraw_ts,
        ite_eq_right huv, ite_eq_right hwv]
      exact heq.lt_iff u w

private lemma stateEquiv_step_internal {B : ℝ} {τ : ℝ≥0} (hBτ : B < (τ : ℝ))
    {st : Fin 4 → FreshNodeState} {cs : CState}
    (heq : StateEquiv B st cs) {a b : Fin 4} (hab : TL.Adj a b) {raw : CState}
    (hraw_ts : ∀ w, raw.ts w =
      if cs.ts b < cs.ts a then (if w = b then cs.ts a else cs.ts w) else cs.ts w)
    (hraw_hop : ∀ w, raw.hop w =
      if cs.ts b < cs.ts a then (if w = b then cs.hop a + 1 else cs.hop w) else cs.hop w) :
    StateEquiv (τ : ℝ) (freshStep TL st (τ, FwdEdge.internal hab)) (canonState raw) := by
  rw [freshStep_internal]
  by_cases hlt : cs.ts b < cs.ts a
  · have hlt' : (st b).1 < (st a).1 := (heq.lt_iff b a).mpr hlt
    rw [ite_eq_left hlt']
    refine stateEquiv_of_canon (fun w ↦ ?_) (fun w ↦ ?_) (fun w ↦ ?_) (fun w ↦ ?_) (fun u w ↦ ?_)
    · by_cases hw : w = b
      · subst hw; simp [heq.ts_nn a]
      · rw [Function.update_of_ne hw]; exact heq.ts_nn w
    · by_cases hw : w = b
      · subst hw; simp [(heq.ts_le a).trans hBτ.le]
      · rw [Function.update_of_ne hw]; exact (heq.ts_le w).trans hBτ.le
    · by_cases hw : w = b
      · subst hw; simp [hraw_hop, hlt, heq.hop_eq a]
      · rw [Function.update_of_ne hw, hraw_hop, ite_eq_left hlt, ite_eq_right hw]
        exact heq.hop_eq w
    · by_cases hw : w = b
      · subst hw; simp [hraw_ts, hlt, heq.zero_iff a]
      · rw [Function.update_of_ne hw, hraw_ts, ite_eq_left hlt, ite_eq_right hw]
        exact heq.zero_iff w
    · by_cases hub : u = b <;> by_cases hwb : w = b
      · subst hub; subst hwb; simp [hraw_ts, hlt]
      · subst hub
        rw [Function.update_self, Function.update_of_ne hwb, hraw_ts, hraw_ts,
          ite_eq_left hlt, ite_eq_left hlt, ite_eq_left rfl, ite_eq_right hwb]
        exact heq.lt_iff a w
      · subst hwb
        rw [Function.update_of_ne hub, Function.update_self, hraw_ts, hraw_ts,
          ite_eq_left hlt, ite_eq_left hlt, ite_eq_right hub, ite_eq_left rfl]
        exact heq.lt_iff u a
      · rw [Function.update_of_ne hub, Function.update_of_ne hwb, hraw_ts, hraw_ts,
          ite_eq_left hlt, ite_eq_left hlt, ite_eq_right hub, ite_eq_right hwb]
        exact heq.lt_iff u w
  · have hlt' : ¬ (st b).1 < (st a).1 := fun h ↦ hlt ((heq.lt_iff b a).mp h)
    rw [ite_eq_right hlt']
    refine stateEquiv_of_canon heq.ts_nn (fun w ↦ (heq.ts_le w).trans hBτ.le)
      (fun w ↦ by rw [hraw_hop, ite_eq_right hlt]; exact heq.hop_eq w)
      (fun w ↦ by rw [hraw_ts, ite_eq_right hlt]; exact heq.zero_iff w)
      (fun u w ↦ by rw [hraw_ts, hraw_ts, ite_eq_right hlt, ite_eq_right hlt]; exact heq.lt_iff u w)

private lemma stateEquiv_cstep {B : ℝ} {τ : ℝ≥0} (hBτ : B < (τ : ℝ)) (hBnn : 0 ≤ B)
    {st : Fin 4 → FreshNodeState} {cs : CState} (heq : StateEquiv B st cs) (idx : Fin 12) :
    StateEquiv (τ : ℝ) (freshStep TL st (τ, tlEdge idx)) (cstep cs idx) := by
  rw [cstep_def]
  fin_cases idx
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_fromSource hBτ hBnn heq 0
      (fun w ↦ by fin_cases w <;> simp [CState.ts_def])
      (fun w ↦ by fin_cases w <;> simp [CState.hop_def])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_fromSource hBτ hBnn heq 1
      (fun w ↦ by fin_cases w <;> simp [CState.ts_def])
      (fun w ↦ by fin_cases w <;> simp [CState.hop_def])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_fromSource hBτ hBnn heq 2
      (fun w ↦ by fin_cases w <;> simp [CState.ts_def])
      (fun w ↦ by fin_cases w <;> simp [CState.hop_def])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_fromSource hBτ hBnn heq 3
      (fun w ↦ by fin_cases w <;> simp [CState.ts_def])
      (fun w ↦ by fin_cases w <;> simp [CState.hop_def])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_internal hBτ heq tlAdj01
      (fun w ↦ by by_cases h : cs.t1 < cs.t0 <;> fin_cases w <;> simp [CState.ts_def, h])
      (fun w ↦ by
        by_cases h : cs.t1 < cs.t0 <;> fin_cases w <;> simp [CState.ts_def, CState.hop_def, h])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_internal hBτ heq tlAdj02
      (fun w ↦ by by_cases h : cs.t2 < cs.t0 <;> fin_cases w <;> simp [CState.ts_def, h])
      (fun w ↦ by
        by_cases h : cs.t2 < cs.t0 <;> fin_cases w <;> simp [CState.ts_def, CState.hop_def, h])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_internal hBτ heq tlAdj03
      (fun w ↦ by by_cases h : cs.t3 < cs.t0 <;> fin_cases w <;> simp [CState.ts_def, h])
      (fun w ↦ by
        by_cases h : cs.t3 < cs.t0 <;> fin_cases w <;> simp [CState.ts_def, CState.hop_def, h])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_internal hBτ heq tlAdj10
      (fun w ↦ by by_cases h : cs.t0 < cs.t1 <;> fin_cases w <;> simp [CState.ts_def, h])
      (fun w ↦ by
        by_cases h : cs.t0 < cs.t1 <;> fin_cases w <;> simp [CState.ts_def, CState.hop_def, h])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_internal hBτ heq tlAdj12
      (fun w ↦ by by_cases h : cs.t2 < cs.t1 <;> fin_cases w <;> simp [CState.ts_def, h])
      (fun w ↦ by
        by_cases h : cs.t2 < cs.t1 <;> fin_cases w <;> simp [CState.ts_def, CState.hop_def, h])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_internal hBτ heq tlAdj20
      (fun w ↦ by by_cases h : cs.t0 < cs.t2 <;> fin_cases w <;> simp [CState.ts_def, h])
      (fun w ↦ by
        by_cases h : cs.t0 < cs.t2 <;> fin_cases w <;> simp [CState.ts_def, CState.hop_def, h])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_internal hBτ heq tlAdj21
      (fun w ↦ by by_cases h : cs.t1 < cs.t2 <;> fin_cases w <;> simp [CState.ts_def, h])
      (fun w ↦ by
        by_cases h : cs.t1 < cs.t2 <;> fin_cases w <;> simp [CState.ts_def, CState.hop_def, h])
  · rw [cstepRaw_def]; dsimp only
    exact stateEquiv_step_internal hBτ heq tlAdj30
      (fun w ↦ by by_cases h : cs.t0 < cs.t3 <;> fin_cases w <;> simp [CState.ts_def, h])
      (fun w ↦ by
        by_cases h : cs.t0 < cs.t3 <;> fin_cases w <;> simp [CState.ts_def, CState.hop_def, h])

private lemma stateEquiv_run (m : ℕ) :
    ∀ (base : ℕ) (es : Fin m → Fin 12) (st : Fin 4 → FreshNodeState) (cs : CState),
      StateEquiv (base : ℝ) st cs →
      StateEquiv ((base + m : ℕ) : ℝ)
        (freshRun TL (List.ofFn fun j : Fin m ↦ (((base + j.1 : ℕ) : ℝ≥0) + 1, tlEdge (es j)))
          st)
        ((List.ofFn es).foldl cstep cs) := by
  induction m with
  | zero =>
    intro base es st cs heq
    simpa [List.ofFn_zero] using heq
  | succ m ih =>
    intro base es st cs heq
    rw [List.ofFn_succ, List.ofFn_succ, freshRun_cons, List.foldl_cons]
    have hlt : (base : ℝ) < (((((base + 0 : ℕ) : ℝ≥0) + 1) : ℝ≥0) : ℝ) := by
      push_cast; linarith
    have hstep := stateEquiv_cstep hlt (Nat.cast_nonneg base) heq (es 0)
    have hτ : (((((base + 0 : ℕ) : ℝ≥0) + 1) : ℝ≥0) : ℝ) = ((base + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hτ] at hstep
    have hrest := ih (base + 1) (fun j ↦ es j.succ) _ _ hstep
    have hconv :
        (fun j : Fin m ↦ (((base + j.succ.1 : ℕ) : ℝ≥0) + 1, tlEdge (es j.succ))) =
          (fun j : Fin m ↦ (((base + 1 + j.1 : ℕ) : ℝ≥0) + 1, tlEdge (es j.succ))) := by
      funext j
      congr 2
      have : base + j.succ.1 = base + 1 + j.1 := by simp [Fin.val_succ]; omega
      rw [this]
    have hbm : base + (m + 1) = base + 1 + m := by omega
    rw [hconv, hbm]
    exact hrest

private def obsQuality (q : ℕ → ℝ) (cs : CState) : ℝ :=
  if 0 < cs.t1 then q cs.h1 else 0

private noncomputable def fwdExpect (q : ℕ → ℝ) : ℕ → CState → ℝ
  | 0, cs => obsQuality q cs
  | m + 1, cs => ∑ idx : Fin 12, (tlWeight idx : ℝ) * fwdExpect q m (cstep cs idx)

private lemma sum_prod_weight_obs_eq_fwdExpect (q : ℕ → ℝ) (m : ℕ) :
    ∀ cs : CState,
      (∑ es : Fin m → Fin 12,
        (∏ j : Fin m, (tlWeight (es j) : ℝ)) *
          obsQuality q ((List.ofFn es).foldl cstep cs)) =
      fwdExpect q m cs := by
  induction m with
  | zero =>
    intro cs
    rw [Fintype.sum_eq_single (fun j : Fin 0 ↦ Fin.elim0 j)]
    · simp [fwdExpect, List.ofFn_zero]
    · intro es hes; exact absurd (funext fun j ↦ Fin.elim0 j) hes
  | succ m ih =>
    intro cs
    let eCons : (Fin 12 × (Fin m → Fin 12)) ≃ (Fin (m + 1) → Fin 12) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun p ↦ by simp [Fin.tail_cons]
        right_inv := fun f ↦ Fin.cons_self_tail f }
    rw [← Fintype.sum_equiv eCons _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    rw [fwdExpect]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [← ih (cstep cs idx), Finset.mul_sum]
    refine Finset.sum_congr rfl fun rest _ ↦ ?_
    have h0 : eCons (idx, rest) 0 = idx := rfl
    have hs : ∀ j : Fin m, eCons (idx, rest) j.succ = rest j := fun _ ↦ rfl
    rw [Fin.prod_univ_succ, h0]
    simp_rw [hs]
    rw [List.ofFn_succ, h0]
    simp_rw [hs]
    rw [List.foldl_cons, mul_assoc]

private lemma sixty_pow_mul_forwardDiscreteQualityCoeff_triLeaf {k : ℕ} [NeZero k]
    (M : QualityChain k) (s : Fin k) (m : ℕ) :
    (60 : ℝ) ^ m * forwardDiscreteQualityCoeff TL 1 M 1 (some s) m =
      fwdExpect (fun h ↦ M.qualityDist 0 h s) m initCState := by
  rw [forwardDiscreteQualityCoeff_def, discreteJumpCoeff_def]
  let eFn : (Fin m → Fin 12) ≃ (Fin m → FwdEdge TL) := Equiv.arrowCongr (Equiv.refl _) tlEdgeEquiv
  rw [← Fintype.sum_equiv eFn _ _ (fun _ ↦ rfl), Finset.mul_sum,
    ← sum_prod_weight_obs_eq_fwdExpect]
  refine Finset.sum_congr rfl fun es _ ↦ ?_
  have hprod : (60 : ℝ) ^ m *
      (∏ j : Fin m, fwdEdgeRate TL 1 (eFn es j) / ∑ e : FwdEdge TL, fwdEdgeRate TL 1 e) =
      ∏ j : Fin m, (tlWeight (es j) : ℝ) := by
    have h60 : (60 : ℝ) ^ m = ∏ _j : Fin m, (60 : ℝ) := by simp
    rw [h60, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← fwdTotalRate_def]
    change (60 : ℝ) * (fwdEdgeRate TL 1 (tlEdge (es j)) / fwdTotalRate TL 1) =
      (tlWeight (es j) : ℝ)
    rw [tlEdgeRate_div_total]
    ring
  rw [← mul_assoc, hprod]
  congr 1
  have hrun := stateEquiv_run m 0 es freshInit initCState (by simpa using stateEquiv_init)
  simp only [zero_add] at hrun
  let l := List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), tlEdge (es j))
  have hl_eq : (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), eFn es j)) = l := rfl
  rw [hl_eq, freshQualityStatePMF_marginal_apply_some]
  have hpos_iff :
      0 < (freshRun TL l freshInit 1).1 ↔ 0 < ((List.ofFn es).foldl cstep initCState).t1 := by
    have hnn := hrun.ts_nn 1
    have hz := hrun.zero_iff 1
    rw [CState.ts_def] at hz
    dsimp only at hz
    constructor
    · intro h
      exact Nat.pos_of_ne_zero fun h0 ↦ h.ne' (hz.mpr h0)
    · intro h
      exact lt_of_le_of_ne hnn (fun h0 ↦ h.ne' (hz.mp h0.symm))
  dsimp only [obsQuality]
  by_cases h : 0 < ((List.ofFn es).foldl cstep initCState).t1
  · rw [ite_eq_left (hpos_iff.mpr h), ite_eq_left h,
      ENNReal.toReal_ofReal (M.qualityDist_nonneg 0 _ s)]
    have hhop := hrun.hop_eq 1
    rw [CState.hop_def] at hhop
    dsimp only at hhop
    rw [hhop]
  · rw [ite_eq_right (mt hpos_iff.mp h), ite_eq_right h, ENNReal.toReal_zero]

/-! #### Sorted State-Distribution List and Balanced Binary Merge -/

private noncomputable def evalList (f : CState → ℝ) (xs : List (CState × ℕ)) : ℝ :=
  (xs.map fun p ↦ (p.2 : ℝ) * f p.1).sum

private lemma evalList_insertSorted (f : CState → ℝ) (s : CState) (w : ℕ)
    (xs : List (CState × ℕ)) :
    evalList f (insertSorted s w xs) = evalList f xs + (w : ℝ) * f s := by
  induction xs with
  | nil => simp [evalList, insertSorted_nil]
  | cons p rest ih =>
    rcases p with ⟨s', w'⟩
    rw [insertSorted_cons]
    cases hc : s.cmp s'
    · simp only [evalList, List.map_cons, List.sum_cons]; ring
    · obtain rfl := CState.eq_of_cmp_eq hc
      simp only [evalList, List.map_cons, List.sum_cons, Nat.cast_add]; ring
    · simp only [evalList, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

private lemma evalList_mergeIns (f : CState → ℝ) (s1 : CState) (w1 : ℕ)
    (r1 : List (CState × ℕ)) (mergeR1 : List (CState × ℕ) → List (CState × ℕ))
    (hm : ∀ ys, evalList f (mergeR1 ys) = evalList f r1 + evalList f ys) :
    ∀ ys : List (CState × ℕ),
      evalList f (mergeIns s1 w1 r1 mergeR1 ys) =
        evalList f ((s1, w1) :: r1) + evalList f ys
  | [] => by simp [mergeIns_nil, evalList]
  | (s2, w2) :: r2 => by
    rw [mergeIns_cons]
    cases hc : s1.cmp s2
    · have hm' := hm ((s2, w2) :: r2)
      simp only [evalList, List.map_cons, List.sum_cons] at hm' ⊢
      rw [hm']; ring
    · obtain rfl := CState.eq_of_cmp_eq hc
      have hm' := hm r2
      simp only [evalList, List.map_cons, List.sum_cons, Nat.cast_add] at hm' ⊢
      rw [hm']; ring
    · have ih := evalList_mergeIns f s1 w1 r1 mergeR1 hm r2
      simp only [evalList, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

private lemma evalList_mergeSorted (f : CState → ℝ) :
    ∀ xs ys : List (CState × ℕ),
      evalList f (mergeSorted xs ys) = evalList f xs + evalList f ys
  | [], ys => by simp [mergeSorted_nil, evalList]
  | (s1, w1) :: r1, ys => by
    rw [mergeSorted_cons]
    exact evalList_mergeIns f s1 w1 r1 (mergeSorted r1) (evalList_mergeSorted f r1) ys

private lemma eval_mergePairs (f : CState → ℝ) :
    ∀ xss : List (List (CState × ℕ)),
      ((mergePairs xss).map (evalList f)).sum = (xss.map (evalList f)).sum
  | [] => by rw [mergePairs_nil]
  | [_] => by rw [mergePairs_singleton]
  | x :: y :: rest => by
    simp only [mergePairs_cons, List.map_cons, List.sum_cons, evalList_mergeSorted,
      eval_mergePairs f rest]
    ring

private lemma eval_foldl_mergeSorted (f : CState → ℝ)
    (xss : List (List (CState × ℕ))) (acc : List (CState × ℕ)) :
    evalList f (xss.foldl mergeSorted acc) = evalList f acc + (xss.map (evalList f)).sum := by
  induction xss generalizing acc with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons, ih, evalList_mergeSorted]
    simp only [List.map_cons, List.sum_cons]
    ring

private lemma eval_mergeAll (f : CState → ℝ) :
    ∀ (k : ℕ) (xss : List (List (CState × ℕ))),
      evalList f (mergeAll k xss) = (xss.map (evalList f)).sum
  | 0, xss => by rw [mergeAll_zero, eval_foldl_mergeSorted]; simp [evalList]
  | _ + 1, [] => by simp [mergeAll_nil, evalList]
  | _ + 1, [x] => by simp [mergeAll_singleton]
  | k + 1, x :: y :: rest => by
    rw [mergeAll_cons, eval_mergeAll f k (mergePairs (x :: y :: rest)), eval_mergePairs]

private lemma eval_addInternalEdge (f : CState → ℝ) (cond : Bool) (next stayState : CState)
    (wt w : ℕ) (st : ℕ × List (CState × ℕ)) (hfalse : cond = false → next = stayState) :
    evalList f (addInternalEdge cond next wt w st).2 +
        ((w * (addInternalEdge cond next wt w st).1 : ℕ) : ℝ) * f stayState =
      evalList f st.2 + ((w * st.1 : ℕ) : ℝ) * f stayState + (wt : ℝ) * ((w : ℝ) * f next) := by
  rcases st with ⟨cnt, acc⟩
  rw [addInternalEdge_def]
  cases hc : cond
  · simp only [Bool.false_eq_true, ↓reduceIte, hfalse hc, Nat.mul_add, Nat.cast_add,
      Nat.cast_mul]; ring
  · simp only [↓reduceIte, evalList_insertSorted, Nat.cast_mul]; ring

private lemma eval_finishStay (f : CState → ℝ) (s : CState) (w : ℕ)
    (st : ℕ × List (CState × ℕ)) :
    evalList f (finishStay s w st) =
      evalList f st.2 + ((w * st.1 : ℕ) : ℝ) * f (canonState s) := by
  rcases st with ⟨cnt, acc⟩
  rw [finishStay_def]
  split_ifs with h
  · have hs0 : cnt = 0 := by simpa [beq_iff_eq] using h
    simp [hs0]
  · simp [evalList_insertSorted]

private lemma eval_addTransitions (f : CState → ℝ) (s : CState) (w : ℕ)
    (acc : List (CState × ℕ)) :
    evalList f (addTransitions s w acc) =
      evalList f acc + (w : ℝ) * ∑ idx : Fin 12, (tlWeight idx : ℝ) * f (cstep s idx) := by
  rw [addTransitions_def, eval_finishStay,
    eval_addInternalEdge f _ _ (canonState s) 12 w _ cstep_11_false,
    eval_addInternalEdge f _ _ (canonState s) 6 w _ cstep_10_false,
    eval_addInternalEdge f _ _ (canonState s) 6 w _ cstep_9_false,
    eval_addInternalEdge f _ _ (canonState s) 6 w _ cstep_8_false,
    eval_addInternalEdge f _ _ (canonState s) 6 w _ cstep_7_false,
    eval_addInternalEdge f _ _ (canonState s) 4 w _ cstep_6_false,
    eval_addInternalEdge f _ _ (canonState s) 4 w _ cstep_5_false,
    eval_addInternalEdge f _ _ (canonState s) 4 w _ cstep_4_false]
  simp only [evalList_insertSorted, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.cast_mul,
    Nat.cast_zero, mul_zero, zero_mul, add_zero, tlWeight]
  norm_num
  ring

private lemma eval_stepDist (f : CState → ℝ) (xs : List (CState × ℕ)) :
    evalList f (stepDist xs) =
      evalList (fun s ↦ ∑ idx : Fin 12, (tlWeight idx : ℝ) * f (cstep s idx)) xs := by
  rw [stepDist_def, eval_mergeAll, List.map_map]
  induction xs with
  | nil => simp [evalList]
  | cons p rest ih =>
    simp only [Function.comp_def, List.map_cons, List.sum_cons] at ih ⊢
    rw [eval_addTransitions, ih]
    simp [evalList]

private lemma eval_runDist (q : ℕ → ℝ) (k : ℕ) :
    ∀ n : ℕ, evalList (fwdExpect q n) (runDist k) = fwdExpect q (k + n) initCState := by
  induction k with
  | zero =>
    intro n
    simp [runDist_zero, evalList]
  | succ k ih =>
    intro n
    rw [runDist_succ, eval_stepDist]
    have hfun : (fun s ↦ ∑ idx : Fin 12, (tlWeight idx : ℝ) * fwdExpect q n (cstep s idx)) =
        fwdExpect q (n + 1) := by
      funext s; rfl
    rw [hfun, ih (n + 1), show k + (n + 1) = k + 1 + n by omega]

/-! #### 2-Step Hop-Count Collection on `runDist 4` -/

private def HopAcc.eval (q : ℕ → ℝ) (a : HopAcc) : ℝ :=
  (a.c1 : ℝ) * q 1 + (a.c2 : ℝ) * q 2 + (a.c3 : ℝ) * q 3 + (a.c4 : ℝ) * q 4

private lemma HopAcc.eval_add (q : ℕ → ℝ) (a b : HopAcc) :
    (a.add b).eval q = a.eval q + b.eval q := by
  simp only [HopAcc.eval, HopAcc.add_apply, Nat.cast_add]; ring

private lemma HopAcc.eval_ofTH (q : ℕ → ℝ) (t h w : ℕ)
    (hoth : (HopAcc.ofTH t h w).other = 0) :
    (HopAcc.ofTH t h w).eval q = (w : ℝ) * (if 0 < t then q h else 0) := by
  rw [HopAcc.ofTH_def] at hoth ⊢
  by_cases h0 : t = 0
  · have hb : (t == 0) = true := beq_iff_eq.mpr h0
    have hnot : ¬ 0 < t := by omega
    rw [ite_eq_left hb, ite_eq_right hnot, mul_zero]
    simp [HopAcc.eval, HopAcc.zero_def]
  · have hb : (t == 0) = false := beq_eq_false_iff_ne.mpr h0
    have hpos : 0 < t := Nat.pos_of_ne_zero h0
    rw [ite_eq_right (Bool.false_ne_true ∘ hb.symm.trans)] at hoth
    rw [ite_eq_right (Bool.false_ne_true ∘ hb.symm.trans), ite_eq_left hpos]
    rcases hh : h with _ | _ | _ | _ | _ | n <;> first
      | (simp [HopAcc.eval]; done)
      | (rw [hh] at hoth; have hw0 : w = 0 := (by simpa using hoth); subst hw0; simp [HopAcc.eval])

private lemma obsQuality_canon (q : ℕ → ℝ) (s : CState) :
    obsQuality q (canonState s) = obsQuality q s := by
  dsimp only [obsQuality]
  rw [canonState_def]
  dsimp only
  have hz : rank4 s.t0 s.t1 s.t2 s.t3 s.t1 = 0 ↔ s.t1 = 0 :=
    rank4_eq_zero_iff s.t0 s.t1 s.t2 s.t3 s.t1
  by_cases h : s.t1 = 0
  · have h1 : ¬ 0 < rank4 s.t0 s.t1 s.t2 s.t3 s.t1 := by rw [hz.mpr h]; omega
    have h2 : ¬ 0 < s.t1 := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
  · have h1 : 0 < rank4 s.t0 s.t1 s.t2 s.t3 s.t1 := Nat.pos_of_ne_zero (mt hz.mp h)
    have h2 : 0 < s.t1 := Nat.pos_of_ne_zero h
    rw [ite_eq_left h1, ite_eq_left h2]

private lemma obsQuality_cstep_self (q : ℕ → ℝ) (s : CState) (idx : Fin 12)
    (h : idx = 0 ∨ idx = 2 ∨ idx = 3 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨
      idx = 8 ∨ idx = 9 ∨ idx = 11) :
    obsQuality q (cstep s idx) = obsQuality q s := by
  rw [cstep_def, obsQuality_canon]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cstepRaw_0]; rfl
  · rw [cstepRaw_2]; rfl
  · rw [cstepRaw_3]; rfl
  · rw [cstepRaw_5]; split_ifs <;> simp [obsQuality]
  · rw [cstepRaw_6]; split_ifs <;> simp [obsQuality]
  · rw [cstepRaw_7]; split_ifs <;> simp [obsQuality]
  · rw [cstepRaw_8]; split_ifs <;> simp [obsQuality]
  · rw [cstepRaw_9]; split_ifs <;> simp [obsQuality]
  · rw [cstepRaw_11]; split_ifs <;> simp [obsQuality]

private lemma obsQuality_cstep_4 (q : ℕ → ℝ) (s : CState) :
    obsQuality q (cstep s 4) =
      if Nat.blt s.t1 s.t0 then (if 0 < s.t0 then q (s.h0 + 1) else 0)
      else (if 0 < s.t1 then q s.h1 else 0) := by
  rw [cstep_def, obsQuality_canon, cstepRaw_4]
  dsimp only [obsQuality]
  cases hb : Nat.blt s.t1 s.t0
  · have hlt : ¬ s.t1 < s.t0 := fun h ↦ by cases hb.symm.trans (Nat.blt_eq.mpr h)
    simp [hlt]
  · have hlt : s.t1 < s.t0 := Nat.blt_eq.mp hb
    simp [hlt]

private lemma obsQuality_cstep_10 (q : ℕ → ℝ) (s : CState) :
    obsQuality q (cstep s 10) =
      if Nat.blt s.t1 s.t2 then (if 0 < s.t2 then q (s.h2 + 1) else 0)
      else (if 0 < s.t1 then q s.h1 else 0) := by
  rw [cstep_def, obsQuality_canon, cstepRaw_10]
  dsimp only [obsQuality]
  cases hb : Nat.blt s.t1 s.t2
  · have hlt : ¬ s.t1 < s.t2 := fun h ↦ by cases hb.symm.trans (Nat.blt_eq.mpr h)
    simp [hlt]
  · have hlt : s.t1 < s.t2 := Nat.blt_eq.mp hb
    simp [hlt]

private lemma fwdExpect_one_eq (q : ℕ → ℝ) (s : CState) :
    fwdExpect q 1 s =
      3 * obsQuality q (cstep s 0) + 3 * obsQuality q (cstep s 1) +
      3 * obsQuality q (cstep s 2) + 3 * obsQuality q (cstep s 3) +
      4 * obsQuality q (cstep s 4) + 4 * obsQuality q (cstep s 5) +
      4 * obsQuality q (cstep s 6) + 6 * obsQuality q (cstep s 7) +
      6 * obsQuality q (cstep s 8) + 6 * obsQuality q (cstep s 9) +
      6 * obsQuality q (cstep s 10) + 12 * obsQuality q (cstep s 11) := by
  simp only [fwdExpect, Fin.sum_univ_succ, Fin.sum_univ_zero, tlWeight]
  change (3 : ℝ) * obsQuality q (cstep s 0) + ((3 : ℝ) * obsQuality q (cstep s 1) +
    ((3 : ℝ) * obsQuality q (cstep s 2) + ((3 : ℝ) * obsQuality q (cstep s 3) +
    ((4 : ℝ) * obsQuality q (cstep s 4) + ((4 : ℝ) * obsQuality q (cstep s 5) +
    ((4 : ℝ) * obsQuality q (cstep s 6) + ((6 : ℝ) * obsQuality q (cstep s 7) +
    ((6 : ℝ) * obsQuality q (cstep s 8) + ((6 : ℝ) * obsQuality q (cstep s 9) +
    ((6 : ℝ) * obsQuality q (cstep s 10) + ((12 : ℝ) * obsQuality q (cstep s 11) + 0))))))))))) = _
  ring

private lemma HopAcc.eval_step1 (q : ℕ → ℝ) (s : CState) (w : ℕ)
    (hoth : (HopAcc.step1 s w).other = 0) :
    (HopAcc.step1 s w).eval q = (w : ℝ) * fwdExpect q 1 s := by
  rw [HopAcc.step1_def] at hoth ⊢
  dsimp only at hoth ⊢
  simp only [HopAcc.add_other, Nat.add_eq_zero_iff] at hoth
  rcases hoth with ⟨⟨h1, h4⟩, ⟨h10, hRest⟩⟩
  have h1_ev : (⟨w * 3, 0, 0, 0, 0⟩ : HopAcc).eval q = (w * 3 : ℕ) * obsQuality q (cstep s 1) := by
    have hc1 : obsQuality q (cstep s 1) = q 1 := by
      rw [cstep_def, obsQuality_canon, cstepRaw_1]; simp [obsQuality]
    rw [hc1]; simp [HopAcc.eval]
  have h4_ev :
      (if Nat.blt s.t1 s.t0 then HopAcc.ofTH s.t0 (s.h0 + 1) (w * 4)
        else HopAcc.ofTH s.t1 s.h1 (w * 4)).eval q =
      ((w * 4 : ℕ) : ℝ) * obsQuality q (cstep s 4) := by
    rw [obsQuality_cstep_4]
    cases hb : Nat.blt s.t1 s.t0
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
      exact HopAcc.eval_ofTH q s.t1 s.h1 (w * 4) h4
    · simp only [hb, ↓reduceIte] at h4 ⊢
      exact HopAcc.eval_ofTH q s.t0 (s.h0 + 1) (w * 4) h4
  have h10_ev :
      (if Nat.blt s.t1 s.t2 then HopAcc.ofTH s.t2 (s.h2 + 1) (w * 6)
        else HopAcc.ofTH s.t1 s.h1 (w * 6)).eval q =
      ((w * 6 : ℕ) : ℝ) * obsQuality q (cstep s 10) := by
    rw [obsQuality_cstep_10]
    cases hb : Nat.blt s.t1 s.t2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h10 ⊢
      exact HopAcc.eval_ofTH q s.t1 s.h1 (w * 6) h10
    · simp only [hb, ↓reduceIte] at h10 ⊢
      exact HopAcc.eval_ofTH q s.t2 (s.h2 + 1) (w * 6) h10
  have hRest_ev : (HopAcc.ofTH s.t1 s.h1 (w * 47)).eval q =
      ((w * 47 : ℕ) : ℝ) * obsQuality q s :=
    HopAcc.eval_ofTH q s.t1 s.h1 (w * 47) hRest
  rw [HopAcc.eval_add, HopAcc.eval_add, HopAcc.eval_add, h1_ev, h4_ev, h10_ev, hRest_ev,
    fwdExpect_one_eq,
    obsQuality_cstep_self q s 0 (by decide), obsQuality_cstep_self q s 2 (by decide),
    obsQuality_cstep_self q s 3 (by decide), obsQuality_cstep_self q s 5 (by decide),
    obsQuality_cstep_self q s 6 (by decide), obsQuality_cstep_self q s 7 (by decide),
    obsQuality_cstep_self q s 8 (by decide), obsQuality_cstep_self q s 9 (by decide),
    obsQuality_cstep_self q s 11 (by decide)]
  push_cast
  ring

private lemma obsQuality_cstep_canon (q : ℕ → ℝ) (s : CState) (idx : Fin 12) :
    obsQuality q (cstep (canonState s) idx) = obsQuality q (cstep s idx) := by
  have selfCase : ∀ i : Fin 12,
      (i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 11) →
      obsQuality q (cstep (canonState s) i) = obsQuality q (cstep s i) := fun i hi ↦
    (obsQuality_cstep_self q (canonState s) i hi).trans
      ((obsQuality_canon q s).trans (obsQuality_cstep_self q s i hi).symm)
  fin_cases idx <;> try exact selfCase _ (by decide)
  · rw [cstep_def, obsQuality_canon, cstep_def, obsQuality_canon, cstepRaw_def, cstepRaw_def]; rfl
  · change obsQuality q (cstep (canonState s) 4) = obsQuality q (cstep s 4)
    rw [obsQuality_cstep_4, obsQuality_cstep_4]
    simp only [canonState_def]
    have hlt : Nat.blt (rank4 s.t0 s.t1 s.t2 s.t3 s.t1) (rank4 s.t0 s.t1 s.t2 s.t3 s.t0) =
        Nat.blt s.t1 s.t0 := by
      rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
      exact rank4_lt_iff s.t0 s.t1 s.t2 s.t3 s.t1 s.t0 (Or.inr (Or.inl rfl)) (Or.inl rfl)
    have hz0 : 0 < rank4 s.t0 s.t1 s.t2 s.t3 s.t0 ↔ 0 < s.t0 := by
      have := rank4_eq_zero_iff s.t0 s.t1 s.t2 s.t3 s.t0; omega
    have hz1 : 0 < rank4 s.t0 s.t1 s.t2 s.t3 s.t1 ↔ 0 < s.t1 := by
      have := rank4_eq_zero_iff s.t0 s.t1 s.t2 s.t3 s.t1; omega
    simp only [hlt, hz0, hz1]
  · change obsQuality q (cstep (canonState s) 10) = obsQuality q (cstep s 10)
    rw [obsQuality_cstep_10, obsQuality_cstep_10]
    simp only [canonState_def]
    have hlt : Nat.blt (rank4 s.t0 s.t1 s.t2 s.t3 s.t1) (rank4 s.t0 s.t1 s.t2 s.t3 s.t2) =
        Nat.blt s.t1 s.t2 := by
      rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
      exact rank4_lt_iff s.t0 s.t1 s.t2 s.t3 s.t1 s.t2
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    have hz2 : 0 < rank4 s.t0 s.t1 s.t2 s.t3 s.t2 ↔ 0 < s.t2 := by
      have := rank4_eq_zero_iff s.t0 s.t1 s.t2 s.t3 s.t2; omega
    have hz1 : 0 < rank4 s.t0 s.t1 s.t2 s.t3 s.t1 ↔ 0 < s.t1 := by
      have := rank4_eq_zero_iff s.t0 s.t1 s.t2 s.t3 s.t1; omega
    simp only [hlt, hz2, hz1]

private lemma fwdExpect_one_canon (q : ℕ → ℝ) (s : CState) :
    fwdExpect q 1 (canonState s) = fwdExpect q 1 s := by
  rw [fwdExpect, fwdExpect]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [fwdExpect, fwdExpect, obsQuality_cstep_canon]

private lemma eval_step2Internal (q : ℕ → ℝ) (cond : Bool) (rawNext stayState nextStep : CState)
    (wt w : ℕ) (st : ℕ × HopAcc)
    (hfalse : cond = false → nextStep = canonState stayState)
    (htrue : cond = true → canonState rawNext = nextStep)
    (hoth : (step2Internal cond rawNext wt w st).2.other = 0) :
    (step2Internal cond rawNext wt w st).2.eval q +
        ((w * (step2Internal cond rawNext wt w st).1 : ℕ) : ℝ) * fwdExpect q 1 stayState =
      st.2.eval q + ((w * st.1 : ℕ) : ℝ) * fwdExpect q 1 stayState +
        (wt : ℝ) * ((w : ℝ) * fwdExpect q 1 nextStep) := by
  rcases st with ⟨cnt, acc⟩
  rw [step2Internal_def] at hoth ⊢
  cases hc : cond
  · simp only [Bool.false_eq_true, ↓reduceIte, hfalse hc, fwdExpect_one_canon,
      Nat.mul_add, Nat.cast_add, Nat.cast_mul]; ring
  · simp only [hc, ↓reduceIte, HopAcc.add_other, Nat.add_eq_zero_iff] at hoth
    simp only [↓reduceIte, HopAcc.eval_add, HopAcc.eval_step1 q rawNext (w * wt) hoth.2,
      ← htrue hc, fwdExpect_one_canon, Nat.cast_mul]
    ring

private lemma eval_finishStayHop (q : ℕ → ℝ) (s : CState) (w : ℕ) (st : ℕ × HopAcc)
    (hoth : (finishStayHop s w st).other = 0) :
    (finishStayHop s w st).eval q = st.2.eval q + ((w * st.1 : ℕ) : ℝ) * fwdExpect q 1 s := by
  rcases st with ⟨cnt, acc⟩
  rw [finishStayHop_def] at hoth ⊢
  split_ifs with h
  · have hs0 : cnt = 0 := by simpa [beq_iff_eq] using h
    simp [hs0]
  · rw [ite_eq_right h] at hoth
    rw [HopAcc.add_other, Nat.add_eq_zero_iff] at hoth
    rw [HopAcc.eval_add, HopAcc.eval_step1 q s (w * cnt) hoth.2]

private lemma fwdExpect_two_eq (q : ℕ → ℝ) (s : CState) :
    fwdExpect q 2 s =
      3 * fwdExpect q 1 (cstep s 0) + 3 * fwdExpect q 1 (cstep s 1) +
      3 * fwdExpect q 1 (cstep s 2) + 3 * fwdExpect q 1 (cstep s 3) +
      4 * fwdExpect q 1 (cstep s 4) + 4 * fwdExpect q 1 (cstep s 5) +
      4 * fwdExpect q 1 (cstep s 6) + 6 * fwdExpect q 1 (cstep s 7) +
      6 * fwdExpect q 1 (cstep s 8) + 6 * fwdExpect q 1 (cstep s 9) +
      6 * fwdExpect q 1 (cstep s 10) + 12 * fwdExpect q 1 (cstep s 11) := by
  rw [fwdExpect]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, tlWeight]
  change (3 : ℝ) * fwdExpect q 1 (cstep s 0) + ((3 : ℝ) * fwdExpect q 1 (cstep s 1) +
    ((3 : ℝ) * fwdExpect q 1 (cstep s 2) + ((3 : ℝ) * fwdExpect q 1 (cstep s 3) +
    ((4 : ℝ) * fwdExpect q 1 (cstep s 4) + ((4 : ℝ) * fwdExpect q 1 (cstep s 5) +
    ((4 : ℝ) * fwdExpect q 1 (cstep s 6) + ((6 : ℝ) * fwdExpect q 1 (cstep s 7) +
    ((6 : ℝ) * fwdExpect q 1 (cstep s 8) + ((6 : ℝ) * fwdExpect q 1 (cstep s 9) +
    ((6 : ℝ) * fwdExpect q 1 (cstep s 10) + ((12 : ℝ) * fwdExpect q 1 (cstep s 11) + 0))))))))))) =
      _
  ring

private lemma HopAcc.eval_step2 (q : ℕ → ℝ) (s : CState) (w : ℕ)
    (hoth : (HopAcc.step2 s w).other = 0) :
    (HopAcc.step2 s w).eval q = (w : ℝ) * fwdExpect q 2 s := by
  rw [HopAcc.step2_def] at hoth ⊢
  dsimp only at hoth ⊢
  have hst11 := finishStayHop_snd_other hoth
  have hst10 := step2Internal_snd_other hst11
  have hst9 := step2Internal_snd_other hst10
  have hst8 := step2Internal_snd_other hst9
  have hst7 := step2Internal_snd_other hst8
  have hst6 := step2Internal_snd_other hst7
  have hst5 := step2Internal_snd_other hst6
  have hst4 := step2Internal_snd_other hst5
  have hacc := step2Internal_snd_other hst4
  simp only [HopAcc.add_other, Nat.add_eq_zero_iff] at hacc
  rcases hacc with ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩
  rw [eval_finishStayHop q s w _ hoth,
    eval_step2Internal q _ _ s (cstep s 11) 12 w _ cstep_11_false cstep_11_true hst11,
    eval_step2Internal q _ _ s (cstep s 10) 6 w _ cstep_10_false cstep_10_true hst10,
    eval_step2Internal q _ _ s (cstep s 9) 6 w _ cstep_9_false cstep_9_true hst9,
    eval_step2Internal q _ _ s (cstep s 8) 6 w _ cstep_8_false cstep_8_true hst8,
    eval_step2Internal q _ _ s (cstep s 7) 6 w _ cstep_7_false cstep_7_true hst7,
    eval_step2Internal q _ _ s (cstep s 6) 4 w _ cstep_6_false cstep_6_true hst6,
    eval_step2Internal q _ _ s (cstep s 5) 4 w _ cstep_5_false cstep_5_true hst5,
    eval_step2Internal q _ _ s (cstep s 4) 4 w _ cstep_4_false cstep_4_true hst4,
    HopAcc.eval_add, HopAcc.eval_add, HopAcc.eval_add,
    HopAcc.eval_step1 q _ _ ha0, HopAcc.eval_step1 q _ _ ha1,
    HopAcc.eval_step1 q _ _ ha2, HopAcc.eval_step1 q _ _ ha3,
    ← fwdExpect_one_canon q (cstepRaw s 0), ← fwdExpect_one_canon q (cstepRaw s 1),
    ← fwdExpect_one_canon q (cstepRaw s 2), ← fwdExpect_one_canon q (cstepRaw s 3),
    ← cstep_def s 0, ← cstep_def s 1, ← cstep_def s 2, ← cstep_def s 3,
    fwdExpect_two_eq]
  change (w * 3 : ℕ) * fwdExpect q 1 (cstep s 0) + (w * 3 : ℕ) * fwdExpect q 1 (cstep s 1) +
    (w * 3 : ℕ) * fwdExpect q 1 (cstep s 2) + (w * 3 : ℕ) * fwdExpect q 1 (cstep s 3) +
    ((w * 0 : ℕ) : ℝ) * fwdExpect q 1 s + 4 * ((w : ℝ) * fwdExpect q 1 (cstep s 4)) +
    4 * ((w : ℝ) * fwdExpect q 1 (cstep s 5)) + 4 * ((w : ℝ) * fwdExpect q 1 (cstep s 6)) +
    6 * ((w : ℝ) * fwdExpect q 1 (cstep s 7)) + 6 * ((w : ℝ) * fwdExpect q 1 (cstep s 8)) +
    6 * ((w : ℝ) * fwdExpect q 1 (cstep s 9)) + 6 * ((w : ℝ) * fwdExpect q 1 (cstep s 10)) +
    12 * ((w : ℝ) * fwdExpect q 1 (cstep s 11)) = _
  push_cast; ring

private lemma eval_sumHopPairs (q : ℕ → ℝ) :
    ∀ xs : List HopAcc, ((sumHopPairs xs).map (HopAcc.eval q)).sum = (xs.map (HopAcc.eval q)).sum
  | [] => by rw [sumHopPairs_nil]
  | [_] => by rw [sumHopPairs_singleton]
  | a :: b :: rest => by
    simp only [sumHopPairs_cons, List.map_cons, List.sum_cons, HopAcc.eval_add,
      eval_sumHopPairs q rest]
    ring

private lemma eval_foldl_add (q : ℕ → ℝ) (xs : List HopAcc) (acc : HopAcc) :
    (xs.foldl HopAcc.add acc).eval q = acc.eval q + (xs.map (HopAcc.eval q)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, HopAcc.eval_add]; simp only [List.map_cons, List.sum_cons]; ring

private lemma eval_sumHopAll (q : ℕ → ℝ) :
    ∀ (k : ℕ) (xs : List HopAcc), (sumHopAll k xs).eval q = (xs.map (HopAcc.eval q)).sum
  | 0, xs => by rw [sumHopAll_zero, eval_foldl_add]; simp [HopAcc.eval, HopAcc.zero_def]
  | _ + 1, [] => by simp [sumHopAll_nil, HopAcc.eval, HopAcc.zero_def]
  | _ + 1, [a] => by simp [sumHopAll_singleton]
  | k + 1, a :: b :: rest => by rw [sumHopAll_cons, eval_sumHopAll q k, eval_sumHopPairs]

private lemma eval_collectStep2 (q : ℕ → ℝ) (xs : List (CState × ℕ))
    (hoth : (collectStep2 xs).other = 0) :
    (collectStep2 xs).eval q = evalList (fwdExpect q 2) xs := by
  rw [collectStep2_def] at hoth ⊢
  rw [eval_sumHopAll, List.map_map]
  rw [sumHopAll_other, List.map_map] at hoth
  induction xs with
  | nil => simp [evalList]
  | cons p rest ih =>
    simp only [Function.comp_def, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hoth ⊢
    simp only [Function.comp_def] at ih
    rw [HopAcc.eval_step2 q p.1 p.2 hoth.1, ih hoth.2]
    simp only [evalList, List.map_cons, List.sum_cons]

/-- **Exact $m = 6$ Forward Uniformized Coefficient on `triLeafGraph` (Vertex `1`)**:
for every `rate > 0`, quality chain `M`, and state `s`,
`forwardDiscreteQualityCoeff triLeafGraph rate M 1 (some s) 6` equals the exact rational linear
combination of $M_0(1)_s, M_0(2)_s, M_0(3)_s, M_0(4)_s$ over $60^6 = 46656000000$. -/
theorem forwardDiscreteQualityCoeff_triLeaf_six {k : ℕ} [NeZero k] {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (s : Fin k) :
    forwardDiscreteQualityCoeff triLeafGraph rate M 1 (some s) 6 =
      (12014587611 * M.qualityDist 0 1 s + 4106699850 * M.qualityDist 0 2 s +
        760898880 * M.qualityDist 0 3 s + 29959200 * M.qualityDist 0 4 s) / 46656000000 := by
  rw [forwardDiscreteQualityCoeff_rate_indep triLeafGraph hrate]
  have h60 : (60 : ℝ) ^ 6 * forwardDiscreteQualityCoeff TL 1 M 1 (some s) 6 =
      fwdExpect (fun h ↦ M.qualityDist 0 h s) 6 initCState :=
    sixty_pow_mul_forwardDiscreteQualityCoeff_triLeaf M s 6
  have hev := eval_collectStep2 (fun h ↦ M.qualityDist 0 h s) (runDist 4)
    (by rw [← fwdTriLeafHops6_def, fwdTriLeafHops6_val])
  rw [← fwdTriLeafHops6_def, fwdTriLeafHops6_val, eval_runDist] at hev
  have hval : (60 : ℝ) ^ 6 * forwardDiscreteQualityCoeff TL 1 M 1 (some s) 6 =
      12014587611 * M.qualityDist 0 1 s + 4106699850 * M.qualityDist 0 2 s +
        760898880 * M.qualityDist 0 3 s + 29959200 * M.qualityDist 0 4 s := by
    rw [h60, ← hev]
    simp only [HopAcc.eval]
    norm_num
  have hden : (60 : ℝ) ^ 6 = 46656000000 := by norm_num
  rw [hden] at hval
  linarith

end TriLeafComputation

end Papers.arxiv_2501_13086
