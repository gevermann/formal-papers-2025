module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_20302.HopsetReduction
public import «Papers».arxiv_2508_20302.OnePhaseShortcut

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Graph Shortcut Reduction (Corollary 3.2 & Theorem 1.1)

Formalizes the unweighted shortcut reduction **Corollary 3.2** (`col:shortcutreduction`,
`main.tex:388-398`) and **Theorem 1.1** (`thm:overview`, `main.tex:303-305`) directly via
`oneEpochShortcutPMF`, avoiding edge-weight scaling (`log N`) and stretch (`ε`).

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.shortcutLambdaConst`: explicit threshold constant `c₀`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.shortcutEpochsPMF`: `k`-epoch unweighted iteration.
- `Papers.«arxiv-2508.20302».WeightedDigraph.shortcutReductionPMF`: full Corollary 3.2 algorithm.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.lamPrimeUnweighted_ge_two_and_cube_ge`: `λ' ≥ 2` and
  `λ ≤ λ'³` under `λ ≥ shortcutLambdaConst * (log n)³`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.shortcutReduction_spec`: **Corollary 3.2**
  (`col:shortcutreduction`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.overview_shortcut_reduction`: **Theorem 1.1**
  (`thm:overview`, `a = 0` shallow-graph shortcut black box).
-/

public section

namespace Papers.arxiv_2508_20302

open Cslib.Probability.PMF
open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Unweighted Parameter Regime -/

/-- Explicit constant `c₀ = 1,000,000` in Corollary 3.2's `λ ≥ c₀ (log n)³` condition
(`main.tex:389`), ensuring `λ' ≥ 2` and `λ ≤ λ'³` for unweighted shortcutting. -/
@[expose]
def shortcutLambdaConst : ℝ := 1000000

/-- For `n ≥ 9`, `lam ≥ 9`, and `lam ≥ shortcutLambdaConst * (log n)³`, the unweighted reduction
factor `λ' = lamPrimeUnweighted n 1 lam` satisfies `2 ≤ λ'`, `λ ≤ λ'³`, and
`log n / log λ' ≤ 3 * (log n / log λ)`. -/
theorem lamPrimeUnweighted_ge_two_and_cube_ge {n lam : ℕ}
    (hn : 9 ≤ n) (hlam : 9 ≤ lam)
    (hcond : shortcutLambdaConst * (Real.log (n : ℝ)) ^ 3 ≤ (lam : ℝ)) :
    2 ≤ lamPrimeUnweighted n 1 lam ∧
    (lam : ℝ) ≤ (lamPrimeUnweighted n 1 lam) ^ 3 ∧
    Real.log (n : ℝ) / Real.log (lamPrimeUnweighted n 1 lam) ≤
      3 * (Real.log (n : ℝ) / Real.log (lam : ℝ)) := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog3 : (2 : ℝ) / 3 ≤ Real.log 3 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      have : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; ring
    have h1 : Real.log 9 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 9) (by exact_mod_cast hn : (9 : ℝ) ≤ n)
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hden_eq : (2400 * ((1 + 3 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2) =
      9600 * (Real.log (n : ℝ)) ^ 2 := by norm_num
  have hden_pos : 0 < 9600 * (Real.log (n : ℝ)) ^ 2 := by positivity
  have hlp_eq : lamPrimeUnweighted n 1 lam = (lam : ℝ) / (9600 * (Real.log (n : ℝ)) ^ 2) := by
    rw [lamPrimeUnweighted_eq, hden_eq]
  have hge2 : 2 ≤ lamPrimeUnweighted n 1 lam := by
    rw [hlp_eq, le_div_iff₀ hden_pos]
    have hlog_sq_le_cb : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith
    unfold shortcutLambdaConst at hcond
    nlinarith
  have hcube : (lam : ℝ) ≤ (lamPrimeUnweighted n 1 lam) ^ 3 := by
    rw [hlp_eq, div_pow, le_div_iff₀ (by positivity)]
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    have hlam_sq : (shortcutLambdaConst * (Real.log (n : ℝ)) ^ 3) ^ 2 ≤ (lam : ℝ) ^ 2 := by
      have hlhs_nn : 0 ≤ shortcutLambdaConst * (Real.log (n : ℝ)) ^ 3 := by
        unfold shortcutLambdaConst; positivity
      nlinarith
    have hconst : (9600 : ℝ) ^ 3 ≤ shortcutLambdaConst ^ 2 := by
      unfold shortcutLambdaConst; norm_num
    have hsq_bound : (9600 : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 6 ≤ (lam : ℝ) ^ 2 := by
      have hlog6_nn : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 6 := by positivity
      have h1 : (9600 : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 6 ≤
          shortcutLambdaConst ^ 2 * (Real.log (n : ℝ)) ^ 6 :=
        mul_le_mul_of_nonneg_right hconst hlog6_nn
      have hrew : (shortcutLambdaConst * (Real.log (n : ℝ)) ^ 3) ^ 2 =
          shortcutLambdaConst ^ 2 * (Real.log (n : ℝ)) ^ 6 := by ring
      linarith
    have hfinal := mul_le_mul_of_nonneg_right hsq_bound hlam_pos.le
    calc (lam : ℝ) * (9600 * Real.log (n : ℝ) ^ 2) ^ 3
        = ((9600 : ℝ) ^ 3 * Real.log (n : ℝ) ^ 6) * (lam : ℝ) := by ring
      _ ≤ (lam : ℝ) ^ 2 * (lam : ℝ) := hfinal
      _ = (lam : ℝ) ^ 3 := by ring
  refine ⟨hge2, hcube, ?_⟩
  have hlog_lp_pos : 0 < Real.log (lamPrimeUnweighted n 1 lam) := Real.log_pos (by linarith)
  have hlog_lam_pos : 0 < Real.log (lam : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < lam) : (1 : ℝ) < lam)
  have hlog_le : Real.log (lam : ℝ) ≤ 3 * Real.log (lamPrimeUnweighted n 1 lam) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < lam) : (0 : ℝ) < lam) hcube
    rw [Real.log_pow] at h1
    simpa using h1
  rw [div_le_iff₀ hlog_lp_pos]
  have hmul : Real.log (n : ℝ) * Real.log (lam : ℝ) ≤
      Real.log (n : ℝ) * (3 * Real.log (lamPrimeUnweighted n 1 lam)) :=
    mul_le_mul_of_nonneg_left hlog_le hlog_pos.le
  have heq : 3 * (Real.log (n : ℝ) / Real.log (lam : ℝ)) * Real.log (lamPrimeUnweighted n 1 lam) =
      (Real.log (n : ℝ) * (3 * Real.log (lamPrimeUnweighted n 1 lam))) / Real.log (lam : ℝ) := by
    ring
  rw [heq, le_div_iff₀ hlog_lam_pos]
  exact hmul

/-! ### Multi-Epoch Unweighted Shortcut Algorithm -/

/-- Sequential composition of `k` unweighted shortcut epochs starting from `G₀`. -/
noncomputable def shortcutEpochsPMF [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {a b : ℝ} (oracle : ShortcutOracle V lam h a b)
    (G₀ : Digraph V) [DecidableRel G₀.Adj] (deg R : ℕ) : ℕ → PMF (WeightedDigraph V × ParCost)
  | 0 => PMF.pure (empty V, ParCost.zero)
  | k + 1 =>
    (shortcutEpochsPMF oracle G₀ deg R k).bind fun acc ↦
    (oneEpochShortcutPMF oracle ((ofDigraph G₀).union acc.1).toDigraph deg R).map fun ep ↦
      (acc.1.union ep.1, ParCost.seq acc.2 ep.2)

/-- Full randomized general-graph shortcut reduction algorithm of **Corollary 3.2**
(`col:shortcutreduction`, `main.tex:388-398`):
- If `|V| - 1 ≤ λ * h`, calls `oracle.run (ofDigraph G)` directly (1 call).
- Otherwise (`λ * h / 2 < |V|`, so `deg = 1`), runs `T_ep = epochCount |V| λ'` unweighted epochs
  with `R = repCount |V| T_ep c` repetitions, followed by one final call to `oracle` (whenever the
  `T_ep`-epoch graph has reachability diameter `≤ λ * h`, which holds with probability
  `≥ 1 - 1 / n^c`) to bring the reachability diameter down to exact `h`. -/
noncomputable def shortcutReductionPMF [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {a b : ℝ} (oracle : ShortcutOracle V lam h a b)
    (G : Digraph V) [DecidableRel G.Adj] (c : ℕ) : PMF (WeightedDigraph V × ParCost) := by
  classical
  exact
    let n := Fintype.card V
    if n - 1 ≤ lam * h then
      PMF.pure (ofDigraph (oracle.run (ofDigraph G)).toDigraph,
        ParCost.oracleCall (digraphEdgeCount G))
    else
      let lam' := lamPrimeUnweighted n 1 lam
      let T_ep := epochCount n lam'
      let R := repCount n T_ep c
      (shortcutEpochsPMF oracle G 1 R T_ep).map fun acc ↦
        let Gcur := ((ofDigraph G).union acc.1).toDigraph
        if HasReachabilityDiameter Gcur (lam * h) then
          let E_fin := ofDigraph (oracle.run ((ofDigraph G).union acc.1)).toDigraph
          (acc.1.union E_fin,
            ParCost.seq acc.2 (ParCost.oracleCall ((ofDigraph G).union acc.1).edgeCount))
        else
          acc

/-- Helper: if `acc` is unit-weighted, then `ofDigraph ((ofDigraph G₀).union acc).toDigraph =
(ofDigraph G₀).union acc`. -/
private theorem ofDigraph_union_eq_of_unit (G₀ : Digraph V) [DecidableRel G₀.Adj]
    {acc : WeightedDigraph V} (hunit : ∀ {u v : V} (he : acc.Adj u v), acc.edgeLen he = 1) :
    ofDigraph ((ofDigraph G₀).union acc).toDigraph = (ofDigraph G₀).union acc := by
  refine ofDigraph_toDigraph_of_unit fun he ↦ ?_
  rcases edgeLen_union_eq_left_or_right he with ⟨hL, heq⟩ | ⟨hR, heq⟩
  · rw [heq]; exact edgeLen_ofDigraph G₀ hL
  · rw [heq]; exact hunit hR

/-- Deterministic invariants of `shortcutEpochsPMF` after `k` epochs. -/
private theorem shortcutEpochsPMF_det [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {a b : ℝ} (oracle : ShortcutOracle V lam h a b)
    (G₀ : Digraph V) [DecidableRel G₀.Adj] {deg : ℕ} (R k : ℕ)
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd_le : lam * h / 2 ≤ Fintype.card V ^ deg) :
    let n := Fintype.card V
    let T_DAG := dagIters (groupFactor lam h) n
    let K : ℝ := 1 + 9 * (R : ℝ) * (1 + a) ^ T_DAG
    let α_s : ℝ := 3 * (R : ℝ) * (T_DAG : ℝ) * a
    let β_s : ℝ := (R : ℝ) * (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b)
    ∀ res ∈ (shortcutEpochsPMF oracle G₀ deg R k).support,
      (∀ {u v : V} (he : res.1.Adj u v), res.1.edgeLen he = 1) ∧
      (∀ u v : V, res.1.Adj u v → Relation.ReflTransGen G₀.Adj u v) ∧
      (((ofDigraph G₀).union res.1).edgeCount : ℝ) ≤
        K ^ k * ((digraphEdgeCount G₀ : ℝ) + (k : ℝ) * (T_DAG : ℝ) * b) ∧
      (a * (T_DAG : ℝ) ≤ 1 →
        (res.1.edgeCount : ℝ) ≤
          ((1 + α_s) ^ k - 1) * (digraphEdgeCount G₀ : ℝ) + (k : ℝ) * (1 + α_s) ^ k * β_s) ∧
      res.2.seqOracleCalls ≤ k * (R * T_DAG) ∧
      res.2.maxOracleEdges ≤ 2 * res.1.edgeCount + digraphEdgeCount G₀ + 2 * n ∧
      res.2.addWork ≤ k * (R * ((lddLevels n + 1) *
        (4 * lddSampleCount n deg * (res.1.edgeCount + digraphEdgeCount G₀ + n)))) ∧
      res.2.addDepth ≤ k * ((lddLevels n + 1) * (lam * h / 2 + 1)) := by
  intro n T_DAG K α_s β_s
  have hK_ge1 : (1 : ℝ) ≤ K := by
    have : 0 ≤ 9 * (R : ℝ) * (1 + a) ^ T_DAG := by positivity
    linarith
  have hαs_nn : 0 ≤ α_s := by positivity
  have hβs_nn : 0 ≤ β_s := by positivity
  induction k with
  | zero =>
    intro res hres
    simp only [shortcutEpochsPMF, PMF.mem_support_pure_iff] at hres
    subst hres
    refine ⟨fun he ↦ False.elim (adj_empty _ _ he), fun _ _ he ↦ False.elim (adj_empty _ _ he),
      by simp [digraphEdgeCount], fun _ ↦ by simp, by simp [ParCost.zero],
      by simp [ParCost.zero], by simp [ParCost.zero], by simp [ParCost.zero]⟩
  | succ k ih =>
    intro res hres
    simp only [shortcutEpochsPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
    rcases hres with ⟨acc, hacc, ep, hep, rfl⟩
    obtain ⟨hu1, htc1, hgen1, hsm1, hcal1, hmax1, hwk1, hdp1⟩ := ih acc hacc
    set GcurW := (ofDigraph G₀).union acc.1
    have hGcur_eq : ofDigraph GcurW.toDigraph = GcurW := ofDigraph_union_eq_of_unit G₀ hu1
    have hdg_eq : digraphEdgeCount GcurW.toDigraph = GcurW.edgeCount := by
      simp [digraphEdgeCount, hGcur_eq]
    have hepspec := oneEpochShortcutPMF_spec oracle GcurW.toDigraph R hn hlam hh ha hb hd_le
    obtain ⟨hu2, htc2, hgen2, hsm2, hcal2, hmax2, hwk2, hdp2⟩ := hepspec.1 ep hep
    rw [hGcur_eq] at hgen2 hsm2 hmax2
    rw [hdg_eq] at hgen2 hsm2 hmax2 hwk2
    have hunion_eq : (ofDigraph G₀).union (acc.1.union ep.1) = GcurW.union ep.1 :=
      (union_assoc (ofDigraph G₀) acc.1 ep.1).symm
    have hni_le_n : GcurW.nonIsolated.card ≤ n := (card_nonIsolated_le_min GcurW).1
    have hni_le_2m : GcurW.nonIsolated.card ≤ 2 * GcurW.edgeCount :=
      (card_nonIsolated_le_min GcurW).2
    have hacc_le_u : acc.1.edgeCount ≤ (acc.1.union ep.1).edgeCount :=
      edgeCount_le_union_left acc.1 ep.1
    have hep_le_u : ep.1.edgeCount ≤ (acc.1.union ep.1).edgeCount :=
      edgeCount_le_union_right acc.1 ep.1
    have hm_acc_le : GcurW.edgeCount ≤ acc.1.edgeCount + digraphEdgeCount G₀ := by
      rw [add_comm]; exact edgeCount_union_le (ofDigraph G₀) acc.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v he
      rcases edgeLen_union_eq_left_or_right he with ⟨hL, heq⟩ | ⟨hR, heq⟩
      · rw [heq]; exact hu1 hL
      · rw [heq]; exact hu2 hR
    · intro u v huv
      rcases (adj_union_iff acc.1 ep.1 u v).mp huv with hL | hR
      · exact htc1 u v hL
      · have hrt : Relation.ReflTransGen GcurW.toDigraph.Adj u v := htc2 u v hR
        clear huv hR
        induction hrt with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih' =>
          rcases (adj_union_iff (ofDigraph G₀) acc.1 _ _).mp hab with hG | hA
          · exact ih'.trans (Relation.ReflTransGen.single ((adj_ofDigraph G₀ _ _).mp hG))
          · exact ih'.trans (htc1 _ _ hA)
    · have hu_le : (((ofDigraph G₀).union (acc.1.union ep.1)).edgeCount : ℝ) ≤
          (GcurW.edgeCount : ℝ) + (ep.1.edgeCount : ℝ) := by
        rw [hunion_eq]; exact_mod_cast edgeCount_union_le GcurW ep.1
      have hni2R : (GcurW.nonIsolated.card : ℝ) ≤ 2 * (GcurW.edgeCount : ℝ) := by
        exact_mod_cast hni_le_2m
      have hpow1 : (1 : ℝ) ≤ (1 + a) ^ T_DAG := one_le_pow₀ (by linarith)
      have hep_bound : (ep.1.edgeCount : ℝ) ≤
          9 * (R : ℝ) * (1 + a) ^ T_DAG * ((GcurW.edgeCount : ℝ) + (T_DAG : ℝ) * b) := by
        have hinner : 2 * (GcurW.nonIsolated.card : ℝ) +
            (1 + a) ^ T_DAG * ((GcurW.edgeCount : ℝ) + 2 * (GcurW.nonIsolated.card : ℝ) +
              (T_DAG : ℝ) * b) ≤
            9 * (1 + a) ^ T_DAG * ((GcurW.edgeCount : ℝ) + (T_DAG : ℝ) * b) := by
          have hm_nn : (0 : ℝ) ≤ (GcurW.edgeCount : ℝ) := Nat.cast_nonneg _
          have h4m : 2 * (GcurW.nonIsolated.card : ℝ) ≤
              4 * (1 + a) ^ T_DAG * (GcurW.edgeCount : ℝ) := by nlinarith
          have h5m : (1 + a) ^ T_DAG * ((GcurW.edgeCount : ℝ) + 2 * (GcurW.nonIsolated.card : ℝ) +
                (T_DAG : ℝ) * b) ≤
              (1 + a) ^ T_DAG * (5 * (GcurW.edgeCount : ℝ) + (T_DAG : ℝ) * b) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have htb_nn : (0 : ℝ) ≤ (1 + a) ^ T_DAG * ((T_DAG : ℝ) * b) := by positivity
          nlinarith
        calc (ep.1.edgeCount : ℝ)
            ≤ (R : ℝ) * (2 * (GcurW.nonIsolated.card : ℝ) +
                (1 + a) ^ T_DAG * ((GcurW.edgeCount : ℝ) + 2 * (GcurW.nonIsolated.card : ℝ) +
                  (T_DAG : ℝ) * b)) := hgen2
          _ ≤ (R : ℝ) * (9 * (1 + a) ^ T_DAG * ((GcurW.edgeCount : ℝ) + (T_DAG : ℝ) * b)) :=
              mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg R)
          _ = 9 * (R : ℝ) * (1 + a) ^ T_DAG * ((GcurW.edgeCount : ℝ) + (T_DAG : ℝ) * b) := by ring
      have hK_step : (((ofDigraph G₀).union (acc.1.union ep.1)).edgeCount : ℝ) ≤
          K * (GcurW.edgeCount : ℝ) + K * ((T_DAG : ℝ) * b) := by
        have htb_nn : (0 : ℝ) ≤ (T_DAG : ℝ) * b := by positivity
        have hK_eq : K = 1 + 9 * (R : ℝ) * (1 + a) ^ T_DAG := rfl
        nlinarith
      have hKk : K ≤ K ^ (k + 1) := by
        rw [pow_succ]; have h1 : (1 : ℝ) ≤ K ^ k := one_le_pow₀ hK_ge1; nlinarith
      have h1 := mul_le_mul_of_nonneg_left hgen1 (by linarith : 0 ≤ K)
      have h2 : K * ((T_DAG : ℝ) * b) ≤ K ^ (k + 1) * ((T_DAG : ℝ) * b) :=
        mul_le_mul_of_nonneg_right hKk (by positivity)
      calc (((ofDigraph G₀).union (acc.1.union ep.1)).edgeCount : ℝ)
          ≤ K * (K ^ k * ((digraphEdgeCount G₀ : ℝ) + (k : ℝ) * (T_DAG : ℝ) * b)) +
              K ^ (k + 1) * ((T_DAG : ℝ) * b) := by linarith
        _ = K ^ (k + 1) *
              ((digraphEdgeCount G₀ : ℝ) + ((k + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b) := by
            rw [pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · intro haT
      have hsm_ep := hsm2 haT
      have hniR : (GcurW.nonIsolated.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hni_le_n
      have hmR : (GcurW.edgeCount : ℝ) ≤ (digraphEdgeCount G₀ : ℝ) + (acc.1.edgeCount : ℝ) := by
        exact_mod_cast (by omega : GcurW.edgeCount ≤ digraphEdgeCount G₀ + acc.1.edgeCount)
      have h3aTn : 3 * (T_DAG : ℝ) * (a * (2 * (n : ℝ))) ≤ 6 * (n : ℝ) := by
        have : 6 * (a * (T_DAG : ℝ)) * (n : ℝ) ≤ 6 * 1 * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
        linarith
      have hep_lin : (ep.1.edgeCount : ℝ) ≤
          α_s * ((digraphEdgeCount G₀ : ℝ) + (acc.1.edgeCount : ℝ)) + β_s := by
        have hinner : 2 * (GcurW.nonIsolated.card : ℝ) +
            3 * (T_DAG : ℝ) * (a * ((GcurW.edgeCount : ℝ) + 2 * (GcurW.nonIsolated.card : ℝ)) +
              b) ≤
            3 * (T_DAG : ℝ) * a * ((digraphEdgeCount G₀ : ℝ) + (acc.1.edgeCount : ℝ)) +
              (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b) := by
          have h1 : a * ((GcurW.edgeCount : ℝ) + 2 * (GcurW.nonIsolated.card : ℝ)) ≤
              a * (((digraphEdgeCount G₀ : ℝ) + (acc.1.edgeCount : ℝ)) + 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) ha
          have h2 : 3 * (T_DAG : ℝ) *
                (a * ((GcurW.edgeCount : ℝ) + 2 * (GcurW.nonIsolated.card : ℝ)) + b) ≤
              3 * (T_DAG : ℝ) *
                (a * (((digraphEdgeCount G₀ : ℝ) + (acc.1.edgeCount : ℝ)) + 2 * (n : ℝ)) + b) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        calc (ep.1.edgeCount : ℝ)
            ≤ (R : ℝ) * (2 * (GcurW.nonIsolated.card : ℝ) +
                3 * (T_DAG : ℝ) *
                  (a * ((GcurW.edgeCount : ℝ) + 2 * (GcurW.nonIsolated.card : ℝ)) + b)) := hsm_ep
          _ ≤ (R : ℝ) * (3 * (T_DAG : ℝ) * a * ((digraphEdgeCount G₀ : ℝ) +
                (acc.1.edgeCount : ℝ)) + (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b)) :=
              mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg R)
          _ = α_s * ((digraphEdgeCount G₀ : ℝ) + (acc.1.edgeCount : ℝ)) + β_s := by
              simp only [α_s, β_s]; ring
      have hacc'_le : ((acc.1.union ep.1).edgeCount : ℝ) ≤
          (acc.1.edgeCount : ℝ) +
            (α_s * ((digraphEdgeCount G₀ : ℝ) + (acc.1.edgeCount : ℝ)) + β_s) := by
        have h1 : ((acc.1.union ep.1).edgeCount : ℝ) ≤
            (acc.1.edgeCount : ℝ) + (ep.1.edgeCount : ℝ) := by
          exact_mod_cast edgeCount_union_le acc.1 ep.1
        linarith
      exact size_recurrence_step hαs_nn hβs_nn hacc'_le (hsm1 haT)
    · simp only [ParCost.seq]
      rw [Nat.add_mul, Nat.one_mul]
      dsimp only [T_DAG, n] at hcal1 ⊢
      omega
    · simp only [ParCost.seq]; omega
    · simp only [ParCost.seq]
      have hw1' : acc.2.addWork ≤ k * (R * ((lddLevels n + 1) *
          (4 * lddSampleCount n deg *
            ((acc.1.union ep.1).edgeCount + digraphEdgeCount G₀ + n)))) :=
        le_trans hwk1 (Nat.mul_le_mul_left k (Nat.mul_le_mul_left R
          (Nat.mul_le_mul_left (lddLevels n + 1) (Nat.mul_le_mul_left (4 * lddSampleCount n deg)
            (by omega)))))
      have hw2' : ep.2.addWork ≤ R * ((lddLevels n + 1) *
          (4 * lddSampleCount n deg *
            ((acc.1.union ep.1).edgeCount + digraphEdgeCount G₀ + n))) :=
        le_trans hwk2 (Nat.mul_le_mul_left R
          (Nat.mul_le_mul_left (lddLevels n + 1) (Nat.mul_le_mul_left (4 * lddSampleCount n deg)
            (by omega))))
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [ParCost.seq]
      rw [Nat.add_mul, Nat.one_mul]
      dsimp only [n] at hdp1 ⊢
      omega

/-- Per-pair failure probability across `k` unweighted shortcut epochs. -/
private theorem shortcutEpochsPMF_pair_prob [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {a b : ℝ} (oracle : ShortcutOracle V lam h a b)
    (G₀ : Digraph V) [DecidableRel G₀.Adj] {R : ℕ}
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd_le : lam * h / 2 ≤ Fintype.card V)
    {u v : V} (hreach : (ofDigraph G₀).Reachable u v) :
    let n := Fintype.card V
    let lam' := lamPrimeUnweighted n 1 lam
    ∀ k : ℕ,
      ((shortcutEpochsPMF oracle G₀ 1 R k).toOuterMeasure
        {res | ¬∃ p : Walk ((ofDigraph G₀).union res.1) u v,
          (p.hopLength : ℝ) ≤ epochHopBound n h lam' k}).toReal ≤
        (k : ℝ) * (1 / 2 : ℝ) ^ R := by
  intro n lam'
  have hd_le1 : lam * h / 2 ≤ Fintype.card V ^ 1 := by simpa using hd_le
  have hlp_pos : 0 < lam' := lamPrimeUnweighted_pos hn (by omega)
  intro k
  induction k with
  | zero =>
    simp only [shortcutEpochsPMF, Nat.cast_zero, zero_mul]
    have hzero : (PMF.pure (empty V, ParCost.zero)).toOuterMeasure
        {res | ¬∃ p : Walk ((ofDigraph G₀).union res.1) u v,
          (p.hopLength : ℝ) ≤ epochHopBound n h lam' 0} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro res hres hfail
      rw [PMF.mem_support_pure_iff] at hres
      subst hres
      obtain ⟨p₀, hnodup, _⟩ := exists_walk_weight_eq_dist hreach
      have hlen : p₀.hopLength ≤ n := by
        have := Walk.hopLength_le_card_sub_one p₀ hnodup; omega
      apply hfail
      obtain ⟨p₀', hp₀'l, _⟩ := walk_cast_eq (union_empty (ofDigraph G₀)).symm p₀
      refine ⟨p₀', ?_⟩
      rw [hp₀'l, epochHopBound_zero]
      exact_mod_cast hlen
    rw [hzero, ENNReal.toReal_zero]
  | succ k ih =>
    set GoodK : Set (WeightedDigraph V × ParCost) :=
      {acc | ∃ p : Walk ((ofDigraph G₀).union acc.1) u v,
        (p.hopLength : ℝ) ≤ epochHopBound n h lam' k}
    set BadNext : Set (WeightedDigraph V × ParCost) :=
      {res | ¬∃ q : Walk ((ofDigraph G₀).union res.1) u v,
        (q.hopLength : ℝ) ≤ epochHopBound n h lam' (k + 1)}
    have hdetk := shortcutEpochsPMF_det oracle G₀ R k hn hlam hh ha hb hd_le1
    dsimp only [shortcutEpochsPMF]
    trans (((shortcutEpochsPMF oracle G₀ 1 R k).toOuterMeasure GoodKᶜ).toReal + (1 / 2 : ℝ) ^ R)
    · apply toOuterMeasure_bind_failure_toReal_le _ _ GoodK BadNext (error := (1 / 2 : ℝ) ^ R)
        (by positivity)
      intro acc hacc hgood
      obtain ⟨hu1, _⟩ := hdetk acc hacc
      set GcurW := (ofDigraph G₀).union acc.1
      have hGcur_eq : ofDigraph GcurW.toDigraph = GcurW := ofDigraph_union_eq_of_unit G₀ hu1
      obtain ⟨p, hplen_le⟩ := hgood
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hp0 : p.hopLength = 0
      · cases p with
        | nil =>
          have hzero : (oneEpochShortcutPMF oracle GcurW.toDigraph 1 R).toOuterMeasure
              ((fun ep : WeightedDigraph V × ParCost ↦
                (acc.1.union ep.1, ParCost.seq acc.2 ep.2)) ⁻¹' BadNext) = 0 := by
            rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
            intro ep _ hfail
            apply hfail
            refine ⟨Walk.nil, ?_⟩
            simp only [Walk.hopLength_nil, Nat.cast_zero, epochHopBound_succ]
            have h0_le : (0 : ℝ) ≤ epochHopBound n h lam' k := by
              have htmp := hplen_le
              simp only [Walk.hopLength_nil, Nat.cast_zero] at htmp
              exact htmp
            positivity
          rw [hzero, ENNReal.toReal_zero]
          positivity
        | cons _ _ => simp at hp0
      · have hp1 : 1 ≤ p.hopLength := by omega
        have hepspec := oneEpochShortcutPMF_spec oracle GcurW.toDigraph R hn hlam hh ha hb hd_le1
        obtain ⟨p', hp'len, _⟩ := walk_cast_eq hGcur_eq.symm p
        have hsub : ((fun ep : WeightedDigraph V × ParCost ↦
              (acc.1.union ep.1, ParCost.seq acc.2 ep.2)) ⁻¹' BadNext) ⊆
            {ep | ¬∃ q : Walk ((ofDigraph GcurW.toDigraph).union ep.1) u v,
              (q.hopLength : ℝ) ≤ (p'.hopLength : ℝ) / lam' + (h : ℝ)} := by
          intro ep hfail hgood_ep
          obtain ⟨q, hql⟩ := hgood_ep
          have hunion_eq : (ofDigraph GcurW.toDigraph).union ep.1 =
              (ofDigraph G₀).union (acc.1.union ep.1) := by
            rw [hGcur_eq]; exact union_assoc (ofDigraph G₀) acc.1 ep.1
          obtain ⟨q', hq'l, _⟩ := walk_cast_eq hunion_eq q
          apply hfail
          refine ⟨q', ?_⟩
          rw [hq'l, epochHopBound_succ]
          rw [hp'len] at hql
          have hdiv : (p.hopLength : ℝ) / lam' ≤ epochHopBound n h lam' k / lam' :=
            div_le_div_of_nonneg_right hplen_le hlp_pos.le
          linarith
        exact le_trans
          (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            (((oneEpochShortcutPMF oracle GcurW.toDigraph 1 R).toOuterMeasure).mono hsub))
          (hepspec.2 p' (by rw [hp'len]; exact hp1))
    · have hcompl : GoodKᶜ = {res | ¬∃ p : Walk ((ofDigraph G₀).union res.1) u v,
          (p.hopLength : ℝ) ≤ epochHopBound n h lam' k} := by
        ext res; simp [GoodK]
      rw [hcompl, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith

/-- **Corollary 3.2 (`col:shortcutreduction`, `main.tex:388-398`)**:
given `n, lam, h ≥ 9`, `a, b ≥ 0`, `lam ≥ shortcutLambdaConst * (log n)³`, and a shallow-graph
shortcut oracle `oracle : ShortcutOracle V lam h a b`, the randomized algorithm
`shortcutReductionPMF oracle G c` returns `(E, cost)` such that:
1. `T_DAG ≤ 4 * max 1 (log_λ n)` and `T_ep ≤ 5 * max 1 (log_λ n)`.
2. With probability at least `1 - 1 / n^c`, `E.toDigraph` is an `h`-shortcut for `G`.
3. Deterministically on the entire support:
   - `E` is unit-weighted and contained in the transitive closure of `G`,
   - general-`a` size bound:
     `|E| ≤ (10 * max 1 R)^{T_ep} * (1 + a)^{T_ep * T_DAG + 1} * (m + (T_ep + 1) * T_DAG * b)`,
   - small-`a` size bound: whenever `3 * R * T_DAG * T_ep * a ≤ 1`,
     `|E| ≤ 50 * (R * T_DAG * T_ep) * (a * m + b + n)`,
   - sequential oracle calls `≤ T_ep * R * T_DAG + 1`,
   - max oracle input edges `≤ 2 * |E| + m + 2 * n`,
   - additional work `≤ T_ep * R * ((lddLevels n + 1) * (4 * lddSampleCount n 1 * (|E| + m + n)))`,
   - additional depth `≤ T_ep * ((lddLevels n + 1) * (lam * h / 2 + 1))`. -/
theorem shortcutReduction_spec [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {a b : ℝ} (oracle : ShortcutOracle V lam h a b)
    (G : Digraph V) [DecidableRel G.Adj] (c : ℕ)
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcond : shortcutLambdaConst * (Real.log (Fintype.card V : ℝ)) ^ 3 ≤ (lam : ℝ)) :
    let n := Fintype.card V
    let T_DAG := dagIters (groupFactor lam h) n
    let lam' := lamPrimeUnweighted n 1 lam
    let T_ep := epochCount n lam'
    let R := repCount n T_ep c
    let μ := shortcutReductionPMF oracle G c
    (T_DAG : ℝ) ≤ 4 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) ∧
    (T_ep : ℝ) ≤ 5 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) ∧
    (μ.toOuterMeasure {res | ¬IsShortcut G res.1.toDigraph h}).toReal ≤ 1 / (n : ℝ) ^ c ∧
    (∀ res ∈ μ.support,
      (∀ {u v : V} (he : res.1.Adj u v), res.1.edgeLen he = 1) ∧
      (∀ u v : V, res.1.Adj u v → Relation.ReflTransGen G.Adj u v) ∧
      (res.1.edgeCount : ℝ) ≤ (10 * max 1 (R : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) *
        ((digraphEdgeCount G : ℝ) + ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b) ∧
      (3 * (R : ℝ) * (T_DAG : ℝ) * (T_ep : ℝ) * a ≤ 1 →
        (res.1.edgeCount : ℝ) ≤
          50 * ((R * T_DAG * T_ep : ℕ) : ℝ) * (a * (digraphEdgeCount G : ℝ) + b + (n : ℝ))) ∧
      res.2.seqOracleCalls ≤ T_ep * (R * T_DAG) + 1 ∧
      res.2.maxOracleEdges ≤ 2 * res.1.edgeCount + digraphEdgeCount G + 2 * n ∧
      res.2.addWork ≤ T_ep * (R * ((lddLevels n + 1) *
        (4 * lddSampleCount n 1 * (res.1.edgeCount + digraphEdgeCount G + n)))) ∧
      res.2.addDepth ≤ T_ep * ((lddLevels n + 1) * (lam * h / 2 + 1))) := by
  intro n T_DAG lam' T_ep R μ
  classical
  obtain ⟨hge2, hcube, _⟩ := lamPrimeUnweighted_ge_two_and_cube_ge hn hlam hcond
  obtain ⟨hTep1, hTep_le, _⟩ := epochCount_spec hn hlam hge2 hcube
  have hTDAG_le : (T_DAG : ℝ) ≤ 4 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) :=
    dagIters_groupFactor_le hlam hh le_rfl
  have hTDAG1 : 1 ≤ T_DAG := by
    have hk2 : 2 ≤ groupFactor lam h := by have := eight_le_groupFactor hlam hh; omega
    have h1 := dagIters_mono hk2 (by omega : 1 ≤ n)
    simpa [dagIters_one] using h1
  have hR1 : 1 ≤ R := one_le_repCount n T_ep c
  have hprod1 : 1 ≤ R * T_DAG * T_ep := Nat.mul_pos (Nat.mul_pos hR1 hTDAG1) hTep1
  have hpref_ge1 : (1 : ℝ) ≤ (10 * max 1 (R : ℝ)) ^ T_ep := by
    have hbase : (1 : ℝ) ≤ 10 * max 1 (R : ℝ) := by
      have : (1 : ℝ) ≤ max 1 (R : ℝ) := le_max_left _ _; linarith
    exact one_le_pow₀ hbase
  have h1a_ge1 : (1 : ℝ) ≤ (1 + a) ^ (T_ep * T_DAG + 1) := one_le_pow₀ (by linarith)
  refine ⟨hTDAG_le, hTep_le, ?_⟩
  by_cases hfast : n - 1 ≤ lam * h
  · have hμ_eq : μ = PMF.pure (ofDigraph (oracle.run (ofDigraph G)).toDigraph,
        ParCost.oracleCall (digraphEdgeCount G)) := by
      simp only [μ, shortcutReductionPMF]
      exact ite_eq_left hfast
    have hGdiam : HasReachabilityDiameter G (lam * h) := by
      rw [hasReachabilityDiameter_iff]
      intro u v hr
      obtain ⟨p, hnodup, _⟩ := exists_walk_weight_eq_dist hr
      have hplen : p.hopLength ≤ n - 1 := Walk.hopLength_le_card_sub_one p hnodup
      have hwt_eq : ∀ {x y : V} (q : Walk (ofDigraph G) x y), q.weight = q.hopLength := by
        intro x y q
        induction q with
        | nil => rfl
        | cons hadj r ih =>
          simp only [Walk.weight_cons, Walk.hopLength_cons, edgeLen_ofDigraph]
          change 1 + r.weight = r.hopLength + 1; omega
      have hpwt : p.weight = p.hopLength := hwt_eq p
      exact le_trans (dist_le_walk_weight p) (Nat.cast_le.mpr (by omega))
    have hsc : IsShortcut G (oracle.run (ofDigraph G)).toDigraph h := by
      obtain ⟨_, hsc_raw⟩ := oracle.is_shortcut G hGdiam
      convert hsc_raw
    have hsz1 := oracle.size_le G hGdiam
    have hed_eq : (ofDigraph (oracle.run (ofDigraph G)).toDigraph).edgeCount =
        (oracle.run (ofDigraph G)).edgeCount := by
      simp only [edgeCount, edgeSet]
      congr 1
      exact Finset.filter_congr fun e _ ↦ adj_ofDigraph _ e.1 e.2
    rw [hμ_eq]
    constructor
    · have hzero : (PMF.pure (ofDigraph (oracle.run (ofDigraph G)).toDigraph,
          ParCost.oracleCall (digraphEdgeCount G))).toOuterMeasure
          {res | ¬IsShortcut G res.1.toDigraph h} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro res hres hfail
        rw [PMF.mem_support_pure_iff] at hres
        subst hres
        simp only [Set.mem_ofPred_eq, toDigraph_ofDigraph] at hfail
        exact hfail hsc
      rw [hzero, ENNReal.toReal_zero]
      positivity
    · intro res hres
      rw [PMF.mem_support_pure_iff] at hres
      subst hres
      refine ⟨fun he ↦ edgeLen_ofDigraph _ he,
        fun u v huv ↦ hsc.sub_tc u v ((adj_ofDigraph _ u v).mp huv), ?_, ?_,
        by simp [ParCost.oracleCall], by simp [ParCost.oracleCall]; omega,
        by simp [ParCost.oracleCall], by simp [ParCost.oracleCall]⟩
      · rw [hed_eq]
        have h1a_le : 1 + a ≤ (1 + a) ^ (T_ep * T_DAG + 1) := by
          calc 1 + a = (1 + a) ^ 1 := (pow_one _).symm
            _ ≤ (1 + a) ^ (T_ep * T_DAG + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        have ha_le : a ≤ (10 * max 1 (R : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) := by
          have : a ≤ 1 + a := by linarith
          nlinarith
        have hb_le : b ≤ ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b := by
          have h1 : (1 : ℝ) ≤ ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) := by
            have : 1 ≤ (T_ep + 1) * T_DAG := Nat.mul_pos (by omega) hTDAG1
            exact_mod_cast this
          nlinarith
        have hm_nn : (0 : ℝ) ≤ (digraphEdgeCount G : ℝ) := Nat.cast_nonneg _
        have hmul1 : a * (digraphEdgeCount G : ℝ) ≤
            (10 * max 1 (R : ℝ)) ^ T_ep * (1 + a) ^ (T_ep * T_DAG + 1) *
              (digraphEdgeCount G : ℝ) :=
          mul_le_mul_of_nonneg_right ha_le hm_nn
        have hmul2 : b ≤ (10 * max 1 (R : ℝ)) ^ T_ep *
            (1 + a) ^ (T_ep * T_DAG + 1) * (((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b) := by
          have hnn : 0 ≤ ((T_ep + 1 : ℕ) : ℝ) * (T_DAG : ℝ) * b := by positivity
          have h1_le : (1 : ℝ) ≤ (10 * max 1 (R : ℝ)) ^ T_ep *
              (1 + a) ^ (T_ep * T_DAG + 1) := by nlinarith
          nlinarith
        linarith
      · intro _
        rw [hed_eq]
        have hpR : (1 : ℝ) ≤ ((R * T_DAG * T_ep : ℕ) : ℝ) := by exact_mod_cast hprod1
        have hnn : 0 ≤ a * (digraphEdgeCount G : ℝ) + b + (n : ℝ) := by positivity
        nlinarith
  · have hd_le : lam * h / 2 ≤ Fintype.card V := by omega
    have hd_le1 : lam * h / 2 ≤ Fintype.card V ^ 1 := by simpa using hd_le
    set stepFn : WeightedDigraph V × ParCost → WeightedDigraph V × ParCost := fun acc ↦
      let Gcur := ((ofDigraph G).union acc.1).toDigraph
      if HasReachabilityDiameter Gcur (lam * h) then
        let E_fin := ofDigraph (oracle.run ((ofDigraph G).union acc.1)).toDigraph
        (acc.1.union E_fin,
          ParCost.seq acc.2 (ParCost.oracleCall ((ofDigraph G).union acc.1).edgeCount))
      else acc
    have hμ_eq : μ = (shortcutEpochsPMF oracle G 1 R T_ep).map stepFn := by
      simp only [μ, shortcutReductionPMF]
      exact ite_eq_right hfast
    have hdet := shortcutEpochsPMF_det oracle G R T_ep hn hlam hh ha hb hd_le1
    rw [hμ_eq]
    constructor
    · -- High-probability shortcut correctness via union bound over all `V × V` pairs.
      set D := shortcutEpochsPMF oracle G 1 R T_ep
      let pairBad : V × V → Set (WeightedDigraph V × ParCost) := fun uv ↦
        {acc | (ofDigraph G).Reachable uv.1 uv.2 ∧
          ¬∃ p : Walk ((ofDigraph G).union acc.1) uv.1 uv.2,
            (p.hopLength : ℝ) ≤ epochHopBound n h lam' T_ep}
      have hpair_le : ∀ uv ∈ (Finset.univ : Finset (V × V)),
          (D.toOuterMeasure (pairBad uv)).toReal ≤ (T_ep : ℝ) * (1 / 2 : ℝ) ^ R := by
        intro uv _
        by_cases hr : (ofDigraph G).Reachable uv.1 uv.2
        · have heq : pairBad uv = {acc | ¬∃ p : Walk ((ofDigraph G).union acc.1) uv.1 uv.2,
              (p.hopLength : ℝ) ≤ epochHopBound n h lam' T_ep} := by
            ext acc; simp [pairBad, hr]
          rw [heq]
          exact shortcutEpochsPMF_pair_prob oracle G hn hlam hh ha hb hd_le hr T_ep
        · have hemp : pairBad uv = ∅ := by ext acc; simp [pairBad, hr]
          rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
          positivity
      have hunion := pmf_toOuterMeasure_exists_finset_le D (Finset.univ : Finset (V × V)) pairBad
        hpair_le
      have hcard_prod : ((Finset.univ : Finset (V × V)).card : ℝ) = (n : ℝ) ^ 2 := by
        simp [n, pow_two]
      rw [hcard_prod, ← mul_assoc] at hunion
      have hsub : (stepFn ⁻¹' {res | ¬IsShortcut G res.1.toDigraph h}) ∩ D.support ⊆
          {acc | ∃ uv ∈ (Finset.univ : Finset (V × V)), acc ∈ pairBad uv} ∩ D.support := by
        intro acc ⟨hfail, hacc⟩
        refine ⟨?_, hacc⟩
        by_contra hnone
        simp only [Set.mem_ofPred_eq, not_exists, not_and] at hnone
        obtain ⟨hu_acc, htc_acc, _, _, _, _, _, _⟩ := hdet acc hacc
        set GcurW := (ofDigraph G).union acc.1
        have hGcur_eq : ofDigraph GcurW.toDigraph = GcurW := ofDigraph_union_eq_of_unit G hu_acc
        have hGcur_unit : ∀ {x y : V} (he : GcurW.Adj x y), GcurW.edgeLen he = 1 := by
          intro x y he
          rcases edgeLen_union_eq_left_or_right he with ⟨hL, heq⟩ | ⟨hR, heq⟩
          · rw [heq]; exact edgeLen_ofDigraph G hL
          · rw [heq]; exact hu_acc hR
        have hreach_eq : ∀ u v : V, GcurW.Reachable u v → (ofDigraph G).Reachable u v := by
          intro u v hr
          have hrt := (reachable_iff_reflTransGen GcurW u v).mp hr
          clear hr
          rw [reachable_iff_reflTransGen]
          induction hrt with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hab ih =>
            rcases (adj_union_iff (ofDigraph G) acc.1 _ _).mp hab with hL | hR
            · exact ih.trans (Relation.ReflTransGen.single hL)
            · exact ih.trans (Relation.ReflTransGen.mono (fun a b h ↦ (adj_ofDigraph G a b).mpr h)
                _ _ (htc_acc _ _ hR))
        have hdiam : HasReachabilityDiameter GcurW.toDigraph (lam * h) := by
          rw [hasReachabilityDiameter_iff]
          intro u v hr_u
          rw [hGcur_eq] at hr_u ⊢
          have hrG : (ofDigraph G).Reachable u v := hreach_eq u v hr_u
          have hnotbad := hnone (u, v) (Finset.mem_univ _)
          simp only [pairBad, Set.mem_ofPred_eq, hrG, true_and, not_not] at hnotbad
          obtain ⟨p, hpl⟩ := hnotbad
          have hfin_le := epochHopBound_final_le (h := h) hn hlam hge2 hcube
          have hpl_nat : p.hopLength ≤ 2 * h + 1 := by
            have hleR : (p.hopLength : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
              linarith
            exact_mod_cast hleR
          have hpl_lh : p.hopLength ≤ lam * h := by nlinarith
          have hwt_eq : ∀ {x y : V} (q : Walk GcurW x y), q.weight = q.hopLength := by
            intro x y q
            induction q with
            | nil => rfl
            | cons hadj r ih =>
              simp only [Walk.weight_cons, Walk.hopLength_cons, hGcur_unit hadj]
              change 1 + r.weight = r.hopLength + 1; omega
          have hpwt : p.weight = p.hopLength := hwt_eq p
          exact le_trans (dist_le_walk_weight p) (Nat.cast_le.mpr (by omega))
        have hsc_fin : IsShortcut GcurW.toDigraph (oracle.run GcurW).toDigraph h := by
          have hex := oracle.is_shortcut GcurW.toDigraph hdiam
          rw [hGcur_eq] at hex
          obtain ⟨_, hraw⟩ := hex
          convert hraw
        have hstep_eq : stepFn acc =
            (acc.1.union (ofDigraph (oracle.run GcurW).toDigraph),
              ParCost.seq acc.2 (ParCost.oracleCall GcurW.edgeCount)) := by
          simp only [stepFn, GcurW, ite_eq_left hdiam]
        have hres_sc : IsShortcut G (stepFn acc).1.toDigraph h := by
          rw [hstep_eq]
          refine ⟨fun u v huv ↦ ?_, ?_⟩
          · rcases (adj_union_iff acc.1 _ u v).mp huv with hL | hR
            · exact htc_acc u v hL
            · have hrt : Relation.ReflTransGen GcurW.toDigraph.Adj u v :=
                hsc_fin.sub_tc u v ((adj_ofDigraph _ u v).mp hR)
              clear huv hR
              induction hrt with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hab ih =>
                rcases (adj_union_iff (ofDigraph G) acc.1 _ _).mp hab with hG | hA
                · exact ih.trans (Relation.ReflTransGen.single ((adj_ofDigraph G _ _).mp hG))
                · exact ih.trans (htc_acc _ _ hA)
          · have hsup : G ⊔ (acc.1.union (ofDigraph (oracle.run GcurW).toDigraph)).toDigraph =
                GcurW.toDigraph ⊔ (oracle.run GcurW).toDigraph := by
              ext x y
              change G.Adj x y ∨ (acc.1.union (ofDigraph (oracle.run GcurW).toDigraph)).Adj x y ↔
                GcurW.Adj x y ∨ (oracle.run GcurW).Adj x y
              simp only [GcurW, adj_union_iff, adj_ofDigraph]
              change G.Adj x y ∨ acc.1.Adj x y ∨ (oracle.run _).Adj x y ↔
                (G.Adj x y ∨ acc.1.Adj x y) ∨ (oracle.run _).Adj x y
              tauto
            rw [hasReachabilityDiameter_iff]
            intro u v hr
            have hdiam' := (hasReachabilityDiameter_iff.mp hsc_fin.diam_le) u v
            have heq_of : ofDigraph (G ⊔ (acc.1.union
                (ofDigraph (oracle.run GcurW).toDigraph)).toDigraph) =
                ofDigraph (GcurW.toDigraph ⊔ (oracle.run GcurW).toDigraph) := by
              apply WeightedDigraph.ext
              funext x y
              change (if (G ⊔ (acc.1.union (ofDigraph (oracle.run GcurW).toDigraph)).toDigraph).Adj
                  x y then some 1 else none) =
                (if (GcurW.toDigraph ⊔ (oracle.run GcurW).toDigraph).Adj x y then some 1 else none)
              simp only [hsup]
            rw [heq_of] at hr ⊢
            exact hdiam' hr
        exact hfail hres_sc
      rw [PMF.toOuterMeasure_map_apply]
      have hmono : D.toOuterMeasure (stepFn ⁻¹' {res | ¬IsShortcut G res.1.toDigraph h}) ≤
          D.toOuterMeasure {acc | ∃ uv ∈ (Finset.univ : Finset (V × V)), acc ∈ pairBad uv} := by
        calc D.toOuterMeasure (stepFn ⁻¹' {res | ¬IsShortcut G res.1.toDigraph h})
            = D.toOuterMeasure
                ((stepFn ⁻¹' {res | ¬IsShortcut G res.1.toDigraph h}) ∩ D.support) := by
              apply D.toOuterMeasure_apply_eq_of_inter_support_eq
              ext acc; simp
          _ ≤ D.toOuterMeasure
                ({acc | ∃ uv ∈ (Finset.univ : Finset (V × V)), acc ∈ pairBad uv} ∩ D.support) :=
              (D.toOuterMeasure).mono hsub
          _ = D.toOuterMeasure {acc | ∃ uv ∈ (Finset.univ : Finset (V × V)), acc ∈ pairBad uv} := by
              apply D.toOuterMeasure_apply_eq_of_inter_support_eq
              ext acc; simp
      exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmono)
        (le_trans hunion (repCount_pow_half_le c hn))
    · -- Deterministic support invariants on all of `support`.
      intro res hres
      rw [PMF.mem_support_map_iff] at hres
      rcases hres with ⟨acc, hacc, rfl⟩
      obtain ⟨hu_acc, htc_acc, hgen_acc, hsm_acc, hcal_acc, hmax_acc, hwk_acc, hdp_acc⟩ :=
        hdet acc hacc
      set GcurW := (ofDigraph G).union acc.1
      have hGcur_eq : ofDigraph GcurW.toDigraph = GcurW := ofDigraph_union_eq_of_unit G hu_acc
      have hacc_mG : (acc.1.edgeCount : ℝ) ≤ (GcurW.edgeCount : ℝ) := by
        exact_mod_cast edgeCount_le_union_right (ofDigraph G) acc.1
      have hmG_le : (GcurW.edgeCount : ℝ) ≤ (digraphEdgeCount G : ℝ) + (acc.1.edgeCount : ℝ) := by
        exact_mod_cast edgeCount_union_le (ofDigraph G) acc.1
      have hgen_acc1 : (GcurW.edgeCount : ℝ) ≤
          (1 + 9 * ((1 : ℕ) : ℝ) * (R : ℝ) * (1 + a) ^ T_DAG) ^ T_ep *
            ((digraphEdgeCount G : ℝ) + (T_ep : ℝ) * (T_DAG : ℝ) * b) := by
        simpa only [Nat.cast_one, mul_one] using hgen_acc
      have hsm_acc1 : a * (T_DAG : ℝ) ≤ 1 → (acc.1.edgeCount : ℝ) ≤
          ((1 + 3 * ((1 : ℕ) : ℝ) * (R : ℝ) * (T_DAG : ℝ) * a) ^ T_ep - 1) *
            (digraphEdgeCount G : ℝ) +
          (T_ep : ℝ) * (1 + 3 * ((1 : ℕ) : ℝ) * (R : ℝ) * (T_DAG : ℝ) * a) ^ T_ep *
            (((1 : ℕ) : ℝ) * (R : ℝ) * (8 * (n : ℝ) + 3 * (T_DAG : ℝ) * b)) := by
        intro haT; simpa only [Nat.cast_one, mul_one, one_mul] using hsm_acc haT
      by_cases hdiam : HasReachabilityDiameter GcurW.toDigraph (lam * h)
      · simp only [stepFn, GcurW, ite_eq_left hdiam]
        set E_fin := ofDigraph (oracle.run GcurW).toDigraph
        have hsc_fin : IsShortcut GcurW.toDigraph (oracle.run GcurW).toDigraph h := by
          have hex := oracle.is_shortcut GcurW.toDigraph hdiam
          rw [hGcur_eq] at hex
          obtain ⟨_, hraw⟩ := hex
          convert hraw
        have hfin_sz : (E_fin.edgeCount : ℝ) ≤ a * (GcurW.edgeCount : ℝ) + b := by
          have h1 := oracle.size_le GcurW.toDigraph hdiam
          have hdg : digraphEdgeCount GcurW.toDigraph = GcurW.edgeCount := by
            simp [digraphEdgeCount, hGcur_eq]
          have hed : E_fin.edgeCount = (oracle.run GcurW).edgeCount := by
            simp only [edgeCount, edgeSet, E_fin]
            congr 1
            exact Finset.filter_congr fun e _ ↦ adj_ofDigraph _ e.1 e.2
          rw [hGcur_eq, hdg] at h1
          rwa [hed]
        have hacc_le_fin : acc.1.edgeCount ≤ (acc.1.union E_fin).edgeCount :=
          edgeCount_le_union_left _ _
        have hfin_le : ((acc.1.union E_fin).edgeCount : ℝ) ≤
            (acc.1.edgeCount : ℝ) + a * (GcurW.edgeCount : ℝ) + b := by
          have h1 : ((acc.1.union E_fin).edgeCount : ℝ) ≤
              (acc.1.edgeCount : ℝ) + (E_fin.edgeCount : ℝ) := by
            exact_mod_cast edgeCount_union_le acc.1 E_fin
          linarith
        obtain ⟨hgen_fin, hsm_fin⟩ := finalEpochSizeBounds (n := n) (m := digraphEdgeCount G)
          (acc_e := acc.1.edgeCount) (mG := GcurW.edgeCount)
          (fin_e := (acc.1.union E_fin).edgeCount)
          (J := 1) (R := R) (T_DAG := T_DAG) (T_ep := T_ep)
          le_rfl hR1 hTDAG1 hTep1 ha hb hacc_mG hmG_le hfin_le hgen_acc1 hsm_acc1
        simp only [one_mul, Nat.cast_one, mul_one] at hgen_fin hsm_fin
        refine ⟨?_, ?_, hgen_fin, hsm_fin, ?_, ?_, ?_, ?_⟩
        · intro u v he
          rcases edgeLen_union_eq_left_or_right he with ⟨hL, heq⟩ | ⟨hR, heq⟩
          · rw [heq]; exact hu_acc hL
          · rw [heq]; exact edgeLen_ofDigraph _ hR
        · intro u v huv
          rcases (adj_union_iff acc.1 E_fin u v).mp huv with hL | hR
          · exact htc_acc u v hL
          · have hrt : Relation.ReflTransGen GcurW.toDigraph.Adj u v :=
              hsc_fin.sub_tc u v ((adj_ofDigraph _ u v).mp hR)
            clear huv hR
            induction hrt with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hab ih =>
              rcases (adj_union_iff (ofDigraph G) acc.1 _ _).mp hab with hG | hA
              · exact ih.trans (Relation.ReflTransGen.single ((adj_ofDigraph G _ _).mp hG))
              · exact ih.trans (htc_acc _ _ hA)
        · simp only [ParCost.seq, ParCost.oracleCall]
          exact Nat.add_le_add_right hcal_acc 1
        · simp only [ParCost.seq, ParCost.oracleCall]
          have hGacc : GcurW.edgeCount ≤ digraphEdgeCount G + acc.1.edgeCount :=
            edgeCount_union_le (ofDigraph G) acc.1
          change max acc.2.maxOracleEdges GcurW.edgeCount ≤
            2 * (acc.1.union E_fin).edgeCount + digraphEdgeCount G + 2 * n
          omega
        · simp only [ParCost.seq, ParCost.oracleCall, add_zero]
          change acc.2.addWork ≤ T_ep * (R * ((lddLevels n + 1) *
            (4 * lddSampleCount n 1 * ((acc.1.union E_fin).edgeCount + digraphEdgeCount G + n))))
          exact le_trans hwk_acc (Nat.mul_le_mul_left T_ep (Nat.mul_le_mul_left R
            (Nat.mul_le_mul_left (lddLevels n + 1)
              (Nat.mul_le_mul_left (4 * lddSampleCount n 1) (by omega)))))
        · simp only [ParCost.seq, ParCost.oracleCall, add_zero]
          exact hdp_acc
      · simp only [stepFn, GcurW, ite_eq_right hdiam]
        have hfin_le : (acc.1.edgeCount : ℝ) ≤
            (acc.1.edgeCount : ℝ) + a * (GcurW.edgeCount : ℝ) + b := by
          have : 0 ≤ a * (GcurW.edgeCount : ℝ) + b := by positivity
          linarith
        obtain ⟨hgen_fin, hsm_fin⟩ := finalEpochSizeBounds (n := n) (m := digraphEdgeCount G)
          (acc_e := acc.1.edgeCount) (mG := GcurW.edgeCount) (fin_e := acc.1.edgeCount)
          (J := 1) (R := R) (T_DAG := T_DAG) (T_ep := T_ep)
          le_rfl hR1 hTDAG1 hTep1 ha hb hacc_mG hmG_le hfin_le hgen_acc1 hsm_acc1
        simp only [one_mul, Nat.cast_one, mul_one] at hgen_fin hsm_fin
        exact ⟨hu_acc, htc_acc, hgen_fin, hsm_fin, Nat.le_succ_of_le hcal_acc, hmax_acc, hwk_acc,
          hdp_acc⟩

/-- **Theorem 1.1 (`thm:overview`, `main.tex:303-305`)**:
if an oracle `oracle : ShortcutOracle V lam h 0 B` computes an `h`-shortcut of size at most `B`
for any directed graph of reachability diameter `≤ λ h` (with `λ ≥ shortcutLambdaConst (log n)³`),
then `shortcutReductionPMF oracle G c` makes at most `T_ep * R * T_DAG + 1` (`= Õ(1)`) sequential
calls to `oracle` with `Õ(m + B + n)` additional work and `Õ(λ h)` additional depth, and returns
an `h`-shortcut of size `≤ 50 * (R * T_DAG * T_ep) * (B + n)` (`= Õ(B + n)`) for any directed
graph `G` with probability at least `1 - 1 / n^c`. -/
theorem overview_shortcut_reduction [Fintype V] [DecidableEq V] [Nonempty V]
    {lam h : ℕ} {B : ℝ} (oracle : ShortcutOracle V lam h 0 B)
    (G : Digraph V) [DecidableRel G.Adj] (c : ℕ)
    (hn : 9 ≤ Fintype.card V) (hlam : 9 ≤ lam) (hh : 9 ≤ h) (hB : 0 ≤ B)
    (hcond : shortcutLambdaConst * (Real.log (Fintype.card V : ℝ)) ^ 3 ≤ (lam : ℝ)) :
    let n := Fintype.card V
    let T_DAG := dagIters (groupFactor lam h) n
    let T_ep := epochCount n (lamPrimeUnweighted n 1 lam)
    let R := repCount n T_ep c
    let μ := shortcutReductionPMF oracle G c
    (T_DAG : ℝ) ≤ 4 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) ∧
    (T_ep : ℝ) ≤ 5 * max 1 (Real.log (n : ℝ) / Real.log (lam : ℝ)) ∧
    (μ.toOuterMeasure {res | ¬IsShortcut G res.1.toDigraph h}).toReal ≤ 1 / (n : ℝ) ^ c ∧
    (∀ res ∈ μ.support,
      (res.1.edgeCount : ℝ) ≤ 50 * ((R * T_DAG * T_ep : ℕ) : ℝ) * (B + (n : ℝ)) ∧
      res.2.seqOracleCalls ≤ T_ep * (R * T_DAG) + 1 ∧
      res.2.maxOracleEdges ≤ 2 * res.1.edgeCount + digraphEdgeCount G + 2 * n ∧
      res.2.addWork ≤ T_ep * (R * ((lddLevels n + 1) *
        (4 * lddSampleCount n 1 * (res.1.edgeCount + digraphEdgeCount G + n)))) ∧
      res.2.addDepth ≤ T_ep * ((lddLevels n + 1) * (lam * h / 2 + 1))) := by
  intro n T_DAG T_ep R μ
  obtain ⟨hTD, hTe, hprob, hdet⟩ :=
    shortcutReduction_spec oracle G c hn hlam hh le_rfl hB hcond
  refine ⟨hTD, hTe, hprob, fun res hres ↦ ?_⟩
  obtain ⟨_, _, _, hsm, hcal, hmax, hwk, hdp⟩ := hdet res hres
  have hsz : (res.1.edgeCount : ℝ) ≤ 50 * ((R * T_DAG * T_ep : ℕ) : ℝ) * (B + (n : ℝ)) := by
    simpa only [zero_mul, zero_add] using hsm (by simp)
  exact ⟨hsz, hcal, hmax, hwk, hdp⟩

end WeightedDigraph

end Papers.arxiv_2508_20302
