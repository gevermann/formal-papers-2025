module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20338.FPTWordRAMPhase1
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameterised FPT Dynamic Programming on the Word-RAM (Theorem 3 & Proposition 2)

Certifies the uniform flat Word-RAM program `fptTemporalProg` realizing both **Algorithm 1 /
Theorem 3** (`thm:fpt`, `main.tex:489–535`) and **Algorithm 2 / Proposition 2**
(`prop:getting_the_colouring_from_b`, `main.tex:540–574`) of *Maintaining Bipartite Colourings on
Temporal Graphs on a Budget* (`arXiv:2511.20338`).

On any always-bipartite temporal graph `𝒢 : TemporalGraph (Fin n) T` (`1 ≤ n`, `1 ≤ T`) where every
snapshot has at most `k` connected components, encoded in CSR form as `encodeTemporalCSR 𝒢 k`,
`fptTemporalProg` runs in `O(T · |E(G_↓)| · 2^k + n · T · 2^(2k))` Word-RAM instructions, halts
with the exact minimum temporal recolouring cost `𝒢.minCost Bool`, and materializes a proper
minimum-cost temporal sequence `2`-colouring at `tmpOptOutBase n T (totalArcs 𝒢) (2 ^ k)`.

## Main definitions

* `Papers.arxiv_2511_20338.OptimalTemporalColoringAt`

## Main results

* `Papers.arxiv_2511_20338.theorem_3_fpt_wordRAM`
* `Papers.arxiv_2511_20338.proposition_2_reconstruct_wordRAM`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.OddCycleTransversal
  (copyRange copyRange_spec)

attribute [local client_simps] StateTransitionSpec.clientState runClient_read runClient_write
  runClient_allocDirty runClient_ite StateTransitionSpec.clientState_map
  memoryCost_bind' memoryCost_pure memoryCost_ite

/-- Memory predicate stating that `optOutBase` stores a `0`/`1`-encoded proper temporal sequence
`2`-colouring `Ψ` of `𝒢 : TemporalGraph (Fin n) T` attaining the exact minimum recolouring cost
`𝒢.minCost Bool`. -/
@[expose] def OptimalTemporalColoringAt {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    (optOutBase : ℕ) (s : Memory.State) : Prop :=
  (∀ (t : Fin T) (v : Fin n), s.mem (optOutBase + t.1 * n + v.1) ≤ 1) ∧
  ∃ Ψ : TemporalColoring 𝒢 Bool,
    (∀ (t : Fin T) (v : Fin n), Ψ.color t v = (s.mem (optOutBase + t.1 * n + v.1) == 1)) ∧
    Ψ.cost = 𝒢.minCost Bool ∧ Ψ.IsMinCost

/-! ### Phase 3 Backtracking Specification & Cost -/

private theorem backtrack_spec_and_cost {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj]
    [∀ t, Fintype (𝒢.snapshot t).ConnectedComponent]
    (hT : 1 ≤ T) (hBip : 𝒢.IsAlwaysBipartite) {k : ℕ}
    (hcomp : ∀ t : Fin T, Fintype.card (𝒢.snapshot t).ConnectedComponent ≤ k)
    {s2 : Memory.State} (hph1 : Phase1Result 𝒢 hBip k s2)
    {mBest : ℕ}
    (hmBest_lt : mBest < 2 ^ Fintype.card (𝒢.snapshot ⟨T - 1, by omega⟩).ConnectedComponent)
    (hmBest_opt : s2.mem (tmpDpBBase n T (totalArcs 𝒢) (2 ^ k) + (T - 1) * 2 ^ k + mBest) =
      𝒢.minCost Bool) :
    let M := totalArcs 𝒢
    let S := 2 ^ k
    let Sn := S * n
    let allColsBase := tmpAllColsBase n T M
    let dpPredBase := tmpDpPredBase n T M S
    let optOutBase := tmpOptOutBase n T M S
    let btProg := iterate backtrackStep ((n, S), Sn) T
      (((T - 1, allColsBase + (T - 1) * Sn),
        (dpPredBase + (T - 1) * S, optOutBase + (T - 1) * n)), mBest)
    OptimalTemporalColoringAt 𝒢 optOutBase ((Memory.spec 0).clientState s2 btProg) ∧
    memoryCost btProg s2 ≤ T * (2 * n + 1) := by
  let M := totalArcs 𝒢
  let S := 2 ^ k
  let Sn := S * n
  let TS := T * S
  let TSn := TS * n
  let allColsBase := tmpAllColsBase n T M
  let dpBBase := tmpDpBBase n T M S
  let dpPredBase := tmpDpPredBase n T M S
  let optOutBase := tmpOptOutBase n T M S
  let cCount (t : Fin T) : ℕ := 2 ^ Fintype.card (𝒢.snapshot t).ConnectedComponent
  have hcCount_le : ∀ t : Fin T, cCount t ≤ S := fun t =>
    Nat.pow_le_pow_right (by decide) (hcomp t)
  have hdpB_eq : dpBBase = allColsBase + TSn := rfl
  have hdpPred_eq : dpPredBase = dpBBase + TS := rfl
  have hopt_eq : optOutBase = dpPredBase + TS := tmpOptOutBase_eq_dpPredBase_add n T M S
  let btInit := (((T - 1, allColsBase + (T - 1) * Sn),
    (dpPredBase + (T - 1) * S, optOutBase + (T - 1) * n)), mBest)
  let BtInv : ℕ → (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.State → Prop := fun rem st u =>
    rem ≤ T ∧
    (∀ a < optOutBase, u.mem a = s2.mem a) ∧
    (∀ (_ : 0 < rem) (_ : rem ≤ T),
      st.1.1.1 = rem - 1 ∧
      st.1.1.2 = allColsBase + (rem - 1) * Sn ∧
      st.1.2.1 = dpPredBase + (rem - 1) * S ∧
      st.1.2.2 = optOutBase + (rem - 1) * n ∧
      st.2 < cCount ⟨rem - 1, by omega⟩ ∧
      (rem = T → st.2 = mBest) ∧
      (∀ (_ : rem < T),
        ∃ mNext < cCount ⟨rem, by omega⟩,
          (∀ v : Fin n, u.mem (optOutBase + rem * n + v.1) =
            s2.mem (allColsBase + rem * Sn + mNext * n + v.1)) ∧
          s2.mem (dpBBase + (rem - 1) * S + st.2) +
            hammingDist
              (fun v : Fin n => s2.mem (allColsBase + (rem - 1) * Sn + st.2 * n + v.1) == 1)
              (fun v : Fin n => u.mem (optOutBase + rem * n + v.1) == 1) =
            s2.mem (dpBBase + rem * S + mNext))) ∧
    ∀ (i : ℕ) (hi : i < T), rem ≤ i →
      ∃ mi < cCount ⟨i, hi⟩,
        (∀ v : Fin n, u.mem (optOutBase + i * n + v.1) =
          s2.mem (allColsBase + i * Sn + mi * n + v.1)) ∧
        (i = T - 1 → mi = mBest) ∧
        (∀ (_ : i + 1 < T),
          ∃ mNext < cCount ⟨i + 1, by omega⟩,
            (∀ v : Fin n, u.mem (optOutBase + (i + 1) * n + v.1) =
              s2.mem (allColsBase + (i + 1) * Sn + mNext * n + v.1)) ∧
            s2.mem (dpBBase + i * S + mi) +
              hammingDist
                (fun v : Fin n => u.mem (optOutBase + i * n + v.1) == 1)
                (fun v : Fin n => u.mem (optOutBase + (i + 1) * n + v.1) == 1) =
              s2.mem (dpBBase + (i + 1) * S + mNext))
  have hbt_loop := iterate_invariant_of backtrackStep ((n, S), Sn) BtInv
    (fun rem st u ⟨hrem_le, hbelow_u, hcur_u, hdone_u⟩ => by
      rcases st with ⟨⟨⟨tCur, curColsBase⟩, ⟨curPredBase, curOutBase⟩⟩, mCur⟩
      obtain ⟨ht_eq, hcc_eq, hcpr_eq, hout_eq, hm_lt, hm_last, hm_link⟩ :=
        hcur_u (Nat.succ_pos rem) hrem_le
      dsimp only at ht_eq hcc_eq hcpr_eq hout_eq hm_lt hm_last hm_link
      have hm_lt_S : mCur < S := Nat.lt_of_lt_of_le hm_lt (hcCount_le _)
      have hrem_Sn : (rem + 1) * Sn ≤ TSn := by
        have h1 : (rem + 1) * (S * n) ≤ T * (S * n) := Nat.mul_le_mul_right _ (by omega)
        calc (rem + 1) * Sn = (rem + 1) * (S * n) := rfl
          _ ≤ T * (S * n) := h1
          _ = TSn := by dsimp only [TSn, TS]; ring
      have hrem_step : rem * Sn + Sn = (rem + 1) * Sn := by ring
      have hmn_le : mCur * n + n ≤ Sn := by
        have h1 : (mCur + 1) * n ≤ S * n := Nat.mul_le_mul_right n (by omega)
        have h2 : (mCur + 1) * n = mCur * n + n := by ring
        dsimp only [Sn]; omega
      have hdisj : curColsBase + mCur * n + n ≤ curOutBase := by
        rw [hcc_eq, hout_eq, hopt_eq, hdpPred_eq, hdpB_eq]
        simp only [Nat.add_sub_cancel]; omega
      set u1 := (Memory.spec 0).clientState u (copyRange ((curColsBase + mCur * n, curOutBase), n))
      have hu1_copy : ∀ v : Fin n,
          u1.mem (curOutBase + v.1) = u.mem (curColsBase + mCur * n + v.1) :=
        fun v => (copyRange_spec hdisj u).1 v.1 v.isLt
      have hu1_pres : ∀ a, a < curOutBase ∨ curOutBase + n ≤ a → u1.mem a = u.mem a :=
        fun a ha => (copyRange_spec hdisj u).2 a ha
      have hu1_below : ∀ a < optOutBase, u1.mem a = s2.mem a := fun a ha =>
        (hu1_pres a (Or.inl (by rw [hout_eq]; omega))).trans (hbelow_u a ha)
      have hu1_row : ∀ v : Fin n,
          u1.mem (optOutBase + rem * n + v.1) =
            s2.mem (allColsBase + rem * Sn + mCur * n + v.1) := by
        intro v
        have h1 : curOutBase = optOutBase + rem * n := by
          rw [hout_eq, Nat.add_sub_cancel]
        have h2 : curColsBase = allColsBase + rem * Sn := by
          rw [hcc_eq, Nat.add_sub_cancel]
        rw [← h1, hu1_copy v, h2]
        refine hbelow_u _ ?_
        rw [hopt_eq, hdpPred_eq, hdpB_eq]; omega
      have hdone_next : ∀ (i : ℕ) (hi : i < T), rem ≤ i →
          ∃ mi < cCount ⟨i, hi⟩,
            (∀ v : Fin n, u1.mem (optOutBase + i * n + v.1) =
              s2.mem (allColsBase + i * Sn + mi * n + v.1)) ∧
            (i = T - 1 → mi = mBest) ∧
            (∀ (_ : i + 1 < T),
              ∃ mNext < cCount ⟨i + 1, by omega⟩,
                (∀ v : Fin n, u1.mem (optOutBase + (i + 1) * n + v.1) =
                  s2.mem (allColsBase + (i + 1) * Sn + mNext * n + v.1)) ∧
                s2.mem (dpBBase + i * S + mi) +
                  hammingDist
                    (fun v : Fin n => u1.mem (optOutBase + i * n + v.1) == 1)
                    (fun v : Fin n => u1.mem (optOutBase + (i + 1) * n + v.1) == 1) =
                  s2.mem (dpBBase + (i + 1) * S + mNext)) := by
        intro i hi hri
        by_cases heq : i = rem
        · subst i
          refine ⟨mCur, by simpa using hm_lt, hu1_row, fun h => hm_last (by omega), fun hlt => ?_⟩
          obtain ⟨mNext, hmNext_lt, hmNext_row, hmNext_eq⟩ := hm_link hlt
          have hmem_next : ∀ v : Fin n,
              u1.mem (optOutBase + (rem + 1) * n + v.1) =
                u.mem (optOutBase + (rem + 1) * n + v.1) := by
            intro v
            refine hu1_pres _ (Or.inr ?_)
            have h1 : (rem + 1) * n = rem * n + n := by ring
            rw [hout_eq, Nat.add_sub_cancel]; omega
          refine ⟨mNext, hmNext_lt, fun v => (hmem_next v).trans (hmNext_row v), ?_⟩
          have hf1 : (fun v : Fin n => u1.mem (optOutBase + rem * n + v.1) == 1) =
              (fun v : Fin n => s2.mem (allColsBase + rem * Sn + mCur * n + v.1) == 1) := by
            funext v; rw [hu1_row v]
          have hf2 : (fun v : Fin n => u1.mem (optOutBase + (rem + 1) * n + v.1) == 1) =
              (fun v : Fin n => u.mem (optOutBase + (rem + 1) * n + v.1) == 1) := by
            funext v; rw [hmem_next v]
          rw [hf1, hf2]
          simpa only [Nat.add_sub_cancel] using hmNext_eq
        · obtain ⟨mi, hmi_lt, hmi_row, hmi_last, hmi_next⟩ := hdone_u i hi (by omega)
          have hmem_i : ∀ v : Fin n,
              u1.mem (optOutBase + i * n + v.1) = u.mem (optOutBase + i * n + v.1) := by
            intro v
            refine hu1_pres _ (Or.inr ?_)
            have h1 : (rem + 1) * n ≤ i * n := Nat.mul_le_mul_right n (by omega)
            have h2 : (rem + 1) * n = rem * n + n := by ring
            rw [hout_eq, Nat.add_sub_cancel]; omega
          refine ⟨mi, hmi_lt, fun v => (hmem_i v).trans (hmi_row v), hmi_last, fun hlt => ?_⟩
          obtain ⟨mNext, hmNext_lt, hmNext_row, hmNext_eq⟩ := hmi_next hlt
          have hmem_i1 : ∀ v : Fin n,
              u1.mem (optOutBase + (i + 1) * n + v.1) = u.mem (optOutBase + (i + 1) * n + v.1) := by
            intro v
            refine hu1_pres _ (Or.inr ?_)
            have h1 : (rem + 1) * n ≤ (i + 1) * n := Nat.mul_le_mul_right n (by omega)
            have h2 : (rem + 1) * n = rem * n + n := by ring
            rw [hout_eq, Nat.add_sub_cancel]; omega
          refine ⟨mNext, hmNext_lt, fun v => (hmem_i1 v).trans (hmNext_row v), ?_⟩
          have hf1 : (fun v : Fin n => u1.mem (optOutBase + i * n + v.1) == 1) =
              (fun v : Fin n => u.mem (optOutBase + i * n + v.1) == 1) := by
            funext v; rw [hmem_i v]
          have hf2 : (fun v : Fin n => u1.mem (optOutBase + (i + 1) * n + v.1) == 1) =
              (fun v : Fin n => u.mem (optOutBase + (i + 1) * n + v.1) == 1) := by
            funext v; rw [hmem_i1 v]
          rw [hf1, hf2]; exact hmNext_eq
      by_cases ht0 : 0 < tCur
      · obtain ⟨hbt_res, hbt_st⟩ := backtrackStep_eval_pos (S := S) (Sn := Sn) hm_lt_S ht0 u
        rw [hbt_res, hbt_st]
        have hrem_pos : 0 < rem := by omega
        have hpr_addr : curPredBase + mCur < optOutBase := by
          have h1 : (rem + 1) * S ≤ TS := Nat.mul_le_mul_right S (by omega)
          have h2 : (rem + 1) * S = rem * S + S := by ring
          rw [hcpr_eq, hopt_eq, Nat.add_sub_cancel]; omega
        have hpr_eq : u1.mem (curPredBase + mCur) = s2.mem (dpPredBase + rem * S + mCur) := by
          rw [hu1_below _ hpr_addr, hcpr_eq, Nat.add_sub_cancel]
        obtain ⟨hpm_lt, hpm_eq⟩ := (hph1 rem (by omega)).2.2 hrem_pos mCur (by simpa using hm_lt)
        have hrem_pred_Sn : (rem - 1) * Sn + Sn = rem * Sn := by
          have h1 : rem - 1 + 1 = rem := by omega
          calc (rem - 1) * Sn + Sn = (rem - 1 + 1) * Sn := by ring
            _ = rem * Sn := by rw [h1]
        have hrem_pred_S : (rem - 1) * S + S = rem * S := by
          have h1 : rem - 1 + 1 = rem := by omega
          calc (rem - 1) * S + S = (rem - 1 + 1) * S := by ring
            _ = rem * S := by rw [h1]
        have hrem_pred_n : (rem - 1) * n + n = rem * n := by
          have h1 : rem - 1 + 1 = rem := by omega
          calc (rem - 1) * n + n = (rem - 1 + 1) * n := by ring
            _ = rem * n := by rw [h1]
        dsimp only [BtInv]
        refine ⟨by omega, hu1_below,
          fun _ _ => ⟨by omega,
            by rw [hcc_eq, Nat.add_sub_cancel]; omega,
            by rw [hcpr_eq, Nat.add_sub_cancel]; omega,
            by rw [hout_eq, Nat.add_sub_cancel]; omega,
            by rw [hpr_eq]; exact hpm_lt,
            fun h => by omega, fun _ => ?_⟩,
          hdone_next⟩
        rw [hpr_eq]
        refine ⟨mCur, by simpa using hm_lt, hu1_row, ?_⟩
        have hf : (fun v : Fin n => u1.mem (optOutBase + rem * n + v.1) == 1) =
            (fun v : Fin n => s2.mem (allColsBase + rem * Sn + mCur * n + v.1) == 1) := by
          funext v; rw [hu1_row v]
        rw [hf]; exact hpm_eq
      · obtain ⟨hbt_res, hbt_st⟩ := backtrackStep_eval_zero (S := S) (Sn := Sn) hm_lt_S ht0 u
        rw [hbt_res, hbt_st]
        dsimp only [BtInv]
        exact ⟨by omega, hu1_below, fun h _ => by omega, hdone_next⟩)
    (n := T) (a := btInit) (s := s2)
    ⟨le_rfl, fun _ _ => rfl,
      fun _ _ => ⟨rfl, rfl, rfl, rfl, hmBest_lt, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _)⟩,
      fun i hi hle => by omega⟩
  have hbt_cost :
      memoryCost (iterate backtrackStep ((n, S), Sn) T btInit) s2 ≤ T * (2 * n + 1) := by
    have h1 := memoryCost_iterate_le_of backtrackStep (2 * n + 1) ((n, S), Sn)
      (fun st u =>
        (backtrackStep_basic n S Sn st.1.1.1 st.1.1.2 st.1.2.1 st.1.2.2 st.2 u).2.2.2.2.2)
      T btInit s2
    have h2 : (2 * n + 1) * T = T * (2 * n + 1) := by ring
    omega
  set s3 := (Memory.spec 0).clientState s2 (iterate backtrackStep ((n, S), Sn) T btInit)
  have hbt_done := hbt_loop.2.2.2
  have h01 : ∀ (t : Fin T) (v : Fin n), s3.mem (optOutBase + t.1 * n + v.1) ≤ 1 := by
    intro t v
    obtain ⟨mt, hmt_lt, hmt_row, _, _⟩ := hbt_done t.1 t.isLt (Nat.zero_le _)
    rw [hmt_row v]
    exact (hph1 t.1 t.isLt).1.1 mt hmt_lt v
  let cSeq : Fin T → Fin n → Bool := fun t v => s3.mem (optOutBase + t.1 * n + v.1) == 1
  have hprop : ∀ t : Fin T, cSeq t ∈ properColoringsFinset (𝒢.snapshot t) := by
    intro t
    obtain ⟨mt, hmt_lt, hmt_row, _, _⟩ := hbt_done t.1 t.isLt (Nat.zero_le _)
    have hfn : cSeq t = fun v : Fin n => s2.mem (allColsBase + t.1 * Sn + mt * n + v.1) == 1 := by
      funext v; simp [cSeq, hmt_row v]
    rw [hfn]
    exact (hph1 t.1 t.isLt).1.2.1 mt hmt_lt
  let Ψ : TemporalColoring 𝒢 Bool :=
    ⟨fun t => SimpleGraph.Coloring.mk (cSeq t) fun {u v} huv =>
      (mem_properColoringsFinset_iff.mp (hprop t)) u v huv⟩
  have hpref_eq : ∀ (i : ℕ) (hi : i < T),
      ∃ mi < cCount ⟨i, hi⟩,
        (∀ v : Fin n, s3.mem (optOutBase + i * n + v.1) =
          s2.mem (allColsBase + i * Sn + mi * n + v.1)) ∧
        (i = T - 1 → mi = mBest) ∧
        prefixSeqCost cSeq i hi = s2.mem (dpBBase + i * S + mi) := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨m0, hm0_lt, hm0_row, hm0_last, _⟩ := hbt_done 0 hi (Nat.zero_le _)
      refine ⟨m0, hm0_lt, hm0_row, hm0_last, ?_⟩
      rw [prefixSeqCost_zero, (hph1 0 hi).2.1 m0 hm0_lt, dpTable_zero]
    | succ i ih =>
      obtain ⟨mi, hmi_lt, hmi_row, _, hmi_pref⟩ := ih (by omega)
      obtain ⟨mi', hmi'_lt, hmi'_row, _, hmi'_next⟩ := hbt_done i (by omega) (Nat.zero_le _)
      have hmi_eq : mi = mi' :=
        (hph1 i (by omega)).1.2.2.1 mi hmi_lt mi' hmi'_lt
          (funext fun v => by rw [← hmi_row v, hmi'_row v])
      subst hmi_eq
      obtain ⟨mNext, hmNext_lt, hmNext_row, hmNext_eq⟩ := hmi'_next hi
      obtain ⟨mNext', hmNext'_lt, hmNext'_row, hmNext'_last, _⟩ :=
        hbt_done (i + 1) hi (Nat.zero_le _)
      have hmn_eq : mNext = mNext' :=
        (hph1 (i + 1) hi).1.2.2.1 mNext hmNext_lt mNext' hmNext'_lt
          (funext fun v => by rw [← hmNext_row v, hmNext'_row v])
      subst hmn_eq
      refine ⟨mNext, hmNext_lt, hmNext_row, hmNext'_last, ?_⟩
      rw [prefixSeqCost_succ, hmi_pref]
      exact hmNext_eq
  obtain ⟨mL, _, _, hmL_last, hcost_last⟩ := hpref_eq (T - 1) (by omega)
  have hΨ_cost : Ψ.cost = 𝒢.minCost Bool := by
    rw [TemporalColoring.cost_eq_seqCost, ← prefixSeqCost_last _ hT]
    change prefixSeqCost cSeq (T - 1) (by omega) = 𝒢.minCost Bool
    rw [hcost_last, hmL_last rfl, hmBest_opt]
  exact ⟨⟨h01, Ψ, fun _ _ => rfl, hΨ_cost,
    TemporalColoring.isMinCost_iff.mpr fun Ψ' => by
      rw [hΨ_cost]; exact 𝒢.minCost_le Ψ'⟩, hbt_cost⟩

/-! ### Combined Certification of Theorem 3 and Proposition 2 -/

private theorem fptTemporalProg_combined_wordRAM :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
        [∀ t, DecidableRel (𝒢.snapshot t).Adj] [DecidableRel 𝒢.underlyingGraph.Adj]
        [∀ t, Fintype (𝒢.snapshot t).ConnectedComponent]
        (k w : ℕ),
        1 ≤ n → 1 ≤ T →
        𝒢.IsAlwaysBipartite →
        (∀ t : Fin T, Fintype.card (𝒢.snapshot t).ConnectedComponent ≤ k) →
        Fits w (temporalWorkspace n T k (totalArcs 𝒢) + k) →
        ∃ (y : Data r) (steps res : ℕ),
          Runs w prog (State.init (encodeTemporalCSR 𝒢 k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k +
            n * T * 2 ^ (2 * k)) ∧
          res = 𝒢.minCost Bool ∧
          OptimalTemporalColoringAt 𝒢 (tmpOptOutBase n T (totalArcs 𝒢) (2 ^ k)) ⟨y.mem, 0⟩ := by
  obtain ⟨r, C₀, pc, prog, _, _, hprog⟩ :=
    fptTemporalProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨r, 40 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n T 𝒢 _ _ _ k w hn hT hBip hcomp hw
  let M := totalArcs 𝒢
  let S := 2 ^ k
  let Sn := S * n
  let TS := T * S
  let TSn := TS * n
  let Tn := T * n
  let arcBase := 5 + T * (n + 1)
  let workBase := arcBase + M
  let allColsBase := workBase + 4 * n + T
  let dpBBase := allColsBase + TSn
  let dpPredBase := dpBBase + TS
  let optOutBase := dpPredBase + TS
  set words := encodeTemporalCSR 𝒢 k
  set s₀ := Memory.State.init words
  have hS_pos : 1 ≤ S := Nat.one_le_pow k 2 (by decide)
  have hlen : words.length = 4 + T * (n + 1) + M := length_encodeTemporalCSR 𝒢 k
  have hs0_1 : s₀.mem 1 = n := rfl
  have hs0_2 : s₀.mem 2 = T := rfl
  have hs0_3 : s₀.mem 3 = k := rfl
  have hs0_4 : s₀.mem 4 = M := rfl
  have hfr0 : s₀.frontier = workBase := by
    change words.length + 1 = workBase; rw [hlen]; dsimp only [workBase, arcBase]; omega
  have hws_eq : optOutBase + Tn = temporalWorkspace n T k M := by
    rw [temporalWorkspace_eq_workBase_add]
    dsimp only [optOutBase, dpPredBase, dpBBase, allColsBase, workBase, arcBase, TSn, TS, Tn, S]
    ring
  have hlen_fit : Fits w (words.length + 1) := by
    rw [hlen]; exact hw.of_le (by rw [← hws_eq]; dsimp only [optOutBase, dpPredBase, dpBBase,
      allColsBase, workBase, arcBase]; omega)
  have hin_fit : InputFits w words := inputFits_encodeTemporalCSR 𝒢 hT hw
  have hsafe : Fits w (temporalWorkspace (s₀.mem 1) (s₀.mem 2) (s₀.mem 3) (s₀.mem 4) +
      s₀.mem 3) := by
    simpa only [hs0_1, hs0_2, hs0_3, hs0_4] using hw
  have hwf0 : Memory.WellFormed w s₀ := Memory.wellFormed_init hin_fit hlen_fit
  have hv : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (fptTemporalProg ())) :=
    validHistory_fptTemporalProg (by rw [hs0_2]; exact hT)
      (by rw [hs0_1, hs0_2, hs0_4, hfr0]) hwf0 hsafe
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () words (fun j => Fin.elim0 j) (Nat.zero_le _) hlen_fit hin_fit hsafe hv
  rw [clientResult_width w (fptTemporalProg ())] at hhalt
  rw [clientState_width w (fptTemporalProg ())] at hmem
  let ph1Ctx := ((((n, k), (M, S)), (Sn, Tn)),
    ((arcBase, (workBase, workBase + n)),
      ((workBase + 2 * n, workBase + 3 * n), workBase + 4 * n)))
  let ph1Init := (((0, 5), ((allColsBase, dpBBase), dpPredBase)), ((allColsBase, dpBBase), 0))
  set s1 := (Memory.spec 0).clientState s₀ (Memory.allocDirty (4 * n + T + TSn + 2 * TS + Tn))
  obtain ⟨hlast_cnt, hph1_res, hph1_cost⟩ :=
    phase1_spec_and_cost 𝒢 hT hBip hcomp (s1 := s1) (fun _ _ => rfl)
  rw [tmpCompBase_eq_workBase, tmpColBase_eq_workBase_add, tmpQueueBase_eq_workBase_add,
    tmpBitsBase_eq_workBase_add, tmpNumColsBase_eq_workBase_add, tmpAllColsBase_eq_workBase_add,
    tmpDpBBase_eq_workBase_add, tmpDpPredBase_eq_workBase_add, tmpWorkBase_eq_add]
    at hlast_cnt hph1_cost
  set ph1Res := (Memory.spec 0).clientResult s1 (iterate phase1Step ph1Ctx T ph1Init)
  set s2 := (Memory.spec 0).clientState s1 (iterate phase1Step ph1Ctx T ph1Init)
  have hph1_res' : Phase1Result 𝒢 hBip k s2 := hph1_res
  let lastTf : Fin T := ⟨T - 1, by omega⟩
  have hlc_guard : 0 < ph1Res.2.2 ∧ ph1Res.2.2 ≤ S := by
    change 0 < ((Memory.spec 0).clientResult s1 (iterate phase1Step ph1Ctx T ph1Init)).2.2 ∧
      ((Memory.spec 0).clientResult s1 (iterate phase1Step ph1Ctx T ph1Init)).2.2 ≤ S
    dsimp only [ph1Ctx, ph1Init, allColsBase, dpBBase, dpPredBase, workBase, arcBase,
      TSn, TS, Tn, Sn, S, M]
    rw [hlast_cnt]
    exact ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right (by decide) (hcomp lastTf)⟩
  obtain ⟨hmBest_lt, hopt_eq_mem, hopt_min, _, hmin_cost⟩ :=
    minFinalLoop_spec (dpBBase + (T - 1) * S) ph1Res.2.2 hlc_guard.1 s2
  set finRes := (Memory.spec 0).clientResult s2
    (iterate minFinalStep (dpBBase + (T - 1) * S) ph1Res.2.2 (0, (0, 0)))
  have hlast_cnt' : ph1Res.2.2 = 2 ^ Fintype.card (𝒢.snapshot lastTf).ConnectedComponent := by
    change ((Memory.spec 0).clientResult s1 (iterate phase1Step ph1Ctx T ph1Init)).2.2 = _
    dsimp only [ph1Ctx, ph1Init, allColsBase, dpBBase, dpPredBase, workBase, arcBase,
      TSn, TS, Tn, Sn, S, M]
    exact hlast_cnt
  have hopt_eq_minCost : finRes.2.1 = 𝒢.minCost Bool := by
    have hlast_done := hph1_res' (T - 1) (by omega)
    refine le_antisymm ?_ ?_
    · obtain ⟨Ψ, hΨ_cost, -⟩ := 𝒢.exists_temporalColoring_cost_eq_minCost
        (TemporalGraph.nonempty_temporalColoring_bool hBip)
      have hφ : (fun v => Ψ.color lastTf v) ∈ properColoringsFinset (𝒢.snapshot lastTf) :=
        mem_properColoringsFinset_iff.mpr fun _ _ huv => (Ψ.color lastTf).valid huv
      obtain ⟨m, hm_lt, hm_eq⟩ := hlast_done.1.2.2.2 (fun v => Ψ.color lastTf v) hφ
      have hle := hopt_min m (hlast_cnt'.symm ▸ hm_lt)
      change finRes.2.1 ≤ s2.mem (tmpDpBBase n T M S + (T - 1) * S + m) at hle
      rw [hlast_done.2.1 m hm_lt, hm_eq] at hle
      have hdp := dpTable_le_prefixCost 𝒢 hBip Ψ (T - 1) (by omega)
      rw [prefixSeqCost_last _ hT, ← TemporalColoring.cost_eq_seqCost, hΨ_cost] at hdp
      exact hle.trans hdp
    · have hmb_lt : finRes.2.2 < 2 ^ Fintype.card (𝒢.snapshot lastTf).ConnectedComponent :=
        hlast_cnt' ▸ hmBest_lt
      let ψ : Fin n → Bool := fun v =>
        s2.mem (tmpAllColsBase n T M + (T - 1) * Sn + finRes.2.2 * n + v.1) == 1
      have hψ_mem : ψ ∈ properColoringsFinset (𝒢.snapshot lastTf) :=
        hlast_done.1.2.1 finRes.2.2 hmb_lt
      obtain ⟨c, hc_prop, _, hc_cost⟩ :=
        exists_prefix_cost_eq_dpTable 𝒢 hBip (T - 1) (by omega) ψ hψ_mem
      let Ψ : TemporalColoring 𝒢 Bool :=
        ⟨fun i => SimpleGraph.Coloring.mk (c ⟨i.1, by omega⟩) fun {u v} huv =>
          (mem_properColoringsFinset_iff.mp (hc_prop ⟨i.1, by omega⟩)) u v huv⟩
      have hcost_eq : Ψ.cost = seqCost c := by
        rw [TemporalColoring.cost_eq_seqCost, seqCost_eq_sum, seqCost_eq_sum]
        have hlen' : T - 1 = (T - 1 + 1) - 1 := by omega
        exact Fintype.sum_equiv (finCongr hlen') _ _ fun _ => rfl
      have hle := TemporalGraph.minCost_le Ψ
      rw [hcost_eq, hc_cost] at hle
      have hmem_eq : finRes.2.1 = dpTable 𝒢 hBip (T - 1) (by omega) ψ := by
        rw [hopt_eq_mem]
        exact hlast_done.2.1 finRes.2.2 hmb_lt
      omega
  have hmBest_opt : s2.mem (tmpDpBBase n T M S + (T - 1) * S + finRes.2.2) = 𝒢.minCost Bool := by
    rw [← hopt_eq_minCost]; exact hopt_eq_mem.symm
  have hopt_tmp : optOutBase = tmpOptOutBase n T M S := by
    rw [tmpOptOutBase_eq_workBase_add, tmpWorkBase_eq_add]
    dsimp only [optOutBase, dpPredBase, dpBBase, allColsBase, workBase, arcBase, TSn, TS]; ring
  obtain ⟨hopt_at, hbt_cost⟩ :=
    backtrack_spec_and_cost 𝒢 hT hBip hcomp hph1_res' (hlast_cnt' ▸ hmBest_lt) hmBest_opt
  rw [tmpAllColsBase_eq_workBase_add, tmpDpPredBase_eq_workBase_add, tmpWorkBase_eq_add] at hbt_cost
  rw [← hopt_tmp] at hbt_cost
  have hev := fptTemporalProg_eval s₀ (by rw [hs0_2]; omega)
    (by dsimp only; rw [hs0_1, hs0_2, hs0_3, hs0_4]; exact hlc_guard)
  rw [hs0_1, hs0_2, hs0_3, hs0_4] at hev
  obtain ⟨hres_eq, hst_eq, hstep_mc⟩ := hev
  obtain ⟨_, _, hpow_k_cost⟩ := pow2Prog_spec k s₀
  have hmc_le : memoryCost (fptTemporalProg ()) s₀ ≤
      39 * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k + n * T * 2 ^ (2 * k)) := by
    have hM_le : 5 * M ≤ 10 * T * 𝒢.underlyingGraph.edgeFinset.card := by
      calc 5 * M ≤ 5 * (2 * T * 𝒢.underlyingGraph.edgeFinset.card) :=
            Nat.mul_le_mul_left 5 (totalArcs_le_underlying 𝒢)
        _ = 10 * T * 𝒢.underlyingGraph.edgeFinset.card := by ring
    have hSS : S * S = 2 ^ (2 * k) := by dsimp only [S]; rw [← pow_add, two_mul]
    have hk_le : k ≤ S := Nat.le_of_lt Nat.lt_two_pow_self
    have hS_le_SS : S ≤ S * S := Nat.le_mul_of_pos_right S hS_pos
    have h1_le_nT : 1 ≤ n * T := Nat.mul_le_mul hn hT
    have h1_le_SS : 1 ≤ S * S := Nat.mul_le_mul hS_pos hS_pos
    have hE_le : 10 * T * 𝒢.underlyingGraph.edgeFinset.card ≤
        10 * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k) := by
      calc 10 * T * 𝒢.underlyingGraph.edgeFinset.card
          = 10 * (T * 𝒢.underlyingGraph.edgeFinset.card) := by ring
        _ ≤ 10 * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k) :=
            Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_right _ hS_pos)
    have hph1_n : T * (11 * n + 1 + (6 * n + 2) * S + (2 * n + 3) * S * S) ≤
        25 * (n * T * (S * S)) := by
      have h1 : 11 * n + 1 ≤ 12 * n * (S * S) := by
        have ha : 11 * n + 1 ≤ 12 * n := by omega
        exact ha.trans (Nat.le_mul_of_pos_right _ h1_le_SS)
      have h2 : (6 * n + 2) * S ≤ 8 * n * (S * S) := by
        calc (6 * n + 2) * S ≤ (8 * n) * S := Nat.mul_le_mul_right S (by omega)
          _ ≤ (8 * n) * (S * S) := Nat.mul_le_mul_left _ hS_le_SS
      have h3 : (2 * n + 3) * S * S ≤ 5 * n * (S * S) := by
        calc (2 * n + 3) * S * S = (2 * n + 3) * (S * S) := by ring
          _ ≤ (5 * n) * (S * S) := Nat.mul_le_mul_right _ (by omega)
      have h4 : 11 * n + 1 + (6 * n + 2) * S + (2 * n + 3) * S * S ≤ 25 * n * (S * S) := by
        have hring : 12 * n * (S * S) + 8 * n * (S * S) + 5 * n * (S * S) = 25 * n * (S * S) := by
          ring
        omega
      calc T * (11 * n + 1 + (6 * n + 2) * S + (2 * n + 3) * S * S)
          ≤ T * (25 * n * (S * S)) := Nat.mul_le_mul_left T h4
        _ = 25 * (n * T * (S * S)) := by ring
    have hmisc : 5 + k + ph1Res.2.2 + T * (2 * n + 1) ≤ 14 * (n * T * (S * S)) := by
      have h1 : 5 ≤ 5 * (n * T * (S * S)) :=
        Nat.le_mul_of_pos_right 5 (Nat.mul_pos h1_le_nT h1_le_SS)
      have h2 : k ≤ n * T * (S * S) :=
        (hk_le.trans hS_le_SS).trans (Nat.le_mul_of_pos_left _ h1_le_nT)
      have h3 : ph1Res.2.2 ≤ n * T * (S * S) :=
        (hlc_guard.2.trans hS_le_SS).trans (Nat.le_mul_of_pos_left _ h1_le_nT)
      have h4 : T * (2 * n + 1) ≤ 3 * (n * T * (S * S)) := by
        calc T * (2 * n + 1) ≤ T * (3 * n) := Nat.mul_le_mul_left T (by omega)
          _ = 3 * (n * T) := by ring
          _ ≤ 3 * (n * T) * (S * S) := Nat.le_mul_of_pos_right _ h1_le_SS
          _ = 3 * (n * T * (S * S)) := by ring
      omega
    have htot : memoryCost (fptTemporalProg ()) s₀ ≤
        10 * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k) +
          25 * (n * T * (S * S)) + 14 * (n * T * (S * S)) := by
      dsimp only [s1, ph1Res, s2, finRes] at hph1_cost hmin_cost hbt_cost hmisc
      dsimp only [M, S, Sn, TS, TSn, Tn, arcBase, workBase, allColsBase, dpBBase, dpPredBase,
        optOutBase, ph1Ctx, ph1Init] at hstep_mc hph1_cost hmin_cost hbt_cost hM_le hph1_n hmisc ⊢
      rw [hstep_mc]; omega
    rw [← hSS]
    calc memoryCost (fptTemporalProg ()) s₀
        ≤ 10 * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k) +
            25 * (n * T * (S * S)) + 14 * (n * T * (S * S)) := htot
      _ ≤ 39 * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k) +
            39 * (n * T * (S * S)) := by omega
      _ = 39 * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k + n * T * (S * S)) := by ring
  have h1_le : 1 ≤ T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k + n * T * 2 ^ (2 * k) := by
    have : 1 ≤ n * T * 2 ^ (2 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul hn hT) (Nat.one_le_pow _ 2 (by decide))
    omega
  have hsteps_le : steps + 1 ≤
      (40 * C₀ + 2) * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k + n * T * 2 ^ (2 * k)) := by
    set X := T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k + n * T * 2 ^ (2 * k)
    have hc1 : 39 * X + 1 ≤ 40 * X := by
      calc 39 * X + 1 ≤ 39 * X + X := Nat.add_le_add_left h1_le _
        _ = 40 * X := by ring
    calc steps + 1
        ≤ C₀ * (memoryCost (fptTemporalProg ()) s₀ + 0 + 1) + 1 := hbound
      _ ≤ C₀ * (39 * X + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (by omega)) 1
      _ ≤ C₀ * (40 * X) + X := Nat.add_le_add (Nat.mul_le_mul_left C₀ hc1) h1_le
      _ ≤ C₀ * (40 * X) + 2 * X := Nat.add_le_add_left (by omega) _
      _ = (40 * C₀ + 2) * X := by ring
  have hout_eq : WordEncoding.encode (α := ℕ)
      ((Memory.spec 0).clientResult s₀ (fptTemporalProg ())) 0 = finRes.2.1 := by
    change (Memory.spec 0).clientResult s₀ (fptTemporalProg ()) = finRes.2.1
    exact hres_eq
  rw [hout_eq] at hhalt
  have hymem : y.mem = ((Memory.spec 0).clientState s2 (iterate backtrackStep ((n, S), Sn) T
      (((T - 1, allColsBase + (T - 1) * Sn),
        (dpPredBase + (T - 1) * S, optOutBase + (T - 1) * n)), finRes.2.2))).mem :=
    (congrArg Memory.State.mem hmem).trans hst_eq
  refine ⟨y, steps, finRes.2.1, hruns, hhalt, hsteps_le, hopt_eq_minCost, ?_⟩
  rw [hopt_tmp] at hymem
  dsimp only [allColsBase, dpPredBase, S, Sn, M, arcBase, workBase, dpBBase, TS, TSn] at hymem
  rw [tmpAllColsBase_eq_workBase_add, tmpDpPredBase_eq_workBase_add, tmpWorkBase_eq_add] at hopt_at
  simpa only [OptimalTemporalColoringAt, hymem] using hopt_at

/-- **Theorem 3 (`thm:fpt`, `main.tex:527–535`, Algorithm 1 on the Word-RAM)**: there is a single
uniform flat Word-RAM program over `Cslib.WordRAM.Basis.exact` that computes the exact minimum cost
`𝒢.minCost Bool` of any temporal sequence `2`-colouring on any always-bipartite temporal graph
`𝒢 : TemporalGraph (Fin n) T` (`1 ≤ n`, `1 ≤ T`) with at most `k` connected components per
snapshot in `O(T · |E(G_↓)| · 2^k + n · T · 2^(2k))` instructions. -/
theorem theorem_3_fpt_wordRAM :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
        [∀ t, DecidableRel (𝒢.snapshot t).Adj] [DecidableRel 𝒢.underlyingGraph.Adj]
        [∀ t, Fintype (𝒢.snapshot t).ConnectedComponent]
        (k w : ℕ),
        1 ≤ n → 1 ≤ T →
        𝒢.IsAlwaysBipartite →
        (∀ t : Fin T, Fintype.card (𝒢.snapshot t).ConnectedComponent ≤ k) →
        Fits w (temporalWorkspace n T k (totalArcs 𝒢) + k) →
        ∃ (y : Data r) (steps res : ℕ),
          Runs w prog (State.init (encodeTemporalCSR 𝒢 k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k +
            n * T * 2 ^ (2 * k)) ∧
          res = 𝒢.minCost Bool := by
  obtain ⟨r, C, pc, hC, prog, hprog⟩ := fptTemporalProg_combined_wordRAM
  refine ⟨r, C, pc, hC, prog, fun 𝒢 _ _ _ k w hn hT hBip hcomp hw => ?_⟩
  obtain ⟨y, steps, res, h1, h2, h3, h4, _⟩ := hprog 𝒢 k w hn hT hBip hcomp hw
  exact ⟨y, steps, res, h1, h2, h3, h4⟩

/-- **Proposition 2 (`prop:getting_the_colouring_from_b`, `main.tex:540–574`, Algorithm 2 on the
Word-RAM)**: there is a single uniform flat Word-RAM program over `Cslib.WordRAM.Basis.exact` that
determines and outputs a proper minimum-cost temporal sequence `2`-colouring of any always-bipartite
temporal graph `𝒢 : TemporalGraph (Fin n) T` (`1 ≤ n`, `1 ≤ T`) with at most `k` connected
components per snapshot at `tmpOptOutBase n T (totalArcs 𝒢) (2 ^ k)` in
`O(T · |E(G_↓)| · 2^k + n · T · 2^(2k))` instructions. -/
theorem proposition_2_reconstruct_wordRAM :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {n T : ℕ} (𝒢 : TemporalGraph (Fin n) T)
        [∀ t, DecidableRel (𝒢.snapshot t).Adj] [DecidableRel 𝒢.underlyingGraph.Adj]
        [∀ t, Fintype (𝒢.snapshot t).ConnectedComponent]
        (k w : ℕ),
        1 ≤ n → 1 ≤ T →
        𝒢.IsAlwaysBipartite →
        (∀ t : Fin T, Fintype.card (𝒢.snapshot t).ConnectedComponent ≤ k) →
        Fits w (temporalWorkspace n T k (totalArcs 𝒢) + k) →
        ∃ (y : Data r) (steps res : ℕ),
          Runs w prog (State.init (encodeTemporalCSR 𝒢 k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (T * 𝒢.underlyingGraph.edgeFinset.card * 2 ^ k +
            n * T * 2 ^ (2 * k)) ∧
          res = 𝒢.minCost Bool ∧
          OptimalTemporalColoringAt 𝒢 (tmpOptOutBase n T (totalArcs 𝒢) (2 ^ k)) ⟨y.mem, 0⟩ :=
  fptTemporalProg_combined_wordRAM

end Papers.arxiv_2511_20338
