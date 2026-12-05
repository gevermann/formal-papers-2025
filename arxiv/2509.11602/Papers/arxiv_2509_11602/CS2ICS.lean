module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2509_11602.CS2ICSLoops

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Converting Collage Systems to Internal Collage Systems (Section 3)

This module completes Section 3 of *On the Smallest Size of Internal Collage Systems*
(`arXiv:2509.11602`), assembling the top-down pass (`processNode`) into the full conversion
algorithm (`convertToICS`), compacting surviving nodes in topological rank order, and proving:

* **Theorem 2 (`theo:cs2ics`, `main.tex:295-365`)**: Every collage system `G` of size `m` with
  `m_tr` truncation rules deriving a string `T` is converted by `convertToICS` into an internal
  collage system `G'` deriving `T` of size `≤ 9 * m - 4 * m_tr ≤ 9 * m` in `O(m^2)` elementary
  operations (`≤ 148 * m^2`).
* **Theorem 3 (`theo:ics_size`, `main.tex:369-371`)**: For every string `T`,
  `c(T) ≤ ĉ(T) ≤ 9 * c(T)`, and asymptotically `ĉ(T) = Θ(c(T))`.

## Main definitions

* `Papers.arxiv_2509_11602.runLoop`: top-down sweep processing original nonterminals `t - 1`
  down to `0`.
* `Papers.arxiv_2509_11602.compactState`: topological compaction of the alive nodes in a final
  conversion state into a `CollageSystem`.
* `Papers.arxiv_2509_11602.convertToICS`: complete executable conversion algorithm from any
  collage system to an equivalent internal collage system.

## Main results

* `Papers.arxiv_2509_11602.theo_cs2ics`: Theorem 2 (`theo:cs2ics`, `main.tex:295-297`).
* `Papers.arxiv_2509_11602.smallestICSSize_le_nine_mul`: `ĉ(T) ≤ 9 * c(T)` for all strings `T`.
* `Papers.arxiv_2509_11602.theo_ics_size`: Theorem 3 (`theo:ics_size`, `main.tex:369-371`).
-/

public section

namespace Papers.arxiv_2509_11602

section ConversionMain

variable {α : Type*}

/-- Top-down loop processing original nonterminals `t - 1, t - 2, …, 0`. -/
def runLoop (G : CollageSystem α) : (t : ℕ) → t ≤ G.size →
    ConvState α G.size → ConvState α G.size
  | 0, _, st => st
  | t + 1, ht, st =>
      runLoop G t (Nat.le_of_succ_le ht) (processNode G ⟨t, ht⟩ st)

/-- `runLoop` preserves `ConvInv` all the way down to `t = 0`. -/
theorem runLoop_inv (G : CollageSystem α) :
    ∀ (t : ℕ) (ht : t ≤ G.size) (st : ConvState α G.size),
      ConvInv G t st → ConvInv G 0 (runLoop G t ht st)
  | 0, _, _, hinv => hinv
  | t + 1, ht, st, hinv =>
      runLoop_inv G t (Nat.le_of_succ_le ht) (processNode G ⟨t, ht⟩ st)
        (processNode_inv G ⟨t, ht⟩ st hinv)

private theorem idxOf_getElem_of_nodup {L : List ℕ} (hnd : L.Nodup) (i : ℕ) (hi : i < L.length) :
    L.idxOf L[i] = i := by
  have hlt : L.idxOf L[i] < L.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact (hnd.getElem_inj_iff (i := L.idxOf L[i]) (j := i) (hi := hlt) (hj := hi)).mp
    (List.getElem_idxOf hlt)

private theorem idxOf_lt_of_rank_lt {m : ℕ} {st : ConvState α m} {L : List ℕ}
    (hsort : ∀ i j (hi : i < L.length) (hj : j < L.length),
      i < j → st.rank L[i] ≤ st.rank L[j])
    {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hrk : st.rank a < st.rank b) :
    L.idxOf a < L.idxOf b := by
  have hia : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
  have hib : L.idxOf b < L.length := List.idxOf_lt_length_iff.mpr hb
  by_contra hle
  push Not at hle
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hrank := hsort (L.idxOf b) (L.idxOf a) hib hia hlt
    rw [List.getElem_idxOf hia, List.getElem_idxOf hib] at hrank
    omega
  · have h1 : L[L.idxOf a]'hia = a := List.getElem_idxOf hia
    have h2 : L[L.idxOf b]'hib = b := List.getElem_idxOf hib
    have hab : a = b := by
      rw [← h1, ← h2]
      exact congrArg (fun k : Fin L.length => L[k.1]'k.2)
        (Fin.ext (a := ⟨L.idxOf a, hia⟩) (b := ⟨L.idxOf b, hib⟩) heq.symm)
    subst hab
    exact Nat.lt_irrefl _ hrk

/-- Compact the surviving alive nodes of a finished conversion state (`t = 0`) into a valid
internal `CollageSystem α` ordered by non-decreasing topological rank. -/
def compactState (G : CollageSystem α) (st : ConvState α G.size)
    (hinv : ConvInv G 0 st) : CollageSystem α :=
  let L := sortedAliveIds G st
  let hspec := sortedAliveIds_spec G st hinv.rank_lt
  have hmem : ∀ id, id ∈ L ↔ id < st.nextId ∧ st.alive id = true := hspec.1
  have hnd : L.Nodup := hspec.2.1
  have hsort : ∀ i j (hi : i < L.length) (hj : j < L.length),
      i < j → st.rank L[i] ≤ st.rank L[j] := hspec.2.2.2
  have hstart_mem : G.start.1 ∈ L :=
    (hmem G.start.1).mpr ⟨lt_of_lt_of_le G.start.2 hinv.nextId_ge, hinv.start_alive⟩
  let rule' : Fin L.length → CollageRule α := fun i =>
    match st.rule L[i.1] with
    | .atomic a => .atomic a
    | .concat y z => .concat (L.idxOf y) (L.idxOf z)
    | .rep y r => .rep (L.idxOf y) r
    | .trunc y b e => .trunc (L.idxOf y) b e
  have hacyc : ∀ i : Fin L.length,
      match rule' i with
      | .atomic _ => True
      | .concat y z => y < i.1 ∧ z < i.1
      | .rep y r => y < i.1 ∧ 3 ≤ r
      | .trunc y _ _ => y < i.1 := by
    intro i
    have hid_mem : L[i.1] ∈ L := List.getElem_mem i.2
    have hid := (hmem L[i.1]).mp hid_mem
    have hwf := hinv.wf L[i.1] hid.1 hid.2
    have hidx_i : L.idxOf L[i.1] = i.1 := idxOf_getElem_of_nodup hnd i.1 i.2
    dsimp only [rule']
    cases hr : st.rule L[i.1] with
    | atomic _ => trivial
    | concat y z =>
      have hw := (nodeWF_concat_iff hr).mp hwf
      have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.2.1⟩
      have hz_mem : z ∈ L := (hmem z).mpr ⟨hw.2.1, hw.2.2.2.1⟩
      refine ⟨?_, ?_⟩
      · rw [← hidx_i]; exact idxOf_lt_of_rank_lt hsort hy_mem hid_mem hw.2.2.2.2.1
      · rw [← hidx_i]; exact idxOf_lt_of_rank_lt hsort hz_mem hid_mem hw.2.2.2.2.2.1
    | rep y r =>
      have hw := (nodeWF_rep_iff hr).mp hwf
      have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.1⟩
      exact ⟨by rw [← hidx_i]; exact idxOf_lt_of_rank_lt hsort hy_mem hid_mem hw.2.2.1,
        hw.2.2.2.1⟩
    | trunc y b e =>
      have hw := (nodeWF_trunc_iff hr).mp hwf
      have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.1⟩
      rw [← hidx_i]; exact idxOf_lt_of_rank_lt hsort hy_mem hid_mem hw.2.2.1
  have hrule_len : ∀ (k : ℕ) (hk : k < L.length), ruleLenAux rule' k = st.len L[k] := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hid_mem : L[k] ∈ L := List.getElem_mem hk
      have hid := (hmem L[k]).mp hid_mem
      have hwf := hinv.wf L[k] hid.1 hid.2
      have hidx_k : L.idxOf L[k] = k := idxOf_getElem_of_nodup hnd k hk
      cases hr : st.rule L[k] with
      | atomic a =>
        have hr' : rule' ⟨k, hk⟩ = .atomic a := by dsimp only [rule']; rw [hr]
        rw [ruleLenAux_atomic hk hr']
        exact ((nodeWF_atomic_iff hr).mp hwf).symm
      | concat y z =>
        have hw := (nodeWF_concat_iff hr).mp hwf
        have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.2.1⟩
        have hz_mem : z ∈ L := (hmem z).mpr ⟨hw.2.1, hw.2.2.2.1⟩
        have hiy_lt : L.idxOf y < k := by
          rw [← hidx_k]; exact idxOf_lt_of_rank_lt hsort hy_mem hid_mem hw.2.2.2.2.1
        have hiz_lt : L.idxOf z < k := by
          rw [← hidx_k]; exact idxOf_lt_of_rank_lt hsort hz_mem hid_mem hw.2.2.2.2.2.1
        have hr' : rule' ⟨k, hk⟩ = .concat (L.idxOf y) (L.idxOf z) := by
          dsimp only [rule']; rw [hr]
        rw [ruleLenAux_concat hk hr' hiy_lt hiz_lt,
          ih _ hiy_lt (lt_trans hiy_lt hk), ih _ hiz_lt (lt_trans hiz_lt hk),
          List.getElem_idxOf (lt_trans hiy_lt hk), List.getElem_idxOf (lt_trans hiz_lt hk)]
        exact hw.2.2.2.2.2.2.symm
      | rep y r =>
        have hw := (nodeWF_rep_iff hr).mp hwf
        have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.1⟩
        have hiy_lt : L.idxOf y < k := by
          rw [← hidx_k]; exact idxOf_lt_of_rank_lt hsort hy_mem hid_mem hw.2.2.1
        have hr' : rule' ⟨k, hk⟩ = .rep (L.idxOf y) r := by dsimp only [rule']; rw [hr]
        rw [ruleLenAux_rep hk hr' hiy_lt,
          ih _ hiy_lt (lt_trans hiy_lt hk), List.getElem_idxOf (lt_trans hiy_lt hk)]
        exact hw.2.2.2.2.symm
      | trunc y b e =>
        have hr' : rule' ⟨k, hk⟩ = .trunc (L.idxOf y) b e := by dsimp only [rule']; rw [hr]
        rw [ruleLenAux_trunc hk hr']
        exact ((nodeWF_trunc_iff hr).mp hwf).2.2.2.2.2.symm
  { size := L.length
    start := ⟨L.idxOf G.start.1, List.idxOf_lt_length_iff.mpr hstart_mem⟩
    rule := rule'
    acyclic := hacyc
    trunc_valid := by
      intro i
      have hid_mem : L[i.1] ∈ L := List.getElem_mem i.2
      have hid := (hmem L[i.1]).mp hid_mem
      have hwf := hinv.wf L[i.1] hid.1 hid.2
      dsimp only [rule']
      cases hr : st.rule L[i.1] with
      | atomic _ => trivial
      | concat _ _ => trivial
      | rep _ _ => trivial
      | trunc y b e =>
        dsimp only
        have hw := (nodeWF_trunc_iff hr).mp hwf
        have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.1⟩
        have hiy : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hy_mem
        change b < e ∧ e ≤ ruleLenAux rule' (L.idxOf y)
        rw [hrule_len (L.idxOf y) hiy, List.getElem_idxOf hiy]
        exact ⟨hw.2.2.2.1, hw.2.2.2.2.1⟩ }

private theorem compactState_spec (G : CollageSystem α) (st : ConvState α G.size)
    (hinv : ConvInv G 0 st) :
    let G' := compactState G st hinv
    G'.Derives (G.expand G.start) ∧
    G'.IsInternal ∧
    G'.size ≤ st.nextId := by
  dsimp only
  set L := sortedAliveIds G st
  have hspec := sortedAliveIds_spec G st hinv.rank_lt
  obtain ⟨hmem, hnd, hlen_le, hsort⟩ := hspec
  have hstart_mem : G.start.1 ∈ L :=
    (hmem G.start.1).mpr ⟨lt_of_lt_of_le G.start.2 hinv.nextId_ge, hinv.start_alive⟩
  set G' := compactState G st hinv
  have hG'_rule : ∀ (k : ℕ) (hk : k < L.length), G'.rule ⟨k, hk⟩ =
      match st.rule L[k] with
      | .atomic a => .atomic a
      | .concat y z => .concat (L.idxOf y) (L.idxOf z)
      | .rep y r => .rep (L.idxOf y) r
      | .trunc y b e => .trunc (L.idxOf y) b e := fun _ _ => rfl
  have hF1 : 4 * G.size = (4 * G.size - 1) + 1 := by have := Fin.pos G.start; omega
  have hexp : ∀ (k : ℕ) (hk : k < L.length),
      G'.expand ⟨k, hk⟩ = evalWithFuel st.rule (4 * G.size) L[k] := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hid_mem : L[k] ∈ L := List.getElem_mem hk
      have hid := (hmem L[k]).mp hid_mem
      have hwf := hinv.wf L[k] hid.1 hid.2
      have hrk := hinv.rank_lt L[k] hid.1 hid.2
      have hidx_k : L.idxOf L[k] = k := idxOf_getElem_of_nodup hnd k hk
      cases hr : st.rule L[k] with
      | atomic a =>
        have hr' : G'.rule ⟨k, hk⟩ = .atomic a := by rw [hG'_rule k hk, hr]
        rw [G'.expand_atomic hr', hF1, evalWithFuel_succ, hr]
      | concat y z =>
        have hw := (nodeWF_concat_iff hr).mp hwf
        have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.2.1⟩
        have hz_mem : z ∈ L := (hmem z).mpr ⟨hw.2.1, hw.2.2.2.1⟩
        have hiy_lt : L.idxOf y < k := by
          rw [← hidx_k]; exact idxOf_lt_of_rank_lt hsort hy_mem hid_mem hw.2.2.2.2.1
        have hiz_lt : L.idxOf z < k := by
          rw [← hidx_k]; exact idxOf_lt_of_rank_lt hsort hz_mem hid_mem hw.2.2.2.2.2.1
        have hr' : G'.rule ⟨k, hk⟩ = .concat (L.idxOf y) (L.idxOf z) := by
          rw [hG'_rule k hk, hr]
        rw [G'.expand_concat hr', hF1, evalWithFuel_succ, hr]; dsimp only
        rw [ih _ hiy_lt (lt_trans hiy_lt hk), ih _ hiz_lt (lt_trans hiz_lt hk),
          List.getElem_idxOf (lt_trans hiy_lt hk), List.getElem_idxOf (lt_trans hiz_lt hk),
          evalWithFuel_indep hinv.wf (4 * G.size) (4 * G.size - 1) y hw.1 hw.2.2.1
            (by omega) (by omega),
          evalWithFuel_indep hinv.wf (4 * G.size) (4 * G.size - 1) z hw.2.1 hw.2.2.2.1
            (by omega) (by omega)]
      | rep y r =>
        have hw := (nodeWF_rep_iff hr).mp hwf
        have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.1⟩
        have hiy_lt : L.idxOf y < k := by
          rw [← hidx_k]; exact idxOf_lt_of_rank_lt hsort hy_mem hid_mem hw.2.2.1
        have hr' : G'.rule ⟨k, hk⟩ = .rep (L.idxOf y) r := by rw [hG'_rule k hk, hr]
        rw [G'.expand_rep hr', hF1, evalWithFuel_succ, hr]; dsimp only
        rw [ih _ hiy_lt (lt_trans hiy_lt hk), List.getElem_idxOf (lt_trans hiy_lt hk),
          evalWithFuel_indep hinv.wf (4 * G.size) (4 * G.size - 1) y hw.1 hw.2.1
            (by omega) (by omega)]
      | trunc y b e =>
        have hw := (nodeWF_trunc_iff hr).mp hwf
        have hy_mem : y ∈ L := (hmem y).mpr ⟨hw.1, hw.2.1⟩
        have hiy_lt : L.idxOf y < k := by
          rw [← hidx_k]; exact idxOf_lt_of_rank_lt hsort hy_mem hid_mem hw.2.2.1
        have hr' : G'.rule ⟨k, hk⟩ = .trunc (L.idxOf y) b e := by rw [hG'_rule k hk, hr]
        rw [G'.expand_trunc hr', hF1, evalWithFuel_succ, hr]; dsimp only
        rw [ih _ hiy_lt (lt_trans hiy_lt hk), List.getElem_idxOf (lt_trans hiy_lt hk),
          evalWithFuel_indep hinv.wf (4 * G.size) (4 * G.size - 1) y hw.1 hw.2.1
            (by omega) (by omega)]
  have hderives : G'.Derives (G.expand G.start) := by
    rw [G'.derives_iff]
    have h0 := hexp G'.start.1 G'.start.2
    have hget : L[G'.start.1]'G'.start.2 = G.start.1 := List.getElem_idxOf G'.start.2
    rw [hget, hinv.eval_start] at h0
    exact h0
  have hint : G'.IsInternal := by
    rw [G'.isInternal_iff]
    have hlift : ∀ u, StateReach G.start.1 st u →
        ∃ hu : u ∈ L, Relation.ReflTransGen G'.NonTruncChild G'.start
          ⟨L.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩ := by
      intro u hsr
      refine stateReach_ind (P := fun u => ∃ hu : u ∈ L,
          Relation.ReflTransGen G'.NonTruncChild G'.start
            ⟨L.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩)
        ⟨hstart_mem, .refl⟩ ?_ hsr
      intro a b _ hedge ⟨ha_mem, hreach_a⟩
      have he := (stateNonTruncEdge_iff (st := st)).mp hedge
      have hb_mem : b ∈ L := (hmem b).mpr ⟨he.2.1, he.2.2.2.1⟩
      refine ⟨hb_mem, .tail hreach_a ?_⟩
      have hia : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha_mem
      have hget_a : L[L.idxOf a]'hia = a := List.getElem_idxOf hia
      have hrule_a := hG'_rule (L.idxOf a) hia
      rw [hget_a] at hrule_a
      cases hra : st.rule a with
      | atomic _ => rw [hra] at he; exact False.elim he.2.2.2.2
      | trunc _ _ _ => rw [hra] at he; exact False.elim he.2.2.2.2
      | concat y z =>
        rw [hra] at he hrule_a
        rw [G'.nonTruncChild_concat_iff hrule_a]
        rcases he.2.2.2.2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      | rep y r =>
        rw [hra] at he hrule_a
        rw [G'.nonTruncChild_rep_iff hrule_a]
        exact congrArg L.idxOf he.2.2.2.2
    intro i
    have hid_mem : L[i.1] ∈ L := List.getElem_mem i.2
    have hid := (hmem L[i.1]).mp hid_mem
    have hsr := hinv.reach_proc L[i.1] hid.1 hid.2 (Nat.zero_le _)
    obtain ⟨_, hr⟩ := hlift L[i.1] hsr
    have hi_eq : (⟨L.idxOf L[i.1], List.idxOf_lt_length_iff.mpr hid_mem⟩ : Fin G'.size) = i :=
      Fin.ext (idxOf_getElem_of_nodup hnd i.1 i.2)
    rwa [hi_eq] at hr
  exact ⟨hderives, hint, hlen_le⟩

/-- Explicit top-down conversion algorithm of Theorem `theo:cs2ics` (`main.tex:295-365`): converts
any collage system `G` into an equivalent internal collage system of size `≤ 9 * G.size - 4 * m_tr`
in `O(G.size^2)` elementary operations. -/
def convertToICS (G : CollageSystem α) : CS2ICSResult α :=
  let stFinal := runLoop G G.size le_rfl (initConvState G)
  let hFinal := runLoop_inv G G.size le_rfl (initConvState G) (initConvState_inv G)
  let G' := compactState G stFinal hFinal
  { system := G'
    steps := stFinal.steps + (4 * G.size + 1) * stFinal.nextId + G'.size }

/-- **Theorem 2 (`theo:cs2ics`, `main.tex:295-297`)**: Given any collage system `G` of size `m`
with `m_tr` truncation rules deriving a string `T`, `convertToICS G` produces in `O(m^2)`
elementary operations an internal collage system `G'` deriving `T` with
`|G'| ≤ 9 * m - 4 * m_tr ≤ 9 * m`. -/
theorem theo_cs2ics (G : CollageSystem α) :
    let res := convertToICS G
    res.system.Derives (G.expand G.start) ∧
    res.system.IsInternal ∧
    res.system.size ≤ 9 * G.size - 4 * G.numTrunc ∧
    res.system.size ≤ 9 * G.size ∧
    res.steps ≤ 148 * G.size ^ 2 := by
  dsimp only [convertToICS]
  set stFinal := runLoop G G.size le_rfl (initConvState G)
  have hFinal : ConvInv G 0 stFinal :=
    runLoop_inv G G.size le_rfl (initConvState G) (initConvState_inv G)
  set G' := compactState G stFinal hFinal
  change G'.Derives (G.expand G.start) ∧ G'.IsInternal ∧
    G'.size ≤ 9 * G.size - 4 * G.numTrunc ∧ G'.size ≤ 9 * G.size ∧
    stFinal.steps + (4 * G.size + 1) * stFinal.nextId + G'.size ≤ 148 * G.size ^ 2
  obtain ⟨hder, hint, hsz_le⟩ := compactState_spec G stFinal hFinal
  have hnext_le : stFinal.nextId ≤ 9 * G.size - 4 * G.numTrunc := by
    have hsp := hFinal.size_pot
    omega
  have hsz_bound : G'.size ≤ 9 * G.size - 4 * G.numTrunc :=
    le_trans hsz_le hnext_le
  have hsteps_loop : stFinal.steps ≤ 44 * G.size * (G.size + 1) + 5 * G.size + 1 := by
    have htp := hFinal.time_pot
    omega
  have hm_pos : 1 ≤ G.size := Fin.pos G.start
  have hnext_9m : stFinal.nextId ≤ 9 * G.size := by omega
  have hcompact_bound : (4 * G.size + 1) * stFinal.nextId ≤ (4 * G.size + 1) * (9 * G.size) :=
    Nat.mul_le_mul_left _ hnext_9m
  have hsq1 : G.size ≤ G.size ^ 2 := by
    rw [sq]; exact Nat.le_mul_self G.size
  have hsq2 : 1 ≤ G.size ^ 2 := le_trans hm_pos hsq1
  have hmul1 : 44 * G.size * (G.size + 1) = 44 * G.size ^ 2 + 44 * G.size := by
    rw [Nat.mul_add, mul_one, sq, Nat.mul_assoc]
  have hmul2 : (4 * G.size + 1) * (9 * G.size) = 36 * G.size ^ 2 + 9 * G.size := by
    rw [Nat.add_mul, one_mul, sq]
    have h36 : 4 * G.size * (9 * G.size) = 36 * (G.size * G.size) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm G.size 9 G.size, ← Nat.mul_assoc]
    rw [h36]
  refine ⟨hder, hint, hsz_bound, by omega, by omega⟩

/-- Upper bound `ĉ(T) ≤ 9 * c(T)` for every string `T` (including the empty string). -/
theorem smallestICSSize_le_nine_mul (T : List α) :
    smallestICSSize T ≤ 9 * smallestCollageSize T := by
  by_cases hT : T = []
  · subst hT; simp [smallestICSSize_nil, smallestCollageSize_nil]
  · obtain ⟨G, hsz, hD⟩ := exists_collageSystem_smallest hT
    obtain ⟨hder, hint, _, h9, _⟩ := theo_cs2ics G
    rw [(G.derives_iff T).mp hD] at hder
    calc
      smallestICSSize T ≤ (convertToICS G).system.size := smallestICSSize_le hder hint
      _ ≤ 9 * G.size := h9
      _ = 9 * smallestCollageSize T := by rw [hsz]

/-- **Theorem 3 (`theo:ics_size`, `main.tex:369-371`)**: For every string `T`,
`c(T) ≤ ĉ(T) ≤ 9 * c(T)`, and hence `ĉ(T) = Θ(c(T))` uniformly over all strings. -/
theorem theo_ics_size :
    (∀ T : List α,
      smallestCollageSize T ≤ smallestICSSize T ∧
      smallestICSSize T ≤ 9 * smallestCollageSize T) ∧
    Asymptotics.IsTheta (⊤ : Filter (List α))
      (fun T : List α => (smallestICSSize T : ℝ))
      (fun T : List α => (smallestCollageSize T : ℝ)) := by
  have hbounds : ∀ T : List α,
      smallestCollageSize T ≤ smallestICSSize T ∧
      smallestICSSize T ≤ 9 * smallestCollageSize T := fun T =>
    ⟨smallestCollageSize_le_smallestICSSize T, smallestICSSize_le_nine_mul T⟩
  refine ⟨hbounds, ?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨9, Filter.eventually_top.mpr fun T => ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (hbounds T).2
  · refine Asymptotics.isBigO_iff.mpr ⟨1, Filter.eventually_top.mpr fun T => ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast (hbounds T).1

/-! ### Non-vacuity witness for `convertToICS` on a non-internal collage system -/

/-- Rules of the 5-node non-internal sample collage system deriving `[true, false]`. -/
private def nonInternalSampleRule : Fin 5 → CollageRule Bool := fun i =>
  match i.1 with
  | 0 => .atomic false
  | 1 => .atomic true
  | 2 => .concat 0 1
  | 3 => .trunc 2 1 2
  | _ => .concat 3 0

/-- A 5-rule non-internal collage system deriving `[true, false]` whose concatenation node `2`
(`0 · 1`) is only referenced through the truncation `3 → 2[1..2)` and is therefore unreachable
from the start symbol `4` (`3 · 0`) without truncation rules. -/
def nonInternalSample : CollageSystem Bool where
  size := 5
  start := ⟨4, by decide⟩
  rule := nonInternalSampleRule
  acyclic := by
    intro i; fin_cases i <;> simp [nonInternalSampleRule]
  trunc_valid := by
    intro i
    fin_cases i
    · trivial
    · trivial
    · trivial
    · change 1 < 2 ∧ 2 ≤ ruleLenAux nonInternalSampleRule 2
      have h0 : ruleLenAux nonInternalSampleRule 0 = 1 :=
        ruleLenAux_atomic (by decide) rfl
      have h1 : ruleLenAux nonInternalSampleRule 1 = 1 :=
        ruleLenAux_atomic (by decide) rfl
      have h2 : ruleLenAux nonInternalSampleRule 2 = 2 := by
        rw [ruleLenAux_concat (by decide) rfl (by decide) (by decide), h0, h1]
      omega
    · trivial

/-- `nonInternalSample` is genuinely non-internal (`node 2` is not reachable without truncations),
and `convertToICS nonInternalSample` produces an internal collage system deriving the same string
`[true, false]` with size `≤ 9 * 5 - 4 * 1 = 41`. -/
theorem nonInternalSample_witness :
    ¬ nonInternalSample.IsInternal ∧
    (convertToICS nonInternalSample).system.Derives [true, false] ∧
    (convertToICS nonInternalSample).system.IsInternal ∧
    (convertToICS nonInternalSample).system.size ≤ 41 := by
  have hnot : ¬ nonInternalSample.IsInternal := by
    intro hint
    have hreach := (nonInternalSample.isInternal_iff).mp hint ⟨2, by decide⟩
    have hne : ∀ u : Fin nonInternalSample.size,
        Relation.ReflTransGen nonInternalSample.NonTruncChild nonInternalSample.start u →
        u.1 ≠ 2 := by
      intro u hu
      induction hu with
      | refl => decide
      | @tail a b _ hab ih =>
        fin_cases a
        · exact False.elim ((nonInternalSample.nonTruncChild_atomic_iff (x := ⟨0, by decide⟩)
            rfl) hab)
        · exact False.elim ((nonInternalSample.nonTruncChild_atomic_iff (x := ⟨1, by decide⟩)
            rfl) hab)
        · exact False.elim (ih rfl)
        · exact False.elim ((nonInternalSample.nonTruncChild_trunc_iff (x := ⟨3, by decide⟩)
            rfl) hab)
        · have hstep := (nonInternalSample.nonTruncChild_concat_iff (x := ⟨4, by decide⟩)
            rfl).mp hab
          rcases hstep with hb | hb <;> omega
    exact hne ⟨2, by decide⟩ hreach rfl
  have hexp : nonInternalSample.expand nonInternalSample.start = [true, false] := by
    have h0 : nonInternalSample.expand ⟨0, by decide⟩ = [false] :=
      nonInternalSample.expand_atomic (x := ⟨0, by decide⟩) rfl
    have h1 : nonInternalSample.expand ⟨1, by decide⟩ = [true] :=
      nonInternalSample.expand_atomic (x := ⟨1, by decide⟩) rfl
    have h2 : nonInternalSample.expand ⟨2, by decide⟩ = [false, true] := by
      rw [nonInternalSample.expand_concat (x := ⟨2, by decide⟩) (y := 0) (z := 1) rfl, h0, h1]
      rfl
    have h3 : nonInternalSample.expand ⟨3, by decide⟩ = [true] := by
      rw [nonInternalSample.expand_trunc (x := ⟨3, by decide⟩) (y := 2) (b := 1) (e := 2) rfl, h2]
      rfl
    change nonInternalSample.expand ⟨4, by decide⟩ = [true, false]
    rw [nonInternalSample.expand_concat (x := ⟨4, by decide⟩) (y := 3) (z := 0) rfl, h3, h0]
    rfl
  obtain ⟨hder, hint, hsz, _, _⟩ := theo_cs2ics nonInternalSample
  rw [hexp] at hder
  have htr : nonInternalSample.numTrunc = 1 := by
    rw [nonInternalSample.numTrunc_eq_card]
    decide
  rw [htr] at hsz
  exact ⟨hnot, hder, hint, by simpa [nonInternalSample] using hsz⟩

end ConversionMain

end Papers.arxiv_2509_11602
