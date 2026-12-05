module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang,
   "An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed
   BWT", arXiv:2505.15698, https://arxiv.org/abs/2505.15698. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15698.SaLcpInterval
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Rank-Select Data Structure and `O(t_RS)` `sa_lcp`-Interval Extension

Formalization of the rank-select interface `R(L_first)` (`main.tex:128, 266-273`) and the
`O(t_RS)`-time balanced `sa_lcp`-interval extension algorithm (`O(log log_w σ)` time when
instantiated with a Golynski–Munro–Rao / Belazzougui–Navarro rank-select structure).

## Main definitions

* `Papers.arxiv_2505_15698.RankSelectDS`: abstract rank-select structure on `Fin k → α`
  parameterized by per-query cost `queryTime` (`t_RS`).
* `Papers.arxiv_2505_15698.RankSelectDS.ofArray`: constructive inhabitant proving unconditional
  non-vacuity.
* `Papers.arxiv_2505_15698.extendSaLcpWithRankSelect`: `O(t_RS)` balanced `sa_lcp`-interval
  extension.

## Main results

* `Papers.arxiv_2505_15698.extendSaLcpWithRankSelect_spec`: exact correctness and
  `≤ 10 * rs.queryTime + 12` step bound.
-/

public section

namespace Papers.arxiv_2505_15698

open Finset

section RankSelect

variable {α : Type*} [LinearOrder α]

/-- A rank-select data structure `R(arr)` over an array `arr : Fin k → α` (`main.tex:128, 266`)
answering `rank` and `select` queries in `queryTime` steps (`O(log log_w σ)` in word-RAM). -/
structure RankSelectDS {k : ℕ} (arr : Fin k → α) where
  /-- `rank c pos`: number of indices `t < pos` with `arr t = c`. -/
  rank : α → ℕ → ℕ
  /-- `select c q`: `0`-based `q`-th index `t` with `arr t = c`, or `none` if none exists. -/
  select : α → ℕ → Option (Fin k)
  /-- Per-query time bound `t_RS` (`O(log log_w σ)` for Golynski–Munro–Rao / Belazzougui–Navarro).
  -/
  queryTime : ℕ
  /-- Exact rank specification. -/
  rank_spec : ∀ c pos, rank c pos = (Finset.univ.filter fun t : Fin k => t.1 < pos ∧ arr t = c).card
  /-- Exact select specification. -/
  select_spec : ∀ c q t, select c q = some t ↔ arr t = c ∧ rank c t.1 = q

/-- Constructive inhabitant of `RankSelectDS` for any array `arr : Fin k → α` (proving
unconditional non-vacuity of `RankSelectDS`). -/
def RankSelectDS.ofArray {k : ℕ} (arr : Fin k → α) : RankSelectDS arr where
  rank c pos := (Finset.univ.filter fun t : Fin k => t.1 < pos ∧ arr t = c).card
  select c q :=
    let L := (List.finRange k).filter fun t => decide (arr t = c)
    L[q]?
  queryTime := k
  rank_spec _ _ := rfl
  select_spec c q t := by
    let L := (List.finRange k).filter fun s => decide (arr s = c)
    have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange k).filter _
    have hnd : L.Nodup := hpw.imp ne_of_lt
    have hmem : ∀ s : Fin k, s ∈ L ↔ arr s = c := fun s => by
      simp [L, List.mem_finRange]
    have hcard_idx : ∀ (idx : ℕ) (hidx : idx < L.length),
        (Finset.univ.filter fun s : Fin k => s.1 < (L[idx]'hidx).1 ∧ arr s = c).card = idx := by
      intro idx hidx
      have hcard_bij : (Finset.univ : Finset (Fin idx)).card =
          (Finset.univ.filter fun s : Fin k => s.1 < (L[idx]'hidx).1 ∧ arr s = c).card := by
        refine Finset.card_bij (fun (u : Fin idx) _ => L[u.1]'(lt_trans u.2 hidx)) ?_ ?_ ?_
        · intro u _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨List.pairwise_iff_getElem.mp hpw u.1 idx (lt_trans u.2 hidx) hidx u.2,
            (hmem _).mp (List.getElem_mem (lt_trans u.2 hidx))⟩
        · intro u₁ _ u₂ _ heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hms : s ∈ L := (hmem s).mpr hs.2
          have his : L.idxOf s < L.length := List.idxOf_lt_length_iff.mpr hms
          have his_lt : L.idxOf s < idx := by
            by_contra hge
            have hle : L[idx]'hidx ≤ L[L.idxOf s]'his := by
              rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
              · simp [heq]
              · exact le_of_lt (List.pairwise_iff_getElem.mp hpw idx (L.idxOf s) hidx his hlt)
            rw [List.getElem_idxOf his] at hle
            exact not_le_of_gt hs.1 hle
          exact ⟨⟨L.idxOf s, his_lt⟩, Finset.mem_univ _, List.getElem_idxOf his⟩
      rw [← hcard_bij, Finset.card_fin]
    constructor
    · intro hget
      have hq : q < L.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hget
        cases hget
      rw [List.getElem?_eq_getElem hq] at hget
      have ht_eq : L[q]'hq = t := Option.some.inj hget
      refine ⟨(hmem t).mp (ht_eq ▸ List.getElem_mem hq), ?_⟩
      simpa only [ht_eq] using hcard_idx q hq
    · rintro ⟨ht_c, hrank⟩
      have hmem_t : t ∈ L := (hmem t).mpr ht_c
      have hidx_lt : L.idxOf t < L.length := List.idxOf_lt_length_iff.mpr hmem_t
      have hget_idx : L[L.idxOf t]'hidx_lt = t := List.getElem_idxOf hidx_lt
      have hcard := hcard_idx (L.idxOf t) hidx_lt
      rw [hget_idx] at hcard
      have hq_eq : q = L.idxOf t := by omega
      rw [hq_eq, List.getElem?_eq_getElem hidx_lt, hget_idx]

/-- First occurrence of `c` in `[lo, hi]` using `2` rank/select queries. -/
def firstCharRS {k : ℕ} {arr : Fin k → α} (rs : RankSelectDS arr) (c : α)
    (lo hi : Fin k) : Option (Fin k) :=
  let q := rs.rank c lo.1
  match rs.select c q with
  | some t => if t.1 ≤ hi.1 then some t else none
  | none => none

/-- Last occurrence of `c` in `[lo, hi]` using `3` rank/select queries. -/
def lastCharRS {k : ℕ} {arr : Fin k → α} (rs : RankSelectDS arr) (c : α)
    (lo hi : Fin k) : Option (Fin k) :=
  let qLo := rs.rank c lo.1
  let qHi := rs.rank c (hi.1 + 1)
  if qLo < qHi then rs.select c (qHi - 1) else none

private theorem rank_mono {k : ℕ} {arr : Fin k → α} (rs : RankSelectDS arr) (c : α)
    {a b : ℕ} (hab : a ≤ b) : rs.rank c a ≤ rs.rank c b := by
  rw [rs.rank_spec, rs.rank_spec]
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 hab, ht.2⟩

private theorem rank_strict_of_eq {k : ℕ} {arr : Fin k → α} (rs : RankSelectDS arr) {c : α}
    {t : Fin k} (ht : arr t = c) {b : ℕ} (htb : t.1 < b) :
    rs.rank c t.1 + 1 ≤ rs.rank c b := by
  rw [rs.rank_spec, rs.rank_spec]
  let A := Finset.univ.filter fun s : Fin k => s.1 < t.1 ∧ arr s = c
  let B := Finset.univ.filter fun s : Fin k => s.1 < b ∧ arr s = c
  have hsub : insert t A ⊆ B := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hsA
    · simp [B, htb, ht]
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hsA ⊢
      exact ⟨lt_trans hsA.1 htb, hsA.2⟩
  have hnot : t ∉ A := by simp [A]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  exact hcard

private theorem exists_select_of_lt_rank {k : ℕ} {arr : Fin k → α} (rs : RankSelectDS arr)
    (c : α) {q : ℕ} (hq : q < rs.rank c k) : ∃ t : Fin k, rs.select c q = some t := by
  let S := Finset.univ.filter fun t : Fin k => arr t = c
  have hScard : S.card = rs.rank c k := by
    rw [rs.rank_spec]
    congr 1; ext t; simp [S]
  let L := S.sort (· ≤ ·)
  have hLlen : L.length = S.card := Finset.length_sort _
  have hq' : q < L.length := by omega
  let t := L[q]'hq'
  have ht_mem : t ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hq')
  have ht_c : arr t = c := (Finset.mem_filter.mp ht_mem).2
  have hpw : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp
      fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hrank : rs.rank c t.1 = q := by
    rw [rs.rank_spec]
    have hbij : (Finset.univ : Finset (Fin q)).card =
        (Finset.univ.filter fun s : Fin k => s.1 < t.1 ∧ arr s = c).card := by
      refine Finset.card_bij (fun (u : Fin q) _ => L[u.1]'(lt_trans u.2 hq')) ?_ ?_ ?_
      · intro u _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : L[u.1]'(lt_trans u.2 hq') < t :=
          List.pairwise_iff_getElem.mp hpw u.1 q (lt_trans u.2 hq') hq' u.2
        have hm := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (lt_trans u.2 hq'))
        exact ⟨hlt, (Finset.mem_filter.mp hm).2⟩
      · intro u₁ _ u₂ _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp heq)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hms : s ∈ L :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hms
        have hidx_lt : idx < q := by
          by_contra hge
          have hle : t ≤ L[idx]'hidx := by
            rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
            · simp [t, heq]
            · exact le_of_lt (List.pairwise_iff_getElem.mp hpw q idx hq' hidx hlt)
          exact not_le_of_gt hs.1 hle
        exact ⟨⟨idx, hidx_lt⟩, Finset.mem_univ _, rfl⟩
    rw [← hbij, Finset.card_fin]
  exact ⟨t, (rs.select_spec c q t).mpr ⟨ht_c, hrank⟩⟩

theorem firstCharRS_spec {k : ℕ} {arr : Fin k → α} (rs : RankSelectDS arr) (c : α)
    (lo hi : Fin k) :
    match firstCharRS rs c lo hi with
    | none => ∀ t : Fin k, lo.1 ≤ t.1 → t.1 ≤ hi.1 → arr t ≠ c
    | some t => lo.1 ≤ t.1 ∧ t.1 ≤ hi.1 ∧ arr t = c ∧
        ∀ s : Fin k, lo.1 ≤ s.1 → s.1 < t.1 → arr s ≠ c := by
  rw [firstCharRS]
  cases hsel : rs.select c (rs.rank c lo.1) with
  | none =>
    intro t ht1 _ htc
    have hlt : rs.rank c lo.1 < rs.rank c k :=
      lt_of_le_of_lt (rank_mono rs c ht1) (rank_strict_of_eq rs htc t.2)
    obtain ⟨u, hu⟩ := exists_select_of_lt_rank rs c hlt
    rw [hsel] at hu; cases hu
  | some t =>
    obtain ⟨htc, hrank⟩ := (rs.select_spec c _ t).mp hsel
    have ht_ge : lo.1 ≤ t.1 := by
      by_contra hlt
      have := rank_strict_of_eq rs htc (not_le.mp hlt)
      omega
    by_cases hle : t.1 ≤ hi.1
    · simp only [hle, ↓reduceIte]
      refine ⟨ht_ge, trivial, htc, fun s hs1 hs2 hsc => ?_⟩
      have h1 := rank_mono rs c hs1
      have h2 := rank_strict_of_eq rs hsc hs2
      omega
    · simp only [hle, ↓reduceIte]
      intro s hs1 hs2 hsc
      have h1 := rank_mono rs c hs1
      have h2 := rank_strict_of_eq rs hsc (by omega : s.1 < t.1)
      omega

theorem lastCharRS_spec {k : ℕ} {arr : Fin k → α} (rs : RankSelectDS arr) (c : α)
    (lo hi : Fin k) :
    match lastCharRS rs c lo hi with
    | none => ∀ t : Fin k, lo.1 ≤ t.1 → t.1 ≤ hi.1 → arr t ≠ c
    | some t => lo.1 ≤ t.1 ∧ t.1 ≤ hi.1 ∧ arr t = c ∧
        ∀ s : Fin k, t.1 < s.1 → s.1 ≤ hi.1 → arr s ≠ c := by
  rw [lastCharRS]
  by_cases hlt : rs.rank c lo.1 < rs.rank c (hi.1 + 1)
  · simp only [hlt, ↓reduceIte]
    have hq_lt : rs.rank c (hi.1 + 1) - 1 < rs.rank c k := by
      have hle := rank_mono rs c (show hi.1 + 1 ≤ k by omega)
      omega
    obtain ⟨t, ht⟩ := exists_select_of_lt_rank rs c hq_lt
    rw [ht]
    obtain ⟨htc, hrank⟩ := (rs.select_spec c _ t).mp ht
    have ht_ge : lo.1 ≤ t.1 := by
      by_contra hlt'
      have := rank_strict_of_eq rs htc (not_le.mp hlt')
      omega
    have ht_le : t.1 ≤ hi.1 := by
      by_contra hgt
      have hle := rank_mono rs c (show hi.1 + 1 ≤ t.1 by omega)
      omega
    refine ⟨ht_ge, ht_le, htc, fun s hs1 hs2 hsc => ?_⟩
    have h1 := rank_strict_of_eq rs htc hs1
    have h2 := rank_strict_of_eq rs hsc (show s.1 < hi.1 + 1 by omega)
    omega
  · simp only [hlt, ↓reduceIte]
    intro t ht1 ht2 htc
    have h1 := rank_mono rs c ht1
    have h2 := rank_strict_of_eq rs htc (show t.1 < hi.1 + 1 by omega)
    omega

/-- **Section 3.2.1 Algorithm 2 (`O(t_RS)` balanced `sa_lcp`-interval extension)**:
extends a balanced `sa_lcp`-interval of `Q` to `c :: Q` using a rank-select structure `rs` on
`idx.lFirst`, returning `(Option (SaLcpInterval idx), steps)` (`main.tex:266-273`). -/
def extendSaLcpWithRankSelect {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst)
    (iv : SaLcpInterval idx) (c : α) : Option (SaLcpInterval idx) × ℕ :=
  let s1 := 2 * rs.queryTime
  match firstCharRS rs c iv.i iv.k with
  | none => (none, s1)
  | some iHat =>
    let s2 := 3 * rs.queryTime
    match lastCharRS rs c iv.i iv.k with
    | none => (none, s1 + s2)
    | some kHat =>
      if idx.lFirst iv.j = c then
        let (iv', sm) := buildExtendedSaLcp idx iv c iHat kHat (.succ iHat)
        (some iv', s1 + s2 + sm)
      else
        let predOpt :=
          if hj : iv.i.1 < iv.j.1 then
            lastCharRS rs c iv.i ⟨iv.j.1 - 1, by omega⟩
          else none
        let s3 := 3 * rs.queryTime
        match predOpt with
        | some jHat =>
          let (iv', sm) := buildExtendedSaLcp idx iv c iHat kHat (.pred jHat)
          (some iv', s1 + s2 + s3 + sm)
        | none =>
          let succOpt :=
            if hj : iv.j.1 < iv.k.1 then
              firstCharRS rs c ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k
            else none
          let s4 := 2 * rs.queryTime
          match succOpt with
          | some jHat =>
            let (iv', sm) := buildExtendedSaLcp idx iv c iHat kHat (.succ jHat)
            (some iv', s1 + s2 + s3 + s4 + sm)
          | none => (none, s1 + s2 + s3 + s4)

/-- **Correctness and `O(t_RS)` time bound of `extendSaLcpWithRankSelect`** (`main.tex:266-273`):
returns `some iv'` valid for `c :: Q` iff `c :: Q` occurs in `T`, using at most
`10 * rs.queryTime + 12` steps (`O(log log_w σ)` when `rs.queryTime = O(log log_w σ)`). -/
theorem extendSaLcpWithRankSelect_spec {T : List α} {hT : IsSentinelTerminated T}
    (idx : OptBWTRL T hT) (rs : RankSelectDS idx.lFirst)
    {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q)
    {c : α} (hc : c ≠ sentinelChar T hT) :
    let res := extendSaLcpWithRankSelect idx rs iv c
    (match res.1 with
      | none => ∀ r' < T.length, ¬ (c :: Q <+: T.drop (saVal T r'))
      | some iv' => iv'.Valid idx (c :: Q)) ∧
      res.2 ≤ 10 * rs.queryTime + 12 := by
  have hij : iv.i.1 ≤ iv.j.1 := h.i_le_j
  have hjk : iv.j.1 ≤ iv.k.1 := h.j_le_k
  have h1 := firstCharRS_spec rs c iv.i iv.k
  have h2 := lastCharRS_spec rs c iv.i iv.k
  dsimp only [extendSaLcpWithRankSelect]
  cases hiOpt : firstCharRS rs c iv.i iv.k with
  | none =>
    rw [hiOpt] at h1
    exact ⟨no_occurrence_of_no_char h hc h1, by dsimp only; omega⟩
  | some iHat =>
    rw [hiOpt] at h1
    dsimp only
    cases hkOpt : lastCharRS rs c iv.i iv.k with
    | none =>
      rw [hkOpt] at h2
      exact (h2 iHat h1.1 h1.2.1 h1.2.2.1).elim
    | some kHat =>
      rw [hkOpt] at h2
      dsimp only
      by_cases hjc : idx.lFirst iv.j = c
      · simp only [hjc, ↓reduceIte]
        have hb := buildExtendedSaLcp_spec h hc h1 h2 (mid := .succ iHat)
          (fun hne => (hne hjc).elim)
        dsimp only at hb
        exact ⟨hb.1, by omega⟩
      · simp only [hjc, ↓reduceIte]
        by_cases hij_lt : iv.i.1 < iv.j.1
        · simp only [hij_lt, ↓reduceDIte]
          have h3 := lastCharRS_spec rs c iv.i ⟨iv.j.1 - 1, by omega⟩
          cases hpOpt : lastCharRS rs c iv.i ⟨iv.j.1 - 1, by omega⟩ with
          | some jHat =>
            rw [hpOpt] at h3
            dsimp only
            have hb := buildExtendedSaLcp_spec h hc h1 h2 (mid := .pred jHat)
              (fun _ => ⟨h3.1, by have := h3.2.1; dsimp only at this; omega, h3.2.2.1⟩)
            dsimp only at hb
            exact ⟨hb.1, by omega⟩
          | none =>
            rw [hpOpt] at h3
            dsimp only
            by_cases hjk_lt : iv.j.1 < iv.k.1
            · simp only [hjk_lt, ↓reduceDIte]
              have h4 := firstCharRS_spec rs c ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k
              cases hsOpt : firstCharRS rs c ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k with
              | some jHat =>
                rw [hsOpt] at h4
                dsimp only
                have hb := buildExtendedSaLcp_spec h hc h1 h2 (mid := .succ jHat)
                  (fun _ => ⟨by have := h4.1; dsimp only at this; omega, h4.2.1, h4.2.2.1⟩)
                dsimp only at hb
                exact ⟨hb.1, by omega⟩
              | none =>
                rw [hsOpt] at h4
                exfalso
                rcases lt_trichotomy iHat.1 iv.j.1 with hlt | heq | hgt
                · exact h3 iHat h1.1 (by dsimp only; omega) h1.2.2.1
                · exact hjc (Fin.ext heq ▸ h1.2.2.1)
                · exact h4 iHat (by dsimp only; omega) h1.2.1 h1.2.2.1
            · exfalso
              have hj_eq_k : iv.j = iv.k := Fin.ext (by omega)
              rcases lt_or_eq_of_le (hj_eq_k ▸ h1.2.1) with hlt | heq
              · exact h3 iHat h1.1 (by dsimp only; omega) h1.2.2.1
              · exact hjc (Fin.ext heq ▸ h1.2.2.1)
        · simp only [hij_lt, ↓reduceDIte]
          have hi_eq_j : iv.i = iv.j := Fin.ext (by omega)
          by_cases hjk_lt : iv.j.1 < iv.k.1
          · simp only [hjk_lt, ↓reduceDIte]
            have h4 := firstCharRS_spec rs c ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k
            cases hsOpt : firstCharRS rs c ⟨iv.j.1 + 1, by have := iv.k.2; omega⟩ iv.k with
            | some jHat =>
              rw [hsOpt] at h4
              dsimp only
              have hb := buildExtendedSaLcp_spec h hc h1 h2 (mid := .succ jHat)
                (fun _ => ⟨by have := h4.1; dsimp only at this; omega, h4.2.1, h4.2.2.1⟩)
              dsimp only at hb
              exact ⟨hb.1, by omega⟩
            | none =>
              rw [hsOpt] at h4
              exfalso
              rcases eq_or_lt_of_le (hi_eq_j ▸ h1.1) with heq | hgt
              · exact hjc (Fin.ext heq.symm ▸ h1.2.2.1)
              · exact h4 iHat (by dsimp only; omega) h1.2.1 h1.2.2.1
          · exfalso
            have hiHat_eq : iHat = iv.j := Fin.ext (by have := h1.1; have := h1.2.1; omega)
            exact hjc (hiHat_eq ▸ h1.2.2.1)

end RankSelect

end Papers.arxiv_2505_15698
