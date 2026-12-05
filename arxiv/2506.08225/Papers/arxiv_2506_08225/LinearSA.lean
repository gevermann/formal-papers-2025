module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Francisco Olivares, Nicola
   Prezza, "Testing Suffixient Sets", arXiv:2506.08225, https://arxiv.org/abs/2506.08225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08225.DC3Helpers

/-!
# Linear-Time and Linear-Space Suffix Array Construction (DC3 / Skew Algorithm)

This module implements and verifies the linear-time, linear-space DC3 (Difference Cover Modulo 3 /
Skew) suffix array construction algorithm of Kärkkäinen and Sanders (`ICALP 2003` / `JACM 2006`)
in `TimeM ResourceCost`.

## Main definitions

* `dc3M`: computes the suffix array of an integer string `s : List ℕ` over `[0, K)` in
  `O(|s| + K)` time and `O(|s| + K)` words.
* `saRevM`: computes `saRev T` for `T : List (Fin σ)` in `O(|T| + σ)` time and words.

## Main results

* `isSuffixArray_dc3M` and `ret_dc3M_eq_suffixArray`: `(dc3M s K).ret` satisfies `IsSuffixArray s`
  and equals `Cslib.Algorithms.Lean.SuffixArray.suffixArray s`.
* `time_dc3M_le` and `words_dc3M_le`: linear time (`≤ 115 * s.length + 8 * K + 1`) and linear
  space (`≤ 90 * s.length + 4 * K + 1`) bounds.
* `ret_saRevM_eq_saRev`, `time_saRevM_le`, `words_saRevM_le`: verified linear-time and linear-space
  computation of `saRev T` for `T : List (Fin σ)`.
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.SuffixArray
open DC3

/-! ## The DC3 / Skew Algorithm (`dc3M`) -/

private theorem cons_lt_cons_iff {α : Type*} [LinearOrder α] {a b : α} {u v : List α} :
    a :: u < b :: v ↔ a < b ∨ (a = b ∧ u < v) := by
  constructor
  · intro h; cases h with
    | rel hlt => exact Or.inl hlt
    | cons hlt => exact Or.inr ⟨rfl, hlt⟩
  · rintro (hlt | ⟨rfl, hlt⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons hlt

private theorem n12_lt_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (n + 2) / 3 + n / 3 < n := by omega

/-- Linear-time, linear-space DC3 (Skew) suffix array construction for an integer string
`s : List ℕ` over `[0, K)`. Runs in `O(|s| + K)` time and `O(|s| + K)` words. -/
def dc3M (s : List ℕ) (K : ℕ) : TimeM ResourceCost (List ℕ) :=
  if hsmall : s.length ≤ 4 then
    smallSortM s
  else do
    let n := s.length
    let arr := s.toArray
    let n0 := (n + 2) / 3
    let n2 := n / 3
    let n12 := n0 + n2
    -- Step 1: enumerate mod-1 and mod-2 positions (`n12` total, including dummy `n` if `n % 3 = 1`)
    tickCost (n12 + 1) (n12 + 1)
    let s12Pos := (List.range n0).map (fun k ↦ 3 * k + 1) ++
      (List.range n2).map (fun k ↦ 3 * k + 2)
    -- Step 2: 3-pass LSD radix sort of mod-1/2 triples
    let r2 ← countingSortM s12Pos (fun p ↦ charAt arr (p + 2)) (K + 1)
    let r1 ← countingSortM r2 (fun p ↦ charAt arr (p + 1)) (K + 1)
    let r0 ← countingSortM r1 (fun p ↦ charAt arr p) (K + 1)
    -- Step 3: assign lexicographic names `0 .. nameCnt - 1`
    tickCost (n12 + 1) (n12 + 1)
    let (s12Arr, nameCnt) ← assignNamesGoM arr n0 r0 none 0 (Array.replicate n12 0)
    -- Step 4: sort mod-1/2 suffixes (recurse iff names are not yet unique)
    let sa12 ←
      if nameCnt < n12 then do
        let s12List := s12Arr.toList.take n12
        have _hlt : s12List.length < s.length :=
          lt_of_le_of_lt (List.length_take_le _ _) (n12_lt_of_five_le (by omega))
        let sa12Idx ← dc3M s12List nameCnt
        tickCost (n12 + 1) (n12 + 1)
        pure (sa12Idx.map (pos12 n0))
      else
        pure r0
    -- Step 5: filter out dummy `n` (if present) and scatter `rank12` (`1`-based; `0` for `≥ n`)
    tickCost (n12 + 1) (n12 + 1)
    let sa12Real := sa12.filter (fun p ↦ decide (p < n))
    tickCost (n + 4) (n + 4)
    let rank12 ← fillRank12GoM sa12Real 1 (Array.replicate (n + 3) 0)
    -- Step 6: derive and radix-sort mod-0 positions
    tickCost (n12 + 1) (n0 + 1)
    let s0From12 := (sa12.filter (fun p ↦ p % 3 == 1)).map (fun p ↦ p - 1)
    let sa0 ← countingSortM s0From12 (fun i ↦ charAt arr i) (K + 1)
    -- Step 7: O(1)-comparison merge of `sa0` and `sa12Real`
    let cmp012 : ℕ → ℕ → Bool := fun i j ↦
      if j % 3 = 1 then
        decide (charAt arr i < charAt arr j ∨
          (charAt arr i = charAt arr j ∧ rank12.getD (i + 1) 0 < rank12.getD (j + 1) 0))
      else
        decide (charAt arr i < charAt arr j ∨
          (charAt arr i = charAt arr j ∧
            (charAt arr (i + 1) < charAt arr (j + 1) ∨
              (charAt arr (i + 1) = charAt arr (j + 1) ∧
                rank12.getD (i + 2) 0 < rank12.getD (j + 2) 0))))
    mergeM cmp012 sa0 sa12Real
termination_by s.length

/-! ## Correctness of `dc3M` -/

private theorem perm_s12Pos (n : ℕ) :
    let n0 := (n + 2) / 3
    let n2 := n / 3
    let s12Pos := (List.range n0).map (fun k ↦ 3 * k + 1) ++
      (List.range n2).map (fun k ↦ 3 * k + 2)
    s12Pos.Nodup ∧
    (∀ p ∈ s12Pos, (p % 3 = 1 ∧ p / 3 < n0) ∨ (p % 3 = 2 ∧ p / 3 < n2)) ∧
    (∀ p, p ∈ s12Pos ↔
      (p < n ∧ p % 3 ≠ 0) ∨ (n % 3 = 1 ∧ p = n)) := by
  dsimp only
  set n0 := (n + 2) / 3
  set n2 := n / 3
  have hnd1 : ((List.range n0).map (fun k ↦ 3 * k + 1)).Nodup :=
    List.nodup_range.map (fun _ _ h ↦ by omega)
  have hnd2 : ((List.range n2).map (fun k ↦ 3 * k + 2)).Nodup :=
    List.nodup_range.map (fun _ _ h ↦ by omega)
  refine ⟨List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb heq ↦ by
      simp only [List.mem_map, List.mem_range] at ha hb
      obtain ⟨k₁, _, rfl⟩ := ha; obtain ⟨k₂, _, rfl⟩ := hb; omega⟩,
    fun p hp ↦ ?_, fun p ↦ ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · simp only [List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · by_cases hlt : 3 * k + 1 < n
        · exact Or.inl ⟨hlt, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
    · rintro (⟨hlt, hmod⟩ | ⟨hmod, rfl⟩)
      · rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h1 | h2
        · exact Or.inl ⟨p / 3, by omega, by omega⟩
        · exact Or.inr ⟨p / 3, by omega, by omega⟩
      · exact Or.inl ⟨p / 3, by omega, by omega⟩

private theorem perm_range_split (n : ℕ) {s0 s12r : List ℕ}
    (hs0_nd : s0.Nodup) (hs12_nd : s12r.Nodup)
    (hs0_mem : ∀ p, p ∈ s0 ↔ p < n ∧ p % 3 = 0)
    (hs12_mem : ∀ p, p ∈ s12r ↔ p < n ∧ p % 3 ≠ 0) :
    (s0 ++ s12r).Perm (List.range n) := by
  have hnd : (s0 ++ s12r).Nodup :=
    List.nodup_append.mpr ⟨hs0_nd, hs12_nd, fun a ha b hb heq ↦ by
      subst heq; exact ((hs12_mem a).mp hb).2 ((hs0_mem a).mp ha).2⟩
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun p ↦ ?_
  rw [List.mem_append, hs0_mem, hs12_mem, List.mem_range]
  by_cases h : p % 3 = 0 <;> tauto

/-- **Correctness of DC3**: for any integer list `s : List ℕ` with all entries `< K`,
`(dc3M s K).ret` is the suffix array of `s`. -/
theorem isSuffixArray_dc3M (s : List ℕ) (K : ℕ) (hK : ∀ c ∈ s, c < K) :
    IsSuffixArray s (dc3M s K).ret := by
  induction hn_strong : s.length using Nat.strong_induction_on generalizing s K with
  | ind n ih =>
    rw [dc3M]
    split_ifs with hsmall
    · exact isSuffixArray_smallSortM s
    · subst hn_strong
      have hn5 : 5 ≤ s.length := by omega
      set arr := s.toArray
      set n0 := (s.length + 2) / 3
      set n2 := s.length / 3
      set n12 := n0 + n2
      set s12Pos := (List.range n0).map (fun k ↦ 3 * k + 1) ++
        (List.range n2).map (fun k ↦ 3 * k + 2)
      have hKarr : ∀ c ∈ arr.toList, c < K := by simpa [arr] using hK
      have ⟨hs12_nd, hs12_div, hs12_mem⟩ := perm_s12Pos s.length
      have hs12_len : s12Pos.length = n12 := by simp [s12Pos, n12]
      -- Step 2: 3-pass radix sort correctness
      set r2 := (countingSortM s12Pos (fun p ↦ charAt arr (p + 2)) (K + 1)).ret
      set r1 := (countingSortM r2 (fun p ↦ charAt arr (p + 1)) (K + 1)).ret
      set r0 := (countingSortM r1 (fun p ↦ charAt arr p) (K + 1)).ret
      have hr2_perm : r2.Perm s12Pos := countingSortM_perm fun p _ ↦ charAt_lt arr hKarr (p + 2)
      have hr1_perm : r1.Perm r2 := countingSortM_perm fun p _ ↦ charAt_lt arr hKarr (p + 1)
      have hr0_perm : r0.Perm r1 := countingSortM_perm fun p _ ↦ charAt_lt arr hKarr p
      have hr0_s12 : r0.Perm s12Pos := (hr0_perm.trans hr1_perm).trans hr2_perm
      have hr0_pw : r0.Pairwise (fun a b ↦ tripleLt arr a b ∨ tripleEq arr a b) := by
        have hp2 : r2.Pairwise (fun a b ↦ charAt arr (a + 2) ≤ charAt arr (b + 2)) :=
          countingSortM_pairwise_le s12Pos _ (K + 1)
        have hp1 := countingSortM_stable_pairwise hp2 (fun p ↦ charAt arr (p + 1)) (K + 1)
        have hp0 := countingSortM_stable_pairwise hp1 (fun p ↦ charAt arr p) (K + 1)
        exact hp0.imp fun {a b} h ↦ by unfold tripleLt tripleEq; omega
      -- Step 3: naming correctness
      set namRes := (assignNamesGoM arr n0 r0 none 0 (Array.replicate n12 0)).ret
      have hnam_sz : namRes.1.size = n12 := by
        rw [size_assignNamesGoM, Array.size_replicate]
      have hr0_idx_nd : (r0.map (idx12 n0)).Nodup := by
        have hnd0 : r0.Nodup := hr0_s12.nodup_iff.mpr hs12_nd
        rw [List.nodup_map_iff_inj_on hnd0]
        intro a ha b hb heq
        have ha' := hs12_div a (hr0_s12.mem_iff.mp ha)
        have hb' := hs12_div b (hr0_s12.mem_iff.mp hb)
        rw [← pos12_idx12 ha', ← pos12_idx12 hb', heq]
      have hr0_idx_lt : ∀ p ∈ r0, idx12 n0 p < (Array.replicate n12 0).size := fun p hp ↦ by
        rw [Array.size_replicate]; exact idx12_lt (hs12_div p (hr0_s12.mem_iff.mp hp))
      have ⟨hnam_lt, hnam_ord, hnam_strict⟩ := assignNamesGoM_spec arr n0 r0 none 0
        (Array.replicate n12 0) hr0_idx_nd hr0_idx_lt hr0_pw (fun _ h ↦ nomatch h)
      -- Step 4: `sa12` correctness (`Perm s12Pos` and strictly sorted by `s.drop`)
      set sa12 : List ℕ :=
        if namRes.2 < n12 then
          ((dc3M namRes.1.toList namRes.2).ret).map (pos12 n0)
        else r0
      have hsa12_spec : sa12.Perm s12Pos ∧ sa12.Pairwise (fun a b ↦ s.drop a < s.drop b) := by
        dsimp only [sa12]
        split_ifs with hrec
        · have hlt_n : namRes.1.toList.length < s.length := by
            rw [Array.length_toList, hnam_sz]; exact n12_lt_of_five_le hn5
          have hmem_s12 : ∀ j < n12, pos12 n0 j ∈ r0 := fun j hj ↦ by
            rw [hr0_s12.mem_iff]
            have h1 : pos12 n0 j ∈ s12Pos := by
              simp only [s12Pos, List.mem_append, List.mem_map, List.mem_range, pos12]
              split_ifs with h
              · exact Or.inl ⟨j, h, rfl⟩
              · exact Or.inr ⟨j - n0, by omega, rfl⟩
            exact h1
          have hK12 : ∀ c ∈ namRes.1.toList, c < namRes.2 := by
            intro c hc
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
            rw [Array.length_toList, hnam_sz] at hj
            rw [Array.getElem_toList]
            have hp_in := hmem_s12 j hj
            have hidx := idx12_pos12 n0 j
            have := (hnam_lt (pos12 n0 j) hp_in).2
            simpa only [hidx] using this
          have hsa_rec : IsSuffixArray namRes.1.toList (dc3M namRes.1.toList namRes.2).ret :=
            ih namRes.1.toList.length hlt_n namRes.1.toList namRes.2 hK12 rfl
          have hs12_ord : ∀ j₁ < n12, ∀ j₂ < n12,
              namRes.1.toList.drop j₁ < namRes.1.toList.drop j₂ ↔
                s.drop (pos12 n0 j₁) < s.drop (pos12 n0 j₂) := by
            intro j₁ hj₁ j₂ hj₂
            suffices h : ∀ d j₁ j₂, n12 - j₁ = d → j₁ < n12 → j₂ < n12 →
                (namRes.1.toList.drop j₁ < namRes.1.toList.drop j₂ ↔
                  s.drop (pos12 n0 j₁) < s.drop (pos12 n0 j₂)) from
              h (n12 - j₁) j₁ j₂ rfl hj₁ hj₂
            intro d
            induction d using Nat.strong_induction_on with
            | ind d ihd =>
              intro a b hd ha hb
              have ha' : a < namRes.1.toList.length := by
                rw [Array.length_toList, hnam_sz]; exact ha
              have hb' : b < namRes.1.toList.length := by
                rw [Array.length_toList, hnam_sz]; exact hb
              rw [List.drop_eq_getElem_cons ha', List.drop_eq_getElem_cons hb', cons_lt_cons_iff]
              have hpa_in := hmem_s12 a ha
              have hpb_in := hmem_s12 b hb
              have hia := idx12_pos12 n0 a
              have hib := idx12_pos12 n0 b
              have hga : namRes.1.toList[a] = namRes.1[idx12 n0 (pos12 n0 a)]'(by
                  rw [hnam_sz, hia]; exact ha) := by simp [hia]
              have hgb : namRes.1.toList[b] = namRes.1[idx12 n0 (pos12 n0 b)]'(by
                  rw [hnam_sz, hib]; exact hb) := by simp [hib]
              have hord_ab := hnam_ord (pos12 n0 a) hpa_in (pos12 n0 b) hpb_in
              have hord_ba := hnam_ord (pos12 n0 b) hpb_in (pos12 n0 a) hpa_in
              have htri : tripleLt arr (pos12 n0 a) (pos12 n0 b) ∨
                  tripleEq arr (pos12 n0 a) (pos12 n0 b) ∨
                  tripleLt arr (pos12 n0 b) (pos12 n0 a) := by
                unfold tripleLt tripleEq; omega
              rcases htri with hlt_ab | heq_ab | hlt_ba
              · have hclt : namRes.1.toList[a] < namRes.1.toList[b] := by
                  rw [hga, hgb]; exact hord_ab.1 hlt_ab
                have hslt : s.drop (pos12 n0 a) < s.drop (pos12 n0 b) :=
                  by simpa [arr] using drop_lt_of_tripleLt arr hlt_ab
                exact ⟨fun _ ↦ hslt, fun _ ↦ Or.inl hclt⟩
              · have hceq : namRes.1.toList[a] = namRes.1.toList[b] := by
                  rw [hga, hgb]; exact hord_ab.2 heq_ab
                simp only [hceq, lt_self_iff_false, false_or, true_and]
                have hdrop3 : s.drop (pos12 n0 a) < s.drop (pos12 n0 b) ↔
                    s.drop (pos12 n0 a + 3) < s.drop (pos12 n0 b + 3) := by
                  simpa [arr] using drop_lt_iff_drop_add_three_of_tripleEq arr heq_ab
                rw [hdrop3]
                by_cases hab : a = b
                · subst hab; simp
                · have hpne : pos12 n0 a ≠ pos12 n0 b := fun h ↦ hab (pos12_injective n0 h)
                  have ⟨ha2, hb2⟩ := add_two_lt_of_tripleEq_ne arr
                    (by simpa [arr] using pos12_le ha) (by simpa [arr] using pos12_le hb)
                    hpne heq_ab
                  simp only [arr, List.size_toArray] at ha2 hb2
                  rcases pos12_succ ha ha2 with ⟨ha1, hpa1⟩ | ⟨ha1, hpa1⟩ <;>
                    rcases pos12_succ hb hb2 with ⟨hb1, hpb1⟩ | ⟨hb1, hpb1⟩
                  · change pos12 n0 (a + 1) = pos12 n0 a + 3 at hpa1
                    change pos12 n0 (b + 1) = pos12 n0 b + 3 at hpb1
                    rw [← hpa1, ← hpb1]
                    exact ihd (n12 - (a + 1)) (by omega) (a + 1) (b + 1) rfl ha1 hb1
                  · change pos12 n0 b + 3 = s.length at hpb1
                    have hdb : namRes.1.toList.drop (b + 1) = [] :=
                      List.drop_of_length_le (by rw [Array.length_toList, hnam_sz]; omega)
                    have hdsb : s.drop (pos12 n0 b + 3) = [] :=
                      List.drop_of_length_le (by omega)
                    have hda : namRes.1.toList.drop (a + 1) ≠ [] := by
                      intro h
                      have := congrArg List.length h
                      simp only [List.length_drop, List.length_nil, Array.length_toList,
                        hnam_sz] at this
                      omega
                    rw [hdb, hdsb]
                    have h1 : ¬ namRes.1.toList.drop (a + 1) < [] := by
                      cases hq : namRes.1.toList.drop (a + 1) with
                      | nil => exact absurd hq hda
                      | cons _ _ => intro hc; cases hc
                    have h2 : ¬ s.drop (pos12 n0 a + 3) < [] := by
                      cases hq : s.drop (pos12 n0 a + 3) with
                      | nil => simp
                      | cons _ _ => intro hc; cases hc
                    exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
                  · change pos12 n0 a + 3 = s.length at hpa1
                    change pos12 n0 (b + 1) = pos12 n0 b + 3 at hpb1
                    have hda : namRes.1.toList.drop (a + 1) = [] :=
                      List.drop_of_length_le (by rw [Array.length_toList, hnam_sz]; omega)
                    have hdsa : s.drop (pos12 n0 a + 3) = [] :=
                      List.drop_of_length_le (by omega)
                    have hdb : b + 1 < namRes.1.toList.length := by
                      rw [Array.length_toList, hnam_sz]; exact hb1
                    have hmod2 : s.length % 3 = 2 := by
                      have : pos12 n0 a = 3 * (a - n0) + 2 := by
                        unfold pos12; simp only [show ¬ a < n0 by omega, ↓reduceIte]
                      omega
                    have hpb3_lt : pos12 n0 b + 3 < s.length := by
                      rw [← hpb1]; unfold pos12; split_ifs <;> omega
                    rw [hda, hdsa, List.drop_eq_getElem_cons hdb, List.drop_eq_getElem_cons hpb3_lt]
                    exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ List.Lex.nil⟩
                  · omega
              · have hcgt : namRes.1.toList[b] < namRes.1.toList[a] := by
                  rw [hga, hgb]; exact hord_ba.1 hlt_ba
                have hsgt : s.drop (pos12 n0 b) < s.drop (pos12 n0 a) :=
                  by simpa [arr] using drop_lt_of_tripleLt arr hlt_ba
                constructor
                · rintro (h | ⟨h, _⟩) <;> omega
                · intro h; exact absurd (lt_trans h hsgt) (lt_irrefl _)
          constructor
          · have hperm_idx : (dc3M namRes.1.toList namRes.2).ret.Perm (List.range n12) := by
              simpa only [Array.length_toList, hnam_sz] using hsa_rec.perm
            have hmap_range : (List.range n12).map (pos12 n0) = s12Pos := by
              refine List.ext_getElem (by simp [s12Pos, n12]) fun i hi1 hi2 ↦ ?_
              rw [List.getElem_map, List.getElem_range]
              simp only [s12Pos, List.getElem_append, List.length_map, List.length_range, pos12]
              split_ifs <;> simp
            rw [← hmap_range]
            exact hperm_idx.map (pos12 n0)
          · rw [List.pairwise_map]
            refine List.Pairwise.imp_of_mem (fun {a b} ha hb hlt ↦ ?_) hsa_rec.sorted
            have ha' : a < n12 := by
              have := hsa_rec.mem_iff.mp ha; rwa [Array.length_toList, hnam_sz] at this
            have hb' : b < n12 := by
              have := hsa_rec.mem_iff.mp hb; rwa [Array.length_toList, hnam_sz] at this
            exact (hs12_ord a ha' b hb').mp hlt
        · have hle_n12 := cnt_assignNamesGoM_le arr n0 r0 none 0 (Array.replicate n12 0)
          rw [hr0_s12.length_eq, hs12_len, Nat.zero_add] at hle_n12
          have heq_n12 : namRes.2 = 0 + r0.length := by
            rw [hr0_s12.length_eq, hs12_len]
            dsimp only [namRes] at hrec ⊢
            omega
          exact ⟨hr0_s12, (hnam_strict heq_n12).imp fun h ↦ by
            simpa [arr] using drop_lt_of_tripleLt arr h⟩
      -- Step 5: `sa12Real` & `rank12`
      set sa12Real := sa12.filter (fun p ↦ decide (p < s.length))
      have hsa12r_nd : sa12Real.Nodup := (hsa12_spec.1.nodup_iff.mpr hs12_nd).filter _
      have hs12_mem' : ∀ p, p ∈ s12Pos ↔
          (p < s.length ∧ p % 3 ≠ 0) ∨ (s.length % 3 = 1 ∧ p = s.length) := hs12_mem
      have hsa12r_mem : ∀ p, p ∈ sa12Real ↔ p < s.length ∧ p % 3 ≠ 0 := fun p ↦ by
        simp only [sa12Real, List.mem_filter, decide_eq_true_eq, hsa12_spec.1.mem_iff, hs12_mem']
        constructor
        · rintro ⟨(h | ⟨_, rfl⟩), hlt⟩
          · exact h
          · omega
        · rintro ⟨hlt, hmod⟩
          exact ⟨Or.inl ⟨hlt, hmod⟩, hlt⟩
      have hsa12r_pw : sa12Real.Pairwise (fun a b ↦ s.drop a < s.drop b) :=
        hsa12_spec.2.filter _
      set rank12 := (fillRank12GoM sa12Real 1 (Array.replicate (s.length + 3) 0)).ret
      have hrank12_lt : ∀ u v, (u ∈ sa12Real ∨ s.length ≤ u) → (v ∈ sa12Real ∨ s.length ≤ v) →
          (rank12.getD u 0 < rank12.getD v 0 ↔ s.drop u < s.drop v) := by
        have hzero : ∀ x, s.length ≤ x → rank12.getD x 0 = 0 := fun x hx ↦ by
          have hnot : x ∉ sa12Real := fun hm ↦ by have := ((hsa12r_mem x).mp hm).1; omega
          rw [show rank12 = _ from rfl, fillRank12GoM_getD_of_not_mem _ _ _ hnot]
          simp [Array.getD]
        have hpos : ∀ x, x ∈ sa12Real → ∃ k, ∃ hk : k < sa12Real.length,
            sa12Real[k] = x ∧ rank12.getD x 0 = 1 + k := fun x hx ↦ by
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
          refine ⟨k, hk, hget, ?_⟩
          rw [← hget]
          exact fillRank12GoM_getD_mem hsa12r_nd 1
            (fun p hp ↦ by rw [Array.size_replicate]; have := ((hsa12r_mem p).mp hp).1; omega) hk
        intro u v hu hv
        rcases hu with hu_in | hu_ge <;> rcases hv with hv_in | hv_ge
        · obtain ⟨ku, hku, hgu, hru⟩ := hpos u hu_in
          obtain ⟨kv, hkv, hgv, hrv⟩ := hpos v hv_in
          rw [hru, hrv]
          constructor
          · intro hlt
            rw [← hgu, ← hgv]
            exact List.pairwise_iff_getElem.mp hsa12r_pw ku kv hku hkv (by omega)
          · intro hlt
            by_contra hge
            push Not at hge
            rcases lt_or_eq_of_le (show kv ≤ ku by omega) with hgt | rfl
            · have h2 := List.pairwise_iff_getElem.mp hsa12r_pw kv ku hkv hku hgt
              rw [hgu, hgv] at h2
              exact lt_asymm hlt h2
            · rw [hgu] at hgv; rw [hgv] at hlt; exact lt_irrefl _ hlt
        · obtain ⟨ku, -, -, hru⟩ := hpos u hu_in
          rw [hru, hzero v hv_ge, List.drop_of_length_le hv_ge]
          have : ¬ s.drop u < [] := by
            have hu_lt := ((hsa12r_mem u).mp hu_in).1
            rw [List.drop_eq_getElem_cons hu_lt]; intro h; cases h
          exact ⟨fun h ↦ by omega, fun h ↦ absurd h this⟩
        · obtain ⟨kv, -, -, hrv⟩ := hpos v hv_in
          rw [hzero u hu_ge, hrv, List.drop_of_length_le hu_ge,
            List.drop_eq_getElem_cons ((hsa12r_mem v).mp hv_in).1]
          exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ by omega⟩
        · rw [hzero u hu_ge, hzero v hv_ge, List.drop_of_length_le hu_ge,
            List.drop_of_length_le hv_ge]
          simp
      -- Step 6: `sa0` correctness
      set s0From12 := (sa12.filter (fun p ↦ p % 3 == 1)).map (fun p ↦ p - 1)
      have hs0From12_nd : s0From12.Nodup := by
        have hnd1 := (hsa12_spec.1.nodup_iff.mpr hs12_nd).filter (fun p ↦ p % 3 == 1)
        rw [List.nodup_map_iff_inj_on hnd1]
        intro a ha b hb heq
        simp only [List.mem_filter, beq_iff_eq] at ha hb
        omega
      have hs0From12_mem : ∀ p, p ∈ s0From12 ↔ p < s.length ∧ p % 3 = 0 := fun p ↦ by
        simp only [s0From12, List.mem_map, List.mem_filter, beq_iff_eq, hsa12_spec.1.mem_iff,
          hs12_mem']
        constructor
        · rintro ⟨q, ⟨(⟨hlt, _⟩ | ⟨hmod, rfl⟩), hq1⟩, rfl⟩ <;> omega
        · rintro ⟨hlt, hmod⟩
          refine ⟨p + 1, ⟨?_, by omega⟩, by omega⟩
          by_cases h1 : p + 1 < s.length
          · exact Or.inl ⟨h1, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
      have hs0From12_pw : s0From12.Pairwise (fun a b ↦ s.drop (a + 1) < s.drop (b + 1)) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (fun {a b} ha hb hlt ↦ ?_) (hsa12_spec.2.filter _)
        simp only [List.mem_filter, beq_iff_eq] at ha hb
        have h1 : a - 1 + 1 = a := by omega
        have h2 : b - 1 + 1 = b := by omega
        rwa [h1, h2]
      set sa0 := (countingSortM s0From12 (fun i ↦ charAt arr i) (K + 1)).ret
      have hsa0_perm : sa0.Perm s0From12 := countingSortM_perm fun p _ ↦ charAt_lt arr hKarr p
      have hsa0_nd : sa0.Nodup := hsa0_perm.nodup_iff.mpr hs0From12_nd
      have hsa0_mem : ∀ p, p ∈ sa0 ↔ p < s.length ∧ p % 3 = 0 := fun p ↦ by
        rw [hsa0_perm.mem_iff, hs0From12_mem]
      have hsa0_pw : sa0.Pairwise (fun a b ↦ s.drop a < s.drop b) := by
        have hp := countingSortM_stable_pairwise hs0From12_pw (fun i ↦ charAt arr i) (K + 1)
        refine List.Pairwise.imp_of_mem (fun {a b} ha hb h ↦ ?_) hp
        have ha_lt : a < arr.size := by simpa [arr] using ((hsa0_mem a).mp ha).1
        simpa [arr] using (drop_lt_drop_iff_charAt arr a b).mpr (by
          rcases h with hlt | ⟨heq, hdrop⟩
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, ha_lt, by simpa [arr] using hdrop⟩)
      -- Step 7: merge correctness
      set cmp012 : ℕ → ℕ → Bool := fun i j ↦
        if j % 3 = 1 then
          decide (charAt arr i < charAt arr j ∨
            (charAt arr i = charAt arr j ∧ rank12.getD (i + 1) 0 < rank12.getD (j + 1) 0))
        else
          decide (charAt arr i < charAt arr j ∨
            (charAt arr i = charAt arr j ∧
              (charAt arr (i + 1) < charAt arr (j + 1) ∨
                (charAt arr (i + 1) = charAt arr (j + 1) ∧
                  rank12.getD (i + 2) 0 < rank12.getD (j + 2) 0))))
      have hcmp_iff : ∀ i ∈ sa0, ∀ j ∈ sa12Real, cmp012 i j = true ↔ s.drop i < s.drop j := by
        intro i hi j hj
        obtain ⟨hi_lt, hi_mod⟩ := (hsa0_mem i).mp hi
        obtain ⟨hj_lt, hj_mod⟩ := (hsa12r_mem j).mp hj
        dsimp only [cmp012]
        split_ifs with hj1
        · rw [decide_eq_true_eq]
          have hi1 : i + 1 ∈ sa12Real ∨ s.length ≤ i + 1 := by
            by_cases h : i + 1 < s.length
            · exact Or.inl ((hsa12r_mem _).mpr ⟨h, by omega⟩)
            · exact Or.inr (by omega)
          have hj1' : j + 1 ∈ sa12Real ∨ s.length ≤ j + 1 := by
            by_cases h : j + 1 < s.length
            · exact Or.inl ((hsa12r_mem _).mpr ⟨h, by omega⟩)
            · exact Or.inr (by omega)
          rw [hrank12_lt (i + 1) (j + 1) hi1 hj1']
          have h := drop_lt_drop_iff_charAt arr i j
          simp only [arr, List.size_toArray, hi_lt, true_and] at h
          exact h.symm
        · rw [decide_eq_true_eq]
          have hj2 : j % 3 = 2 := by omega
          have hi2 : i + 2 ∈ sa12Real ∨ s.length ≤ i + 2 := by
            by_cases h : i + 2 < s.length
            · exact Or.inl ((hsa12r_mem _).mpr ⟨h, by omega⟩)
            · exact Or.inr (by omega)
          have hj2' : j + 2 ∈ sa12Real ∨ s.length ≤ j + 2 := by
            by_cases h : j + 2 < s.length
            · exact Or.inl ((hsa12r_mem _).mpr ⟨h, by omega⟩)
            · exact Or.inr (by omega)
          rw [hrank12_lt (i + 2) (j + 2) hi2 hj2']
          have h1 := drop_lt_drop_iff_charAt arr i j
          have h2 := drop_lt_drop_iff_charAt arr (i + 1) (j + 1)
          simp only [arr, List.size_toArray, hi_lt, true_and] at h1 h2
          rw [h1, h2]
          by_cases hi1 : i + 1 < s.length
          · simp only [hi1, true_and]; rfl
          · have hdi2 : s.drop (i + 2) = [] := List.drop_of_length_le (by omega)
            have hci1 : charAt arr (i + 1) = 0 :=
              (charAt_eq_zero_iff arr _).mpr (by simp [arr]; omega)
            simp only [hi1, false_and, and_false, or_false]
            constructor
            · rintro (h | ⟨he, hlt | ⟨he1, hlt2⟩⟩)
              · exact Or.inl h
              · exact Or.inr ⟨he, hlt⟩
              · exfalso
                have hj1_ge : s.length ≤ j + 1 := by
                  have := (charAt_eq_zero_iff arr (j + 1)).mp (he1.symm.trans hci1)
                  simpa [arr] using this
                have hdj2 : s.drop (j + 2) = [] := List.drop_of_length_le (by omega)
                rw [hdi2, hdj2] at hlt2; exact lt_irrefl _ hlt2
            · rintro (h | ⟨he, hlt⟩)
              · exact Or.inl h
              · exact Or.inr ⟨he, Or.inl hlt⟩
      have htake_eq : namRes.1.toList.take n12 = namRes.1.toList :=
        List.take_of_length_le (by rw [Array.length_toList, hnam_sz])
      have hgoal : IsSuffixArray s (mergeM cmp012 sa0 sa12Real).ret := by
        refine ⟨(mergeM_perm cmp012 sa0 sa12Real).trans
          (perm_range_split s.length hsa0_nd hsa12r_nd hsa0_mem hsa12r_mem), ?_⟩
        refine mergeM_pairwise cmp012 hsa0_pw hsa12r_pw (fun i hi j hj ↦ ⟨?_, ?_⟩)
          (fun _ _ _ ↦ lt_trans)
        · exact (hcmp_iff i hi j hj).mp
        · intro hf
          have hnot : ¬ s.drop i < s.drop j := fun h ↦ by
            have := (hcmp_iff i hi j hj).mpr h; rw [hf] at this; cases this
          have hne : i ≠ j := fun h ↦ by
            subst h; exact ((hsa12r_mem i).mp hj).2 ((hsa0_mem i).mp hi).2
          have hdne : s.drop i ≠ s.drop j := fun heq ↦ by
            have h1 := ((hsa0_mem i).mp hi).1
            have h2 := ((hsa12r_mem j).mp hj).1
            have := congrArg List.length heq; simp only [List.length_drop] at this; omega
          exact lt_of_le_of_ne (not_lt.mp hnot) hdne.symm
      by_cases hrec : namRes.2 < n12
      · have hrec' : namRes.2 < n12 := hrec
        dsimp only [namRes, n12, n0, n2, r0, r1, r2, s12Pos] at hrec'
        have htake' : namRes.1.toList.take n12 = namRes.1.toList := htake_eq
        dsimp only [namRes, n12, n0, n2, r0, r1, r2, s12Pos] at htake'
        simpa only [TimeM.ret_bind, TimeM.ret_pure, hrec', hrec, ↓reduceIte, htake', sa12,
          sa12Real, rank12, s0From12, sa0, cmp012] using hgoal
      · have hrec' : ¬ namRes.2 < n12 := hrec
        dsimp only [namRes, n12, n0, n2, r0, r1, r2, s12Pos] at hrec'
        simpa only [TimeM.ret_bind, TimeM.ret_pure, hrec', hrec, ↓reduceIte, sa12, sa12Real,
          rank12, s0From12, sa0, cmp012] using hgoal

/-- `(dc3M s K).ret` equals the canonical reference `suffixArray s`. -/
theorem ret_dc3M_eq_suffixArray (s : List ℕ) (K : ℕ) (hK : ∀ c ∈ s, c < K) :
    (dc3M s K).ret = suffixArray s :=
  (isSuffixArray_dc3M s K hK).unique (isSuffixArray_suffixArray s)

/-! ## Linear Time and Space Complexity Bounds for `dc3M` -/

private theorem dc3M_step_arith_rec {n K K12 n0 n12 t2 t1 t0 w2 w1 w0 nt nw trec wrec trk wrk
    t0s w0s tm wm rLen s0Len a0Len : ℕ}
    (hn5 : 5 ≤ n) (hn0 : n0 = (n + 2) / 3) (hn12 : n12 = n0 + n / 3)
    (hn12_15 : 15 * n12 ≤ 11 * n) (hK12 : K12 < n12)
    (ht2 : t2 ≤ 2 * n12 + 2 * (K + 1) + 1) (ht1 : t1 ≤ 2 * n12 + 2 * (K + 1) + 1)
    (ht0 : t0 ≤ 2 * n12 + 2 * (K + 1) + 1)
    (hw2 : w2 ≤ 2 * n12 + (K + 1) + 1) (hw1 : w1 ≤ 2 * n12 + (K + 1) + 1)
    (hw0 : w0 ≤ 2 * n12 + (K + 1) + 1)
    (hnt : nt = n12) (hnw : nw = 0)
    (htrec : trec ≤ 115 * n12 + 8 * K12) (hwrec : wrec ≤ 90 * n12 + 4 * K12)
    (hrLen : rLen ≤ n12) (htrk : trk = rLen) (hwrk : wrk = 0)
    (hs0Len : s0Len ≤ n12) (ha0Len : a0Len ≤ n12)
    (ht0s : t0s ≤ 2 * s0Len + 2 * (K + 1) + 1) (hw0s : w0s ≤ 2 * s0Len + (K + 1) + 1)
    (htm : tm ≤ a0Len + rLen + 1) (hwm : wm ≤ a0Len + rLen) :
    n12 + 1 + (t2 + (t1 + (t0 + (n12 + 1 + (nt + (trec + (n12 + 1 + (0 + (n12 + 1 + (n + 4 +
      (trk + (n12 + 1 + (t0s + tm))))))))))))) ≤ 115 * n + 8 * K ∧
    n12 + 1 + (w2 + (w1 + (w0 + (n12 + 1 + (nw + (wrec + (n12 + 1 + (0 + (n12 + 1 + (n + 4 +
      (wrk + (n0 + 1 + (w0s + wm))))))))))))) ≤ 90 * n + 4 * K := by
  omega

private theorem dc3M_step_arith_norec {n K n0 n12 t2 t1 t0 w2 w1 w0 nt nw trk wrk
    t0s w0s tm wm rLen s0Len a0Len : ℕ}
    (hn5 : 5 ≤ n) (hn0 : n0 = (n + 2) / 3) (hn12 : n12 = n0 + n / 3)
    (hn12_15 : 15 * n12 ≤ 11 * n)
    (ht2 : t2 ≤ 2 * n12 + 2 * (K + 1) + 1) (ht1 : t1 ≤ 2 * n12 + 2 * (K + 1) + 1)
    (ht0 : t0 ≤ 2 * n12 + 2 * (K + 1) + 1)
    (hw2 : w2 ≤ 2 * n12 + (K + 1) + 1) (hw1 : w1 ≤ 2 * n12 + (K + 1) + 1)
    (hw0 : w0 ≤ 2 * n12 + (K + 1) + 1)
    (hnt : nt = n12) (hnw : nw = 0)
    (hrLen : rLen ≤ n12) (htrk : trk = rLen) (hwrk : wrk = 0)
    (hs0Len : s0Len ≤ n12) (ha0Len : a0Len ≤ n12)
    (ht0s : t0s ≤ 2 * s0Len + 2 * (K + 1) + 1) (hw0s : w0s ≤ 2 * s0Len + (K + 1) + 1)
    (htm : tm ≤ a0Len + rLen + 1) (hwm : wm ≤ a0Len + rLen) :
    n12 + 1 + (t2 + (t1 + (t0 + (n12 + 1 + (nt + (0 + (n12 + 1 + (n + 4 +
      (trk + (n12 + 1 + (t0s + tm))))))))))) ≤ 115 * n + 8 * K ∧
    n12 + 1 + (w2 + (w1 + (w0 + (n12 + 1 + (nw + (0 + (n12 + 1 + (n + 4 +
      (wrk + (n0 + 1 + (w0s + wm))))))))))) ≤ 90 * n + 4 * K := by
  omega

private theorem time_words_dc3M_le_of_pos (s : List ℕ) (K : ℕ) (hK : ∀ c ∈ s, c < K)
    (hpos : 0 < s.length) :
    (dc3M s K).time.time ≤ 115 * s.length + 8 * K ∧
      (dc3M s K).time.words ≤ 90 * s.length + 4 * K := by
  induction hn_strong : s.length using Nat.strong_induction_on generalizing s K with
  | ind n ih =>
    rw [dc3M]
    split_ifs with hsmall
    · have ht := time_smallSortM_le s hsmall
      have hw := words_smallSortM_le s hsmall
      omega
    · subst hn_strong
      have hn5 : 5 ≤ s.length := by omega
      set arr := s.toArray
      set n0 := (s.length + 2) / 3
      set n2 := s.length / 3
      set n12 := n0 + n2
      set s12Pos := (List.range n0).map (fun k ↦ 3 * k + 1) ++
        (List.range n2).map (fun k ↦ 3 * k + 2)
      have hs12_len : s12Pos.length = n12 := by simp [s12Pos, n12]
      have hKarr : ∀ c ∈ arr.toList, c < K := by simpa [arr] using hK
      have hn12_15 : 15 * n12 ≤ 11 * s.length := by
        have hmod : s.length % 3 = 0 ∨ s.length % 3 = 1 ∨ s.length % 3 = 2 := by omega
        rcases hmod with hm | hm | hm <;> omega
      simp only [TimeM.time_bind, ResourceCost.add_time, ResourceCost.add_words, time_tickCost]
      set r2M := countingSortM s12Pos (fun p ↦ charAt arr (p + 2)) (K + 1)
      set r1M := countingSortM r2M.ret (fun p ↦ charAt arr (p + 1)) (K + 1)
      set r0M := countingSortM r1M.ret (fun p ↦ charAt arr p) (K + 1)
      have hr2_len : r2M.ret.length = n12 := by
        rw [← hs12_len]; exact countingSortM_length fun p _ ↦ charAt_lt arr hKarr (p + 2)
      have hr1_len : r1M.ret.length = n12 := by
        rw [← hr2_len]; exact countingSortM_length fun p _ ↦ charAt_lt arr hKarr (p + 1)
      have hr0_len : r0M.ret.length = n12 := by
        rw [← hr1_len]; exact countingSortM_length fun p _ ↦ charAt_lt arr hKarr p
      have ht2 : r2M.time.time ≤ 2 * n12 + 2 * (K + 1) + 1 := by
        rw [← hs12_len]; exact time_countingSortM_le s12Pos (fun p ↦ charAt arr (p + 2)) (K + 1)
      have ht1 : r1M.time.time ≤ 2 * n12 + 2 * (K + 1) + 1 := by
        rw [← hr2_len]; exact time_countingSortM_le r2M.ret (fun p ↦ charAt arr (p + 1)) (K + 1)
      have ht0 : r0M.time.time ≤ 2 * n12 + 2 * (K + 1) + 1 := by
        rw [← hr1_len]; exact time_countingSortM_le r1M.ret (fun p ↦ charAt arr p) (K + 1)
      have hw2 : r2M.time.words ≤ 2 * n12 + (K + 1) + 1 := by
        rw [← hs12_len]; exact words_countingSortM_le s12Pos (fun p ↦ charAt arr (p + 2)) (K + 1)
      have hw1 : r1M.time.words ≤ 2 * n12 + (K + 1) + 1 := by
        rw [← hr2_len]; exact words_countingSortM_le r2M.ret (fun p ↦ charAt arr (p + 1)) (K + 1)
      have hw0 : r0M.time.words ≤ 2 * n12 + (K + 1) + 1 := by
        rw [← hr1_len]; exact words_countingSortM_le r1M.ret (fun p ↦ charAt arr p) (K + 1)
      set namM := assignNamesGoM arr n0 r0M.ret none 0 (Array.replicate n12 0)
      have hnam_t : namM.time.time = n12 := by rw [time_assignNamesGoM, hr0_len]
      have hnam_w : namM.time.words = 0 := words_assignNamesGoM _ _ _ _ _ _
      have hnam_sz : namM.ret.1.size = n12 := by
        rw [size_assignNamesGoM, Array.size_replicate]
      have htake_eq : namM.ret.1.toList.take n12 = namM.ret.1.toList :=
        List.take_of_length_le (by rw [Array.length_toList, hnam_sz])
      have hr0_ne : r0M.ret ≠ [] := fun h ↦ by
        have := congrArg List.length h; rw [hr0_len, List.length_nil] at this; omega
      have hK12 : ∀ c ∈ namM.ret.1.toList, c < namM.ret.2 :=
        assignNamesGoM_all_lt arr n0 r0M.ret none 0 (Array.replicate n12 0)
          ⟨(fun _ h ↦ nomatch h), (fun _ ↦ rfl)⟩ (fun c hc ↦ Or.inr ⟨by
            simp only [Array.toList_replicate, List.mem_replicate] at hc; exact hc.2, hr0_ne⟩)
      set sa12 := if namM.ret.2 < n12 then
          ((dc3M namM.ret.1.toList namM.ret.2).ret).map (pos12 n0) else r0M.ret
      have hsa12_len : sa12.length = n12 := by
        dsimp only [sa12]
        split_ifs with hlt
        · rw [List.length_map, (isSuffixArray_dc3M _ _ hK12).length_eq, Array.length_toList,
            hnam_sz]
        · exact hr0_len
      set sa12Real := sa12.filter (fun p ↦ decide (p < s.length))
      have hsa12r_len : sa12Real.length ≤ n12 := by
        rw [← hsa12_len]; exact List.length_filter_le _ _
      set rank12M := fillRank12GoM sa12Real 1 (Array.replicate (s.length + 3) 0)
      have hrk_t : rank12M.time.time = sa12Real.length := time_fillRank12GoM _ _ _
      have hrk_w : rank12M.time.words = 0 := words_fillRank12GoM _ _ _
      set s0From12 := (sa12.filter (fun p ↦ p % 3 == 1)).map (fun p ↦ p - 1)
      have hs0_len : s0From12.length ≤ n12 := by
        rw [List.length_map, ← hsa12_len]; exact List.length_filter_le _ _
      set sa0M := countingSortM s0From12 (fun i ↦ charAt arr i) (K + 1)
      have hsa0_len : sa0M.ret.length ≤ n12 := le_trans (countingSortM_length_le _ _ _) hs0_len
      have ht_sa0 := time_countingSortM_le s0From12 (fun i ↦ charAt arr i) (K + 1)
      have hw_sa0 := words_countingSortM_le s0From12 (fun i ↦ charAt arr i) (K + 1)
      let cmp : ℕ → ℕ → Bool := fun i j ↦
        if j % 3 = 1 then
          decide (charAt arr i < charAt arr j ∨
            (charAt arr i = charAt arr j ∧
              rank12M.ret.getD (i + 1) 0 < rank12M.ret.getD (j + 1) 0))
        else
          decide (charAt arr i < charAt arr j ∨
            (charAt arr i = charAt arr j ∧
              (charAt arr (i + 1) < charAt arr (j + 1) ∨
                (charAt arr (i + 1) = charAt arr (j + 1) ∧
                  rank12M.ret.getD (i + 2) 0 < rank12M.ret.getD (j + 2) 0))))
      have ht_merge := time_mergeM_le cmp sa0M.ret sa12Real
      have hw_merge := words_mergeM_le cmp sa0M.ret sa12Real
      by_cases hlt : namM.ret.2 < n12
      · have hrec_ih := ih namM.ret.1.toList.length
          (by rw [Array.length_toList, hnam_sz]; exact n12_lt_of_five_le hn5)
          namM.ret.1.toList namM.ret.2 hK12
          (by rw [Array.length_toList, hnam_sz]; omega) rfl
        rw [Array.length_toList, hnam_sz] at hrec_ih
        have hlt' : namM.ret.2 < (s.length + 2) / 3 + s.length / 3 := hlt
        have htake' : namM.ret.1.toList.take ((s.length + 2) / 3 + s.length / 3) =
            namM.ret.1.toList := htake_eq
        simp only [hlt', ↓reduceIte, htake', TimeM.time_bind, TimeM.time_pure, TimeM.ret_pure,
          ResourceCost.add_time, ResourceCost.add_words, time_tickCost,
          ResourceCost.zero_time, ResourceCost.zero_words]
        simp only [cmp, sa12Real, rank12M, s0From12, sa0M, sa12, n0, hlt, ↓reduceIte]
          at ht_merge hw_merge ht_sa0 hw_sa0 hrk_t hrk_w hsa12r_len hsa0_len hs0_len
        exact dc3M_step_arith_rec hn5 rfl rfl hn12_15 hlt ht2 ht1 ht0 hw2 hw1 hw0 hnam_t hnam_w
          hrec_ih.1 hrec_ih.2 hsa12r_len hrk_t hrk_w hs0_len hsa0_len ht_sa0 hw_sa0
          ht_merge hw_merge
      · have hlt' : ¬ namM.ret.2 < (s.length + 2) / 3 + s.length / 3 := hlt
        simp only [hlt', ↓reduceIte, TimeM.time_bind, TimeM.time_pure, TimeM.ret_pure,
          ResourceCost.add_time, ResourceCost.add_words, time_tickCost,
          ResourceCost.zero_time, ResourceCost.zero_words]
        simp only [cmp, sa12Real, rank12M, s0From12, sa0M, sa12, hlt, ↓reduceIte]
          at ht_merge hw_merge ht_sa0 hw_sa0 hrk_t hrk_w hsa12r_len hsa0_len hs0_len
        exact dc3M_step_arith_norec hn5 rfl rfl hn12_15 ht2 ht1 ht0 hw2 hw1 hw0 hnam_t hnam_w
          hsa12r_len hrk_t hrk_w hs0_len hsa0_len ht_sa0 hw_sa0 ht_merge hw_merge

/-- **Linear time bound for `dc3M`**: for any `s : List ℕ` and `K : ℕ` with `∀ c ∈ s, c < K`,
`dc3M s K` runs in at most `115 * s.length + 8 * K + 1` steps. -/
theorem time_dc3M_le (s : List ℕ) (K : ℕ) (hK : ∀ c ∈ s, c < K) :
    (dc3M s K).time.time ≤ 115 * s.length + 8 * K + 1 := by
  by_cases h0 : s.length = 0
  · rw [dc3M, dite_eq_left (by omega)]
    have := time_smallSortM_le s (by omega); omega
  · have := (time_words_dc3M_le_of_pos s K hK (by omega)).1; omega

/-- **Linear space (words) bound for `dc3M`**: for any `s : List ℕ` and `K : ℕ` with
`∀ c ∈ s, c < K`, `dc3M s K` allocates at most `90 * s.length + 4 * K + 1` words. -/
theorem words_dc3M_le (s : List ℕ) (K : ℕ) (hK : ∀ c ∈ s, c < K) :
    (dc3M s K).time.words ≤ 90 * s.length + 4 * K + 1 := by
  by_cases h0 : s.length = 0
  · rw [dc3M, dite_eq_left (by omega)]
    have := words_smallSortM_le s (by omega); omega
  · have := (time_words_dc3M_le_of_pos s K hK (by omega)).2; omega

/-! ## Reversed Suffix Array `saRevM` over `Fin σ` -/

/-- If `T : List (Fin σ)` has effective alphabet (`EffectiveAlphabet T`), then `σ ≤ T.length`. -/
theorem effectiveAlphabet_le_length {σ : ℕ} {T : List (Fin σ)} (heff : EffectiveAlphabet T) :
    σ ≤ T.length := by
  have hcard : Fintype.card (Fin σ) ≤ T.toFinset.card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card fun c _ ↦ ?_
    rw [List.mem_toFinset]
    exact (effectiveAlphabet_iff T).mp heff c
  rw [Fintype.card_fin] at hcard
  exact le_trans hcard (List.toFinset_card_le T)

/-- Linear-time, linear-space construction of `saRev T` for `T : List (Fin σ)` via DC3.
Runs in `O(|T| + σ)` time and `O(|T| + σ)` words (hence `O(|T|)` under `EffectiveAlphabet T`). -/
def saRevM {σ : ℕ} (T : List (Fin σ)) : TimeM ResourceCost (List ℕ) := do
  tickCost (2 * T.length + 2) (2 * T.length + 2)
  let sRev := (T.reverse).map Fin.val
  dc3M sRev σ

private theorem drop_map_val_lt_iff {σ : ℕ} (w : List (Fin σ)) (i j : ℕ) :
    (w.map Fin.val).drop i < (w.map Fin.val).drop j ↔ w.drop i < w.drop j := by
  rw [← List.map_drop, ← List.map_drop]
  suffices h : ∀ (u v : List (Fin σ)), u.map Fin.val < v.map Fin.val ↔ u < v from
    h (w.drop i) (w.drop j)
  intro u
  induction u with
  | nil =>
    intro v
    cases v with
    | nil => simp
    | cons b v => exact ⟨fun _ ↦ List.Lex.nil, fun _ ↦ List.Lex.nil⟩
  | cons a u ih =>
    intro v
    cases v with
    | nil =>
      exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩
    | cons b v =>
      rw [List.map_cons, List.map_cons, cons_lt_cons_iff, cons_lt_cons_iff, ih v, Fin.lt_def,
        Fin.val_inj]

theorem ret_saRevM_eq_saRev {σ : ℕ} (T : List (Fin σ)) :
    (saRevM T).ret = saRev T := by
  simp only [saRevM, TimeM.ret_bind]
  have hK : ∀ c ∈ T.reverse.map Fin.val, c < σ := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨a, _, rfl⟩ := hc
    exact a.isLt
  have hsa_nat := isSuffixArray_dc3M (T.reverse.map Fin.val) σ hK
  have hsa_fin : IsSuffixArray T.reverse (dc3M (T.reverse.map Fin.val) σ).ret := by
    refine ⟨by simpa using hsa_nat.perm, ?_⟩
    exact hsa_nat.sorted.imp fun {i j} h ↦ (drop_map_val_lt_iff T.reverse i j).mp h
  exact hsa_fin.unique (isSuffixArray_saRev T)

theorem time_saRevM_le {σ : ℕ} (T : List (Fin σ)) :
    (saRevM T).time.time ≤ 117 * T.length + 8 * σ + 3 := by
  simp only [saRevM, TimeM.time_bind, ResourceCost.add_time, time_tickCost]
  have hK : ∀ c ∈ T.reverse.map Fin.val, c < σ := by
    intro c hc; rw [List.mem_map] at hc; obtain ⟨a, _, rfl⟩ := hc; exact a.isLt
  have h := time_dc3M_le (T.reverse.map Fin.val) σ hK
  simp only [List.length_map, List.length_reverse] at h
  omega

theorem words_saRevM_le {σ : ℕ} (T : List (Fin σ)) :
    (saRevM T).time.words ≤ 92 * T.length + 4 * σ + 3 := by
  simp only [saRevM, TimeM.time_bind, ResourceCost.add_words, time_tickCost]
  have hK : ∀ c ∈ T.reverse.map Fin.val, c < σ := by
    intro c hc; rw [List.mem_map] at hc; obtain ⟨a, _, rfl⟩ := hc; exact a.isLt
  have h := words_dc3M_le (T.reverse.map Fin.val) σ hK
  simp only [List.length_map, List.length_reverse] at h
  omega

end Papers.arxiv_2506_08225

