module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Barrese, Jennifer Elder, Pamela E.
   Harris, Anthony Simpson, "Enumerating Flat Fubini Rankings", arXiv:2504.06466,
   https://arxiv.org/abs/2504.06466. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06466.WeakFlatMedianSmallCases

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Median Run-Count Bounds for Fixed-Content Weakly Flattened Fubini Rankings

Formalization of Case 4 and the combined fixed-content maximum run-count theorem
`\ref{thm:sec6}` in *Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Section 3.2),
building on `WeakFlatMedianDefs` and `WeakFlatMedianSmallCases`:

- **Case 4 (`maxWeakFlatRunsWithContent_eq_min`)**: when `0 < m_a` and `0 < M_a`, the maximum
  number of runs of weak ascents among weakly flattened Fubini rankings of length `n ≥ 1` with
  Fubini content `a` is `min (m_a + M_a) ((n + 1) / 2)`.
- **Combined statement (`thm_sec6`)**: mutually exclusive four-case characterization of the
  fixed-content maximum run count across all `n ≥ 1` and all Fubini contents `a` of length `n`.

## Main declarations

- `Papers.«arxiv-2504.06466».maxWeakFlatRunsWithContent_eq_min`
- `Papers.«arxiv-2504.06466».thm_sec6`

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`, Section 3.2):
- Theorem `\ref{thm:sec6}`, Case 4 and combined statement (`article.tex:617-681`):
  `maxWeakFlatRunsWithContent_eq_min`, `thm_sec6`.

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Case 4 and combined statement of Theorem `\ref{thm:sec6}` -/

section FixedContentMaxRuns

private theorem case4a_attainability {n : ℕ} (hn : 1 ≤ n) {a : List ℕ} (ha : IsFubiniContent a)
    (hlen : a.length = n) (_hmpos : 0 < contentBelowMedian a)
    (_hMpos : 0 < contentAboveMedian a)
    (hgt : n < 2 * (contentBelowMedian a + contentAboveMedian a)) :
    (n + 1) / 2 ≤
      ((weakFlatWeakRunsFR n).filter fun r ↦ content r = a).sup fun r ↦
        weakAscentRunCount (toWord r) := by
  subst hlen
  let s := sortedWordOfContent a
  have hsum_a : a.sum = a.length := ((isFubiniContent_def a).mp ha).1
  have hslen : s.length = a.length := by rw [length_sortedWordOfContent, hsum_a]
  have hs_pw : s.Pairwise (· ≤ ·) := pairwise_le_sortedWordOfContent a
  have hpw := List.pairwise_iff_getElem.mp hs_pw
  let μ := wordMedian s
  let m := contentBelowMedian a
  let M := contentAboveMedian a
  let eqc := (s.filter fun x : ℕ ↦ decide ((x : ℚ) = μ)).length
  have hm_eq : m = (s.filter fun x : ℕ ↦ decide ((x : ℚ) < μ)).length := by
    dsimp only [m, μ]
    rw [contentBelowMedian_def, contentMedian_def]
  have hM_eq : M = (s.filter fun x : ℕ ↦ decide (μ < (x : ℚ))).length := by
    dsimp only [M, μ]
    rw [contentAboveMedian_def, contentMedian_def]
  have hpart := length_filter_partition_rat s μ
  have hpart' : m + eqc + M = a.length := by
    rw [hm_eq, hM_eq]
    dsimp only [eqc]
    rw [hpart, hslen]
  have hn2 : 2 ≤ a.length := by
    have hs_pos : 1 ≤ s.length := by omega
    have hb := sorted_median_bounds hs_pw hs_pos
    have hm1 : m ≤ s.length / 2 := by rw [hm_eq]; exact hb.1
    have hM1 : M ≤ s.length / 2 := by rw [hM_eq]; exact hb.2.1
    omega
  let h := a.length / 2
  let k := (a.length + 1) / 2
  have heqc_lt : eqc < k := by
    dsimp only [k]
    omega
  have hlex : s.lexNormalForm = s := List.lexNormalForm_eq_self_iff.mpr hs_pw
  have hμ_val :
      (a.length % 2 = 1 → μ = (s[h]'(by omega) : ℚ)) ∧
      (a.length % 2 = 0 →
        μ = ((s[h - 1]'(by omega) : ℚ) + (s[h]'(by omega) : ℚ)) / 2) := by
    have ha0 : a.length ≠ 0 := by omega
    constructor <;> intro hmod
    · dsimp only [μ, h]
      rw [wordMedian_def]
      simp [hslen, ha0, hmod, hlex]
    · dsimp only [μ, h]
      rw [wordMedian_def]
      simp [hslen, ha0, hmod, hlex]
  have hgap : ∀ (p q : ℕ) (_ : p < q) (_ : q < a.length) (_ : k - 1 ≤ q - p)
      (_ : a.length % 2 = 0 → p ≤ h - 1 ∧ h ≤ q)
      (_ : a.length % 2 = 1 → p ≤ h ∧ h ≤ q),
      s[p]'(by rw [hslen]; omega) < s[q]'(by rw [hslen]; omega) := by
    intro p q hpq hqn hspan hev hod
    have hle : s[p]'(by rw [hslen]; omega) ≤ s[q]'(by rw [hslen]; omega) :=
      hpw p q (by rw [hslen]; omega) (by rw [hslen]; omega) hpq
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hall : ∀ (t : ℕ) (_ : p ≤ t) (_ : t ≤ q),
        s[t]'(by rw [hslen]; omega) = s[p]'(by rw [hslen]; omega) := by
      intro t hpt htq
      have h1 : s[p]'(by rw [hslen]; omega) ≤ s[t]'(by rw [hslen]; omega) := by
        rcases eq_or_lt_of_le hpt with rfl | hlt
        · exact le_rfl
        · exact hpw p t (by rw [hslen]; omega) (by rw [hslen]; omega) hlt
      have h2 : s[t]'(by rw [hslen]; omega) ≤ s[q]'(by rw [hslen]; omega) := by
        rcases eq_or_lt_of_le htq with rfl | hlt
        · exact le_rfl
        · exact hpw t q (by rw [hslen]; omega) (by rw [hslen]; omega) hlt
      omega
    have hμ_eq : μ = (s[p]'(by rw [hslen]; omega) : ℚ) := by
      rcases Nat.mod_two_eq_zero_or_one a.length with heven | hodd
      · obtain ⟨h1, h2⟩ := hev heven
        have hs1 := hall (h - 1) (by dsimp only [h]; omega) (by dsimp only [h]; omega)
        have hs2 := hall h (by omega) h2
        rw [hμ_val.2 heven, hs1, hs2]
        ring
      · obtain ⟨h1, h2⟩ := hod hodd
        have hs1 := hall h h1 h2
        rw [hμ_val.1 hodd, hs1]
    have hsub : (Finset.Icc p q).image (fun t ↦
        if ht : t < a.length then (⟨t, by rw [hslen]; exact ht⟩ : Fin s.length)
        else ⟨0, by omega⟩) ⊆
        Finset.univ.filter fun i : Fin s.length ↦ decide ((s[i.1] : ℚ) = μ) := by
      intro i hi
      simp only [Finset.mem_image, Finset.mem_Icc] at hi
      obtain ⟨t, ⟨hpt, htq⟩, rfl⟩ := hi
      have ht : t < a.length := by omega
      simp only [ht, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [hall t hpt htq, hμ_eq]
    have hcard_img : ((Finset.Icc p q).image fun t ↦
        if ht : t < a.length then (⟨t, by rw [hslen]; exact ht⟩ : Fin s.length)
        else ⟨0, by omega⟩).card = q + 1 - p := by
      rw [Finset.card_image_of_injOn, Nat.card_Icc]
      intro t₁ ht₁ t₂ ht₂ heqt
      simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
      have ht₁' : t₁ < a.length := by omega
      have ht₂' : t₂ < a.length := by omega
      simp only [ht₁', ht₂', ↓reduceDIte, Fin.mk.injEq] at heqt
      exact heqt
    have hle_eqc := Finset.card_le_card hsub
    rw [hcard_img, ← length_filter_eq_card_fin (fun x : ℕ ↦ decide ((x : ℚ) = μ))] at hle_eqc
    change q + 1 - p ≤ eqc at hle_eqc
    dsimp only [k] at hspan
    omega
  let pairs := (List.finRange h).map fun i : Fin h ↦
    [s[i.1]'(by dsimp only [h]; omega), s[k + i.1]'(by dsimp only [h, k]; omega)]
  let runs := if a.length % 2 = 0 then pairs else pairs ++ [[s[h]'(by dsimp only [h]; omega)]]
  let w := runs.flatten
  have hperm_s : w.Perm s := by
    have hpf := perm_flatten_map_pair'
      (fun i : Fin h ↦ s[i.1]'(by dsimp only [h]; omega))
      (fun i : Fin h ↦ s[k + i.1]'(by dsimp only [h, k]; omega)) (List.finRange h)
    have hcat : ((List.finRange h).map fun i : Fin h ↦ s[i.1]'(by dsimp only [h]; omega)) ++
        (if a.length % 2 = 0 then [] else [s[h]'(by dsimp only [h]; omega)]) ++
        ((List.finRange h).map fun i : Fin h ↦
          s[k + i.1]'(by dsimp only [h, k]; omega)) = s := by
      apply List.ext_getElem
      · split_ifs <;> simp [h, k] <;> omega
      · intro idx h1 h2
        split_ifs with hev
        · simp only [List.append_nil]
          by_cases hlt : idx < h
          · rw [List.getElem_append_left (by
                simp only [List.length_map, List.length_finRange]; exact hlt)]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map,
              List.getElem_finRange, Fin.val_cast]
            congr 1
            dsimp only [h, k]
            omega
        · by_cases hlt : idx < h
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by
                simp only [List.length_map, List.length_finRange]; exact hlt)]
            simp
          · by_cases heqh : idx = h
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp [heqh]
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_map, List.length_finRange,
                List.length_singleton, List.getElem_map, List.getElem_finRange, Fin.val_cast]
              congr 1
              dsimp only [h, k]
              omega
    rcases Nat.mod_two_eq_zero_or_one a.length with heven | hodd
    · have hw_eq : w = pairs.flatten := by simp [w, runs, heven]
      rw [hw_eq]
      have hs_eq : ((List.finRange h).map fun i : Fin h ↦ s[i.1]'(by dsimp only [h]; omega)) ++
          ((List.finRange h).map fun i : Fin h ↦ s[k + i.1]'(by dsimp only [h, k]; omega)) = s := by
        simpa [heven] using hcat
      exact hpf.trans (List.Perm.of_eq hs_eq)
    · have hw_eq : w = pairs.flatten ++ [s[h]'(by dsimp only [h]; omega)] := by
        simp [w, runs, hodd]
      rw [hw_eq]
      have h1 : (pairs.flatten ++ [s[h]'(by dsimp only [h]; omega)]).Perm
          ((((List.finRange h).map fun i : Fin h ↦ s[i.1]'(by dsimp only [h]; omega)) ++
            ((List.finRange h).map fun i : Fin h ↦
              s[k + i.1]'(by dsimp only [h, k]; omega))) ++
            [s[h]'(by dsimp only [h]; omega)]) := hpf.append_right _
      have h2 : (((List.finRange h).map fun i : Fin h ↦ s[i.1]'(by dsimp only [h]; omega)) ++
            ((List.finRange h).map fun i : Fin h ↦ s[k + i.1]'(by dsimp only [h, k]; omega)) ++
            [s[h]'(by dsimp only [h]; omega)]).Perm s := by
        have hs_eq := hcat
        simp only [hodd, one_ne_zero, ↓reduceIte] at hs_eq
        refine List.Perm.trans ?_ (List.Perm.of_eq hs_eq)
        simp only [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      exact h1.trans h2
  have hpairs_chain : pairs.IsChain
      (fun u v ↦ ∃ (hu : u ≠ []) (hv : v ≠ []), ¬ (u.getLast hu ≤ v.head hv)) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi1 : i + 1 < h := by simpa [pairs] using hi
    have hgi : pairs[i]'(by simpa [pairs] using by omega) =
        [s[i]'(by omega), s[k + i]'(by dsimp only [h, k]; omega)] := by
      simp [pairs]
    have hg1 : pairs[i + 1]'(by simpa [pairs] using hi1) =
        [s[i + 1]'(by omega),
         s[k + (i + 1)]'(by dsimp only [h, k]; omega)] := by
      simp [pairs]
    refine ⟨by rw [hgi]; simp, by rw [hg1]; simp, ?_⟩
    simp only [hgi, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      hg1, List.head_cons, not_le]
    exact hgap (i + 1) (k + i) (by dsimp only [h, k]; omega) (by dsimp only [h, k]; omega)
      (by dsimp only [h, k]; omega)
      (fun _ ↦ ⟨by dsimp only [h]; omega, by dsimp only [h, k]; omega⟩)
      (fun _ ↦ ⟨by dsimp only [h]; omega, by dsimp only [h, k]; omega⟩)
  have hruns : weakAscentRuns w = runs := by
    symm
    rw [weakAscentRuns_def, eq_splitByRel_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro u hu
      have hu' : u ∈ pairs ∨ (a.length % 2 ≠ 0 ∧ u = [s[h]'(by dsimp only [h]; omega)]) := by
        dsimp only [runs] at hu
        split_ifs at hu with hev
        · exact Or.inl hu
        · simp only [List.mem_append, List.mem_singleton] at hu
          exact hu.imp_right fun h' ↦ ⟨hev, h'⟩
      rcases hu' with hu | ⟨_, rfl⟩
      · rw [List.mem_map] at hu
        obtain ⟨i, _, rfl⟩ := hu
        refine ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨?_, by simp⟩⟩
        exact hpw _ _ (by rw [hslen]; omega)
          (by rw [hslen]; dsimp only [h, k]; omega) (by dsimp only [h, k]; omega)
      · exact ⟨List.cons_ne_nil _ _, by simp⟩
    · dsimp only [runs]
      split_ifs with hev
      · exact hpairs_chain
      · refine hpairs_chain.append (by simp) ?_
        intro u hu w' hw'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw'
        subst hw'
        have hn3 : 3 ≤ a.length := by omega
        have hh1 : 1 ≤ h := by dsimp only [h]; omega
        have hp_ne : pairs ≠ [] := by simp [pairs]; omega
        have hgl : pairs.getLast? = some (pairs.getLast hp_ne) :=
          List.getLast?_eq_some_getLast hp_ne
        rw [hgl] at hu
        have hu_last : u = pairs.getLast hp_ne := (Option.some.inj (Option.mem_def.mp hu)).symm
        have hu_eq : u = [s[h - 1]'(by dsimp only [h]; omega),
            s[k + (h - 1)]'(by dsimp only [h, k]; omega)] := by
          rw [hu_last, List.getLast_eq_getElem]
          simp [pairs]
        refine ⟨by rw [hu_eq]; simp, List.cons_ne_nil _ _, ?_⟩
        simp only [hu_eq, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_cons, not_le]
        exact hgap h (k + (h - 1)) (by dsimp only [h, k]; omega) (by dsimp only [h, k]; omega)
          (by dsimp only [h, k]; omega) (fun he ↦ absurd he hev)
          (fun _ ↦ ⟨le_rfl, by dsimp only [h, k]; omega⟩)
  have hflat : IsWeaklyFlattenedWeakAscent w := by
    rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def, leadingTermsByRel_def,
      ← weakAscentRuns_def, hruns]
    dsimp only [runs]
    split_ifs with hev
    · rw [List.filterMap_map]
      simp only [Function.comp_def, List.head?_cons]
      rw [filterMap_some_fn, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_finRange] at hi hj
      simp only [List.getElem_map, List.getElem_finRange]
      exact hpw i j (by rw [hslen]; omega)
        (by rw [hslen]; omega) hij
    · rw [List.filterMap_append, List.filterMap_map]
      simp only [Function.comp_def, List.head?_cons, List.filterMap_cons, List.filterMap_nil]
      rw [filterMap_some_fn, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_append, List.length_map, List.length_finRange,
        List.length_singleton] at hi hj
      by_cases hjlt : j < h
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_finRange]
        exact hpw i j (by rw [hslen]; omega)
          (by rw [hslen]; omega) hij
      · have hj_eq : j = h := by omega
        have hilt : i < h := by omega
        rw [List.getElem_append_left (by
              simp only [List.length_map, List.length_finRange]; exact hilt),
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange, hj_eq, Nat.sub_self,
          List.getElem_singleton, List.getElem_map, List.getElem_finRange]
        exact hpw i h (by rw [hslen]; omega)
          (by rw [hslen]; dsimp only [h]; omega) hilt
  obtain ⟨hr_mem, hto⟩ := mem_filter_of_perm ha hperm_s hflat
  have hcnt : weakAscentRunCount w = (a.length + 1) / 2 := by
    rw [weakAscentRunCount_def, hruns]
    dsimp only [runs]
    split_ifs <;> simp [pairs, h] <;> omega
  calc
    (a.length + 1) / 2 = weakAscentRunCount w := hcnt.symm
    _ = weakAscentRunCount (toWord _) := by rw [hto]
    _ ≤ ((weakFlatWeakRunsFR a.length).filter fun r ↦ content r = a).sup fun r ↦
          weakAscentRunCount (toWord r) :=
        Finset.le_sup (f := fun r ↦ weakAscentRunCount (toWord r)) hr_mem

private theorem sorted_run_endpoints_of_unique_nonv {u : List ℕ} {v : ℕ}
    (hchain : u.IsChain (· ≤ ·)) (hlen2 : 2 ≤ u.length)
    (hcnt1 : (u.filter (· ≠ v)).length = 1) :
    ∃ (hu : u ≠ []),
      ((u.head hu < v ∧ u.getLast hu = v) ∨ (u.head hu = v ∧ v < u.getLast hu)) := by
  have hne : u ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
  refine ⟨hne, ?_⟩
  have hpw : u.Pairwise (· ≤ ·) := List.isChain_iff_pairwise.mp hchain
  obtain ⟨x, hfilt⟩ := List.length_eq_one_iff.mp hcnt1
  have hx_mem_filt : x ∈ u.filter (· ≠ v) := by rw [hfilt]; simp
  rw [List.mem_filter] at hx_mem_filt
  obtain ⟨hx_mem, hx_ne⟩ := hx_mem_filt
  have hx_ne' : x ≠ v := by simpa using hx_ne
  have hunique : ∀ y ∈ u, y = v ∨ y = x := by
    intro y hy
    by_cases hyv : y = v
    · exact Or.inl hyv
    · right
      have hy_filt : y ∈ u.filter (· ≠ v) := List.mem_filter.mpr ⟨hy, by simpa using hyv⟩
      rw [hfilt, List.mem_singleton] at hy_filt
      exact hy_filt
  have hv_mem : v ∈ u := by
    by_contra hnot
    have hfilt_self : u.filter (· ≠ v) = u := by
      rw [List.filter_eq_self]
      intro y hy
      simp [ne_of_mem_of_not_mem hy hnot]
    rw [hfilt_self] at hcnt1
    omega
  have hhead_le : ∀ y ∈ u, u.head hne ≤ y := by
    intro y hy
    obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hne
    have hpw' := hpw
    rw [has, List.pairwise_cons] at hpw'
    rw [has] at hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp [has]
    · simpa [has] using hpw'.1 y hy'
  have hle_last : ∀ y ∈ u, y ≤ u.getLast hne := by
    intro y hy
    have heq := List.dropLast_append_getLast hne
    have hpw' := hpw
    rw [← heq, List.pairwise_append] at hpw'
    rw [← heq, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy' | rfl
    · exact hpw'.2.2 y hy' _ (List.mem_singleton.mpr rfl)
    · exact le_rfl
  have h1 : u.head hne ≤ v := hhead_le v hv_mem
  have h2 : u.head hne ≤ x := hhead_le x hx_mem
  have h3 : v ≤ u.getLast hne := hle_last v hv_mem
  have h4 : x ≤ u.getLast hne := hle_last x hx_mem
  rcases Nat.lt_or_gt_of_ne hx_ne' with hlt | hgt
  · left
    have hhead_eq : u.head hne = x := by
      rcases hunique _ (List.head_mem hne) with hv_h | hx_h
      · omega
      · exact hx_h
    have hlast_eq : u.getLast hne = v := by
      rcases hunique _ (List.getLast_mem hne) with hv_l | hx_l
      · exact hv_l
      · omega
    exact ⟨by rw [hhead_eq]; exact hlt, hlast_eq⟩
  · right
    have hhead_eq : u.head hne = v := by
      rcases hunique _ (List.head_mem hne) with hv_h | hx_h
      · exact hv_h
      · omega
    have hlast_eq : u.getLast hne = x := by
      rcases hunique _ (List.getLast_mem hne) with hv_l | hx_l
      · omega
      · exact hx_l
    exact ⟨hhead_eq, by rw [hlast_eq]; exact hgt⟩

private theorem case4b_bound {n : ℕ} (hn : 1 ≤ n) {a : List ℕ} (ha : IsFubiniContent a)
    (hlen : a.length = n) (hmpos : 0 < contentBelowMedian a) (hMpos : 0 < contentAboveMedian a)
    (hle : 2 * (contentBelowMedian a + contentAboveMedian a) ≤ n) :
    ∀ r ∈ (weakFlatWeakRunsFR n).filter (fun r ↦ content r = a),
      weakAscentRunCount (toWord r) ≤ contentBelowMedian a + contentAboveMedian a := by
  subst hlen
  let s := sortedWordOfContent a
  have hsum_a : a.sum = a.length := ((isFubiniContent_def a).mp ha).1
  have hslen : s.length = a.length := by rw [length_sortedWordOfContent, hsum_a]
  have hs_pw : s.Pairwise (· ≤ ·) := pairwise_le_sortedWordOfContent a
  have hs_pos : 1 ≤ s.length := by omega
  obtain ⟨⟨v, hv⟩, _⟩ := (sorted_median_bounds hs_pw hs_pos).2.2 (Or.inr (Or.inr (by
    rw [← contentMedian_def, ← contentBelowMedian_def, ← contentAboveMedian_def, hslen]
    exact hle)))
  have hm_eq : contentBelowMedian a = (s.filter (· < v)).length := by
    rw [contentBelowMedian_def, contentMedian_def]
    change (s.filter fun x : ℕ ↦ decide ((x : ℚ) < wordMedian s)).length = _
    rw [hv, filter_cast_lt_eq]
  have hM_eq : contentAboveMedian a = (s.filter (v < ·)).length := by
    rw [contentAboveMedian_def, contentMedian_def]
    change (s.filter fun x : ℕ ↦ decide (wordMedian s < (x : ℚ))).length = _
    rw [hv, filter_cast_gt_eq]
  intro r hr
  rw [Finset.mem_filter, mem_weakFlatWeakRunsFR] at hr
  rcases hr with ⟨⟨hr_fub, hflat⟩, hcont⟩
  have hr_mem : r ∈ weakFlatWeakRunsFR a.length :=
    mem_weakFlatWeakRunsFR.mpr ⟨hr_fub, hflat⟩
  have hperm : (toWord r).Perm s := by
    change (toWord r).Perm (sortedWordOfContent a)
    conv_rhs => rw [← hcont]
    exact perm_toWord_sortedWordOfContent r
  let rs := weakAscentRuns (toWord r)
  rw [weakAscentRunCount_def]
  change rs.length ≤ contentBelowMedian a + contentAboveMedian a
  by_contra hgt
  have hk_ge : contentBelowMedian a + contentAboveMedian a + 1 ≤ rs.length := by omega
  have hsep := isChain_adj_not_rel_splitByRel (· ≤ ·) (toWord r)
  rw [← weakAscentRuns_def] at hsep
  have hne_all : ∀ u ∈ rs, u ≠ [] := fun _ h ↦ by
    dsimp only [rs] at h
    rw [weakAscentRuns_def] at h
    exact ne_nil_of_mem_splitByRel (· ≤ ·) h
  have hnonpure : ∀ i : ℕ, (hi : i + 1 < rs.length) →
      1 ≤ (rs[i].filter (· ≠ v)).length := by
    intro i hi
    by_contra h0
    have hfilt0 : (rs[i].filter (· ≠ v)).length = 0 := by omega
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hfilt0
    have hallv : ∀ x ∈ rs[i], x = v := fun x hx ↦ by
      by_contra hne
      have := hfilt0 x hx
      simp [hne] at this
    obtain ⟨hu, hv', hnot⟩ := (List.isChain_iff_getElem.mp hsep) i hi
    have hlast_eq : rs[i].getLast hu = v := hallv _ (List.getLast_mem hu)
    have hhead_eq : rs[i].head hu = v := hallv _ (List.head_mem hu)
    have hle_next := head_weakAscentRuns_le hflat (by dsimp only [rs] at hi; omega)
      (by dsimp only [rs] at hi; omega) (Nat.le_succ i) hu hv'
    change rs[i].head hu ≤ rs[i + 1].head hv' at hle_next
    change ¬ (rs[i].getLast hu ≤ rs[i + 1].head hv') at hnot
    rw [hhead_eq] at hle_next
    rw [hlast_eq] at hnot
    exact hnot hle_next
  have hs_ne : (s.filter (· ≠ v)).length = contentBelowMedian a + contentAboveMedian a := by
    have hpart := length_filter_partition_rat s (v : ℚ)
    rw [filter_cast_lt_eq, filter_cast_eq_eq, filter_cast_gt_eq] at hpart
    have heqv_s : (s.filter (· = v)).length + (s.filter (· ≠ v)).length = s.length := by
      induction s with
      | nil => simp
      | cons x xs ih =>
        by_cases hxv : x = v
        · rw [List.filter_cons_of_pos (by simp [hxv]), List.filter_cons_of_neg (by simp [hxv]),
            List.length_cons, List.length_cons]
          omega
        · rw [List.filter_cons_of_neg (by simp [hxv]), List.filter_cons_of_pos (by simp [hxv]),
            List.length_cons, List.length_cons]
          omega
    omega
  have hsum_ne : ((toWord r).filter (· ≠ v)).length =
      contentBelowMedian a + contentAboveMedian a := by
    rw [← hs_ne]
    exact (hperm.filter _).length_eq
  have hsum_all := sum_filter_weakAscentRuns (w := toWord r) (· ≠ v)
  rw [sum_list_nat_eq_sum_fin] at hsum_all
  have hsum_all' : (∑ i : Fin rs.length, (rs[i.1].filter (· ≠ v)).length) =
      contentBelowMedian a + contentAboveMedian a := by
    have hlm : (rs.map fun u ↦ (u.filter (· ≠ v)).length).length = rs.length :=
      List.length_map _
    have heqv := Fintype.sum_equiv (finCongr hlm)
      (fun i : Fin ((rs.map fun u ↦ (u.filter (· ≠ v)).length).length) ↦
        (rs.map fun u ↦ (u.filter (· ≠ v)).length)[i.1])
      (fun i : Fin rs.length ↦ (rs[i.1].filter (· ≠ v)).length)
      (fun i ↦ by simp [rs])
    exact heqv.symm.trans (hsum_all.trans hsum_ne)
  have hkm : rs.length = (rs.length - 1) + 1 := by omega
  have hsplit_sum :
      (∑ i : Fin (rs.length - 1), ((rs[i.1]'(by omega)).filter (· ≠ v)).length) +
      ((rs[rs.length - 1]'(by omega)).filter (· ≠ v)).length =
        contentBelowMedian a + contentAboveMedian a := by
    have h1 : (∑ i : Fin rs.length, (rs[i.1].filter (· ≠ v)).length) =
        ∑ i : Fin ((rs.length - 1) + 1), ((rs[i.1]'(by omega)).filter (· ≠ v)).length :=
      Fintype.sum_equiv (finCongr hkm) _ _ (fun _ ↦ rfl)
    rw [h1, Fin.sum_univ_castSucc] at hsum_all'
    simpa [Fin.val_castSucc, Fin.val_last, ← hkm] using hsum_all'
  have hfront_ge : rs.length - 1 ≤
      ∑ i : Fin (rs.length - 1), ((rs[i.1]'(by omega)).filter (· ≠ v)).length := by
    calc
      rs.length - 1 = ∑ _i : Fin (rs.length - 1), 1 := by simp
      _ ≤ ∑ i : Fin (rs.length - 1), ((rs[i.1]'(by omega)).filter (· ≠ v)).length :=
        Finset.sum_le_sum fun i _ ↦ hnonpure i.1 (by omega)
  have hk_exact : rs.length - 1 = contentBelowMedian a + contentAboveMedian a := by omega
  have hlast_zero : ((rs[rs.length - 1]'(by omega)).filter (· ≠ v)).length = 0 := by omega
  have heach_one : ∀ i : Fin (rs.length - 1), ((rs[i.1]'(by omega)).filter (· ≠ v)).length = 1 := by
    intro i
    have hge1 := hnonpure i.1 (by omega)
    by_contra hne1
    have hge2 : 2 ≤ ((rs[i.1]'(by omega)).filter (· ≠ v)).length := by omega
    have hrest : (rs.length - 1) - 1 ≤
        ∑ j ∈ Finset.univ.erase i, ((rs[j.1]'(by omega)).filter (· ≠ v)).length := by
      calc
        (rs.length - 1) - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        _ ≤ ∑ j ∈ Finset.univ.erase i, ((rs[j.1]'(by omega)).filter (· ≠ v)).length :=
          Finset.sum_le_sum fun j _ ↦ hnonpure j.1 (by omega)
    have hadd := Finset.add_sum_erase Finset.univ
      (fun j : Fin (rs.length - 1) ↦ ((rs[j.1]'(by omega)).filter (· ≠ v)).length)
      (Finset.mem_univ i)
    omega
  have hend : ∀ i : Fin (rs.length - 1), ∃ (hu : rs[i.1]'(by omega) ≠ []),
      ((rs[i.1]'(by omega)).head hu < v ∧ (rs[i.1]'(by omega)).getLast hu = v) ∨
      ((rs[i.1]'(by omega)).head hu = v ∧ v < (rs[i.1]'(by omega)).getLast hu) := by
    intro i
    have hch : (rs[i.1]'(by omega)).IsChain (· ≤ ·) := by
      have hm : rs[i.1]'(by omega) ∈ splitByRel (· ≤ ·) (toWord r) := by
        rw [← weakAscentRuns_def]; exact List.getElem_mem (by dsimp only [rs]; omega)
      exact isChain_of_mem_splitByRel (· ≤ ·) hm
    have hlen2 := two_le_length_of_lt_last hr_mem
      (by dsimp only [rs]; omega : i.1 + 1 < (weakAscentRuns (toWord r)).length)
    exact sorted_run_endpoints_of_unique_nonv hch hlen2 (heach_one i)
  let I_lt : Finset (Fin (rs.length - 1)) := Finset.univ.filter fun i ↦
    (rs[i.1]'(by omega)).head (hne_all _ (List.getElem_mem (by omega))) < v
  have hI_ne : I_lt.Nonempty := by
    have hw_lt : 0 < ((toWord r).filter (· < v)).length := by
      rw [(hperm.filter _).length_eq, ← hm_eq]; exact hmpos
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hw_lt
    rw [List.mem_filter] at hx
    obtain ⟨hxw, hxv⟩ := hx
    have hxv' : x < v := by simpa using hxv
    rw [← flatten_splitByRel (· ≤ ·) (toWord r), ← weakAscentRuns_def, List.mem_flatten] at hxw
    obtain ⟨u, hu, hxu⟩ := hxw
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have hnot_last : idx ≠ rs.length - 1 := by
      intro heq
      have h0 : ((rs[idx]'(by dsimp only [rs]; exact hidx)).filter (· ≠ v)).length = 0 := by
        have heq_elem : rs[idx]'(by dsimp only [rs]; exact hidx) =
            rs[rs.length - 1]'(by omega) := by
          congr 1
        rw [heq_elem]
        exact hlast_zero
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
      have := h0 x hxu
      simp [show x ≠ v by omega] at this
    have hidx' : idx < rs.length - 1 := by dsimp only [rs] at hnot_last ⊢; omega
    refine ⟨⟨idx, hidx'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    obtain ⟨hu', hor⟩ := hend ⟨idx, hidx'⟩
    rcases hor with ⟨hlt, _⟩ | ⟨heqv, _⟩
    · exact hlt
    · have hch : (rs[idx]).IsChain (· ≤ ·) := by
        have hm : rs[idx] ∈ splitByRel (· ≤ ·) (toWord r) := by
          rw [← weakAscentRuns_def]; exact List.getElem_mem hidx
        exact isChain_of_mem_splitByRel (· ≤ ·) hm
      have hpw_u := List.isChain_iff_pairwise.mp hch
      obtain ⟨a₀, as₀, has₀⟩ := List.exists_cons_of_ne_nil hu'
      rw [has₀, List.pairwise_cons] at hpw_u
      rw [has₀] at hxu
      have ha₀ : a₀ = v := by simpa [has₀] using heqv
      rcases List.mem_cons.mp hxu with rfl | hxu'
      · omega
      · have := hpw_u.1 x hxu'
        omega
  have hJ_exists : ∃ j : Fin (rs.length - 1), j ∉ I_lt := by
    have hw_gt : 0 < ((toWord r).filter (v < ·)).length := by
      rw [(hperm.filter _).length_eq, ← hM_eq]; exact hMpos
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hw_gt
    rw [List.mem_filter] at hy
    obtain ⟨hyw, hyv⟩ := hy
    have hyv' : v < y := by simpa using hyv
    rw [← flatten_splitByRel (· ≤ ·) (toWord r), ← weakAscentRuns_def, List.mem_flatten] at hyw
    obtain ⟨u, hu, hyu⟩ := hyw
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have hnot_last : idx ≠ rs.length - 1 := by
      intro heq
      have h0 : ((rs[idx]'(by dsimp only [rs]; exact hidx)).filter (· ≠ v)).length = 0 := by
        have heq_elem : rs[idx]'(by dsimp only [rs]; exact hidx) =
            rs[rs.length - 1]'(by omega) := by
          congr 1
        rw [heq_elem]
        exact hlast_zero
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
      have := h0 y hyu
      simp [show y ≠ v by omega] at this
    have hidx' : idx < rs.length - 1 := by dsimp only [rs] at hnot_last ⊢; omega
    refine ⟨⟨idx, hidx'⟩, ?_⟩
    simp only [I_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    obtain ⟨hu', hor⟩ := hend ⟨idx, hidx'⟩
    rcases hor with ⟨_, hlastv⟩ | ⟨heqv, _⟩
    · have hch : (rs[idx]).IsChain (· ≤ ·) := by
        have hm : rs[idx] ∈ splitByRel (· ≤ ·) (toWord r) := by
          rw [← weakAscentRuns_def]; exact List.getElem_mem hidx
        exact isChain_of_mem_splitByRel (· ≤ ·) hm
      have hpw_u := List.isChain_iff_pairwise.mp hch
      have hdrop := List.dropLast_append_getLast hu'
      rw [← hdrop, List.pairwise_append] at hpw_u
      rw [← hdrop, List.mem_append, List.mem_singleton] at hyu
      rcases hyu with hy' | rfl
      · have := hpw_u.2.2 y hy' _ (List.mem_singleton.mpr rfl)
        omega
      · omega
    · exact le_of_eq heqv.symm
  obtain ⟨j, hj_not⟩ := hJ_exists
  let i₀ := I_lt.max' hI_ne
  have hi₀_mem : i₀ ∈ I_lt := Finset.max'_mem I_lt hI_ne
  have hi₀_lt : (rs[i₀.1]'(by omega)).head (hne_all _ (List.getElem_mem (by omega))) < v :=
    (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_not_last : i₀.1 + 1 < rs.length - 1 := by
    by_contra hge
    have heq : i₀.1 + 1 = rs.length - 1 := by omega
    have hj_lt : j < i₀ := by
      have hne : j ≠ i₀ := fun h ↦ hj_not (h ▸ hi₀_mem)
      exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne
    have hj_head : v ≤ (rs[j.1]'(by omega)).head (hne_all _ (List.getElem_mem (by omega))) := by
      simp only [I_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
      exact hj_not
    have hmono := head_weakAscentRuns_le hflat (by omega : j.1 < rs.length)
      (by omega : i₀.1 < rs.length) (Fin.le_def.mp (le_of_lt hj_lt))
      (hne_all _ (List.getElem_mem (by omega))) (hne_all _ (List.getElem_mem (by omega)))
    change (rs[j.1]'(by omega)).head (hne_all _ (List.getElem_mem (by omega))) ≤
      (rs[i₀.1]'(by omega)).head (hne_all _ (List.getElem_mem (by omega))) at hmono
    omega
  let i₁ : Fin (rs.length - 1) := ⟨i₀.1 + 1, hi₀_not_last⟩
  have hi₁_not : i₁ ∉ I_lt := fun hmem ↦ by
    have hle_max := Finset.le_max' I_lt i₁ hmem
    have : i₁.1 ≤ i₀.1 := Fin.le_def.mp hle_max
    change i₀.1 + 1 ≤ i₀.1 at this
    omega
  have hi₀_last :
      (rs[i₀.1]'(by omega)).getLast (hne_all _ (List.getElem_mem (by omega))) = v := by
    obtain ⟨hu', hor⟩ := hend i₀
    rcases hor with ⟨_, hl⟩ | ⟨hh, _⟩
    · exact hl
    · omega
  have hi₁_head :
      (rs[i₁.1]'(by omega)).head (hne_all _ (List.getElem_mem (by omega))) = v := by
    simp only [I_lt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi₁_not
    obtain ⟨hu', hor⟩ := hend i₁
    rcases hor with ⟨hh, _⟩ | ⟨hh, _⟩
    · omega
    · exact hh
  obtain ⟨hu', hv', hnot⟩ :=
    (List.isChain_iff_getElem.mp hsep) i₀.1 (by dsimp only [rs] at hi₀_not_last; omega)
  change ¬ ((rs[i₀.1]'(by omega)).getLast hu' ≤ (rs[i₀.1 + 1]'(by omega)).head hv') at hnot
  rw [hi₀_last] at hnot
  have hi₁_head' : (rs[i₀.1 + 1]'(by omega)).head hv' = v := hi₁_head
  rw [hi₁_head'] at hnot
  exact hnot le_rfl

private theorem case4b_attainability {n : ℕ} (hn : 1 ≤ n) {a : List ℕ} (ha : IsFubiniContent a)
    (hlen : a.length = n) (hmpos : 0 < contentBelowMedian a) (hMpos : 0 < contentAboveMedian a)
    (hle : 2 * (contentBelowMedian a + contentAboveMedian a) ≤ n) :
    contentBelowMedian a + contentAboveMedian a ≤
      ((weakFlatWeakRunsFR n).filter fun r ↦ content r = a).sup fun r ↦
        weakAscentRunCount (toWord r) := by
  subst hlen
  let s := sortedWordOfContent a
  have hsum_a : a.sum = a.length := ((isFubiniContent_def a).mp ha).1
  have hslen : s.length = a.length := by rw [length_sortedWordOfContent, hsum_a]
  have hs_pw : s.Pairwise (· ≤ ·) := pairwise_le_sortedWordOfContent a
  have hs_pos : 1 ≤ s.length := by omega
  obtain ⟨⟨v, hv⟩, _⟩ := (sorted_median_bounds hs_pw hs_pos).2.2 (Or.inr (Or.inr (by
    rw [← contentMedian_def, ← contentBelowMedian_def, ← contentAboveMedian_def, hslen]
    exact hle)))
  let L := s.filter (· < v)
  let eqc := (s.filter (· = v)).length
  let R := s.filter (v < ·)
  have hLlen : L.length = contentBelowMedian a := by
    rw [contentBelowMedian_def, contentMedian_def]
    change L.length = (s.filter fun x : ℕ ↦ decide ((x : ℚ) < wordMedian s)).length
    rw [hv, filter_cast_lt_eq]
  have hRlen : R.length = contentAboveMedian a := by
    rw [contentAboveMedian_def, contentMedian_def]
    change R.length = (s.filter fun x : ℕ ↦ decide (wordMedian s < (x : ℚ))).length
    rw [hv, filter_cast_gt_eq]
  have hpart := length_filter_partition_rat s (v : ℚ)
  rw [filter_cast_lt_eq, filter_cast_eq_eq, filter_cast_gt_eq] at hpart
  have heqc_ge : L.length + R.length ≤ eqc := by
    change L.length + eqc + R.length = s.length at hpart
    omega
  have hL_lt : ∀ x ∈ L, x < v := fun x hx ↦ by simpa [L] using (List.mem_filter.mp hx).2
  have hR_gt : ∀ y ∈ R, v < y := fun y hy ↦ by simpa [R] using (List.mem_filter.mp hy).2
  have hL_pw : L.Pairwise (· ≤ ·) := hs_pw.sublist List.filter_sublist
  have hL_ne : L ≠ [] := by rw [← List.length_pos_iff, hLlen]; exact hmpos
  have hR_ne : R ≠ [] := by rw [← List.length_pos_iff, hRlen]; exact hMpos
  let LFront := L.dropLast
  let lLast := L.getLast hL_ne
  have hL_eq : LFront ++ [lLast] = L := List.dropLast_append_getLast hL_ne
  have hLFront_lt : ∀ x ∈ LFront, x < v := fun x hx ↦
    hL_lt x (hL_eq ▸ List.mem_append_left _ hx)
  have hlLast_lt : lLast < v := hL_lt lLast (List.getLast_mem hL_ne)
  let RFront := R.dropLast
  let rLast := R.getLast hR_ne
  have hR_eq : RFront ++ [rLast] = R := List.dropLast_append_getLast hR_ne
  have hRFront_gt : ∀ y ∈ RFront, v < y := fun y hy ↦
    hR_gt y (hR_eq ▸ List.mem_append_left _ hy)
  have hrLast_gt : v < rLast := hR_gt rLast (List.getLast_mem hR_ne)
  let leftPairs := LFront.map fun x ↦ [x, v]
  let midPair := [lLast, rLast]
  let rightPairs := RFront.map fun y ↦ [v, y]
  let rem := eqc - (LFront.length + RFront.length)
  have hLFront_len : LFront.length = L.length - 1 := List.length_dropLast
  have hRFront_len : RFront.length = R.length - 1 := List.length_dropLast
  have hrem_pos : 1 ≤ rem := by omega
  let lastRun := List.replicate rem v
  let runs := (leftPairs ++ [midPair]) ++ (rightPairs ++ [lastRun])
  let w := runs.flatten
  have hperm_s : w.Perm s := by
    have hpL : leftPairs.flatten.Perm (LFront ++ List.replicate LFront.length v) := by
      have hpm := perm_flatten_map_pair' (fun x ↦ x) (fun _ ↦ v) LFront
      simpa [leftPairs, List.map_const'] using hpm
    have hpR : rightPairs.flatten.Perm (List.replicate RFront.length v ++ RFront) := by
      have hpm := perm_flatten_map_pair' (fun _ ↦ v) (fun y ↦ y) RFront
      simpa [rightPairs, List.map_const'] using hpm
    have hw_eq : w = (leftPairs.flatten ++ midPair) ++ (rightPairs.flatten ++ lastRun) := by
      simp [w, runs]
    rw [hw_eq]
    have h1 : ((leftPairs.flatten ++ midPair) ++ (rightPairs.flatten ++ lastRun)).Perm
        (((LFront ++ List.replicate LFront.length v) ++ [lLast, rLast]) ++
          ((List.replicate RFront.length v ++ RFront) ++ lastRun)) :=
      (hpL.append_right midPair).append (hpR.append_right lastRun)
    have h2 : (((LFront ++ List.replicate LFront.length v) ++ [lLast, rLast]) ++
          ((List.replicate RFront.length v ++ RFront) ++ lastRun)).Perm
        ((LFront ++ [lLast]) ++
          (List.replicate LFront.length v ++ List.replicate RFront.length v ++ lastRun) ++
          (RFront ++ [rLast])) := by
      have hL1 : ((LFront ++ List.replicate LFront.length v) ++ [lLast, rLast]).Perm
          ((LFront ++ [lLast]) ++ (List.replicate LFront.length v ++ [rLast])) := by
        have hmid1 : (LFront ++ List.replicate LFront.length v ++ [lLast, rLast]).Perm
            (lLast :: (LFront ++ List.replicate LFront.length v ++ [rLast])) :=
          List.perm_middle
        have hmid2 : (lLast :: (LFront ++ List.replicate LFront.length v ++ [rLast])).Perm
            ((LFront ++ [lLast]) ++ (List.replicate LFront.length v ++ [rLast])) := by
          simp only [List.append_assoc]
          exact List.perm_middle.symm
        exact hmid1.trans hmid2
      have hR1 : ((List.replicate RFront.length v ++ RFront) ++ lastRun).Perm
          ((List.replicate RFront.length v ++ lastRun) ++ RFront) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      have hcomb := hL1.append hR1
      refine hcomb.trans ?_
      have hswap : ∀ A B C D E F : List ℕ,
          ((A ++ (B ++ C)) ++ ((D ++ E) ++ F)).Perm (A ++ (B ++ D ++ E) ++ (F ++ C)) := by
        intro A B C D E F
        simp only [List.append_assoc]
        refine List.Perm.append_left A ?_
        have hbc : (B ++ (C ++ (D ++ (E ++ F)))).Perm (B ++ (D ++ (E ++ (F ++ C)))) := by
          refine List.Perm.append_left B ?_
          simpa [List.append_assoc] using List.perm_append_comm (l₁ := C) (l₂ := D ++ E ++ F)
        simpa [List.append_assoc] using hbc
      exact hswap (LFront ++ [lLast]) (List.replicate LFront.length v) [rLast]
        (List.replicate RFront.length v) lastRun RFront
    have hrep : List.replicate LFront.length v ++ List.replicate RFront.length v ++ lastRun =
        List.replicate eqc v := by
      dsimp only [lastRun, rem]
      rw [← List.replicate_add, ← List.replicate_add]
      congr 1
      omega
    rw [hL_eq, hR_eq, hrep] at h2
    exact h1.trans (h2.trans (perm_filter_split s v).symm)
  have hruns : weakAscentRuns w = runs := by
    symm
    rw [weakAscentRuns_def, eq_splitByRel_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro u hu
      simp only [runs, List.mem_append, List.mem_singleton] at hu
      rcases hu with (hu | rfl) | (hu | rfl)
      · rw [List.mem_map] at hu
        obtain ⟨x, hx, rfl⟩ := hu
        exact ⟨List.cons_ne_nil x _,
          List.isChain_cons_cons.mpr ⟨le_of_lt (hLFront_lt x hx), by simp⟩⟩
      · exact ⟨List.cons_ne_nil lLast _,
          List.isChain_cons_cons.mpr ⟨le_of_lt (lt_trans hlLast_lt hrLast_gt), by simp⟩⟩
      · rw [List.mem_map] at hu
        obtain ⟨y, hy, rfl⟩ := hu
        exact ⟨List.cons_ne_nil v _,
          List.isChain_cons_cons.mpr ⟨le_of_lt (hRFront_gt y hy), by simp⟩⟩
      · have hne : rem ≠ 0 := by omega
        exact ⟨by simp [lastRun, hne], (List.pairwise_replicate.mpr (Or.inr le_rfl)).isChain⟩
    · have h1 : (leftPairs ++ [midPair]).IsChain
          (fun u w ↦ ∃ (hu : u ≠ []) (hw : w ≠ []), ¬ (u.getLast hu ≤ w.head hw)) := by
        refine (isChain_weak_sep_leftPairs v LFront hLFront_lt).append (by simp) ?_
        intro u hu w' hw'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw'
        subst hw'
        have hu_mem : u ∈ leftPairs := List.mem_of_getLast? hu
        rw [List.mem_map] at hu_mem
        obtain ⟨x, _, rfl⟩ := hu_mem
        refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
          List.head_cons, not_le, midPair]
        exact hlLast_lt
      have h2 : (rightPairs ++ [lastRun]).IsChain
          (fun u w ↦ ∃ (hu : u ≠ []) (hw : w ≠ []), ¬ (u.getLast hu ≤ w.head hw)) := by
        refine (isChain_weak_sep_rightPairs v RFront hRFront_gt).append (by simp) ?_
        intro u hu w' hw'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw'
        subst hw'
        have hu_mem : u ∈ rightPairs := List.mem_of_getLast? hu
        rw [List.mem_map] at hu_mem
        obtain ⟨y, hy, rfl⟩ := hu_mem
        have hne_last : lastRun ≠ [] := by simp [lastRun]; omega
        refine ⟨List.cons_ne_nil _ _, hne_last, ?_⟩
        have hlast_head? : lastRun.head? = some v := by
          have h1' : rem = (rem - 1) + 1 := by omega
          dsimp only [lastRun]
          rw [h1', List.replicate_succ]
          rfl
        have hhead : lastRun.head hne_last = v := by
          obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hlast_head?
          simp [htl]
        rw [hhead]
        simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, not_le]
        exact hRFront_gt y hy
      refine h1.append h2 ?_
      intro u hu w' hw'
      have hu_eq : u = midPair := by
        have hgl : (leftPairs ++ [midPair]).getLast? = some midPair :=
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [hgl] at hu
        exact (Option.some.inj (Option.mem_def.mp hu)).symm
      subst hu_eq
      have hw'_mem : w' ∈ rightPairs ++ [lastRun] := List.mem_of_head? hw'
      have hhead_v : ∃ hne : w' ≠ [], w'.head hne = v := by
        rw [List.mem_append, List.mem_singleton] at hw'_mem
        rcases hw'_mem with hw'_r | rfl
        · rw [List.mem_map] at hw'_r
          obtain ⟨y, _, rfl⟩ := hw'_r
          exact ⟨List.cons_ne_nil _ _, rfl⟩
        · have hne_last : lastRun ≠ [] := by simp [lastRun]; omega
          have hlast_head? : lastRun.head? = some v := by
            have h1' : rem = (rem - 1) + 1 := by omega
            dsimp only [lastRun]
            rw [h1', List.replicate_succ]
            rfl
          obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hlast_head?
          exact ⟨hne_last, by simp [htl]⟩
      obtain ⟨hw'_ne, hw'_h⟩ := hhead_v
      refine ⟨List.cons_ne_nil _ _, hw'_ne, ?_⟩
      rw [hw'_h]
      simp only [midPair, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, not_le]
      exact hrLast_gt
  have hflat : IsWeaklyFlattenedWeakAscent w := by
    rw [isWeaklyFlattenedWeakAscent_iff, weakAscentLeadingTerms_def, leadingTermsByRel_def,
      ← weakAscentRuns_def, hruns]
    have hlast_head? : lastRun.head? = some v := by
      have h1' : rem = (rem - 1) + 1 := by omega
      dsimp only [lastRun]
      rw [h1', List.replicate_succ]
      rfl
    have hfm : runs.filterMap List.head? = L ++ List.replicate (RFront.length + 1) v := by
      simp only [runs, leftPairs, rightPairs, List.filterMap_append, List.filterMap_map]
      simp only [Function.comp_def, List.head?_cons, List.filterMap_cons, hlast_head?,
        List.filterMap_nil, midPair]
      rw [filterMap_some_fn, filterMap_some_fn, List.map_id', List.map_const']
      simp only [List.append_assoc]
      rw [← hL_eq]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      exact List.replicate_succ'.symm
    rw [hfm, List.pairwise_append]
    refine ⟨hL_pw, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro x hx y hy
    rw [List.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩
    exact le_of_lt (hL_lt x hx)
  obtain ⟨hr_mem, hto⟩ := mem_filter_of_perm ha hperm_s hflat
  have hcnt : weakAscentRunCount w = contentBelowMedian a + contentAboveMedian a := by
    rw [weakAscentRunCount_def, hruns]
    simp [runs, leftPairs, rightPairs, hLFront_len, hRFront_len, hLlen, hRlen]
    omega
  calc
    contentBelowMedian a + contentAboveMedian a = weakAscentRunCount w := hcnt.symm
    _ = weakAscentRunCount (toWord _) := by rw [hto]
    _ ≤ ((weakFlatWeakRunsFR a.length).filter fun r ↦ content r = a).sup fun r ↦
          weakAscentRunCount (toWord r) :=
        Finset.le_sup (f := fun r ↦ weakAscentRunCount (toWord r)) hr_mem

/-- **Theorem `\ref{thm:sec6}`, Case 4**: if `0 < m_a` and `0 < M_a`, the maximum number of runs
of weak ascents in a weakly flattened Fubini ranking with content `a` is
`min (m_a + M_a) ((n + 1) / 2)`. -/
theorem maxWeakFlatRunsWithContent_eq_min {n : ℕ} (hn : 1 ≤ n) {a : List ℕ}
    (ha : IsFubiniContent a) (hlen : a.length = n)
    (hmpos : 0 < contentBelowMedian a) (hMpos : 0 < contentAboveMedian a) :
    maxWeakFlatRunsWithContent a =
      min (contentBelowMedian a + contentAboveMedian a) ((n + 1) / 2) := by
  rw [maxWeakFlatRunsWithContent_def, hlen]
  by_cases hgt : n < 2 * (contentBelowMedian a + contentAboveMedian a)
  · have hmin : min (contentBelowMedian a + contentAboveMedian a) ((n + 1) / 2) = (n + 1) / 2 :=
      min_eq_right (by omega)
    rw [hmin]
    apply le_antisymm
    · refine Finset.sup_le fun r hr ↦ ?_
      exact weakAscentRunCount_le_ceil_half (Finset.mem_filter.mp hr).1
    · exact case4a_attainability hn ha hlen hmpos hMpos hgt
  · have hle : 2 * (contentBelowMedian a + contentAboveMedian a) ≤ n := by omega
    have hmin : min (contentBelowMedian a + contentAboveMedian a) ((n + 1) / 2) =
        contentBelowMedian a + contentAboveMedian a :=
      min_eq_left (by omega)
    rw [hmin]
    apply le_antisymm
    · refine Finset.sup_le (case4b_bound hn ha hlen hmpos hMpos hle)
    · exact case4b_attainability hn ha hlen hmpos hMpos hle

/-- **Theorem `\ref{thm:sec6}` (combined statement)**: for every `n ≥ 1` and every valid Fubini
content `a` of length `n`, exactly one of the four mutually exclusive median cases holds for the
maximum number of runs of weak ascents among weakly flattened Fubini rankings with content `a`. -/
theorem thm_sec6 {n : ℕ} (hn : 1 ≤ n) {a : List ℕ} (ha : IsFubiniContent a) (hlen : a.length = n) :
    (contentBelowMedian a = 0 ∧ contentAboveMedian a = 0 ∧
      maxWeakFlatRunsWithContent a = 1) ∨
    (contentBelowMedian a = 0 ∧ 0 < contentAboveMedian a ∧
      maxWeakFlatRunsWithContent a = contentAboveMedian a + 1) ∨
    (contentAboveMedian a = 0 ∧ 0 < contentBelowMedian a ∧
      maxWeakFlatRunsWithContent a = contentBelowMedian a) ∨
    (0 < contentBelowMedian a ∧ 0 < contentAboveMedian a ∧
      maxWeakFlatRunsWithContent a =
        min (contentBelowMedian a + contentAboveMedian a) ((n + 1) / 2)) := by
  rcases Nat.eq_zero_or_pos (contentBelowMedian a) with hm0 | hmpos
  · rcases Nat.eq_zero_or_pos (contentAboveMedian a) with hM0 | hMpos
    · exact Or.inl ⟨hm0, hM0, maxWeakFlatRunsWithContent_eq_one_of_eq_zero hn ha hlen hm0 hM0⟩
    · exact Or.inr (Or.inl ⟨hm0, hMpos,
        maxWeakFlatRunsWithContent_eq_above_add_one hn ha hlen hm0 hMpos⟩)
  · rcases Nat.eq_zero_or_pos (contentAboveMedian a) with hM0 | hMpos
    · exact Or.inr (Or.inr (Or.inl ⟨hM0, hmpos,
        maxWeakFlatRunsWithContent_eq_below hn ha hlen hM0 hmpos⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hmpos, hMpos,
        maxWeakFlatRunsWithContent_eq_min hn ha hlen hmpos hMpos⟩))

end FixedContentMaxRuns

end Papers.arxiv_2504_06466
