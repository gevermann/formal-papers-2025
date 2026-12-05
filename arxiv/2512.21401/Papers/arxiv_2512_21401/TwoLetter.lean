module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, Chenchen Zhao, "Properties
   of plactic monoid centralizers", arXiv:2512.21401, https://arxiv.org/abs/2512.21401. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21401.TwoLetterPart1

/-!
# Section 2 (Part 2): Binary Centralizers and Strong Stability

This module completes the formalization of Section 2 of Sagan--Zhao, *"Properties of plactic
monoid centralizers"* (`arXiv:2512.21401v1`), over `Papers.arxiv_2512_21401.TwoLetterPart1`:

- **Left-`1` prepend and cancellation** (`ppm.tex:770--771`): `rowOf_cons_one`,
  `rowOf_wordPow_one_append`, and `knuthEquiv_of_wordPow_one_append_left`.
- **Two-row bound for centralizers of binary words** (Lemma 2.6):
  `lem_rowMaxBounded_of_mem_centralizer_binary`.
- **Second-row concatenation formula** (Lemma 2.7): `lem_length_rowOf_two_append`.
- **Centralizer characterizations for binary words** (Theorems 2.8–2.10):
  `thm_centralizer_binary_lt`, `thm_centralizer_binary_eq`, and `thm_centralizer_binary_gt`.
- **Singleton column invariance and strong stability** (Lemmas 2.11–2.12, Theorem 2.13):
  `lem_singletonColCount_one_wordPow`, `lem_singletonColCount_two_wordPow`,
  `thm_twoLetter_stronglyStable`, and `twoLetter_centralizer_witness`.
-/

public section

namespace Papers.arxiv_2512_21401

open Plactic TauCeti

/-! ### Left-`1` prepend and cancellation -/

private theorem getElem?_filterMap_head? {C : List (List ℕ+)} (hC : [] ∉ C) (j : ℕ) :
    (C.filterMap List.head?)[j]? = (C.getD j [])[0]? := by
  induction C generalizing j with
  | nil => simp only [List.filterMap_nil, List.getElem?_nil, List.getD_nil]
  | cons col cols ih =>
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil fun h ↦ hC (h ▸ List.mem_cons_self)
    cases j with
    | zero =>
      simp only [List.filterMap_cons, List.head?_cons, List.getElem?_cons_zero,
        List.getD_cons_zero]
    | succ j =>
      simp only [List.filterMap_cons, List.head?_cons, List.getElem?_cons_succ,
        List.getD_cons_succ]
      exact ih (fun h ↦ hC (List.mem_cons_of_mem _ h)) j

private theorem getD_zero_eq_filterMap_head (T : List (List ℕ+))
    (hT : (T.map List.length).SortedGE) :
    T.getD 0 [] = (transposeTableau T).filterMap List.head? := by
  refine List.ext_getElem? fun j ↦ ?_
  rw [getElem?_filterMap_head? (nil_notMem_transposeTableau T) j,
    ← getElem?_getD_transposeTableau hT j 0]

private theorem eq_of_getD_eq_of_nil_notMem {A B : List (List ℕ+)}
    (hA : [] ∉ A) (hB : [] ∉ B) (hget : ∀ i, A.getD i [] = B.getD i []) : A = B := by
  have hlen : A.length = B.length := by
    by_contra hcon
    rcases lt_trichotomy A.length B.length with hlt | heq | hlt
    · have hi := hget A.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at hi
      exact hB (hi.symm ▸ List.getElem_mem hlt)
    · exact hcon heq
    · have hi := hget B.length
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_default _ _ le_rfl] at hi
      exact hA (hi ▸ List.getElem_mem hlt)
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  rw [← List.getD_eq_getElem _ [] hi1, ← List.getD_eq_getElem _ [] hi2]
  exact hget i

private theorem colInsertCols_le_head {x : ℕ+} :
    ∀ {C : List (List ℕ+)}, C.IsTableauCols →
      (∀ col ∈ C, ∀ h ∈ col.head?, x ≤ h) →
      (colInsertCols x C).filterMap List.head? = x :: C.filterMap List.head? ∧
        ∀ j : ℕ, ((colInsertCols x C).getD j []).tail = (C.getD j []).tail
  | [], _, _ => by
    refine ⟨rfl, fun j ↦ ?_⟩
    cases j <;> simp only [colInsertCols_nil, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil, List.tail_cons, List.tail_nil]
  | col :: cols, hC, hx => by
    obtain ⟨hne, _, _, hcols⟩ := List.isTableauCols_cons.mp hC
    obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hxc0 : x ≤ c0 := hx (c0 :: cs) List.mem_cons_self c0 rfl
    have hcb : colBump x (c0 :: cs) = (x :: cs, some c0) := by
      simp only [colBump_cons_of_le cs hxc0]
    have hcc : colInsertCols x ((c0 :: cs) :: cols) = (x :: cs) :: colInsertCols c0 cols := by
      rw [colInsertCols_cons_of_eq_some cols (congrArg Prod.snd hcb), congrArg Prod.fst hcb]
    have hc0 : ∀ c ∈ cols, ∀ h ∈ c.head?, c0 ≤ h := by
      intro c hc h hh
      have hleft : (c0 :: cs).IsColLeft c := (List.pairwise_cons.mp hC.isChain.pairwise).1 c hc
      have hc_ne : c ≠ [] := fun h0 ↦ hcols.nil_notMem (h0 ▸ hc)
      obtain ⟨d0, ds, rfl⟩ := List.exists_cons_of_ne_nil hc_ne
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
      subst hh
      exact hleft.getElem_le 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have ih := colInsertCols_le_head hcols hc0
    rw [hcc]
    refine ⟨?_, fun j ↦ ?_⟩
    · simp only [List.filterMap_cons, List.head?_cons, ih.1]
    · cases j with
      | zero => simp only [List.getD_cons_zero, List.tail_cons]
      | succ j =>
        simp only [List.getD_cons_succ]
        exact ih.2 j

/-- Prepending `1` to `v` prepends `1` to `R_1(v)` and leaves every row `R_i(v)` (`i ≥ 2`)
unchanged. -/
theorem rowOf_cons_one (v : List ℕ+) :
    rowOf (1 :: v) 1 = 1 :: rowOf v 1 ∧ ∀ i, 2 ≤ i → rowOf (1 :: v) i = rowOf v i := by
  have hT := isTableauRows_insertionTableau v
  have hT1 := isTableauRows_insertionTableau (1 :: v)
  have hC := isTableauCols_transposeTableau hT
  have htrans : transposeTableau (insertionTableau (1 :: v)) =
      colInsertCols 1 (transposeTableau (insertionTableau v)) := by
    rw [insertionTableau_cons, transposeTableau_colInsert hT 1]
  obtain ⟨hhead, htail⟩ := colInsertCols_le_head (x := (1 : ℕ+)) hC (fun _ _ _ _ ↦ one_le)
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [rowOf_one, rowOf_one, getD_zero_eq_filterMap_head _ hT1.sortedGE_map_length,
      getD_zero_eq_filterMap_head _ hT.sortedGE_map_length, htrans, hhead]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [show k + 2 = (k + 1) + 1 from rfl, rowOf_succ, rowOf_succ]
    refine List.ext_getElem? fun j ↦ ?_
    rw [← getElem?_getD_transposeTableau hT1.sortedGE_map_length j (k + 1),
      ← getElem?_getD_transposeTableau hT.sortedGE_map_length j (k + 1), htrans]
    have htl : ∀ l : List ℕ+, l[k + 1]? = l.tail[k]? := fun l ↦ by cases l <;> simp
    rw [htl, htl, congrArg (fun l : List ℕ+ ↦ l[k]?) (htail j)]

/-- Prepending `1^k` to `v` prepends `1^k` to `R_1(v)` and leaves every row `R_i(v)` (`i ≥ 2`)
unchanged. -/
theorem rowOf_wordPow_one_append (k : ℕ) (v : List ℕ+) :
    rowOf (wordPow [1] k ++ v) 1 = wordPow [1] k ++ rowOf v 1 ∧
      ∀ i, 2 ≤ i → rowOf (wordPow [1] k ++ v) i = rowOf v i := by
  induction k with
  | zero =>
    rw [wordPow_zero, List.nil_append, List.nil_append]
    exact ⟨rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    rw [wordPow_succ, List.append_assoc, List.singleton_append]
    have h1 := rowOf_cons_one (wordPow [1] k ++ v)
    exact ⟨by rw [h1.1, ih.1, ← List.singleton_append, ← List.append_assoc],
      fun i hi ↦ (h1.2 i hi).trans (ih.2 i hi)⟩

/-- Left cancellation of `1^k` under Knuth equivalence: `1^k v ≡ 1^k w` implies `v ≡ w`. -/
theorem knuthEquiv_of_wordPow_one_append_left (k : ℕ) {v w : List ℕ+}
    (h : KnuthEquiv (wordPow [1] k ++ v) (wordPow [1] k ++ w)) : KnuthEquiv v w := by
  rw [knuthEquiv_iff_insertionTableau_eq]
  refine eq_of_getD_eq_of_nil_notMem (isTableauRows_insertionTableau v).nil_notMem
    (isTableauRows_insertionTableau w).nil_notMem fun i ↦ ?_
  rw [← rowOf_succ, ← rowOf_succ]
  cases i with
  | zero =>
    have h1 := rowOf_eq_of_knuthEquiv h 1
    rw [(rowOf_wordPow_one_append k v).1, (rowOf_wordPow_one_append k w).1] at h1
    exact List.append_cancel_left h1
  | succ i =>
    have h2 := rowOf_eq_of_knuthEquiv h (i + 2)
    rw [(rowOf_wordPow_one_append k v).2 (i + 2) (by omega),
      (rowOf_wordPow_one_append k w).2 (i + 2) (by omega)] at h2
    exact h2

/-! ### Row-bound lemma for binary centralizers (`lem:(b)`) -/

private theorem eq_wordPow_one_append_two_of_not_sublist {u : List ℕ+}
    (hu : isWordBounded 2 u) (hnot : ¬ ([2, 1] : List ℕ+).Sublist u) :
    u = wordPow [1] (mult 1 u) ++ wordPow [2] (mult 2 u) := by
  induction u with
  | nil => simp only [mult_nil, wordPow_zero, List.append_nil]
  | cons x xs ih =>
    have hxs_bdd : isWordBounded 2 xs := (isWordBounded_cons.mp hu).2
    have hx2 : (x : ℕ) ≤ 2 := (isWordBounded_cons.mp hu).1
    have hx1 : 1 ≤ (x : ℕ) := x.pos
    have hnot_xs : ¬ ([2, 1] : List ℕ+).Sublist xs :=
      fun hs ↦ hnot (hs.trans (List.sublist_cons_self x xs))
    have ih' := ih hxs_bdd hnot_xs
    rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2) with hx | hx
    · have hxeq : x = 1 := PNat.coe_injective (by change (x : ℕ) = 1; omega)
      subst hxeq
      have hm1 : mult 1 (1 :: xs) = mult 1 xs + 1 := by
        simp only [mult_def, List.count_cons, beq_self_eq_true, ↓reduceIte]
      have hm2 : mult 2 (1 :: xs) = mult 2 xs := by
        simp only [mult_def, List.count_cons, show ((1 : ℕ+) == 2) = false by decide,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hm1, hm2, wordPow_succ, List.append_assoc, List.singleton_append]
      exact congrArg (1 :: ·) ih'
    · have hxeq : x = 2 := PNat.coe_injective (by change (x : ℕ) = 2; omega)
      subst hxeq
      have h1_not : (1 : ℕ+) ∉ xs := fun h1 ↦ hnot ((List.singleton_sublist.mpr h1).cons_cons 2)
      have hm1_xs : mult 1 xs = 0 := mult_eq_zero_iff_notMem.mpr h1_not
      have hm1 : mult 1 (2 :: xs) = 0 := by
        simp only [mult_def, List.count_cons, show ((2 : ℕ+) == 1) = false by decide,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hm1_xs
      have hm2 : mult 2 (2 :: xs) = mult 2 xs + 1 := by
        simp only [mult_def, List.count_cons, beq_self_eq_true, ↓reduceIte]
      rw [hm1_xs, wordPow_zero, List.nil_append] at ih'
      rw [hm1, hm2, wordPow_zero, List.nil_append, wordPow_succ, List.singleton_append]
      exact congrArg (2 :: ·) ih'

private theorem beq_linearOrder_eq_instBEq_pnat :
    (@instBEqOfDecidableEq ℕ+ fun a b ↦ LinearOrder.toDecidableEq a b) =
      (@instBEqOfDecidableEq ℕ+ instDecidableEqPNat) :=
  congrArg (@instBEqOfDecidableEq ℕ+) (funext₂ fun _ _ ↦ Subsingleton.elim _ _)

/-- **Row-bound lemma (`lem:(b)`)**: if `u` is binary with `m_1(u), m_2(u) ≥ 1` and `w ∈ C(u)`,
then every entry in the first two rows `R_1(w), R_2(w)` is at most `2`. -/
theorem lem_rowMaxBounded_of_mem_centralizer_binary {u w : List ℕ+}
    (hu : isWordBounded 2 u) (hm1 : 1 ≤ mult 1 u) (hm2 : 1 ≤ mult 2 u)
    (hw : w ∈ centralizer u) : ∀ i ≤ 2, rowMaxBounded w i 2 := by
  by_cases hsub : ([2, 1] : List ℕ+).Sublist u
  · have hsub' : ((List.range 2).reverse.map fun i ↦ Nat.succPNat (2 - 2 + i)).Sublist u := by
      rwa [show ((List.range 2).reverse.map fun i ↦ Nat.succPNat (2 - 2 + i)) = [2, 1] by decide]
    have h12 := prop_row_cond hw hu (by omega : 1 ≤ 2) (by omega : 2 ≤ 2) hsub'
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · exact rowMaxBounded_zero w 2
    · exact h12 i hi1 hi
  · have hu_eq := eq_wordPow_one_append_two_of_not_sublist hu hsub
    have hm2_mem : (2 : ℕ+) ∈ u := mult_pos_iff_mem.mp (by omega)
    have hsub2 : ((List.range 1).reverse.map fun i ↦ Nat.succPNat (2 - 1 + i)).Sublist u := by
      rw [show ((List.range 1).reverse.map fun i ↦ Nat.succPNat (2 - 1 + i)) = [2] by decide]
      exact List.singleton_sublist.mpr hm2_mem
    have hw1 : rowMaxBounded w 1 2 :=
      prop_row_cond hw hu (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) hsub2 1 le_rfl le_rfl
    have hw2 : rowMaxBounded w 2 2 := by
      by_contra hnot2
      rw [rowMaxBounded_iff] at hnot2
      push Not at hnot2
      obtain ⟨x, hx_mem, hx_gt⟩ := hnot2
      set T := insertionTableau w
      have hT : T.IsTableauRows := isTableauRows_insertionTableau w
      have hx_mem' : x ∈ T.getD 1 [] := by rwa [← rowOf_two]
      have h2_not_row1 : (2 : ℕ+) ∉ rowOf w 1 := by
        intro h2_mem
        have hne_bump : (rowBump (2 : ℕ+) (T.getD 1 [])).2 ≠ none := by
          rw [ne_eq, rowBump_snd_eq_none_iff]
          intro hall
          have hle : (x : ℕ) ≤ 2 := hall x hx_mem'
          omega
        obtain ⟨b, hb_bump⟩ := Option.ne_none_iff_exists'.mp hne_bump
        have hb_gt : (2 : ℕ+) < b := lt_of_rowBump_snd_eq_some hb_bump
        have hb_gt_nat : 2 < (b : ℕ) := hb_gt
        have hb_not_u : b ∉ u := fun hbu ↦ by
          have := hu b hbu
          omega
        obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hm1
        let u' : List ℕ+ := wordPow [1] k' ++ wordPow [2] (mult 2 u)
        have hu_cons : u = 1 :: u' := by
          rw [hu_eq, hk', wordPow_succ, List.append_assoc, List.singleton_append]
        have hb_not_u' : b ∉ u' := fun hbu' ↦ hb_not_u (hu_cons ▸ List.mem_cons_of_mem _ hbu')
        have htrace1 : rowInsertTrace (1 : ℕ+) T 1 = some 2 :=
          rowInsertTrace_succ_eq_some_of_mem hT (rowInsertTrace_zero 1 T)
            (by rwa [← rowOf_one]) (by decide : (1 : ℕ+) < 2)
            (fun c _ h1c ↦ show (2 : ℕ) ≤ (c : ℕ) by
              have : (1 : ℕ) < (c : ℕ) := h1c; omega)
        have htrace2 : rowInsertTrace (1 : ℕ+) T 2 = some b := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, rowInsertTrace_succ, htrace1, Option.bind_some,
            hb_bump]
        have hdrop := (sum_count_rowInsert_lt_of_rowInsertTrace_succ htrace2).2
        rw [show (1 + 1 : ℕ) = 2 from rfl, beq_linearOrder_eq_instBEq_pnat] at hdrop
        have hle_right :
            ∑ r ∈ Finset.range 2, ((insertionTableau (w ++ u)).getD r []).count b ≤
              ∑ r ∈ Finset.range 2, ((rowInsert (1 : ℕ+) T).getD r []).count b := by
          have hw_eq : w ++ u = (w ++ [1]) ++ u' := by
            rw [hu_cons, List.append_assoc, List.singleton_append]
          rw [hw_eq, ← insertionTableau_append_singleton w 1]
          have hraw := sum_count_insertionTableau_append_right_le hb_not_u' (w ++ [1]) 2
          rwa [beq_linearOrder_eq_instBEq_pnat] at hraw
        have hcomm := count_getD_insertionTableau_eq_of_knuthEquiv_comm hw hb_not_u
        have heq_sum :
            ∑ r ∈ Finset.range 2, ((insertionTableau (w ++ u)).getD r []).count b =
              ∑ r ∈ Finset.range 2, (T.getD r []).count b :=
          Finset.sum_congr rfl fun r _ ↦ by
            have hr := (hcomm r).1
            rwa [beq_linearOrder_eq_instBEq_pnat] at hr
        omega
      have hw1_all : ∀ y ∈ rowOf w 1, y = 1 := by
        intro y hy
        have hy2 := hw1 y hy
        have hy1 : 1 ≤ (y : ℕ) := y.pos
        have hyne : y ≠ 2 := fun h ↦ h2_not_row1 (h ▸ hy)
        have hyne_nat : (y : ℕ) ≠ 2 := fun h ↦
          hyne (PNat.coe_injective (by change (y : ℕ) = 2; exact h))
        exact PNat.coe_injective (by change (y : ℕ) = 1; omega)
      have hwC1 : w ∈ centralizer [(1 : ℕ+)] := ((prop_C_one w).out 2 1).mp hw1_all
      have hwC1k : w ∈ centralizer (wordPow [(1 : ℕ+)] (mult 1 u)) := by
        rw [isStronglyStable_iff.mp (prop_C_singleton (1 : ℕ+)) (mult 1 u) hm1]
        exact hwC1
      have hcomm2l : KnuthEquiv (wordPow [1] (mult 1 u) ++ (wordPow [2] (mult 2 u) ++ w))
          (wordPow [1] (mult 1 u) ++ (w ++ wordPow [2] (mult 2 u))) := by
        have h1 : KnuthEquiv (wordPow [1] (mult 1 u) ++ (wordPow [2] (mult 2 u) ++ w))
            (w ++ (wordPow [1] (mult 1 u) ++ wordPow [2] (mult 2 u))) := by
          rw [← List.append_assoc, ← hu_eq]
          exact hw
        have h2 : KnuthEquiv (w ++ (wordPow [1] (mult 1 u) ++ wordPow [2] (mult 2 u)))
            (wordPow [1] (mult 1 u) ++ (w ++ wordPow [2] (mult 2 u))) := by
          simpa only [List.append_assoc] using
            (knuthEquiv_symm (mem_centralizer_iff.mp hwC1k)).append_right (wordPow [2] (mult 2 u))
        exact knuthEquiv_trans h1 h2
      have hwC2l : w ∈ centralizer (wordPow [(2 : ℕ+)] (mult 2 u)) := by
        rw [mem_centralizer_iff]
        exact knuthEquiv_of_wordPow_one_append_left (mult 1 u) hcomm2l
      have hwC2 : w ∈ centralizer [(2 : ℕ+)] := by
        rwa [isStronglyStable_iff.mp (prop_C_singleton (2 : ℕ+)) (mult 2 u) hm2] at hwC2l
      have hcol2 := mem_centralizer_singleton_iff_forall_col.mp hwC2
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_mem'
      have hab := hT.isRowAbove_getD 0
      have hj0 : j < (T.getD 0 []).length := hj.trans_le hab.length_le
      have hj_len : j < (transposeTableau T).length := by
        rw [length_transposeTableau]
        cases hT_eq : T with
        | nil => simp only [hT_eq, List.getD_nil, List.length_nil] at hj0; omega
        | cons r0 rs => simpa only [hT_eq, List.getD_cons_zero, List.headD_cons] using hj0
      let col := (transposeTableau T)[j]
      have hcol_mem : col ∈ transposeTableau T := List.getElem_mem hj_len
      have hsort : col.SortedLT := (isTableauCols_transposeTableau hT).sortedLT col hcol_mem
      have hcol_0 : col[0]? = some 1 := by
        have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 0
        rw [List.getD_eq_getElem _ _ hj_len, List.getElem?_eq_getElem hj0] at hq
        have h0_eq : (T.getD 0 [])[j] = 1 :=
          hw1_all _ (by rw [rowOf_one]; exact List.getElem_mem hj0)
        rwa [h0_eq] at hq
      have hcol_1 : col[1]? = some (T.getD 1 [])[j] := by
        have hq := getElem?_getD_transposeTableau hT.sortedGE_map_length j 1
        rw [List.getD_eq_getElem _ _ hj_len, List.getElem?_eq_getElem hj] at hq
        exact hq
      obtain ⟨h0_len, h0_val⟩ := List.getElem?_eq_some_iff.mp hcol_0
      obtain ⟨h1_len, h1_val⟩ := List.getElem?_eq_some_iff.mp hcol_1
      obtain ⟨k, hk, hcolk⟩ := List.getElem_of_mem (hcol2 col hcol_mem)
      rcases (by omega : k = 0 ∨ k = 1 ∨ 1 < k) with rfl | rfl | hk1
      · rw [h0_val] at hcolk
        exact absurd hcolk (by decide)
      · rw [h1_val] at hcolk
        rw [hcolk] at hx_gt
        exact absurd hx_gt (by decide)
      · have hlt := (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hsort))
          1 k h1_len hk hk1
        rw [h1_val, hcolk] at hlt
        have hlt_nat : ((T.getD 1 [])[j] : ℕ) < 2 := hlt
        omega
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact rowMaxBounded_zero w 2
    · exact hw1
    · exact hw2

/-! ### Second-row concatenation formula (`lem:R2(wu)`) -/

private theorem rowOf_append_two {v : List ℕ+} (hv : isWordBounded 2 v) :
    (rowOf (v ++ [2]) 2).length = (rowOf v 2).length ∧
      singletonColCount 2 (v ++ [2]) = singletonColCount 2 v + 1 ∧
      singletonColCount 1 (v ++ [2]) = singletonColCount 1 v := by
  have hle : ∀ z ∈ (insertionTableau v).headD [], z ≤ (2 : ℕ+) := by
    intro z hz
    have hz' : z ∈ (insertionTableau v).getD 0 [] := by
      cases hT : insertionTableau v with
      | nil => simp only [hT, List.headD_nil] at hz; simp only [List.not_mem_nil] at hz
      | cons r0 rs => simpa only [hT, List.headD_cons, List.getD_cons_zero] using hz
    exact hv z (mem_of_mem_insertionTableau_getD hz')
  have hr2 : rowOf (v ++ [2]) 2 = rowOf v 2 := by
    rw [rowOf_two, rowOf_two, insertionTableau_append_singleton, rowInsert_of_forall_le hle,
      getD_appendToRow 2 (Nat.zero_le _) 1]
    rfl
  have hv2 : isWordBounded 2 (v ++ [2]) :=
    isWordBounded_append.mpr ⟨hv, isWordBounded_cons.mpr ⟨by decide, isWordBounded_nil 2⟩⟩
  have h1 := singletonColCount_one_add_length_rowOf_two hv
  have h1' := singletonColCount_one_add_length_rowOf_two hv2
  have h2 := singletonColCount_two_add_length_rowOf_two hv
  have h2' := singletonColCount_two_add_length_rowOf_two hv2
  rw [hr2] at h1' h2'
  have hm1_two : mult 1 [(2 : ℕ+)] = 0 := by rw [mult_def]; decide
  have hm1 : mult 1 (v ++ [2]) = mult 1 v := by rw [mult_append, hm1_two, Nat.add_zero]
  have hm2 : mult 2 (v ++ [2]) = mult 2 v + 1 := by rw [mult_append, mult_singleton_self]
  exact ⟨congrArg List.length hr2, by omega, by omega⟩

private theorem rowOf_append_one {v : List ℕ+} (hv : isWordBounded 2 v) :
    (rowOf (v ++ [1]) 2).length = (rowOf v 2).length + min 1 (singletonColCount 2 v) ∧
      singletonColCount 2 (v ++ [1]) = singletonColCount 2 v - 1 := by
  have hv1 : isWordBounded 2 (v ++ [1]) :=
    isWordBounded_append.mpr ⟨hv, isWordBounded_cons.mpr ⟨by decide, isWordBounded_nil 2⟩⟩
  have hc2_eq : singletonColCount 2 v = (rowOf v 1).count 2 :=
    singletonColCount_two_eq_count_two_rowOf_one hv
  have hr1 := rowOf_one_eq_replicate_append hv
  have h2 := singletonColCount_two_add_length_rowOf_two hv
  have h2' := singletonColCount_two_add_length_rowOf_two hv1
  have hm2_one : mult 2 [(1 : ℕ+)] = 0 := by rw [mult_def]; decide
  have hm2 : mult 2 (v ++ [1]) = mult 2 v := by rw [mult_append, hm2_one, Nat.add_zero]
  cases hc2_val : singletonColCount 2 v with
  | zero =>
    have hc2_0 : (rowOf v 1).count 2 = 0 := by omega
    rw [hc2_0, List.replicate_zero, List.append_nil] at hr1
    have hle : ∀ z ∈ (insertionTableau v).headD [], z ≤ (1 : ℕ+) := by
      intro z hz
      have hz' : z ∈ rowOf v 1 := by
        rw [rowOf_one]
        cases hT : insertionTableau v with
        | nil => simp only [hT, List.headD_nil] at hz; simp only [List.not_mem_nil] at hz
        | cons r0 rs => simpa only [hT, List.headD_cons, List.getD_cons_zero] using hz
      rw [hr1] at hz'
      exact (List.mem_replicate.mp hz').2 ▸ le_rfl
    have hr2 : rowOf (v ++ [1]) 2 = rowOf v 2 := by
      rw [rowOf_two, rowOf_two, insertionTableau_append_singleton, rowInsert_of_forall_le hle,
        getD_appendToRow 1 (Nat.zero_le _) 1]
      rfl
    rw [hr2] at h2'
    rw [Nat.min_zero, Nat.zero_sub, hr2]
    exact ⟨rfl, by omega⟩
  | succ c2' =>
    have hrow1 : rowOf v 1 =
        List.replicate (mult 1 v) 1 ++ (2 :: List.replicate c2' 2) := by
      rw [hr1, ← hc2_eq, hc2_val, List.replicate_succ]
    have hne_T : insertionTableau v ≠ [] := by
      intro h0
      have hrow1_nil : rowOf v 1 = [] := by rw [rowOf_one, h0, List.getD_nil]
      rw [hrow1_nil] at hrow1
      have hlen := congrArg List.length hrow1
      simp only [List.length_nil, List.length_append, List.length_cons] at hlen
      omega
    obtain ⟨r0, rows, hT⟩ := List.exists_cons_of_ne_nil hne_T
    have hr0 : r0 = List.replicate (mult 1 v) 1 ++ (2 :: List.replicate c2' 2) := by
      rw [← hrow1, rowOf_one, hT, List.getD_cons_zero]
    have hbump : rowBump (1 : ℕ+) r0 =
        (List.replicate (mult 1 v) 1 ++ (1 :: List.replicate c2' 2), some 2) := by
      rw [hr0, rowBump_append 1 _ _ (fun z hz ↦ (List.mem_replicate.mp hz).2 ▸ le_rfl),
        rowBump_cons_of_lt _ (by decide : (1 : ℕ+) < 2)]
    have hrows_le : ∀ z ∈ rows.headD [], z ≤ (2 : ℕ+) := by
      intro z hz
      have hz' : z ∈ (insertionTableau v).getD 1 [] := by
        rw [hT, List.getD_cons_succ]
        cases hrows : rows with
        | nil => simp only [hrows, List.headD_nil] at hz; simp only [List.not_mem_nil] at hz
        | cons r1 _ => simpa only [hrows, List.headD_cons, List.getD_cons_zero] using hz
      exact hv z (mem_of_mem_insertionTableau_getD hz')
    have hr2_eq : rowOf (v ++ [1]) 2 = rowOf v 2 ++ [2] := by
      rw [rowOf_two, insertionTableau_append_singleton, hT,
        rowInsert_cons_of_eq_some rows (congrArg Prod.snd hbump), List.getD_cons_succ,
        rowInsert_of_forall_le hrows_le, getD_appendToRow 2 (Nat.zero_le _) 0,
        ← List.getD_cons_succ (x := r0), ← hT, ← rowOf_two]
      rfl
    have hlen : (rowOf (v ++ [1]) 2).length = (rowOf v 2).length + 1 := by
      rw [hr2_eq, List.length_append, List.length_singleton]
    rw [hlen] at h2'
    exact ⟨by rw [hlen, Nat.min_eq_left (by omega)], by omega⟩

private theorem rowOf_append_wordPow_one {v : List ℕ+} (hv : isWordBounded 2 v) (k : ℕ) :
    (rowOf (v ++ wordPow [1] k) 2).length =
        (rowOf v 2).length + min k (singletonColCount 2 v) ∧
      singletonColCount 2 (v ++ wordPow [1] k) = singletonColCount 2 v - k := by
  induction k with
  | zero =>
    rw [wordPow_zero, List.append_nil, Nat.zero_min, Nat.add_zero, Nat.sub_zero]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [wordPow_succ_right, ← List.append_assoc]
    have hv' : isWordBounded 2 (v ++ wordPow [1] k) :=
      isWordBounded_append.mpr ⟨hv, isWordBounded_wordPow
        (isWordBounded_cons.mpr ⟨by decide, isWordBounded_nil 2⟩) k⟩
    obtain ⟨hlen, hc2⟩ := rowOf_append_one hv'
    rw [hlen, hc2, ih.1, ih.2]
    exact ⟨by omega, by omega⟩

private theorem rowOf_append_wordPow_two {v : List ℕ+} (hv : isWordBounded 2 v) (k : ℕ) :
    (rowOf (v ++ wordPow [2] k) 2).length = (rowOf v 2).length := by
  induction k with
  | zero => simp only [wordPow_zero, List.append_nil]
  | succ k ih =>
    rw [wordPow_succ_right, ← List.append_assoc]
    have hv' : isWordBounded 2 (v ++ wordPow [2] k) :=
      isWordBounded_append.mpr ⟨hv, isWordBounded_wordPow
        (isWordBounded_cons.mpr ⟨by decide, isWordBounded_nil 2⟩) k⟩
    exact (rowOf_append_two hv').1.trans ih

private theorem rowOf_append_wordPow_pair {v : List ℕ+} (hv : isWordBounded 2 v) (r : ℕ) :
    (rowOf (v ++ wordPow [2, 1] r) 2).length = (rowOf v 2).length + r ∧
      singletonColCount 2 (v ++ wordPow [2, 1] r) = singletonColCount 2 v := by
  induction r with
  | zero =>
    rw [wordPow_zero, List.append_nil, Nat.add_zero]
    exact ⟨rfl, rfl⟩
  | succ r ih =>
    have hvr : isWordBounded 2 (v ++ wordPow [2, 1] r) :=
      isWordBounded_append.mpr ⟨hv, isWordBounded_wordPow
        (isWordBounded_cons.mpr ⟨by decide, isWordBounded_cons.mpr
          ⟨by decide, isWordBounded_nil 2⟩⟩) r⟩
    have hvr2 : isWordBounded 2 ((v ++ wordPow [2, 1] r) ++ [2]) :=
      isWordBounded_append.mpr ⟨hvr, isWordBounded_cons.mpr ⟨by decide, isWordBounded_nil 2⟩⟩
    rw [wordPow_succ_right, ← List.append_assoc,
      show (v ++ wordPow [2, 1] r) ++ [2, 1] = ((v ++ wordPow [2, 1] r) ++ [2]) ++ [1] by
        simp only [List.append_assoc, List.singleton_append]]
    obtain ⟨h1_len, h1_c2⟩ := rowOf_append_one hvr2
    obtain ⟨h2_len, h2_c2, _⟩ := rowOf_append_two hvr
    rw [h1_len, h1_c2, h2_len, h2_c2, ih.1, ih.2]
    exact ⟨by omega, by omega⟩

/-- **Second-row concatenation formula (`R2(wu)`)**: for any binary words `u, w`,
`#R_2(w u) = #R_2(w) + #R_2(u) + min(c_1(u), c_2(w))`. -/
theorem lem_length_rowOf_two_append {u w : List ℕ+} (hu : isWordBounded 2 u)
    (hw : isWordBounded 2 w) :
    (rowOf (w ++ u) 2).length =
      (rowOf w 2).length + (rowOf u 2).length +
        min (singletonColCount 1 u) (singletonColCount 2 w) := by
  have hcanon := (knuthEquiv_binary_canonical hu).append_left w
  rw [rowOf_eq_of_knuthEquiv hcanon 2, ← List.append_assoc, ← List.append_assoc]
  have hb_pair : isWordBounded 2 [2, 1] :=
    isWordBounded_cons.mpr ⟨by decide, isWordBounded_cons.mpr ⟨by decide, isWordBounded_nil 2⟩⟩
  have hb_one : isWordBounded 2 [1] :=
    isWordBounded_cons.mpr ⟨by decide, isWordBounded_nil 2⟩
  have hw1 : isWordBounded 2 (w ++ wordPow [2, 1] (rowOf u 2).length) :=
    isWordBounded_append.mpr ⟨hw, isWordBounded_wordPow hb_pair _⟩
  have hw2 : isWordBounded 2
      (w ++ wordPow [2, 1] (rowOf u 2).length ++ wordPow [1] (singletonColCount 1 u)) :=
    isWordBounded_append.mpr ⟨hw1, isWordBounded_wordPow hb_one _⟩
  rw [rowOf_append_wordPow_two hw2 (singletonColCount 2 u),
    (rowOf_append_wordPow_one hw1 (singletonColCount 1 u)).1,
    (rowOf_append_wordPow_pair hw (rowOf u 2).length).1,
    (rowOf_append_wordPow_pair hw (rowOf u 2).length).2]

/-! ### Centralizer characterizations for binary words (`thm <`, `thm =`, `thm >`) -/

private theorem mem_centralizer_binary_iff_min_and_rowMaxBounded {u : List ℕ+}
    (hu : isWordBounded 2 u) (hm1 : 1 ≤ mult 1 u) (hm2 : 1 ≤ mult 2 u) (w : List ℕ+) :
    w ∈ centralizer u ↔
      min (singletonColCount 1 u) (singletonColCount 2 w) =
        min (singletonColCount 1 w) (singletonColCount 2 u) ∧
      ∀ i ≤ 2, rowMaxBounded w i 2 := by
  constructor
  · intro hw
    have hrow := lem_rowMaxBounded_of_mem_centralizer_binary hu hm1 hm2 hw
    have hwb := isWordBounded_restrictLe 2 w
    have hrest := rowOf_append_restrictLe_two hu (hrow 1 (by omega)) (hrow 2 (by omega))
    have hwu_row := rowOf_eq_of_knuthEquiv hw 2
    rw [(hrest.1 2 (by omega)).1, (hrest.1 2 (by omega)).2] at hwu_row
    have hlen : (rowOf (u ++ restrictLe 2 w) 2).length =
        (rowOf (restrictLe 2 w ++ u) 2).length := congrArg List.length hwu_row
    rw [lem_length_rowOf_two_append hwb hu, lem_length_rowOf_two_append hu hwb,
      singletonColCount_restrictLe_two 1 (hrow 1 (by omega)) (hrow 2 (by omega)),
      singletonColCount_restrictLe_two 2 (hrow 1 (by omega)) (hrow 2 (by omega))] at hlen
    exact ⟨by omega, hrow⟩
  · rintro ⟨hmin, hrow⟩
    have hwb := isWordBounded_restrictLe 2 w
    have hrest := rowOf_append_restrictLe_two hu (hrow 1 (by omega)) (hrow 2 (by omega))
    have hlen : (rowOf (u ++ restrictLe 2 w) 2).length =
        (rowOf (restrictLe 2 w ++ u) 2).length := by
      rw [lem_length_rowOf_two_append hwb hu, lem_length_rowOf_two_append hu hwb,
        singletonColCount_restrictLe_two 1 (hrow 1 (by omega)) (hrow 2 (by omega)),
        singletonColCount_restrictLe_two 2 (hrow 1 (by omega)) (hrow 2 (by omega))]
      omega
    have htab : insertionTableau (u ++ restrictLe 2 w) =
        insertionTableau (restrictLe 2 w ++ u) := by
      refine insertionTableau_eq_of_isWordBounded_two
        (isWordBounded_append.mpr ⟨hu, hwb⟩) (isWordBounded_append.mpr ⟨hwb, hu⟩)
        ?_ ?_ hlen
      · rw [mult_append, mult_append]; omega
      · rw [mult_append, mult_append]; omega
    rw [mem_centralizer_iff_insertionTableau]
    refine eq_of_getD_eq_of_nil_notMem (isTableauRows_insertionTableau (u ++ w)).nil_notMem
      (isTableauRows_insertionTableau (w ++ u)).nil_notMem fun i ↦ ?_
    rw [← rowOf_succ, ← rowOf_succ]
    by_cases hi : i + 1 ≤ 2
    · rw [(hrest.1 (i + 1) hi).2, (hrest.1 (i + 1) hi).1, rowOf_succ, rowOf_succ, htab]
    · have hi3 : 3 ≤ i + 1 := by omega
      rw [(hrest.2 (i + 1) hi3).2, (hrest.2 (i + 1) hi3).1]

/-- **Binary centralizer characterization (`thm <`)**: for a binary word `u` with
`1 ≤ m_1(u) < m_2(u)`, `w ∈ C(u)` iff `(c_1(w) = c_1(u) ≤ c_2(w)` or
`c_1(w) = c_2(w) < c_1(u))` and `max R_i(w) ≤ 2` for `i ≤ 2`. -/
theorem thm_centralizer_binary_lt {u : List ℕ+} (hu : isWordBounded 2 u)
    (h1 : 1 ≤ mult 1 u) (h12 : mult 1 u < mult 2 u) (w : List ℕ+) :
    w ∈ centralizer u ↔
      ((singletonColCount 1 w = singletonColCount 1 u ∧
          singletonColCount 1 u ≤ singletonColCount 2 w) ∨
        (singletonColCount 1 w = singletonColCount 2 w ∧
          singletonColCount 2 w < singletonColCount 1 u)) ∧
      ∀ i ≤ 2, rowMaxBounded w i 2 := by
  have h2 : 1 ≤ mult 2 u := by omega
  rw [mem_centralizer_binary_iff_min_and_rowMaxBounded hu h1 h2]
  have hc1u := singletonColCount_one_add_length_rowOf_two hu
  have hc2u := singletonColCount_two_add_length_rowOf_two hu
  constructor <;> rintro ⟨hmin, hrow⟩ <;> refine ⟨?_, hrow⟩ <;> omega

/-- **Binary centralizer characterization (`thm =`)**: for a binary word `u` with
`1 ≤ m_1(u) = m_2(u)`, `w ∈ C(u)` iff `(c_1(u) ≤ min(c_1(w), c_2(w))` or
`c_1(w) = c_2(w) < c_1(u))` and `max R_i(w) ≤ 2` for `i ≤ 2`. -/
theorem thm_centralizer_binary_eq {u : List ℕ+} (hu : isWordBounded 2 u)
    (h1 : 1 ≤ mult 1 u) (heq : mult 1 u = mult 2 u) (w : List ℕ+) :
    w ∈ centralizer u ↔
      (singletonColCount 1 u ≤ min (singletonColCount 1 w) (singletonColCount 2 w) ∨
        (singletonColCount 1 w = singletonColCount 2 w ∧
          singletonColCount 2 w < singletonColCount 1 u)) ∧
      ∀ i ≤ 2, rowMaxBounded w i 2 := by
  have h2 : 1 ≤ mult 2 u := by omega
  rw [mem_centralizer_binary_iff_min_and_rowMaxBounded hu h1 h2]
  have hc1u := singletonColCount_one_add_length_rowOf_two hu
  have hc2u := singletonColCount_two_add_length_rowOf_two hu
  constructor <;> rintro ⟨hmin, hrow⟩ <;> refine ⟨?_, hrow⟩ <;> omega

/-- **Binary centralizer characterization (`thm >`)**: for a binary word `u` with
`1 ≤ m_2(u) < m_1(u)`, `w ∈ C(u)` iff `(c_2(w) = c_2(u) ≤ c_1(w)` or
`c_1(w) = c_2(w) < c_2(u))` and `max R_i(w) ≤ 2` for `i ≤ 2`. -/
theorem thm_centralizer_binary_gt {u : List ℕ+} (hu : isWordBounded 2 u)
    (h2 : 1 ≤ mult 2 u) (h21 : mult 2 u < mult 1 u) (w : List ℕ+) :
    w ∈ centralizer u ↔
      ((singletonColCount 2 w = singletonColCount 2 u ∧
          singletonColCount 2 u ≤ singletonColCount 1 w) ∨
        (singletonColCount 1 w = singletonColCount 2 w ∧
          singletonColCount 2 w < singletonColCount 2 u)) ∧
      ∀ i ≤ 2, rowMaxBounded w i 2 := by
  have h1 : 1 ≤ mult 1 u := by omega
  rw [mem_centralizer_binary_iff_min_and_rowMaxBounded hu h1 h2]
  have hc1u := singletonColCount_one_add_length_rowOf_two hu
  have hc2u := singletonColCount_two_add_length_rowOf_two hu
  constructor <;> rintro ⟨hmin, hrow⟩ <;> refine ⟨?_, hrow⟩ <;> omega

/-! ### Singleton column invariance and strong stability (`lem:c1`, `lem:c2`, `[2]^nStrong`) -/

/-- **Singleton `1`-column invariance (`lem:c1`)**: for a binary word `u` with
`1 ≤ m_1(u) ≤ m_2(u)`, `c_1(u^k) = c_1(u)` for all `k ≥ 1`. -/
theorem lem_singletonColCount_one_wordPow {u : List ℕ+} (hu : isWordBounded 2 u)
    (hm1 : 1 ≤ mult 1 u) (hm12 : mult 1 u ≤ mult 2 u) {k : ℕ} (hk : 1 ≤ k) :
    singletonColCount 1 (wordPow u k) = singletonColCount 1 u := by
  rcases eq_or_lt_of_le hm12 with heq | hlt
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => simp only [Nat.zero_add, wordPow_one]
    | succ k' ih =>
      have h_succ : wordPow u (k' + 1 + 1) = u ++ wordPow u (k' + 1) := wordPow_succ u (k' + 1)
      have huk : isWordBounded 2 (wordPow u (k' + 1)) := isWordBounded_wordPow hu (k' + 1)
      have hukk : isWordBounded 2 (wordPow u (k' + 1 + 1)) :=
        isWordBounded_wordPow hu (k' + 1 + 1)
      have hr2 := lem_length_rowOf_two_append huk hu
      rw [← h_succ] at hr2
      have h1_u := singletonColCount_one_add_length_rowOf_two hu
      have h2_u := singletonColCount_two_add_length_rowOf_two hu
      have h1_k := singletonColCount_one_add_length_rowOf_two huk
      have h1_kk := singletonColCount_one_add_length_rowOf_two hukk
      rw [mult_wordPow] at h1_k h1_kk
      have hm_succ : (k' + 1 + 1) * mult 1 u = (k' + 1) * mult 1 u + mult 1 u := by
        rw [Nat.add_one_mul]
      omega
  · have hmem : wordPow u k ∈ centralizer u := mem_centralizer_wordPow_self u k
    have hcond := ((thm_centralizer_binary_lt hu hm1 hlt (wordPow u k)).mp hmem).1
    have huk := isWordBounded_wordPow hu k
    have h1k := singletonColCount_one_add_length_rowOf_two huk
    have h2k := singletonColCount_two_add_length_rowOf_two huk
    rw [mult_wordPow] at h1k
    rw [mult_wordPow] at h2k
    have hmlt : k * mult 1 u < k * mult 2 u := Nat.mul_lt_mul_of_pos_left hlt hk
    rcases hcond with ⟨hc1, _⟩ | ⟨hc12, _⟩
    · exact hc1
    · omega

/-- **Singleton `2`-column invariance (`lem:c2`)**: for a binary word `u` with
`1 ≤ m_2(u) ≤ m_1(u)`, `c_2(u^k) = c_2(u)` for all `k ≥ 1`. -/
theorem lem_singletonColCount_two_wordPow {u : List ℕ+} (hu : isWordBounded 2 u)
    (hm2 : 1 ≤ mult 2 u) (hm21 : mult 2 u ≤ mult 1 u) {k : ℕ} (hk : 1 ≤ k) :
    singletonColCount 2 (wordPow u k) = singletonColCount 2 u := by
  rcases eq_or_lt_of_le hm21 with heq | hlt
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => simp only [Nat.zero_add, wordPow_one]
    | succ k' ih =>
      have h_succ : wordPow u (k' + 1 + 1) = wordPow u (k' + 1) ++ u :=
        wordPow_succ_right u (k' + 1)
      have huk : isWordBounded 2 (wordPow u (k' + 1)) := isWordBounded_wordPow hu (k' + 1)
      have hukk : isWordBounded 2 (wordPow u (k' + 1 + 1)) :=
        isWordBounded_wordPow hu (k' + 1 + 1)
      have hr2 := lem_length_rowOf_two_append hu huk
      rw [← h_succ] at hr2
      have h1_u := singletonColCount_one_add_length_rowOf_two hu
      have h2_u := singletonColCount_two_add_length_rowOf_two hu
      have h2_k := singletonColCount_two_add_length_rowOf_two huk
      have h2_kk := singletonColCount_two_add_length_rowOf_two hukk
      rw [mult_wordPow] at h2_k h2_kk
      have hm_succ : (k' + 1 + 1) * mult 2 u = (k' + 1) * mult 2 u + mult 2 u := by
        rw [Nat.add_one_mul]
      omega
  · have hmem : wordPow u k ∈ centralizer u := mem_centralizer_wordPow_self u k
    have hcond := ((thm_centralizer_binary_gt hu hm2 hlt (wordPow u k)).mp hmem).1
    have huk := isWordBounded_wordPow hu k
    have h1k := singletonColCount_one_add_length_rowOf_two huk
    have h2k := singletonColCount_two_add_length_rowOf_two huk
    rw [mult_wordPow] at h1k
    rw [mult_wordPow] at h2k
    have hmlt : k * mult 2 u < k * mult 1 u := Nat.mul_lt_mul_of_pos_left hlt hk
    rcases hcond with ⟨hc2, _⟩ | ⟨hc12, _⟩
    · exact hc2
    · omega

private theorem wordPow_nil (k : ℕ) : wordPow ([] : List ℕ+) k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow_succ, List.nil_append, ih]

private theorem isStronglyStable_nil : IsStronglyStable ([] : List ℕ+) :=
  isStronglyStable_iff.mpr fun k _ ↦ by rw [wordPow_nil]

private theorem eq_wordPow_singleton_of_forall_eq {a : ℕ+} {u : List ℕ+}
    (h : ∀ x ∈ u, x = a) : u = wordPow [a] u.length := by
  rw [wordPow_singleton, List.eq_replicate_iff]
  exact ⟨rfl, h⟩

/-- **Strong stability of binary words (`[2]^nStrong`)**: every word `u ∈ [2]^*` is strongly
stable (`C(u^k) = C(u)` for all `k ≥ 1`). -/
theorem thm_twoLetter_stronglyStable {u : List ℕ+} (hu : isWordBounded 2 u) :
    IsStronglyStable u := by
  by_cases hm1 : mult 1 u = 0
  · have h1_not : (1 : ℕ+) ∉ u := mult_eq_zero_iff_notMem.mp hm1
    have hall2 : ∀ x ∈ u, x = 2 := fun x hx ↦ by
      have hx2 := hu x hx
      have hx1 : 1 ≤ (x : ℕ) := x.pos
      have hxne : x ≠ 1 := fun h ↦ h1_not (h ▸ hx)
      have hxne_nat : (x : ℕ) ≠ 1 := fun h ↦
        hxne (PNat.coe_injective (by change (x : ℕ) = 1; exact h))
      exact PNat.coe_injective (by change (x : ℕ) = 2; omega)
    rcases Nat.eq_zero_or_pos u.length with hlen | hlen
    · rw [List.length_eq_zero_iff.mp hlen]
      exact isStronglyStable_nil
    · rw [eq_wordPow_singleton_of_forall_eq hall2]
      exact cor_wordPow_singleton_stronglyStable 2 hlen
  · have hm1_pos : 1 ≤ mult 1 u := Nat.pos_of_ne_zero hm1
    by_cases hm2 : mult 2 u = 0
    · have h2_not : (2 : ℕ+) ∉ u := mult_eq_zero_iff_notMem.mp hm2
      have hall1 : ∀ x ∈ u, x = 1 := fun x hx ↦ by
        have hx2 := hu x hx
        have hx1 : 1 ≤ (x : ℕ) := x.pos
        have hxne : x ≠ 2 := fun h ↦ h2_not (h ▸ hx)
        have hxne_nat : (x : ℕ) ≠ 2 := fun h ↦
          hxne (PNat.coe_injective (by change (x : ℕ) = 2; exact h))
        exact PNat.coe_injective (by change (x : ℕ) = 1; omega)
      rcases Nat.eq_zero_or_pos u.length with hlen | hlen
      · rw [List.length_eq_zero_iff.mp hlen]
        exact isStronglyStable_nil
      · rw [eq_wordPow_singleton_of_forall_eq hall1]
        exact cor_wordPow_singleton_stronglyStable 1 hlen
    · have hm2_pos : 1 ≤ mult 2 u := Nat.pos_of_ne_zero hm2
      rw [isStronglyStable_iff]
      intro k hk
      ext w
      have huk : isWordBounded 2 (wordPow u k) := isWordBounded_wordPow hu k
      have hm1k : 1 ≤ mult 1 (wordPow u k) := by
        rw [mult_wordPow]
        exact Nat.mul_pos hk hm1_pos
      have hm2k : 1 ≤ mult 2 (wordPow u k) := by
        rw [mult_wordPow]
        exact Nat.mul_pos hk hm2_pos
      rcases lt_trichotomy (mult 1 u) (mult 2 u) with h12 | heq | h21
      · have h12k : mult 1 (wordPow u k) < mult 2 (wordPow u k) := by
          rw [mult_wordPow, mult_wordPow]
          exact Nat.mul_lt_mul_of_pos_left h12 hk
        rw [thm_centralizer_binary_lt huk hm1k h12k, thm_centralizer_binary_lt hu hm1_pos h12,
          lem_singletonColCount_one_wordPow hu hm1_pos h12.le hk]
      · have heqk : mult 1 (wordPow u k) = mult 2 (wordPow u k) := by
          rw [mult_wordPow, mult_wordPow, heq]
        rw [thm_centralizer_binary_eq huk hm1k heqk, thm_centralizer_binary_eq hu hm1_pos heq,
          lem_singletonColCount_one_wordPow hu hm1_pos heq.le hk]
      · have h21k : mult 2 (wordPow u k) < mult 1 (wordPow u k) := by
          rw [mult_wordPow, mult_wordPow]
          exact Nat.mul_lt_mul_of_pos_left h21 hk
        rw [thm_centralizer_binary_gt huk hm2k h21k, thm_centralizer_binary_gt hu hm2_pos h21,
          lem_singletonColCount_two_wordPow hu hm2_pos h21.le hk]

/-- Non-degenerate binary centralizer witness on `u = [1, 2, 2]`: verifies
`thm_centralizer_binary_lt` (with `[3, 2, 1, 2, 1] ∈ C([1, 2, 2])` and
`[1, 1, 2] ∉ C([1, 2, 2])`) and `thm_twoLetter_stronglyStable`. -/
theorem twoLetter_centralizer_witness :
    isWordBounded 2 ([1, 2, 2] : List ℕ+) ∧
      1 ≤ mult 1 ([1, 2, 2] : List ℕ+) ∧
      mult 1 ([1, 2, 2] : List ℕ+) < mult 2 ([1, 2, 2] : List ℕ+) ∧
      ([3, 2, 1, 2, 1] : List ℕ+) ∈ centralizer ([1, 2, 2] : List ℕ+) ∧
      ([1, 1, 2] : List ℕ+) ∉ centralizer ([1, 2, 2] : List ℕ+) ∧
      IsStronglyStable ([1, 2, 2] : List ℕ+) := by
  have hu : isWordBounded 2 ([1, 2, 2] : List ℕ+) := by
    rw [isWordBounded_iff]
    decide
  have hm1 : 1 ≤ mult 1 ([1, 2, 2] : List ℕ+) := by
    rw [mult_def]
    decide
  have hm12 : mult 1 ([1, 2, 2] : List ℕ+) < mult 2 ([1, 2, 2] : List ℕ+) := by
    rw [mult_def, mult_def]
    decide
  have hPu : insertionTableau ([1, 2, 2] : List ℕ+) = [[1, 2, 2]] := by
    rw [show ([1, 2, 2] : List ℕ+) = ([1] ++ [2]) ++ [2] by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by decide),
      rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by decide)]
  have hc1u : singletonColCount 1 ([1, 2, 2] : List ℕ+) = 1 := by
    rw [singletonColCount_def, hPu]
    decide
  have hPw1_a : insertionTableau ([3, 2] : List ℕ+) = [[2], [3]] := by
    have hb32 : rowBump (2 : ℕ+) [3] = ([2], some 3) := by
      rw [rowBump_cons_of_lt [] (by decide)]
    rw [show ([3, 2] : List ℕ+) = [3] ++ [2] by rfl, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_some [] (congrArg Prod.snd hb32),
      congrArg Prod.fst hb32, rowInsert_nil]
  have hPw1_b : insertionTableau ([3, 2, 1] : List ℕ+) = [[1], [2], [3]] := by
    have hb12 : rowBump (1 : ℕ+) [2] = ([1], some 2) := by
      rw [rowBump_cons_of_lt [] (by decide)]
    have hb23 : rowBump (2 : ℕ+) [3] = ([2], some 3) := by
      rw [rowBump_cons_of_lt [] (by decide)]
    rw [show ([3, 2, 1] : List ℕ+) = [3, 2] ++ [1] by rfl, insertionTableau_append_singleton,
      hPw1_a, rowInsert_cons_of_eq_some [[3]] (congrArg Prod.snd hb12), congrArg Prod.fst hb12,
      rowInsert_cons_of_eq_some [] (congrArg Prod.snd hb23), congrArg Prod.fst hb23,
      rowInsert_nil]
  have hPw1_c : insertionTableau ([3, 2, 1, 2] : List ℕ+) = [[1, 2], [2], [3]] := by
    have hb21 : rowBump (2 : ℕ+) [1] = ([1, 2], none) := by
      rw [rowBump_cons_of_le [] (by decide), rowBump_nil]
    rw [show ([3, 2, 1, 2] : List ℕ+) = [3, 2, 1] ++ [2] by rfl,
      insertionTableau_append_singleton, hPw1_b,
      rowInsert_cons_of_eq_none [[2], [3]] (congrArg Prod.snd hb21), congrArg Prod.fst hb21]
  have hPw1 : insertionTableau ([3, 2, 1, 2, 1] : List ℕ+) = [[1, 1], [2, 2], [3]] := by
    have hb112 : rowBump (1 : ℕ+) [1, 2] = ([1, 1], some 2) := by
      rw [rowBump_cons_of_le [2] le_rfl, rowBump_cons_of_lt [] (by decide)]
    have hb22 : rowBump (2 : ℕ+) [2] = ([2, 2], none) := by
      rw [rowBump_cons_of_le [] le_rfl, rowBump_nil]
    rw [show ([3, 2, 1, 2, 1] : List ℕ+) = [3, 2, 1, 2] ++ [1] by rfl,
      insertionTableau_append_singleton, hPw1_c,
      rowInsert_cons_of_eq_some [[2], [3]] (congrArg Prod.snd hb112), congrArg Prod.fst hb112,
      rowInsert_cons_of_eq_none [[3]] (congrArg Prod.snd hb22), congrArg Prod.fst hb22]
  have hPw2 : insertionTableau ([1, 1, 2] : List ℕ+) = [[1, 1, 2]] := by
    rw [show ([1, 1, 2] : List ℕ+) = ([1] ++ [1]) ++ [2] by rfl,
      insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by decide),
      rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by decide)]
  have hw1_mem : ([3, 2, 1, 2, 1] : List ℕ+) ∈ centralizer ([1, 2, 2] : List ℕ+) := by
    rw [thm_centralizer_binary_lt hu hm1 hm12]
    refine ⟨Or.inr ?_, fun i hi ↦ ?_⟩
    · have hc1 : singletonColCount 1 ([3, 2, 1, 2, 1] : List ℕ+) = 0 := by
        rw [singletonColCount_def, hPw1]; decide
      have hc2 : singletonColCount 2 ([3, 2, 1, 2, 1] : List ℕ+) = 0 := by
        rw [singletonColCount_def, hPw1]; decide
      rw [hc1, hc2, hc1u]
      exact ⟨rfl, Nat.zero_lt_one⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact rowMaxBounded_zero _ 2
      · rw [rowMaxBounded_iff, rowOf_one, hPw1]; decide
      · rw [rowMaxBounded_iff, rowOf_two, hPw1]; decide
  have hw2_not : ([1, 1, 2] : List ℕ+) ∉ centralizer ([1, 2, 2] : List ℕ+) := by
    rw [thm_centralizer_binary_lt hu hm1 hm12]
    have hc1 : singletonColCount 1 ([1, 1, 2] : List ℕ+) = 2 := by
      rw [singletonColCount_def, hPw2]; decide
    have hc2 : singletonColCount 2 ([1, 1, 2] : List ℕ+) = 1 := by
      rw [singletonColCount_def, hPw2]; decide
    rw [hc1, hc2, hc1u]
    omega
  exact ⟨hu, hm1, hm12, hw1_mem, hw2_not, thm_twoLetter_stronglyStable hu⟩

end Papers.arxiv_2512_21401
