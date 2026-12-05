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

public import Papers.arxiv_2512_21401.Defs

/-!
# Section 2 (Part 1): Singleton Powers, Binary Tableaux, and Restriction Lemma

This module formalizes the first part of Section 2 of Sagan--Zhao, *"Properties of plactic monoid
centralizers"* (`arXiv:2512.21401v1`), over canonical `PaperLib.Combinatorics.Plactic` and
`Papers.arxiv_2512_21401.Defs` carriers:

- **Singleton power strong stability** (Corollary 2.2): `cor_wordPow_singleton_stronglyStable`.
- **Binary tableau structure**: row-index lower bounds, two-row shape bounds, explicit row and
  column decompositions, singleton column count identities `c_a(v) = m_a(v) - #R_2(v)`, and
  canonical Knuth decomposition for binary words.
- **Restriction stability under insertion** (Lemma 2.3): `lem_w_bar` and its general
  `rowMaxBounded w 1 2 → rowMaxBounded w 2 2` counterpart `rowOf_append_restrictLe_two`.
-/

public section

namespace Papers.arxiv_2512_21401

open Plactic TauCeti

/-! ### Strong stability of singleton powers (`Cor a^n`) -/

/-- For any letter `a : ℕ+` and exponent `n ≥ 1`, the singleton power `a^n` is strongly
stable (`C((a^n)^k) = C(a^n)` for all `k ≥ 1`). -/
theorem cor_wordPow_singleton_stronglyStable (a : ℕ+) {n : ℕ} (hn : 1 ≤ n) :
    IsStronglyStable (wordPow [a] n) := by
  rw [isStronglyStable_iff]
  intro k hk
  have h1 : IsStronglyStable [a] := prop_C_singleton a
  rw [isStronglyStable_iff] at h1
  have hnk : 1 ≤ n * k := Nat.mul_pos hn hk
  rw [← wordPow_mul [a] n k, h1 (n * k) hnk, h1 n hn]

/-! ### Binary tableau structure and canonical decompositions -/

private theorem add_one_le_of_mem_getElem_isTableauRows {T : List (List ℕ+)}
    (hT : T.IsTableauRows) :
    ∀ {k j : ℕ} (hk : k < T.length) (_hj : j < T[k].length), k + 1 ≤ (T[k][j] : ℕ)
  | 0, j, hk, hj => T[0][j].pos
  | k + 1, j, hk, hj => by
    have hk' : k < T.length := Nat.lt_of_succ_lt hk
    have hpw := List.pairwise_iff_getElem.mp hT.isChain.pairwise
    have hab : T[k].IsRowAbove T[k + 1] := hpw k (k + 1) hk' hk (Nat.lt_succ_self k)
    have hj' : j < T[k].length := hj.trans_le hab.length_le
    have ih := add_one_le_of_mem_getElem_isTableauRows hT hk' hj'
    have hlt : (T[k][j] : ℕ) < (T[k + 1][j] : ℕ) := hab.getElem_lt j hj' hj
    omega

private theorem add_one_le_of_mem_getD_isTableauRows {T : List (List ℕ+)}
    (hT : T.IsTableauRows) {i : ℕ} {x : ℕ+} (hx : x ∈ T.getD i []) :
    i + 1 ≤ (x : ℕ) := by
  by_cases hi : i < T.length
  · rw [List.getD_eq_getElem _ _ hi] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact add_one_le_of_mem_getElem_isTableauRows hT hi hj
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)] at hx
    simp at hx

/-- Any entry appearing in any row `T.getD i []` of `P(w)` belongs to `w`. -/
theorem mem_of_mem_insertionTableau_getD {w : List ℕ+} {i : ℕ} {x : ℕ+}
    (hx : x ∈ (insertionTableau w).getD i []) : x ∈ w := by
  refine (flatten_insertionTableau_perm w).subset ?_
  by_cases hi : i < (insertionTableau w).length
  · rw [List.getD_eq_getElem _ _ hi] at hx
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hi, hx⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)] at hx
    simp at hx

/-- For any `m`-bounded word `w`, every row of `P(w)` with 1-based index `i > m` is empty. -/
theorem rowOf_eq_nil_of_isWordBounded {m : ℕ} {w : List ℕ+} (hw : isWordBounded m w)
    {i : ℕ} (hi : m < i) : rowOf w i = [] := by
  rcases i with _ | j
  · exact rowOf_zero w
  · rw [rowOf_succ]
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ ?_
    have hlo := add_one_le_of_mem_getD_isTableauRows (isTableauRows_insertionTableau w) hx
    have hhi := hw x (mem_of_mem_insertionTableau_getD hx)
    omega

/-- For any `m`-bounded word `w`, `P(w)` has at most `m` rows. -/
theorem length_insertionTableau_le_of_isWordBounded {m : ℕ} {w : List ℕ+}
    (hw : isWordBounded m w) : (insertionTableau w).length ≤ m := by
  by_contra hlt
  have hm : m < (insertionTableau w).length := lt_of_not_ge hlt
  have hne : (insertionTableau w)[m] ≠ [] := fun h ↦
    (isTableauRows_insertionTableau w).nil_notMem (h ▸ List.getElem_mem hm)
  have hnil : rowOf w (m + 1) = [] := rowOf_eq_nil_of_isWordBounded hw (Nat.lt_succ_self m)
  rw [rowOf_succ, List.getD_eq_getElem _ _ hm] at hnil
  exact hne hnil

private theorem mem_rowOf_two_eq_two {w : List ℕ+} (hw : isWordBounded 2 w) {x : ℕ+}
    (hx : x ∈ rowOf w 2) : x = 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, rowOf_succ] at hx
  have hlo := add_one_le_of_mem_getD_isTableauRows (isTableauRows_insertionTableau w) hx
  have hhi := hw x (mem_of_mem_insertionTableau_getD hx)
  exact PNat.coe_injective (by change (x : ℕ) = 2; omega)

/-- For any binary word `w`, the second row `R_2(w)` consists exclusively of `2`s. -/
theorem rowOf_two_eq_replicate {w : List ℕ+} (hw : isWordBounded 2 w) :
    rowOf w 2 = List.replicate (rowOf w 2).length 2 := by
  rw [List.eq_replicate_iff]
  exact ⟨rfl, fun x hx ↦ mem_rowOf_two_eq_two hw hx⟩

private theorem insertionTableau_binary_cases {w : List ℕ+} (hw : isWordBounded 2 w) :
    insertionTableau w = [] ∨
      (∃ r0, insertionTableau w = [r0] ∧ rowOf w 1 = r0 ∧ rowOf w 2 = []) ∨
      (∃ r0 r1, insertionTableau w = [r0, r1] ∧ rowOf w 1 = r0 ∧ rowOf w 2 = r1) := by
  have hlen := length_insertionTableau_le_of_isWordBounded hw
  match hT : insertionTableau w with
  | [] => exact Or.inl rfl
  | [r0] =>
    exact Or.inr (Or.inl ⟨r0, rfl, by simp [hT], by simp [hT]⟩)
  | [r0, r1] =>
    exact Or.inr (Or.inr ⟨r0, r1, rfl, by simp [hT], by simp [hT]⟩)
  | _ :: _ :: _ :: _ =>
    rw [hT] at hlen
    simp at hlen

/-- In a binary word `w`, every `1` appears in the first row `R_1(w)`. -/
theorem count_one_rowOf_one {w : List ℕ+} (hw : isWordBounded 2 w) :
    (rowOf w 1).count 1 = mult 1 w := by
  rw [← mult_eq_insertionTableau_flatten]
  have h2 : (rowOf w 2).count 1 = 0 := by
    rw [List.count_eq_zero]
    intro h
    exact absurd (mem_rowOf_two_eq_two hw h) (by decide)
  rcases insertionTableau_binary_cases hw with h | ⟨r0, h, hr1, _⟩ | ⟨r0, r1, h, hr1, hr2⟩
  · simp [h]
  · rw [h, List.flatten_singleton, ← hr1]
  · rw [h, List.flatten_cons, List.flatten_singleton, List.count_append, ← hr1, ← hr2, h2,
      Nat.add_zero]

/-- In a binary word `w`, `#_2(R_1(w)) + #R_2(w) = m_2(w)`. -/
theorem count_two_rowOf_one_add_length_rowOf_two {w : List ℕ+} (hw : isWordBounded 2 w) :
    (rowOf w 1).count 2 + (rowOf w 2).length = mult 2 w := by
  rw [← mult_eq_insertionTableau_flatten]
  have h2 : (rowOf w 2).count 2 = (rowOf w 2).length := by
    conv_lhs => rw [rowOf_two_eq_replicate hw]
    simp
  rcases insertionTableau_binary_cases hw with h | ⟨r0, h, hr1, hr2⟩ | ⟨r0, r1, h, hr1, hr2⟩
  · simp [h]
  · rw [h, List.flatten_singleton, ← hr1, hr2, List.length_nil, Nat.add_zero]
  · rw [h, List.flatten_cons, List.flatten_singleton, List.count_append, ← hr1, ← hr2, h2]

private theorem sortedLE_binary_eq_replicate_append {l : List ℕ+} (hs : l.SortedLE)
    (hb : ∀ x ∈ l, (x : ℕ) ≤ 2) :
    l = List.replicate (l.count 1) 1 ++ List.replicate (l.count 2) 2 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs_s : xs.SortedLE := (List.sortedLE_cons.mp hs).2
    have hxs_b : ∀ y ∈ xs, (y : ℕ) ≤ 2 := fun y hy ↦ hb y (List.mem_cons_of_mem _ hy)
    have ih' := ih hxs_s hxs_b
    have hx2 := hb x List.mem_cons_self
    have hx1 : 1 ≤ (x : ℕ) := x.pos
    rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2) with hx | hx
    · have hxeq : x = 1 := PNat.coe_injective (by change (x : ℕ) = 1; omega)
      subst hxeq
      have h12 : (1 : ℕ+) ≠ 2 := by decide
      rw [List.count_cons, List.count_cons, beq_self_eq_true, beq_false_of_ne h12]
      simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
      conv_lhs => rw [ih']
      rfl
    · have hxeq : x = 2 := PNat.coe_injective (by change (x : ℕ) = 2; omega)
      subst hxeq
      have hxs2 : ∀ y ∈ xs, y = 2 := by
        intro y hy
        have hle : (2 : ℕ+) ≤ y := (List.sortedLE_cons.mp hs).1 y hy
        have hle2 := hxs_b y hy
        exact PNat.coe_injective (by
          have : (2 : ℕ) ≤ (y : ℕ) := hle; change (y : ℕ) = 2; omega)
      have hc1 : xs.count 1 = 0 := List.count_eq_zero.mpr fun h ↦ absurd (hxs2 1 h) (by decide)
      have h21 : (2 : ℕ+) ≠ 1 := by decide
      simp only [hc1, List.replicate_zero, List.nil_append] at ih'
      rw [List.count_cons, List.count_cons, beq_false_of_ne h21, beq_self_eq_true]
      simp only [Bool.false_eq_true, ↓reduceIte, hc1, List.replicate_succ]
      exact congrArg (2 :: ·) ih'

/-- For any binary word `w`, `R_1(w)` is `1^{m_1(w)} ++ 2^{#_2(R_1(w))}`. -/
theorem rowOf_one_eq_replicate_append {w : List ℕ+} (hw : isWordBounded 2 w) :
    rowOf w 1 =
      List.replicate (mult 1 w) 1 ++ List.replicate ((rowOf w 1).count 2) 2 := by
  have hb : ∀ x ∈ rowOf w 1, (x : ℕ) ≤ 2 := fun x hx ↦
    hw x (mem_of_mem_insertionTableau_getD (by simpa [rowOf_one] using hx))
  rw [← count_one_rowOf_one hw]
  exact sortedLE_binary_eq_replicate_append (sortedLE_rowOf w 1) hb

private theorem length_rowOf_two_le_mult_one {w : List ℕ+} (hw : isWordBounded 2 w) :
    (rowOf w 2).length ≤ mult 1 w := by
  have hT := isTableauRows_insertionTableau w
  have hab : (rowOf w 1).IsRowAbove (rowOf w 2) := by
    simpa [rowOf_one, rowOf_two] using hT.isRowAbove_getD 0
  have hall1 : ∀ j, (hj : j < (rowOf w 2).length) →
      (rowOf w 1)[j]'(hj.trans_le hab.length_le) = 1 := by
    intro j hj
    have hj1 : j < (rowOf w 1).length := hj.trans_le hab.length_le
    have hlt := hab.getElem_lt j hj1 hj
    rw [mem_rowOf_two_eq_two hw (List.getElem_mem hj)] at hlt
    have hpos : 1 ≤ ((rowOf w 1)[j] : ℕ) := (rowOf w 1)[j].pos
    exact PNat.coe_injective (by
      have : ((rowOf w 1)[j] : ℕ) < 2 := hlt; change ((rowOf w 1)[j] : ℕ) = 1; omega)
  have hpref : List.replicate (rowOf w 2).length (1 : ℕ+) <+: rowOf w 1 := by
    refine ⟨(rowOf w 1).drop (rowOf w 2).length, ?_⟩
    conv_rhs => rw [← List.take_append_drop (rowOf w 2).length (rowOf w 1)]
    congr 1
    refine List.ext_getElem
      (by rw [List.length_replicate, List.length_take, Nat.min_eq_left hab.length_le])
      fun j hj1 _ ↦ ?_
    simp only [List.length_replicate] at hj1
    rw [List.getElem_replicate, List.getElem_take]
    exact (hall1 j hj1).symm
  rw [← count_one_rowOf_one hw]
  obtain ⟨t, ht⟩ := hpref
  rw [← ht, List.count_append, List.count_replicate]
  simp

private theorem transposeTableau_binary_helper {r c1 c2 : ℕ}
    {r0 r1 : List ℕ+} (hr0 : r0 = List.replicate (r + c1) 1 ++ List.replicate c2 2)
    (hr1 : r1 = List.replicate r 2) :
    transposeTableau [r0, r1] =
      List.replicate r [(1 : ℕ+), 2] ++ List.replicate c1 [1] ++ List.replicate c2 [2] := by
  have hlen : (transposeTableau [r0, r1]).length =
      (List.replicate r [(1 : ℕ+), 2] ++ List.replicate c1 [1] ++
        List.replicate c2 [2]).length := by
    rw [length_transposeTableau, List.headD_cons, hr0]
    simp only [List.length_append, List.length_replicate]
  refine List.ext_getElem hlen fun j hj1 _ ↦ ?_
  rw [length_transposeTableau, List.headD_cons, hr0, List.length_append, List.length_replicate,
    List.length_replicate] at hj1
  rw [getElem_transposeTableau _ j (by simpa [length_transposeTableau, hr0] using hj1)]
  have hr0_j : r0[j]? = if j < r + c1 then some (1 : ℕ+) else some (2 : ℕ+) := by
    rw [hr0]
    by_cases h : j < r + c1
    · simp only [h, ↓reduceIte]
      rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate]
      simp [h]
    · simp only [h, ↓reduceIte]
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        List.getElem?_replicate]
      simp [show j - (r + c1) < c2 by omega]
  have hr1_j : r1[j]? = if j < r then some (2 : ℕ+) else none := by
    rw [hr1, List.getElem?_replicate]
  simp only [List.filterMap_cons, List.filterMap_nil, hr0_j, hr1_j]
  by_cases hjr : j < r
  · have hjrc : j < r + c1 := by omega
    simp only [hjr, hjrc, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
  · by_cases hjrc : j < r + c1
    · simp only [hjr, hjrc, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_replicate]
    · simp only [hjr, hjrc, ↓reduceIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

/-- Explicit column decomposition of `P(w)` for any binary word `w`: `r` columns `[1, 2]`,
`m_1(w) - r` columns `[1]`, and `#_2(R_1(w))` columns `[2]`. -/
theorem transposeTableau_binary_eq {w : List ℕ+} (hw : isWordBounded 2 w) :
    transposeTableau (insertionTableau w) =
      List.replicate (rowOf w 2).length [1, 2] ++
        List.replicate (mult 1 w - (rowOf w 2).length) [1] ++
        List.replicate ((rowOf w 1).count 2) [2] := by
  have hr0 := rowOf_one_eq_replicate_append hw
  have hle := length_rowOf_two_le_mult_one hw
  have hr0' : rowOf w 1 =
      List.replicate ((rowOf w 2).length + (mult 1 w - (rowOf w 2).length)) 1 ++
        List.replicate ((rowOf w 1).count 2) 2 := by
    conv_lhs => rw [hr0]
    rw [Nat.add_sub_cancel' hle]
  have hr1 := rowOf_two_eq_replicate hw
  rcases insertionTableau_binary_cases hw with h | ⟨_, h, hr1_eq, hr2_eq⟩ |
    ⟨_, _, h, hr1_eq, hr2_eq⟩
  · have hw_nil : w = [] := List.eq_nil_iff_length_eq_zero.mpr
      (by simpa [h] using (flatten_insertionTableau_perm w).symm.length_eq)
    subst hw_nil
    rw [rowOf_one, rowOf_two, mult_nil, h]
    simp
  · have hr2_len : (rowOf w 2).length = 0 := by rw [hr2_eq]; rfl
    rw [hr2_len, Nat.sub_zero, List.replicate_zero, List.nil_append, h, ← hr1_eq]
    have h1 : transposeTableau [rowOf w 1] = (rowOf w 1).map fun x ↦ [x] := by
      refine List.ext_getElem (by simp [length_transposeTableau]) fun j hj1 hj2 ↦ ?_
      rw [getElem_transposeTableau _ j hj1, List.getElem_map]
      simp [List.getElem?_eq_getElem (by simpa using hj2)]
    rw [h1]
    conv_lhs => rw [hr0]
    simp [List.map_replicate]
  · rw [h, ← hr1_eq, ← hr2_eq]
    exact transposeTableau_binary_helper hr0' hr1

/-- For any binary word `w`, `c_1(w) + #R_2(w) = m_1(w)`. -/
theorem singletonColCount_one_add_length_rowOf_two {w : List ℕ+} (hw : isWordBounded 2 w) :
    singletonColCount 1 w + (rowOf w 2).length = mult 1 w := by
  have htr := transposeTableau_binary_eq hw
  have hc : (transposeTableau (insertionTableau w)).count [1] =
      mult 1 w - (rowOf w 2).length := by
    rw [htr, List.count_append, List.count_append, List.count_replicate, List.count_replicate,
      List.count_replicate]
    simp
  change (transposeTableau (insertionTableau w)).count [1] + (rowOf w 2).length = mult 1 w
  rw [hc]
  exact Nat.sub_add_cancel (length_rowOf_two_le_mult_one hw)

/-- For any binary word `w`, `c_2(w) = #_2(R_1(w))`. -/
theorem singletonColCount_two_eq_count_two_rowOf_one {w : List ℕ+} (hw : isWordBounded 2 w) :
    singletonColCount 2 w = (rowOf w 1).count 2 := by
  have htr := transposeTableau_binary_eq hw
  change (transposeTableau (insertionTableau w)).count [2] = (rowOf w 1).count 2
  rw [htr, List.count_append, List.count_append, List.count_replicate, List.count_replicate,
    List.count_replicate]
  simp

/-- For any binary word `w`, `c_2(w) + #R_2(w) = m_2(w)`. -/
theorem singletonColCount_two_add_length_rowOf_two {w : List ℕ+} (hw : isWordBounded 2 w) :
    singletonColCount 2 w + (rowOf w 2).length = mult 2 w := by
  rw [singletonColCount_two_eq_count_two_rowOf_one hw]
  exact count_two_rowOf_one_add_length_rowOf_two hw

/-- Two binary words with identical letter multiplicities and identical second-row lengths have
equal insertion tableaux. -/
theorem insertionTableau_eq_of_isWordBounded_two {u v : List ℕ+}
    (hu : isWordBounded 2 u) (hv : isWordBounded 2 v)
    (hm1 : mult 1 u = mult 1 v) (hm2 : mult 2 u = mult 2 v)
    (hr2 : (rowOf u 2).length = (rowOf v 2).length) :
    insertionTableau u = insertionTableau v := by
  have hc2 : (rowOf u 1).count 2 = (rowOf v 1).count 2 := by
    have := count_two_rowOf_one_add_length_rowOf_two hu
    have := count_two_rowOf_one_add_length_rowOf_two hv
    omega
  have htr : transposeTableau (insertionTableau u) = transposeTableau (insertionTableau v) := by
    rw [transposeTableau_binary_eq hu, transposeTableau_binary_eq hv, hr2, hm1, hc2]
  have hTu := transposeTableau_transposeTableau_of_rows (isTableauRows_insertionTableau u)
  have hTv := transposeTableau_transposeTableau_of_rows (isTableauRows_insertionTableau v)
  rw [← hTu, ← hTv, htr]

private theorem colReadingWord_replicate_pair :
    ∀ r : ℕ, colReadingWord (List.replicate r ([(1 : ℕ+), 2])) = wordPow [2, 1] r
  | 0 => by simp [colReadingWord_nil]
  | r + 1 => by
    rw [List.replicate_succ, colReadingWord_cons, wordPow_succ, colReadingWord_replicate_pair r]
    rfl

private theorem colReadingWord_replicate_singleton (a : ℕ+) :
    ∀ c : ℕ, colReadingWord (List.replicate c [a]) = wordPow [a] c
  | 0 => by simp [colReadingWord_nil]
  | c + 1 => by
    rw [List.replicate_succ, colReadingWord_cons, wordPow_succ,
      colReadingWord_replicate_singleton a c]
    rfl

/-- Any binary word `u` is Knuth-equivalent to `(21)^{#R_2(u)} 1^{c_1(u)} 2^{c_2(u)}`. -/
theorem knuthEquiv_binary_canonical {u : List ℕ+} (hu : isWordBounded 2 u) :
    KnuthEquiv u
      (wordPow [2, 1] (rowOf u 2).length ++
        wordPow [1] (singletonColCount 1 u) ++
        wordPow [2] (singletonColCount 2 u)) := by
  have hT := isTableauRows_insertionTableau u
  have hcol := knuthEquiv_trans (knuthEquiv_rowReadingWord_insertionTableau u)
    (knuthEquiv_symm (knuthEquiv_colReadingWord_rowReadingWord hT))
  refine knuthEquiv_trans hcol ?_
  rw [transposeTableau_binary_eq hu]
  have hc1 : mult 1 u - (rowOf u 2).length = singletonColCount 1 u := by
    have := singletonColCount_one_add_length_rowOf_two hu; omega
  have hc2 : (rowOf u 1).count 2 = singletonColCount 2 u :=
    (singletonColCount_two_eq_count_two_rowOf_one hu).symm
  rw [hc1, hc2, colReadingWord_append, colReadingWord_append, colReadingWord_replicate_pair,
    colReadingWord_replicate_singleton 1, colReadingWord_replicate_singleton 2]

/-! ### Restriction lemma (`lem:w'`) and general `rowMaxBounded` version -/

private theorem getD_append_left {α : Type*} {l₁ l₂ : List α} {d : α} {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type*} {l₁ l₂ : List α} {d : α} {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem rowInsert_take_two_of_two_le {x : ℕ+} (hx : (x : ℕ) ≤ 2) {T : List (List ℕ+)}
    (h0 : ∀ z ∈ T.getD 0 [], (z : ℕ) ≤ 2) (h1 : ∀ z ∈ T.getD 1 [], (z : ℕ) ≤ 2)
    (h2 : 2 ≤ T.length) :
    (rowInsert x T).take 2 = rowInsert x (T.take 2) ∧
      (rowInsert x T).drop 2 = T.drop 2 ∧ 2 ≤ (rowInsert x T).length := by
  match T with
  | [] | [_] => simp at h2
  | r0 :: r1 :: rest =>
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
    cases hb : (rowBump x r0).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none (r1 :: rest) hb]
      have hsub : rowInsert x [r0, r1] = [(rowBump x r0).1, r1] :=
        rowInsert_cons_of_eq_none [r1] hb
      exact ⟨by simp [hsub], by simp, by simp⟩
    | some y =>
      have hxy : x < y := lt_of_rowBump_snd_eq_some hb
      have hxy' : (x : ℕ) < (y : ℕ) := hxy
      have hy2 : (y : ℕ) ≤ 2 := h0 y (mem_of_rowBump_snd_eq_some hb)
      have hx1 : 1 ≤ (x : ℕ) := x.pos
      have hb1 : (rowBump y r1).2 = none := by
        rw [rowBump_snd_eq_none_iff]
        intro z hz
        have hz2 := h1 z hz
        exact show (z : ℕ) ≤ (y : ℕ) by omega
      rw [rowInsert_cons_of_eq_some (r1 :: rest) hb, rowInsert_cons_of_eq_none rest hb1]
      have hsub : rowInsert x [r0, r1] = [(rowBump x r0).1, (rowBump y r1).1] := by
        rw [rowInsert_cons_of_eq_some [r1] hb, rowInsert_cons_of_eq_none [] hb1]
      exact ⟨by simp [hsub], by simp, by simp⟩

private theorem insertionTableau_append_of_two_le {u w : List ℕ+} (hu : isWordBounded 2 u)
    (hw1 : rowMaxBounded w 1 2) (hw2 : rowMaxBounded w 2 2)
    (hrows : 2 ≤ (insertionTableau w).length) :
    insertionTableau (w ++ u) =
      insertionTableau (restrictLe 2 w ++ u) ++ (insertionTableau w).drop 2 ∧
      (insertionTableau (restrictLe 2 w ++ u)).length = 2 := by
  induction u using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, List.append_nil, insertionTableau_restrictLe_two_eq_take hw1 hw2]
    refine ⟨(List.take_append_drop 2 (insertionTableau w)).symm, ?_⟩
    rw [List.length_take]; omega
  | append_singleton u x ih =>
    have hu' : isWordBounded 2 u := fun y hy ↦ hu y (List.mem_append_left [x] hy)
    have hx : (x : ℕ) ≤ 2 := hu x (by simp)
    obtain ⟨ih_eq, ih_len⟩ := ih hu'
    have hrows' : 2 ≤ (insertionTableau (w ++ u)).length := by
      rw [ih_eq, List.length_append, ih_len]; omega
    have hbound : ∀ i < 2, ∀ z ∈ (insertionTableau (w ++ u)).getD i [], (z : ℕ) ≤ 2 := by
      intro i hi z hz
      rw [ih_eq, getD_append_left (by omega)] at hz
      exact isWordBounded_append.mpr ⟨isWordBounded_restrictLe 2 w, hu'⟩ z
        (mem_of_mem_insertionTableau_getD hz)
    obtain ⟨htake, hdrop, hlen_ins⟩ :=
      rowInsert_take_two_of_two_le hx (hbound 0 (by omega)) (hbound 1 (by omega)) hrows'
    have htake_eq : (insertionTableau (w ++ u)).take 2 =
        insertionTableau (restrictLe 2 w ++ u) := by
      rw [ih_eq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop_eq : (insertionTableau (w ++ u)).drop 2 = (insertionTableau w).drop 2 := by
      rw [ih_eq, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    rw [← List.append_assoc, insertionTableau_append_singleton, ← List.append_assoc,
      insertionTableau_append_singleton]
    have htake' : (rowInsert x (insertionTableau (w ++ u))).take 2 =
        rowInsert x (insertionTableau (restrictLe 2 w ++ u)) := by
      rw [htake, htake_eq]
    have hlen' : (rowInsert x (insertionTableau (restrictLe 2 w ++ u))).length = 2 := by
      have hle := length_insertionTableau_le_of_isWordBounded
        (isWordBounded_append.mpr ⟨isWordBounded_restrictLe 2 w, hu⟩)
      rw [← List.append_assoc, insertionTableau_append_singleton] at hle
      have hge : 2 ≤ (rowInsert x (insertionTableau (restrictLe 2 w ++ u))).length := by
        rw [← htake', List.length_take]; omega
      omega
    refine ⟨?_, hlen'⟩
    calc
      rowInsert x (insertionTableau (w ++ u))
          = (rowInsert x (insertionTableau (w ++ u))).take 2 ++
              (rowInsert x (insertionTableau (w ++ u))).drop 2 :=
            (List.take_append_drop 2 _).symm
      _ = rowInsert x (insertionTableau (restrictLe 2 w ++ u)) ++
              (insertionTableau w).drop 2 := by rw [htake', hdrop, hdrop_eq]

private theorem colBump_of_head_one_two {x : ℕ+} (hx : (x : ℕ) ≤ 2) (tail : List ℕ+) :
    colBump x (1 :: 2 :: tail) = (1 :: 2 :: tail, some x) := by
  have hx1 : (1 : ℕ+) ≤ x := one_le
  rcases eq_or_lt_of_le hx1 with rfl | h1x
  · simp [colBump_cons_of_le]
  · have hx_eq : x = 2 := PNat.coe_injective (by
      have : (1 : ℕ) < (x : ℕ) := h1x; change (x : ℕ) = 2; omega)
    subst hx_eq
    simp [colBump_cons_of_lt, show (1 : ℕ+) < 2 by decide]

private theorem colInsertCols_two_take_drop {x : ℕ+} (hx : (x : ℕ) ≤ 2) :
    ∀ {C : List (List ℕ+)},
      (∀ col ∈ C, col ≠ [] ∧ col.SortedLT ∧
        (∀ a : ℕ+, a ∈ col[0]? → (a : ℕ) ≤ 2) ∧ (∀ b : ℕ+, b ∈ col[1]? → (b : ℕ) ≤ 2)) →
      (colInsertCols x C).map (List.take 2) = colInsertCols x (C.map (List.take 2)) ∧
        (∀ j, ((colInsertCols x C).getD j []).drop 2 = (C.getD j []).drop 2) ∧
        (∀ col ∈ colInsertCols x C, col ≠ [] ∧ col.SortedLT ∧
          (∀ a : ℕ+, a ∈ col[0]? → (a : ℕ) ≤ 2) ∧ (∀ b : ℕ+, b ∈ col[1]? → (b : ℕ) ≤ 2))
  | [], _ => by
    refine ⟨rfl, fun j ↦ ?_, fun col hcol ↦ ?_⟩
    · cases j <;> simp [colInsertCols_nil]
    · simp only [colInsertCols_nil, List.mem_singleton] at hcol; subst hcol
      refine ⟨by simp, List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ _),
        fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at ha
        subst ha; exact hx
      · simp at hb
  | col :: cols, hC => by
    have hcol := hC col List.mem_cons_self
    have hcols : ∀ c ∈ cols, c ≠ [] ∧ c.SortedLT ∧
        (∀ a : ℕ+, a ∈ c[0]? → (a : ℕ) ≤ 2) ∧ (∀ b : ℕ+, b ∈ c[1]? → (b : ℕ) ≤ 2) :=
      fun c hc ↦ hC c (List.mem_cons_of_mem _ hc)
    obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hcol.1
    have hc0 : (c0 : ℕ) ≤ 2 := hcol.2.2.1 c0 rfl
    cases cs with
    | nil =>
      by_cases hxc0 : x ≤ c0
      · have hb : colBump x [c0] = ([x], some c0) := by simp [colBump_cons_of_le [] hxc0]
        obtain ⟨ih_map, ih_drop, ih_inv⟩ := colInsertCols_two_take_drop hc0 hcols
        have heq1 : colInsertCols x ([c0] :: cols) = [x] :: colInsertCols c0 cols := by
          rw [colInsertCols_cons_of_eq_some cols (congrArg Prod.snd hb), congrArg Prod.fst hb]
        have heq2 : colInsertCols x (([c0] :: cols).map (List.take 2)) =
            [x] :: colInsertCols c0 (cols.map (List.take 2)) := by
          rw [List.map_cons, List.take_of_length_le (by simp),
            colInsertCols_cons_of_eq_some (cols.map (List.take 2)) (congrArg Prod.snd hb),
            congrArg Prod.fst hb]
        rw [heq1, heq2, List.map_cons, List.take_of_length_le (by simp), ih_map]
        refine ⟨rfl, fun j ↦ ?_, fun c hc ↦ ?_⟩
        · cases j with
          | zero => simp
          | succ j => simpa using ih_drop j
        · rcases List.mem_cons.mp hc with rfl | hc'
          · refine ⟨by simp, List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ _),
              fun a ha ↦ ?_, fun b hb' ↦ ?_⟩
            · simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at ha
              subst ha; exact hx
            · simp at hb'
          · exact ih_inv c hc'
      · have hcx : c0 < x := lt_of_not_ge hxc0
        have hb : colBump x [c0] = ([c0, x], none) := by simp [colBump_cons_of_lt [] hcx]
        have heq1 : colInsertCols x ([c0] :: cols) = [c0, x] :: cols := by
          rw [colInsertCols_cons_of_eq_none cols (congrArg Prod.snd hb), congrArg Prod.fst hb]
        have heq2 : colInsertCols x (([c0] :: cols).map (List.take 2)) =
            [c0, x] :: cols.map (List.take 2) := by
          rw [List.map_cons, List.take_of_length_le (by simp),
            colInsertCols_cons_of_eq_none (cols.map (List.take 2)) (congrArg Prod.snd hb),
            congrArg Prod.fst hb]
        rw [heq1, heq2, List.map_cons, List.take_of_length_le (by simp)]
        refine ⟨rfl, fun j ↦ ?_, fun c hc ↦ ?_⟩
        · cases j <;> simp
        · rcases List.mem_cons.mp hc with rfl | hc'
          · refine ⟨by simp, ?_, fun a ha ↦ ?_, fun b hb' ↦ ?_⟩
            · simp [List.sortedLT_iff_pairwise, hcx]
            · simp only [List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at ha
              subst ha; exact hc0
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.mem_def,
                Option.some.injEq] at hb'
              subst hb'; exact hx
          · exact hcols c hc'
    | cons c1 tail =>
      have hc01 : (c0 : ℕ) < (c1 : ℕ) := (List.sortedLT_cons.mp hcol.2.1).1 c1 List.mem_cons_self
      have hc1 : (c1 : ℕ) ≤ 2 := hcol.2.2.2 c1 rfl
      have hc0_pos : 1 ≤ (c0 : ℕ) := c0.pos
      have hc1_pos : 1 ≤ (c1 : ℕ) := c1.pos
      have hc0_eq : c0 = 1 := PNat.coe_injective (by change (c0 : ℕ) = 1; omega)
      have hc1_eq : c1 = 2 := PNat.coe_injective (by change (c1 : ℕ) = 2; omega)
      subst hc0_eq; subst hc1_eq
      have hb_big := colBump_of_head_one_two hx tail
      have hb_small := colBump_of_head_one_two hx []
      obtain ⟨ih_map, ih_drop, ih_inv⟩ := colInsertCols_two_take_drop hx hcols
      have ht2 : (1 :: 2 :: tail).take 2 = [1, 2] := rfl
      have heq1 : colInsertCols x ((1 :: 2 :: tail) :: cols) =
          (1 :: 2 :: tail) :: colInsertCols x cols := by
        rw [colInsertCols_cons_of_eq_some cols (congrArg Prod.snd hb_big),
          congrArg Prod.fst hb_big]
      have heq2 : colInsertCols x (((1 :: 2 :: tail) :: cols).map (List.take 2)) =
          [1, 2] :: colInsertCols x (cols.map (List.take 2)) := by
        rw [List.map_cons, ht2,
          colInsertCols_cons_of_eq_some (cols.map (List.take 2)) (congrArg Prod.snd hb_small),
          congrArg Prod.fst hb_small]
      rw [heq1, heq2, List.map_cons, ht2, ih_map]
      refine ⟨rfl, fun j ↦ ?_, fun c hc ↦ ?_⟩
      · cases j with
        | zero => simp
        | succ j => simpa using ih_drop j
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hcol
        · exact ih_inv c hc'

private theorem isTableauRows_take_two {T : List (List ℕ+)} (hT : T.IsTableauRows) :
    (T.take 2).IsTableauRows := by
  refine ⟨fun h ↦ hT.nil_notMem (List.mem_of_mem_take h),
    fun r hr ↦ hT.sortedLE r (List.mem_of_mem_take hr), ?_⟩
  rw [List.isChain_iff_pairwise]
  exact hT.isChain.pairwise.sublist (List.take_sublist 2 T)

private theorem transposeTableau_take_two_eq {T : List (List ℕ+)} (hT : T.IsTableauRows) :
    transposeTableau (T.take 2) = (transposeTableau T).map (List.take 2) := by
  have htake_tab := isTableauRows_take_two hT
  have hlen : (transposeTableau (T.take 2)).length = (transposeTableau T).length := by
    rw [length_transposeTableau, length_transposeTableau]
    cases T <;> simp
  refine List.ext_getElem (by simpa using hlen) fun j hj1 hj2 ↦ ?_
  rw [List.getElem_map]
  refine List.ext_getElem? fun i ↦ ?_
  rw [← List.getD_eq_getElem _ [] hj1,
    getElem?_getD_transposeTableau htake_tab.sortedGE_map_length j i, List.getElem?_take]
  by_cases hi : i < 2
  · simp only [hi, ↓reduceIte]
    rw [← List.getD_eq_getElem _ [] (by simpa using hj2),
      getElem?_getD_transposeTableau hT.sortedGE_map_length j i]
    by_cases hi2 : i < (T.take 2).length
    · have hiT : i < T.length := by rw [List.length_take] at hi2; omega
      rw [List.getD_eq_getElem _ _ hi2, List.getD_eq_getElem _ _ hiT, List.getElem_take]
    · have hiT : T.length ≤ i := by rw [List.length_take] at hi2; omega
      rw [List.getD_eq_default _ _ (not_lt.mp hi2), List.getD_eq_default _ _ hiT]
  · simp only [hi, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega)]
    simp

private theorem colInsert_take_two_of_two_le {x : ℕ+} (hx : (x : ℕ) ≤ 2) {T : List (List ℕ+)}
    (hT : T.IsTableauRows) (h0 : ∀ z ∈ T.getD 0 [], (z : ℕ) ≤ 2)
    (h1 : ∀ z ∈ T.getD 1 [], (z : ℕ) ≤ 2) (h2 : 2 ≤ T.length) :
    (colInsert x T).take 2 = colInsert x (T.take 2) ∧
      (∀ i, 2 ≤ i → (colInsert x T).getD i [] = T.getD i []) ∧
      2 ≤ (colInsert x T).length ∧
      (∀ z ∈ (colInsert x T).getD 0 [], (z : ℕ) ≤ 2) ∧
      (∀ z ∈ (colInsert x T).getD 1 [], (z : ℕ) ≤ 2) := by
  have hC : (transposeTableau T).IsTableauCols := isTableauCols_transposeTableau hT
  have hinv : ∀ col ∈ transposeTableau T, col ≠ [] ∧ col.SortedLT ∧
      (∀ a : ℕ+, a ∈ col[0]? → (a : ℕ) ≤ 2) ∧ (∀ b : ℕ+, b ∈ col[1]? → (b : ℕ) ≤ 2) := by
    intro col hcol
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcol
    refine ⟨fun h ↦ hC.nil_notMem (h ▸ List.getElem_mem hj),
      hC.sortedLT _ (List.getElem_mem hj), fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [← List.getD_eq_getElem _ [] hj,
        getElem?_getD_transposeTableau hT.sortedGE_map_length j 0] at ha
      exact h0 a (List.mem_of_getElem? ha)
    · rw [← List.getD_eq_getElem _ [] hj,
        getElem?_getD_transposeTableau hT.sortedGE_map_length j 1] at hb
      exact h1 b (List.mem_of_getElem? hb)
  obtain ⟨hmap, hdrop, _⟩ := colInsertCols_two_take_drop hx hinv
  have htake_tab := isTableauRows_take_two hT
  have hcol_T : (colInsert x T).IsTableauRows := hT.colInsert x
  have htake_col : (colInsert x T).take 2 = colInsert x (T.take 2) := by
    have h1_eq : transposeTableau ((colInsert x T).take 2) =
        transposeTableau (colInsert x (T.take 2)) := by
      rw [transposeTableau_take_two_eq hcol_T, transposeTableau_colInsert hT x, hmap,
        ← transposeTableau_take_two_eq hT, ← transposeTableau_colInsert htake_tab x]
    rw [← transposeTableau_transposeTableau_of_rows (isTableauRows_take_two hcol_T),
      ← transposeTableau_transposeTableau_of_rows (htake_tab.colInsert x), h1_eq]
  have hdrop_eq : ∀ i, 2 ≤ i → (colInsert x T).getD i [] = T.getD i [] := by
    intro i hi
    refine List.ext_getElem? fun j ↦ ?_
    rw [← getElem?_getD_transposeTableau hcol_T.sortedGE_map_length j i,
      ← getElem?_getD_transposeTableau hT.sortedGE_map_length j i,
      transposeTableau_colInsert hT x]
    have hd := congrArg (fun l : List ℕ+ ↦ l[i - 2]?) (hdrop j)
    simpa [List.getElem?_drop, show 2 + (i - 2) = i by omega] using hd
  have hlen2 : 2 ≤ (colInsert x T).length := by
    have hc0 : 2 ≤ ((transposeTableau T).getD 0 []).length := by
      rw [length_getD_transposeTableau hT.sortedGE_map_length 0]
      have hall : T.countP (fun r ↦ decide (0 < r.length)) = T.length := by
        rw [List.countP_eq_length]
        intro r hr
        simp [List.length_pos_of_ne_nil (fun h ↦ hT.nil_notMem (h ▸ hr))]
      rw [hall]; exact h2
    have hle := hc0.trans (length_getD_le_colInsertCols x (transposeTableau T) 0)
    rw [← transposeTableau_colInsert hT x,
      length_getD_transposeTableau hcol_T.sortedGE_map_length 0] at hle
    exact hle.trans List.countP_le_length
  have hbound : ∀ i < 2, ∀ z ∈ (colInsert x T).getD i [], (z : ℕ) ≤ 2 := by
    intro i hi z hz
    have hz' : z ∈ ((colInsert x T).take 2).getD i [] := by
      by_cases hlen_i : i < (colInsert x T).length
      · rw [List.getD_eq_getElem _ _ hlen_i] at hz
        rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]
        exact hz
      · rw [List.getD_eq_default _ _ (not_lt.mp hlen_i)] at hz; simp at hz
    rw [htake_col] at hz'
    have hperm := (flatten_colInsert_perm htake_tab x).subset
    have hz_fl : z ∈ (colInsert x (T.take 2)).flatten := by
      by_cases hlen_i : i < (colInsert x (T.take 2)).length
      · rw [List.getD_eq_getElem _ _ hlen_i] at hz'
        exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlen_i, hz'⟩
      · rw [List.getD_eq_default _ _ (not_lt.mp hlen_i)] at hz'; simp at hz'
    rcases List.mem_cons.mp (hperm hz_fl) with rfl | hz_t
    · exact hx
    · rw [List.mem_flatten] at hz_t
      obtain ⟨r, hr, hzr⟩ := hz_t
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      have hk2 : k < 2 := by rw [List.length_take] at hk; omega
      have hkT : k < T.length := by omega
      rw [List.getElem_take] at hzr
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact h0 z (by rw [List.getD_eq_getElem _ _ hkT]; exact hzr)
      · exact h1 z (by rw [List.getD_eq_getElem _ _ hkT]; exact hzr)
  exact ⟨htake_col, hdrop_eq, hlen2, hbound 0 (by omega), hbound 1 (by omega)⟩

private theorem insertionTableau_prepend_of_two_le {u w : List ℕ+} (hu : isWordBounded 2 u)
    (hw1 : rowMaxBounded w 1 2) (hw2 : rowMaxBounded w 2 2)
    (hrows : 2 ≤ (insertionTableau w).length) :
    (insertionTableau (u ++ w)).take 2 = insertionTableau (u ++ restrictLe 2 w) ∧
      (∀ i, 2 ≤ i → (insertionTableau (u ++ w)).getD i [] = (insertionTableau w).getD i []) ∧
      2 ≤ (insertionTableau (u ++ w)).length ∧
      (∀ z ∈ (insertionTableau (u ++ w)).getD 0 [], (z : ℕ) ≤ 2) ∧
      (∀ z ∈ (insertionTableau (u ++ w)).getD 1 [], (z : ℕ) ≤ 2) := by
  induction u with
  | nil =>
    rw [List.nil_append, List.nil_append, insertionTableau_restrictLe_two_eq_take hw1 hw2]
    exact ⟨rfl, fun _ _ ↦ rfl, hrows, fun z hz ↦ hw1 z (by rwa [rowOf_one]),
      fun z hz ↦ hw2 z (by rwa [rowOf_two])⟩
  | cons x u ih =>
    have hu' : isWordBounded 2 u := fun y hy ↦ hu y (List.mem_cons_of_mem _ hy)
    have hx : (x : ℕ) ≤ 2 := hu x List.mem_cons_self
    obtain ⟨ih_take, ih_drop, ih_len, ih0, ih1⟩ := ih hu'
    obtain ⟨htake, hdrop, hlen, h0', h1'⟩ :=
      colInsert_take_two_of_two_le hx (isTableauRows_insertionTableau (u ++ w)) ih0 ih1 ih_len
    rw [List.cons_append, insertionTableau_cons, List.cons_append, insertionTableau_cons,
      htake, ih_take]
    exact ⟨rfl, fun i hi ↦ (hdrop i hi).trans (ih_drop i hi), hlen, h0', h1'⟩

/-- **Restriction lemma (`lem:w'`)**: if `u` is binary and `P(w)` has at least two rows whose
entries are all at most `2`, then for `i ≤ 2` we have `R_i(wu) = R_i(\bar w u)` and
`R_i(uw) = R_i(u \bar w)`, while for `i ≥ 3` we have `R_i(wu) = R_i(w) = R_i(uw)`. -/
theorem lem_w_bar {u w : List ℕ+} (hu : isWordBounded 2 u)
    (hrows : 2 ≤ (insertionTableau w).length)
    (hw : ∀ i ≤ 2, rowMaxBounded w i 2) :
    (∀ i ≤ 2,
      rowOf (w ++ u) i = rowOf (restrictLe 2 w ++ u) i ∧
      rowOf (u ++ w) i = rowOf (u ++ restrictLe 2 w) i) ∧
    (∀ i, 3 ≤ i → rowOf (w ++ u) i = rowOf w i ∧ rowOf (u ++ w) i = rowOf w i) := by
  have hw1 : rowMaxBounded w 1 2 := hw 1 (by omega)
  have hw2 : rowMaxBounded w 2 2 := hw 2 (by omega)
  obtain ⟨hr_eq, hr_len⟩ := insertionTableau_append_of_two_le hu hw1 hw2 hrows
  obtain ⟨hl_take, hl_drop, _, _, _⟩ := insertionTableau_prepend_of_two_le hu hw1 hw2 hrows
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · cases i with
    | zero => simp
    | succ j =>
      have hj : j < 2 := by omega
      simp only [rowOf_succ]
      constructor
      · rw [hr_eq, getD_append_left (by omega)]
      · simp only [List.getD_eq_getElem?_getD]
        have heq : (insertionTableau (u ++ w))[j]? =
            ((insertionTableau (u ++ w)).take 2)[j]? := by
          simp [hj]
        rw [heq, hl_take]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ i)
    simp only [rowOf_succ]
    constructor
    · rw [hr_eq, getD_append_right (by omega), hr_len,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        show 2 + (j + 2 - 2) = j + 2 by omega]
    · exact hl_drop (j + 2) (by omega)

/-- Generalization of `lem_w_bar` without the two-row length requirement on `P(w)`: assuming only
`rowMaxBounded w 1 2` and `rowMaxBounded w 2 2`, the same row identities hold for `wu` and `uw`. -/
theorem rowOf_append_restrictLe_two {u w : List ℕ+} (hu : isWordBounded 2 u)
    (hw1 : rowMaxBounded w 1 2) (hw2 : rowMaxBounded w 2 2) :
    (∀ i ≤ 2,
      rowOf (w ++ u) i = rowOf (restrictLe 2 w ++ u) i ∧
      rowOf (u ++ w) i = rowOf (u ++ restrictLe 2 w) i) ∧
    (∀ i, 3 ≤ i → rowOf (w ++ u) i = rowOf w i ∧ rowOf (u ++ w) i = rowOf w i) := by
  by_cases hrows : 2 ≤ (insertionTableau w).length
  · refine lem_w_bar hu hrows fun i hi ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · intro x hx; simp at hx
    · exact hw1
    · exact hw2
  · have hw_len : (insertionTableau w).length ≤ 1 := by omega
    have hw_bdd : isWordBounded 2 w := by
      intro x hx
      have hx_fl := (flatten_insertionTableau_perm w).symm.subset hx
      match hT : insertionTableau w with
      | [] => simp [hT] at hx_fl
      | [r0] =>
        simp only [hT, List.flatten_cons, List.flatten_nil, List.append_nil] at hx_fl
        exact hw1 x (by rw [rowOf_one, hT, List.getD_cons_zero]; exact hx_fl)
      | _ :: _ :: _ => rw [hT] at hw_len; simp at hw_len
    have hrest : restrictLe 2 w = w := restrictLe_eq_self hw_bdd
    refine ⟨fun i _ ↦ by rw [hrest]; exact ⟨rfl, rfl⟩, fun i hi ↦ ?_⟩
    have hwu := rowOf_eq_nil_of_isWordBounded
      (isWordBounded_append.mpr ⟨hw_bdd, hu⟩) (by omega : 2 < i)
    have huw := rowOf_eq_nil_of_isWordBounded
      (isWordBounded_append.mpr ⟨hu, hw_bdd⟩) (by omega : 2 < i)
    have hw0 := rowOf_eq_nil_of_isWordBounded hw_bdd (by omega : 2 < i)
    rw [hwu, huw, hw0]
    exact ⟨rfl, rfl⟩

end Papers.arxiv_2512_21401
