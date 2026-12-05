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

public import Papers.arxiv_2512_21401.PermutationsPhi

/-!
# Section 3 (Part 2): Permutation Stability and Decreasing Words

This module completes the formalization of Section 3 of Sagan--Zhao, *"Properties of plactic
monoid centralizers"* (`arXiv:2512.21401v1`), over canonical `PaperLib.Combinatorics.Plactic`
and `Papers.arxiv_2512_21401` carriers:

- **Staircase prepend and left cancellation** (`ppm.tex:1061-1068`, `\label{de}`, `\label{Ridv}`):
  `lem_rowOf_decreasingWord_append`, `rowOf_decreasingWord_append_of_rowMaxBounded`, and
  `knuthEquiv_of_decreasingWord_append_left`.
- **Tableau rows of permutation powers** (`ppm.tex:1078-1177`, `\label{Riuk}`, `\label{Pduk}`):
  `lem_rowOf_permWord_pow_succ` and `lem_Pduk`.
- **Main theorem of Section 3** (`ppm.tex:1214-1257`): `thm_permWord_isKStable`, showing every
  permutation `u ∈ 𝔖_m` (`m ≥ 1`) is `m`-stable.
- **Strong stability failure and staircase stability** (`ppm.tex:1269-1281`, `\label{C(u^k)}`):
  `permWord_not_stronglyStable_witness`, `permWord_not_stronglyStable`, and
  `prop_decreasingWord_stronglyStable`.
-/

public section

namespace Papers.arxiv_2512_21401

open Plactic TauCeti

/-! ### Tableau row helpers and staircase prepend (`\label{de}`, `\label{Ridv}`) -/

private theorem eq_of_getD_eq_of_nil_notMem {α : Type*} {A B : List (List α)}
    (hA : [] ∉ A) (hB : [] ∉ B) (hget : ∀ j : ℕ, A.getD j [] = B.getD j []) : A = B := by
  have hlen : A.length = B.length := by
    by_contra hne
    rcases lt_trichotomy A.length B.length with hlt | heq | hlt
    · have hi := hget A.length
      rw [List.getD_eq_default _ _ le_rfl, List.getD_eq_getElem _ _ hlt] at hi
      exact hB (hi.symm ▸ List.getElem_mem hlt)
    · exact hne heq
    · have hi := hget B.length
      rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_default _ _ le_rfl] at hi
      exact hA (hi ▸ List.getElem_mem hlt)
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  rw [← List.getD_eq_getElem _ [] hj₁, ← List.getD_eq_getElem _ [] hj₂]
  exact hget j

private theorem getD_append_left {α : Type*} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  change (l₁ ++ l₂)[i]?.getD d = l₁[i]?.getD d
  rw [List.getElem?_append_left hi]

private theorem getD_append_right {α : Type*} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  change (l₁ ++ l₂)[i]?.getD d = l₂[i - l₁.length]?.getD d
  rw [List.getElem?_append_right hi]

private def insertSorted {α : Type*} [LinearOrder α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if y ≤ x then y :: insertSorted x ys else x :: y :: ys

private theorem insertSorted_of_forall_le {α : Type*} [LinearOrder α] (x : α) :
    ∀ {row : List α}, (∀ z ∈ row, z ≤ x) → insertSorted x row = row ++ [x]
  | [], _ => rfl
  | y :: ys, h => by
    have hyx : y ≤ x := h y List.mem_cons_self
    simp [insertSorted, hyx,
      insertSorted_of_forall_le x fun z hz ↦ h z (List.mem_cons_of_mem _ hz)]

private theorem insertSorted_of_forall_ge {α : Type*} [LinearOrder α] (x : α) :
    ∀ {row : List α}, (∀ z ∈ row, x ≤ z) → insertSorted x row = x :: row
  | [], _ => rfl
  | y :: ys, h => by
    have hxy : x ≤ y := h y List.mem_cons_self
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp [insertSorted,
        insertSorted_of_forall_ge x fun z hz ↦ h z (List.mem_cons_of_mem _ hz)]
    · simp [insertSorted, not_le.mpr hlt]

private theorem rowBump_insertSorted_succ (a : ℕ+) :
    ∀ {row : List ℕ+}, row.SortedLE →
      rowBump a (insertSorted (a + 1) row) = (insertSorted a row, some (a + 1))
  | [], _ => by
    have ha1 : a < a + 1 := show (a : ℕ) < (a : ℕ) + 1 by omega
    simp only [insertSorted]
    exact rowBump_cons_of_lt [] ha1
  | y :: ys, hrow => by
    have hys : ys.SortedLE := (List.sortedLE_cons.mp hrow).2
    have ha1 : a < a + 1 := show (a : ℕ) < (a : ℕ) + 1 by omega
    by_cases hya : y ≤ a
    · have hya1 : y ≤ a + 1 := hya.trans ha1.le
      simp only [insertSorted, hya, hya1, ↓reduceIte, rowBump_cons_of_le _ hya,
        rowBump_insertSorted_succ a hys]
    · have hay : a < y := lt_of_not_ge hya
      have ha1y : a + 1 ≤ y := by
        change (a : ℕ) + 1 ≤ (y : ℕ)
        have hay' : (a : ℕ) < (y : ℕ) := hay
        omega
      rcases eq_or_lt_of_le ha1y with heq | hlt
      · have hy_ge : ∀ z ∈ ys, a + 1 ≤ z := by
          rw [heq]; exact (List.sortedLE_cons.mp hrow).1
        rw [← heq] at hay ⊢
        simp only [insertSorted, le_rfl, ↓reduceIte, not_le.mpr hay]
        rw [insertSorted_of_forall_ge (a + 1) hy_ge, rowBump_cons_of_lt _ hay]
      · simp only [insertSorted, not_le.mpr hlt, not_le.mpr hay, ↓reduceIte]
        exact rowBump_cons_of_lt (y :: ys) ha1

private theorem le_of_mem_getD_isTableauRows {T : List (List ℕ+)} (hT : T.IsTableauRows) :
    ∀ (i : ℕ) {z : ℕ+}, z ∈ T.getD i [] → i + 1 ≤ (z : ℕ)
  | 0, z, _ => z.pos
  | i + 1, z, hz => by
    by_cases hi : i + 1 < T.length
    · rw [List.getD_eq_getElem _ _ hi] at hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hi0 : i < T.length := Nat.lt_of_succ_lt hi
      have habove : T[i].IsRowAbove T[i + 1] :=
        (List.pairwise_iff_getElem.mp hT.isChain.pairwise) i (i + 1) hi0 hi (Nat.lt_succ_self i)
      have hj0 : j < T[i].length := hj.trans_le habove.length_le
      have hz0 : T[i][j] ∈ T.getD i [] := by
        rw [List.getD_eq_getElem _ _ hi0]; exact List.getElem_mem hj0
      have hlt : T[i][j] < T[i + 1][j] := habove.getElem_lt j hj0 hj
      have ih := le_of_mem_getD_isTableauRows hT i hz0
      have hlt' : ((T[i][j] : ℕ+) : ℕ) < ((T[i + 1][j] : ℕ+) : ℕ) := hlt
      change i + 1 + 1 ≤ ((T[i + 1][j] : ℕ+) : ℕ)
      omega
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)] at hz
      simp at hz

private def prependStep (m : ℕ) (T : List (List ℕ+)) : List (List ℕ+) :=
  (List.range m).map (fun i ↦ Nat.succPNat i :: T.getD i []) ++ T.drop m

private def tailInsertStep (a s j : ℕ) (T : List (List ℕ+)) : List (List ℕ+) :=
  (List.range (s - j)).map
      (fun i ↦ insertSorted (Nat.succPNat (a + j + i)) (T.getD (j + i) [])) ++
    T.drop s

private theorem rowInsert_tailInsertStep {T : List (List ℕ+)} (hT : T.IsTableauRows)
    {m a s j : ℕ} (has : a + s + 1 = m) (hjs : j ≤ s) (hsm : s < m)
    (hrow : ∀ i < m, ∀ x ∈ T.getD i [], (x : ℕ) ≤ m) :
    rowInsert (Nat.succPNat (a + j)) (tailInsertStep (a + 1) s j T) =
      (List.range (s + 1 - j)).map
          (fun i ↦ insertSorted (Nat.succPNat (a + j + i)) (T.getD (j + i) [])) ++
        T.drop (s + 1) := by
  have hn : ∀ d, s - j = d →
      rowInsert (Nat.succPNat (a + j)) (tailInsertStep (a + 1) s j T) =
        (List.range (s + 1 - j)).map
            (fun i ↦ insertSorted (Nat.succPNat (a + j + i)) (T.getD (j + i) [])) ++
          T.drop (s + 1) := by
    intro d hd
    induction d generalizing j with
    | zero =>
      have hjs_eq : j = s := by omega
      subst hjs_eq
      simp only [tailInsertStep, Nat.sub_self, List.range_zero, List.map_nil, List.nil_append,
        show j + 1 - j = 1 by omega, List.range_one, List.map_singleton, Nat.add_zero,
        List.singleton_append]
      cases hdrop : T.drop j with
      | nil =>
        have hj_ge : T.length ≤ j := List.drop_eq_nil_iff.mp hdrop
        have hj_def : T.getD j [] = [] := List.getD_eq_default T [] hj_ge
        have hj1_def : T.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hj_def, hj1_def, insertSorted, rowInsert_nil]
      | cons rs rest =>
        have hget : T.getD j [] = rs := by
          have hj_lt : j < T.length := by
            by_contra hge
            rw [List.drop_eq_nil_iff.mpr (not_lt.mp hge)] at hdrop
            simp at hdrop
          rw [List.getD_eq_getElem _ _ hj_lt]
          have h0 : (T.drop j)[0]? = some rs := by rw [hdrop]; rfl
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hj_lt] at h0
          exact Option.some.inj h0
        have hdrop1 : T.drop (j + 1) = rest := by
          rw [← List.drop_drop (i := 1) (j := j), hdrop, List.drop_one, List.tail_cons]
        have hle_rs : ∀ z ∈ rs, z ≤ Nat.succPNat (a + j) := fun z hz ↦ by
          change (z : ℕ) ≤ (Nat.succPNat (a + j) : ℕ)
          rw [Nat.succPNat_coe]
          have hzm := hrow j hsm z (hget ▸ hz)
          omega
        rw [hget, hdrop1, insertSorted_of_forall_le _ hle_rs,
          rowInsert_of_forall_le (by simpa using hle_rs), appendToRow_zero_cons]
    | succ d ih =>
      have hj_lt : j < s := by omega
      have hss : s - (j + 1) = d := by omega
      have hrange : List.range (s - j) = 0 :: (List.range d).map (· + 1) := by
        rw [show s - j = d + 1 by omega, List.range_succ_eq_map]
      have htail_eq : tailInsertStep (a + 1) s j T =
          insertSorted (Nat.succPNat (a + j) + 1) (T.getD j []) ::
            tailInsertStep (a + 1) s (j + 1) T := by
        rw [tailInsertStep, hrange, List.map_cons, List.cons_append, tailInsertStep,
          List.map_map, hss]
        simp only [Nat.add_zero, Function.comp_def]
        have hhead : Nat.succPNat (a + 1 + j) = Nat.succPNat (a + j) + 1 := PNat.coe_injective (by
          rw [PNat.add_coe, Nat.succPNat_coe, Nat.succPNat_coe]
          change (a + 1 + j).succ = (a + j).succ + 1
          omega)
        have hmap : (List.range d).map
            (fun x ↦ insertSorted (Nat.succPNat (a + 1 + j + (x + 1)))
              (T.getD (j + (x + 1)) [])) =
            (List.range d).map
              (fun i ↦ insertSorted (Nat.succPNat (a + 1 + (j + 1) + i))
                (T.getD ((j + 1) + i) [])) := by
          refine List.map_congr_left fun i _ ↦ ?_
          rw [show a + 1 + j + (i + 1) = a + 1 + (j + 1) + i by omega,
            show j + (i + 1) = (j + 1) + i by omega]
        rw [hhead, hmap]
      have hsort_j : (T.getD j []).SortedLE := by
        by_cases hjT : j < T.length
        · rw [List.getD_eq_getElem _ _ hjT]; exact hT.sortedLE _ (List.getElem_mem hjT)
        · rw [List.getD_eq_default _ _ (not_lt.mp hjT)]; exact List.sortedLE_nil
      have hbump := rowBump_insertSorted_succ (Nat.succPNat (a + j)) hsort_j
      rw [htail_eq, rowInsert_cons_of_eq_some _ (congrArg Prod.snd hbump),
        congrArg Prod.fst hbump]
      have ih' := ih (j := j + 1) (by omega) hss
      have harg : Nat.succPNat (a + j) + 1 = Nat.succPNat (a + (j + 1)) := PNat.coe_injective (by
        rw [PNat.add_coe, Nat.succPNat_coe, Nat.succPNat_coe]
        change (a + j).succ + 1 = (a + (j + 1)).succ
        omega)
      rw [harg, ih']
      have hrange2 : List.range (s + 1 - j) =
          0 :: (List.range (s + 1 - (j + 1))).map (· + 1) := by
        rw [show s + 1 - j = (s + 1 - (j + 1)) + 1 by omega, List.range_succ_eq_map]
      rw [hrange2, List.map_cons, List.cons_append, List.map_map]
      simp only [Nat.add_zero, Function.comp_def]
      have hmap2 : (List.range (s + 1 - (j + 1))).map
          (fun i ↦ insertSorted (Nat.succPNat (a + (j + 1) + i)) (T.getD ((j + 1) + i) [])) =
          (List.range (s + 1 - (j + 1))).map
            (fun x ↦ insertSorted (Nat.succPNat (a + j + (x + 1))) (T.getD (j + (x + 1)) [])) := by
        refine List.map_congr_left fun i _ ↦ ?_
        rw [show a + (j + 1) + i = a + j + (i + 1) by omega,
          show (j + 1) + i = j + (i + 1) by omega]
      rw [hmap2]
  exact hn (s - j) rfl

private theorem foldl_rowInsert_decreasingWord (m : ℕ) {T : List (List ℕ+)} (hT : T.IsTableauRows)
    (hrow : ∀ i < m, ∀ x ∈ T.getD i [], (x : ℕ) ≤ m) :
    (decreasingWord m).foldl (fun U x ↦ rowInsert x U) T = prependStep m T := by
  have hs : ∀ s ≤ m,
      ((List.range s).reverse.map fun i ↦ Nat.succPNat (m - s + i)).foldl
          (fun U x ↦ rowInsert x U) T =
        tailInsertStep (m - s) s 0 T := by
    intro s hsm
    induction s with
    | zero =>
      simp only [List.range_zero, List.reverse_nil, List.map_nil, tailInsertStep,
        Nat.sub_self, List.nil_append, List.drop_zero]
      rfl
    | succ s ih =>
      have ih' := ih (Nat.le_of_succ_le hsm)
      have hword : (List.range (s + 1)).reverse.map (fun i ↦ Nat.succPNat (m - (s + 1) + i)) =
          (List.range s).reverse.map (fun i ↦ Nat.succPNat (m - s + i)) ++
            [Nat.succPNat (m - (s + 1))] := by
        rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_singleton,
          ← List.map_reverse, List.map_map]
        simp only [Nat.add_zero, Function.comp_def]
        refine congrArg (· ++ [Nat.succPNat (m - (s + 1))]) (List.map_congr_left fun i _ ↦ ?_)
        rw [show m - (s + 1) + (i + 1) = m - s + i by omega]
      rw [hword, List.foldl_append, List.foldl_cons, List.foldl_nil, ih']
      have htail : tailInsertStep (m - s) s 0 T = tailInsertStep (m - (s + 1) + 1) s 0 T := by
        rw [show m - s = m - (s + 1) + 1 by omega]
      rw [htail]
      have hstep := rowInsert_tailInsertStep hT (a := m - (s + 1)) (s := s) (j := 0)
        (by omega) (Nat.zero_le s) (by omega) hrow
      rw [Nat.add_zero] at hstep
      rw [hstep]
      simp only [tailInsertStep, Nat.add_zero, show s + 1 - 0 = s + 1 by omega]
  have hfinal := hs m le_rfl
  simp only [Nat.sub_self, Nat.zero_add] at hfinal
  change List.foldl (fun U x ↦ rowInsert x U) T (decreasingWord m) = prependStep m T
  rw [decreasingWord_def, hfinal, tailInsertStep, prependStep, Nat.sub_zero]
  refine congrArg (· ++ _) (List.map_congr_left fun i _ ↦ ?_)
  simp only [Nat.zero_add]
  exact insertSorted_of_forall_ge _ fun z hz ↦ by
    change (Nat.succPNat i : ℕ) ≤ (z : ℕ)
    rw [Nat.succPNat_coe]
    exact le_of_mem_getD_isTableauRows hT i hz

private theorem getD_prependStep (m j : ℕ) (T : List (List ℕ+)) :
    (prependStep m T).getD j [] =
      if j < m then Nat.succPNat j :: T.getD j [] else T.getD j [] := by
  dsimp only [prependStep]
  by_cases hj : j < m
  · simp only [hj, ↓reduceIte]
    rw [getD_append_left (by simp [hj]),
      List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
  · simp only [hj, ↓reduceIte]
    rw [getD_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range]
    change (T.drop m)[j - m]?.getD [] = T[j]?.getD []
    rw [List.getElem?_drop, show m + (j - m) = j by omega]

private theorem rowMaxBounded_of_isWordBounded {m : ℕ} {v : List ℕ+} (hv : isWordBounded m v)
    (i : ℕ) : rowMaxBounded v i m := by
  intro x hx
  cases i with
  | zero => simp at hx
  | succ j =>
    rw [rowOf_succ] at hx
    have hmem_flat : x ∈ (insertionTableau v).flatten := by
      by_cases hj : j < (insertionTableau v).length
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact List.mem_flatten.mpr ⟨(insertionTableau v)[j], List.getElem_mem hj, hx⟩
      · rw [List.getD_eq_default _ _ (not_lt.mp hj)] at hx
        simp at hx
    exact hv x ((flatten_insertionTableau_perm v).subset hmem_flat)

private theorem rowOf_eq_nil_of_isWordBounded {m : ℕ} {w : List ℕ+} (hw : isWordBounded m w)
    {i : ℕ} (hi : m < i) : rowOf w i = [] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  rw [rowOf_succ]
  by_contra hne
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have h1 := le_of_mem_getD_isTableauRows (isTableauRows_insertionTableau w) j hx
  have h2 : (x : ℕ) ≤ m := rowMaxBounded_of_isWordBounded hw (j + 1) x (by rwa [rowOf_succ])
  omega

private theorem insertionTableau_decreasingWord_append_of_rowMaxBounded {m : ℕ} {v : List ℕ+}
    (hv : ∀ i, 1 ≤ i → i ≤ m → rowMaxBounded v i m) :
    insertionTableau (decreasingWord m ++ v) = prependStep m (insertionTableau v) := by
  have hv_cent : v ∈ centralizer (decreasingWord m) := (prop_staircase m v).mpr hv
  rw [mem_centralizer_iff_insertionTableau] at hv_cent
  rw [hv_cent, insertionTableau_append]
  refine foldl_rowInsert_decreasingWord m (isTableauRows_insertionTableau v) fun i hi x hx ↦ ?_
  exact hv (i + 1) (by omega) (by omega) x (by rwa [rowOf_succ])

/-- Generalization of `lem_rowOf_decreasingWord_append` (`ppm.tex:1061-1068`) to any word `v`
satisfying the staircase row-bound condition `max R_i(v) ≤ m` for `1 ≤ i ≤ m`. -/
theorem rowOf_decreasingWord_append_of_rowMaxBounded {m : ℕ} {v : List ℕ+}
    (hv : ∀ i, 1 ≤ i → i ≤ m → rowMaxBounded v i m) (i : ℕ) :
    rowOf (decreasingWord m ++ v) i =
      if 1 ≤ i ∧ i ≤ m then Nat.succPNat (i - 1) :: rowOf v i else rowOf v i := by
  cases i with
  | zero => simp
  | succ j =>
    rw [rowOf_succ, rowOf_succ, insertionTableau_decreasingWord_append_of_rowMaxBounded hv,
      getD_prependStep]
    by_cases hjm : j < m
    · have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ m := by omega
      rw [ite_eq_left hjm, ite_eq_left hcond]
      simp
    · have hcond : ¬ (1 ≤ j + 1 ∧ j + 1 ≤ m) := by omega
      rw [ite_eq_right hjm, ite_eq_right hcond]

/-- **Lemma `de` (`ppm.tex:1061-1068`, `\label{de}`, `\label{Ridv}`)**: if `v ∈ [m]^*` and
`1 ≤ i ≤ m`, then `R_i(δ_m v) = i R_i(v)`. -/
theorem lem_rowOf_decreasingWord_append {m : ℕ} {v : List ℕ+} (hv : isWordBounded m v) :
    ∀ i, 1 ≤ i → i ≤ m →
      rowOf (decreasingWord m ++ v) i = Nat.succPNat (i - 1) :: rowOf v i := by
  intro i hi1 him
  have h := rowOf_decreasingWord_append_of_rowMaxBounded
    (fun j _ _ ↦ rowMaxBounded_of_isWordBounded hv j) i
  simpa [hi1, him] using h

/-- **Left cancellation of `δ_m`** (`ppm.tex:1254-1255`): if `w₁, w₂` satisfy
`max R_i(w₁) ≤ m` and `max R_i(w₂) ≤ m` for all `1 ≤ i ≤ m`, and `δ_m w₁ ≡ δ_m w₂`, then
`w₁ ≡ w₂`. -/
theorem knuthEquiv_of_decreasingWord_append_left {m : ℕ} {w₁ w₂ : List ℕ+}
    (hw₁ : ∀ i, 1 ≤ i → i ≤ m → rowMaxBounded w₁ i m)
    (hw₂ : ∀ i, 1 ≤ i → i ≤ m → rowMaxBounded w₂ i m)
    (h : KnuthEquiv (decreasingWord m ++ w₁) (decreasingWord m ++ w₂)) :
    KnuthEquiv w₁ w₂ := by
  rw [knuthEquiv_iff_insertionTableau_eq] at h ⊢
  rw [insertionTableau_decreasingWord_append_of_rowMaxBounded hw₁,
    insertionTableau_decreasingWord_append_of_rowMaxBounded hw₂] at h
  refine eq_of_getD_eq_of_nil_notMem (isTableauRows_insertionTableau w₁).nil_notMem
    (isTableauRows_insertionTableau w₂).nil_notMem fun j ↦ ?_
  have hj := congrArg (fun T : List (List ℕ+) ↦ T.getD j []) h
  rw [getD_prependStep, getD_prependStep] at hj
  by_cases hjm : j < m
  · simp only [hjm, ↓reduceIte] at hj
    exact (List.cons.inj hj).2
  · simpa [hjm] using hj

/-! ### Restriction of permutation words and bounded tableau rows -/

/-- Restricting a permutation `u ∈ 𝔖_{m+1}` to `[m]` yields a permutation `u_bar ∈ 𝔖_m`. -/
theorem isPermWord_restrictLe_pred {m : ℕ} {u : List ℕ+} (hu : IsPermWord (m + 1) u) :
    IsPermWord m (restrictLe m u) := by
  rw [isPermWord_def] at hu
  rw [isPermWord_def, restrictLe_def]
  have hfilt := hu.filter (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m))
  have hrange : ((List.range (m + 1)).map Nat.succPNat).filter
      (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m)) = (List.range m).map Nat.succPNat := by
    rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append]
    have h1 : ((List.range m).map Nat.succPNat).filter (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m)) =
        (List.range m).map Nat.succPNat := by
      rw [List.filter_eq_self]
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [List.mem_range] at hj
      exact decide_eq_true (by rw [Nat.succPNat_coe]; omega)
    have h2 : ([Nat.succPNat m].filter (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m))) = [] := by
      simp [Nat.succPNat_coe]
    rw [h1, h2, List.append_nil]
  exact hrange ▸ hfilt

private theorem filter_empty_tail_of_isTableauRows {m : ℕ} {T : List (List ℕ+)}
    (hT : T.IsTableauRows) (hb : ∀ r ∈ T, ∀ x ∈ r, (x : ℕ) ≤ m + 1) :
    ∀ (j : ℕ), ((T.map (List.filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m))).filter
      (fun r ↦ !r.isEmpty)).getD j [] =
      (T.getD j []).filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m) := by
  let p : ℕ+ → Bool := fun x ↦ decide ((x : ℕ) ≤ m)
  have haux : ∀ L : List (List ℕ+), L.IsTableauRows → (∀ r ∈ L, ∀ x ∈ r, (x : ℕ) ≤ m + 1) →
      ∀ j : ℕ, ((L.map (List.filter p)).filter (fun r ↦ !r.isEmpty)).getD j [] =
        (L.getD j []).filter p := by
    intro L hL hLb
    induction L with
    | nil => intro j; simp
    | cons r rs ih =>
      intro j
      have hr_ne : r ≠ [] := fun h ↦ hL.nil_notMem (h ▸ List.mem_cons_self)
      have htail := List.isTableauRows_cons.mp hL
      by_cases hemp : (r.filter p).isEmpty
      · have hnil : r.filter p = [] := List.isEmpty_iff.mp hemp
        have hrs_nil : rs = [] := by
          cases rs with
          | nil => rfl
          | cons r' rs' =>
            exfalso
            have hr'_ne : r' ≠ [] := fun h ↦ htail.2.2.2.nil_notMem (h ▸ List.mem_cons_self)
            have hr_above : r.IsRowAbove r' := by
              have hpw := List.pairwise_cons.mp hL.isChain.pairwise
              exact hpw.1 r' List.mem_cons_self
            have h0_lt : 0 < r'.length := List.length_pos_of_ne_nil hr'_ne
            have h0_r : 0 < r.length := h0_lt.trans_le hr_above.length_le
            have hr0_not : ¬ (r[0] : ℕ) ≤ m := by
              intro hle
              have hmem : r[0] ∈ r.filter p :=
                List.mem_filter.mpr ⟨List.getElem_mem h0_r, decide_eq_true hle⟩
              rw [hnil] at hmem
              simp at hmem
            have hlt0 : r[0] < r'[0] := hr_above.getElem_lt 0 h0_r h0_lt
            have hle_r' : (r'[0] : ℕ) ≤ m + 1 :=
              hLb r' (List.mem_cons_of_mem _ List.mem_cons_self) r'[0] (List.getElem_mem h0_lt)
            have hlt0' : (r[0] : ℕ) < (r'[0] : ℕ) := hlt0
            omega
        subst hrs_nil
        rw [List.map_cons, List.filter_cons, hnil]
        cases j <;> simp [hnil]
      · have hnot : (!((r.filter p).isEmpty)) = true := by
          simp [Bool.eq_false_iff.mpr hemp]
        rw [List.map_cons, List.filter_cons, hnot]
        simp only [↓reduceIte]
        cases j with
        | zero => simp
        | succ j =>
          simpa using ih htail.2.2.2 (fun s hs ↦ hLb s (List.mem_cons_of_mem _ hs)) j
  exact haux T hT hb

/-- Restricting a word `w ∈ [m + 1]^*` to `[m]` simply removes `(m + 1)`s from each row of
`P(w)`. -/
theorem rowOf_restrictLe_pred_eq_filter {m : ℕ} {w : List ℕ+} (hw : isWordBounded (m + 1) w)
    (i : ℕ) :
    rowOf (restrictLe m w) i =
      (rowOf w i).filter fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m) := by
  cases i with
  | zero => simp
  | succ j =>
    rw [rowOf_succ, rowOf_succ, insertionTableau_restrictLe_eq_filter]
    refine filter_empty_tail_of_isTableauRows (isTableauRows_insertionTableau w)
      (fun r hr x hx ↦ ?_) j
    exact hw x ((flatten_insertionTableau_perm w).subset (List.mem_flatten.mpr ⟨r, hr, hx⟩))

private theorem sortedLE_eq_filter_append_replicate {m : ℕ} {r : List ℕ+} (hr : r.SortedLE)
    (hb : ∀ x ∈ r, (x : ℕ) ≤ m + 1) :
    r = r.filter (fun x : ℕ+ ↦ decide ((x : ℕ) ≤ m)) ++
      List.replicate (r.count (Nat.succPNat m)) (Nat.succPNat m) := by
  induction r with
  | nil => simp
  | cons x xs ih =>
    have hxs_sort : xs.SortedLE := (List.sortedLE_cons.mp hr).2
    have ih' := ih hxs_sort fun y hy ↦ hb y (List.mem_cons_of_mem _ hy)
    have hxb : (x : ℕ) ≤ m + 1 := hb x List.mem_cons_self
    by_cases hxm : (x : ℕ) ≤ m
    · have hne : x ≠ Nat.succPNat m := by
        intro h
        have hc := congrArg (fun z : ℕ+ ↦ (z : ℕ)) h
        rw [Nat.succPNat_coe] at hc
        omega
      simp only [List.filter_cons, decide_eq_true hxm, ↓reduceIte, List.count_cons,
        beq_false_of_ne hne, List.cons_append]
      exact congrArg (x :: ·) ih'
    · have hxq : x = Nat.succPNat m := PNat.coe_injective (by rw [Nat.succPNat_coe]; omega)
      have hall : ∀ y ∈ xs, y = Nat.succPNat m := by
        intro y hy
        have hxy : x ≤ y := (List.sortedLE_cons.mp hr).1 y hy
        have hyb : (y : ℕ) ≤ m + 1 := hb y (List.mem_cons_of_mem _ hy)
        have hxy' : (x : ℕ) ≤ (y : ℕ) := hxy
        exact PNat.coe_injective (by rw [Nat.succPNat_coe]; omega)
      have hxs_filt : xs.filter (fun y : ℕ+ ↦ decide ((y : ℕ) ≤ m)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rw [hall y hy]
        simp [Nat.succPNat_coe]
      have hxs_rep : xs = List.replicate (xs.count (Nat.succPNat m)) (Nat.succPNat m) := by
        rw [List.eq_replicate_iff]
        refine ⟨?_, fun y hy ↦ hall y hy⟩
        have hc : xs.count (Nat.succPNat m) = xs.length :=
          List.count_eq_length.mpr fun y hy ↦ (hall y hy).symm
        exact hc.symm
      rw [List.filter_cons, decide_eq_false hxm]
      simp only [Bool.false_eq_true, ↓reduceIte, hxs_filt, List.nil_append, List.count_cons,
        hxq, beq_self_eq_true, List.replicate_succ]
      exact congrArg (Nat.succPNat m :: ·) hxs_rep

/-- Every row `R_i(w)` of `w ∈ [m + 1]^*` decomposes as `R_i(\bar w)` followed by copies of
`m + 1`. -/
theorem rowOf_eq_restrictLe_append_replicate {m : ℕ} {w : List ℕ+}
    (hw : isWordBounded (m + 1) w) (i : ℕ) :
    rowOf w i = rowOf (restrictLe m w) i ++
      List.replicate ((rowOf w i).count (Nat.succPNat m)) (Nat.succPNat m) := by
  rw [rowOf_restrictLe_pred_eq_filter hw i]
  refine sortedLE_eq_filter_append_replicate (sortedLE_rowOf w i) fun x hx ↦ ?_
  cases i with
  | zero => simp at hx
  | succ j => exact rowMaxBounded_of_isWordBounded hw (j + 1) x hx

/-! ### Lemma `Riuk` and Lemma `Pduk` (`\label{Riuk}`, `\label{Pduk}`) -/

private theorem eq_add_one_of_sum_range_eq {m : ℕ} {f g : ℕ → ℕ}
    (hsum : ∀ i ≤ m + 1,
      (Finset.range i).sum (fun j ↦ f (j + 1)) =
        (Finset.range i).sum (fun j ↦ g (j + 1)) + i) :
    ∀ i, 1 ≤ i → i ≤ m + 1 → f i = g i + 1 := by
  intro i hi1 him
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have h1 := hsum (j + 1) him
  have h0 := hsum j (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h0] at h1
  omega

private theorem lem_rowOf_permWord_pow_succ_base {m : ℕ} {u : List ℕ+} (hm : 1 ≤ m)
    (hu : IsPermWord (m + 1) u)
    (ih : ∀ {u' : List ℕ+}, IsPermWord m u' → ∀ {k' : ℕ}, m ≤ k' → ∀ i, 1 ≤ i → i ≤ m →
      rowOf (wordPow u' (k' + 1)) i = Nat.succPNat (i - 1) :: rowOf (wordPow u' k') i) :
    ∀ i, 1 ≤ i → i ≤ m + 1 →
      rowOf (wordPow u (m + 2)) i = Nat.succPNat (i - 1) :: rowOf (wordPow u (m + 1)) i := by
  let uBar := restrictLe m u
  have huBar : IsPermWord m uBar := isPermWord_restrictLe_pred hu
  have ihBar := ih huBar (k' := m + 1) (by omega)
  have hw1_bdd : isWordBounded (m + 1) (wordPow u (m + 1)) :=
    isWordBounded_wordPow (isWordBounded_of_isPermWord hu) (m + 1)
  have hw2_bdd : isWordBounded (m + 1) (wordPow u (m + 2)) :=
    isWordBounded_wordPow (isWordBounded_of_isPermWord hu) (m + 2)
  have hsum : ∀ i ≤ m + 1,
      (Finset.range i).sum (fun j ↦ (rowOf (wordPow u (m + 2)) (j + 1)).length) =
        (Finset.range i).sum (fun j ↦ (rowOf (wordPow u (m + 1)) (j + 1)).length) + i := by
    intro i him
    cases i with
    | zero => simp
    | succ j =>
      rw [thm_greene, thm_greene]
      exact lem_lwi_wordPow_succ_eq hu (by omega) him (by omega)
  have hlen_eq : ∀ i, 1 ≤ i → i ≤ m + 1 →
      (rowOf (wordPow u (m + 2)) i).length = (rowOf (wordPow u (m + 1)) i).length + 1 :=
    eq_add_one_of_sum_range_eq hsum
  intro i hi1 him
  have hdec1 := rowOf_eq_restrictLe_append_replicate hw1_bdd i
  have hdec2 := rowOf_eq_restrictLe_append_replicate hw2_bdd i
  rw [restrictLe_wordPow] at hdec1 hdec2
  change rowOf (wordPow u (m + 1)) i = rowOf (wordPow uBar (m + 1)) i ++
    List.replicate ((rowOf (wordPow u (m + 1)) i).count (Nat.succPNat m)) (Nat.succPNat m)
    at hdec1
  change rowOf (wordPow u (m + 2)) i = rowOf (wordPow uBar (m + 2)) i ++
    List.replicate ((rowOf (wordPow u (m + 2)) i).count (Nat.succPNat m)) (Nat.succPNat m)
    at hdec2
  have hlen_i := hlen_eq i hi1 him
  rcases Nat.lt_or_eq_of_le him with him_lt | rfl
  · have him' : i ≤ m := Nat.lt_succ_iff.mp him_lt
    have hbar := ihBar i hi1 him'
    have hc_eq : (rowOf (wordPow u (m + 2)) i).count (Nat.succPNat m) =
        (rowOf (wordPow u (m + 1)) i).count (Nat.succPNat m) := by
      have hl1 := congrArg List.length hdec1
      have hl2 := congrArg List.length hdec2
      rw [hbar] at hl2
      simp only [List.length_append, List.length_cons, List.length_replicate] at hl1 hl2
      omega
    rw [hdec2, hdec1, hbar, hc_eq, List.cons_append]
  · have hbar1 : rowOf (wordPow uBar (m + 1)) (m + 1) = [] :=
      rowOf_eq_nil_of_isWordBounded (isWordBounded_wordPow (isWordBounded_restrictLe m u) _)
        (Nat.lt_succ_self m)
    have hbar2 : rowOf (wordPow uBar (m + 2)) (m + 1) = [] :=
      rowOf_eq_nil_of_isWordBounded (isWordBounded_wordPow (isWordBounded_restrictLe m u) _)
        (Nat.lt_succ_self m)
    rw [hbar1, List.nil_append] at hdec1
    rw [hbar2, List.nil_append] at hdec2
    have hc_eq : (rowOf (wordPow u (m + 2)) (m + 1)).count (Nat.succPNat m) =
        (rowOf (wordPow u (m + 1)) (m + 1)).count (Nat.succPNat m) + 1 := by
      have hl1 := congrArg List.length hdec1
      have hl2 := congrArg List.length hdec2
      simp only [List.length_replicate] at hl1 hl2
      omega
    rw [hdec2, hdec1, hc_eq, List.replicate_succ, Nat.add_sub_cancel]

/-- **Lemma `Riuk` (`ppm.tex:1078-1177`, `\label{Riuk}`)**: if `u ∈ 𝔖_m` and `k ≥ m`, then
for all `1 ≤ i ≤ m`, `R_i(u^{k+1}) = i R_i(u^k)`. -/
theorem lem_rowOf_permWord_pow_succ {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) {k : ℕ}
    (hk : m ≤ k) :
    ∀ i, 1 ≤ i → i ≤ m →
      rowOf (wordPow u (k + 1)) i = Nat.succPNat (i - 1) :: rowOf (wordPow u k) i := by
  induction m generalizing u k with
  | zero => intro i hi1 him; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro i hi1 him
      have hu_eq : u = [1] := by
        rw [isPermWord_def, List.range_one, List.map_singleton] at hu
        exact List.perm_singleton.mp hu
      have hde1 : decreasingWord 1 = [1] := by
        rw [decreasingWord_def, List.range_one, List.reverse_singleton, List.map_singleton]
        rfl
      have hword : wordPow u (k + 1) = decreasingWord 1 ++ wordPow u k := by
        rw [wordPow_succ, hde1, hu_eq]
      rw [hword]
      exact lem_rowOf_decreasingWord_append
        (isWordBounded_wordPow (isWordBounded_of_isPermWord hu) k) i hi1 him
    | succ m' =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero =>
        rw [Nat.add_zero]
        exact lem_rowOf_permWord_pow_succ_base (Nat.succ_pos m') hu ih
      | succ d ih_d =>
        have ih_prev := ih_d (Nat.le_add_right (m' + 2) d)
        let k' := m' + 2 + d
        have hkeq : KnuthEquiv (wordPow u (k' + 1)) (decreasingWord (m' + 2) ++ wordPow u k') := by
          rw [knuthEquiv_iff_insertionTableau_eq]
          refine eq_of_getD_eq_of_nil_notMem (isTableauRows_insertionTableau _).nil_notMem
            (isTableauRows_insertionTableau _).nil_notMem fun j ↦ ?_
          rw [← rowOf_succ, ← rowOf_succ]
          by_cases hj : j < m' + 2
          · rw [ih_prev (j + 1) (by omega) (by omega),
              lem_rowOf_decreasingWord_append
                (isWordBounded_wordPow (isWordBounded_of_isPermWord hu) k') (j + 1)
                (by omega) (by omega)]
          · have hleft_nil : rowOf (wordPow u (k' + 1)) (j + 1) = [] :=
              rowOf_eq_nil_of_isWordBounded
                (isWordBounded_wordPow (isWordBounded_of_isPermWord hu) _) (by omega)
            have hde_bdd : isWordBounded (m' + 2) (decreasingWord (m' + 2) ++ wordPow u k') :=
              isWordBounded_append.mpr
                ⟨fun x hx ↦ mem_decreasingWord_iff.mp hx,
                  isWordBounded_wordPow (isWordBounded_of_isPermWord hu) k'⟩
            have hright_nil : rowOf (decreasingWord (m' + 2) ++ wordPow u k') (j + 1) = [] :=
              rowOf_eq_nil_of_isWordBounded hde_bdd (by omega)
            rw [hleft_nil, hright_nil]
        have hstep : KnuthEquiv (wordPow u (k' + 1 + 1))
            (decreasingWord (m' + 2) ++ wordPow u (k' + 1)) := by
          conv_lhs => rw [wordPow_succ_right]
          conv_rhs => rw [wordPow_succ_right u k', ← List.append_assoc]
          exact hkeq.append_right u
        intro i hi1 him
        rw [show m' + 2 + (d + 1) + 1 = k' + 1 + 1 by omega,
          show m' + 2 + (d + 1) = k' + 1 by omega]
        rw [rowOf_eq_of_knuthEquiv hstep]
        exact lem_rowOf_decreasingWord_append
          (isWordBounded_wordPow (isWordBounded_of_isPermWord hu) (k' + 1)) i hi1 him

/-- **Lemma `Pduk` (`ppm.tex:1197-1204`, `\label{Pduk}`)**: if `u ∈ 𝔖_m` and `k ≥ m`, then
`P(u^{k+1}) = P(δ_m u^k)`. -/
theorem lem_Pduk {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u) {k : ℕ} (hk : m ≤ k) :
    insertionTableau (wordPow u (k + 1)) =
      insertionTableau (decreasingWord m ++ wordPow u k) := by
  refine eq_of_getD_eq_of_nil_notMem (isTableauRows_insertionTableau _).nil_notMem
    (isTableauRows_insertionTableau _).nil_notMem fun j ↦ ?_
  rw [← rowOf_succ, ← rowOf_succ]
  by_cases hj : j < m
  · rw [lem_rowOf_permWord_pow_succ hu hk (j + 1) (by omega) (by omega),
      lem_rowOf_decreasingWord_append
        (isWordBounded_wordPow (isWordBounded_of_isPermWord hu) k) (j + 1)
        (by omega) (by omega)]
  · have h1 : rowOf (wordPow u (k + 1)) (j + 1) = [] :=
      rowOf_eq_nil_of_isWordBounded
        (isWordBounded_wordPow (isWordBounded_of_isPermWord hu) _) (by omega)
    have hde_bdd : isWordBounded m (decreasingWord m ++ wordPow u k) :=
      isWordBounded_append.mpr
        ⟨fun x hx ↦ mem_decreasingWord_iff.mp hx,
          isWordBounded_wordPow (isWordBounded_of_isPermWord hu) k⟩
    have h2 : rowOf (decreasingWord m ++ wordPow u k) (j + 1) = [] :=
      rowOf_eq_nil_of_isWordBounded hde_bdd (by omega)
    rw [h1, h2]

/-- Knuth equivalence form of Lemma `Pduk`: `u^{k+1} ≡ δ_m u^k` for `u ∈ 𝔖_m` and `k ≥ m`. -/
theorem knuthEquiv_wordPow_succ_decreasingWord {m : ℕ} {u : List ℕ+} (hu : IsPermWord m u)
    {k : ℕ} (hk : m ≤ k) :
    KnuthEquiv (wordPow u (k + 1)) (decreasingWord m ++ wordPow u k) :=
  knuthEquiv_iff_insertionTableau_eq.mpr (lem_Pduk hu hk)

/-! ### Main Theorem (`m`-stability of permutations) and Staircase Strong Stability -/

/-- Alias for `[SW:cpm, Theorem 5.3]` (`ppm.tex:1209-1212`, `\label{staircase}`): `w ∈ C(δ_m)`
if and only if `max R_i(w) ≤ m` for all `1 ≤ i ≤ m`. -/
theorem prop_staircase_perm (m : ℕ) (w : List ℕ+) :
    w ∈ centralizer (decreasingWord m) ↔ ∀ i, 1 ≤ i → i ≤ m → rowMaxBounded w i m :=
  prop_staircase m w

private theorem sublist_wordPow_of_length_le {α : Type*} {u : List α} :
    ∀ {L : List α} {k : ℕ}, L.length ≤ k → (∀ x ∈ L, x ∈ u) → L.Sublist (wordPow u k)
  | [], _, _, _ => List.nil_sublist _
  | a :: L, 0, hlen, _ => by simp at hlen
  | a :: L, k + 1, hlen, hmem => by
    rw [wordPow_succ]
    have ha : [a].Sublist u := List.singleton_sublist.mpr (hmem a List.mem_cons_self)
    have hL : L.Sublist (wordPow u k) :=
      sublist_wordPow_of_length_le (by simp only [List.length_cons] at hlen; omega)
        fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
    simpa using ha.append hL

private theorem mem_centralizer_decreasingWord_of_mem_centralizer_wordPow {m : ℕ} {u w : List ℕ+}
    (hm : 1 ≤ m) (hu : IsPermWord m u) {r : ℕ} (hr : m ≤ r) (hw : w ∈ centralizer (wordPow u r)) :
    w ∈ centralizer (decreasingWord m) := by
  have hsub : ((List.range m).reverse.map fun i ↦ Nat.succPNat (m - m + i)).Sublist
      (wordPow u r) := by
    refine sublist_wordPow_of_length_le (by simp [hr]) fun x hx ↦ ?_
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_reverse, List.mem_range] at hj
    exact mem_of_isPermWord hu (by rw [Nat.succPNat_coe]; omega)
  have hrow := prop_row_cond hw (isWordBounded_wordPow (isWordBounded_of_isPermWord hu) r)
    hm le_rfl hsub
  exact (prop_staircase m w).mpr hrow

private theorem mem_centralizer_append {d a b : List ℕ+}
    (ha : a ∈ centralizer d) (hb : b ∈ centralizer d) : a ++ b ∈ centralizer d := by
  rw [mem_centralizer_iff] at ha hb ⊢
  have h1 : KnuthEquiv (d ++ (a ++ b)) (a ++ (d ++ b)) := by
    simpa only [List.append_assoc] using ha.append_right b
  have h2 : KnuthEquiv (a ++ (d ++ b)) ((a ++ b) ++ d) := by
    simpa only [List.append_assoc] using hb.append_left a
  exact knuthEquiv_trans h1 h2

/-- **Main Theorem of Section 3 (`ppm.tex:1214-1257`)**: every permutation `u ∈ 𝔖_m` (`1 ≤ m`)
is `m`-stable, i.e., `C(u^k) = C(u^m)` for all `k ≥ m`. -/
theorem thm_permWord_isKStable {m : ℕ} {u : List ℕ+} (hm : 1 ≤ m) (hu : IsPermWord m u) :
    IsKStable u m := by
  rw [isKStable_iff]
  refine ⟨hm, fun k hk ↦ ?_⟩
  have hstep : ∀ r, m ≤ r → centralizer (wordPow u (r + 1)) = centralizer (wordPow u r) := by
    intro r hr
    ext w
    have hpduk := knuthEquiv_wordPow_succ_decreasingWord hu hr
    constructor
    · intro hw
      have hw_de : w ∈ centralizer (decreasingWord m) :=
        mem_centralizer_decreasingWord_of_mem_centralizer_wordPow
          hm hu (hr.trans (Nat.le_succ r)) hw
      have hur_de : wordPow u r ∈ centralizer (decreasingWord m) :=
        (prop_staircase m _).mpr fun i _ _ ↦
          rowMaxBounded_of_isWordBounded
            (isWordBounded_wordPow (isWordBounded_of_isPermWord hu) r) i
      have hw_ur_de : w ++ wordPow u r ∈ centralizer (decreasingWord m) :=
        mem_centralizer_append hw_de hur_de
      have hur_w_de : wordPow u r ++ w ∈ centralizer (decreasingWord m) :=
        mem_centralizer_append hur_de hw_de
      rw [mem_centralizer_iff] at hw hw_de ⊢
      have h1 : KnuthEquiv (decreasingWord m ++ (w ++ wordPow u r))
          (w ++ (decreasingWord m ++ wordPow u r)) := by
        simpa only [List.append_assoc] using hw_de.append_right (wordPow u r)
      have h2 : KnuthEquiv (w ++ (decreasingWord m ++ wordPow u r)) (w ++ wordPow u (r + 1)) :=
        (knuthEquiv_symm hpduk).append_left w
      have h3 : KnuthEquiv (w ++ wordPow u (r + 1)) (wordPow u (r + 1) ++ w) := hw.symm
      have h4 : KnuthEquiv (wordPow u (r + 1) ++ w)
          (decreasingWord m ++ (wordPow u r ++ w)) := by
        simpa only [List.append_assoc] using hpduk.append_right w
      have hkn := knuthEquiv_trans h1 (knuthEquiv_trans h2 (knuthEquiv_trans h3 h4))
      exact (knuthEquiv_of_decreasingWord_append_left
        ((prop_staircase m _).mp hw_ur_de) ((prop_staircase m _).mp hur_w_de) hkn).symm
    · intro hw
      have hw_de : w ∈ centralizer (decreasingWord m) :=
        mem_centralizer_decreasingWord_of_mem_centralizer_wordPow hm hu hr hw
      rw [mem_centralizer_iff] at hw hw_de ⊢
      have h1 : KnuthEquiv (w ++ wordPow u (r + 1))
          (w ++ (decreasingWord m ++ wordPow u r)) := hpduk.append_left w
      have h2 : KnuthEquiv (w ++ (decreasingWord m ++ wordPow u r))
          (decreasingWord m ++ (w ++ wordPow u r)) := by
        simpa only [List.append_assoc] using (knuthEquiv_symm hw_de).append_right (wordPow u r)
      have h3 : KnuthEquiv (decreasingWord m ++ (w ++ wordPow u r))
          (decreasingWord m ++ (wordPow u r ++ w)) :=
        (knuthEquiv_symm hw).append_left (decreasingWord m)
      have h4 : KnuthEquiv (decreasingWord m ++ (wordPow u r ++ w))
          (wordPow u (r + 1) ++ w) := by
        simpa only [List.append_assoc] using (knuthEquiv_symm hpduk).append_right w
      exact (knuthEquiv_trans h1 (knuthEquiv_trans h2 (knuthEquiv_trans h3 h4))).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    exact (hstep (m + d) (Nat.le_add_right m d)).trans (ih (Nat.le_add_right m d))

private def evalRowBump (x : ℕ+) : List ℕ+ → List ℕ+ × Option ℕ+
  | [] => ([x], none)
  | y :: ys =>
    if y ≤ x then
      let res := evalRowBump x ys
      (y :: res.1, res.2)
    else (x :: ys, some y)

private theorem evalRowBump_eq (x : ℕ+) (r : List ℕ+) : evalRowBump x r = rowBump x r := by
  induction r with
  | nil => simp [evalRowBump, rowBump_nil]
  | cons y ys ih =>
    by_cases hyx : y ≤ x
    · simp [evalRowBump, hyx, rowBump_cons_of_le ys hyx, ih]
    · have hxy : x < y := lt_of_not_ge hyx
      simp [evalRowBump, hyx, rowBump_cons_of_lt ys hxy]

private def evalRowInsert (x : ℕ+) : List (List ℕ+) → List (List ℕ+)
  | [] => [[x]]
  | r :: rs =>
    let res := evalRowBump x r
    match res.2 with
    | none => res.1 :: rs
    | some y => res.1 :: evalRowInsert y rs

private theorem evalRowInsert_eq (x : ℕ+) (T : List (List ℕ+)) :
    evalRowInsert x T = rowInsert x T := by
  induction T generalizing x with
  | nil => simp [evalRowInsert, rowInsert_nil]
  | cons r rs ih =>
    dsimp only [evalRowInsert]
    rw [evalRowBump_eq]
    cases hb : (rowBump x r).2 with
    | none => dsimp only; rw [rowInsert_cons_of_eq_none rs hb]
    | some y => dsimp only; rw [rowInsert_cons_of_eq_some rs hb, ih y]

private theorem evalFoldl_eq (w : List ℕ+) (T : List (List ℕ+)) :
    w.foldl (fun U x ↦ evalRowInsert x U) T = w.foldl (fun U x ↦ rowInsert x U) T := by
  simp only [evalRowInsert_eq]

/-- **Failure of strong stability for general permutations** (`ppm.tex:1269-1270`): for
`u = [1, 2, 3, 4] ∈ 𝔖_4`, the word `w = [4, 1, 2, 3]` lies in `C(u^3)` but not in `C(u^2)`. -/
theorem permWord_not_stronglyStable_witness :
    IsPermWord 4 ([1, 2, 3, 4] : List ℕ+) ∧
      ([4, 1, 2, 3] : List ℕ+) ∈ centralizer (wordPow ([1, 2, 3, 4] : List ℕ+) 3) ∧
      ([4, 1, 2, 3] : List ℕ+) ∉ centralizer (wordPow ([1, 2, 3, 4] : List ℕ+) 2) := by
  have hperm : IsPermWord 4 ([1, 2, 3, 4] : List ℕ+) := by
    rw [isPermWord_def]
    have hrange : (List.range 4).map Nat.succPNat = ([1, 2, 3, 4] : List ℕ+) := by decide
    rw [hrange]
  have hmem : ([4, 1, 2, 3] : List ℕ+) ∈ centralizer (wordPow ([1, 2, 3, 4] : List ℕ+) 3) := by
    rw [mem_centralizer_iff_insertionTableau, wordPow_succ, wordPow_succ, wordPow_one,
      insertionTableau_eq_foldl, insertionTableau_eq_foldl, ← evalFoldl_eq, ← evalFoldl_eq]
    decide
  have hnot : ([4, 1, 2, 3] : List ℕ+) ∉ centralizer (wordPow ([1, 2, 3, 4] : List ℕ+) 2) := by
    rw [mem_centralizer_iff_insertionTableau, wordPow_succ, wordPow_one,
      insertionTableau_eq_foldl, insertionTableau_eq_foldl, ← evalFoldl_eq, ← evalFoldl_eq]
    decide
  exact ⟨hperm, hmem, hnot⟩

/-- The permutation `u = [1, 2, 3, 4] ∈ 𝔖_4` is not strongly stable (`ppm.tex:1269-1270`). -/
theorem permWord_not_stronglyStable : ¬ IsStronglyStable ([1, 2, 3, 4] : List ℕ+) := by
  intro h
  obtain ⟨_, hmem, hnot⟩ := permWord_not_stronglyStable_witness
  have h2 := (isStronglyStable_iff.mp h) 2 (by omega)
  have h3 := (isStronglyStable_iff.mp h) 3 (by omega)
  rw [h3, ← h2] at hmem
  exact hnot hmem

/-- **Proposition `C(u^k)` (`ppm.tex:1272-1281`, `\label{C(u^k)}`)**: the decreasing permutation
`δ_m = m (m - 1) ⋯ 1` is strongly stable for every `m : ℕ`. -/
theorem prop_decreasingWord_stronglyStable (m : ℕ) : IsStronglyStable (decreasingWord m) := by
  rw [isStronglyStable_iff]
  intro k hk
  cases m with
  | zero =>
    have hnil : ∀ r : ℕ, wordPow ([] : List ℕ+) r = [] := by
      intro r
      induction r with
      | zero => exact wordPow_zero _
      | succ r ih => rw [wordPow_succ, List.nil_append, ih]
    rw [decreasingWord_zero, hnil k]
  | succ m =>
    refine Set.Subset.antisymm (fun w hw ↦ ?_)
      (centralizer_subset_wordPow (decreasingWord (m + 1)) hk)
    have hm_bdd : isWordBounded (m + 1) (wordPow (decreasingWord (m + 1)) k) :=
      isWordBounded_wordPow (fun x hx ↦ mem_decreasingWord_iff.mp hx) k
    have hsub :
        ((List.range (m + 1)).reverse.map fun i ↦ Nat.succPNat ((m + 1) - (m + 1) + i)).Sublist
          (wordPow (decreasingWord (m + 1)) k) := by
      simp only [Nat.sub_self, Nat.zero_add, ← decreasingWord_def]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [wordPow_succ]
      exact List.sublist_append_left _ _
    have hrow := prop_row_cond hw hm_bdd (Nat.succ_pos m) le_rfl hsub
    exact (prop_staircase (m + 1) w).mpr hrow

end Papers.arxiv_2512_21401
