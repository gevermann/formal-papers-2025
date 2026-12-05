module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.LevelPlanarity

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Sequential PQ-Ordering Characterization and PQ-to-Laminar Decomposition Basics

This module proves:

* `lem_pqprob_characterization` (`lem:pqprobCharacterization`, `main.tex:360-368`): an instance
  `(X, (T_0, ..., T_{k-1}))` of Sequential PQ-Ordering is a yes-instance iff there exist local
  linear orders `σ_i` of `L(T_i)` satisfying each `T_i` that agree on every adjacent overlap
  `L(T_i) ∩ L(T_{i+1})`.
* Block-partition and adjacency-preserving permutation lemmas used to analyze PQ-trees.
* `pqToTwoLaminar` (`main.tex:438-448`), its leaf-list preservation, well-formedness, and linear
  node-count bound (`nodeCount + 1 ≤ 2 * T.nodeCount`).
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Sorted-List Uniqueness and Restriction Lemmas -/

/-- Two duplicate-free lists with the same elements that are both strictly increasing under a
linear order `σ` are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff {α : Type*} (σ : LinearOrder α) {l₁ l₂ : List α}
    (h1 : l₁.Pairwise σ.lt) (h2 : l₂.Pairwise σ.lt) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  let _ : LinearOrder α := σ
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have ha_in : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
          rcases List.mem_cons.mp ha_in with rfl | ha_bs
          · exact hne rfl
          · exact lt_asymm hlt (h2.1 a ha_bs)
        · have hb_in : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
          rcases List.mem_cons.mp hb_in with rfl | hb_as
          · exact hne rfl
          · exact lt_asymm hgt (h1.1 b hb_as)
      subst hab
      congr 1
      refine ih h1.2 h2.2 fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        have hne : x ≠ a := fun h ↦ lt_irrefl a (h ▸ h1.1 x hxa)
        exact (hx.mp (Or.inr hxa)).resolve_left hne
      · intro hxb
        have hne : x ≠ a := fun h ↦ lt_irrefl a (h ▸ h2.1 x hxb)
        exact (hx.mpr (Or.inr hxb)).resolve_left hne

/-- Restricting a global linear order `σ` on `X` to a subset `S : Finset X` yields the same sorted
list as `restrictOrderToList σ S`. -/
theorem map_val_linearOrderToList_eq_restrict {X : Type*} [Fintype X] [DecidableEq X]
    (σ : LinearOrder X) (S : Finset X) (σS : LinearOrder {x : X // x ∈ S})
    (hagree : ∀ (x y : X) (hx : x ∈ S) (hy : y ∈ S), σ.le x y ↔ σS.le ⟨x, hx⟩ ⟨y, hy⟩) :
    (linearOrderToList σS).map Subtype.val = restrictOrderToList σ S := by
  refine eq_of_pairwise_lt_of_mem_iff σ ?_ (pairwise_lt_restrictOrderToList σ S) ?_
  · rw [List.pairwise_map]
    refine (pairwise_lt_linearOrderToList σS).imp fun {a b} hlt ↦ ?_
    have hle : σ.le a.1 b.1 := (hagree a.1 b.1 a.2 b.2).mpr (@le_of_lt _ σS.toPreorder _ _ hlt)
    have hne : a.1 ≠ b.1 := fun h ↦ (@ne_of_lt _ σS.toPreorder _ _ hlt) (Subtype.ext h)
    exact @lt_of_le_of_ne _ σ.toPartialOrder _ _ hle hne
  · intro x
    rw [List.mem_map, mem_restrictOrderToList]
    constructor
    · rintro ⟨y, _, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, mem_linearOrderToList σS ⟨x, hx⟩, rfl⟩

/-- `linearOrderToList` of `listToLinearOrder l hcov` recovers `l` when `l.Nodup`. -/
theorem linearOrderToList_listToLinearOrder {α : Type*} [Fintype α] [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (hcov : ∀ x : α, x ∈ l) :
    linearOrderToList (listToLinearOrder l hcov) = l := by
  refine eq_of_pairwise_lt_of_mem_iff (listToLinearOrder l hcov)
    (pairwise_lt_linearOrderToList _) ?_ fun x ↦ ?_
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [listToLinearOrder_lt_iff]
    rw [List.Nodup.idxOf_getElem hnd i hi, List.Nodup.idxOf_getElem hnd j hj]
    exact hij
  · exact ⟨fun _ ↦ hcov x, fun _ ↦ mem_linearOrderToList _ x⟩

/-! ### Lemma `lem:pqprobCharacterization` (`main.tex:360-368`) -/

/-- **Lemma (`lem:pqprobCharacterization`, `main.tex:360-368`)**: An instance `I` of Sequential
PQ-Ordering is a yes-instance if and only if there exist local linear orders `σ_i` of `L(T_i)`
satisfying each `T_i` that order common elements consistently between adjacent trees `T_i` and
`T_{i+1}`. -/
theorem lem_pqprob_characterization {X : Type*} [Fintype X] [DecidableEq X]
    (I : SeqPQInstance X) :
    I.IsYes ↔
      ∃ σ : (i : Fin I.numTrees) → LinearOrder {x : X // x ∈ (I.trees i).leaves},
        (∀ i : Fin I.numTrees,
          (I.trees i).Represents ((linearOrderToList (σ i)).map Subtype.val)) ∧
        ∀ (i : Fin I.numTrees) (hi : i.val + 1 < I.numTrees) (x y : X)
          (hx1 : x ∈ (I.trees i).leaves) (hx2 : x ∈ (I.trees ⟨i.val + 1, hi⟩).leaves)
          (hy1 : y ∈ (I.trees i).leaves) (hy2 : y ∈ (I.trees ⟨i.val + 1, hi⟩).leaves),
          (σ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (σ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩ := by
  rw [SeqPQInstance.isYes_iff]
  constructor
  · rintro ⟨σX, hsat⟩
    let σ : (i : Fin I.numTrees) → LinearOrder {x : X // x ∈ (I.trees i).leaves} :=
      fun i ↦ @linearOrderOfInj _ _ σX Subtype.val (fun _ _ h ↦ Subtype.ext h)
    refine ⟨σ, fun i ↦ ?_, fun i hi x y hx1 hx2 hy1 hy2 ↦ ?_⟩
    · have hmap := map_val_linearOrderToList_eq_restrict σX (I.trees i).leaves (σ i)
        (fun x y hx hy ↦
          (@linearOrderOfInj_le_iff _ _ σX Subtype.val
            (fun _ _ h ↦ Subtype.ext h) ⟨x, hx⟩ ⟨y, hy⟩).symm)
      rw [hmap]
      exact (PQTree.satisfies_iff _ _).mp (hsat i)
    · exact Iff.trans (@linearOrderOfInj_le_iff _ _ σX Subtype.val _ ⟨x, hx1⟩ ⟨y, hy1⟩)
        (@linearOrderOfInj_le_iff _ _ σX Subtype.val _ ⟨x, hx2⟩ ⟨y, hy2⟩).symm
  · rintro ⟨σ, hrep, hadj⟩
    obtain ⟨σX, hσX⟩ := exists_global_order_of_consistent_seq I.numTrees
      (fun i ↦ (I.trees i).leaves) I.consecutive_appearance σ hadj
    refine ⟨σX, fun i ↦ ?_⟩
    rw [PQTree.satisfies_iff]
    have hmap := map_val_linearOrderToList_eq_restrict σX (I.trees i).leaves (σ i) (hσX i)
    rw [← hmap]
    exact hrep i

/-! ### Consecutivity and Block-Partition Lemmas on Lists -/

/-- If `l = pref ++ mid ++ suff`, `A` is consecutive in `mid`, and `A` is disjoint from `pref` and
`suff`, then `A` is consecutive in `l`. -/
theorem isConsecutiveList_of_decomp {α : Type*} (pref mid suff : List α) (A : Finset α)
    (hmid : IsConsecutiveList mid A) (hpref : ∀ x ∈ pref, x ∉ A) (hsuff : ∀ x ∈ suff, x ∉ A) :
    IsConsecutiveList (pref ++ mid ++ suff) A := by
  rw [isConsecutiveList_iff] at hmid ⊢
  intro i j m hi hj hm hij hjm hli hlm
  have hlen : (pref ++ mid ++ suff).length = pref.length + mid.length + suff.length := by
    simp only [List.length_append]
  have hi_ge : pref.length ≤ i := by
    by_contra hlt
    have hlt' : i < pref.length := Nat.lt_of_not_ge hlt
    have h1 : (pref ++ mid ++ suff)[i]'hi = pref[i]'hlt' := by
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left hlt']
    rw [h1] at hli
    exact hpref _ (List.getElem_mem hlt') hli
  have hm_lt : m < pref.length + mid.length := by
    by_contra hge
    have hge' : pref.length + mid.length ≤ m := Nat.le_of_not_lt hge
    have hm' : m - (pref.length + mid.length) < suff.length := by omega
    have h1 : (pref ++ mid ++ suff)[m]'hm = suff[m - (pref.length + mid.length)]'hm' := by
      rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
      simp only [List.length_append]
    rw [h1] at hlm
    exact hsuff _ (List.getElem_mem hm') hlm
  have get_mid : ∀ (k : ℕ) (hk : k < (pref ++ mid ++ suff).length)
      (hk1 : pref.length ≤ k) (hk2 : k < pref.length + mid.length),
      (pref ++ mid ++ suff)[k]'hk = mid[k - pref.length]'(by omega) := by
    intro k hk hk1 hk2
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right hk1]
  rw [get_mid i hi hi_ge (by omega)] at hli
  rw [get_mid m hm (by omega) hm_lt] at hlm
  rw [get_mid j hj (by omega) (by omega)]
  exact hmid (i - pref.length) (j - pref.length) (m - pref.length) (by omega) (by omega)
    (by omega) (by omega) (by omega) hli hlm

/-- If `A` contains every element of `mid`, then `A` is trivially consecutive in `mid`. -/
theorem isConsecutiveList_of_subset {α : Type*} (mid : List α) (A : Finset α)
    (hsub : ∀ x ∈ mid, x ∈ A) : IsConsecutiveList mid A := by
  rw [isConsecutiveList_iff]
  exact fun _ j _ _ hj _ _ _ _ _ ↦ hsub _ (List.getElem_mem hj)

/-- Splitting a list `l` into `l.filter p ++ l.filter (¬ p)` when every `p`-element precedes every
`¬p`-element. -/
private theorem eq_filter_append_filter_not {α : Type*} (l : List α) (p : α → Bool)
    (hord : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      i < j → p l[j] = true → p l[i] = true) :
    l = l.filter p ++ l.filter (fun x ↦ !p x) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hpa : p a with
    | true =>
      simp only [List.filter_cons, hpa, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      congr 1
      refine ih fun i j hi hj hij hpj ↦ ?_
      have := hord (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (Nat.succ_lt_succ hij) (by simpa using hpj)
      simpa using this
    | false =>
      have hall : ∀ x ∈ as, p x = false := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        cases hpx : p as[k] with
        | false => rfl
        | true =>
          have h0 := hord 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk)
            (Nat.zero_lt_succ k) (by simpa using hpx)
          simp only [List.getElem_cons_zero] at h0
          rw [hpa] at h0
          exact absurd h0 (by decide)
      have hf1 : as.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
        rw [hall x hx]; decide
      have hf2 : as.filter (fun x ↦ !p x) = as := List.filter_eq_self.mpr fun x hx ↦ by
        rw [hall x hx]; rfl
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hf1, hf2,
        List.nil_append]

/-- Partitioning a list `l` along an ordered sequence of pairwise-disjoint covering `Finset`s when
earlier blocks strictly precede later blocks in `l`. -/
private theorem eq_flatten_filter_of_ordered_blocks {α : Type*} [DecidableEq α]
    (l : List α) (qs : List (Finset α))
    (hcov : ∀ x ∈ l, ∃ q ∈ qs, x ∈ q)
    (hdisj : qs.Pairwise Disjoint)
    (hord : ∀ (r s : ℕ) (hr : r < qs.length) (hs : s < qs.length), r < s →
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
        l[i] ∈ qs[r] → l[j] ∈ qs[s] → i < j) :
    l = (qs.map fun q ↦ l.filter fun x ↦ decide (x ∈ q)).flatten := by
  induction qs generalizing l with
  | nil =>
    cases l with
    | nil => rfl
    | cons a _ =>
      obtain ⟨q, hq, _⟩ := hcov a List.mem_cons_self
      simp at hq
  | cons q rest ih =>
    rw [List.pairwise_cons] at hdisj
    have hp_ord : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
        i < j → decide (l[j] ∈ q) = true → decide (l[i] ∈ q) = true := by
      intro i j hi hj hij hjq
      rw [decide_eq_true_eq] at hjq ⊢
      obtain ⟨q', hq', hiq'⟩ := hcov l[i] (List.getElem_mem hi)
      rcases List.mem_cons.mp hq' with rfl | hq'_rest
      · exact hiq'
      · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hq'_rest
        have hlt := hord 0 (s + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hs)
          (Nat.zero_lt_succ s) j i hj hi (by simpa using hjq) (by simpa using hiq')
        omega
    have hsplit := eq_filter_append_filter_not l (fun x ↦ decide (x ∈ q)) hp_ord
    set l1 := l.filter fun x ↦ decide (x ∈ q)
    set l2 := l.filter fun x ↦ !decide (x ∈ q)
    have hl2_cov : ∀ x ∈ l2, ∃ q' ∈ rest, x ∈ q' := by
      intro x hx
      rw [List.mem_filter] at hx
      have hnotq : x ∉ q := by simpa using hx.2
      obtain ⟨q', hq', hxq'⟩ := hcov x hx.1
      exact ⟨q', (List.mem_cons.mp hq').resolve_left (fun h ↦ hnotq (h ▸ hxq')), hxq'⟩
    have hl2_ord : ∀ (r s : ℕ) (hr : r < rest.length) (hs : s < rest.length), r < s →
        ∀ (i j : ℕ) (hi : i < l2.length) (hj : j < l2.length),
          l2[i] ∈ rest[r] → l2[j] ∈ rest[s] → i < j := by
      intro r s hr hs hrs i j hi hj hi_mem hj_mem
      have hl_len : l.length = l1.length + l2.length := by
        rw [← List.length_append, ← hsplit]
      have hi' : l1.length + i < l.length := by omega
      have hj' : l1.length + j < l.length := by omega
      have hgi : l[l1.length + i]'hi' = l2[i]'hi := by
        have h1 : (l1 ++ l2)[l1.length + i]'(by rw [List.length_append]; omega) = l2[i]'hi := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
        simpa [← hsplit] using h1
      have hgj : l[l1.length + j]'hj' = l2[j]'hj := by
        have h1 : (l1 ++ l2)[l1.length + j]'(by rw [List.length_append]; omega) = l2[j]'hj := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
        simpa [← hsplit] using h1
      have hlt := hord (r + 1) (s + 1) (Nat.succ_lt_succ hr) (Nat.succ_lt_succ hs)
        (Nat.succ_lt_succ hrs) (l1.length + i) (l1.length + j) hi' hj'
        (by simpa [hgi] using hi_mem) (by simpa [hgj] using hj_mem)
      omega
    have hl2_eq := ih l2 hl2_cov hdisj.2 hl2_ord
    have hmap_eq : rest.map (fun q' ↦ l2.filter fun x ↦ decide (x ∈ q')) =
        rest.map (fun q' ↦ l.filter fun x ↦ decide (x ∈ q')) := by
      refine List.map_congr_left fun q' hq' ↦ ?_
      rw [List.filter_filter]
      refine List.filter_congr fun x _ ↦ ?_
      have hdj : Disjoint q q' := hdisj.1 q' hq'
      by_cases hxq' : x ∈ q'
      · have hnotq : x ∉ q := Finset.disjoint_right.mp hdj hxq'
        simp [hxq', hnotq]
      · simp [hxq']
    rw [List.map_cons, List.flatten_cons, ← hmap_eq, ← hl2_eq]
    exact hsplit

/-- Consecutivity is preserved when filtering `l` to any subset `B`. -/
theorem isConsecutiveList_filter_of_sub {α : Type*} [DecidableEq α]
    (l : List α) (B A : Finset α) (hA : IsConsecutiveList l A) :
    IsConsecutiveList (l.filter fun x ↦ decide (x ∈ B)) A := by
  have hgen : ∀ (l' : List α),
      (∀ (i j m : ℕ) (hi : i < l'.length) (hj : j < l'.length) (hm : m < l'.length),
        i ≤ j → j ≤ m → l'[i] ∈ A → l'[m] ∈ A → l'[j] ∈ B → l'[j] ∈ A) →
      IsConsecutiveList (l'.filter fun x ↦ decide (x ∈ B)) A := by
    intro l' h'
    induction l' with
    | nil =>
      rw [isConsecutiveList_iff]
      intro i _ _ hi; simp at hi
    | cons a as ih =>
      have h_as : ∀ (i j m : ℕ) (hi : i < as.length) (hj : j < as.length) (hm : m < as.length),
          i ≤ j → j ≤ m → as[i] ∈ A → as[m] ∈ A → as[j] ∈ B → as[j] ∈ A :=
        fun i j m hi hj hm hij hjm hia hma hjb ↦
          h' (i + 1) (j + 1) (m + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (Nat.succ_lt_succ hm) (Nat.succ_le_succ hij) (Nat.succ_le_succ hjm) hia hma hjb
      rw [List.filter_cons]
      split_ifs with haB
      · rw [isConsecutiveList_iff]
        intro i j m hi hj hm hij hjm hli hlm
        cases i with
        | zero =>
          cases j with
          | zero => exact hli
          | succ j' =>
            cases m with
            | zero => omega
            | succ m' =>
              simp only [List.getElem_cons_zero] at hli
              simp only [List.getElem_cons_succ] at hlm ⊢
              have hsub : ∀ (t : List α) (p q : ℕ)
                  (hp : p < (t.filter fun x ↦ decide (x ∈ B)).length)
                  (hq : q < (t.filter fun x ↦ decide (x ∈ B)).length), p ≤ q →
                  ∃ (p' q' : ℕ) (hp' : p' < t.length) (hq' : q' < t.length),
                    p' ≤ q' ∧ t[p']'hp' = (t.filter fun x ↦ decide (x ∈ B))[p]'hp ∧
                    t[q']'hq' = (t.filter fun x ↦ decide (x ∈ B))[q]'hq := by
                intro t
                induction t with
                | nil => intro p _ hp; simp at hp
                | cons u us ihu =>
                  intro p q hp hq hpq
                  simp only [List.filter_cons] at hp hq ⊢
                  split_ifs at hp hq ⊢ with hu
                  · cases p with
                    | zero =>
                      cases q with
                      | zero =>
                        exact ⟨0, 0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, le_rfl, rfl, rfl⟩
                      | succ q' =>
                        have hq' : q' < (us.filter fun x ↦ decide (x ∈ B)).length := by
                          simp only [List.length_cons] at hq; omega
                        obtain ⟨_, q1, _, hq1, _, _, hgetq⟩ := ihu q' q' hq' hq' le_rfl
                        exact ⟨0, q1 + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hq1, Nat.zero_le _,
                          rfl, by simpa using hgetq⟩
                    | succ p' =>
                      cases q with
                      | zero => omega
                      | succ q' =>
                        simp only [List.length_cons] at hp hq
                        obtain ⟨p1, q1, hp1, hq1, hpq1, hgp, hgq⟩ :=
                          ihu p' q' (by omega) (by omega) (by omega)
                        exact ⟨p1 + 1, q1 + 1, Nat.succ_lt_succ hp1, Nat.succ_lt_succ hq1,
                          Nat.succ_le_succ hpq1, by simpa using hgp, by simpa using hgq⟩
                  · obtain ⟨p1, q1, hp1, hq1, hpq1, hgp, hgq⟩ := ihu p q hp hq hpq
                    exact ⟨p1 + 1, q1 + 1, Nat.succ_lt_succ hp1, Nat.succ_lt_succ hq1,
                      Nat.succ_le_succ hpq1, by simpa using hgp, by simpa using hgq⟩
              simp only [List.length_cons] at hj hm
              have hj'_lt : j' < (as.filter fun x ↦ decide (x ∈ B)).length := by omega
              have hm'_lt : m' < (as.filter fun x ↦ decide (x ∈ B)).length := by omega
              obtain ⟨j1, m1, hj1, hm1, hjm1, hgj, hgm⟩ :=
                hsub as j' m' hj'_lt hm'_lt (by omega)
              have hjB : as[j1]'hj1 ∈ B := by
                rw [hgj]
                exact decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hj'_lt)).2
              rw [← hgj]
              exact h' 0 (j1 + 1) (m1 + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj1)
                (Nat.succ_lt_succ hm1) (Nat.zero_le _) (Nat.succ_le_succ hjm1)
                (by simpa using hli) (by simpa [hgm] using hlm) (by simpa using hjB)
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            cases m with
            | zero => omega
            | succ m' =>
              simp only [List.length_cons] at hi hj hm
              simp only [List.getElem_cons_succ] at hli hlm ⊢
              exact (isConsecutiveList_iff _ _).mp (ih h_as) i' j' m'
                (by omega) (by omega) (by omega) (by omega) (by omega) hli hlm
      · exact ih h_as
  rw [isConsecutiveList_iff] at hA
  exact hgen l fun i j m hi hj hm hij hjm hia hma _ ↦ hA i j m hi hj hm hij hjm hia hma

/-- **Block-partition theorem**: Given a list `l` covered by a list of nonempty, pairwise-disjoint
consecutive blocks `Bs`, there exists a permutation `idxs` of `List.finRange Bs.length` whose
block-filtered chunks flatten to `l`, and in which block `idxs[r]` strictly precedes block
`idxs[s]` in `l` for `r < s`. -/
theorem split_list_of_consecutive_blocks {α : Type*} [DecidableEq α]
    (l : List α) (Bs : List (Finset α))
    (hne : ∀ (i : Fin Bs.length), (Bs[i.val]'i.isLt).Nonempty)
    (hcov : ∀ x, x ∈ l ↔ ∃ (i : Fin Bs.length), x ∈ Bs[i.val]'i.isLt)
    (hdisj : ∀ (i j : Fin Bs.length), i ≠ j → Disjoint (Bs[i.val]'i.isLt) (Bs[j.val]'j.isLt))
    (hcons : ∀ (i : Fin Bs.length), IsConsecutiveList l (Bs[i.val]'i.isLt)) :
    ∃ idxs : List (Fin Bs.length),
      idxs.Perm (List.finRange Bs.length) ∧
      l = (idxs.map fun i ↦ l.filter fun x ↦ decide (x ∈ Bs[i.val]'i.isLt)).flatten ∧
      ∀ (r s : ℕ) (hr : r < idxs.length) (hs : s < idxs.length), r < s →
        ∀ (p q : ℕ) (hp : p < l.length) (hq : q < l.length),
          l[p] ∈ Bs[(idxs[r]'hr).val]'(idxs[r]'hr).isLt →
          l[q] ∈ Bs[(idxs[s]'hs).val]'(idxs[s]'hs).isLt → p < q := by
  let S : Fin Bs.length → Finset (Fin l.length) :=
    fun i ↦ Finset.univ.filter fun k : Fin l.length ↦ l[k.val]'k.isLt ∈ Bs[i.val]'i.isLt
  have hS_ne : ∀ i : Fin Bs.length, (S i).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((hcov x).mpr ⟨i, hx⟩)
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hget] using hx⟩⟩
  let lo : Fin Bs.length → ℕ := fun i ↦ ((S i).min' (hS_ne i)).val
  let hi : Fin Bs.length → ℕ := fun i ↦ ((S i).max' (hS_ne i)).val
  have hlo_mem : ∀ i : Fin Bs.length, l[lo i]'((S i).min' (hS_ne i)).isLt ∈ Bs[i.val]'i.isLt :=
    fun i ↦ (Finset.mem_filter.mp (Finset.min'_mem (S i) (hS_ne i))).2
  have hhi_mem : ∀ i : Fin Bs.length, l[hi i]'((S i).max' (hS_ne i)).isLt ∈ Bs[i.val]'i.isLt :=
    fun i ↦ (Finset.mem_filter.mp (Finset.max'_mem (S i) (hS_ne i))).2
  have hinterval : ∀ (i : Fin Bs.length) (k : ℕ) (hk : k < l.length),
      l[k]'hk ∈ Bs[i.val]'i.isLt ↔ lo i ≤ k ∧ k ≤ hi i := by
    intro i k hk
    constructor
    · intro hmem
      have hkS : (⟨k, hk⟩ : Fin l.length) ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      exact ⟨Finset.min'_le (S i) ⟨k, hk⟩ hkS, Finset.le_max' (S i) ⟨k, hk⟩ hkS⟩
    · rintro ⟨h1, h2⟩
      exact (isConsecutiveList_iff _ _).mp (hcons i) (lo i) k (hi i)
        ((S i).min' (hS_ne i)).isLt hk ((S i).max' (hS_ne i)).isLt h1 h2 (hlo_mem i) (hhi_mem i)
  have hsep : ∀ (i j : Fin Bs.length), i ≠ j → hi i < lo j ∨ hi j < lo i := by
    intro i j hij
    have hdj := hdisj i j hij
    by_contra hnot
    push Not at hnot
    have h1 : lo i ≤ hi i := Finset.min'_le_max' (S i) (hS_ne i)
    have h2 : lo j ≤ hi j := Finset.min'_le_max' (S j) (hS_ne j)
    let k := max (lo i) (lo j)
    have hki_le : k ≤ hi i := by dsimp only [k]; omega
    have hkj_le : k ≤ hi j := by dsimp only [k]; omega
    have hhi_lt : hi i < l.length := ((S i).max' (hS_ne i)).isLt
    have hk : k < l.length := by omega
    have hki : l[k]'hk ∈ Bs[i.val]'i.isLt := (hinterval i k hk).mpr ⟨le_max_left _ _, hki_le⟩
    have hkj : l[k]'hk ∈ Bs[j.val]'j.isLt := (hinterval j k hk).mpr ⟨le_max_right _ _, hkj_le⟩
    exact Finset.disjoint_left.mp hdj hki hkj
  have hlo_inj : Function.Injective lo := by
    intro i j heq
    by_contra hne_ij
    have h1 : lo i ≤ hi i := Finset.min'_le_max' (S i) (hS_ne i)
    have h2 : lo j ≤ hi j := Finset.min'_le_max' (S j) (hS_ne j)
    rcases hsep i j hne_ij with h | h <;> omega
  let σIdx : LinearOrder (Fin Bs.length) := linearOrderOfInj lo hlo_inj
  let idxs : List (Fin Bs.length) := linearOrderToList σIdx
  have hidxs_perm : idxs.Perm (List.finRange Bs.length) :=
    (List.perm_ext_iff_of_nodup (nodup_linearOrderToList σIdx) (List.nodup_finRange _)).mpr
      fun i ↦ ⟨fun _ ↦ List.mem_finRange i, fun _ ↦ mem_linearOrderToList σIdx i⟩
  have hidxs_ord : ∀ (r s : ℕ) (hr : r < idxs.length) (hs : s < idxs.length), r < s →
      ∀ (p q : ℕ) (hp : p < l.length) (hq : q < l.length),
        l[p] ∈ Bs[(idxs[r]'hr).val]'(idxs[r]'hr).isLt →
        l[q] ∈ Bs[(idxs[s]'hs).val]'(idxs[s]'hs).isLt → p < q := by
    intro r s hr hs hrs p q hp hq hp_mem hq_mem
    have hlt_σ : σIdx.lt (idxs[r]'hr) (idxs[s]'hs) :=
      List.pairwise_iff_getElem.mp (pairwise_lt_linearOrderToList σIdx) r s hr hs hrs
    have hlo_lt : lo (idxs[r]'hr) < lo (idxs[s]'hs) :=
      (linearOrderOfInj_lt_iff hlo_inj _ _).mp hlt_σ
    have hne_rs : idxs[r]'hr ≠ idxs[s]'hs := fun h ↦ by rw [h] at hlo_lt; exact lt_irrefl _ hlo_lt
    have hp_int := (hinterval (idxs[r]'hr) p hp).mp hp_mem
    have hq_int := (hinterval (idxs[s]'hs) q hq).mp hq_mem
    have hhi_lt : hi (idxs[r]'hr) < lo (idxs[s]'hs) := by
      rcases hsep (idxs[r]'hr) (idxs[s]'hs) hne_rs with h | h
      · exact h
      · have : lo (idxs[s]'hs) ≤ hi (idxs[s]'hs) := Finset.min'_le_max' (S _) (hS_ne _)
        omega
    omega
  refine ⟨idxs, hidxs_perm, ?_, hidxs_ord⟩
  let qs : List (Finset α) := idxs.map fun i ↦ Bs[i.val]'i.isLt
  have hqs_cov : ∀ x ∈ l, ∃ q ∈ qs, x ∈ q := by
    intro x hx
    obtain ⟨i, hi_mem⟩ := (hcov x).mp hx
    exact ⟨Bs[i.val]'i.isLt, List.mem_map.mpr ⟨i, mem_linearOrderToList σIdx i, rfl⟩, hi_mem⟩
  have hqs_disj : qs.Pairwise Disjoint := by
    rw [List.pairwise_map]
    exact (nodup_linearOrderToList σIdx).imp fun {a b} hne_ab ↦ hdisj a b hne_ab
  have hqs_ord : ∀ (r s : ℕ) (hr : r < qs.length) (hs : s < qs.length), r < s →
      ∀ (p q : ℕ) (hp : p < l.length) (hq : q < l.length),
        l[p] ∈ qs[r] → l[q] ∈ qs[s] → p < q := by
    intro r s hr hs hrs p q hp hq hp_mem hq_mem
    have hr' : r < idxs.length := by simpa [qs] using hr
    have hs' : s < idxs.length := by simpa [qs] using hs
    have hgr : qs[r]'hr = Bs[(idxs[r]'hr').val]'(idxs[r]'hr').isLt := by
      simp only [qs, List.getElem_map]
    have hgs : qs[s]'hs = Bs[(idxs[s]'hs').val]'(idxs[s]'hs').isLt := by
      simp only [qs, List.getElem_map]
    rw [hgr] at hp_mem; rw [hgs] at hq_mem
    exact hidxs_ord r s hr' hs' hrs p q hp hq hp_mem hq_mem
  have hflat := eq_flatten_filter_of_ordered_blocks l qs hqs_cov hqs_disj hqs_ord
  have hmap_eq : qs.map (fun q ↦ l.filter fun x ↦ decide (x ∈ q)) =
      idxs.map (fun i ↦ l.filter fun x ↦ decide (x ∈ Bs[i.val]'i.isLt)) := by
    simp only [qs, List.map_map]; rfl
  rwa [hmap_eq] at hflat

/-- Any bijection `f : Fin m → Fin m` preserving adjacency (`|f(j+1) - f(j)| = 1`) is either the
identity or the reversal `j ↦ m - 1 - j`. -/
theorem adj_preserving_bijection_eq_id_or_rev {m : ℕ} (f : Fin m → Fin m)
    (hinj : Function.Injective f)
    (hadj : ∀ (j : ℕ) (hj : j + 1 < m),
      (f ⟨j + 1, hj⟩).val = (f ⟨j, by omega⟩).val + 1 ∨
      (f ⟨j, by omega⟩).val = (f ⟨j + 1, hj⟩).val + 1) :
    (∀ j : Fin m, (f j).val = j.val) ∨ (∀ j : Fin m, (f j).val = m - 1 - j.val) := by
  by_cases hm : m ≤ 1
  · left
    intro j
    have := j.isLt; have := (f j).isLt; omega
  · have hm2 : 2 ≤ m := by omega
    rcases hadj 0 (by omega) with hup | hdn
    · left
      have hstep : ∀ (j : ℕ),
          (∀ hj : j < m, (f ⟨j, hj⟩).val = (f ⟨0, by omega⟩).val + j) ∧
          (∀ hj1 : j + 1 < m, (f ⟨j + 1, hj1⟩).val = (f ⟨0, by omega⟩).val + (j + 1)) := by
        intro j
        induction j with
        | zero => exact ⟨fun _ ↦ by simp, fun _ ↦ hup⟩
        | succ j ih =>
          refine ⟨ih.2, fun hj2 ↦ ?_⟩
          have h1 := ih.1 (by omega)
          have h2 := ih.2 (by omega)
          rcases hadj (j + 1) hj2 with h | h
          · omega
          · exfalso
            have heq : f ⟨j + 1 + 1, hj2⟩ = f ⟨j, by omega⟩ := Fin.ext (by omega)
            have := congrArg Fin.val (hinj heq)
            dsimp only at this
            omega
      have hlast := (hstep (m - 1)).1 (by omega)
      have hlt_m := (f ⟨m - 1, by omega⟩).isLt
      have hf0 : (f ⟨0, by omega⟩).val = 0 := by omega
      intro j
      have hj := (hstep j.val).1 j.isLt
      rw [hf0, zero_add] at hj
      exact hj
    · right
      have hstep : ∀ (j : ℕ),
          (∀ hj : j < m, (f ⟨j, hj⟩).val + j = (f ⟨0, by omega⟩).val) ∧
          (∀ hj1 : j + 1 < m, (f ⟨j + 1, hj1⟩).val + (j + 1) = (f ⟨0, by omega⟩).val) := by
        intro j
        induction j with
        | zero => exact ⟨fun _ ↦ by simp, fun _ ↦ by omega⟩
        | succ j ih =>
          refine ⟨ih.2, fun hj2 ↦ ?_⟩
          have h1 := ih.1 (by omega)
          have h2 := ih.2 (by omega)
          rcases hadj (j + 1) hj2 with h | h
          · exfalso
            have heq : f ⟨j + 1 + 1, hj2⟩ = f ⟨j, by omega⟩ := Fin.ext (by omega)
            have := congrArg Fin.val (hinj heq)
            dsimp only at this
            omega
          · omega
      have hlast := (hstep (m - 1)).1 (by omega)
      have hf0_lt := (f ⟨0, by omega⟩).isLt
      have hf0 : (f ⟨0, by omega⟩).val = m - 1 := by omega
      intro j
      cases j with | mk jv hlt =>
      have hj := (hstep jv).1 hlt
      dsimp only
      omega

/-! ### Decomposition of a `PQTree` into Two `LaminarTree`s (`main.tex:438-448`) -/

/-- Every `IsNonNullSubtree` PQ-tree has a nonempty leaf list. -/
theorem PQTree.leavesList_ne_nil_of_isNonNullSubtree {α : Type*} (T : PQTree α)
    (h : T.IsNonNullSubtree) : T.leavesList ≠ [] := by
  match T with
  | .null => exact False.elim (not_isNonNullSubtree_null h)
  | .empty => exact False.elim (not_isNonNullSubtree_empty h)
  | .leaf x => simp
  | .pNode cs =>
    rw [isNonNullSubtree_pNode] at h
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h.1
    have hc_ne := leavesList_ne_nil_of_isNonNullSubtree c (h.2 c hc)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hc_ne
    exact List.ne_nil_of_mem (by rw [leavesList_pNode, List.mem_flatMap]; exact ⟨c, hc, hx⟩)
  | .qNode cs =>
    rw [isNonNullSubtree_qNode] at h
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h.1
    have hc_ne := leavesList_ne_nil_of_isNonNullSubtree c (h.2 c hc)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hc_ne
    exact List.ne_nil_of_mem (by rw [leavesList_qNode, List.mem_flatMap]; exact ⟨c, hc, hx⟩)
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Pair adjacent elements of a list starting at even indices: `[a, b, c, d, ...]` becomes
`[node [a, b], node [c, d], ...]`. -/
def pairEven {α : Type*} : List (LaminarTree α) → List (LaminarTree α)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => .node [a, b] :: pairEven rest

/-- Pair adjacent elements of a list starting at odd indices: `[a, b, c, d, ...]` becomes
`[a, node [b, c], ...]`. -/
def pairOdd {α : Type*} : List (LaminarTree α) → List (LaminarTree α)
  | [] => []
  | a :: rest => a :: pairEven rest

/-- `pairEven` preserves the flattened leaf list. -/
theorem flatMap_leavesList_pairEven {α : Type*} (ts : List (LaminarTree α)) :
    (pairEven ts).flatMap LaminarTree.leavesList = ts.flatMap LaminarTree.leavesList := by
  match ts with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [pairEven, List.flatMap_cons, LaminarTree.leavesList_node, List.flatMap_nil,
      List.append_nil, List.append_assoc, flatMap_leavesList_pairEven rest]

/-- `pairOdd` preserves the flattened leaf list. -/
theorem flatMap_leavesList_pairOdd {α : Type*} (ts : List (LaminarTree α)) :
    (pairOdd ts).flatMap LaminarTree.leavesList = ts.flatMap LaminarTree.leavesList := by
  cases ts with
  | nil => rfl
  | cons a rest =>
    simp only [pairOdd, List.flatMap_cons, flatMap_leavesList_pairEven]

/-- `pairEven` adds at most `ts.length` extra internal nodes. -/
theorem sum_nodeCount_pairEven_le {α : Type*} (ts : List (LaminarTree α)) :
    ((pairEven ts).map LaminarTree.nodeCount).sum ≤
      (ts.map LaminarTree.nodeCount).sum + ts.length := by
  match ts with
  | [] => simp [pairEven]
  | [a] => simp [pairEven]
  | a :: b :: rest =>
    have ih := sum_nodeCount_pairEven_le rest
    simp only [pairEven, List.map_cons, List.sum_cons, LaminarTree.nodeCount_node, List.map_nil,
      List.sum_nil, add_zero, List.length_cons]
    omega

/-- `pairOdd` adds at most `ts.length` extra internal nodes. -/
theorem sum_nodeCount_pairOdd_le {α : Type*} (ts : List (LaminarTree α)) :
    ((pairOdd ts).map LaminarTree.nodeCount).sum ≤
      (ts.map LaminarTree.nodeCount).sum + ts.length := by
  cases ts with
  | nil => simp [pairOdd]
  | cons a rest =>
    have h := sum_nodeCount_pairEven_le rest
    simp only [pairOdd, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Exact characterization of constraint sets appearing in children of `pairEven ts`. -/
private theorem exists_mem_pairEven_constraintSets {α : Type*} [DecidableEq α]
    (ts : List (LaminarTree α)) (A : Finset α) :
    (∃ c ∈ pairEven ts, A ∈ c.constraintSets) ↔
      (∃ t ∈ ts, A ∈ t.constraintSets) ∨
      ∃ (j : ℕ) (hj : j + 1 < ts.length),
        j % 2 = 0 ∧ A = (ts[j]'(by omega)).leaves ∪ (ts[j + 1]'hj).leaves := by
  match ts with
  | [] =>
    simp [pairEven]
  | [a] =>
    simp only [pairEven, List.mem_singleton, exists_eq_left, List.length_singleton]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, hj, _⟩)
      · exact h
      · omega
  | a :: b :: rest =>
    have ih := exists_mem_pairEven_constraintSets rest A
    have hpair_eq : (LaminarTree.node [a, b]).leaves = a.leaves ∪ b.leaves := by
      ext x
      simp only [LaminarTree.mem_leaves, LaminarTree.leavesList_node, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_append, Finset.mem_union]
    constructor
    · rintro ⟨c, hc, hAc⟩
      simp only [pairEven, List.mem_cons] at hc
      rcases hc with rfl | hc_rest
      · rw [LaminarTree.mem_constraintSets_node] at hAc
        rcases hAc with rfl | ⟨d, hd, hAd⟩
        · exact Or.inr ⟨0, by simp, rfl, hpair_eq⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with hda | hdb
          · exact Or.inl ⟨a, List.mem_cons_self, hda ▸ hAd⟩
          · exact Or.inl ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hdb ▸ hAd⟩
      · rcases ih.mp ⟨c, hc_rest, hAc⟩ with ⟨t, ht, hAt⟩ | ⟨j, hj, hmod, hEq⟩
        · exact Or.inl ⟨t, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht), hAt⟩
        · exact Or.inr ⟨j + 2, by simp only [List.length_cons]; omega, by omega, by simpa using hEq⟩
    · rintro (⟨t, ht, hAt⟩ | ⟨j, hj, hmod, hEq⟩)
      · rcases List.mem_cons.mp ht with hta | ht'
        · refine ⟨.node [a, b], by simp [pairEven], ?_⟩
          rw [LaminarTree.mem_constraintSets_node]
          exact Or.inr ⟨a, List.mem_cons_self, hta ▸ hAt⟩
        · rcases List.mem_cons.mp ht' with htb | ht''
          · refine ⟨.node [a, b], by simp [pairEven], ?_⟩
            rw [LaminarTree.mem_constraintSets_node]
            exact Or.inr ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, htb ▸ hAt⟩
          · obtain ⟨c, hc, hAc⟩ := ih.mpr (Or.inl ⟨t, ht'', hAt⟩)
            exact ⟨c, by simp [pairEven, hc], hAc⟩
      · cases j with
        | zero =>
          refine ⟨.node [a, b], by simp [pairEven], ?_⟩
          rw [LaminarTree.mem_constraintSets_node]
          left
          simpa [hpair_eq] using hEq
        | succ j' =>
          cases j' with
          | zero => omega
          | succ j'' =>
            have hj'' : j'' + 1 < rest.length := by simp only [List.length_cons] at hj; omega
            have hEq' : A = (rest[j'']'(by omega)).leaves ∪ (rest[j'' + 1]'hj'').leaves := by
              simpa using hEq
            obtain ⟨c, hc, hAc⟩ := ih.mpr (Or.inr ⟨j'', hj'', by omega, hEq'⟩)
            exact ⟨c, by simp [pairEven, hc], hAc⟩

/-- Exact characterization of constraint sets of `.node (pairEven ts)`. -/
theorem mem_constraintSets_node_pairEven {α : Type*} [DecidableEq α]
    (ts : List (LaminarTree α)) (A : Finset α) :
    A ∈ (LaminarTree.node (pairEven ts)).constraintSets ↔
      A = (LaminarTree.node ts).leaves ∨
      (∃ t ∈ ts, A ∈ t.constraintSets) ∨
      ∃ (j : ℕ) (hj : j + 1 < ts.length),
        j % 2 = 0 ∧ A = (ts[j]'(by omega)).leaves ∪ (ts[j + 1]'hj).leaves := by
  have hleaves_eq : (LaminarTree.node (pairEven ts)).leaves = (LaminarTree.node ts).leaves := by
    ext x
    simp only [LaminarTree.mem_leaves, LaminarTree.leavesList_node, flatMap_leavesList_pairEven]
  rw [LaminarTree.mem_constraintSets_node, hleaves_eq, exists_mem_pairEven_constraintSets]

/-- Exact characterization of constraint sets of `.node (pairOdd ts)`. -/
theorem mem_constraintSets_node_pairOdd {α : Type*} [DecidableEq α]
    (ts : List (LaminarTree α)) (A : Finset α) :
    A ∈ (LaminarTree.node (pairOdd ts)).constraintSets ↔
      A = (LaminarTree.node ts).leaves ∨
      (∃ t ∈ ts, A ∈ t.constraintSets) ∨
      ∃ (j : ℕ) (hj : j + 1 < ts.length),
        j % 2 = 1 ∧ A = (ts[j]'(by omega)).leaves ∪ (ts[j + 1]'hj).leaves := by
  have hleaves_eq : (LaminarTree.node (pairOdd ts)).leaves = (LaminarTree.node ts).leaves := by
    ext x
    simp only [LaminarTree.mem_leaves, LaminarTree.leavesList_node, flatMap_leavesList_pairOdd]
  rw [LaminarTree.mem_constraintSets_node, hleaves_eq]
  refine or_congr_right ?_
  cases ts with
  | nil => simp [pairOdd]
  | cons a rest =>
    simp only [pairOdd]
    constructor
    · rintro ⟨c, hc, hAc⟩
      rcases List.mem_cons.mp hc with hca | hc_rest
      · exact Or.inl ⟨a, List.mem_cons_self, hca ▸ hAc⟩
      · rcases (exists_mem_pairEven_constraintSets rest A).mp ⟨c, hc_rest, hAc⟩ with
          ⟨t, ht, hAt⟩ | ⟨j, hj, hmod, hEq⟩
        · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, hAt⟩
        · exact Or.inr ⟨j + 1, by simp only [List.length_cons]; omega, by omega, by simpa using hEq⟩
    · rintro (⟨t, ht, hAt⟩ | ⟨j, hj, hmod, hEq⟩)
      · rcases List.mem_cons.mp ht with hta | ht'
        · exact ⟨a, List.mem_cons_self, hta ▸ hAt⟩
        · obtain ⟨c, hc, hAc⟩ := (exists_mem_pairEven_constraintSets rest A).mpr
            (Or.inl ⟨t, ht', hAt⟩)
          exact ⟨c, List.mem_cons_of_mem _ hc, hAc⟩
      · cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' + 1 < rest.length := by simp only [List.length_cons] at hj; omega
          have hEq' : A = (rest[j']'(by omega)).leaves ∪ (rest[j' + 1]'hj').leaves := by
            simpa using hEq
          obtain ⟨c, hc, hAc⟩ := (exists_mem_pairEven_constraintSets rest A).mpr
            (Or.inr ⟨j', hj', by omega, hEq'⟩)
          exact ⟨c, List.mem_cons_of_mem _ hc, hAc⟩

/-- Decompose a `PQTree` into two `LaminarTree`s `(T¹, T²)` (`main.tex:441-447`): P-nodes appear in
both, while adjacent Q-node child pairs are distributed alternatingly between `T¹` (even indices)
and `T²` (odd indices). -/
def pqToTwoLaminar {α : Type*} : PQTree α → LaminarTree α × LaminarTree α
  | .null => (.empty, .empty)
  | .empty => (.empty, .empty)
  | .leaf x => (.leaf x, .leaf x)
  | .pNode cs =>
    let ps := cs.attach.map fun ⟨c, _⟩ ↦ pqToTwoLaminar c
    (.node (ps.map Prod.fst), .node (ps.map Prod.snd))
  | .qNode cs =>
    let ps := cs.attach.map fun ⟨c, _⟩ ↦ pqToTwoLaminar c
    (.node (pairEven (ps.map Prod.fst)), .node (pairOdd (ps.map Prod.snd)))
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Equation lemma for `pqToTwoLaminar` on `.null`. -/
@[simp] theorem pqToTwoLaminar_null {α : Type*} :
    pqToTwoLaminar (PQTree.null : PQTree α) = (.empty, .empty) := by rw [pqToTwoLaminar]

/-- Equation lemma for `pqToTwoLaminar` on `.empty`. -/
@[simp] theorem pqToTwoLaminar_empty {α : Type*} :
    pqToTwoLaminar (PQTree.empty : PQTree α) = (.empty, .empty) := by rw [pqToTwoLaminar]

/-- Equation lemma for `pqToTwoLaminar` on `.leaf`. -/
@[simp] theorem pqToTwoLaminar_leaf {α : Type*} (x : α) :
    pqToTwoLaminar (PQTree.leaf x) = (.leaf x, .leaf x) := by rw [pqToTwoLaminar]

/-- Equation lemma for `pqToTwoLaminar` on `.pNode`. -/
theorem pqToTwoLaminar_pNode {α : Type*} (cs : List (PQTree α)) :
    pqToTwoLaminar (.pNode cs) =
      (.node (cs.map fun c ↦ (pqToTwoLaminar c).1),
       .node (cs.map fun c ↦ (pqToTwoLaminar c).2)) := by
  rw [pqToTwoLaminar]
  have hmap : ∀ (f : PQTree α → LaminarTree α),
      (cs.attach.map fun ⟨c, _⟩ ↦ f c) = cs.map f := by
    intro f
    induction cs with
    | nil => rfl
    | cons a as ih => simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
  simp only [List.map_map]
  exact Prod.ext (congrArg LaminarTree.node (hmap fun c ↦ (pqToTwoLaminar c).1))
    (congrArg LaminarTree.node (hmap fun c ↦ (pqToTwoLaminar c).2))

/-- Equation lemma for `pqToTwoLaminar` on `.qNode`. -/
theorem pqToTwoLaminar_qNode {α : Type*} (cs : List (PQTree α)) :
    pqToTwoLaminar (.qNode cs) =
      (.node (pairEven (cs.map fun c ↦ (pqToTwoLaminar c).1)),
       .node (pairOdd (cs.map fun c ↦ (pqToTwoLaminar c).2))) := by
  rw [pqToTwoLaminar]
  have hmap : ∀ (f : PQTree α → LaminarTree α),
      (cs.attach.map fun ⟨c, _⟩ ↦ f c) = cs.map f := by
    intro f
    induction cs with
    | nil => rfl
    | cons a as ih => simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
  simp only [List.map_map]
  exact Prod.ext
    (congrArg (fun l ↦ LaminarTree.node (pairEven l)) (hmap fun c ↦ (pqToTwoLaminar c).1))
    (congrArg (fun l ↦ LaminarTree.node (pairOdd l)) (hmap fun c ↦ (pqToTwoLaminar c).2))

/-- Both laminar trees produced by `pqToTwoLaminar T` have the exact same `leavesList` as `T`. -/
theorem leavesList_pqToTwoLaminar {α : Type*} (T : PQTree α) :
    (pqToTwoLaminar T).1.leavesList = T.leavesList ∧
    (pqToTwoLaminar T).2.leavesList = T.leavesList := by
  match T with
  | .null => simp
  | .empty => simp
  | .leaf x => simp
  | .pNode cs =>
    rw [pqToTwoLaminar_pNode]
    simp only [LaminarTree.leavesList_node, PQTree.leavesList_pNode, List.flatMap_map]
    refine ⟨List.flatMap_congr fun c hc ↦ (leavesList_pqToTwoLaminar c).1,
      List.flatMap_congr fun c hc ↦ (leavesList_pqToTwoLaminar c).2⟩
  | .qNode cs =>
    rw [pqToTwoLaminar_qNode]
    simp only [LaminarTree.leavesList_node, PQTree.leavesList_qNode, flatMap_leavesList_pairEven,
      flatMap_leavesList_pairOdd, List.flatMap_map]
    refine ⟨List.flatMap_congr fun c hc ↦ (leavesList_pqToTwoLaminar c).1,
      List.flatMap_congr fun c hc ↦ (leavesList_pqToTwoLaminar c).2⟩
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Both laminar trees of `pqToTwoLaminar T` have the exact same `leaves` as `T`. -/
theorem leaves_pqToTwoLaminar {α : Type*} [DecidableEq α] (T : PQTree α) :
    (pqToTwoLaminar T).1.leaves = T.leaves ∧ (pqToTwoLaminar T).2.leaves = T.leaves := by
  constructor <;> (ext x; simp only [LaminarTree.mem_leaves, PQTree.mem_leaves,
    (leavesList_pqToTwoLaminar T).1, (leavesList_pqToTwoLaminar T).2])

/-- Both laminar trees of `pqToTwoLaminar T` are well-formed when `T` is well-formed. -/
theorem wellFormed_pqToTwoLaminar {α : Type*} (T : PQTree α) (hwf : T.WellFormed) :
    (pqToTwoLaminar T).1.WellFormed ∧ (pqToTwoLaminar T).2.WellFormed := by
  rw [PQTree.wellFormed_iff] at hwf
  rw [LaminarTree.wellFormed_iff, LaminarTree.wellFormed_iff, (leavesList_pqToTwoLaminar T).1,
    (leavesList_pqToTwoLaminar T).2]
  exact ⟨hwf.1, hwf.1⟩

/-- Linear node-count bound for `pqToTwoLaminar T`: each laminar tree has at most
`2 * T.nodeCount - 1` nodes. -/
theorem nodeCount_pqToTwoLaminar_le {α : Type*} (T : PQTree α) :
    (pqToTwoLaminar T).1.nodeCount + 1 ≤ 2 * T.nodeCount ∧
    (pqToTwoLaminar T).2.nodeCount + 1 ≤ 2 * T.nodeCount := by
  match T with
  | .null => simp
  | .empty => simp
  | .leaf x => simp
  | .pNode cs =>
    rw [pqToTwoLaminar_pNode]
    simp only [LaminarTree.nodeCount_node, PQTree.nodeCount_pNode, List.map_map]
    have hsum : ∀ (l : List (PQTree α)),
        (∀ c ∈ l, (pqToTwoLaminar c).1.nodeCount + 1 ≤ 2 * c.nodeCount ∧
          (pqToTwoLaminar c).2.nodeCount + 1 ≤ 2 * c.nodeCount) →
        (l.map fun c ↦ (pqToTwoLaminar c).1.nodeCount).sum + l.length ≤
          2 * (l.map PQTree.nodeCount).sum ∧
        (l.map fun c ↦ (pqToTwoLaminar c).2.nodeCount).sum + l.length ≤
          2 * (l.map PQTree.nodeCount).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hl a List.mem_cons_self
        have has := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
        omega
    have hb := hsum cs fun c hc ↦ nodeCount_pqToTwoLaminar_le c
    change 1 + (cs.map fun c ↦ (pqToTwoLaminar c).1.nodeCount).sum + 1 ≤
        2 * (1 + (cs.map PQTree.nodeCount).sum) ∧
      1 + (cs.map fun c ↦ (pqToTwoLaminar c).2.nodeCount).sum + 1 ≤
        2 * (1 + (cs.map PQTree.nodeCount).sum)
    omega
  | .qNode cs =>
    rw [pqToTwoLaminar_qNode]
    simp only [LaminarTree.nodeCount_node, PQTree.nodeCount_qNode]
    have hp1 := sum_nodeCount_pairEven_le (cs.map fun c ↦ (pqToTwoLaminar c).1)
    have hp2 := sum_nodeCount_pairOdd_le (cs.map fun c ↦ (pqToTwoLaminar c).2)
    simp only [List.map_map, List.length_map] at hp1 hp2
    have hsum : ∀ (l : List (PQTree α)),
        (∀ c ∈ l, (pqToTwoLaminar c).1.nodeCount + 1 ≤ 2 * c.nodeCount ∧
          (pqToTwoLaminar c).2.nodeCount + 1 ≤ 2 * c.nodeCount) →
        (l.map fun c ↦ (pqToTwoLaminar c).1.nodeCount).sum + l.length ≤
          2 * (l.map PQTree.nodeCount).sum ∧
        (l.map fun c ↦ (pqToTwoLaminar c).2.nodeCount).sum + l.length ≤
          2 * (l.map PQTree.nodeCount).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hl a List.mem_cons_self
        have has := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
        omega
    have hb := hsum cs fun c hc ↦ nodeCount_pqToTwoLaminar_le c
    change 1 + ((pairEven (cs.map fun c ↦ (pqToTwoLaminar c).1)).map
        LaminarTree.nodeCount).sum + 1 ≤ 2 * (1 + (cs.map PQTree.nodeCount).sum) ∧
      1 + ((pairOdd (cs.map fun c ↦ (pqToTwoLaminar c).2)).map
        LaminarTree.nodeCount).sum + 1 ≤ 2 * (1 + (cs.map PQTree.nodeCount).sum)
    have h1 : (cs.map (LaminarTree.nodeCount ∘ fun c ↦ (pqToTwoLaminar c).1)).sum =
        (cs.map fun c ↦ (pqToTwoLaminar c).1.nodeCount).sum := rfl
    have h2 : (cs.map (LaminarTree.nodeCount ∘ fun c ↦ (pqToTwoLaminar c).2)).sum =
        (cs.map fun c ↦ (pqToTwoLaminar c).2.nodeCount).sum := rfl
    omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- For any `IsNonNullSubtree` `T`, its leaf set `T.leaves` belongs to
`(pqToTwoLaminar T).1.constraintSets`. -/
theorem leaves_mem_pqToTwoLaminar_constraintSets {α : Type*} [DecidableEq α]
    (T : PQTree α) (h : T.IsNonNullSubtree) :
    T.leaves ∈ (pqToTwoLaminar T).1.constraintSets := by
  rw [← (leaves_pqToTwoLaminar T).1]
  cases T with
  | null => exact False.elim (PQTree.not_isNonNullSubtree_null h)
  | empty => exact False.elim (PQTree.not_isNonNullSubtree_empty h)
  | leaf x =>
    rw [pqToTwoLaminar_leaf, LaminarTree.constraintSets_leaf, Finset.mem_singleton]
    ext y
    simp only [LaminarTree.mem_leaves, LaminarTree.leavesList_leaf, List.mem_singleton,
      Finset.mem_singleton]
  | pNode cs => rw [pqToTwoLaminar_pNode, LaminarTree.mem_constraintSets_node]; left; rfl
  | qNode cs => rw [pqToTwoLaminar_qNode, LaminarTree.mem_constraintSets_node]; left; rfl

/-- Concrete characterization of `SeqPQFin.IsYes` directly in terms of `I.numTrees` and
`I.trees`. -/
theorem seqPQFin_isYes_iff_orders (I : SeqPQFin) :
    I.IsYes ↔
      ∃ σ : (i : Fin I.numTrees) → LinearOrder {x : Fin I.nX // x ∈ (I.trees i).leaves},
        (∀ i : Fin I.numTrees,
          (I.trees i).Represents ((linearOrderToList (σ i)).map Subtype.val)) ∧
        ∀ (i : Fin I.numTrees) (hi : i.val + 1 < I.numTrees) (x y : Fin I.nX)
          (hx1 : x ∈ (I.trees i).leaves) (hx2 : x ∈ (I.trees ⟨i.val + 1, hi⟩).leaves)
          (hy1 : y ∈ (I.trees i).leaves) (hy2 : y ∈ (I.trees ⟨i.val + 1, hi⟩).leaves),
          (σ i).le ⟨x, hx1⟩ ⟨y, hy1⟩ ↔ (σ ⟨i.val + 1, hi⟩).le ⟨x, hx2⟩ ⟨y, hy2⟩ := by
  rw [SeqPQFin.isYes_iff]
  exact lem_pqprob_characterization I.toInstance

end Papers.arxiv_2502_16621
