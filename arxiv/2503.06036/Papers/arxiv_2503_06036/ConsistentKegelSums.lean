module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06036.KegelSums
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 5): Consistent Kegelspitze Linear Sums and Continuity (`arXiv:2503.06036`)

This module formalizes Definition `LinearSumInConK` (`main.tex:736-748`), Proposition
`ConLinExRemark` (`main.tex:809-822`), the Splitting-Lemma monotonicity chain (`main.tex:858`),
homomorphism preservation (`main.tex:918`), and directed-approximation continuity
(`main.tex:909-911`) for finitely linear sums in consistent kegelspitzen.

## Main definitions
- `Papers.arxiv_2503_06036.HasKegelLinearSum`: Definition `LinearSumInConK` (`main.tex:736-748`).
- `Papers.arxiv_2503_06036.kConsistentSum`, `Papers.arxiv_2503_06036.kConsistentFinSum`:
  well-defined linear sums of upper-bounded finite families in any consistent kegelspitze.

## Main results
- `Papers.arxiv_2503_06036.kegelFinSum_le_of_splitting`: Splitting-Lemma monotonicity in any
  total dcpo kegelspitze.
- `Papers.arxiv_2503_06036.kConsistentSum_hasKegelLinearSum`: Proposition `ConLinExRemark`
  (`main.tex:809-822`).
- `Papers.arxiv_2503_06036.kConsistentFinSum_le_of_splitting`,
  `Papers.arxiv_2503_06036.ObdaHom.map_kConsistentFinSum`,
  `Papers.arxiv_2503_06036.isLUB_kConsistentFinSum_approx`: algebraic, order, homomorphism, and
  directed-approximation properties for the Section 5 main theorem.
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

/-! ### 1. Splitting Monotonicity and Fixed-Weight Continuity in Total Kegelspitzen -/

section TotalKegelExtra

variable {M : Type u} [PartialOrder M] [IsDcpo M]

private theorem list_map_sum_toList' {ι α : Type*} [AddCommMonoid α] (s : Finset ι) (f : ι → α) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

private theorem list_map_fst_mk {α β : Type*} (l : List α) (f : α → ℝ) (g : α → β) :
    (l.map fun a ↦ (f a, g a)).map Prod.fst = l.map f := by
  rw [List.map_map]; rfl

private theorem list_sum_nonneg (ws : List ℝ) (hws : ∀ a ∈ ws, 0 ≤ a) : 0 ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons a as ih =>
    simp only [List.sum_cons]
    exact add_nonneg (hws a List.mem_cons_self) (ih fun b hb ↦ hws b (List.mem_cons_of_mem _ hb))

omit [PartialOrder M] [IsDcpo M] in
private theorem list_filter_fst_sum_le (l : List (ℝ × M)) (hnn : ∀ p ∈ l, 0 ≤ p.1) :
    ((l.filter fun p ↦ decide (p.1 ≠ 0)).map Prod.fst).sum ≤ (l.map Prod.fst).sum := by
  induction l with
  | nil => simp
  | cons p xs ih =>
    have hp0 : 0 ≤ p.1 := hnn p List.mem_cons_self
    have hxs : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
    rw [List.filter_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; linarith [ih hxs]
    · simp only [List.map_cons, List.sum_cons]; linarith [ih hxs]

omit [PartialOrder M] [IsDcpo M] in
private theorem list_perm_filter_zero_pos (l : List (ℝ × M)) :
    l.Perm ((l.filter fun p ↦ !decide (p.1 ≠ 0)) ++ (l.filter fun p ↦ decide (p.1 ≠ 0))) := by
  induction l with
  | nil => simp
  | cons p xs ih =>
    rw [List.filter_cons, List.filter_cons]
    cases h : decide (p.1 ≠ 0)
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons p
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (ih.cons p).trans List.perm_middle.symm

omit [PartialOrder M] [IsDcpo M] in
private theorem list_fst_sum_eq_zero (l : List (ℝ × M)) (hall : ∀ p ∈ l, p.1 = 0) :
    (l.map Prod.fst).sum = 0 := by
  induction l with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, hall p List.mem_cons_self, zero_add]
    exact ih fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)

private theorem kegelTotalSum_append_zero_left (B : DcpoAlgebra kegelTheory M)
    (lz lp : List (ℝ × M)) (hz_nn : ∀ p ∈ lz, 0 ≤ p.1) (hp_nn : ∀ p ∈ lp, 0 ≤ p.1)
    (hz0 : (lz.map Prod.fst).sum = 0) (hp_sum : (lp.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B (lz ++ lp)
      (fun p hp ↦ (List.mem_append.mp hp).elim (hz_nn p) (hp_nn p))
      (by simp only [List.map_append, List.sum_append, hz0, zero_add]; exact hp_sum) =
      kegelTotalSum B lp hp_nn hp_sum := by
  induction lz with
  | nil => exact kegelTotalSum_congr B rfl _ _ _ _
  | cons p xs ih =>
    have hxs_nn : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hz_nn q (List.mem_cons_of_mem _ hq)
    have hp0 : p.1 = 0 := by
      have h1 : 0 ≤ p.1 := hz_nn p List.mem_cons_self
      have h2 : 0 ≤ (xs.map Prod.fst).sum := list_fst_sum_nonneg hxs_nn
      simp only [List.map_cons, List.sum_cons] at hz0; linarith
    have hxs0 : (xs.map Prod.fst).sum = 0 := by
      simp only [List.map_cons, List.sum_cons, hp0, zero_add] at hz0; exact hz0
    rcases p with ⟨r, x⟩
    dsimp only at hp0; subst hp0
    rw [kegelTotalSum_congr B (List.cons_append ..) _ _
      (fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | h
        · exact le_rfl
        · exact (List.mem_append.mp h).elim (hxs_nn q) (hp_nn q))
      (by simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hxs0,
        zero_add]; exact hp_sum)]
    rw [kegelTotalSum_zero_head B x (xs ++ lp)
      (fun q hq ↦ (List.mem_append.mp hq).elim (hxs_nn q) (hp_nn q))
      (by simp only [List.map_append, List.sum_append, hxs0, zero_add]; exact hp_sum)]
    exact ih hxs_nn hxs0

/-- Filtering out zero-weight entries preserves `kegelTotalSum`. -/
theorem kegelTotalSum_filter_pos (B : DcpoAlgebra kegelTheory M) (l : List (ℝ × M))
    (hnn : ∀ p ∈ l, 0 ≤ p.1) (hs : (l.map Prod.fst).sum ≤ 1) :
    let lpos := l.filter fun p ↦ decide (p.1 ≠ 0)
    kegelTotalSum B l hnn hs =
      kegelTotalSum B lpos
        (fun p hp ↦ hnn p (List.mem_of_mem_filter hp))
        (by
          have hle : (lpos.map Prod.fst).sum ≤ (l.map Prod.fst).sum := by
            clear hs
            induction l with
            | nil => simp [lpos]
            | cons p xs ih =>
              have hp0 : 0 ≤ p.1 := hnn p List.mem_cons_self
              have hxs : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
              simp only [lpos, List.filter_cons]
              split_ifs
              · simp only [List.map_cons, List.sum_cons]; linarith [ih hxs]
              · simp only [List.map_cons, List.sum_cons]; linarith [ih hxs]
          exact hle.trans hs) := by
  intro lpos
  let lzero := l.filter fun p ↦ !decide (p.1 ≠ 0)
  have hperm : l.Perm (lzero ++ lpos) := list_perm_filter_zero_pos l
  have hzero_nn : ∀ p ∈ lzero, 0 ≤ p.1 := fun p hp ↦ hnn p (List.mem_of_mem_filter hp)
  have hpos_nn : ∀ p ∈ lpos, 0 ≤ p.1 := fun p hp ↦ hnn p (List.mem_of_mem_filter hp)
  have hzero_sum : (lzero.map Prod.fst).sum = 0 :=
    list_fst_sum_eq_zero lzero fun p hp ↦ by simpa using (List.mem_filter.mp hp).2
  have hpos_sum : (lpos.map Prod.fst).sum ≤ 1 := (list_filter_fst_sum_le l hnn).trans hs
  rw [kegelTotalSum_perm B hperm hnn hs
    (fun p hp ↦ (List.mem_append.mp hp).elim (hzero_nn p) (hpos_nn p))
    (by simp only [List.map_append, List.sum_append, hzero_sum, zero_add]; exact hpos_sum)]
  exact kegelTotalSum_append_zero_left B lzero lpos hzero_nn hpos_nn hzero_sum hpos_sum

/-- Merging a block of repeated points at the head of a list preserves `kegelTotalSum`. -/
theorem kegelTotalSum_merge_append (B : DcpoAlgebra kegelTheory M) (z : M) :
    ∀ (n : ℕ) (ws : List ℝ) (rest : List (ℝ × M)), ws.length = n →
      (hws : ∀ a ∈ ws, 0 ≤ a) → (hrest : ∀ p ∈ rest, 0 ≤ p.1) →
      (hsum : ws.sum + (rest.map Prod.fst).sum ≤ 1) →
      kegelTotalSum B ((ws.map fun a ↦ (a, z)) ++ rest)
        (fun p hp ↦ (List.mem_append.mp hp).elim
          (fun h ↦ by rcases List.mem_map.mp h with ⟨a, ha, rfl⟩; exact hws a ha) (hrest p))
        (by
          have hm : ((ws.map fun a ↦ (a, z)).map Prod.fst).sum = ws.sum := by
            rw [list_map_fst_mk ws (fun a ↦ a) (fun _ ↦ z)]; simp
          simp only [List.map_append, List.sum_append, hm]; exact hsum) =
      kegelTotalSum B ((ws.sum, z) :: rest)
        (by
          intro p hp; rcases List.mem_cons.mp hp with rfl | h
          · exact list_sum_nonneg ws hws
          · exact hrest p h)
        (by simpa using hsum) := by
  intro n
  induction n with
  | zero =>
    intro ws rest hlen _ hrest hsum
    cases ws with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.sum_nil]
      exact (kegelTotalSum_zero_head B z rest hrest (by simpa using hsum)).symm
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro ws rest hlen hws hrest hsum
    cases ws with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | nil => exact kegelTotalSum_congr B (by simp) _ _ _ _
      | cons b bs =>
        have ha : 0 ≤ a := hws a List.mem_cons_self
        have hb : 0 ≤ b := hws b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hbs : ∀ c ∈ bs, 0 ≤ c := fun c hc ↦
          hws c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        have hbm : ((bs.map fun c ↦ (c, z)).map Prod.fst).sum = bs.sum := by
          rw [list_map_fst_mk bs (fun c ↦ c) (fun _ ↦ z)]; simp
        have hstep := kegelTotalSum_merge B a b z ((bs.map fun c ↦ (c, z)) ++ rest) ha hb
          (fun p hp ↦ (List.mem_append.mp hp).elim
            (fun h ↦ by rcases List.mem_map.mp h with ⟨c, hc, rfl⟩; exact hbs c hc) (hrest p))
          (by
            simp only [List.map_append, List.sum_append, hbm]
            simp only [List.sum_cons] at hsum; linarith)
        have hih := ih ((a + b) :: bs) rest
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (by
            intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
            · exact add_nonneg ha hb
            · exact hbs c hc')
          hrest (by simp only [List.sum_cons] at hsum ⊢; linarith)
        calc kegelTotalSum B ((((a :: b :: bs).map fun c ↦ (c, z)) ++ rest)) _ _
            = kegelTotalSum B ((a, z) :: (b, z) :: ((bs.map fun c ↦ (c, z)) ++ rest)) _ _ :=
                kegelTotalSum_congr B rfl _ _ _ _
          _ = kegelTotalSum B ((a + b, z) :: ((bs.map fun c ↦ (c, z)) ++ rest)) _ _ := hstep
          _ = kegelTotalSum B ((((a + b) :: bs).map fun c ↦ (c, z)) ++ rest) _ _ :=
                kegelTotalSum_congr B rfl _ _ _ _
          _ = kegelTotalSum B ((((a + b) :: bs).sum, z) :: rest) _ _ := hih
          _ = kegelTotalSum B (((a :: b :: bs).sum, z) :: rest) _ _ :=
                kegelTotalSum_congr B (by simp [add_assoc]) _ _ _ _

/-- Monotonicity of `kegelTotalSum` when weights increase pointwise (`0 ≤ r i ≤ s i`). -/
theorem kegelTotalSum_mono_weights {ι : Type*} (B : DcpoAlgebra kegelTheory M)
    (l : List ι) (r s : ι → ℝ) (y : ι → M)
    (hr : ∀ i ∈ l, 0 ≤ r i) (hrs : ∀ i ∈ l, r i ≤ s i)
    (hs1 : (l.map s).sum ≤ 1) :
    kegelTotalSum B (l.map fun i ↦ (r i, y i))
      (by intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩; exact hr i hi)
      (by
        have hle : ((l.map fun i ↦ (r i, y i)).map Prod.fst).sum ≤ (l.map s).sum := by
          clear hs1 hr
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            linarith [hrs a List.mem_cons_self, ih fun i hi ↦ hrs i (List.mem_cons_of_mem _ hi)]
        exact hle.trans hs1) ≤
      kegelTotalSum B (l.map fun i ↦ (s i, y i))
        (by
          intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
          exact (hr i hi).trans (hrs i hi))
        (by
          rw [list_map_fst_mk]; exact hs1) := by
  -- Induct by replacing entries one by one using `kegelTotalSum_mono_head_weight` + `Perm`.
  suffices hgen : ∀ (l : List ι) (rest : List (ℝ × M)) (hr : ∀ i ∈ l, 0 ≤ r i)
      (hrs : ∀ i ∈ l, r i ≤ s i) (hrest : ∀ p ∈ rest, 0 ≤ p.1)
      (hsum : (l.map s).sum + (rest.map Prod.fst).sum ≤ 1),
      kegelTotalSum B ((l.map fun i ↦ (r i, y i)) ++ rest)
        (fun p hp ↦ (List.mem_append.mp hp).elim
          (fun h ↦ by rcases List.mem_map.mp h with ⟨i, hi, rfl⟩; exact hr i hi) (hrest p))
        (by
          have hle : ((l.map fun i ↦ (r i, y i)).map Prod.fst).sum ≤ (l.map s).sum := by
            clear hsum hr hrest
            induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.sum_cons]
              linarith [hrs a List.mem_cons_self, ih fun i hi ↦ hrs i (List.mem_cons_of_mem _ hi)]
          simp only [List.map_append, List.sum_append]; linarith) ≤
      kegelTotalSum B ((l.map fun i ↦ (s i, y i)) ++ rest)
        (fun p hp ↦ (List.mem_append.mp hp).elim
          (fun h ↦ by rcases List.mem_map.mp h with ⟨i, hi, rfl⟩; exact (hr i hi).trans (hrs i hi))
          (hrest p))
        (by
          simp only [List.map_append, List.sum_append, list_map_fst_mk]; exact hsum) by
    simpa only [List.append_nil] using hgen l [] hr hrs (by simp) (by simpa using hs1)
  intro l
  induction l with
  | nil => intro rest _ _ _ _; exact le_rfl
  | cons a as ih =>
    intro rest hr hrs hrest hsum
    have ha0 : 0 ≤ r a := hr a List.mem_cons_self
    have has_le : r a ≤ s a := hrs a List.mem_cons_self
    have hsum' : s a + (as.map s).sum + (rest.map Prod.fst).sum ≤ 1 := by
      simp only [List.map_cons, List.sum_cons] at hsum; linarith
    have has_r_nn : ∀ i ∈ as, 0 ≤ r i := fun i hi ↦ hr i (List.mem_cons_of_mem _ hi)
    have has_rs : ∀ i ∈ as, r i ≤ s i := fun i hi ↦ hrs i (List.mem_cons_of_mem _ hi)
    have has_r_le : ((as.map fun i ↦ (r i, y i)).map Prod.fst).sum ≤ (as.map s).sum := by
      clear hsum hsum' hr hrs ha0 has_le hrest ih
      induction as with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.map_cons, List.sum_cons]
        linarith [has_rs b List.mem_cons_self,
          ihb (fun i hi ↦ has_r_nn i (List.mem_cons_of_mem _ hi))
            (fun i hi ↦ has_rs i (List.mem_cons_of_mem _ hi))]
    have h1 := kegelTotalSum_mono_head_weight B (r a) (s a) (y a)
      ((as.map fun i ↦ (r i, y i)) ++ rest) ha0 has_le
      (fun p hp ↦ (List.mem_append.mp hp).elim
        (fun h ↦ by rcases List.mem_map.mp h with ⟨i, hi, rfl⟩; exact has_r_nn i hi) (hrest p))
      (by simp only [List.map_append, List.sum_append]; linarith)
    have hp1 : ((s a, y a) :: ((as.map fun i ↦ (r i, y i)) ++ rest)).Perm
        ((as.map fun i ↦ (r i, y i)) ++ ((s a, y a) :: rest)) :=
      List.perm_middle.symm
    have hp2 : ((as.map fun i ↦ (s i, y i)) ++ ((s a, y a) :: rest)).Perm
        ((s a, y a) :: ((as.map fun i ↦ (s i, y i)) ++ rest)) :=
      List.perm_middle
    have h2 := ih ((s a, y a) :: rest) has_r_nn has_rs
      (by
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · exact ha0.trans has_le
        · exact hrest p h)
      (by simp only [List.map_cons, List.sum_cons]; linarith)
    refine le_trans ((kegelTotalSum_congr B rfl _ _ _ _).trans_le h1) ?_
    refine le_trans ((kegelTotalSum_perm B hp1 _ _ _ _).trans_le h2) ?_
    exact le_of_eq ((kegelTotalSum_perm B hp2 _ _
      (by
        intro p hp; rcases List.mem_cons.mp hp with rfl | h
        · exact ha0.trans has_le
        · exact (List.mem_append.mp h).elim
            (fun h' ↦ by
              rcases List.mem_map.mp h' with ⟨i, hi, rfl⟩
              exact (has_r_nn i hi).trans (has_rs i hi)) (hrest p))
      (by
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
          list_map_fst_mk]
        linarith)).trans (kegelTotalSum_congr B rfl _ _ _ _))

private theorem kegelTotalSum_expand_rows {α β : Type*} [Fintype β]
    (B : DcpoAlgebra kegelTheory M) (la : List α) (w : α → β → ℝ) (z : α → M)
    (rest : List (ℝ × M)) (hw : ∀ a b, 0 ≤ w a b) (hrest : ∀ p ∈ rest, 0 ≤ p.1)
    (hsum : (la.map fun a ↦ ∑ b : β, w a b).sum + (rest.map Prod.fst).sum ≤ 1) :
    kegelTotalSum B ((la.map fun a ↦ (∑ b : β, w a b, z a)) ++ rest)
      (fun p hp ↦ (List.mem_append.mp hp).elim
        (fun h ↦ by
          rcases List.mem_map.mp h with ⟨a, _, rfl⟩
          exact Finset.sum_nonneg fun b _ ↦ hw a b) (hrest p))
      (by
        simp only [List.map_append, List.sum_append, list_map_fst_mk]; exact hsum) =
    kegelTotalSum B ((la.flatMap fun a ↦ (Finset.univ : Finset β).toList.map fun b ↦ (w a b, z a))
        ++ rest)
      (fun p hp ↦ (List.mem_append.mp hp).elim
        (fun h ↦ by
          rcases List.mem_flatMap.mp h with ⟨a, _, hb⟩
          rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
          exact hw a b) (hrest p))
      (by
        have hm : ((la.flatMap fun a ↦ (Finset.univ : Finset β).toList.map
            fun b ↦ (w a b, z a)).map Prod.fst).sum =
            (la.map fun a ↦ ∑ b : β, w a b).sum := by
          clear hsum
          induction la with
          | nil => simp
          | cons a as ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
              List.sum_cons]
            congr 1
            rw [List.map_map]; exact list_map_sum_toList' Finset.univ (w a)
        simp only [List.map_append, List.sum_append, hm]; exact hsum) := by
  induction la generalizing rest with
  | nil => rfl
  | cons a as ih =>
    have hws : ((Finset.univ : Finset β).toList.map (w a)).sum = ∑ b : β, w a b :=
      list_map_sum_toList' Finset.univ (w a)
    have hmerge := kegelTotalSum_merge_append B (z a) _
      ((Finset.univ : Finset β).toList.map (w a))
      ((as.map fun a' ↦ (∑ b : β, w a' b, z a')) ++ rest) rfl
      (by intro c hc; rcases List.mem_map.mp hc with ⟨b, _, rfl⟩; exact hw a b)
      (fun p hp ↦ (List.mem_append.mp hp).elim
        (fun h ↦ by
          rcases List.mem_map.mp h with ⟨a', _, rfl⟩
          exact Finset.sum_nonneg fun b _ ↦ hw a' b) (hrest p))
      (by
        simp only [hws, List.map_append, List.sum_append, list_map_fst_mk]
        simp only [List.map_cons, List.sum_cons] at hsum; linarith)
    let block := (Finset.univ : Finset β).toList.map fun b ↦ (w a b, z a)
    have hblock_eq : ((Finset.univ : Finset β).toList.map (w a)).map (fun c ↦ (c, z a)) =
        block := by
      simp [block, List.map_map]
    have hblock_nn : ∀ p ∈ block, 0 ≤ p.1 := by
      intro p hp; rcases List.mem_map.mp hp with ⟨b, _, rfl⟩; exact hw a b
    have hblock_sum : (block.map Prod.fst).sum = ∑ b : β, w a b := by
      simp only [block, List.map_map]; exact list_map_sum_toList' Finset.univ (w a)
    have hih := ih (block ++ rest)
      (fun p hp ↦ (List.mem_append.mp hp).elim (hblock_nn p) (hrest p))
      (by
        simp only [List.map_append, List.sum_append, hblock_sum]
        simp only [List.map_cons, List.sum_cons] at hsum; linarith)
    have hp1 : (block ++ ((as.map fun a' ↦ (∑ b : β, w a' b, z a')) ++ rest)).Perm
        ((as.map fun a' ↦ (∑ b : β, w a' b, z a')) ++ (block ++ rest)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right rest
    have hp2 : ((as.flatMap fun a' ↦ (Finset.univ : Finset β).toList.map
        fun b ↦ (w a' b, z a')) ++ (block ++ rest)).Perm
        (block ++ ((as.flatMap fun a' ↦ (Finset.univ : Finset β).toList.map
          fun b ↦ (w a' b, z a')) ++ rest)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right rest
    have h_blk_as_nn :
        ∀ p ∈ block ++ ((as.map fun a' ↦ (∑ b : β, w a' b, z a')) ++ rest), 0 ≤ p.1 :=
      fun p hp ↦ (List.mem_append.mp hp).elim (hblock_nn p) fun h ↦
        (List.mem_append.mp h).elim
          (fun h' ↦ by
            rcases List.mem_map.mp h' with ⟨a', _, rfl⟩
            exact Finset.sum_nonneg fun b _ ↦ hw a' b) (hrest p)
    have h_blk_as_sum :
        ((block ++ ((as.map fun a' ↦ (∑ b : β, w a' b, z a')) ++ rest)).map Prod.fst).sum ≤ 1 := by
      simp only [List.map_append, List.sum_append, hblock_sum, list_map_fst_mk]
      simp only [List.map_cons, List.sum_cons] at hsum; linarith
    have h_blk_flat_nn :
        ∀ p ∈ block ++ ((as.flatMap fun a' ↦ (Finset.univ : Finset β).toList.map
          fun b ↦ (w a' b, z a')) ++ rest), 0 ≤ p.1 :=
      fun p hp ↦ (List.mem_append.mp hp).elim (hblock_nn p) fun h ↦
        (List.mem_append.mp h).elim
          (fun h' ↦ by
            rcases List.mem_flatMap.mp h' with ⟨a', _, hb⟩
            rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
            exact hw a' b) (hrest p)
    have h_blk_flat_sum :
        ((block ++ ((as.flatMap fun a' ↦ (Finset.univ : Finset β).toList.map
          fun b ↦ (w a' b, z a')) ++ rest)).map Prod.fst).sum ≤ 1 := by
      have heq := (hp2.map Prod.fst).sum_eq
      rw [← heq]
      have hfm : ∀ (l : List α), ((l.flatMap fun a' ↦ (Finset.univ : Finset β).toList.map
          fun b ↦ (w a' b, z a')).map Prod.fst).sum = (l.map fun a' ↦ ∑ b : β, w a' b).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, ihx, List.map_cons,
            List.sum_cons]
          congr 1; rw [List.map_map]; exact list_map_sum_toList' Finset.univ (w x)
      simp only [List.map_append, List.sum_append, hfm as, hblock_sum]
      simp only [List.map_cons, List.sum_cons] at hsum; linarith
    refine ((kegelTotalSum_congr B (show
      (((a :: as).map fun a' ↦ (∑ b : β, w a' b, z a')) ++ rest) =
        (((Finset.univ : Finset β).toList.map (w a)).sum, z a) ::
          ((as.map fun a' ↦ (∑ b : β, w a' b, z a')) ++ rest) by simp [hws])
      _ _ _ _).trans hmerge.symm).trans ?_
    refine (kegelTotalSum_congr B (by rw [hblock_eq]) _ _ h_blk_as_nn h_blk_as_sum).trans ?_
    refine ((kegelTotalSum_perm B hp1 h_blk_as_nn h_blk_as_sum _ _).trans hih).trans ?_
    refine (kegelTotalSum_perm B hp2 _ _ h_blk_flat_nn h_blk_flat_sum).trans ?_
    exact kegelTotalSum_congr B (by simp [block, List.append_assoc]) _ _ _ _

/-- Splitting-Lemma monotonicity chain (`main.tex:858`) in any total dcpo kegelspitze. -/
theorem kegelFinSum_le_of_splitting (B : DcpoAlgebra kegelTheory M) {ι κ : Type*}
    [Fintype ι] [Fintype κ] {r : ι → ℝ} {s : κ → ℝ} {x : ι → M} {y : κ → M}
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∑ i : ι, r i ≤ 1)
    (hs : ∀ j, 0 ≤ s j) (hs1 : ∑ j : κ, s j ≤ 1)
    {t : ι → κ → ℝ} (ht0 : ∀ i j, 0 ≤ t i j)
    (hrow : ∀ i, ∑ j : κ, t i j = r i) (hcol : ∀ j, ∑ i : ι, t i j ≤ s j)
    (hsupp : ∀ i j, t i j ≠ 0 → x i ≤ y j) :
    kegelFinSum B Finset.univ r x (fun i _ ↦ hr i) hr1 ≤
      kegelFinSum B Finset.univ s y (fun j _ ↦ hs j) hs1 := by
  classical
  -- Step 1: `∑_i r_i x_i = ∑_{(i,j)} t_{ij} x_i`.
  let pairsIJ : List (ι × κ) :=
    (Finset.univ : Finset ι).toList.flatMap fun i ↦
      (Finset.univ : Finset κ).toList.map fun j ↦ (i, j)
  let pairsJI : List (ι × κ) :=
    (Finset.univ : Finset κ).toList.flatMap fun j ↦
      (Finset.univ : Finset ι).toList.map fun i ↦ (i, j)
  have hpairs_perm : pairsIJ.Perm pairsJI := by
    have hnd1 : pairsIJ.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun i _ ↦ (Finset.nodup_toList _).map
        (fun j₁ j₂ h ↦ by simpa using h), ?_⟩
      refine (Finset.nodup_toList _).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
      intro p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨j₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    have hnd2 : pairsJI.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun j _ ↦ (Finset.nodup_toList _).map
        (fun i₁ i₂ h ↦ by simpa using h), ?_⟩
      refine (Finset.nodup_toList _).pairwise_of_forall_ne fun j₁ _ j₂ _ hne ↦ ?_
      intro p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨i₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨i₂, _, heq⟩
      exact hne (congrArg Prod.snd heq).symm
    exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun ⟨i, j⟩ ↦ by
      simp [pairsIJ, pairsJI]
  have hsum_ij : ((pairsIJ.map fun p ↦ (t p.1 p.2, x p.1)).map Prod.fst).sum ≤ 1 := by
    have heq : ((pairsIJ.map fun p ↦ (t p.1 p.2, x p.1)).map Prod.fst).sum =
        ∑ i : ι, ∑ j : κ, t i j := by
      simp only [pairsIJ, List.map_flatMap, List.map_map]
      have hf : ∀ (l : List ι), ((l.flatMap fun i ↦ (Finset.univ : Finset κ).toList.map
          fun j ↦ t i j).sum) = (l.map fun i ↦ ∑ j : κ, t i j).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
          congr 1; exact list_map_sum_toList' Finset.univ (t a)
      simpa only [Function.comp_def] using (hf _).trans (list_map_sum_toList' Finset.univ _)
    rw [heq]
    calc ∑ i : ι, ∑ j : κ, t i j = ∑ i : ι, r i := Finset.sum_congr rfl fun i _ ↦ hrow i
      _ ≤ 1 := hr1
  have hstep1 : kegelFinSum B Finset.univ r x (fun i _ ↦ hr i) hr1 =
      kegelTotalSum B (pairsIJ.map fun p ↦ (t p.1 p.2, x p.1))
        (by intro q hq; rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2) hsum_ij := by
    have he1 := kegelTotalSum_expand_rows B (Finset.univ : Finset ι).toList t x [] ht0 (by simp)
      (by
        simp only [List.map_nil, List.sum_nil, add_zero]
        rw [list_map_sum_toList' (Finset.univ : Finset ι) (fun i ↦ ∑ j : κ, t i j)]
        calc ∑ i : ι, ∑ j : κ, t i j = ∑ i : ι, r i := Finset.sum_congr rfl fun i _ ↦ hrow i
          _ ≤ 1 := hr1)
    simp only [List.append_nil] at he1
    rw [kegelFinSum_eq_list B Finset.univ Finset.univ.toList (List.Perm.refl _)]
    refine ((kegelTotalSum_congr B (show
      (Finset.univ : Finset ι).toList.map (fun i ↦ (r i, x i)) =
        (Finset.univ : Finset ι).toList.map (fun i ↦ (∑ j : κ, t i j, x i)) from
      List.map_congr_left fun i _ ↦ by rw [hrow i]) _ _ _ _).trans he1).trans ?_
    exact kegelTotalSum_congr B
      (by simp [pairsIJ, List.map_flatMap, List.map_map, Function.comp_def]) _ _ _ _
  -- Step 2: filter out `t i j = 0`, then apply `kegelTotalSum_mono_pts`.
  have hsum_ij_y : ((pairsIJ.map fun p ↦ (t p.1 p.2, y p.2)).map Prod.fst).sum ≤ 1 := by
    have heq : (pairsIJ.map fun p ↦ (t p.1 p.2, y p.2)).map Prod.fst =
        (pairsIJ.map fun p ↦ (t p.1 p.2, x p.1)).map Prod.fst := by
      simp [List.map_map, Function.comp_def]
    rw [heq]; exact hsum_ij
  have hstep2 : kegelTotalSum B (pairsIJ.map fun p ↦ (t p.1 p.2, x p.1))
        (by intro q hq; rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2) hsum_ij ≤
      kegelTotalSum B (pairsIJ.map fun p ↦ (t p.1 p.2, y p.2))
        (by intro q hq; rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2)
        hsum_ij_y := by
    rw [kegelTotalSum_filter_pos B (pairsIJ.map fun p ↦ (t p.1 p.2, x p.1)),
      kegelTotalSum_filter_pos B (pairsIJ.map fun p ↦ (t p.1 p.2, y p.2))]
    let posPairs := pairsIJ.filter fun p ↦ decide (t p.1 p.2 ≠ 0)
    have hf1 : (pairsIJ.map fun p ↦ (t p.1 p.2, x p.1)).filter (fun q ↦ decide (q.1 ≠ 0)) =
        posPairs.map fun p ↦ (t p.1 p.2, x p.1) := by
      simp [posPairs, List.filter_map]; rfl
    have hf2 : (pairsIJ.map fun p ↦ (t p.1 p.2, y p.2)).filter (fun q ↦ decide (q.1 ≠ 0)) =
        posPairs.map fun p ↦ (t p.1 p.2, y p.2) := by
      simp [posPairs, List.filter_map]; rfl
    have hpos_sum_x : ((posPairs.map fun p ↦ (t p.1 p.2, x p.1)).map Prod.fst).sum ≤ 1 := by
      rw [← hf1]
      exact (list_filter_fst_sum_le _ fun q hq ↦ by
        rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2).trans hsum_ij
    have hpos_sum_y : ((posPairs.map fun p ↦ (t p.1 p.2, y p.2)).map Prod.fst).sum ≤ 1 := by
      rw [← hf2]
      exact (list_filter_fst_sum_le _ fun q hq ↦ by
        rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2).trans hsum_ij_y
    rw [kegelTotalSum_congr B hf1 _ _
        (by intro q hq; rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2) hpos_sum_x,
      kegelTotalSum_congr B hf2 _ _
        (by intro q hq; rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2) hpos_sum_y]
    refine kegelTotalSum_mono_pts B posPairs.length
      (posPairs.map fun p ↦ (t p.1 p.2, x p.1)) (posPairs.map fun p ↦ (t p.1 p.2, y p.2))
      (by simp) (by simp) (by simp [List.map_map, Function.comp_def]) ?_ _ hpos_sum_x _ hpos_sum_y
    intro k hk₁ hk₂
    simp only [List.length_map] at hk₁ hk₂
    simp only [List.getElem_map]
    have hmem : posPairs[k] ∈ posPairs := List.getElem_mem hk₁
    have hne : t posPairs[k].1 posPairs[k].2 ≠ 0 := by
      have h := (List.mem_filter.mp hmem).2
      simpa using h
    exact hsupp posPairs[k].1 posPairs[k].2 hne
  -- Step 3: permute `pairsIJ` to `pairsJI` and collapse inner `i`-sums.
  have hsum_ji : ((pairsJI.map fun p ↦ (t p.1 p.2, y p.2)).map Prod.fst).sum ≤ 1 := by
    have heq : ((pairsJI.map fun p ↦ (t p.1 p.2, y p.2)).map Prod.fst).sum =
        ((pairsIJ.map fun p ↦ (t p.1 p.2, y p.2)).map Prod.fst).sum :=
      ((hpairs_perm.symm.map _).map Prod.fst).sum_eq
    rw [heq]; exact hsum_ij_y
  have hstep3 : kegelTotalSum B (pairsIJ.map fun p ↦ (t p.1 p.2, y p.2))
        (by intro q hq; rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2) hsum_ij_y =
      kegelTotalSum B ((Finset.univ : Finset κ).toList.map fun j ↦ (∑ i : ι, t i j, y j))
        (by
          intro q hq; rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
          exact Finset.sum_nonneg fun i _ ↦ ht0 i j)
        (by
          have heq : (((Finset.univ : Finset κ).toList.map
              fun j ↦ (∑ i : ι, t i j, y j)).map Prod.fst).sum = ∑ j : κ, ∑ i : ι, t i j := by
            rw [List.map_map]; exact list_map_sum_toList' Finset.univ (fun j ↦ ∑ i : ι, t i j)
          rw [heq]
          exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans hs1) := by
    rw [kegelTotalSum_perm B (hpairs_perm.map _) _ hsum_ij_y
      (fun q hq ↦ by rcases List.mem_map.mp hq with ⟨p, _, rfl⟩; exact ht0 p.1 p.2) hsum_ji]
    have he2 := kegelTotalSum_expand_rows B (Finset.univ : Finset κ).toList (fun j i ↦ t i j) y []
      (fun j i ↦ ht0 i j) (by simp)
      (by
        simp only [List.map_nil, List.sum_nil, add_zero]
        rw [list_map_sum_toList' (Finset.univ : Finset κ) (fun j ↦ ∑ i : ι, t i j)]
        exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans hs1)
    simp only [List.append_nil] at he2
    rw [he2]
    exact kegelTotalSum_congr B
      (by simp [pairsJI, List.map_flatMap, List.map_map, Function.comp_def]) _ _ _ _
  -- Step 4: monotonicity in weights `∑ i, t i j ≤ s j`.
  have hstep4 : kegelTotalSum B ((Finset.univ : Finset κ).toList.map fun j ↦ (∑ i : ι, t i j, y j))
        (by
          intro q hq; rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
          exact Finset.sum_nonneg fun i _ ↦ ht0 i j)
        (by
          have heq : (((Finset.univ : Finset κ).toList.map
              fun j ↦ (∑ i : ι, t i j, y j)).map Prod.fst).sum = ∑ j : κ, ∑ i : ι, t i j := by
            rw [List.map_map]; exact list_map_sum_toList' Finset.univ (fun j ↦ ∑ i : ι, t i j)
          rw [heq]
          exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans hs1) ≤
      kegelFinSum B Finset.univ s y (fun j _ ↦ hs j) hs1 := by
    rw [kegelFinSum_eq_list B Finset.univ Finset.univ.toList (List.Perm.refl _)]
    exact kegelTotalSum_mono_weights B (Finset.univ : Finset κ).toList
      (fun j ↦ ∑ i : ι, t i j) s y (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ht0 i j)
      (fun j _ ↦ hcol j) (by rw [list_map_sum_toList']; exact hs1)
  exact (hstep1.trans_le hstep2).trans (hstep3.trans_le hstep4)

/-- `kegelFinSum` in `subprobValuationAlgebra L` coincides with `subprobSimpleVal`. -/
theorem kegelFinSum_subprobValuation {L : Type u} [PartialOrder L] [IsDcpo L] {ι : Type*}
    (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (x : ι → L) :
    kegelFinSum (subprobValuationAlgebra L) s r (fun i ↦ subprobDirac (x i)) hr hsum =
      subprobSimpleVal s r hr hsum x := by
  have hlist : ∀ (n : ℕ) (l : List (ℝ × SubprobValuation L)), l.length = n →
      (hnn : ∀ p ∈ l, 0 ≤ p.1) → (hs : (l.map Prod.fst).sum ≤ 1) →
      ∀ U : ScottOpen L,
        (kegelTotalSum (subprobValuationAlgebra L) l hnn hs).1 U =
          (l.map fun p ↦ ENNReal.ofReal p.1 * p.2.1 U).sum := by
    intro n
    induction n with
    | zero =>
      intro l hlen hnn hs U
      cases l with
      | nil => rw [kegelTotalSum_nil]; simp [tZero_subprobValuation]
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro l hlen hnn hs U
      cases l with
      | nil => simp at hlen
      | cons p xs =>
        rcases p with ⟨a, μ⟩
        have ha0 : 0 ≤ a := hnn (a, μ) List.mem_cons_self
        have hxs : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
        have hs' : a + (xs.map Prod.fst).sum ≤ 1 := by simpa using hs
        by_cases ha1 : a = 1
        · subst ha1
          have hxs0 : (xs.map Prod.fst).sum = 0 :=
            le_antisymm (by linarith) (list_fst_sum_nonneg hxs)
          have hzero : (xs.map fun q ↦ ENNReal.ofReal q.1 * q.2.1 U).sum = 0 := by
            clear hs' hs hlen hnn ih
            induction xs with
            | nil => simp
            | cons q ys ihy =>
              have hq0 : 0 ≤ q.1 := hxs q List.mem_cons_self
              have hys : ∀ z ∈ ys, 0 ≤ z.1 := fun z hz ↦ hxs z (List.mem_cons_of_mem _ hz)
              have hsum0 : q.1 + (ys.map Prod.fst).sum = 0 := by simpa using hxs0
              have hq_eq : q.1 = 0 := by linarith [list_fst_sum_nonneg hys]
              have hys_eq : (ys.map Prod.fst).sum = 0 := by linarith
              simp [hq_eq, ihy hys hys_eq]
          rw [kegelTotalSum_cons_one (subprobValuationAlgebra L) μ xs hxs hs']
          simp [hzero]
        · have ha_lt : a < 1 := lt_of_le_of_ne (by linarith [list_fst_sum_nonneg hxs]) ha1
          have h1a : 0 < 1 - a := by linarith
          rw [kegelTotalSum_cons_lt_one (subprobValuationAlgebra L) a μ xs ha0 ha_lt hxs hs']
          rw [tBary_subprobValuation, subprobBary_apply,
            ih (scaleKegelList (1 / (1 - a)) xs)
              (by rw [scaleKegelList_length]; simp only [List.length_cons] at hlen; omega) _ _ U]
          simp only [List.map_cons, List.sum_cons]
          congr 1
          have hmul_sum : ENNReal.ofReal (1 - a) *
              ((scaleKegelList (1 / (1 - a)) xs).map fun q ↦ ENNReal.ofReal q.1 * q.2.1 U).sum =
              (xs.map fun q ↦ ENNReal.ofReal q.1 * q.2.1 U).sum := by
            clear ih hs' hs hlen hnn
            induction xs with
            | nil => simp
            | cons q ys ihy =>
              have hq0 : 0 ≤ q.1 := hxs q List.mem_cons_self
              have hys : ∀ z ∈ ys, 0 ≤ z.1 := fun z hz ↦ hxs z (List.mem_cons_of_mem _ hz)
              simp only [scaleKegelList_cons, List.map_cons, List.sum_cons, mul_add]
              congr 1
              · rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt h1a)]
                have hm : (1 - a) * (1 / (1 - a) * q.1) = q.1 := by field_simp [ne_of_gt h1a]
                rw [hm]
              · exact ihy hys
          exact hmul_sum
  apply Subtype.ext; apply DFunLike.ext; intro U
  classical
  rw [kegelFinSum_eq_list (subprobValuationAlgebra L) s s.toList (List.Perm.refl _),
    hlist _ _ rfl _ _ U, subprobSimpleVal_apply]
  have heq : ((s.toList.map fun i ↦ (r i, subprobDirac (x i))).map
      fun p ↦ ENNReal.ofReal p.1 * p.2.1 U).sum =
      (s.toList.map fun i ↦ if x i ∈ U then ENNReal.ofReal (r i) else 0).sum := by
    rw [List.map_map]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, subprobDirac_apply]
    by_cases h : x i ∈ U <;> simp [h]
  rw [heq]
  exact list_map_sum_toList' s (fun i ↦ if x i ∈ U then ENNReal.ofReal (r i) else 0)

/-- Fixed-weight Scott continuity: for fixed `r : Fin n → ℝ` and directed families `D i` with LUB
`y i`, the image `{ kegelFinSum B Finset.univ r y' | ∀ i, y' i ∈ D i }` has LUB
`kegelFinSum B Finset.univ r y`. -/
theorem kegelFinSum_isLUB_fixed_weights (B : DcpoAlgebra kegelTheory M) {n : ℕ}
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (hr1 : ∑ i : Fin n, r i ≤ 1)
    (D : Fin n → Set M) (hDne : ∀ i, (D i).Nonempty) (hDdir : ∀ i, DirectedOn (· ≤ ·) (D i))
    (y : Fin n → M) (hDlub : ∀ i, IsLUB (D i) (y i)) :
    IsLUB { q : M | ∃ y' : Fin n → M, (∀ i, y' i ∈ D i) ∧
        q = kegelFinSum B Finset.univ r y' (fun i _ ↦ hr i) hr1 }
      (kegelFinSum B Finset.univ r y (fun i _ ↦ hr i) hr1) := by
  -- Prove by induction on `n` using `List.finRange n`.
  suffices hgen : ∀ (n : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (hr1 : ∑ i : Fin n, r i ≤ 1)
      (D : Fin n → Set M) (_ : ∀ i, (D i).Nonempty) (_ : ∀ i, DirectedOn (· ≤ ·) (D i))
      (y : Fin n → M) (_ : ∀ i, IsLUB (D i) (y i)),
      IsLUB { q : M | ∃ y' : Fin n → M, (∀ i, y' i ∈ D i) ∧
          q = kegelTotalSum B ((List.finRange n).map fun i ↦ (r i, y' i))
            (by intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hr i)
            (by
              have heq : (((List.finRange n).map fun i ↦ (r i, y' i)).map Prod.fst).sum =
                  ∑ i : Fin n, r i := by
                rw [List.map_map]; exact Fin.sum_univ_def r |>.symm
              rw [heq]; exact hr1) }
        (kegelTotalSum B ((List.finRange n).map fun i ↦ (r i, y i))
          (by intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hr i)
          (by
            have heq : (((List.finRange n).map fun i ↦ (r i, y i)).map Prod.fst).sum =
                ∑ i : Fin n, r i := by
              rw [List.map_map]; exact Fin.sum_univ_def r |>.symm
            rw [heq]; exact hr1)) by
    have hperm : (List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange n) (Finset.nodup_toList _)).mpr fun i ↦ by
        simp
    have hfin := hgen n r hr hr1 D hDne hDdir y hDlub
    convert hfin using 1
    · ext q; constructor <;> rintro ⟨y', hy', rfl⟩
      · exact ⟨y', hy', kegelFinSum_eq_list B Finset.univ (List.finRange n) hperm r y'
          (fun i _ ↦ hr i) hr1⟩
      · exact ⟨y', hy', (kegelFinSum_eq_list B Finset.univ (List.finRange n) hperm r y'
          (fun i _ ↦ hr i) hr1).symm⟩
    · exact kegelFinSum_eq_list B Finset.univ (List.finRange n) hperm r y (fun i _ ↦ hr i) hr1
  intro m
  induction m with
  | zero =>
    intro r hr hr1 D _ _ y _
    refine ⟨by rintro _ ⟨y', _, rfl⟩; exact le_rfl, fun b hb ↦ hb ⟨y, fun i ↦ i.elim0, rfl⟩⟩
  | succ k ih =>
    intro r hr hr1 D hDne hDdir y hDlub
    have hsum_succ : r 0 + ∑ i : Fin k, r i.succ ≤ 1 := by
      simpa [Fin.sum_univ_succ] using hr1
    have hfin_eq : ∀ (z : Fin (k + 1) → M),
        (List.finRange (k + 1)).map (fun i ↦ (r i, z i)) =
          (r 0, z 0) :: (List.finRange k).map (fun i ↦ (r i.succ, z i.succ)) := fun z ↦ by
      simp [List.finRange_succ, List.map_map]
    have htail_sum : ∀ (z : Fin (k + 1) → M),
        (((List.finRange k).map fun i ↦ (r i.succ, z i.succ)).map Prod.fst).sum =
          ∑ i : Fin k, r i.succ := fun z ↦ by
      rw [List.map_map]; exact (Fin.sum_univ_def (fun i : Fin k ↦ r i.succ)).symm
    by_cases hr0 : r 0 = 1
    · have heval : ∀ (z : Fin (k + 1) → M) (hnn : ∀ p ∈ (List.finRange (k + 1)).map
            fun i ↦ (r i, z i), 0 ≤ p.1)
          (hsum : (((List.finRange (k + 1)).map fun i ↦ (r i, z i)).map Prod.fst).sum ≤ 1),
          kegelTotalSum B ((List.finRange (k + 1)).map fun i ↦ (r i, z i)) hnn hsum = z 0 :=
        fun z hnn hsum ↦ by
        rw [kegelTotalSum_congr B (show (List.finRange (k + 1)).map (fun i ↦ (r i, z i)) =
            (1, z 0) :: (List.finRange k).map (fun i ↦ (r i.succ, z i.succ)) by
              rw [hfin_eq z, hr0]) hnn hsum
          (by
            intro p hp; rcases List.mem_cons.mp hp with rfl | h
            · exact zero_le_one
            · rcases List.mem_map.mp h with ⟨i, _, rfl⟩; exact hr i.succ)
          (by simp only [List.map_cons, List.sum_cons, htail_sum z]; linarith)]
        exact kegelTotalSum_cons_one B (z 0) _
          (by intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hr i.succ)
          (by rw [htail_sum z]; linarith)
      refine ⟨by rintro _ ⟨y', hy', rfl⟩; rw [heval y', heval y]; exact (hDlub 0).1 (hy' 0),
        fun b hb ↦ ?_⟩
      rw [heval y]
      refine (hDlub 0).2 fun x hx ↦ ?_
      let y' : Fin (k + 1) → M := Fin.cons x fun i ↦ (hDne i.succ).some
      have hy' : ∀ i, y' i ∈ D i := Fin.cases hx fun i ↦ (hDne i.succ).some_mem
      have hxb := hb ⟨y', hy', rfl⟩
      rwa [heval y'] at hxb
    · have hnn_tail : 0 ≤ ∑ i : Fin k, r i.succ := Finset.sum_nonneg fun i _ ↦ hr i.succ
      have hr0_lt : r 0 < 1 := lt_of_le_of_ne (by linarith) hr0
      have h1r : 0 < 1 - r 0 := by linarith
      let r' : Fin k → ℝ := fun i ↦ 1 / (1 - r 0) * r i.succ
      have hr'_nn : ∀ i, 0 ≤ r' i := fun i ↦
        mul_nonneg (div_nonneg zero_le_one (le_of_lt h1r)) (hr i.succ)
      have hr'_sum : ∑ i : Fin k, r' i ≤ 1 := by
        simp only [r']
        rw [← Finset.mul_sum, one_div_mul_eq_div]
        exact (div_le_one h1r).mpr (by linarith)
      have heval : ∀ (z : Fin (k + 1) → M) (hnn : ∀ p ∈ (List.finRange (k + 1)).map
            fun i ↦ (r i, z i), 0 ≤ p.1)
          (hsum : (((List.finRange (k + 1)).map fun i ↦ (r i, z i)).map Prod.fst).sum ≤ 1),
          kegelTotalSum B ((List.finRange (k + 1)).map fun i ↦ (r i, z i)) hnn hsum =
            tBary B ⟨r 0, hr 0, le_of_lt hr0_lt⟩ (z 0)
              (kegelTotalSum B ((List.finRange k).map fun i ↦ (r' i, z i.succ))
                (by intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hr'_nn i)
                (by
                  have heq : (((List.finRange k).map fun i ↦ (r' i, z i.succ)).map Prod.fst).sum =
                      ∑ i : Fin k, r' i := by
                    rw [List.map_map]; exact (Fin.sum_univ_def r').symm
                  rw [heq]; exact hr'_sum)) := fun z hnn hsum ↦ by
        rw [kegelTotalSum_congr B (hfin_eq z) hnn hsum
          (by
            intro p hp; rcases List.mem_cons.mp hp with rfl | h
            · exact hr 0
            · rcases List.mem_map.mp h with ⟨i, _, rfl⟩; exact hr i.succ)
          (by simp only [List.map_cons, List.sum_cons, htail_sum z]; exact hsum_succ)]
        rw [kegelTotalSum_cons_lt_one B (r 0) (z 0) _ (hr 0) hr0_lt
          (by intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hr i.succ)
          (by rw [htail_sum z]; exact hsum_succ)]
        congr 1
        exact kegelTotalSum_congr B (by rw [scaleKegelList_map_pair]) _ _ _ _
      have hih := ih r' hr'_nn hr'_sum (fun i ↦ D i.succ) (fun i ↦ hDne i.succ)
        (fun i ↦ hDdir i.succ) (fun i ↦ y i.succ) (fun i ↦ hDlub i.succ)
      let T : Set M := { q | ∃ y' : Fin k → M, (∀ i, y' i ∈ D i.succ) ∧
        q = kegelTotalSum B ((List.finRange k).map fun i ↦ (r' i, y' i))
          (by intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hr'_nn i)
          (by
            have heq : (((List.finRange k).map fun i ↦ (r' i, y' i)).map Prod.fst).sum =
                ∑ i : Fin k, r' i := by
              rw [List.map_map]; exact (Fin.sum_univ_def r').symm
            rw [heq]; exact hr'_sum) }
      have hTne : T.Nonempty := ⟨_, fun i ↦ (hDne i.succ).some, fun i ↦ (hDne i.succ).some_mem, rfl⟩
      have hTdir : DirectedOn (· ≤ ·) T := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        have hex : ∀ i : Fin k, ∃ c ∈ D i.succ, a i ≤ c ∧ b i ≤ c :=
          fun i ↦ hDdir i.succ (a i) (ha i) (b i) (hb i)
        let c : Fin k → M := fun i ↦ (hex i).choose
        refine ⟨_, ⟨c, fun i ↦ (hex i).choose_spec.1, rfl⟩, ?_, ?_⟩
        · refine kegelTotalSum_mono_pts B k _ _ (by simp) (by simp)
            (by simp [List.map_map, Function.comp_def]) ?_ _ _ _ _
          intro j hj₁ hj₂
          simp only [List.length_map, List.length_finRange] at hj₁ hj₂
          simp only [List.getElem_map, List.getElem_finRange]
          exact (hex ⟨j, hj₁⟩).choose_spec.2.1
        · refine kegelTotalSum_mono_pts B k _ _ (by simp) (by simp)
            (by simp [List.map_map, Function.comp_def]) ?_ _ _ _ _
          intro j hj₁ hj₂
          simp only [List.length_map, List.length_finRange] at hj₁ hj₂
          simp only [List.getElem_map, List.getElem_finRange]
          exact (hex ⟨j, hj₁⟩).choose_spec.2.2
      have hprod_lub : IsLUB (D 0 ×ˢ T) (y 0, kegelTotalSum B ((List.finRange k).map
          fun i ↦ (r' i, y i.succ))
          (by intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hr'_nn i)
          (by
            rw [list_map_fst_mk]
            exact (Fin.sum_univ_def r').symm.trans_le hr'_sum)) := by
        refine ⟨by rintro ⟨a, b⟩ ⟨ha, hb⟩; exact ⟨(hDlub 0).1 ha, hih.1 hb⟩,
          fun ⟨u, v⟩ huv ↦
            ⟨(hDlub 0).2 fun a ha ↦ (huv (a := (a, hTne.some)) ⟨ha, hTne.some_mem⟩).1,
             hih.2 fun b hb ↦ (huv (a := ((hDne 0).some, b)) ⟨(hDne 0).some_mem, hb⟩).2⟩⟩
      have hprod_dir : DirectedOn (· ≤ ·) (D 0 ×ˢ T) := by
        rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩
        obtain ⟨a₃, ha₃, ha13, ha23⟩ := hDdir 0 a₁ ha₁ a₂ ha₂
        obtain ⟨b₃, hb₃, hb13, hb23⟩ := hTdir b₁ hb₁ b₂ hb₂
        exact ⟨(a₃, b₃), ⟨ha₃, hb₃⟩, ⟨ha13, hb13⟩, ⟨ha23, hb23⟩⟩
      have hsc := tBary_scottContinuous B ⟨r 0, hr 0, le_of_lt hr0_lt⟩
        ((hDne 0).prod hTne) hprod_dir hprod_lub
      rw [heval y]
      convert hsc using 1
      ext q; constructor
      · rintro ⟨y', hy', rfl⟩
        rw [heval y']
        exact ⟨(y' 0, _), ⟨hy' 0, ⟨fun i ↦ y' i.succ, fun i ↦ hy' i.succ, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨a, _⟩, ⟨ha, ⟨y', hy', rfl⟩⟩, rfl⟩
        refine ⟨Fin.cons a y', Fin.cases ha hy', ?_⟩
        rw [heval (Fin.cons a y')]
        rfl

end TotalKegelExtra

/-! ### 2. Linear Sums in Consistent Kegelspitzen (`LinearSumInConK`, `ConLinExRemark`) -/

section ConsistentKegelLinearSums

variable {K : Type u} [PartialOrder K] [IsDcpo K]

/-- Definition `LinearSumInConK` (`main.tex:736-748`): existence relation for finite linear sums
`∑ r_i x_i = v` in a consistent kegelspitze `A`. -/
inductive HasKegelLinearSum (A : ConsistentKegelspitze K) : List (ℝ × K) → K → Prop where
  /-- Clause (i): direct Jones evaluation via `EvalRel` on a permutation of `l`. -/
  | of_eval {l : List (ℝ × K)} {idx : List (ℝ × ℕ)} {ρ : ℕ → K}
      (hnn : ∀ p ∈ idx, 0 ≤ p.1) (hsum : (idx.map Prod.fst).sum ≤ 1)
      (hperm : l.Perm (idx.map fun p ↦ (p.1, ρ p.2))) {v : K}
      (heval : EvalRel kegelOrderBoundSystem A.op0 A.op1 ρ (kegelTotalSumTerm idx hnn hsum) v) :
      HasKegelLinearSum A l v
  /-- Clause (ii): binary barycentric split `v₁ +_r v₂` when `v₁, v₂` have an upper bound `y`. -/
  | of_bary {l l₁ l₂ : List (ℝ × K)} (r : unitInterval)
      (hperm : l.Perm (scaleKegelList r.1 l₁ ++ scaleKegelList (1 - r.1) l₂))
      {v₁ v₂ : K} (h₁ : HasKegelLinearSum A l₁ v₁) (h₂ : HasKegelLinearSum A l₂ v₂)
      (hb : ∃ y : K, v₁ ≤ y ∧ v₂ ≤ y) :
      HasKegelLinearSum A l (kBary A r v₁ v₂ hb)
  /-- Clause (iii): scalar factoring `r ⋆ v`. -/
  | of_smul {l l' : List (ℝ × K)} (r : unitInterval) (hperm : l.Perm (scaleKegelList r.1 l'))
      {v : K} (h : HasKegelLinearSum A l' v) :
      HasKegelLinearSum A l (kSMul A r v)
  /-- Clause (iv): nested linear sums flattened via bijection. -/
  | of_nest {l : List (ℝ × K)}
      {outer : List (ℝ × List (ℝ × K))} {vals : List (ℝ × K)}
      (hlen : outer.length = vals.length)
      (hwt : outer.map Prod.fst = vals.map Prod.fst)
      (hinner : ∀ (k : ℕ) (h₁ : k < outer.length) (h₂ : k < vals.length),
        HasKegelLinearSum A outer[k].2 vals[k].2)
      (hperm : l.Perm (outer.flatMap fun p ↦ scaleKegelList p.1 p.2))
      {v : K} (houter : HasKegelLinearSum A vals v) :
      HasKegelLinearSum A l v

private theorem list_attach_map_fst {α : Type*} (l : List (ℝ × α)) :
    l.attach.map (fun p ↦ p.1.1) = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons p xs ih => simp [List.attach_cons, List.map_map, Function.comp_def, ih]

/-- Consistent linear sum `∑ r_i x_i` of a list `l` whose elements have an upper bound in `K`. -/
noncomputable def kConsistentSum (A : ConsistentKegelspitze K) (l : List (ℝ × K))
    (hnn : ∀ p ∈ l, 0 ≤ p.1) (hsum : (l.map Prod.fst).sum ≤ 1)
    (hb : ∃ u : K, ∀ p ∈ l, p.2 ≤ u) : K :=
  let u := hb.choose
  let hu := hb.choose_spec
  let l' : List (ℝ × Set.Iic u) := l.attach.map fun p ↦ (p.1.1, ⟨p.1.2, hu p.1 p.2⟩)
  have hfst : l'.map Prod.fst = l.map Prod.fst := by
    simp only [l', List.map_map, Function.comp_def]; exact list_attach_map_fst l
  (kegelTotalSum (principalIdealKegelspitze A u) l'
    (by
      intro q hq; rcases List.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩; exact hnn p hp)
    (by rw [hfst]; exact hsum)).1

/-- Helper: `kegelTotalSum` in `principalIdealKegelspitze A u` evaluates the canonical syntactic
term via `EvalRel` in `A`, and is therefore independent of the upper bound `u`. -/
theorem kConsistentSum_eq_principalIdeal (A : ConsistentKegelspitze K) (l : List (ℝ × K))
    (hnn : ∀ p ∈ l, 0 ≤ p.1) (hsum : (l.map Prod.fst).sum ≤ 1)
    (hb : ∃ u : K, ∀ p ∈ l, p.2 ≤ u) (u : K) (hu : ∀ p ∈ l, p.2 ≤ u) :
    let l' : List (ℝ × Set.Iic u) := l.attach.map fun p ↦ (p.1.1, ⟨p.1.2, hu p.1 p.2⟩)
    have hfst : l'.map Prod.fst = l.map Prod.fst := by
      simp only [l', List.map_map, Function.comp_def]; exact list_attach_map_fst l
    kConsistentSum A l hnn hsum hb =
      (kegelTotalSum (principalIdealKegelspitze A u) l'
        (by intro q hq; rcases List.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩; exact hnn p hp)
        (by rw [hfst]; exact hsum)).1 := by
  intro l' hfst
  -- Build one shared syntactic list `idx` and two assignments `ρ₁, ρ₂` with identical projections.
  let idx : List (ℝ × ℕ) := (List.finRange l.length).map fun i ↦ (l[i.1].1, i.1)
  have hidx_fst : idx.map Prod.fst = l.map Prod.fst := by
    refine List.ext_getElem (by simp [idx]) fun i h₁ h₂ ↦ ?_
    simp [idx]
  have hidx_nn : ∀ p ∈ idx, 0 ≤ p.1 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact hnn l[i.1] (List.getElem_mem i.2)
  have hidx_sum : (idx.map Prod.fst).sum ≤ 1 := by rw [hidx_fst]; exact hsum
  have heval_for : ∀ (w : K) (hw : ∀ p ∈ l, p.2 ≤ w),
      let lw : List (ℝ × Set.Iic w) := l.attach.map fun p ↦ (p.1.1, ⟨p.1.2, hw p.1 p.2⟩)
      have hwfst : lw.map Prod.fst = l.map Prod.fst := by
        simp only [lw, List.map_map, Function.comp_def]; exact list_attach_map_fst l
      let ρw : ℕ → Set.Iic w := fun k ↦
        if hk : k < l.length then ⟨l[k].2, hw l[k] (List.getElem_mem hk)⟩
        else ⟨kZero A, kZero_le A w⟩
      EvalRel kegelOrderBoundSystem A.op0 A.op1
        (fun k ↦ if hk : k < l.length then l[k].2 else kZero A)
        (kegelTotalSumTerm idx hidx_nn hidx_sum)
        (kegelTotalSum (principalIdealKegelspitze A w) lw
          (by intro q hq; rcases List.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩; exact hnn p hp)
          (by rw [hwfst]; exact hsum)).1 := by
    intro w hw lw hwfst ρw
    have hρw : Subtype.val ∘ ρw = fun k ↦ if hk : k < l.length then l[k].2 else kZero A := by
      funext k; dsimp only [Function.comp_apply, ρw]; split_ifs <;> rfl
    have hlw_eq : lw = idx.map fun p ↦ (p.1, ρw p.2) := by
      refine List.ext_getElem (by simp [lw, idx]) fun i h₁ h₂ ↦ ?_
      simp only [lw, idx, List.length_map, List.length_attach, List.length_finRange] at h₁ h₂
      simp [lw, idx, ρw, h₁]
    have htot := kegelTotalSum_eq_evalTotal (principalIdealKegelspitze A w) ρw idx hidx_nn hidx_sum
    have hcongr : kegelTotalSum (principalIdealKegelspitze A w) lw
        (by intro q hq; rcases List.mem_map.mp hq with ⟨⟨p, hp⟩, _, rfl⟩; exact hnn p hp)
        (by rw [hwfst]; exact hsum) =
        evalTotal (principalIdealKegelspitze A w).op0 (principalIdealKegelspitze A w).op1 ρw
          (kegelTotalSumTerm idx hidx_nn hidx_sum) :=
      (kegelTotalSum_congr _ hlw_eq _ _ _ _).trans htot
    rw [hcongr, ← hρw]
    exact principalIdealKegelspitze_evalRel A w ρw (kegelTotalSumTerm idx hidx_nn hidx_sum)
  exact EvalRel.unique (heval_for hb.choose hb.choose_spec) (heval_for u hu)

/-- Proposition `ConLinExRemark` (`main.tex:809-822`): in any consistent kegelspitze `A`, if a
finite family `{x_i}` has an upper bound `u` and `∑ r_i ≤ 1`, then the linear sum `∑ r_i x_i`
exists (witnessed by `kConsistentSum`). -/
theorem kConsistentSum_hasKegelLinearSum (A : ConsistentKegelspitze K) (l : List (ℝ × K))
    (hnn : ∀ p ∈ l, 0 ≤ p.1) (hsum : (l.map Prod.fst).sum ≤ 1)
    (hb : ∃ u : K, ∀ p ∈ l, p.2 ≤ u) :
    HasKegelLinearSum A l (kConsistentSum A l hnn hsum hb) := by
  obtain ⟨u, hu⟩ := hb
  let idx : List (ℝ × ℕ) := (List.finRange l.length).map fun i ↦ (l[i.1].1, i.1)
  have hidx_fst : idx.map Prod.fst = l.map Prod.fst := by
    refine List.ext_getElem (by simp [idx]) fun i h₁ h₂ ↦ ?_
    simp [idx]
  have hidx_nn : ∀ p ∈ idx, 0 ≤ p.1 := by
    intro p hp; rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact hnn l[i.1] (List.getElem_mem i.2)
  have hidx_sum : (idx.map Prod.fst).sum ≤ 1 := by rw [hidx_fst]; exact hsum
  let ρ : ℕ → Set.Iic u := fun k ↦
    if hk : k < l.length then ⟨l[k].2, hu l[k] (List.getElem_mem hk)⟩
    else ⟨kZero A, kZero_le A u⟩
  have hl_eq : l = idx.map fun p ↦ (p.1, (Subtype.val ∘ ρ) p.2) := by
    refine List.ext_getElem (by simp [idx]) fun i h₁ h₂ ↦ ?_
    simp only [idx, List.length_map, List.length_finRange] at h₂
    simp [idx, ρ, h₁]
  have heq := kConsistentSum_eq_principalIdeal A l hnn hsum ⟨u, hu⟩ u hu
  let l' : List (ℝ × Set.Iic u) := l.attach.map fun p ↦ (p.1.1, ⟨p.1.2, hu p.1 p.2⟩)
  have hl'_eq : l' = idx.map fun p ↦ (p.1, ρ p.2) := by
    refine List.ext_getElem (by simp [l', idx]) fun i h₁ h₂ ↦ ?_
    simp only [l', idx, List.length_map, List.length_attach, List.length_finRange] at h₁ h₂
    simp [l', idx, ρ, h₁]
  have hval : kConsistentSum A l hnn hsum ⟨u, hu⟩ =
      (evalTotal (principalIdealKegelspitze A u).op0 (principalIdealKegelspitze A u).op1 ρ
        (kegelTotalSumTerm idx hidx_nn hidx_sum)).1 := by
    rw [heq]
    exact congrArg Subtype.val ((kegelTotalSum_congr _ hl'_eq _ _ _ _).trans
      (kegelTotalSum_eq_evalTotal (principalIdealKegelspitze A u) ρ idx hidx_nn hidx_sum))
  rw [hval]
  exact HasKegelLinearSum.of_eval hidx_nn hidx_sum (hl_eq ▸ List.Perm.refl l)
    (principalIdealKegelspitze_evalRel A u ρ (kegelTotalSumTerm idx hidx_nn hidx_sum))

/-- Finset-indexed consistent linear sum `∑_{i ∈ s} r_i x_i` in a consistent kegelspitze `A`. -/
noncomputable def kConsistentFinSum {ι : Type*} (A : ConsistentKegelspitze K) (s : Finset ι)
    (r : ι → ℝ) (x : ι → K) (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1)
    (hb : ∃ u : K, ∀ i ∈ s, x i ≤ u) : K :=
  kConsistentSum A (s.toList.map fun i ↦ (r i, x i))
    (by
      intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
      exact hr i (Finset.mem_toList.mp hi))
    (by rw [List.map_map, list_map_sum_toList']; exact hsum)
    (by
      rcases hb with ⟨u, hu⟩
      exact ⟨u, fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩; exact hu i (Finset.mem_toList.mp hi)⟩)

/-- Evaluating `kConsistentFinSum` inside `principalIdealKegelspitze A u`. -/
theorem kConsistentFinSum_eq_principalIdeal {ι : Type*} (A : ConsistentKegelspitze K)
    (s : Finset ι) [DecidablePred (· ∈ s)] (r : ι → ℝ) (x : ι → K)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1)
    (u : K) (hu : ∀ i ∈ s, x i ≤ u) :
    kConsistentFinSum A s r x hr hsum ⟨u, hu⟩ =
      (kegelFinSum (principalIdealKegelspitze A u) s r
        (fun i ↦ if hi : i ∈ s then ⟨x i, hu i hi⟩ else ⟨kZero A, kZero_le A u⟩) hr hsum).1 := by
  unfold kConsistentFinSum
  have hu' : ∀ p ∈ s.toList.map fun i ↦ (r i, x i), p.2 ≤ u := by
    intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩; exact hu i (Finset.mem_toList.mp hi)
  rw [kConsistentSum_eq_principalIdeal A _ _ _ _ u hu']
  apply congrArg Subtype.val
  rw [kegelFinSum_eq_list (principalIdealKegelspitze A u) s s.toList (List.Perm.refl _)]
  refine kegelTotalSum_congr (principalIdealKegelspitze A u) ?_ _ _ _ _
  refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
  simp only [List.length_map, List.length_attach] at h₁ h₂
  simp only [List.getElem_map, List.getElem_attach]
  have hmem : s.toList[k] ∈ s := Finset.mem_toList.mp (List.getElem_mem h₂)
  simp [hmem]

/-- `kConsistentFinSum` is bounded above by any upper bound `u` of its summands. -/
theorem kConsistentFinSum_le_bound {ι : Type*} (A : ConsistentKegelspitze K) (s : Finset ι)
    (r : ι → ℝ) (x : ι → K) (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1)
    (u : K) (hu : ∀ i ∈ s, x i ≤ u) :
    kConsistentFinSum A s r x hr hsum ⟨u, hu⟩ ≤ u := by
  classical
  rw [kConsistentFinSum_eq_principalIdeal A s r x hr hsum u hu]
  exact (kegelFinSum (principalIdealKegelspitze A u) s r
    (fun i ↦ if hi : i ∈ s then ⟨x i, hu i hi⟩ else ⟨kZero A, kZero_le A u⟩) hr hsum).2

/-- `kConsistentFinSum` of a single Dirac weight `1` at `a` equals `x a`. -/
theorem kConsistentFinSum_singleton_one {ι : Type*} (A : ConsistentKegelspitze K) (a : ι)
    (x : ι → K) :
    kConsistentFinSum A {a} (fun _ ↦ 1) x (by simp) (by simp) ⟨x a, by simp⟩ = x a := by
  classical
  rw [kConsistentFinSum_eq_principalIdeal A {a} (fun _ ↦ 1) x (by simp) (by simp) (x a) (by simp)]
  rw [kegelFinSum_eq_list (principalIdealKegelspitze A (x a)) {a} ({a} : Finset ι).toList
    (List.Perm.refl _)]
  have hsing := kegelTotalSum_singleton (principalIdealKegelspitze A (x a)) 1 ⟨x a, le_rfl⟩
  rw [tSMul_one] at hsing
  exact congrArg Subtype.val ((kegelTotalSum_congr (principalIdealKegelspitze A (x a))
    (by simp) _ _ (by simp) (by simp)).trans hsing)

/-- Scalar multiplication commutes with `kConsistentFinSum` (`main.tex:872`). -/
theorem kConsistentFinSum_smul {ι : Type*} (A : ConsistentKegelspitze K) (t : unitInterval)
    (s : Finset ι) (r : ι → ℝ) (x : ι → K) (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1)
    (hb : ∃ u : K, ∀ i ∈ s, x i ≤ u) :
    kSMul A t (kConsistentFinSum A s r x hr hsum hb) =
      kConsistentFinSum A s (fun i ↦ t.1 * r i) x (fun i hi ↦ mul_nonneg t.2.1 (hr i hi))
        (by
          rw [← Finset.mul_sum]
          nlinarith [t.2.1, t.2.2, Finset.sum_nonneg hr, hsum]) hb := by
  classical
  obtain ⟨u, hu⟩ := hb
  rw [kConsistentFinSum_eq_principalIdeal A s r x hr hsum u hu,
    kConsistentFinSum_eq_principalIdeal A s (fun i ↦ t.1 * r i) x _ _ u hu]
  rw [← tSMul_principalIdeal A u t]
  apply congrArg Subtype.val
  rw [kegelFinSum_eq_list (principalIdealKegelspitze A u) s s.toList (List.Perm.refl _),
    kegelFinSum_eq_list (principalIdealKegelspitze A u) s s.toList (List.Perm.refl _)]
  rw [kegelTotalSum_smul]
  refine kegelTotalSum_congr (principalIdealKegelspitze A u) ?_ _ _ _ _
  rw [scaleKegelList_map_pair]

/-- Consistent barycentric combination of two `kConsistentFinSum`s with a common upper bound
(`main.tex:867`). -/
theorem kConsistentFinSum_bary {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ConsistentKegelspitze K) (t : unitInterval)
    (r₁ : ι → ℝ) (x₁ : ι → K) (hr₁ : ∀ i, 0 ≤ r₁ i) (hsum₁ : ∑ i : ι, r₁ i ≤ 1)
    (r₂ : κ → ℝ) (x₂ : κ → K) (hr₂ : ∀ j, 0 ≤ r₂ j) (hsum₂ : ∑ j : κ, r₂ j ≤ 1)
    (u : K) (hu₁ : ∀ i, x₁ i ≤ u) (hu₂ : ∀ j, x₂ j ≤ u) :
    let v₁ := kConsistentFinSum A Finset.univ r₁ x₁ (fun i _ ↦ hr₁ i) hsum₁ ⟨u, fun i _ ↦ hu₁ i⟩
    let v₂ := kConsistentFinSum A Finset.univ r₂ x₂ (fun j _ ↦ hr₂ j) hsum₂ ⟨u, fun j _ ↦ hu₂ j⟩
    kBary A t v₁ v₂ ⟨u, kConsistentFinSum_le_bound A _ _ _ _ _ u (fun i _ ↦ hu₁ i),
      kConsistentFinSum_le_bound A _ _ _ _ _ u (fun j _ ↦ hu₂ j)⟩ =
      kConsistentFinSum A (Finset.univ : Finset (ι ⊕ κ))
        (Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j)) (Sum.elim x₁ x₂)
        (fun a _ ↦ by cases a with
          | inl i => exact mul_nonneg t.2.1 (hr₁ i)
          | inr j => exact mul_nonneg (sub_nonneg.mpr t.2.2) (hr₂ j))
        (by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
          nlinarith [t.2.1, t.2.2, hsum₁, hsum₂])
        ⟨u, fun a _ ↦ by cases a with | inl i => exact hu₁ i | inr j => exact hu₂ j⟩ := by
  intro v₁ v₂
  classical
  let w₁ : Set.Iic u := kegelFinSum (principalIdealKegelspitze A u) Finset.univ r₁
    (fun i ↦ ⟨x₁ i, hu₁ i⟩) (fun i _ ↦ hr₁ i) hsum₁
  let w₂ : Set.Iic u := kegelFinSum (principalIdealKegelspitze A u) Finset.univ r₂
    (fun j ↦ ⟨x₂ j, hu₂ j⟩) (fun j _ ↦ hr₂ j) hsum₂
  have hv₁ : v₁ = w₁.1 := by
    dsimp only [v₁, w₁]
    rw [kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u (fun i _ ↦ hu₁ i)]
    congr 1
    rw [kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _),
      kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _)]
    exact kegelTotalSum_congr _ (List.map_congr_left fun i _ ↦ by simp) _ _ _ _
  have hv₂ : v₂ = w₂.1 := by
    dsimp only [v₂, w₂]
    rw [kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u (fun j _ ↦ hu₂ j)]
    congr 1
    rw [kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _),
      kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _)]
    exact kegelTotalSum_congr _ (List.map_congr_left fun j _ ↦ by simp) _ _ _ _
  rw [kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u
    (fun a _ ↦ by cases a with | inl i => exact hu₁ i | inr j => exact hu₂ j)]
  rw [kBary_congr A rfl hv₁ hv₂ _ ⟨u, w₁.2, w₂.2⟩, ← tBary_principalIdeal A u t]
  apply congrArg Subtype.val
  let lSum : List (ι ⊕ κ) :=
    ((Finset.univ : Finset ι).toList.map Sum.inl) ++ ((Finset.univ : Finset κ).toList.map Sum.inr)
  have hperm : lSum.Perm (Finset.univ : Finset (ι ⊕ κ)).toList := by
    have hnd : lSum.Nodup := by
      refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
        (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
      intro a ha b hb heq
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
      exact Sum.inl_ne_inr heq
    exact (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun a ↦ by
      cases a <;> simp [lSum]
  dsimp only [w₁, w₂]
  rw [kegelFinSum_eq_list (principalIdealKegelspitze A u) Finset.univ lSum hperm,
    kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _),
    kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _),
    kegelTotalSum_bary]
  refine kegelTotalSum_congr (principalIdealKegelspitze A u) ?_ _ _ _ _
  simp only [lSum, List.map_append, scaleKegelList_map_pair, List.map_map]
  congr 1 <;> (refine List.map_congr_left fun i _ ↦ by simp)

/-- Splitting-Lemma monotonicity in any consistent kegelspitze (`main.tex:858`). -/
theorem kConsistentFinSum_le_of_splitting (A : ConsistentKegelspitze K) {ι κ : Type*}
    [Fintype ι] [Fintype κ] {r : ι → ℝ} {s : κ → ℝ} {x : ι → K} {y : κ → K}
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∑ i : ι, r i ≤ 1)
    (hs : ∀ j, 0 ≤ s j) (hs1 : ∑ j : κ, s j ≤ 1)
    (u : K) (hx : ∀ i, x i ≤ u) (hy : ∀ j, y j ≤ u)
    {t : ι → κ → ℝ} (ht0 : ∀ i j, 0 ≤ t i j)
    (hrow : ∀ i, ∑ j : κ, t i j = r i) (hcol : ∀ j, ∑ i : ι, t i j ≤ s j)
    (hsupp : ∀ i j, t i j ≠ 0 → x i ≤ y j) :
    kConsistentFinSum A Finset.univ r x (fun i _ ↦ hr i) hr1 ⟨u, fun i _ ↦ hx i⟩ ≤
      kConsistentFinSum A Finset.univ s y (fun j _ ↦ hs j) hs1 ⟨u, fun j _ ↦ hy j⟩ := by
  classical
  rw [kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u (fun i _ ↦ hx i),
    kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u (fun j _ ↦ hy j)]
  exact kegelFinSum_le_of_splitting (principalIdealKegelspitze A u) hr hr1 hs hs1 ht0 hrow hcol
    (fun i j hne ↦ by simp [hsupp i j hne])

/-- Every homomorphism `g : ObdaHom A B` between consistent kegelspitzen preserves
`kConsistentFinSum` (`main.tex:918`). -/
theorem ObdaHom.map_kConsistentFinSum {K₁ K₂ : Type u} [PartialOrder K₁] [IsDcpo K₁]
    [PartialOrder K₂] [IsDcpo K₂] {A : ConsistentKegelspitze K₁} {B : ConsistentKegelspitze K₂}
    (g : ObdaHom A B) {ι : Type*} (s : Finset ι) (r : ι → ℝ) (x : ι → K₁)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (hb : ∃ u : K₁, ∀ i ∈ s, x i ≤ u) :
    g (kConsistentFinSum A s r x hr hsum hb) =
      kConsistentFinSum B s r (g ∘ x) hr hsum
        (by rcases hb with ⟨u, hu⟩; exact ⟨g u, fun i hi ↦ g.scottContinuous.monotone (hu i hi)⟩) :=
  by
  classical
  obtain ⟨u, hu⟩ := hb
  have hgu : ∀ i ∈ s, g (x i) ≤ g u := fun i hi ↦ g.scottContinuous.monotone (hu i hi)
  rw [kConsistentFinSum_eq_principalIdeal A s r x hr hsum u hu,
    kConsistentFinSum_eq_principalIdeal B s r (g ∘ x) hr hsum (g u) hgu]
  -- `g` maps `Set.Iic u` into `Set.Iic (g u)` and preserves `kegelTotalSum`.
  have hmap : ∀ (n : ℕ) (l : List (ℝ × Set.Iic u)), l.length = n →
      (hnn : ∀ p ∈ l, 0 ≤ p.1) → (hs : (l.map Prod.fst).sum ≤ 1) →
      g (kegelTotalSum (principalIdealKegelspitze A u) l hnn hs).1 =
        (kegelTotalSum (principalIdealKegelspitze B (g u))
          (l.map fun p ↦ (p.1, ⟨g p.2.1, g.scottContinuous.monotone p.2.2⟩))
          (by intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hnn p hp)
          (by rw [list_map_fst_mk l Prod.fst _]; exact hs)).1 := by
    intro n
    induction n with
    | zero =>
      intro l hlen hnn hs
      cases l with
      | nil =>
        have hrhs : kegelTotalSum (principalIdealKegelspitze B (g u))
            (([] : List (ℝ × Set.Iic u)).map
              fun p ↦ (p.1, (⟨g p.2.1, g.scottContinuous.monotone p.2.2⟩ : Set.Iic (g u))))
            (by intro q hq; simp at hq) (by simp) =
            tZero (principalIdealKegelspitze B (g u)) :=
          (kegelTotalSum_congr _ List.map_nil _ _ (by simp) (by simp)).trans (kegelTotalSum_nil _)
        rw [kegelTotalSum_nil, hrhs, tZero_principalIdeal, tZero_principalIdeal]
        have h0 := g.map_op0 .zero Fin.elim0 trivial
        have heq : (g.toFun ∘ Fin.elim0) = Fin.elim0 := funext fun k ↦ k.elim0
        change g.toFun (A.op0 .zero Fin.elim0 trivial) = B.op0 .zero Fin.elim0 trivial
        exact h0.trans (by congr 1)
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro l hlen hnn hs
      cases l with
      | nil => simp at hlen
      | cons p xs =>
        rcases p with ⟨a, z⟩
        have ha0 : 0 ≤ a := hnn (a, z) List.mem_cons_self
        have hxs : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
        have hs' : a + (xs.map Prod.fst).sum ≤ 1 := by simpa using hs
        have hxs_fst : (xs.map fun q ↦ (q.1, (⟨g q.2.1, g.scottContinuous.monotone q.2.2⟩ :
            Set.Iic (g u)))).map Prod.fst = xs.map Prod.fst :=
          list_map_fst_mk xs Prod.fst _
        by_cases ha1 : a = 1
        · subst ha1
          rw [kegelTotalSum_cons_one (principalIdealKegelspitze A u) z xs hxs hs']
          simp only [List.map_cons]
          rw [kegelTotalSum_cons_one (principalIdealKegelspitze B (g u)) _ _
            (by intro q hq; rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩; exact hxs w hw)
            (by rw [hxs_fst]; exact hs')]
        · have ha_lt : a < 1 := lt_of_le_of_ne (by linarith [list_fst_sum_nonneg hxs]) ha1
          have h1a : 0 < 1 - a := by linarith
          have hsc_sum : ((scaleKegelList (1 / (1 - a)) xs).map Prod.fst).sum ≤ 1 := by
            rw [scaleKegelList_sum, one_div_mul_eq_div]
            exact (div_le_one h1a).mpr (by linarith)
          rw [kegelTotalSum_cons_lt_one (principalIdealKegelspitze A u) a z xs ha0 ha_lt hxs hs',
            tBary_principalIdeal]
          let tailA : Set.Iic u := kegelTotalSum (principalIdealKegelspitze A u)
            (scaleKegelList (1 / (1 - a)) xs)
            (by
              intro q hq; rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
              exact mul_nonneg (div_nonneg zero_le_one (le_of_lt h1a)) (hxs w hw))
            hsc_sum
          have hmap_bary : g (kBary A ⟨a, ha0, le_of_lt ha_lt⟩ z.1 tailA.1
                ⟨u, z.2, tailA.2⟩) =
              kBary B ⟨a, ha0, le_of_lt ha_lt⟩ (g z.1) (g tailA.1)
                ⟨g u, g.scottContinuous.monotone z.2, g.scottContinuous.monotone tailA.2⟩ := by
            have h0 := g.map_op0 (.bary ⟨a, ha0, le_of_lt ha_lt⟩)
              (fun j : Fin 2 ↦ if j.1 = 0 then z.1 else tailA.1)
              ⟨u, z.2, tailA.2⟩
            have hcomp : g.toFun ∘ (fun j : Fin 2 ↦ if j.1 = 0 then z.1 else tailA.1) =
                fun j : Fin 2 ↦ if j.1 = 0 then g z.1 else g tailA.1 := by
              ext j; fin_cases j <;> rfl
            change g.toFun (A.op0 (.bary ⟨a, ha0, le_of_lt ha_lt⟩) _ _) =
              B.op0 (.bary ⟨a, ha0, le_of_lt ha_lt⟩) _ _
            exact h0.trans (by congr 1)
          change g (kBary A ⟨a, ha0, le_of_lt ha_lt⟩ z.1 tailA.1 ⟨u, z.2, tailA.2⟩) = _
          rw [hmap_bary]
          have htail_eq := ih (scaleKegelList (1 / (1 - a)) xs)
            (by rw [scaleKegelList_length]; simp only [List.length_cons] at hlen; omega)
            (by
              intro q hq; rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
              exact mul_nonneg (div_nonneg zero_le_one (le_of_lt h1a)) (hxs w hw))
            hsc_sum
          simp only [List.map_cons]
          rw [kegelTotalSum_cons_lt_one (principalIdealKegelspitze B (g u)) a _ _ ha0 ha_lt
            (by intro q hq; rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩; exact hxs w hw)
            (by rw [hxs_fst]; exact hs'), tBary_principalIdeal]
          refine kBary_congr B rfl rfl ?_ _ _
          rw [show g tailA.1 = _ from htail_eq]
          apply congrArg Subtype.val
          exact kegelTotalSum_congr _
            (scaleKegelList_map_snd (1 / (1 - a)) xs
              (fun z : Set.Iic u ↦ (⟨g z.1, g.scottContinuous.monotone z.2⟩ : Set.Iic (g u)))).symm
            _ _ _ _
  rw [kegelFinSum_eq_list (principalIdealKegelspitze A u) s s.toList (List.Perm.refl _),
    kegelFinSum_eq_list (principalIdealKegelspitze B (g u)) s s.toList (List.Perm.refl _),
    hmap _ _ rfl _ _]
  apply congrArg Subtype.val
  refine kegelTotalSum_congr (principalIdealKegelspitze B (g u)) ?_ _ _ _ _
  refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
  simp only [List.length_map] at h₁ h₂
  simp only [List.getElem_map]
  have hmem : s.toList[k] ∈ s := Finset.mem_toList.mp (List.getElem_mem h₂)
  simp [hmem]

/-- Directed approximation continuity (`main.tex:909-911`): for positive weights `r : Fin n → ℝ`
with `∑ r i ≤ 1`, elements `y : Fin n → K` bounded by `u`, and directed families `D i` with LUB
`y i`, the set of consistent sums `{ ∑ r'_i y'_i | 0 < r'_i < r_i, y'_i ∈ D_i }` has LUB
`∑ r_i y_i`. -/
theorem isLUB_kConsistentFinSum_approx (A : ConsistentKegelspitze K) {n : ℕ}
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hr1 : ∑ i : Fin n, r i ≤ 1)
    (D : Fin n → Set K) (hDne : ∀ i, (D i).Nonempty) (hDdir : ∀ i, DirectedOn (· ≤ ·) (D i))
    (y : Fin n → K) (hDlub : ∀ i, IsLUB (D i) (y i)) (u : K) (hu : ∀ i, y i ≤ u) :
    IsLUB { q : K | ∃ (r' : Fin n → ℝ) (y' : Fin n → K)
        (hr' : ∀ i, 0 < r' i ∧ r' i < r i) (hy' : ∀ i, y' i ∈ D i),
        q = kConsistentFinSum A Finset.univ r' y' (fun i _ ↦ le_of_lt (hr' i).1)
          ((Finset.sum_le_sum fun i _ ↦ le_of_lt (hr' i).2).trans hr1)
          ⟨u, fun i _ ↦ ((hDlub i).1 (hy' i)).trans (hu i)⟩ }
      (kConsistentFinSum A Finset.univ r y (fun i _ ↦ le_of_lt (hr i)) hr1 ⟨u, fun i _ ↦ hu i⟩) :=
  by
  classical
  refine ⟨?_, ?_⟩
  · rintro _ ⟨r', y', hr', hy', rfl⟩
    rw [kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u
        (fun i _ ↦ ((hDlub i).1 (hy' i)).trans (hu i)),
      kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u (fun i _ ↦ hu i)]
    refine kegelFinSum_le_of_splitting (principalIdealKegelspitze A u)
      (fun i ↦ le_of_lt (hr' i).1) ((Finset.sum_le_sum fun i _ ↦ le_of_lt (hr' i).2).trans hr1)
      (fun i ↦ le_of_lt (hr i)) hr1
      (t := fun i j ↦ if i = j then r' i else 0)
      (fun i j ↦ by
        split_ifs
        · exact le_of_lt (hr' i).1
        · exact le_rfl)
      (fun i ↦ by simp)
      (fun j ↦ by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact le_of_lt (hr' j).2)
      (fun i j hne ↦ by
        have hij : i = j := by by_contra h; exact hne (by simp [h])
        subst hij; simp [(hDlub i).1 (hy' i)])
  · intro b hb
    -- Cofinal diagonal trick: take `r' i = c * r i` for `0 < c < 1`!
    have hfor_c : ∀ c : unitInterval, 0 < c.1 → c.1 < 1 →
        kSMul A c (kConsistentFinSum A Finset.univ r y (fun i _ ↦ le_of_lt (hr i)) hr1
          ⟨u, fun i _ ↦ hu i⟩) ≤ b := by
      intro c hc0 hc1
      rw [kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u (fun i _ ↦ hu i)]
      -- Lift each `D i` to `Set.Iic u`.
      let D' : Fin n → Set (Set.Iic u) := fun i ↦ { z | z.1 ∈ D i }
      have hD'ne : ∀ i, (D' i).Nonempty := fun i ↦
        let ⟨x, hx⟩ := hDne i; ⟨⟨x, ((hDlub i).1 hx).trans (hu i)⟩, hx⟩
      have hD'dir : ∀ i, DirectedOn (· ≤ ·) (D' i) := fun i a ha b' hb' ↦
        let ⟨w, hw, haw, hbw⟩ := hDdir i a.1 ha b'.1 hb'
        ⟨⟨w, ((hDlub i).1 hw).trans (hu i)⟩, hw, haw, hbw⟩
      have hD'lub : ∀ i, IsLUB (D' i) ⟨y i, hu i⟩ := fun i ↦
        ⟨fun a ha ↦ (hDlub i).1 ha, fun w hw ↦ (hDlub i).2 fun x hx ↦
          hw (a := ⟨x, ((hDlub i).1 hx).trans (hu i)⟩) hx⟩
      have hfixed := kegelFinSum_isLUB_fixed_weights (principalIdealKegelspitze A u) r
        (fun i ↦ le_of_lt (hr i)) hr1 D' hD'ne hD'dir (fun i ↦ ⟨y i, hu i⟩) hD'lub
      have hval := scottContinuous_subtype_val_of_dirSupClosed (dirSupClosed_Iic u)
      let S : Set (Set.Iic u) := { q | ∃ y' : Fin n → Set.Iic u, (∀ i, y' i ∈ D' i) ∧
        q = kegelFinSum (principalIdealKegelspitze A u) Finset.univ r y'
          (fun i _ ↦ le_of_lt (hr i)) hr1 }
      have hSne : S.Nonempty := ⟨_, fun i ↦ (hD'ne i).some, fun i ↦ (hD'ne i).some_mem, rfl⟩
      have hSdir : DirectedOn (· ≤ ·) S := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b', hb', rfl⟩
        have hex : ∀ i, ∃ w ∈ D' i, a i ≤ w ∧ b' i ≤ w := fun i ↦
          hD'dir i (a i) (ha i) (b' i) (hb' i)
        let w : Fin n → Set.Iic u := fun i ↦ (hex i).choose
        refine ⟨_, ⟨w, fun i ↦ (hex i).choose_spec.1, rfl⟩, ?_, ?_⟩
        · exact kegelFinSum_le_of_splitting (principalIdealKegelspitze A u)
            (fun i ↦ le_of_lt (hr i)) hr1 (fun i ↦ le_of_lt (hr i)) hr1
            (t := fun i j ↦ if i = j then r i else 0)
            (fun i j ↦ by
              split_ifs
              · exact le_of_lt (hr i)
              · exact le_rfl)
            (fun i ↦ by simp) (fun j ↦ by simp)
            (fun i j hne ↦ by
              have hij : i = j := by by_contra h; exact hne (by simp [h])
              subst hij; exact (hex i).choose_spec.2.1)
        · exact kegelFinSum_le_of_splitting (principalIdealKegelspitze A u)
            (fun i ↦ le_of_lt (hr i)) hr1 (fun i ↦ le_of_lt (hr i)) hr1
            (t := fun i j ↦ if i = j then r i else 0)
            (fun i j ↦ by
              split_ifs
              · exact le_of_lt (hr i)
              · exact le_rfl)
            (fun i ↦ by simp) (fun j ↦ by simp)
            (fun i j hne ↦ by
              have hij : i = j := by by_contra h; exact hne (by simp [h])
              subst hij; exact (hex i).choose_spec.2.2)
      have hSlubK : IsLUB (Subtype.val '' S)
          (kegelFinSum (principalIdealKegelspitze A u) Finset.univ r
            (fun i ↦ ⟨y i, hu i⟩) (fun i _ ↦ le_of_lt (hr i)) hr1).1 :=
        hval hSne hSdir hfixed
      have hsc := kSMul_dSup A c (hSne.image Subtype.val)
        (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h)) hSlubK
      refine le_trans (le_of_eq (congrArg (kSMul A c) ?_)) (hsc.2 ?_)
      · congr 1
        rw [kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _),
          kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _)]
        exact kegelTotalSum_congr _ (List.map_congr_left fun i _ ↦ by simp) _ _ _ _
      · rintro _ ⟨_, ⟨_, ⟨y', hy', rfl⟩, rfl⟩, rfl⟩
        have hmem := hb ⟨fun i ↦ c.1 * r i, fun i ↦ (y' i).1,
          fun i ↦ ⟨mul_pos hc0 (hr i), mul_lt_of_lt_one_left (hr i) hc1⟩, hy', rfl⟩
        have hsm := kConsistentFinSum_smul A c Finset.univ r (fun i ↦ (y' i).1)
          (fun i _ ↦ le_of_lt (hr i)) hr1 ⟨u, fun i _ ↦ (y' i).2⟩
        rw [kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ u (fun i _ ↦ (y' i).2)] at hsm
        refine le_trans (le_of_eq ?_) hmem
        rw [← hsm]
        congr 1
        rw [kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _),
          kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _)]
        exact congrArg Subtype.val (kegelTotalSum_congr _
          (List.map_congr_left fun i _ ↦ by simp) _ _ _ _)
    -- Now take directed supremum as `c ↑ 1` in `unitInterval`!
    let C : Set unitInterval := { c | 0 < c.1 ∧ c.1 < 1 }
    have hCne : C.Nonempty := ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hCdir : DirectedOn (· ≤ ·) C := by
      rintro c₁ ⟨h1a, h1b⟩ c₂ ⟨h2a, h2b⟩
      refine ⟨⟨max c₁.1 c₂.1, le_trans c₁.2.1 (le_max_left _ _), max_le c₁.2.2 c₂.2.2⟩,
        ⟨lt_of_lt_of_le h1a (le_max_left _ _), max_lt h1b h2b⟩, le_max_left _ _, le_max_right _ _⟩
    have hClub : IsLUB C (1 : unitInterval) := by
      refine ⟨fun c _ ↦ c.2.2, fun w hw ↦ ?_⟩
      change (1 : ℝ) ≤ w.1
      by_contra hlt; push Not at hlt
      let mid : unitInterval := ⟨(w.1 + 1) / 2, by linarith [w.2.1], by linarith⟩
      have hmid : mid ∈ C := ⟨by dsimp [mid]; linarith [w.2.1], by dsimp [mid]; linarith⟩
      have hle : mid.1 ≤ w.1 := hw hmid
      dsimp [mid] at hle; linarith
    set v := kConsistentFinSum A Finset.univ r y (fun i _ ↦ le_of_lt (hr i)) hr1
      ⟨u, fun i _ ↦ hu i⟩
    have hpair_lub : IsLUB ((fun c : unitInterval ↦ (c, v)) '' C) (1, v) :=
      ⟨by rintro _ ⟨c, hc, rfl⟩; exact ⟨hClub.1 hc, le_rfl⟩,
       fun ⟨w, z⟩ hwz ↦ ⟨hClub.2 fun c hc ↦ (hwz ⟨c, hc, rfl⟩).1,
         (hwz ⟨hCne.some, hCne.some_mem, rfl⟩).2⟩⟩
    have hsc := kSMul_scottContinuous A (hCne.image _)
      (directedOn_image.mpr (hCdir.mono fun _ _ h ↦ ⟨h, le_rfl⟩)) hpair_lub
    rw [← kSMul_one A v]
    exact hsc.2 (by rintro _ ⟨_, ⟨c, ⟨hc0, hc1⟩, rfl⟩, rfl⟩; exact hfor_c c hc0 hc1)

end ConsistentKegelLinearSums

end Papers.arxiv_2503_06036

