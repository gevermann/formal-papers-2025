module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.DecisionTrees
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Repaired Theorem `\ref{theo:dijkstra_comparison_lower_bound}` (`main.tex:636-641`)

Proves the forward-edge universal comparison lower bound for both binary (`BinLinearDT`) and 3-way
(`TriLinearDT`) affine linear decision trees:

* `binLinearDT_forward_edge_lower_bound`: for any positive weighting `w` with distinct distances
  and any binary linear decision tree solving SSSP distance ordering on `(G, s)`, there exists a
  positive weighting `w̄` with distinct distances on which the tree performs at least
  `forwardEdgeCount G w s / 3` comparisons.
* `triLinearDT_forward_edge_lower_bound`: the corresponding `forwardEdgeCount G w s / 5` lower
  bound for 3-way (`< / = / >`) affine linear decision trees.
-/

public section

namespace Papers.arxiv_2504_17327

universe u

section AdversaryLowerBound

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Shared constraint predicate for a root-to-leaf adversary path with killed prefix `killed'`. -/
private def PathConstraintOk (F_nonadj : Finset (V × V)) (wBase : V × V → ℝ)
    (killed' : List (V × V)) (q : (V × V → ℝ) × ℝ × Int) : Prop :=
  (q.2.2 = 0 ∧ (∀ e ∈ F_nonadj, q.1 e = 0) ∧
    (∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ F_nonadj), q.1 e * wBase e) = q.2.1) ∨
  (q.2.2 = -1 ∧ (∀ e ∈ F_nonadj, q.1 e = 0) ∧
    (∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ F_nonadj), q.1 e * wBase e) < q.2.1) ∨
  (q.2.2 = 1 ∧ (∀ e ∈ F_nonadj, q.1 e = 0) ∧
    q.2.1 < (∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ F_nonadj), q.1 e * wBase e)) ∨
  (∃ (k : ℕ) (hk : k < killed'.length),
    (∀ (j : ℕ) (hj : j < k), q.1 (killed'[j]'(lt_trans hj hk)) = 0) ∧
    ((q.2.2 = -1 ∧ q.1 (killed'[k]'hk) < 0) ∨ (q.2.2 = 1 ∧ 0 < q.1 (killed'[k]'hk))))

private theorem pathConstraintOk_append {F_nonadj : Finset (V × V)} {wBase : V × V → ℝ}
    {killed suf : List (V × V)} {q : (V × V → ℝ) × ℝ × Int}
    (hq : PathConstraintOk F_nonadj wBase killed q) :
    PathConstraintOk F_nonadj wBase (killed ++ suf) q := by
  classical
  rcases hq with h1 | h2 | h3 | ⟨k, hk, hzero, hsign⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · refine Or.inr (Or.inr (Or.inr ⟨k, by rw [List.length_append]; omega, fun j hj ↦ ?_, ?_⟩))
    · rw [List.getElem_append_left (lt_trans hj hk)]; exact hzero j hj
    · rw [List.getElem_append_left hk]; exact hsign

/-- **Unified rapidly growing weight vector along `order ⊆ F_nonadj`**:
Given any nodup list `order` of edges in `F_nonadj`, any fixed weighting `wFixed` on `e ∉ order`
agreeing with `wBase` on `e ∉ F_nonadj`, and any constraint list `qs` satisfying
`PathConstraintOk F_nonadj wBase order`, there exists `wStar : V → V → ℝ` matching `wFixed` outside
`order`, with `wStar e ≥ M` on `order`, strictly satisfying every constraint in `qs`. -/
private theorem exists_rapid_weights {F_nonadj : Finset (V × V)}
    (order : List (V × V)) (hnd : order.Nodup) (hsub : ∀ e ∈ order, e ∈ F_nonadj)
    (wBase wFixed : V × V → ℝ) (hagree : ∀ e, e ∉ F_nonadj → wFixed e = wBase e) (M : ℝ)
    (qs : List ((V × V → ℝ) × ℝ × Int))
    (hqs : ∀ q ∈ qs, PathConstraintOk F_nonadj wBase order q) :
    ∃ wStar : V → V → ℝ,
      (∀ e, e ∉ order → wStar e.1 e.2 = wFixed e) ∧
      (∀ e ∈ order, M ≤ wStar e.1 e.2) ∧
      (∀ q ∈ qs,
        (q.2.2 = -1 → (∑ e : V × V, q.1 e * wStar e.1 e.2) < q.2.1) ∧
        (q.2.2 = 0 → (∑ e : V × V, q.1 e * wStar e.1 e.2) = q.2.1) ∧
        (q.2.2 = 1 → q.2.1 < (∑ e : V × V, q.1 e * wStar e.1 e.2))) := by
  classical
  let baseSum (c : V × V → ℝ) : ℝ :=
    |∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ order), c e * wFixed e|
  have hbuild : ∀ (d : ℕ), d ≤ order.length →
      ∃ f : ℕ → ℝ,
        (∀ k, order.length - d ≤ k → k < order.length → M ≤ f k) ∧
        (∀ q ∈ qs, ∀ k (hk : k < order.length), order.length - d ≤ k →
          (∀ j (hj : j < k), q.1 (order[j]'(lt_trans hj hk)) = 0) →
          q.1 (order[k]'hk) ≠ 0 →
          |q.2.1| + baseSum q.1 +
            (∑ j ∈ Finset.Ico (k + 1) order.length,
              if hj : j < order.length then |q.1 (order[j]'hj)| * |f j| else 0)
            < |q.1 (order[k]'hk)| * f k) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨fun _ ↦ 0, fun _ h1 h2 ↦ by omega, fun _ _ _ h1 h2 ↦ by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨f, hfM, hfq⟩ := ih (by omega)
      set k₀ := order.length - (d + 1)
      have hk₀ : k₀ < order.length := by omega
      let need (q : (V × V → ℝ) × ℝ × Int) : ℝ :=
        if q.1 (order[k₀]'hk₀) = 0 then 0
        else (|q.2.1| + baseSum q.1 +
          ∑ j ∈ Finset.Ico (k₀ + 1) order.length,
            if hj : j < order.length then |q.1 (order[j]'hj)| * |f j| else 0) /
          |q.1 (order[k₀]'hk₀)| + 1
      let B₀ : ℝ := qs.foldr (fun q acc ↦ max acc (need q)) (max M 1)
      have hB₀_M : M ≤ B₀ := by
        have h1 : ∀ (l : List ((V × V → ℝ) × ℝ × Int)) (init : ℝ),
            init ≤ l.foldr (fun q acc ↦ max acc (need q)) init := by
          intro l init; induction l with
          | nil => exact le_rfl
          | cons _ _ ih' => exact ih'.trans (le_max_left _ _)
        exact (le_max_left M 1).trans (h1 qs (max M 1))
      have hB₀_need : ∀ q ∈ qs, need q ≤ B₀ := by
        have h2 : ∀ (l : List ((V × V → ℝ) × ℝ × Int)) (init : ℝ), ∀ q ∈ l,
            need q ≤ l.foldr (fun q acc ↦ max acc (need q)) init := by
          intro l init; induction l with
          | nil => intro _ h; cases h
          | cons a as ih' =>
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact le_max_right _ _
            · exact (ih' q hq').trans (le_max_left _ _)
        exact h2 qs (max M 1)
      let f' : ℕ → ℝ := Function.update f k₀ B₀
      refine ⟨f', fun k hk1 hk2 ↦ ?_, fun q hq k hk hk1 hzero hnz ↦ ?_⟩
      · by_cases hkk : k = k₀
        · subst k; simp only [f', Function.update_self]; exact hB₀_M
        · simp only [f', Function.update_of_ne hkk]; exact hfM k (by omega) hk2
      · have hsum_eq :
            (∑ j ∈ Finset.Ico (k + 1) order.length,
              if hj : j < order.length then |q.1 (order[j]'hj)| * |f' j| else 0) =
            (∑ j ∈ Finset.Ico (k + 1) order.length,
              if hj : j < order.length then |q.1 (order[j]'hj)| * |f j| else 0) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjk : j ≠ k₀ := by have := (Finset.mem_Ico.mp hj).1; omega
            simp only [f', Function.update_of_ne hjk]
        rw [hsum_eq]
        by_cases hkk : k = k₀
        · subst k; simp only [f', Function.update_self]
          have hpos_c : 0 < |q.1 (order[k₀]'hk₀)| := abs_pos.mpr hnz
          have hnb := hB₀_need q hq
          simp only [need, hnz, ↓reduceIte] at hnb
          have hmul := mul_le_mul_of_nonneg_left hnb hpos_c.le
          have hcancel : |q.1 (order[k₀]'hk₀)| *
              ((|q.2.1| + baseSum q.1 +
                ∑ j ∈ Finset.Ico (k₀ + 1) order.length,
                  if hj : j < order.length then |q.1 (order[j]'hj)| * |f j| else 0) /
                |q.1 (order[k₀]'hk₀)| + 1) =
              |q.2.1| + baseSum q.1 +
                (∑ j ∈ Finset.Ico (k₀ + 1) order.length,
                  if hj : j < order.length then |q.1 (order[j]'hj)| * |f j| else 0) +
                |q.1 (order[k₀]'hk₀)| := by
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hpos_c), mul_one]
          linarith
        · simp only [f', Function.update_of_ne hkk]
          exact hfq q hq k hk (by omega) hzero hnz
  obtain ⟨f, hfM, hfq⟩ := hbuild order.length le_rfl
  simp only [Nat.sub_self] at hfM hfq
  let wStar : V → V → ℝ := fun x y ↦
    if (x, y) ∈ order then f (order.idxOf (x, y)) else wFixed (x, y)
  refine ⟨wStar, fun e he ↦ by simp [wStar, he], fun e he ↦ ?_, fun q hq ↦ ?_⟩
  · have hlt := List.idxOf_lt_length_iff.mpr he
    simp only [wStar, he, ↓reduceIte]; exact hfM _ (Nat.zero_le _) hlt
  · have hsplit : (∑ e : V × V, q.1 e * wStar e.1 e.2) =
        (∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ order), q.1 e * wFixed e) +
        ∑ j ∈ Finset.range order.length,
          if hj : j < order.length then q.1 (order[j]'hj) * f j else 0 := by
      have h1 : (Finset.univ : Finset (V × V)) =
          (Finset.univ.filter fun e ↦ e ∉ order) ∪ order.toFinset := by
        ext e; by_cases h : e ∈ order <;> simp [h]
      have hd1 : Disjoint (Finset.univ.filter fun e ↦ e ∉ order) order.toFinset := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2 (List.mem_toFinset.mp h2)
      conv_lhs => rw [h1, Finset.sum_union hd1]
      have hbase : ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ order), q.1 e * wStar e.1 e.2 =
          ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ order), q.1 e * wFixed e :=
        Finset.sum_congr rfl fun e he ↦ by simp [wStar, (Finset.mem_filter.mp he).2]
      rw [hbase]; congr 1
      refine Finset.sum_bij (fun e _ ↦ order.idxOf e) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_range.mpr (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp he))
      · intro e₁ h₁ e₂ h₂ heq
        have hl₁ := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp h₁)
        have hl₂ := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp h₂)
        rw [← List.getElem_idxOf hl₁, ← List.getElem_idxOf hl₂]; congr 1
      · intro j hj
        have hjl := Finset.mem_range.mp hj
        exact ⟨order[j]'hjl, List.mem_toFinset.mpr (List.getElem_mem hjl),
          List.Nodup.idxOf_getElem hnd j hjl⟩
      · intro e he
        have hm := List.mem_toFinset.mp he
        have hl := List.idxOf_lt_length_iff.mpr hm
        simp only [hl, ↓reduceDIte, List.getElem_idxOf hl, wStar, hm, ↓reduceIte]
    have hzero_case : (∀ e ∈ F_nonadj, q.1 e = 0) →
        (∑ e : V × V, q.1 e * wStar e.1 e.2) =
          ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ F_nonadj), q.1 e * wBase e := by
      intro hzf
      have hzo : ∑ j ∈ Finset.range order.length,
          (if hj : j < order.length then q.1 (order[j]'hj) * f j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjl := Finset.mem_range.mp hj
          simp [hjl, hzf _ (hsub _ (List.getElem_mem hjl))]
      rw [hsplit, hzo, add_zero]
      have hsub_nf : (Finset.univ.filter fun e ↦ e ∉ F_nonadj) ⊆
          Finset.univ.filter fun e ↦ e ∉ order := fun e he ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp he).2 (hsub e h)⟩
      rw [← Finset.sum_subset hsub_nf]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [hagree e (Finset.mem_filter.mp he).2]
      · intro e _ hnot
        have heF : e ∈ F_nonadj := by
          by_contra h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [hzf e heF, zero_mul]
    rcases hqs q hq with ⟨h0, hzf, heq⟩ | ⟨hm1, hzf, hlt⟩ | ⟨hp1, hzf, hgt⟩ |
        ⟨k, hk, hzero, ⟨hm1, hneg⟩ | ⟨hp1, hpos⟩⟩
    · rw [hzero_case hzf]; exact ⟨fun h ↦ by omega, fun _ ↦ heq, fun h ↦ by omega⟩
    · rw [hzero_case hzf]; exact ⟨fun _ ↦ hlt, fun h ↦ by omega, fun h ↦ by omega⟩
    · rw [hzero_case hzf]; exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ hgt⟩
    · have hdom := hfq q hq k hk (Nat.zero_le _) hzero (ne_of_lt hneg)
      have hord_split :
          (∑ j ∈ Finset.range order.length,
            if hj : j < order.length then q.1 (order[j]'hj) * f j else 0) =
          q.1 (order[k]'hk) * f k +
          ∑ j ∈ Finset.Ico (k + 1) order.length,
            if hj : j < order.length then q.1 (order[j]'hj) * f j else 0 := by
        have hpart : Finset.range order.length =
            Finset.range k ∪ ({k} ∪ Finset.Ico (k + 1) order.length) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
          omega
        rw [hpart,
          Finset.sum_union (by
            rw [Finset.disjoint_left]; intro j hj h2; simp at hj h2; omega),
          Finset.sum_union (by
            rw [Finset.disjoint_left]; intro j hj h2; simp at hj h2; omega),
          Finset.sum_eq_zero (fun j hj ↦ by
            have hjk := Finset.mem_range.mp hj; simp [lt_trans hjk hk, hzero j hjk]),
          zero_add, Finset.sum_singleton]
        simp only [hk, ↓reduceDIte]
      have htail_le :
          |∑ j ∈ Finset.Ico (k + 1) order.length,
            if hj : j < order.length then q.1 (order[j]'hj) * f j else 0| ≤
          ∑ j ∈ Finset.Ico (k + 1) order.length,
            if hj : j < order.length then |q.1 (order[j]'hj)| * |f j| else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        split_ifs <;> [rw [abs_mul]; simp]
      have hlt_res : (∑ e : V × V, q.1 e * wStar e.1 e.2) < q.2.1 := by
        rw [hsplit, hord_split]; rw [abs_of_neg hneg] at hdom
        have h2 := (abs_le.mp htail_le).2
        have h3 := neg_le_abs q.2.1
        dsimp only [baseSum] at hdom
        linarith [le_abs_self (∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ order), q.1 e * wFixed e)]
      exact ⟨fun _ ↦ hlt_res, fun h ↦ by omega, fun h ↦ by omega⟩
    · have hdom := hfq q hq k hk (Nat.zero_le _) hzero (ne_of_gt hpos)
      have hord_split :
          (∑ j ∈ Finset.range order.length,
            if hj : j < order.length then q.1 (order[j]'hj) * f j else 0) =
          q.1 (order[k]'hk) * f k +
          ∑ j ∈ Finset.Ico (k + 1) order.length,
            if hj : j < order.length then q.1 (order[j]'hj) * f j else 0 := by
        have hpart : Finset.range order.length =
            Finset.range k ∪ ({k} ∪ Finset.Ico (k + 1) order.length) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
          omega
        rw [hpart,
          Finset.sum_union (by
            rw [Finset.disjoint_left]; intro j hj h2; simp at hj h2; omega),
          Finset.sum_union (by
            rw [Finset.disjoint_left]; intro j hj h2; simp at hj h2; omega),
          Finset.sum_eq_zero (fun j hj ↦ by
            have hjk := Finset.mem_range.mp hj; simp [lt_trans hjk hk, hzero j hjk]),
          zero_add, Finset.sum_singleton]
        simp only [hk, ↓reduceDIte]
      have htail_le :
          |∑ j ∈ Finset.Ico (k + 1) order.length,
            if hj : j < order.length then q.1 (order[j]'hj) * f j else 0| ≤
          ∑ j ∈ Finset.Ico (k + 1) order.length,
            if hj : j < order.length then |q.1 (order[j]'hj)| * |f j| else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        split_ifs <;> [rw [abs_mul]; simp]
      have hgt_res : q.2.1 < (∑ e : V × V, q.1 e * wStar e.1 e.2) := by
        rw [hsplit, hord_split]; rw [abs_of_pos hpos] at hdom
        have h2 := (abs_le.mp htail_le).1
        have h3 := le_abs_self q.2.1
        dsimp only [baseSum] at hdom
        linarith [neg_abs_le (∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ order), q.1 e * wFixed e)]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ hgt_res⟩

/-- **Adversary walk on a binary linear decision tree**: eliminates at most 1 edge from `F_nonadj`
per query, extends `killed` by a suffix (`killed' = killed ++ suf`), and produces a constraint list
`qs` such that any weighting `wStar` satisfying `qs` reaches leaf `L_leaf` in `d` queries. -/
private theorem binLinearDT_adversary_walk {s : V} (F_nonadj : Finset (V × V))
    (wBase : V × V → ℝ) (T : BinLinearDT V s) :
    ∀ (killed : List (V × V)), killed.Nodup → (∀ e ∈ killed, e ∈ F_nonadj) →
    ∃ (suf : List (V × V)) (L_leaf : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
      (d : ℕ) (qs : List ((V × V → ℝ) × ℝ × Int)),
      let killed' := killed ++ suf
      killed'.Nodup ∧ (∀ e ∈ killed', e ∈ F_nonadj) ∧
      suf.length ≤ d ∧
      (∀ q ∈ qs, PathConstraintOk F_nonadj wBase killed' q) ∧
      (∀ wStar : V → V → ℝ,
        (∀ q ∈ qs,
          (q.2.2 = -1 → (∑ e : V × V, q.1 e * wStar e.1 e.2) < q.2.1) ∧
          (q.2.2 = 0 → (∑ e : V × V, q.1 e * wStar e.1 e.2) = q.2.1) ∧
          (q.2.2 = 1 → q.2.1 < (∑ e : V × V, q.1 e * wStar e.1 e.2))) →
        T.eval wStar = L_leaf ∧ T.queryCount wStar = d) := by
  classical
  induction T with
  | leaf L =>
    intro killed hnd hsub
    exact ⟨[], L, 0, [], by simpa using hnd, by simpa using hsub, le_rfl,
      (fun _ h ↦ by cases h),
      fun _ _ ↦ ⟨BinLinearDT.eval_leaf L _, BinLinearDT.queryCount_leaf L _⟩⟩
  | branch c t l r ihl ihr =>
    intro killed hnd hsub
    by_cases hk_ex : ∃ k, ∃ (hk : k < killed.length), c (killed[k]'hk) ≠ 0
    · let S_idx := (Finset.range killed.length).filter fun k ↦
        if hk : k < killed.length then c (killed[k]'hk) ≠ 0 else False
      have hSne : S_idx.Nonempty := by
        obtain ⟨k, hk, hnz⟩ := hk_ex
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simp [hk, hnz]⟩⟩
      let k := S_idx.min' hSne
      have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S_idx hSne)
      have hk : k < killed.length := Finset.mem_range.mp hk_mem.1
      have hnz : c (killed[k]'hk) ≠ 0 := by
        have h2 := hk_mem.2
        change (if hk' : k < killed.length then c (killed[k]'hk') ≠ 0 else False) at h2
        simpa only [hk, ↓reduceDIte] using h2
      have hzero : ∀ j (hj : j < k), c (killed[j]'(lt_trans hj hk)) = 0 := fun j hj ↦ by
        by_contra hne
        have hj_in : j ∈ S_idx := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_trans hj hk), by simp [lt_trans hj hk, hne]⟩
        exact not_le_of_gt hj (Finset.min'_le S_idx j hj_in)
      rcases lt_or_gt_of_ne hnz with hneg | hpos
      · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihl killed hnd hsub
        refine ⟨suf, L_leaf, d + 1, (c, t, -1) :: qs, hnd', hsub', by omega, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact pathConstraintOk_append
              (Or.inr (Or.inr (Or.inr ⟨k, hk, hzero, Or.inl ⟨rfl, hneg⟩⟩)))
          · exact hqs' q hq'
        · intro wStar hwStar
          have hlt : (∑ e : V × V, c e * wStar e.1 e.2) < t :=
            (hwStar (c, t, -1) (List.mem_cons_self ..)).1 rfl
          obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
          simp only [BinLinearDT.eval_branch, BinLinearDT.queryCount_branch, hlt, ↓reduceIte]
          exact ⟨he, by omega⟩
      · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihr killed hnd hsub
        refine ⟨suf, L_leaf, d + 1, (c, t, 1) :: qs, hnd', hsub', by omega, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact pathConstraintOk_append
              (Or.inr (Or.inr (Or.inr ⟨k, hk, hzero, Or.inr ⟨rfl, hpos⟩⟩)))
          · exact hqs' q hq'
        · intro wStar hwStar
          have hgt : t < (∑ e : V × V, c e * wStar e.1 e.2) :=
            (hwStar (c, t, 1) (List.mem_cons_self ..)).2.2 rfl
          have hnl : ¬ (∑ e : V × V, c e * wStar e.1 e.2) < t := not_lt_of_gt hgt
          obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
          simp only [BinLinearDT.eval_branch, BinLinearDT.queryCount_branch, hnl, ↓reduceIte]
          exact ⟨he, by omega⟩
    · have hzero_killed : ∀ j (hj : j < killed.length), c (killed[j]'hj) = 0 := fun j hj ↦ by
        by_contra hnz; exact hk_ex ⟨j, hj, hnz⟩
      by_cases hex : ∃ e ∈ F_nonadj, e ∉ killed ∧ c e ≠ 0
      · obtain ⟨e₀, he₀F, he₀_not, hnz⟩ := hex
        let killed₁ := killed ++ [e₀]
        have hnd₁ : killed₁.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton e₀,
          fun a ha b hb hab ↦ by
            simp only [List.mem_singleton] at hb
            exact he₀_not (by rw [← hb, ← hab]; exact ha)⟩
        have hsub₁ : ∀ e ∈ killed₁, e ∈ F_nonadj := fun e he ↦ by
          rcases List.mem_append.mp he with h1 | h2
          · exact hsub e h1
          · simp only [List.mem_singleton] at h2; exact h2 ▸ he₀F
        have hk₁ : killed.length < killed₁.length := by simp [killed₁]
        have hget₁ : killed₁[killed.length]'hk₁ = e₀ := by simp [killed₁]
        have hzero₁ : ∀ j (hj : j < killed.length), c (killed₁[j]'(lt_trans hj hk₁)) = 0 :=
          fun j hj ↦ by simp only [killed₁, List.getElem_append_left hj]; exact hzero_killed j hj
        rcases lt_or_gt_of_ne hnz with hneg | hpos
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihl killed₁ hnd₁ hsub₁
          have hassoc : killed ++ (e₀ :: suf) = killed₁ ++ suf := by simp [killed₁]
          refine ⟨e₀ :: suf, L_leaf, d + 1, (c, t, -1) :: qs,
            hassoc.symm ▸ hnd', by simpa [hassoc] using hsub', by simp; omega, ?_, ?_⟩
          · intro q hq
            rw [hassoc]
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact pathConstraintOk_append
                (Or.inr (Or.inr (Or.inr ⟨killed.length, hk₁, hzero₁, Or.inl ⟨rfl, hget₁ ▸ hneg⟩⟩)))
            · exact hqs' q hq'
          · intro wStar hwStar
            have hlt : (∑ e : V × V, c e * wStar e.1 e.2) < t :=
              (hwStar (c, t, -1) (List.mem_cons_self ..)).1 rfl
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [BinLinearDT.eval_branch, BinLinearDT.queryCount_branch, hlt, ↓reduceIte]
            exact ⟨he, by omega⟩
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihr killed₁ hnd₁ hsub₁
          have hassoc : killed ++ (e₀ :: suf) = killed₁ ++ suf := by simp [killed₁]
          refine ⟨e₀ :: suf, L_leaf, d + 1, (c, t, 1) :: qs,
            hassoc.symm ▸ hnd', by simpa [hassoc] using hsub', by simp; omega, ?_, ?_⟩
          · intro q hq
            rw [hassoc]
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact pathConstraintOk_append
                (Or.inr (Or.inr (Or.inr ⟨killed.length, hk₁, hzero₁, Or.inr ⟨rfl, hget₁ ▸ hpos⟩⟩)))
            · exact hqs' q hq'
          · intro wStar hwStar
            have hgt : t < (∑ e : V × V, c e * wStar e.1 e.2) :=
              (hwStar (c, t, 1) (List.mem_cons_self ..)).2.2 rfl
            have hnl : ¬ (∑ e : V × V, c e * wStar e.1 e.2) < t := not_lt_of_gt hgt
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [BinLinearDT.eval_branch, BinLinearDT.queryCount_branch, hnl, ↓reduceIte]
            exact ⟨he, by omega⟩
      · have hzf : ∀ e ∈ F_nonadj, c e = 0 := fun e heF ↦ by
          by_cases hmem : e ∈ killed
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
            exact hzero_killed j hj
          · by_contra hnz; exact hex ⟨e, heF, hmem, hnz⟩
        set val := ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ F_nonadj), c e * wBase e
        rcases lt_trichotomy val t with hlt | heq | hgt
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihl killed hnd hsub
          refine ⟨suf, L_leaf, d + 1, (c, t, -1) :: qs, hnd', hsub', by omega, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact Or.inr (Or.inl ⟨rfl, hzf, hlt⟩)
            · exact hqs' q hq'
          · intro wStar hwStar
            have hlt' : (∑ e : V × V, c e * wStar e.1 e.2) < t :=
              (hwStar (c, t, -1) (List.mem_cons_self ..)).1 rfl
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [BinLinearDT.eval_branch, BinLinearDT.queryCount_branch, hlt', ↓reduceIte]
            exact ⟨he, by omega⟩
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihr killed hnd hsub
          refine ⟨suf, L_leaf, d + 1, (c, t, 0) :: qs, hnd', hsub', by omega, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact Or.inl ⟨rfl, hzf, heq⟩
            · exact hqs' q hq'
          · intro wStar hwStar
            have heq' : (∑ e : V × V, c e * wStar e.1 e.2) = t :=
              (hwStar (c, t, 0) (List.mem_cons_self ..)).2.1 rfl
            have hnl : ¬ (∑ e : V × V, c e * wStar e.1 e.2) < t := by rw [heq']; exact lt_irrefl _
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [BinLinearDT.eval_branch, BinLinearDT.queryCount_branch, hnl, ↓reduceIte]
            exact ⟨he, by omega⟩
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihr killed hnd hsub
          refine ⟨suf, L_leaf, d + 1, (c, t, 1) :: qs, hnd', hsub', by omega, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hzf, hgt⟩))
            · exact hqs' q hq'
          · intro wStar hwStar
            have hgt' : t < (∑ e : V × V, c e * wStar e.1 e.2) :=
              (hwStar (c, t, 1) (List.mem_cons_self ..)).2.2 rfl
            have hnl : ¬ (∑ e : V × V, c e * wStar e.1 e.2) < t := not_lt_of_gt hgt'
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [BinLinearDT.eval_branch, BinLinearDT.queryCount_branch, hnl, ↓reduceIte]
            exact ⟨he, by omega⟩

/-- **Adversary walk on a 3-way linear decision tree**: identical 1-edge-per-query elimination on
`<`/`=`/`>` branching. -/
private theorem triLinearDT_adversary_walk {s : V} (F_nonadj : Finset (V × V))
    (wBase : V × V → ℝ) (T : TriLinearDT V s) :
    ∀ (killed : List (V × V)), killed.Nodup → (∀ e ∈ killed, e ∈ F_nonadj) →
    ∃ (suf : List (V × V)) (L_leaf : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
      (d : ℕ) (qs : List ((V × V → ℝ) × ℝ × Int)),
      let killed' := killed ++ suf
      killed'.Nodup ∧ (∀ e ∈ killed', e ∈ F_nonadj) ∧
      suf.length ≤ d ∧
      (∀ q ∈ qs, PathConstraintOk F_nonadj wBase killed' q) ∧
      (∀ wStar : V → V → ℝ,
        (∀ q ∈ qs,
          (q.2.2 = -1 → (∑ e : V × V, q.1 e * wStar e.1 e.2) < q.2.1) ∧
          (q.2.2 = 0 → (∑ e : V × V, q.1 e * wStar e.1 e.2) = q.2.1) ∧
          (q.2.2 = 1 → q.2.1 < (∑ e : V × V, q.1 e * wStar e.1 e.2))) →
        T.eval wStar = L_leaf ∧ T.queryCount wStar = d) := by
  classical
  induction T with
  | leaf L =>
    intro killed hnd hsub
    exact ⟨[], L, 0, [], by simpa using hnd, by simpa using hsub, le_rfl,
      (fun _ h ↦ by cases h),
      fun _ _ ↦ ⟨TriLinearDT.eval_leaf L _, TriLinearDT.queryCount_leaf L _⟩⟩
  | branch c t l m r ihl ihm ihr =>
    intro killed hnd hsub
    by_cases hk_ex : ∃ k, ∃ (hk : k < killed.length), c (killed[k]'hk) ≠ 0
    · let S_idx := (Finset.range killed.length).filter fun k ↦
        if hk : k < killed.length then c (killed[k]'hk) ≠ 0 else False
      have hSne : S_idx.Nonempty := by
        obtain ⟨k, hk, hnz⟩ := hk_ex
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simp [hk, hnz]⟩⟩
      let k := S_idx.min' hSne
      have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S_idx hSne)
      have hk : k < killed.length := Finset.mem_range.mp hk_mem.1
      have hnz : c (killed[k]'hk) ≠ 0 := by
        have h2 := hk_mem.2
        change (if hk' : k < killed.length then c (killed[k]'hk') ≠ 0 else False) at h2
        simpa only [hk, ↓reduceDIte] using h2
      have hzero : ∀ j (hj : j < k), c (killed[j]'(lt_trans hj hk)) = 0 := fun j hj ↦ by
        by_contra hne
        have hj_in : j ∈ S_idx := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_trans hj hk), by simp [lt_trans hj hk, hne]⟩
        exact not_le_of_gt hj (Finset.min'_le S_idx j hj_in)
      rcases lt_or_gt_of_ne hnz with hneg | hpos
      · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihl killed hnd hsub
        refine ⟨suf, L_leaf, d + 1, (c, t, -1) :: qs, hnd', hsub', by omega, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact pathConstraintOk_append
              (Or.inr (Or.inr (Or.inr ⟨k, hk, hzero, Or.inl ⟨rfl, hneg⟩⟩)))
          · exact hqs' q hq'
        · intro wStar hwStar
          have hlt : (∑ e : V × V, c e * wStar e.1 e.2) < t :=
            (hwStar (c, t, -1) (List.mem_cons_self ..)).1 rfl
          obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
          simp only [TriLinearDT.eval_branch, TriLinearDT.queryCount_branch, hlt, ↓reduceIte]
          exact ⟨he, by omega⟩
      · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihr killed hnd hsub
        refine ⟨suf, L_leaf, d + 1, (c, t, 1) :: qs, hnd', hsub', by omega, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact pathConstraintOk_append
              (Or.inr (Or.inr (Or.inr ⟨k, hk, hzero, Or.inr ⟨rfl, hpos⟩⟩)))
          · exact hqs' q hq'
        · intro wStar hwStar
          have hgt : t < (∑ e : V × V, c e * wStar e.1 e.2) :=
            (hwStar (c, t, 1) (List.mem_cons_self ..)).2.2 rfl
          have hnl : ¬ (∑ e : V × V, c e * wStar e.1 e.2) < t := not_lt_of_gt hgt
          have hne : (∑ e : V × V, c e * wStar e.1 e.2) ≠ t := ne_of_gt hgt
          obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
          simp only [TriLinearDT.eval_branch, TriLinearDT.queryCount_branch, hnl, hne, ↓reduceIte]
          exact ⟨he, by omega⟩
    · have hzero_killed : ∀ j (hj : j < killed.length), c (killed[j]'hj) = 0 := fun j hj ↦ by
        by_contra hnz; exact hk_ex ⟨j, hj, hnz⟩
      by_cases hex : ∃ e ∈ F_nonadj, e ∉ killed ∧ c e ≠ 0
      · obtain ⟨e₀, he₀F, he₀_not, hnz⟩ := hex
        let killed₁ := killed ++ [e₀]
        have hnd₁ : killed₁.Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton e₀,
          fun a ha b hb hab ↦ by
            simp only [List.mem_singleton] at hb
            exact he₀_not (by rw [← hb, ← hab]; exact ha)⟩
        have hsub₁ : ∀ e ∈ killed₁, e ∈ F_nonadj := fun e he ↦ by
          rcases List.mem_append.mp he with h1 | h2
          · exact hsub e h1
          · simp only [List.mem_singleton] at h2; exact h2 ▸ he₀F
        have hk₁ : killed.length < killed₁.length := by simp [killed₁]
        have hget₁ : killed₁[killed.length]'hk₁ = e₀ := by simp [killed₁]
        have hzero₁ : ∀ j (hj : j < killed.length), c (killed₁[j]'(lt_trans hj hk₁)) = 0 :=
          fun j hj ↦ by simp only [killed₁, List.getElem_append_left hj]; exact hzero_killed j hj
        rcases lt_or_gt_of_ne hnz with hneg | hpos
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihl killed₁ hnd₁ hsub₁
          have hassoc : killed ++ (e₀ :: suf) = killed₁ ++ suf := by simp [killed₁]
          refine ⟨e₀ :: suf, L_leaf, d + 1, (c, t, -1) :: qs,
            hassoc.symm ▸ hnd', by simpa [hassoc] using hsub', by simp; omega, ?_, ?_⟩
          · intro q hq
            rw [hassoc]
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact pathConstraintOk_append
                (Or.inr (Or.inr (Or.inr ⟨killed.length, hk₁, hzero₁, Or.inl ⟨rfl, hget₁ ▸ hneg⟩⟩)))
            · exact hqs' q hq'
          · intro wStar hwStar
            have hlt : (∑ e : V × V, c e * wStar e.1 e.2) < t :=
              (hwStar (c, t, -1) (List.mem_cons_self ..)).1 rfl
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [TriLinearDT.eval_branch, TriLinearDT.queryCount_branch, hlt, ↓reduceIte]
            exact ⟨he, by omega⟩
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihr killed₁ hnd₁ hsub₁
          have hassoc : killed ++ (e₀ :: suf) = killed₁ ++ suf := by simp [killed₁]
          refine ⟨e₀ :: suf, L_leaf, d + 1, (c, t, 1) :: qs,
            hassoc.symm ▸ hnd', by simpa [hassoc] using hsub', by simp; omega, ?_, ?_⟩
          · intro q hq
            rw [hassoc]
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact pathConstraintOk_append
                (Or.inr (Or.inr (Or.inr ⟨killed.length, hk₁, hzero₁, Or.inr ⟨rfl, hget₁ ▸ hpos⟩⟩)))
            · exact hqs' q hq'
          · intro wStar hwStar
            have hgt : t < (∑ e : V × V, c e * wStar e.1 e.2) :=
              (hwStar (c, t, 1) (List.mem_cons_self ..)).2.2 rfl
            have hnl : ¬ (∑ e : V × V, c e * wStar e.1 e.2) < t := not_lt_of_gt hgt
            have hne : (∑ e : V × V, c e * wStar e.1 e.2) ≠ t := ne_of_gt hgt
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [TriLinearDT.eval_branch, TriLinearDT.queryCount_branch, hnl, hne, ↓reduceIte]
            exact ⟨he, by omega⟩
      · have hzf : ∀ e ∈ F_nonadj, c e = 0 := fun e heF ↦ by
          by_cases hmem : e ∈ killed
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
            exact hzero_killed j hj
          · by_contra hnz; exact hex ⟨e, heF, hmem, hnz⟩
        set val := ∑ e ∈ Finset.univ.filter (fun e ↦ e ∉ F_nonadj), c e * wBase e
        rcases lt_trichotomy val t with hlt | heq | hgt
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihl killed hnd hsub
          refine ⟨suf, L_leaf, d + 1, (c, t, -1) :: qs, hnd', hsub', by omega, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact Or.inr (Or.inl ⟨rfl, hzf, hlt⟩)
            · exact hqs' q hq'
          · intro wStar hwStar
            have hlt' : (∑ e : V × V, c e * wStar e.1 e.2) < t :=
              (hwStar (c, t, -1) (List.mem_cons_self ..)).1 rfl
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [TriLinearDT.eval_branch, TriLinearDT.queryCount_branch, hlt', ↓reduceIte]
            exact ⟨he, by omega⟩
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihm killed hnd hsub
          refine ⟨suf, L_leaf, d + 1, (c, t, 0) :: qs, hnd', hsub', by omega, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact Or.inl ⟨rfl, hzf, heq⟩
            · exact hqs' q hq'
          · intro wStar hwStar
            have heq' : (∑ e : V × V, c e * wStar e.1 e.2) = t :=
              (hwStar (c, t, 0) (List.mem_cons_self ..)).2.1 rfl
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [TriLinearDT.eval_branch, TriLinearDT.queryCount_branch, heq', lt_irrefl,
              ↓reduceIte]
            exact ⟨he, by omega⟩
        · obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := ihr killed hnd hsub
          refine ⟨suf, L_leaf, d + 1, (c, t, 1) :: qs, hnd', hsub', by omega, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hzf, hgt⟩))
            · exact hqs' q hq'
          · intro wStar hwStar
            have hgt' : t < (∑ e : V × V, c e * wStar e.1 e.2) :=
              (hwStar (c, t, 1) (List.mem_cons_self ..)).2.2 rfl
            have hnl : ¬ (∑ e : V × V, c e * wStar e.1 e.2) < t := not_lt_of_gt hgt'
            have hne : (∑ e : V × V, c e * wStar e.1 e.2) ≠ t := ne_of_gt hgt'
            obtain ⟨he, hq⟩ := heval' wStar fun q hq ↦ hwStar q (List.mem_cons_of_mem _ hq)
            simp only [TriLinearDT.eval_branch, TriLinearDT.queryCount_branch, hnl, hne, ↓reduceIte]
            exact ⟨he, by omega⟩

/-- Shared closure turning an adversary-walk leaf into a weighting `w̄` with `≥ F_nonadj.card - 1`
queries (and if `F_nonadj.card = 1`, `numLinearizations G s ≥ 2`). -/
private theorem nonadj_forward_edges_from_walk {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s)
    [DecidablePred fun e : V × V ↦
      IsForwardEdge G w s e.1 e.2 ∧
      orderRank (distOrder G hdist) e.1 + 2 ≤ orderRank (distOrder G hdist) e.2]
    {evalFn : (V → V → ℝ) → (Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})}
    {qFn : (V → V → ℝ) → ℕ}
    (hsol : ∀ w', IsPosWeight G w' → HasDistinctDists G w' s → IsDistOrder G w' s (evalFn w'))
    (hwalk :
      let L := distOrder G hdist
      let F_nonadj := Finset.univ.filter fun e : V × V ↦
        IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.1 + 2 ≤ orderRank L e.2
      let wBase : V × V → ℝ := fun e ↦
        if (dijkstraRun G w s).parent e.2 = some e.1 then
          ((orderRank L e.2 - orderRank L e.1 : ℕ) : ℝ)
        else (Fintype.card V : ℝ) + 1
      ∃ (killed' : List (V × V)) (L_leaf : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
        (d : ℕ) (qs : List ((V × V → ℝ) × ℝ × Int)),
        killed'.Nodup ∧ (∀ e ∈ killed', e ∈ F_nonadj) ∧
        killed'.length ≤ d ∧
        (∀ q ∈ qs, PathConstraintOk F_nonadj wBase killed' q) ∧
        (∀ wStar : V → V → ℝ,
          (∀ q ∈ qs,
            (q.2.2 = -1 → (∑ e : V × V, q.1 e * wStar e.1 e.2) < q.2.1) ∧
            (q.2.2 = 0 → (∑ e : V × V, q.1 e * wStar e.1 e.2) = q.2.1) ∧
            (q.2.2 = 1 → q.2.1 < (∑ e : V × V, q.1 e * wStar e.1 e.2))) →
          evalFn wStar = L_leaf ∧ qFn wStar = d)) :
    let L := distOrder G hdist
    let F_nonadj := Finset.univ.filter fun e : V × V ↦
      IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.1 + 2 ≤ orderRank L e.2
    (F_nonadj.card = 1 → 2 ≤ numLinearizations G s) ∧
    (2 ≤ F_nonadj.card → ∃ wBar : V → V → ℝ,
      IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧ F_nonadj.card - 1 ≤ qFn wBar) := by
  let L := distOrder G hdist
  let F_nonadj := Finset.univ.filter fun e : V × V ↦
    IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.1 + 2 ≤ orderRank L e.2
  classical
  let wBase : V × V → ℝ := fun e ↦
    if (dijkstraRun G w s).parent e.2 = some e.1 then
      ((orderRank L e.2 - orderRank L e.1 : ℕ) : ℝ)
    else (Fintype.card V : ℝ) + 1
  constructor
  · intro hcard1
    obtain ⟨eStar, heStar⟩ := Finset.card_eq_one.mp hcard1
    have heMem : eStar ∈ F_nonadj := by
      dsimp only [F_nonadj, L]
      rw [heStar]
      exact Finset.mem_singleton_self eStar
    obtain ⟨he_fwd, he_gap⟩ := (Finset.mem_filter.mp heMem).2
    let wStar : V → V → ℝ := fun x y ↦ if (x, y) = eStar then 1 / 2 else wBase (x, y)
    have hspec := shortcut_weight_spec hw hreach hdist he_fwd he_gap wStar
      (fun x y hpar ↦ by
        have hne : (x, y) ≠ eStar := fun h ↦ by
          rw [show x = eStar.1 from congrArg Prod.fst h,
            show y = eStar.2 from congrArg Prod.snd h] at hpar
          exact ((isForwardEdge_iff G w s eStar.1 eStar.2).mp he_fwd).2.2 hpar
        simp only [wStar, wBase, hne, hpar, ↓reduceIte]; rfl)
      (by simp [wStar])
      (fun x y _ hpar hne ↦ by simp [wStar, wBase, hne, hpar])
    obtain ⟨hwStar_pos, hdistStar, _, he_s, hgt_s⟩ := hspec
    let LStar := distOrder G hdistStar
    have hLStar_mem : LStar ∈ linearizations G s :=
      (mem_linearizations_iff G s LStar).mpr
        ((isLinearization_iff G).mpr ⟨wStar, hwStar_pos, hdistStar, distOrder_spec G hdistStar⟩)
    have hL_mem : L ∈ linearizations G s :=
      (mem_linearizations_iff G s L).mpr
        ((isLinearization_iff G).mpr ⟨w, hw, hdist, distOrder_spec G hdist⟩)
    have hL_ne : LStar ≠ L := fun hEq ↦ by
      have hv_ne : eStar.2 ≠ s := fun h ↦ by
        have : orderRank L eStar.2 = 0 := by rw [h]; exact orderRank_self L
        omega
      have hk_lt : orderRank L eStar.1 < Fintype.card {v : V // v ≠ s} := by
        have := orderRank_lt_card L eStar.2
        have hcard : Fintype.card {v : V // v ≠ s} + 1 = Fintype.card V := by
          rw [Fintype.card_subtype,
            show Finset.univ.filter (fun x : V ↦ x ≠ s) = Finset.univ.erase s from by ext x; simp,
            Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
          have := Fintype.card_pos_iff.mpr ⟨s⟩; omega
        omega
      let x : {v : V // v ≠ s} := L ⟨orderRank L eStar.1, hk_lt⟩
      have hrx : orderRank L x.1 = orderRank L eStar.1 + 1 := by
        rw [orderRank_ne L x.2]; simp [x]
      have hxe : x.1 ≠ eStar.2 := fun h ↦ by rw [h] at hrx; omega
      have hlt_star : spDist G wStar s eStar.2 < spDist G wStar s x.1 := by
        have hgt_x : (orderRank L eStar.1 : ℝ) + 1 ≤ spDist G wStar s x.1 :=
          hgt_s x.1 hxe (by change orderRank L eStar.1 < orderRank L x.1; omega)
        have he_s' : spDist G wStar s eStar.2 = (orderRank L eStar.1 : ℝ) + 1 / 2 := he_s
        linarith
      have hord_star : LStar.symm ⟨eStar.2, hv_ne⟩ < LStar.symm x := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with h1 | h2
        · exact hxe (congrArg Subtype.val (LStar.symm.injective h1))
        · have hsm := IsDistOrder.strictMono G (distOrder_spec G hdistStar) h2
          dsimp only at hsm
          have h1 : (distOrder G hdistStar) (LStar.symm x) = x := Equiv.apply_symm_apply LStar x
          have h2' : (distOrder G hdistStar) (LStar.symm ⟨eStar.2, hv_ne⟩) = ⟨eStar.2, hv_ne⟩ :=
            Equiv.apply_symm_apply LStar ⟨eStar.2, hv_ne⟩
          rw [h1, h2'] at hsm
          linarith
      rw [hEq] at hord_star
      have hrx_lt : orderRank L eStar.2 < orderRank L x.1 := by
        rw [orderRank_ne L hv_ne, orderRank_ne L x.2]
        exact Nat.add_lt_add_right hord_star 1
      omega
    have hsub : ({LStar, L} : Finset _) ⊆ linearizations G s := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hLStar_mem
      · rw [Finset.mem_singleton.mp hx']; exact hL_mem
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hL_ne, ← numLinearizations_eq] at h2
    exact h2
  · intro hge2
    obtain ⟨killed', L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ := hwalk
    have hmake : ∀ eStar ∈ F_nonadj, eStar ∉ killed' →
        ∃ wStar : V → V → ℝ,
          IsPosWeight G wStar ∧ HasDistinctDists G wStar s ∧
          evalFn wStar = L_leaf ∧ qFn wStar = d ∧
          (∀ z, orderRank L z ≤ orderRank L eStar.1 → spDist G wStar s z = (orderRank L z : ℝ)) ∧
          spDist G wStar s eStar.2 = (orderRank L eStar.1 : ℝ) + 1 / 2 ∧
          (∀ z, z ≠ eStar.2 → orderRank L eStar.1 < orderRank L z →
            (orderRank L eStar.1 : ℝ) + 1 ≤ spDist G wStar s z) := by
      intro eStar heF heNot
      obtain ⟨he_fwd, he_gap⟩ := (Finset.mem_filter.mp heF).2
      let rem := ((F_nonadj.erase eStar) \ killed'.toFinset).toList
      let order := killed' ++ rem
      have hnd_ord : order.Nodup := List.nodup_append.mpr ⟨hnd', Finset.nodup_toList _,
        fun a ha b hb hab ↦ by
          rw [Finset.mem_toList, Finset.mem_sdiff, List.mem_toFinset] at hb
          exact hb.2 (hab ▸ ha)⟩
      have hord_mem : ∀ e, e ∈ order ↔ e ∈ F_nonadj ∧ e ≠ eStar := fun e ↦ by
        simp only [order, List.mem_append, rem, Finset.mem_toList, Finset.mem_sdiff,
          Finset.mem_erase, List.mem_toFinset]
        constructor
        · rintro (hk | ⟨⟨hne, hF⟩, _⟩)
          · exact ⟨hsub' e hk, fun h ↦ heNot (h ▸ hk)⟩
          · exact ⟨hF, hne⟩
        · rintro ⟨hF, hne⟩
          by_cases hk : e ∈ killed'
          · exact Or.inl hk
          · exact Or.inr ⟨⟨hne, hF⟩, hk⟩
      let wFixed : V × V → ℝ := fun e ↦ if e = eStar then 1 / 2 else wBase e
      obtain ⟨wStar, hOut, hBig, hSat⟩ := exists_rapid_weights order hnd_ord
        (fun e he ↦ ((hord_mem e).mp he).1) wBase wFixed
        (fun e he ↦ by simp [wFixed, show e ≠ eStar from fun h ↦ he (h ▸ heF)])
        ((Fintype.card V : ℝ) + 1) qs (fun q hq ↦ pathConstraintOk_append (hqs' q hq))
      have hTree : ∀ x y, (dijkstraRun G w s).parent y = some x →
          wStar x y = ((orderRank L y - orderRank L x : ℕ) : ℝ) := fun x y hpar ↦ by
        have hnotF : (x, y) ∉ F_nonadj := fun hF ↦
          ((isForwardEdge_iff G w s x y).mp (Finset.mem_filter.mp hF).2.1).2.2 hpar
        have hnotO : (x, y) ∉ order := fun h ↦ hnotF ((hord_mem _).mp h).1
        have hneS : (x, y) ≠ eStar := fun h ↦ hnotF (h ▸ heF)
        rw [hOut (x, y) hnotO]; simp [wFixed, wBase, hneS, hpar]
      have hHalf : wStar eStar.1 eStar.2 = 1 / 2 := by
        have hnotO : eStar ∉ order := fun h ↦ ((hord_mem eStar).mp h).2 rfl
        rw [hOut eStar hnotO]; simp [wFixed]
      have hOther : ∀ x y, G.Adj x y → (dijkstraRun G w s).parent y ≠ some x → (x, y) ≠ eStar →
          ((Fintype.card V : ℝ) + 1) ≤ wStar x y := fun x y _ hpar hne ↦ by
        by_cases hF : (x, y) ∈ F_nonadj
        · exact hBig (x, y) ((hord_mem _).mpr ⟨hF, hne⟩)
        · have hnotO : (x, y) ∉ order := fun h ↦ hF ((hord_mem _).mp h).1
          rw [hOut (x, y) hnotO]; simp [wFixed, wBase, hne, hpar]
      obtain ⟨hwStar_pos, hdistStar, h1, h2, h3⟩ :=
        shortcut_weight_spec hw hreach hdist he_fwd he_gap wStar hTree hHalf hOther
      obtain ⟨heval, hq⟩ := heval' wStar hSat
      exact ⟨wStar, hwStar_pos, hdistStar, heval, hq, h1, h2, h3⟩
    have hd_ge : F_nonadj.card - 1 ≤ d := by
      by_contra hlt
      have hrem_card : 2 ≤ (F_nonadj \ killed'.toFinset).card := by
        have h1 : killed'.toFinset.card = killed'.length := List.toFinset_card_of_nodup hnd'
        have hsub_fin : killed'.toFinset ⊆ F_nonadj := fun e he ↦ hsub' e (List.mem_toFinset.mp he)
        have h2 : (F_nonadj \ killed'.toFinset).card = F_nonadj.card - killed'.toFinset.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_fin]
        omega
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (F_nonadj \ killed'.toFinset).card)
      obtain ⟨he₁F, he₁_not⟩ := Finset.mem_sdiff.mp he₁
      obtain ⟨he₂F, he₂_not⟩ := Finset.mem_sdiff.mp he₂
      obtain ⟨w₁, hw₁, hd₁, hev₁, _, h1a, h1b, h1c⟩ :=
        hmake e₁ he₁F (fun h ↦ he₁_not (List.mem_toFinset.mpr h))
      obtain ⟨w₂, hw₂, hd₂, hev₂, _, h2a, h2b, h2c⟩ :=
        hmake e₂ he₂F (fun h ↦ he₂_not (List.mem_toFinset.mpr h))
      exact shortcut_distOrder_ne hdist
        (Finset.mem_filter.mp he₁F).2.2 (Finset.mem_filter.mp he₂F).2.2 hne
        h1a h1b h1c h2a h2b h2c
        (hev₁ ▸ hsol w₁ hw₁ hd₁) (hev₂ ▸ hsol w₂ hw₂ hd₂)
    by_cases hfull : F_nonadj.card ≤ killed'.length
    · obtain ⟨wBar, hOut, hBig, hSat⟩ := exists_rapid_weights killed' hnd' hsub' wBase wBase
        (fun _ _ ↦ rfl) ((Fintype.card V : ℝ) + 1) qs hqs'
      obtain ⟨_, _, _, _, _, _, _, hspar, hts, _, hpar_all⟩ := dijkstraRun_correct G hw hreach
      have hL := distOrder_spec G hdist
      let treeEdge : V → V → Prop := fun x y ↦ (dijkstraRun G w s).parent y = some x
      have htree_lt : ∀ {x y}, treeEdge x y → orderRank L x < orderRank L y := fun {x y} hxy ↦ by
        dsimp only [treeEdge] at hxy
        have hys : y ≠ s := fun h ↦ by rw [h, hspar] at hxy; cases hxy
        obtain ⟨u, hu_par, _, hsp_le, hts_le⟩ := hpar_all y hys
        rw [hxy] at hu_par; injection hu_par with hux; subst u
        obtain ⟨a_y, b_y, hap_y, hbp_y, _, hab_y, _⟩ := hts y hys
        have hne : x ≠ y := fun h ↦ by
          rw [h, DijkstraState.popTimeVal_eq, DijkstraState.pushTimeVal_eq, hbp_y, hap_y] at hts_le
          simp only [Option.getD_some] at hts_le; omega
        exact (orderRank_lt_iff hw hreach hL).mpr
          (lt_of_le_of_ne hsp_le fun heq ↦ hne (HasDistinctDists.injective G hdist heq))
      have hTree_w : ∀ x y, treeEdge x y →
          wBar x y = ((orderRank L y - orderRank L x : ℕ) : ℝ) := fun x y ht ↦ by
        have hnotK : (x, y) ∉ killed' := fun hK ↦
          ((isForwardEdge_iff G w s x y).mp (Finset.mem_filter.mp (hsub' _ hK)).2.1).2.2 ht
        rw [hOut (x, y) hnotK]
        simp only [wBase, show (dijkstraRun G w s).parent y = some x from ht, ↓reduceIte]
      have hOther_w : ∀ x y, G.Adj x y → ¬ treeEdge x y →
          (Fintype.card V : ℝ) + 1 ≤ wBar x y := fun x y _ hnt ↦ by
        by_cases hK : (x, y) ∈ killed'
        · exact hBig (x, y) hK
        · rw [hOut (x, y) hK]
          simp only [wBase, show (dijkstraRun G w s).parent y ≠ some x from hnt, ↓reduceIte, le_rfl]
      have hwBar_pos : IsPosWeight G wBar := IsPosWeight.mk G fun x y hxy ↦ by
        by_cases ht : treeEdge x y
        · rw [hTree_w x y ht]; exact Nat.cast_pos.mpr (by have := htree_lt ht; omega)
        · have h1 := hOther_w x y hxy ht
          have h2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
          linarith
      have hsp_eq : ∀ z : V, spDist G wBar s z = (orderRank L z : ℝ) := by
        have hwalk_tree : ∀ k : ℕ, ∀ z : V, orderRank L z ≤ k →
            ∃ p : DirWalk G s z, p.weight wBar = (orderRank L z : ℝ) := by
          intro k
          induction k with
          | zero =>
            intro z hz
            have hzs : z = s := orderRank_injective L (by rw [orderRank_self]; omega)
            subst z; exact ⟨.nil, by simp [orderRank_self]⟩
          | succ k ih =>
            intro z hz
            by_cases hzs : z = s
            · subst z; exact ⟨.nil, by simp [orderRank_self]⟩
            · obtain ⟨u, hu_par, hu_adj, _, _⟩ := hpar_all z hzs
              have hlt := htree_lt hu_par
              obtain ⟨p, hp⟩ := ih u (by omega)
              refine ⟨p.snoc hu_adj, ?_⟩
              rw [DirWalk.weight_snoc, hp, hTree_w u z hu_par, Nat.cast_sub hlt.le]; ring
        have hwalk_ge : ∀ {a b : V} (p : DirWalk G a b),
            (orderRank L b : ℝ) - (orderRank L a : ℝ) ≤ p.weight wBar := by
          intro a b p
          induction p with
          | nil => simp
          | cons huv rest ih =>
            rename_i x y z
            have hnn := DirWalk.weight_nonneg (fun u v h ↦ (IsPosWeight.pos G hwBar_pos h).le) rest
            rw [DirWalk.weight_cons]
            by_cases ht : treeEdge x y
            · rw [hTree_w x y ht, Nat.cast_sub (htree_lt ht).le]; linarith
            · have hb1 := hOther_w x y huv ht
              have hlt_z : (orderRank L z : ℝ) < (Fintype.card V : ℝ) := by
                exact_mod_cast orderRank_lt_card L z
              have hnn_x : (0 : ℝ) ≤ (orderRank L x : ℝ) := Nat.cast_nonneg _
              linarith
        intro z
        apply le_antisymm
        · obtain ⟨p, hp⟩ := hwalk_tree (orderRank L z) z le_rfl
          exact hp ▸ spDist_le_weight G hwBar_pos p
        · obtain ⟨p, _, hp⟩ :=
            exists_shortest_walk G hwBar_pos (AllReachable.to_reachable G hreach z)
          have h1 := hwalk_ge p
          rw [orderRank_self, Nat.cast_zero, sub_zero] at h1; linarith
      have hdistBar : HasDistinctDists G wBar s := HasDistinctDists.mk G fun a b hab ↦ by
        dsimp only at hab; rw [hsp_eq a, hsp_eq b] at hab
        exact orderRank_injective L (by exact_mod_cast hab)
      exact ⟨wBar, hwBar_pos, hdistBar, by rw [(heval' wBar hSat).2]; exact hd_ge⟩
    · have hrem_pos : 0 < (F_nonadj \ killed'.toFinset).card := by
        have h1 : killed'.toFinset.card = killed'.length := List.toFinset_card_of_nodup hnd'
        have hsub_fin : killed'.toFinset ⊆ F_nonadj := fun e he ↦ hsub' e (List.mem_toFinset.mp he)
        have h2 : (F_nonadj \ killed'.toFinset).card = F_nonadj.card - killed'.toFinset.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_fin]
        omega
      obtain ⟨eStar, heMem⟩ := Finset.card_pos.mp hrem_pos
      obtain ⟨heF, heNot⟩ := Finset.mem_sdiff.mp heMem
      obtain ⟨wBar, hwBar, hdBar, _, hqBar, _, _, _⟩ :=
        hmake eStar heF (fun h ↦ heNot (List.mem_toFinset.mpr h))
      exact ⟨wBar, hwBar, hdBar, by rw [hqBar]; exact hd_ge⟩

/-- **Repaired Theorem `\ref{theo:dijkstra_comparison_lower_bound}` (`main.tex:636-641`) for binary
linear decision trees**: for every directed graph `G` with all vertices reachable from `s`, every
positive edge weighting `w` with distinct shortest-path distances, and every binary linear decision
tree `T` solving SSSP distance ordering on `(G, s)`, there exists a positive weighting `w̄` with
distinct shortest-path distances on which `T` performs at least `forwardEdgeCount G w s / 3`
comparisons. -/
theorem binLinearDT_forward_edge_lower_bound (G : Digraph V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s)
    (T : BinLinearDT V s) (hsol : T.SolvesSSSP G s) :
    ∃ wBar : V → V → ℝ, IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧
      forwardEdgeCount G w s / 3 ≤ T.queryCount wBar := by
  classical
  let L := distOrder G hdist
  have hL := distOrder_spec G hdist
  set F := Finset.univ.filter fun e : V × V ↦ IsForwardEdge G w s e.1 e.2
  set F_adj := Finset.univ.filter fun e : V × V ↦
    IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.2 = orderRank L e.1 + 1
  set F_nonadj := Finset.univ.filter fun e : V × V ↦
    IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.1 + 2 ≤ orderRank L e.2
  have hF_split : forwardEdgeCount G w s = F_adj.card + F_nonadj.card := by
    rw [forwardEdgeCount_eq]
    have hun : F = F_adj ∪ F_nonadj := by
      ext e; simp only [F, F_adj, F_nonadj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hf
        have hlt : orderRank L e.1 < orderRank L e.2 :=
          (orderRank_lt_iff hw hreach hL).mpr ((isForwardEdge_iff G w s e.1 e.2).mp hf).2.1
        by_cases h1 : orderRank L e.2 = orderRank L e.1 + 1
        · exact Or.inl ⟨hf, h1⟩
        · exact Or.inr ⟨hf, by omega⟩
      · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
    have hdisj : Disjoint F_adj F_nonadj := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, ← hun]
  obtain ⟨w₁, hw₁, hd₁, hpow₁, _⟩ := binLinearDT_info_lower_bound G hreach T hsol
  have hadj_pow : 2 ^ ((F_adj.card + 1) / 2) ≤ 2 ^ T.queryCount w₁ :=
    (adj_forward_edges_linearizations_bound hw hreach hdist).trans hpow₁
  have hadj_le : (F_adj.card + 1) / 2 ≤ T.queryCount w₁ :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hadj_pow
  let wBase : V × V → ℝ := fun e ↦
    if (dijkstraRun G w s).parent e.2 = some e.1 then
      ((orderRank L e.2 - orderRank L e.1 : ℕ) : ℝ)
    else (Fintype.card V : ℝ) + 1
  obtain ⟨h1_ell, h2_walk⟩ := nonadj_forward_edges_from_walk hw hreach hdist
    (BinLinearDT.solvesSSSP_iff.mp hsol) (by
    obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ :=
      binLinearDT_adversary_walk F_nonadj wBase T [] List.nodup_nil (fun _ h ↦ by cases h)
    exact ⟨suf, L_leaf, d, qs, by simpa using hnd',
      fun e he ↦ hsub' e (by simpa using he), hlen',
      fun q hq ↦ by simpa using hqs' q hq, heval'⟩)
  by_cases hge2 : 2 ≤ F_nonadj.card
  · obtain ⟨w₂, hw₂, hd₂, hq₂⟩ := h2_walk hge2
    change F_nonadj.card - 1 ≤ T.queryCount w₂ at hq₂
    by_cases hcmp : T.queryCount w₁ ≥ T.queryCount w₂
    · exact ⟨w₁, hw₁, hd₁, by omega⟩
    · exact ⟨w₂, hw₂, hd₂, by omega⟩
  · by_cases h1 : F_nonadj.card = 1
    · have h2le : 2 ≤ 2 ^ T.queryCount w₁ := (h1_ell h1).trans hpow₁
      have hq1_pos : 1 ≤ T.queryCount w₁ := by
        by_contra h0
        have : T.queryCount w₁ = 0 := by omega
        rw [this] at h2le; norm_num at h2le
      exact ⟨w₁, hw₁, hd₁, by omega⟩
    · exact ⟨w₁, hw₁, hd₁, by omega⟩

/-- **Repaired Theorem `\ref{theo:dijkstra_comparison_lower_bound}` (`main.tex:636-641`) for 3-way
linear decision trees**: there exists a valid positive weighting `w̄` with distinct distances on
which `T` performs at least `forwardEdgeCount G w s / 5` comparisons. -/
theorem triLinearDT_forward_edge_lower_bound (G : Digraph V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s)
    (T : TriLinearDT V s) (hsol : T.SolvesSSSP G s) :
    ∃ wBar : V → V → ℝ, IsPosWeight G wBar ∧ HasDistinctDists G wBar s ∧
      forwardEdgeCount G w s / 5 ≤ T.queryCount wBar := by
  classical
  let L := distOrder G hdist
  have hL := distOrder_spec G hdist
  set F := Finset.univ.filter fun e : V × V ↦ IsForwardEdge G w s e.1 e.2
  set F_adj := Finset.univ.filter fun e : V × V ↦
    IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.2 = orderRank L e.1 + 1
  set F_nonadj := Finset.univ.filter fun e : V × V ↦
    IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.1 + 2 ≤ orderRank L e.2
  have hF_split : forwardEdgeCount G w s = F_adj.card + F_nonadj.card := by
    rw [forwardEdgeCount_eq]
    have hun : F = F_adj ∪ F_nonadj := by
      ext e; simp only [F, F_adj, F_nonadj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hf
        have hlt : orderRank L e.1 < orderRank L e.2 :=
          (orderRank_lt_iff hw hreach hL).mpr ((isForwardEdge_iff G w s e.1 e.2).mp hf).2.1
        by_cases h1 : orderRank L e.2 = orderRank L e.1 + 1
        · exact Or.inl ⟨hf, h1⟩
        · exact Or.inr ⟨hf, by omega⟩
      · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
    have hdisj : Disjoint F_adj F_nonadj := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, ← hun]
  obtain ⟨w₁, hw₁, hd₁, hpow₃, _⟩ := triLinearDT_info_lower_bound G hreach T hsol
  have hadj_pow : 2 ^ ((F_adj.card + 1) / 2) ≤ 2 ^ (2 * T.queryCount w₁) := by
    calc 2 ^ ((F_adj.card + 1) / 2) ≤ numLinearizations G s :=
          adj_forward_edges_linearizations_bound hw hreach hdist
      _ ≤ 3 ^ T.queryCount w₁ := hpow₃
      _ ≤ 4 ^ T.queryCount w₁ := Nat.pow_le_pow_left (by omega) _
      _ = (2 ^ 2) ^ T.queryCount w₁ := by norm_num
      _ = 2 ^ (2 * T.queryCount w₁) := by rw [← pow_mul]
  have hadj_le : (F_adj.card + 1) / 2 ≤ 2 * T.queryCount w₁ :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hadj_pow
  let wBase : V × V → ℝ := fun e ↦
    if (dijkstraRun G w s).parent e.2 = some e.1 then
      ((orderRank L e.2 - orderRank L e.1 : ℕ) : ℝ)
    else (Fintype.card V : ℝ) + 1
  obtain ⟨h1_ell, h2_walk⟩ := nonadj_forward_edges_from_walk hw hreach hdist
    (TriLinearDT.solvesSSSP_iff.mp hsol) (by
    obtain ⟨suf, L_leaf, d, qs, hnd', hsub', hlen', hqs', heval'⟩ :=
      triLinearDT_adversary_walk F_nonadj wBase T [] List.nodup_nil (fun _ h ↦ by cases h)
    exact ⟨suf, L_leaf, d, qs, by simpa using hnd',
      fun e he ↦ hsub' e (by simpa using he), hlen',
      fun q hq ↦ by simpa using hqs' q hq, heval'⟩)
  by_cases hge2 : 2 ≤ F_nonadj.card
  · obtain ⟨w₂, hw₂, hd₂, hq₂⟩ := h2_walk hge2
    change F_nonadj.card - 1 ≤ T.queryCount w₂ at hq₂
    by_cases hcmp : T.queryCount w₁ ≥ T.queryCount w₂
    · exact ⟨w₁, hw₁, hd₁, by omega⟩
    · exact ⟨w₂, hw₂, hd₂, by omega⟩
  · by_cases h1 : F_nonadj.card = 1
    · have h2le : 2 ≤ 3 ^ T.queryCount w₁ := (h1_ell h1).trans hpow₃
      have hq1_pos : 1 ≤ T.queryCount w₁ := by
        by_contra h0
        have : T.queryCount w₁ = 0 := by omega
        rw [this] at h2le; norm_num at h2le
      exact ⟨w₁, hw₁, hd₁, by omega⟩
    · exact ⟨w₁, hw₁, hd₁, by omega⟩

end AdversaryLowerBound

end Papers.arxiv_2504_17327
