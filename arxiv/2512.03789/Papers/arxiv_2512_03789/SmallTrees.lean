module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2512_03789.Basic
public import Papers.arxiv_2512_03789.BalancedLabelings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Trees and Balanced Labelings ($n \le 6$)

This module formalizes Appendix A (`sec:small-trees`) of `arXiv:2512.03789`: the classification of
all 14 isomorphism classes of trees on $n \le 6$ vertices, the balanced integer labelings
displayed in the appendix, and the exact computation of $\mathrm{diam}(\mathcal{C}_3(T))$ for each
tree under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_03789.caterpillar5Graph`: the unique non-path, non-star 5-vertex tree.
- `Papers.arxiv_2512_03789.caterpillar6Graph`: the 6-vertex caterpillar obtained by attaching a
  leaf to an interior neighbor of a leaf of $P_5$, with $\mathrm{diam}(\mathcal{C}_3(T)) = 10$.
- `Papers.arxiv_2512_03789.spider6Graph`: the 6-vertex spider with degree sequence
  $(3, 2, 2, 1, 1, 1)$ and $\mathrm{diam}(\mathcal{C}_3(T)) = 9$.
- `Papers.arxiv_2512_03789.isTree_caterpillar5Graph`,
  `Papers.arxiv_2512_03789.isTree_caterpillar6Graph`, and
  `Papers.arxiv_2512_03789.isTree_spider6Graph`: tree proofs for these three graphs.
- Exact 3-coloring diameter theorems for all 14 trees on $n \le 6$ vertices
  (`diam_threeColoringGraph_pathGraph_one` through `diam_threeColoringGraph_spider6Graph`).

## Source correspondence

- Appendix A (`3-coloring-diameter-v2.tex`, lines 807--1170): all 14 trees on $n \le 6$ vertices,
  their displayed optimal balanced labelings, and their 3-coloring diameters.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_03789

open SimpleGraph Finset

section SmallTreeDefinitions

/-- The unique non-path, non-star tree on 5 vertices: a caterpillar with backbone `0 - 1 - 2 - 4`
and a pendant leaf `3` attached to vertex `1`. -/
def caterpillar5Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

@[simp, grind =]
lemma caterpillar5Graph_adj (u v : Fin 5) :
    caterpillar5Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) :=
  Iff.rfl

instance instDecidableRelCaterpillar5Adj : DecidableRel caterpillar5Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The 6-vertex caterpillar formed by the path `0 - 1 - 2 - 3 - 4` together with a pendant leaf
`5` attached to vertex `1`. -/
def caterpillar6Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1)
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

@[simp, grind =]
lemma caterpillar6Graph_adj (u v : Fin 6) :
    caterpillar6Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) :=
  Iff.rfl

instance instDecidableRelCaterpillar6Adj : DecidableRel caterpillar6Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The 6-vertex spider tree with center `0` of degree 3, two legs of length 2 (`0 - 1 - 2` and
`0 - 3 - 4`), and one leg of length 1 (`0 - 5`). -/
def spider6Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0)
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

@[simp, grind =]
lemma spider6Graph_adj (u v : Fin 6) :
    spider6Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 0) :=
  Iff.rfl

instance instDecidableRelSpider6Adj : DecidableRel spider6Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma isTree_of_fin {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreach : ∀ v : Fin n, G.Reachable 0 v) (hcard : G.edgeFinset.card + 1 = n) : G.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← edgeFinset_card]
  exact ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, hcard⟩

/-- `caterpillar5Graph` is a tree. -/
theorem isTree_caterpillar5Graph : caterpillar5Graph.IsTree := by
  refine isTree_of_fin caterpillar5Graph (fun v ↦ ?_) (by decide)
  have h01 : caterpillar5Graph.Adj 0 1 := by decide
  have h12 : caterpillar5Graph.Adj 1 2 := by decide
  have h13 : caterpillar5Graph.Adj 1 3 := by decide
  have h24 : caterpillar5Graph.Adj 2 4 := by decide
  fin_cases v
  · exact Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.reachable.trans h13.reachable
  · exact (h01.reachable.trans h12.reachable).trans h24.reachable

/-- `caterpillar6Graph` is a tree. -/
theorem isTree_caterpillar6Graph : caterpillar6Graph.IsTree := by
  refine isTree_of_fin caterpillar6Graph (fun v ↦ ?_) (by decide)
  have h01 : caterpillar6Graph.Adj 0 1 := by decide
  have h12 : caterpillar6Graph.Adj 1 2 := by decide
  have h23 : caterpillar6Graph.Adj 2 3 := by decide
  have h34 : caterpillar6Graph.Adj 3 4 := by decide
  have h15 : caterpillar6Graph.Adj 1 5 := by decide
  fin_cases v
  · exact Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  · exact h01.reachable.trans h15.reachable

/-- `spider6Graph` is a tree. -/
theorem isTree_spider6Graph : spider6Graph.IsTree := by
  refine isTree_of_fin spider6Graph (fun v ↦ ?_) (by decide)
  have h01 : spider6Graph.Adj 0 1 := by decide
  have h12 : spider6Graph.Adj 1 2 := by decide
  have h03 : spider6Graph.Adj 0 3 := by decide
  have h34 : spider6Graph.Adj 3 4 := by decide
  have h05 : spider6Graph.Adj 0 5 := by decide
  fin_cases v
  · exact Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h03.reachable
  · exact h03.reachable.trans h34.reachable
  · exact h05.reachable

end SmallTreeDefinitions

section BalancedRangeBound

variable {V : Type*}

private lemma abs_sub_le_walk_length {G : SimpleGraph V} {h : V → ℤ} (hh : IsLabeling G h)
    {u v : V} (p : G.Walk u v) : |h u - h v| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hab : |h a - h b| ≤ 1 := hh hadj
    have htri : |h a - h c| ≤ |h a - h b| + |h b - h c| := by
      simpa [sub_add_sub_cancel] using abs_add_le (h a - h b) (h b - h c)
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma exists_walk_length_le_five [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : Fintype.card V ≤ 6) (u v : V) : ∃ p : G.Walk u v, p.length ≤ 5 := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath u v
  refine ⟨p, ?_⟩
  have hlen : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  rw [Walk.length_support] at hlen
  omega

private lemma le_five_of_isBalanced [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : Fintype.card V ≤ 6) {h : V → ℤ} (hh : IsBalanced G h) (v₀ : V) : h v₀ ≤ 5 := by
  classical
  by_contra hgt
  push Not at hgt
  have hpos : ∀ v : V, 1 ≤ h v := fun v ↦ by
    obtain ⟨p, hp⟩ := exists_walk_length_le_five hconn hcard v₀ v
    have hdiff := abs_le.mp (abs_sub_le_walk_length hh.1 p)
    omega
  have hsub3 := hh.2 (-1)
  simp only [mul_neg, mul_one, ← sub_eq_add_neg, l1Norm_def] at hsub3
  cases subsingleton_or_nontrivial V with
  | inl _ =>
    have hlt : ∑ v : V, (h v - 3).natAbs < ∑ v : V, (h v).natAbs := by
      refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, by omega⟩
      have hv : v = v₀ := Subsingleton.elim v v₀
      subst hv
      omega
    exact Nat.not_le_of_gt hlt hsub3
  | inr _ =>
    obtain ⟨v₁, hv₁_ne⟩ := exists_ne v₀
    obtain ⟨p, hp⟩ := hconn.exists_isPath v₀ v₁
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne hv₁_ne.symm
    let w₁ : V := p.snd
    have hadj : G.Adj v₀ w₁ := p.adj_snd hnil
    have hw₁_ne : w₁ ≠ v₀ := hadj.ne.symm
    have hw₁_ge : 5 ≤ h w₁ := by
      have := abs_le.mp (hh.1 hadj)
      omega
    have h1 : ∀ v ∈ (Finset.univ : Finset V),
        (h v - 3).natAbs + (if v = v₀ ∨ v = w₁ then 4 else 0) ≤ (h v).natAbs + 1 := by
      intro v _
      split_ifs with hv
      · rcases hv with rfl | rfl <;> omega
      · have := hpos v; omega
    have hsum := Finset.sum_le_sum h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one] at hsum
    have hbonus : 8 ≤ ∑ v : V, (if v = v₀ ∨ v = w₁ then 4 else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
        ← Finset.add_sum_erase (Finset.univ.erase v₀) _
          (Finset.mem_erase.mpr ⟨hw₁_ne, Finset.mem_univ w₁⟩)]
      simp only [true_or, or_true, ↓reduceIte]
      omega
    linarith

/-- Any balanced labeling `h : V → ℤ` of a connected graph on at most 6 vertices satisfies
`|h v| ≤ 5` for every vertex `v`. -/
lemma abs_le_five_of_isBalanced [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : Fintype.card V ≤ 6) {h : V → ℤ} (hh : IsBalanced G h) (v : V) :
    |h v| ≤ 5 := by
  have hneg : (-h) v ≤ 5 := le_five_of_isBalanced hconn hcard hh.neg v
  simp only [Pi.neg_apply] at hneg
  exact abs_le.mpr ⟨by linarith, le_five_of_isBalanced hconn hcard hh v⟩

end BalancedRangeBound

section FiniteTreeDiameterChecker

private def listL1Norm (xs : List ℤ) : ℕ :=
  (xs.map Int.natAbs).sum

private def listShiftSub3 (xs : List ℤ) : ℕ :=
  (xs.map fun x ↦ (x - 3).natAbs).sum

private def listShiftAdd3 (xs : List ℤ) : ℕ :=
  (xs.map fun x ↦ (x + 3).natAbs).sum

private def isBalancedList (xs : List ℤ) : Bool :=
  decide (listL1Norm xs ≤ listShiftSub3 xs ∧ listL1Norm xs ≤ listShiftAdd3 xs)

private lemma listL1Norm_ofFn : ∀ {n : ℕ} (h : Fin n → ℤ),
    listL1Norm (List.ofFn h) = l1Norm h
  | 0, h => by simp [listL1Norm, l1Norm]
  | n + 1, h => by
    rw [listL1Norm, List.ofFn_succ, List.map_cons, List.sum_cons, l1Norm_def, Fin.sum_univ_succ,
      ← l1Norm_def, ← listL1Norm_ofFn]
    rfl

private lemma listShiftSub3_ofFn : ∀ {n : ℕ} (h : Fin n → ℤ),
    listShiftSub3 (List.ofFn h) = l1Norm (fun v ↦ h v - 3)
  | 0, h => by simp [listShiftSub3, l1Norm]
  | n + 1, h => by
    rw [listShiftSub3, List.ofFn_succ, List.map_cons, List.sum_cons, l1Norm_def, Fin.sum_univ_succ,
      ← l1Norm_def, ← listShiftSub3_ofFn]
    rfl

private lemma listShiftAdd3_ofFn : ∀ {n : ℕ} (h : Fin n → ℤ),
    listShiftAdd3 (List.ofFn h) = l1Norm (fun v ↦ h v + 3)
  | 0, h => by simp [listShiftAdd3, l1Norm]
  | n + 1, h => by
    rw [listShiftAdd3, List.ofFn_succ, List.map_cons, List.sum_cons, l1Norm_def, Fin.sum_univ_succ,
      ← l1Norm_def, ← listShiftAdd3_ofFn]
    rfl

private lemma isBalancedList_ofFn {n : ℕ} {G : SimpleGraph (Fin n)} {h : Fin n → ℤ}
    (hh : IsBalanced G h) : isBalancedList (List.ofFn h) = true := by
  rw [isBalancedList, decide_eq_true_eq, listL1Norm_ofFn, listShiftSub3_ofFn, listShiftAdd3_ofFn]
  have hsub := hh.2 (-1)
  have hadd := hh.2 1
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at hsub
  simp only [mul_one] at hadd
  exact ⟨hsub, hadd⟩

private def rootChoices : List ℤ := [-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5]

private def stepChoices : List ℤ := [-1, 0, 1]

private def checkFromPrefix (parent : ℕ → ℕ) (D : ℕ) : ℕ → List ℤ → Bool
  | 0, xs => !isBalancedList xs || decide (listL1Norm xs ≤ D)
  | rem + 1, xs =>
    let idx := xs.length
    stepChoices.all fun d ↦
      checkFromPrefix parent D rem (xs ++ [xs.getD (parent idx) 0 + d])

private def checkAllLabelings (parent : ℕ → ℕ) (n D : ℕ) : Bool :=
  match n with
  | 0 => true
  | m + 1 => rootChoices.all fun x ↦ checkFromPrefix parent D m [x]

private lemma mem_rootChoices_of_abs_le_five {x : ℤ} (hx : |x| ≤ 5) : x ∈ rootChoices := by
  have hlo : -5 ≤ x := (abs_le.mp hx).1
  have hhi : x ≤ 5 := (abs_le.mp hx).2
  interval_cases x <;> decide

private lemma mem_stepChoices_of_abs_le_one {d : ℤ} (hd : |d| ≤ 1) : d ∈ stepChoices := by
  have hlo : -1 ≤ d := (abs_le.mp hd).1
  have hhi : d ≤ 1 := (abs_le.mp hd).2
  interval_cases d <;> decide

private lemma checkFromPrefix_sound {n D : ℕ} {G : SimpleGraph (Fin n)}
    (parent : ℕ → ℕ) (hparent_lt : ∀ k : ℕ, 1 ≤ k → k < n → parent k < k)
    (hparent_adj : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      G.Adj ⟨parent k, by have := hparent_lt k hk1 hkn; omega⟩ ⟨k, hkn⟩)
    {h : Fin n → ℤ} (hh : IsBalanced G h) :
    ∀ (rem m : ℕ), 1 ≤ m → ∀ (hsum : m + rem = n),
      checkFromPrefix parent D rem (List.ofFn (fun i : Fin m ↦ h ⟨i.1, by omega⟩)) = true →
      listL1Norm (List.ofFn h) ≤ D
  | 0, m, _, hsum, hchk => by
    subst hsum
    have hchk' : checkFromPrefix parent D 0 (List.ofFn h) = true := by
      convert hchk using 2
    simp only [checkFromPrefix, Bool.or_eq_true, Bool.not_eq_true', isBalancedList_ofFn hh,
      decide_eq_true_eq] at hchk'
    exact hchk'.resolve_left (by decide)
  | rem + 1, m, hm1, hsum, hchk => by
    simp only [checkFromPrefix, List.length_ofFn, List.all_eq_true] at hchk
    have hp_lt : parent m < m := hparent_lt m hm1 (by omega)
    let d : ℤ := h ⟨m, by omega⟩ - h ⟨parent m, by omega⟩
    have hd_abs : |d| ≤ 1 := by
      rw [abs_sub_comm]
      exact hh.1 (hparent_adj m hm1 (by omega))
    have hstep := hchk d (mem_stepChoices_of_abs_le_one hd_abs)
    let xs := List.ofFn (fun i : Fin m ↦ h ⟨i.1, by omega⟩)
    have hget : xs.getD (parent m) 0 = h ⟨parent m, by omega⟩ := by
      simp [xs, List.getD_eq_getElem?_getD, hp_lt]
    have hxs_ext : xs ++ [xs.getD (parent m) 0 + d] =
        List.ofFn (fun i : Fin (m + 1) ↦ h ⟨i.1, by omega⟩) := by
      rw [hget, show h ⟨parent m, by omega⟩ + d = h ⟨m, by omega⟩ by dsimp [d]; ring]
      rw [List.ofFn_succ_last]
      rfl
    rw [hxs_ext] at hstep
    exact checkFromPrefix_sound parent hparent_lt hparent_adj hh rem (m + 1)
      (by omega) (by omega) hstep

private lemma diam_eq_of_fin_tree {n D : ℕ} [NeZero n] (hn : n ≤ 6)
    (G : SimpleGraph (Fin n)) (hT : G.IsTree)
    (h₀ : Fin n → ℤ) (hh₀ : IsBalanced G h₀) (hnorm₀ : l1Norm h₀ = D)
    (parent : ℕ → ℕ) (hparent_lt : ∀ k : ℕ, 1 ≤ k → k < n → parent k < k)
    (hparent_adj : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      G.Adj ⟨parent k, by have := hparent_lt k hk1 hkn; omega⟩ ⟨k, hkn⟩)
    (hcheck : checkAllLabelings parent n D = true) :
    (threeColoringGraph G).diam = D := by
  apply le_antisymm
  · obtain ⟨h, hh, hdiam⟩ := exists_isBalanced_l1Norm_eq_diam hT
    rw [← hdiam, ← listL1Norm_ofFn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp only [checkAllLabelings, List.all_eq_true] at hcheck
    have hcard : Fintype.card (Fin (m + 1)) ≤ 6 := by simpa using hn
    have hroot : |h ⟨0, by omega⟩| ≤ 5 :=
      abs_le_five_of_isBalanced hT.connected hcard hh ⟨0, by omega⟩
    have h0 := hcheck (h ⟨0, by omega⟩) (mem_rootChoices_of_abs_le_five hroot)
    have hlist0 : ([h ⟨0, by omega⟩] : List ℤ) =
        List.ofFn (fun i : Fin 1 ↦ h ⟨i.1, by omega⟩) := by
      rw [List.ofFn_succ, List.ofFn_zero]
      rfl
    rw [hlist0] at h0
    exact checkFromPrefix_sound parent hparent_lt hparent_adj hh m 1 le_rfl (by omega) h0
  · exact hnorm₀ ▸ l1Norm_le_diam_of_isBalanced hT hh₀

end FiniteTreeDiameterChecker

section DisplayedBalancedLabelings

/-- Optimal balanced labeling displayed for $P_1$ in Appendix A. -/
def path1Labeling : Fin 1 → ℤ := ![1]

/-- Optimal balanced labeling displayed for $P_2$ in Appendix A. -/
def path2Labeling : Fin 2 → ℤ := ![1, 2]

/-- Optimal balanced labeling displayed for $P_3$ in Appendix A. -/
def path3Labeling : Fin 3 → ℤ := ![1, 1, 2]

/-- Optimal balanced labeling displayed for $P_4$ in Appendix A. -/
def path4Labeling : Fin 4 → ℤ := ![1, 1, 2, 2]

/-- Optimal balanced labeling displayed for $K_{1,3}$ in Appendix A. -/
def star4Labeling : Fin 4 → ℤ := ![1, 1, 2, 2]

/-- Optimal balanced labeling displayed for $P_5$ in Appendix A. -/
def path5Labeling : Fin 5 → ℤ := ![1, 1, 1, 2, 2]

/-- Optimal balanced labeling displayed for $K_{1,4}$ in Appendix A. -/
def star5Labeling : Fin 5 → ℤ := ![1, 1, 1, 2, 2]

/-- Optimal balanced labeling displayed for the 5-vertex caterpillar in Appendix A. -/
def caterpillar5Labeling : Fin 5 → ℤ := ![1, 1, 1, 2, 2]

/-- Optimal balanced labeling displayed for $P_6$ in Appendix A. -/
def path6Labeling : Fin 6 → ℤ := ![-1, 0, 1, 2, 3, 4]

/-- Optimal balanced labeling displayed for the 6-vertex caterpillar in Appendix A. -/
def caterpillar6Labeling : Fin 6 → ℤ := ![0, 1, 2, 3, 4, 0]

/-- Optimal balanced labeling displayed for the double star $S(2, 2)$ in Appendix A. -/
def doubleStar22Labeling : Option (Fin 2) ⊕ Option (Fin 2) → ℤ
  | .inl none => 1
  | .inl (some _) => 1
  | .inr none => 2
  | .inr (some _) => 2

/-- Optimal balanced labeling displayed for the double star $S(1, 3)$ in Appendix A. -/
def doubleStar13Labeling : Option (Fin 1) ⊕ Option (Fin 3) → ℤ
  | .inl none => 1
  | .inl (some _) => 2
  | .inr none => 1
  | .inr (some 0) => 1
  | .inr (some _) => 2

/-- Optimal balanced labeling displayed for $K_{1,5}$ in Appendix A. -/
def star6Labeling : Fin 6 → ℤ := ![1, 2, 1, 2, 1, 2]

/-- Optimal balanced labeling displayed for the 6-vertex spider in Appendix A. -/
def spider6Labeling : Fin 6 → ℤ := ![2, 2, 1, 1, 2, 1]

private instance instDecidableIsLabeling {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : V → ℤ) : Decidable (IsLabeling G h) :=
  decidable_of_iff (∀ u v : V, G.Adj u v → |h u - h v| ≤ 1) Iff.rfl

/-- `doubleStar22Labeling` has $L_1$-norm `9`. -/
lemma l1Norm_doubleStar22Labeling : l1Norm doubleStar22Labeling = 9 := by
  decide

/-- `doubleStar22Labeling` is a balanced labeling of $S(2, 2)$ with $L_1$-norm `9`. -/
lemma isBalanced_doubleStar22Labeling :
    IsBalanced (SimpleGraph.doubleStar 2 2) doubleStar22Labeling :=
  isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)

/-- `doubleStar13Labeling` has $L_1$-norm `9`. -/
lemma l1Norm_doubleStar13Labeling : l1Norm doubleStar13Labeling = 9 := by
  decide

/-- `doubleStar13Labeling` is a balanced labeling of $S(1, 3)$ with $L_1$-norm `9`. -/
lemma isBalanced_doubleStar13Labeling :
    IsBalanced (SimpleGraph.doubleStar 1 3) doubleStar13Labeling :=
  isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)

end DisplayedBalancedLabelings

section SmallTreeDiameters

/-- The 3-coloring diameter of $P_1$ is `1`. -/
theorem diam_threeColoringGraph_pathGraph_one :
    (threeColoringGraph (SimpleGraph.pathGraph 1)).diam = 1 := by
  have hT : (SimpleGraph.pathGraph 1).IsTree :=
    isTree_of_fin _ (fun v ↦ (connected_pathGraph_add_one 0).preconnected 0 v) (by decide)
  exact diam_eq_of_fin_tree (by omega) _ hT path1Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun _ ↦ 0) (fun k hk1 hkn ↦ by omega) (fun k hk1 hkn ↦ by omega) (by decide)

/-- The 3-coloring diameter of $P_2$ is `3`. -/
theorem diam_threeColoringGraph_pathGraph_two :
    (threeColoringGraph (SimpleGraph.pathGraph 2)).diam = 3 := by
  have hT : (SimpleGraph.pathGraph 2).IsTree :=
    isTree_of_fin _ (fun v ↦ (connected_pathGraph_add_one 1).preconnected 0 v) (by decide)
  exact diam_eq_of_fin_tree (by omega) _ hT path2Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ k - 1) (fun k hk1 hkn ↦ by omega)
    (fun k hk1 hkn ↦ by interval_cases k; decide +revert) (by decide)

/-- The 3-coloring diameter of $P_3$ is `4`. -/
theorem diam_threeColoringGraph_pathGraph_three :
    (threeColoringGraph (SimpleGraph.pathGraph 3)).diam = 4 := by
  have hT : (SimpleGraph.pathGraph 3).IsTree :=
    isTree_of_fin _ (fun v ↦ (connected_pathGraph_add_one 2).preconnected 0 v) (by decide)
  exact diam_eq_of_fin_tree (by omega) _ hT path3Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ k - 1) (fun k hk1 hkn ↦ by omega)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of $P_4$ is `6`. -/
theorem diam_threeColoringGraph_pathGraph_four :
    (threeColoringGraph (SimpleGraph.pathGraph 4)).diam = 6 := by
  have hT : (SimpleGraph.pathGraph 4).IsTree :=
    isTree_of_fin _ (fun v ↦ (connected_pathGraph_add_one 3).preconnected 0 v) (by decide)
  exact diam_eq_of_fin_tree (by omega) _ hT path4Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ k - 1) (fun k hk1 hkn ↦ by omega)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of the star $K_{1, 3}$ is `6`. -/
theorem diam_threeColoringGraph_starGraph_four :
    (threeColoringGraph (SimpleGraph.starGraph (0 : Fin 4))).diam = 6 :=
  diam_eq_of_fin_tree (by omega) _ (SimpleGraph.isTree_starGraph (0 : Fin 4)) star4Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun _ ↦ 0) (fun k hk1 hkn ↦ by omega)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of $P_5$ is `7`. -/
theorem diam_threeColoringGraph_pathGraph_five :
    (threeColoringGraph (SimpleGraph.pathGraph 5)).diam = 7 := by
  have hT : (SimpleGraph.pathGraph 5).IsTree :=
    isTree_of_fin _ (fun v ↦ (connected_pathGraph_add_one 4).preconnected 0 v) (by decide)
  exact diam_eq_of_fin_tree (by omega) _ hT path5Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ k - 1) (fun k hk1 hkn ↦ by omega)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of the star $K_{1, 4}$ is `7`. -/
theorem diam_threeColoringGraph_starGraph_five :
    (threeColoringGraph (SimpleGraph.starGraph (0 : Fin 5))).diam = 7 :=
  diam_eq_of_fin_tree (by omega) _ (SimpleGraph.isTree_starGraph (0 : Fin 5)) star5Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun _ ↦ 0) (fun k hk1 hkn ↦ by omega)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of the 5-vertex caterpillar `caterpillar5Graph` is `7`. -/
theorem diam_threeColoringGraph_caterpillar5Graph :
    (threeColoringGraph caterpillar5Graph).diam = 7 :=
  diam_eq_of_fin_tree (by omega) _ isTree_caterpillar5Graph caterpillar5Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ if k = 1 then 0 else if k = 4 then 2 else 1)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of $P_6$ is `11`. -/
theorem diam_threeColoringGraph_pathGraph_six :
    (threeColoringGraph (SimpleGraph.pathGraph 6)).diam = 11 := by
  have hT : (SimpleGraph.pathGraph 6).IsTree :=
    isTree_of_fin _ (fun v ↦ (connected_pathGraph_add_one 5).preconnected 0 v) (by decide)
  exact diam_eq_of_fin_tree (by omega) _ hT path6Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ k - 1) (fun k hk1 hkn ↦ by omega)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of the 6-vertex caterpillar `caterpillar6Graph` is `10`. -/
theorem diam_threeColoringGraph_caterpillar6Graph :
    (threeColoringGraph caterpillar6Graph).diam = 10 :=
  diam_eq_of_fin_tree (by omega) _ isTree_caterpillar6Graph caterpillar6Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ if k = 5 then 1 else k - 1)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

private def doubleStar22Fin6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1)
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

private instance instDecidableRelDS22Fin6Adj : DecidableRel doubleStar22Fin6.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def doubleStar22Iso : SimpleGraph.doubleStar 2 2 ≃g doubleStar22Fin6 where
  toFun
    | .inl none => 0
    | .inr none => 1
    | .inl (some 0) => 2
    | .inl (some 1) => 3
    | .inr (some 0) => 4
    | .inr (some 1) => 5
  invFun
    | 0 => .inl none
    | 1 => .inr none
    | 2 => .inl (some 0)
    | 3 => .inl (some 1)
    | 4 => .inr (some 0)
    | 5 => .inr (some 1)
  left_inv x := by
    rcases x with (none | i) | (none | j)
    · rfl
    · fin_cases i <;> rfl
    · rfl
    · fin_cases j <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with (none | i) | (none | j) <;>
      rcases y with (none | i') | (none | j') <;>
      try { fin_cases i } <;>
      try { fin_cases j } <;>
      try { fin_cases i' } <;>
      try { fin_cases j' } <;>
      decide +revert

/-- The 3-coloring diameter of the double star $S(2, 2)$ is `9`. -/
theorem diam_threeColoringGraph_doubleStar_two_two :
    (threeColoringGraph (SimpleGraph.doubleStar 2 2)).diam = 9 := by
  rw [diam_threeColoringGraph_congr doubleStar22Iso]
  have hT : doubleStar22Fin6.IsTree :=
    doubleStar22Iso.isTree_iff.mp (SimpleGraph.isTree_doubleStar 2 2)
  exact diam_eq_of_fin_tree (by omega) _ hT ![1, 2, 1, 1, 2, 2]
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ if k ≤ 3 then 0 else 1)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

private def doubleStar13Fin6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1)
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

private instance instDecidableRelDS13Fin6Adj : DecidableRel doubleStar13Fin6.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def doubleStar13Iso : SimpleGraph.doubleStar 1 3 ≃g doubleStar13Fin6 where
  toFun
    | .inl none => 0
    | .inr none => 1
    | .inl (some 0) => 2
    | .inr (some 0) => 3
    | .inr (some 1) => 4
    | .inr (some 2) => 5
  invFun
    | 0 => .inl none
    | 1 => .inr none
    | 2 => .inl (some 0)
    | 3 => .inr (some 0)
    | 4 => .inr (some 1)
    | 5 => .inr (some 2)
  left_inv x := by
    rcases x with (none | i) | (none | j)
    · rfl
    · fin_cases i; rfl
    · rfl
    · fin_cases j <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with (none | i) | (none | j) <;>
      rcases y with (none | i') | (none | j') <;>
      try { fin_cases i } <;>
      try { fin_cases j } <;>
      try { fin_cases i' } <;>
      try { fin_cases j' } <;>
      decide +revert

/-- The 3-coloring diameter of the double star $S(1, 3)$ is `9`. -/
theorem diam_threeColoringGraph_doubleStar_one_three :
    (threeColoringGraph (SimpleGraph.doubleStar 1 3)).diam = 9 := by
  rw [diam_threeColoringGraph_congr doubleStar13Iso]
  have hT : doubleStar13Fin6.IsTree :=
    doubleStar13Iso.isTree_iff.mp (SimpleGraph.isTree_doubleStar 1 3)
  exact diam_eq_of_fin_tree (by omega) _ hT ![1, 1, 2, 1, 2, 2]
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ if k ≤ 2 then 0 else 1)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of the star $K_{1, 5}$ is `9`. -/
theorem diam_threeColoringGraph_starGraph_six :
    (threeColoringGraph (SimpleGraph.starGraph (0 : Fin 6))).diam = 9 :=
  diam_eq_of_fin_tree (by omega) _ (SimpleGraph.isTree_starGraph (0 : Fin 6)) star6Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun _ ↦ 0) (fun k hk1 hkn ↦ by omega)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

/-- The 3-coloring diameter of the 6-vertex spider `spider6Graph` is `9`. -/
theorem diam_threeColoringGraph_spider6Graph :
    (threeColoringGraph spider6Graph).diam = 9 :=
  diam_eq_of_fin_tree (by omega) _ isTree_spider6Graph spider6Labeling
    (isBalanced_iff_le_sub_three_and_add_three.mpr (by decide)) (by decide)
    (fun k ↦ if k = 2 then 1 else if k = 4 then 3 else 0)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert)
    (fun k hk1 hkn ↦ by interval_cases k <;> decide +revert) (by decide)

end SmallTreeDiameters

end Papers.arxiv_2512_03789
