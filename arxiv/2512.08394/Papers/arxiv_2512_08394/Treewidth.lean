module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Balada Gaggioli, Didier Henrion,
   Milan Korda, "Global optimization of low-rank polynomials", arXiv:2512.08394,
   https://arxiv.org/abs/2512.08394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.BipartiteTreewidth
public import PaperLib.Optimization.SumOfSquares.SparsePutinar
public import «Papers».arxiv_2512_08394.Defs

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Variable Interaction Graph $G_{r,n}$ and Exact Treewidth Formula

This module formalizes Definition 3.1 and Theorem 3.3 (`\label{TW}`) from *Global optimization of
low-rank polynomials* (`arXiv:2512.08394`, Section 3.3 and Appendices A–C):

1. **Correlative sparsity graph `lowRankGraph r n` ($G_{r,n}$)**: the simple graph on
   `LiftedVar r n = Fin n ⊕ (Fin r × Fin n)` connecting two distinct variables whenever they
   co-occur in one of the lifted constraints `h_{l,i}(t, x_i) = 0` or `g_j(x_j) ≥ 0`.
2. **Upper bounds on treewidth (`hasTreewidthLe_lowRankGraph_add_one` and
   `hasTreewidthLe_lowRankGraph_n`)**:
   - Column-by-column elimination decomposition along a path of `n * (r + 1)` bags of size at
     most `r + 2`, establishing `(lowRankGraph r n).HasTreewidthLe (r + 1)` and a valid
     `IsCorrelativeSparsityDecomp` for all `r, n`.
   - Row-by-row elimination comb-tree decomposition with bags of size at most `n + 1`,
     establishing `(lowRankGraph r n).HasTreewidthLe n`.
3. **Lower bounds via graph minors (`isMinor_completeBipartiteGraph_lowRankGraph` and
   `isMinor_completeGraph_lowRankGraph`)**:
   - Contracting the `r` rows `{t_{l,i} | i : Fin n}` yields a `K_{n,r}` minor (Appendix B),
     giving `min n r ≤ (lowRankGraph r n).treewidth` for `1 ≤ n`.
   - When `1 ≤ r` and `r + 1 ≤ n`, constructing `r + 2` pairwise disjoint connected branch sets
    across columns `0, …, r` exhibits a `K_{r+2}` minor, giving
    `r + 1 ≤ (lowRankGraph r n).treewidth`.
4. **Exact treewidth (`treewidth_lowRankGraph`, Theorem 3.3)**:
   `(lowRankGraph r n).treewidth = min n (r + 1)` for all `1 ≤ r` and `n : ℕ`.

## Main declarations

- `Papers.«arxiv-2512.08394».lowRankAdj`, `Papers.«arxiv-2512.08394».lowRankGraph`.
- `Papers.«arxiv-2512.08394».hasTreewidthLe_lowRankGraph_add_one`,
  `Papers.«arxiv-2512.08394».hasTreewidthLe_lowRankGraph_n`.
- `Papers.«arxiv-2512.08394».isMinor_completeBipartiteGraph_lowRankGraph`,
  `Papers.«arxiv-2512.08394».isMinor_completeGraph_lowRankGraph`.
- `Papers.«arxiv-2512.08394».treewidth_lowRankGraph`,
  `Papers.«arxiv-2512.08394».treewidth_lowRankGraph_zero`.

## Source correspondence

Corresponds to `Full_draft.tex` (`arXiv:2512.08394`):
- Section 3 (`Definition 3.1`, `lines 318–320`): `lowRankAdj`, `lowRankAdj_xVar_tVar_self`,
  `lowRankGraph`, `adj_lowRankGraph_of_mem_vars_lrLiftEq`.
- Section 3.4 (`Theorem 3.3`, `\label{TW}`, `lines 551–581`) and Appendices A–C (`\label{PEO}`,
  `\label{Bipartite}`, `\label{separator}`, `lines 886–1161`): `columnBag`,
  `card_columnBag_le`, `hasTreewidthLe_lowRankGraph_add_one`, `hasTreewidthLe_lowRankGraph_n`,
  `isMinor_completeBipartiteGraph_lowRankGraph`, `isMinor_completeGraph_lowRankGraph`,
  `treewidth_lowRankGraph`, `treewidth_lowRankGraph_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2512_08394

open SimpleGraph Optimization.SumOfSquares

/-! ### Definition 3.1: Correlative Sparsity Graph $G_{r,n}$ -/

section LowRankGraph

/-- Adjacency predicate for the correlative sparsity graph `G_{r,n}` on `LiftedVar r n`:
- `xVar i` and `tVar l j` (and symmetrically) are adjacent iff `j.val = i.val` (co-occurring in
  `h_{l,i}`) or `j.val + 1 = i.val` (co-occurring in `h_{l,i}` for `i ≥ 1`).
- `tVar l i` and `tVar l' j` are adjacent iff `l = l'` and `|i.val - j.val| = 1` (co-occurring
  in `h_{l, max i j}`).
- Two `xVar` vertices are never adjacent because every `g_j(x_j)` and `h_{l,i}(t, x_i)` involves
  at most one original variable `x_i`. -/
def lowRankAdj (r n : ℕ) : LiftedVar r n → LiftedVar r n → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr (_, j) => j.val = i.val ∨ j.val + 1 = i.val
  | .inr (_, j), .inl i => j.val = i.val ∨ j.val + 1 = i.val
  | .inr (l, i), .inr (l', j) => l = l' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- Every original variable `x_i` satisfies `lowRankAdj` with its lifting variable `t_{l,i}`. -/
theorem lowRankAdj_xVar_tVar_self {r n : ℕ} (i : Fin n) (l : Fin r) :
    lowRankAdj r n (xVar i) (tVar l i) :=
  Or.inl rfl

/-- **Definition 3.1**: the variable interaction (correlative sparsity) graph `G_{r,n}` of the
lifted low-rank polynomial optimization problem. -/
def lowRankGraph (r n : ℕ) : SimpleGraph (LiftedVar r n) where
  Adj := lowRankAdj r n
  symm := ⟨fun u v h ↦ by
    cases u with
    | inl i =>
      cases v with
      | inl j => exact h
      | inr lj => exact h
    | inr li =>
      rcases li with ⟨l, i⟩
      cases v with
      | inl j => exact h
      | inr l'j =>
        rcases l'j with ⟨l', j⟩
        exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => exact h
    | inr li =>
      rcases li with ⟨l, i⟩
      simp only [lowRankAdj] at h
      omega⟩

@[simp] theorem lowRankGraph_adj_xVar_xVar {r n : ℕ} (i j : Fin n) :
    ¬ (lowRankGraph r n).Adj (xVar i) (xVar j) := by
  simp [lowRankGraph, xVar, lowRankAdj]

@[simp] theorem lowRankGraph_adj_xVar_tVar_iff {r n : ℕ} (i : Fin n) (l : Fin r) (j : Fin n) :
    (lowRankGraph r n).Adj (xVar i) (tVar l j) ↔ j.val = i.val ∨ j.val + 1 = i.val := by
  simp [lowRankGraph, xVar, tVar, lowRankAdj]

@[simp] theorem lowRankGraph_adj_tVar_xVar_iff {r n : ℕ} (l : Fin r) (j i : Fin n) :
    (lowRankGraph r n).Adj (tVar l j) (xVar i) ↔ j.val = i.val ∨ j.val + 1 = i.val := by
  simp [lowRankGraph, xVar, tVar, lowRankAdj]

@[simp] theorem lowRankGraph_adj_tVar_tVar_iff {r n : ℕ} (l l' : Fin r) (i j : Fin n) :
    (lowRankGraph r n).Adj (tVar l i) (tVar l' j) ↔
      l = l' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  simp [lowRankGraph, tVar, lowRankAdj]

/-- Any two distinct variables appearing in the polynomial `lrLiftEq fFactors l i` (`h_{l,i}`)
are connected by an edge in `lowRankGraph r n` (`Definition 3.1`, `Full_draft.tex:318`). -/
theorem adj_lowRankGraph_of_mem_vars_lrLiftEq {r n : ℕ}
    (fFactors : Fin r → Fin n → Polynomial ℝ) (l : Fin r) (i : Fin n)
    {u v : LiftedVar r n} (hu : u ∈ (lrLiftEq fFactors l i).vars)
    (hv : v ∈ (lrLiftEq fFactors l i).vars) (huv : u ≠ v) :
    (lowRankGraph r n).Adj u v := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    let S : Set (LiftedVar r n) := {tVar l ⟨0, hk⟩, xVar ⟨0, hk⟩}
    have hsub : ((lrLiftEq fFactors l ⟨0, hk⟩).vars : Set (LiftedVar r n)) ⊆ S := by
      rw [MvPolynomial.coe_vars_subset_iff]
      refine ⟨MvPolynomial.X ⟨tVar l ⟨0, hk⟩, Or.inl rfl⟩ -
        Polynomial.aeval (MvPolynomial.X ⟨xVar ⟨0, hk⟩, Or.inr rfl⟩) (fFactors l ⟨0, hk⟩), ?_⟩
      simp [lrLiftEq_zero, univarLift_def]
    rcases hsub hu with rfl | rfl
    · rcases hsub hv with rfl | rfl
      · exact absurd rfl huv
      · rw [lowRankGraph_adj_tVar_xVar_iff]
        exact Or.inl rfl
    · rcases hsub hv with rfl | rfl
      · rw [lowRankGraph_adj_xVar_tVar_iff]
        exact Or.inl rfl
      · exact absurd rfl huv
  | succ k =>
    let kp : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let ks : Fin n := ⟨k + 1, hk⟩
    let S : Set (LiftedVar r n) := {tVar l ks, tVar l kp, xVar ks}
    have hsub : ((lrLiftEq fFactors l ks).vars : Set (LiftedVar r n)) ⊆ S := by
      rw [MvPolynomial.coe_vars_subset_iff]
      refine ⟨MvPolynomial.X ⟨tVar l ks, Or.inl rfl⟩ -
        MvPolynomial.X ⟨tVar l kp, Or.inr (Or.inl rfl)⟩ *
          Polynomial.aeval (MvPolynomial.X ⟨xVar ks, Or.inr (Or.inr rfl)⟩)
            (fFactors l ks), ?_⟩
      simp [ks, kp, lrLiftEq_succ, univarLift_def]
    rcases hsub hu with rfl | rfl | rfl
    · rcases hsub hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · rw [lowRankGraph_adj_tVar_tVar_iff]
        exact ⟨rfl, Or.inr rfl⟩
      · rw [lowRankGraph_adj_tVar_xVar_iff]
        exact Or.inl rfl
    · rcases hsub hv with rfl | rfl | rfl
      · rw [lowRankGraph_adj_tVar_tVar_iff]
        exact ⟨rfl, Or.inl rfl⟩
      · exact absurd rfl huv
      · rw [lowRankGraph_adj_tVar_xVar_iff]
        exact Or.inr rfl
    · rcases hsub hv with rfl | rfl | rfl
      · rw [lowRankGraph_adj_xVar_tVar_iff]
        exact Or.inl rfl
      · rw [lowRankGraph_adj_xVar_tVar_iff]
        exact Or.inr rfl
      · exact absurd rfl huv

end LowRankGraph

/-! ### Helper: Connectedness of Intervals in `pathGraph` -/

section PathIntervals

private lemma isTree_pathGraph_of_pos {N : ℕ} (hN : 0 < N) : (pathGraph N).IsTree := by
  rcases N with _ | k
  · omega
  · exact isTree_pathGraph_add_one k

private lemma reachable_induce_Icc_pathGraph_of_le {N : ℕ} (a b : Fin N)
    {u v : Fin N} (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b) (huv : u ≤ v) :
    ((pathGraph N).induce {t : Fin N | a ≤ t ∧ t ≤ b}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hwalk : ∀ (d : ℕ) (w : Fin N) (hw : a ≤ w ∧ w ≤ b),
      w.val = u.val + d →
      ((pathGraph N).induce {t : Fin N | a ≤ t ∧ t ≤ b}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro d
    induction d with
    | zero =>
      intro w hw hval
      have heq : u = w := Fin.ext (by omega)
      subst heq
      exact Reachable.refl _
    | succ d ih =>
      intro w hw hval
      have hw_lt : w.val < N := w.isLt
      have hw_prev_lt : w.val - 1 < N := by omega
      let wprev : Fin N := ⟨w.val - 1, hw_prev_lt⟩
      have hwprev : a ≤ wprev ∧ wprev ≤ b := by
        refine ⟨?_, ?_⟩
        · change a.val ≤ w.val - 1
          have ha : a.val ≤ u.val := hu.1
          omega
        · change w.val - 1 ≤ b.val
          have hb : w.val ≤ b.val := hw.2
          omega
      have hadj : ((pathGraph N).induce {t : Fin N | a ≤ t ∧ t ≤ b}).Adj
          ⟨wprev, hwprev⟩ ⟨w, hw⟩ := by
        change (pathGraph N).Adj wprev w
        rw [pathGraph_adj]
        left
        dsimp [wprev]
        omega
      have hwprev_val : wprev.val = u.val + d := by
        dsimp [wprev]
        omega
      exact (ih wprev hwprev hwprev_val).trans (Adj.reachable hadj)
  have huv' : u.val ≤ v.val := huv
  exact hwalk (v.val - u.val) v hv (by omega)

private lemma preconnected_induce_Icc_pathGraph {N : ℕ} (a b : Fin N) :
    ((pathGraph N).induce {t : Fin N | a ≤ t ∧ t ≤ b}).Preconnected := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  rcases le_total u v with huv | hvu
  · exact reachable_induce_Icc_pathGraph_of_le a b hu hv huv
  · exact (reachable_induce_Icc_pathGraph_of_le a b hv hu hvu).symm

end PathIntervals

/-! ### Upper Bound 1: Column-by-Column Decomposition (`tw(G_{r,n}) ≤ r + 1`) -/

section ColumnUpperBound

/-- Lexicographic path bag `(i, s)` for `i : Fin n` and `s : Fin (r + 1)`:
- At `i = 0`, `{x_0} ∪ {t_{l, 0} | l : Fin r}` (size `r + 1`).
- At `i ≥ 1`, `{x_i} ∪ {t_{l, i - 1} | s ≤ l} ∪ {t_{l, i} | l ≤ s}` (size at most `r + 2`). -/
def columnBag (r n : ℕ) (p : Fin n × Fin (r + 1)) : Finset (LiftedVar r n) :=
  let i := p.1
  let s := p.2
  if hi0 : i.val = 0 then
    insert (xVar i) (Finset.univ.image fun l : Fin r ↦ tVar l i)
  else
    let iprev : Fin n := ⟨i.val - 1, by omega⟩
    insert (xVar i)
      ((Finset.univ.filter fun l : Fin r ↦ s.val ≤ l.val).image (fun l ↦ tVar l iprev) ∪
       (Finset.univ.filter fun l : Fin r ↦ l.val ≤ s.val).image (fun l ↦ tVar l i))

private lemma mem_columnBag_iff {r n : ℕ} (p : Fin n × Fin (r + 1)) (v : LiftedVar r n) :
    v ∈ columnBag r n p ↔
      match v with
      | .inl j => j = p.1
      | .inr (l, j) =>
          (p.1.val = 0 ∧ j = p.1) ∨
          (p.1.val ≠ 0 ∧
            ((p.2.val ≤ l.val ∧ j.val + 1 = p.1.val) ∨
             (l.val ≤ p.2.val ∧ j = p.1))) := by
  rcases p with ⟨i, s⟩
  dsimp only [columnBag]
  split_ifs with hi0
  · cases v with
    | inl j =>
      simp [xVar, tVar]
    | inr lj =>
      rcases lj with ⟨l, j⟩
      simp only [xVar, tVar, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_univ,
        true_and, Sum.inr.injEq, Prod.mk.injEq, false_or, hi0, ne_eq, not_true_eq_false, false_and,
        or_false]
      constructor
      · rintro ⟨l', rfl, rfl⟩
        rfl
      · rintro ⟨_, rfl⟩
        exact ⟨l, rfl, rfl⟩
  · cases v with
    | inl j =>
      simp [xVar, tVar]
    | inr lj =>
      rcases lj with ⟨l, j⟩
      simp only [xVar, tVar, Finset.mem_insert, reduceCtorEq, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq, false_or, hi0,
        ne_eq, not_false_eq_true, false_and]
      constructor
      · rintro (⟨l', hsl, rfl, rfl⟩ | ⟨l', hls, rfl, rfl⟩)
        · refine Or.inl ⟨hsl, ?_⟩
          dsimp
          omega
        · exact Or.inr ⟨hls, rfl⟩
      · rintro (⟨hsl, hj⟩ | ⟨hls, rfl⟩)
        · refine Or.inl ⟨l, hsl, rfl, Fin.ext ?_⟩
          dsimp
          omega
        · exact Or.inr ⟨l, hls, rfl, rfl⟩

/-- Each column-elimination bag `columnBag r n p` has cardinality at most `r + 2`. -/
theorem card_columnBag_le {r n : ℕ} (p : Fin n × Fin (r + 1)) :
    (columnBag r n p).card ≤ r + 2 := by
  rcases p with ⟨i, s⟩
  dsimp only [columnBag]
  split_ifs with hi0
  · calc (insert (xVar i) (Finset.univ.image fun l : Fin r ↦ tVar l i)).card
        ≤ (Finset.univ.image fun l : Fin r ↦ tVar l i).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin r)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = r + 1 := by simp
      _ ≤ r + 2 := by omega
  · have hi_lt : i.val < n := i.isLt
    have hi_prev_lt : i.val - 1 < n := by omega
    set A := (Finset.univ.filter fun l : Fin r ↦ s.val ≤ l.val).image
      (fun l ↦ tVar l ⟨i.val - 1, hi_prev_lt⟩)
    set B := (Finset.univ.filter fun l : Fin r ↦ l.val ≤ s.val).image (fun l ↦ tVar l i)
    have hA : A.card ≤ r - s.val := by
      refine Finset.card_image_le.trans ?_
      have hle : (Finset.univ.filter fun l : Fin r ↦ s.val ≤ l.val).card ≤
          (Finset.Ico s.val r).card :=
        Finset.card_le_card_of_injOn (fun l : Fin r ↦ l.val)
          (fun l hl ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩)
          (fun (l₁ : Fin r) _ (l₂ : Fin r) _ h ↦ Fin.ext h)
      exact hle.trans (Nat.card_Ico _ _).le
    have hB : B.card ≤ s.val + 1 := by
      refine Finset.card_image_le.trans ?_
      have hle : (Finset.univ.filter fun l : Fin r ↦ l.val ≤ s.val).card ≤
          (Finset.range (s.val + 1)).card :=
        Finset.card_le_card_of_injOn (fun l : Fin r ↦ l.val)
          (fun l hl ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hl).2))
          (fun (l₁ : Fin r) _ (l₂ : Fin r) _ h ↦ Fin.ext h)
      exact hle.trans (Finset.card_range _).le
    have hs_le : s.val ≤ r := Nat.le_of_lt_succ s.isLt
    calc (insert (xVar i) (A ∪ B)).card
        ≤ (A ∪ B).card + 1 := Finset.card_insert_le _ _
      _ ≤ A.card + B.card + 1 := Nat.add_le_add_right (Finset.card_union_le A B) 1
      _ ≤ (r - s.val) + (s.val + 1) + 1 := by omega
      _ = r + 2 := by omega

/-- Linearization of `Fin n × Fin (r + 1)` into `Fin (n * (r + 1))` ordered lexicographically. -/
private def lexIndex {r n : ℕ} (p : Fin n × Fin (r + 1)) : Fin (n * (r + 1)) :=
  ⟨p.1.val * (r + 1) + p.2.val, by
    have hi : p.1.val + 1 ≤ n := p.1.isLt
    have hs : p.2.val < r + 1 := p.2.isLt
    nlinarith⟩

private def unlexIndex (r n : ℕ) (t : Fin (n * (r + 1))) : Fin n × Fin (r + 1) :=
  (⟨t.val / (r + 1), Nat.div_lt_of_lt_mul (by linarith [t.isLt, Nat.mul_comm n (r + 1)])⟩,
   ⟨t.val % (r + 1), Nat.mod_lt t.val (Nat.succ_pos r)⟩)

private lemma unlexIndex_lexIndex {r n : ℕ} (p : Fin n × Fin (r + 1)) :
    unlexIndex r n (lexIndex p) = p := by
  ext
  · simp only [unlexIndex, lexIndex]
    rw [Nat.mul_comm p.1.val (r + 1), Nat.mul_add_div (Nat.succ_pos r),
      Nat.div_eq_of_lt p.2.isLt, add_zero]
  · simp only [unlexIndex, lexIndex]
    rw [Nat.mul_comm p.1.val (r + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

private lemma lexIndex_unlexIndex {r n : ℕ} (t : Fin (n * (r + 1))) :
    lexIndex (unlexIndex r n t) = t := by
  ext
  simp only [lexIndex, unlexIndex]
  rw [Nat.mul_comm (t.val / (r + 1)) (r + 1)]
  exact Nat.div_add_mod t.val (r + 1)

private lemma lexIndex_le_iff {r n : ℕ} (p q : Fin n × Fin (r + 1)) :
    lexIndex p ≤ lexIndex q ↔
      p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ p.2.val ≤ q.2.val) := by
  simp only [Fin.le_def, lexIndex]
  have hp2 : p.2.val < r + 1 := p.2.isLt
  have hq2 : q.2.val < r + 1 := q.2.isLt
  constructor
  · intro h
    by_cases h1 : p.1.val < q.1.val
    · exact Or.inl h1
    · have heq : p.1.val = q.1.val := by nlinarith
      exact Or.inr ⟨heq, by nlinarith⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · nlinarith
    · nlinarith

private def liftedVarZeroElim {r : ℕ} {α : Sort*} : LiftedVar r 0 → α
  | .inl i => Fin.elim0 i
  | .inr (_, i) => Fin.elim0 i

/-- **Theorem 3.3 Upper Bound 1**: for every `r, n : ℕ`, `lowRankGraph r n` admits a tree
decomposition of width at most `r + 1` (maximal bag size at most `r + 2`). -/
theorem hasTreewidthLe_lowRankGraph_add_one (r n : ℕ) :
    (lowRankGraph r n).HasTreewidthLe (r + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, pathGraph 1, fun _ ↦ ∅, ⟨isTree_pathGraph_of_pos Nat.one_pos, ?_, ?_, ?_⟩, ?_⟩
    · ext v
      exact liftedVarZeroElim v
    · intro u
      exact liftedVarZeroElim u
    · intro v
      exact liftedVarZeroElim v
    · intro _
      simp
  · let N := n * (r + 1)
    have hN : 0 < N := Nat.mul_pos hn (Nat.succ_pos r)
    let bag : Fin N → Finset (LiftedVar r n) := fun t ↦ columnBag r n (unlexIndex r n t)
    have hmem_lex : ∀ (p : Fin n × Fin (r + 1)) (v : LiftedVar r n),
        v ∈ (bag (lexIndex p) : Set (LiftedVar r n)) ↔ v ∈ columnBag r n p := fun p v ↦ by
      simp only [Finset.mem_coe, bag, unlexIndex_lexIndex]
    refine ⟨N, pathGraph N, fun t ↦ (bag t : Set (LiftedVar r n)),
      ⟨isTree_pathGraph_of_pos hN, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases v with
      | inl i =>
        refine ⟨lexIndex (i, ⟨0, Nat.succ_pos r⟩), ?_⟩
        rw [hmem_lex, mem_columnBag_iff]
      | inr lj =>
        rcases lj with ⟨l, j⟩
        refine ⟨lexIndex (j, ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩), ?_⟩
        rw [hmem_lex, mem_columnBag_iff]
        by_cases hj0 : j.val = 0
        · exact Or.inl ⟨hj0, rfl⟩
        · exact Or.inr ⟨hj0, Or.inr ⟨le_rfl, rfl⟩⟩
    · intro u v hadj
      cases u with
      | inl i =>
        cases v with
        | inl j => exact absurd hadj (lowRankGraph_adj_xVar_xVar i j)
        | inr lj =>
          rcases lj with ⟨l, j⟩
          rw [lowRankGraph_adj_xVar_tVar_iff] at hadj
          rcases hadj with hji | hji
          · refine ⟨lexIndex (i, ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩), ?_, ?_⟩
            · rw [hmem_lex, mem_columnBag_iff]
            · rw [hmem_lex, mem_columnBag_iff]
              by_cases hi0 : i.val = 0
              · exact Or.inl ⟨hi0, Fin.ext hji⟩
              · exact Or.inr ⟨hi0, Or.inr ⟨le_rfl, Fin.ext hji⟩⟩
          · have hi0 : i.val ≠ 0 := by omega
            refine ⟨lexIndex (i, ⟨0, Nat.succ_pos r⟩), ?_, ?_⟩
            · rw [hmem_lex, mem_columnBag_iff]
            · rw [hmem_lex, mem_columnBag_iff]
              exact Or.inr ⟨hi0, Or.inl ⟨Nat.zero_le _, hji⟩⟩
      | inr li =>
        rcases li with ⟨l, i⟩
        cases v with
        | inl j =>
          rw [lowRankGraph_adj_tVar_xVar_iff] at hadj
          rcases hadj with hij | hij
          · refine ⟨lexIndex (j, ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩), ?_, ?_⟩
            · rw [hmem_lex, mem_columnBag_iff]
              by_cases hj0 : j.val = 0
              · exact Or.inl ⟨hj0, Fin.ext hij⟩
              · exact Or.inr ⟨hj0, Or.inr ⟨le_rfl, Fin.ext hij⟩⟩
            · rw [hmem_lex, mem_columnBag_iff]
          · have hj0 : j.val ≠ 0 := by omega
            refine ⟨lexIndex (j, ⟨0, Nat.succ_pos r⟩), ?_, ?_⟩
            · rw [hmem_lex, mem_columnBag_iff]
              exact Or.inr ⟨hj0, Or.inl ⟨Nat.zero_le _, hij⟩⟩
            · rw [hmem_lex, mem_columnBag_iff]
        | inr l'j =>
          rcases l'j with ⟨l', j⟩
          rw [lowRankGraph_adj_tVar_tVar_iff] at hadj
          rcases hadj with ⟨rfl, hij | hji⟩
          · have hj0 : j.val ≠ 0 := by omega
            refine ⟨lexIndex (j, ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩), ?_, ?_⟩
            · rw [hmem_lex, mem_columnBag_iff]
              exact Or.inr ⟨hj0, Or.inl ⟨le_rfl, hij⟩⟩
            · rw [hmem_lex, mem_columnBag_iff]
              exact Or.inr ⟨hj0, Or.inr ⟨le_rfl, rfl⟩⟩
          · have hi0 : i.val ≠ 0 := by omega
            refine ⟨lexIndex (i, ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩), ?_, ?_⟩
            · rw [hmem_lex, mem_columnBag_iff]
              exact Or.inr ⟨hi0, Or.inr ⟨le_rfl, rfl⟩⟩
            · rw [hmem_lex, mem_columnBag_iff]
              exact Or.inr ⟨hi0, Or.inl ⟨le_rfl, hji⟩⟩
    · intro v
      cases v with
      | inl i =>
        let a : Fin N := lexIndex (i, ⟨0, Nat.succ_pos r⟩)
        let b : Fin N := lexIndex (i, ⟨r, Nat.lt_succ_self r⟩)
        have hfiber : {t : Fin N | xVar i ∈ (bag t : Set (LiftedVar r n))} =
            {t : Fin N | a ≤ t ∧ t ≤ b} := by
          ext t
          obtain ⟨⟨i', s'⟩, rfl⟩ : ∃ p, t = lexIndex p :=
            ⟨unlexIndex r n t, (lexIndex_unlexIndex t).symm⟩
          simp only [Set.mem_ofPred_eq]
          rw [hmem_lex, mem_columnBag_iff]
          dsimp only [a, b]
          rw [lexIndex_le_iff, lexIndex_le_iff]
          dsimp only [Prod.fst, Prod.snd]
          constructor
          · rintro rfl
            exact ⟨Or.inr ⟨rfl, Nat.zero_le _⟩, Or.inr ⟨rfl, Nat.le_of_lt_succ s'.isLt⟩⟩
          · rintro ⟨h1, h2⟩
            refine Fin.ext ?_
            rcases h1 with h1 | ⟨h1, _⟩
            · rcases h2 with h2 | ⟨h2, _⟩
              · omega
              · omega
            · rcases h2 with h2 | ⟨h2, _⟩
              · omega
              · omega
        rw [hfiber]
        exact preconnected_induce_Icc_pathGraph a b
      | inr lj =>
        rcases lj with ⟨l, j⟩
        let a : Fin N := if j.val = 0 then lexIndex (j, ⟨0, Nat.succ_pos r⟩)
          else lexIndex (j, ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩)
        let b : Fin N := if hj : j.val + 1 < n then
            lexIndex (⟨j.val + 1, hj⟩, ⟨l.val, Nat.lt_succ_of_lt l.isLt⟩)
          else lexIndex (j, ⟨r, Nat.lt_succ_self r⟩)
        have hfiber : {t : Fin N | tVar l j ∈ (bag t : Set (LiftedVar r n))} =
            {t : Fin N | a ≤ t ∧ t ≤ b} := by
          ext t
          obtain ⟨⟨i, s⟩, rfl⟩ : ∃ p, t = lexIndex p :=
            ⟨unlexIndex r n t, (lexIndex_unlexIndex t).symm⟩
          simp only [Set.mem_ofPred_eq]
          rw [hmem_lex, mem_columnBag_iff]
          dsimp only [Prod.fst, Prod.snd]
          constructor
          · rintro (⟨hi0, rfl⟩ | ⟨hi0, ⟨hsl, hji⟩ | ⟨hls, rfl⟩⟩)
            · have ha : a ≤ lexIndex (j, s) := by
                dsimp only [a]
                rw [ite_eq_left hi0, lexIndex_le_iff]
                dsimp only [Prod.fst, Prod.snd]
                exact Or.inr ⟨rfl, Nat.zero_le _⟩
              have hb : lexIndex (j, s) ≤ b := by
                dsimp only [b]
                split_ifs with hj
                · rw [lexIndex_le_iff]
                  dsimp only [Prod.fst, Prod.snd]
                  exact Or.inl (by omega)
                · rw [lexIndex_le_iff]
                  dsimp only [Prod.fst, Prod.snd]
                  exact Or.inr ⟨rfl, Nat.le_of_lt_succ s.isLt⟩
              exact ⟨ha, hb⟩
            · have ha : a ≤ lexIndex (i, s) := by
                dsimp only [a]
                split_ifs with hj0
                · rw [lexIndex_le_iff]
                  dsimp only [Prod.fst, Prod.snd]
                  exact Or.inl (by omega)
                · rw [lexIndex_le_iff]
                  dsimp only [Prod.fst, Prod.snd]
                  exact Or.inl (by omega)
              have hb : lexIndex (i, s) ≤ b := by
                have hi_isLt : i.val < n := i.isLt
                have hi_lt : j.val + 1 < n := by omega
                dsimp only [b]
                rw [dite_eq_left hi_lt, lexIndex_le_iff]
                dsimp only [Prod.fst, Prod.snd]
                exact Or.inr ⟨by omega, hsl⟩
              exact ⟨ha, hb⟩
            · have ha : a ≤ lexIndex (j, s) := by
                dsimp only [a]
                split_ifs with hj0
                · rw [lexIndex_le_iff]
                  dsimp only [Prod.fst, Prod.snd]
                  exact Or.inr ⟨rfl, Nat.zero_le _⟩
                · rw [lexIndex_le_iff]
                  dsimp only [Prod.fst, Prod.snd]
                  exact Or.inr ⟨rfl, hls⟩
              have hb : lexIndex (j, s) ≤ b := by
                dsimp only [b]
                split_ifs with hj
                · rw [lexIndex_le_iff]
                  dsimp only [Prod.fst, Prod.snd]
                  exact Or.inl (by omega)
                · rw [lexIndex_le_iff]
                  dsimp only [Prod.fst, Prod.snd]
                  exact Or.inr ⟨rfl, Nat.le_of_lt_succ s.isLt⟩
              exact ⟨ha, hb⟩
          · rintro ⟨ha, hb⟩
            by_cases hj0 : j.val = 0
            · dsimp only [a, b] at ha hb
              rw [ite_eq_left hj0, lexIndex_le_iff] at ha
              split_ifs at hb with hj
              · rw [lexIndex_le_iff] at hb
                dsimp only [Prod.fst, Prod.snd] at hb
                rcases hb with hi1 | ⟨hi1, hsl⟩
                · have hi0 : i.val = 0 := by omega
                  exact Or.inl ⟨hi0, Fin.ext (by omega)⟩
                · exact Or.inr ⟨by omega, Or.inl ⟨hsl, by omega⟩⟩
              · rw [lexIndex_le_iff] at hb
                dsimp only [Prod.fst, Prod.snd] at hb
                have hi_isLt : i.val < n := i.isLt
                have hi0 : i.val = 0 := by omega
                exact Or.inl ⟨hi0, Fin.ext (by omega)⟩
            · dsimp only [a, b] at ha hb
              rw [ite_eq_right hj0, lexIndex_le_iff] at ha
              dsimp only [Prod.fst, Prod.snd] at ha
              split_ifs at hb with hj
              · rw [lexIndex_le_iff] at hb
                dsimp only [Prod.fst, Prod.snd] at hb
                rcases ha with hj_lt | ⟨hj_eq, hls⟩
                · rcases hb with hi_lt | ⟨hi_eq, hsl⟩
                  · omega
                  · exact Or.inr ⟨by omega, Or.inl ⟨hsl, by omega⟩⟩
                · exact Or.inr ⟨by omega, Or.inr ⟨hls, Fin.ext hj_eq⟩⟩
              · rw [lexIndex_le_iff] at hb
                dsimp only [Prod.fst, Prod.snd] at hb
                have hi_isLt : i.val < n := i.isLt
                have hi_eq : i.val = j.val := by omega
                have hi0 : i.val ≠ 0 := by omega
                have hls : l.val ≤ s.val := by
                  rcases ha with hlt | ⟨_, hle⟩
                  · omega
                  · exact hle
                exact Or.inr ⟨hi0, Or.inr ⟨hls, Fin.ext hi_eq.symm⟩⟩
        rw [hfiber]
        exact preconnected_induce_Icc_pathGraph a b
    · refine ⟨Finset.finite_toSet _, ?_⟩
      rw [Set.ncard_coe_finset]
      exact card_columnBag_le _

end ColumnUpperBound

/-! ### Upper Bound 2: Row-by-Row Comb Decomposition (`tw(G_{r,n}) ≤ n`) -/

section RowUpperBound

/-- Row-by-row PEO bag indexed by `Fin r × Fin n`:
- For `(l, 0)`, `{x_0, …, x_{n-1}} ∪ {t_{l, 0}}` (size `n + 1`).
- For `(l, i)` with `i ≥ 1`, `{x_i, …, x_{n-1}} ∪ {t_{l, i - 1}, t_{l, i}}`
  (size `n - i + 2 ≤ n + 1`). -/
private def rowBag (r n : ℕ) (p : Fin r × Fin n) : Finset (LiftedVar r n) :=
  let l := p.1
  let i := p.2
  if hi0 : i.val = 0 then
    insert (tVar l i) (Finset.univ.image xVar)
  else
    let iprev : Fin n := ⟨i.val - 1, by omega⟩
    insert (tVar l iprev) (insert (tVar l i)
      ((Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val).image xVar))

private lemma mem_rowBag_tVar_self {r n : ℕ} (l : Fin r) (i : Fin n) :
    tVar l i ∈ rowBag r n (l, i) := by
  dsimp only [rowBag]
  split_ifs with hi0
  · simp [xVar, tVar]
  · simp [xVar, tVar]

private lemma mem_rowBag_xVar_of_le {r n : ℕ} (l : Fin r) {i j : Fin n}
    (hij : i.val ≤ j.val) :
    xVar j ∈ rowBag r n (l, i) := by
  dsimp only [rowBag]
  split_ifs with hi0
  · simp [xVar, tVar]
  · simp only [Finset.mem_insert, xVar, tVar, reduceCtorEq, false_or, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hij, rfl⟩

private lemma mem_rowBag_tVar_pred {r n : ℕ} (l : Fin r) {i j : Fin n}
    (hij : j.val + 1 = i.val) :
    tVar l j ∈ rowBag r n (l, i) := by
  dsimp only [rowBag]
  rw [dite_eq_right (by omega)]
  have heq : (⟨i.val - 1, by omega⟩ : Fin n) = j := by
    refine Fin.ext ?_
    dsimp
    omega
  simp [xVar, tVar, heq]

private lemma card_rowBag_le {r n : ℕ} (p : Fin r × Fin n) :
    (rowBag r n p).card ≤ n + 1 := by
  rcases p with ⟨l, i⟩
  dsimp only [rowBag]
  split_ifs with hi0
  · calc (insert (tVar l i) (Finset.univ.image xVar)).card
        ≤ (Finset.univ.image xVar).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = n + 1 := by simp
  · set Xtail := (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val).image xVar
    have hX : Xtail.card ≤ n - i.val := by
      refine Finset.card_image_le.trans ?_
      have hsub : (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val) ⊆
          (Finset.Ico i.val n).attachFin (fun x hx ↦ (Finset.mem_Ico.mp hx).2) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_attachFin, Finset.mem_Ico]
        exact ⟨hj, j.isLt⟩
      calc (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val).card
          ≤ ((Finset.Ico i.val n).attachFin _).card := Finset.card_le_card hsub
        _ = (Finset.Ico i.val n).card := Finset.card_attachFin _ _
        _ = n - i.val := Nat.card_Ico _ _
    have hi_le : i.val ≤ n := Nat.le_of_lt i.isLt
    calc (insert (tVar l ⟨i.val - 1, by omega⟩) (insert (tVar l i) Xtail)).card
        ≤ (insert (tVar l i) Xtail).card + 1 := Finset.card_insert_le _ _
      _ ≤ Xtail.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ (n - i.val) + 2 := by omega
      _ ≤ n + 1 := by omega

/-- Comb tree on `Fin r × Fin n`: spine `(l, 0) ~ (l', 0)` for `|l - l'| = 1`, and row tails
`(l, i) ~ (l, i + 1)`. -/
private def rowCombAdj (r n : ℕ) (p q : Fin r × Fin n) : Prop :=
  (p.2.val = 0 ∧ q.2.val = 0 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))

private def rowCombGraph (r n : ℕ) : SimpleGraph (Fin r × Fin n) where
  Adj := rowCombAdj r n
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hp, hq, hl⟩ | ⟨hl, hi⟩
    · exact Or.inl ⟨hq, hp, hl.symm⟩
    · exact Or.inr ⟨hl.symm, hi.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hl | hl⟩ | ⟨_, hi | hi⟩
    · omega
    · omega
    · omega
    · omega⟩

/-- Parent map toward root `(0, 0)` on `rowCombGraph r n` proving connectedness. -/
private def rowCombParent {r n : ℕ} (p : Fin r × Fin n) : Fin r × Fin n :=
  if hi : 0 < p.2.val then
    (p.1, ⟨p.2.val - 1, by omega⟩)
  else if hl : 0 < p.1.val then
    (⟨p.1.val - 1, by omega⟩, p.2)
  else
    p

private def rowCombDepth {r n : ℕ} (p : Fin r × Fin n) : ℕ :=
  p.1.val + p.2.val

private lemma rowCombGraph_adj_parent {r n : ℕ} {p : Fin r × Fin n}
    (hp : p.1.val ≠ 0 ∨ p.2.val ≠ 0) :
    (rowCombGraph r n).Adj p (rowCombParent p) := by
  dsimp only [rowCombParent]
  split_ifs with hi hl
  · refine Or.inr ⟨rfl, Or.inr ?_⟩
    dsimp
    omega
  · refine Or.inl ⟨by omega, ?_, Or.inr ?_⟩
    · dsimp
      omega
    · dsimp
      omega
  · omega

private lemma rowCombDepth_parent_lt {r n : ℕ} {p : Fin r × Fin n}
    (hp : p.1.val ≠ 0 ∨ p.2.val ≠ 0) :
    rowCombDepth (rowCombParent p) < rowCombDepth p := by
  dsimp only [rowCombParent, rowCombDepth]
  split_ifs with hi hl
  · dsimp
    omega
  · dsimp
    omega
  · omega

private lemma reachable_zero_rowCombGraph {r n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (p : Fin r × Fin n) :
    (rowCombGraph r n).Reachable p (⟨0, hr⟩, ⟨0, hn⟩) := by
  have hwf : ∀ (d : ℕ) (q : Fin r × Fin n), rowCombDepth q = d →
      (rowCombGraph r n).Reachable q (⟨0, hr⟩, ⟨0, hn⟩) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro q rfl
      by_cases hq : q.1.val = 0 ∧ q.2.val = 0
      · have heq : q = (⟨0, hr⟩, ⟨0, hn⟩) :=
          Prod.ext (Fin.ext hq.1) (Fin.ext hq.2)
        subst heq
        exact Reachable.refl _
      · have hq' : q.1.val ≠ 0 ∨ q.2.val ≠ 0 := by omega
        exact (rowCombGraph_adj_parent hq').reachable.trans
          (ih (rowCombDepth (rowCombParent q)) (rowCombDepth_parent_lt hq') _ rfl)
  exact hwf (rowCombDepth p) p rfl

private lemma isTree_rowCombGraph {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    (rowCombGraph r n).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨{ preconnected := fun p q ↦ (reachable_zero_rowCombGraph hr hn p).trans
              (reachable_zero_rowCombGraph hr hn q).symm
            nonempty := ⟨(⟨0, hr⟩, ⟨0, hn⟩)⟩ }, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : Fin (r - 1) ⊕ (Fin r × Fin (n - 1)) → (rowCombGraph r n).edgeSet := fun x ↦
    match x with
    | .inl l =>
      ⟨s((⟨l.val, by omega⟩, ⟨0, hn⟩), (⟨l.val + 1, by omega⟩, ⟨0, hn⟩)),
        Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩
    | .inr (l, i) =>
      ⟨s((l, ⟨i.val, by omega⟩), (l, ⟨i.val + 1, by omega⟩)),
        Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have heq := congrArg Subtype.val hxy
      cases x with
      | inl l₁ =>
        cases y with
        | inl l₂ =>
          simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff] at heq
          rcases heq with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩
          · exact congrArg Sum.inl (Fin.ext h)
          · omega
        | inr li₂ =>
          rcases li₂ with ⟨l₂, i₂⟩
          simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff] at heq
          rcases heq with ⟨_, _, h⟩ | ⟨_, _, h⟩
          · omega
          · omega
      | inr li₁ =>
        rcases li₁ with ⟨l₁, i₁⟩
        cases y with
        | inl l₂ =>
          simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff] at heq
          rcases heq with ⟨_, _, h⟩ | ⟨_, _, h⟩
          · omega
          · omega
        | inr li₂ =>
          rcases li₂ with ⟨l₂, i₂⟩
          simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff] at heq
          rcases heq with ⟨⟨hl, hi⟩, _⟩ | ⟨⟨_, hi⟩, _⟩
          · exact congrArg Sum.inr (Prod.ext (Fin.ext hl) (Fin.ext hi))
          · omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ p q =>
        rw [mem_edgeSet] at he
        rcases he with ⟨hp0, hq0, hl | hl⟩ | ⟨hl, hi | hi⟩
        · have hq1 : q.1.val < r := q.1.isLt
          refine ⟨.inl ⟨p.1.val, by omega⟩, Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff]
          exact Or.inl ⟨Prod.ext (Fin.ext rfl) (Fin.ext hp0.symm),
            Prod.ext (Fin.ext hl) (Fin.ext hq0.symm)⟩
        · have hp1 : p.1.val < r := p.1.isLt
          refine ⟨.inl ⟨q.1.val, by omega⟩, Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff]
          exact Or.inr ⟨Prod.ext (Fin.ext rfl) (Fin.ext hq0.symm),
            Prod.ext (Fin.ext hl) (Fin.ext hp0.symm)⟩
        · have hq2 : q.2.val < n := q.2.isLt
          refine ⟨.inr (p.1, ⟨p.2.val, by omega⟩), Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff]
          exact Or.inl ⟨trivial, Prod.ext hl (Fin.ext hi)⟩
        · have hp2 : p.2.val < n := p.2.isLt
          refine ⟨.inr (q.1, ⟨q.2.val, by omega⟩), Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff]
          exact Or.inr ⟨trivial, Prod.ext hl.symm (Fin.ext hi)⟩
  rw [← Fintype.card_of_bijective hbij]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h1 : r = (r - 1) + 1 := by omega
  have h2 : n = (n - 1) + 1 := by omega
  calc (r - 1) + r * (n - 1) + 1
      = (r - 1) + ((r - 1) + 1) * (n - 1) + 1 := by nth_rw 2 [h1]
    _ = ((r - 1) + 1) * ((n - 1) + 1) := by ring
    _ = r * n := by rw [← h1, ← h2]

/-- **Theorem 3.3 Upper Bound 2**: for every `r, n : ℕ`, `lowRankGraph r n` admits a tree
decomposition of width at most `n` (maximal bag size at most `n + 1`). -/
theorem hasTreewidthLe_lowRankGraph_n (r n : ℕ) :
    (lowRankGraph r n).HasTreewidthLe n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, pathGraph 1, fun _ ↦ ∅, ⟨isTree_pathGraph_of_pos Nat.one_pos, ?_, ?_, ?_⟩, ?_⟩
    · ext v
      exact liftedVarZeroElim v
    · intro u
      exact liftedVarZeroElim u
    · intro v
      exact liftedVarZeroElim v
    · intro _
      simp
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨1, pathGraph 1, fun _ ↦ Set.univ,
        ⟨isTree_pathGraph_of_pos Nat.one_pos, ?_, ?_, ?_⟩, ?_⟩
      · ext v
        simp
      · intro u v _
        exact ⟨0, trivial, trivial⟩
      · intro v ⟨a, _⟩ ⟨b, _⟩
        have hab : a = b := Fin.ext (by omega)
        subst hab
        exact Reachable.refl _
      · intro _
        refine ⟨Set.toFinite _, ?_⟩
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        simp [LiftedVar]
    · refine HasTreewidthLe.of_finite (I := Fin r × Fin n)
        (T := rowCombGraph r n) (X := fun p ↦ (rowBag r n p : Set (LiftedVar r n)))
        ⟨⟨isTree_rowCombGraph hr hn, ?_, ?_, ?_⟩, fun p ↦ ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
        cases v with
        | inl j =>
          exact ⟨(⟨0, hr⟩, ⟨0, hn⟩), mem_rowBag_xVar_of_le ⟨0, hr⟩ (Nat.zero_le j.val)⟩
        | inr lj =>
          rcases lj with ⟨l, j⟩
          exact ⟨(l, j), mem_rowBag_tVar_self l j⟩
      · intro u v hadj
        cases u with
        | inl i =>
          cases v with
          | inl j => exact absurd hadj (lowRankGraph_adj_xVar_xVar i j)
          | inr lj =>
            rcases lj with ⟨l, j⟩
            rw [lowRankGraph_adj_xVar_tVar_iff] at hadj
            refine ⟨(l, i), mem_rowBag_xVar_of_le l le_rfl, ?_⟩
            rcases hadj with hij | hij
            · have heq : j = i := Fin.ext hij
              subst heq
              exact mem_rowBag_tVar_self l j
            · exact mem_rowBag_tVar_pred l hij
        | inr li =>
          rcases li with ⟨l, i⟩
          cases v with
          | inl j =>
            rw [lowRankGraph_adj_tVar_xVar_iff] at hadj
            refine ⟨(l, j), ?_, mem_rowBag_xVar_of_le l le_rfl⟩
            rcases hadj with hij | hij
            · have heq : i = j := Fin.ext hij
              subst heq
              exact mem_rowBag_tVar_self l i
            · exact mem_rowBag_tVar_pred l hij
          | inr l'j =>
            rcases l'j with ⟨l', j⟩
            rw [lowRankGraph_adj_tVar_tVar_iff] at hadj
            rcases hadj with ⟨rfl, hij | hji⟩
            · exact ⟨(l, j), mem_rowBag_tVar_pred l hij, mem_rowBag_tVar_self l j⟩
            · exact ⟨(l, i), mem_rowBag_tVar_self l i, mem_rowBag_tVar_pred l hji⟩
      · intro v
        cases v with
        | inl j =>
          have hmem_zero : ∀ l : Fin r,
              xVar j ∈ (rowBag r n (l, ⟨0, hn⟩) : Set (LiftedVar r n)) :=
            fun l ↦ mem_rowBag_xVar_of_le l (Nat.zero_le j.val)
          have hreach_spine : ∀ l : Fin r,
              ((rowCombGraph r n).induce
                {p | xVar j ∈ (rowBag r n p : Set (LiftedVar r n))}).Reachable
                ⟨(l, ⟨0, hn⟩), hmem_zero l⟩
                ⟨(⟨0, hr⟩, ⟨0, hn⟩), hmem_zero ⟨0, hr⟩⟩ := by
            intro l
            rcases l with ⟨k, hk⟩
            induction k with
            | zero => exact Reachable.refl _
            | succ k ih =>
              have hk' : k < r := Nat.lt_of_succ_lt hk
              have hadj : ((rowCombGraph r n).induce
                  {p | xVar j ∈ (rowBag r n p : Set (LiftedVar r n))}).Adj
                  ⟨(⟨k + 1, hk⟩, ⟨0, hn⟩), hmem_zero ⟨k + 1, hk⟩⟩
                  ⟨(⟨k, hk'⟩, ⟨0, hn⟩), hmem_zero ⟨k, hk'⟩⟩ :=
                Or.inl ⟨rfl, rfl, Or.inr rfl⟩
              exact (Adj.reachable hadj).trans (ih hk')
          have hreach_row : ∀ (p : Fin r × Fin n)
              (hp : xVar j ∈ (rowBag r n p : Set (LiftedVar r n))),
              ((rowCombGraph r n).induce
                {q | xVar j ∈ (rowBag r n q : Set (LiftedVar r n))}).Reachable
                ⟨p, hp⟩ ⟨(p.1, ⟨0, hn⟩), hmem_zero p.1⟩ := by
            rintro ⟨l, ⟨k, hk⟩⟩ hp
            induction k with
            | zero => exact Reachable.refl _
            | succ k ih =>
              have hk' : k < n := Nat.lt_of_succ_lt hk
              have hp' : xVar j ∈ (rowBag r n (l, ⟨k, hk'⟩) : Set (LiftedVar r n)) := by
                dsimp only [rowBag] at hp
                rw [dite_eq_right (by omega)] at hp
                simp only [Finset.mem_coe, Finset.mem_insert, xVar, tVar, reduceCtorEq, false_or,
                  Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq,
                  exists_eq_right] at hp
                have hp_le : k + 1 ≤ j.val := hp
                exact mem_rowBag_xVar_of_le l (show k ≤ j.val from by omega)
              have hadj : ((rowCombGraph r n).induce
                  {q | xVar j ∈ (rowBag r n q : Set (LiftedVar r n))}).Adj
                  ⟨(l, ⟨k + 1, hk⟩), hp⟩ ⟨(l, ⟨k, hk'⟩), hp'⟩ :=
                Or.inr ⟨rfl, Or.inr rfl⟩
              exact (Adj.reachable hadj).trans (ih hk' hp')
          intro ⟨p, hp⟩ ⟨q, hq⟩
          exact (hreach_row p hp).trans ((hreach_spine p.1).trans
            ((hreach_spine q.1).symm.trans (hreach_row q hq).symm))
        | inr lj =>
          rcases lj with ⟨l, j⟩
          have hbase : tVar l j ∈ (rowBag r n (l, j) : Set (LiftedVar r n)) :=
            mem_rowBag_tVar_self l j
          have hto_base : ∀ (p : Fin r × Fin n)
              (hp : tVar l j ∈ (rowBag r n p : Set (LiftedVar r n))),
              ((rowCombGraph r n).induce
                {q | tVar l j ∈ (rowBag r n q : Set (LiftedVar r n))}).Reachable
                ⟨p, hp⟩ ⟨(l, j), hbase⟩ := by
            intro p hp
            have hp_raw := hp
            dsimp only [rowBag] at hp_raw
            split_ifs at hp_raw with hp0
            · simp only [Finset.mem_coe, Finset.mem_insert, xVar, tVar, Sum.inr.injEq,
                Prod.mk.injEq, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
                exists_false, or_false] at hp_raw
              rcases hp_raw with ⟨rfl, rfl⟩
              exact Reachable.refl _
            · simp only [Finset.mem_coe, Finset.mem_insert, xVar, tVar, Sum.inr.injEq,
                Prod.mk.injEq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                reduceCtorEq] at hp_raw
              rcases hp_raw with ⟨rfl, h1⟩ | ⟨rfl, rfl⟩ | ⟨_, _, h⟩
              · have hstep : j.val + 1 = p.2.val := by
                  have h1' := congrArg Fin.val h1
                  dsimp at h1'
                  omega
                have hadj : ((rowCombGraph r n).induce
                    {q | tVar p.1 j ∈ (rowBag r n q : Set (LiftedVar r n))}).Adj
                    ⟨p, hp⟩ ⟨(p.1, j), hbase⟩ :=
                  Or.inr ⟨rfl, Or.inr hstep⟩
                exact Adj.reachable hadj
              · exact Reachable.refl _
              · cases h
          intro ⟨p, hp⟩ ⟨q, hq⟩
          exact (hto_base p hp).trans (hto_base q hq).symm
      · refine ⟨Finset.finite_toSet _, ?_⟩
        rw [Set.ncard_coe_finset]
        exact card_rowBag_le p

end RowUpperBound

/-! ### Lower Bounds via Graph Minors (`K_{n,r}` and `K_{r+2}`) -/

section MinorLowerBounds

/-- Contracting each row `{t_{l, i} | i : Fin n}` into a single vertex `Sum.inr l` and keeping
each `xVar i` as `Sum.inl i` exhibits `completeBipartiteGraph (Fin n) (Fin r)` as a minor of
`lowRankGraph r n` whenever `1 ≤ n` (Appendix B). -/
theorem isMinor_completeBipartiteGraph_lowRankGraph {r n : ℕ} (hn : 1 ≤ n) :
    IsMinor (completeBipartiteGraph (Fin n) (Fin r)) (lowRankGraph r n) := by
  rw [isMinor_iff]
  let B : Fin n ⊕ Fin r → Set (LiftedVar r n) := fun w ↦
    match w with
    | .inl i => {xVar i}
    | .inr l => {v : LiftedVar r n | ∃ i : Fin n, v = tVar l i}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro w
    cases w with
    | inl i => exact ⟨xVar i, rfl⟩
    | inr l => exact ⟨tVar l ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
  · intro w
    cases w with
    | inl i =>
      refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨xVar i, rfl⟩⟩ }
      simp only [B, Set.mem_singleton_iff] at ha hb
      subst ha
      subst hb
      exact Reachable.refl _
    | inr l =>
      have hto0 : ∀ (k : ℕ) (hk : k < n),
          ((lowRankGraph r n).induce (B (.inr l))).Reachable
            ⟨tVar l ⟨k, hk⟩, ⟨k, hk⟩, rfl⟩ ⟨tVar l ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩ := by
        intro k
        induction k with
        | zero =>
          intro _
          exact Reachable.refl _
        | succ k ih =>
          intro hk
          have hk' : k < n := Nat.lt_of_succ_lt hk
          have hadj : ((lowRankGraph r n).induce (B (.inr l))).Adj
              ⟨tVar l ⟨k + 1, hk⟩, ⟨k + 1, hk⟩, rfl⟩
              ⟨tVar l ⟨k, hk'⟩, ⟨k, hk'⟩, rfl⟩ := by
            change (lowRankGraph r n).Adj (tVar l ⟨k + 1, hk⟩) (tVar l ⟨k, hk'⟩)
            rw [lowRankGraph_adj_tVar_tVar_iff]
            exact ⟨rfl, Or.inr rfl⟩
          exact (Adj.reachable hadj).trans (ih hk')
      refine { preconnected := ?_, nonempty := ⟨⟨tVar l ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩⟩ }
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      exact (hto0 i.val i.isLt).trans (hto0 j.val j.isLt).symm
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    cases w₁ with
    | inl i₁ =>
      cases w₂ with
      | inl i₂ =>
        simp only [B, Set.mem_singleton_iff, xVar] at hv₁ hv₂
        subst hv₁
        exact hne (congrArg Sum.inl (Sum.inl.inj hv₂))
      | inr l₂ =>
        simp only [B, Set.mem_singleton_iff, Set.mem_ofPred_eq, xVar, tVar] at hv₁ hv₂
        rcases hv₂ with ⟨i, rfl⟩
        cases hv₁
    | inr l₁ =>
      cases w₂ with
      | inl i₂ =>
        simp only [B, Set.mem_singleton_iff, Set.mem_ofPred_eq, xVar, tVar] at hv₁ hv₂
        rcases hv₁ with ⟨i, rfl⟩
        cases hv₂
      | inr l₂ =>
        simp only [B, Set.mem_ofPred_eq, tVar] at hv₁ hv₂
        rcases hv₁ with ⟨i, rfl⟩
        rcases hv₂ with ⟨j, hj⟩
        rcases Sum.inr.inj hj with ⟨rfl, _⟩
        exact hne rfl
  · intro w₁ w₂ hadj
    cases w₁ with
    | inl i =>
      cases w₂ with
      | inl j => simp [completeBipartiteGraph] at hadj
      | inr l =>
        refine ⟨xVar i, rfl, tVar l i, ⟨i, rfl⟩, ?_⟩
        rw [lowRankGraph_adj_xVar_tVar_iff]
        exact Or.inl rfl
    | inr l =>
      cases w₂ with
      | inl i =>
        refine ⟨tVar l i, ⟨i, rfl⟩, xVar i, rfl, ?_⟩
        rw [lowRankGraph_adj_tVar_xVar_iff]
        exact Or.inl rfl
      | inr l' => simp [completeBipartiteGraph] at hadj

/-- When `1 ≤ r` and `r + 1 ≤ n`, `completeGraph (Fin (r + 2))` is a minor of `lowRankGraph r n`
via the `r + 2` pairwise disjoint connected branch sets:
- `U_0 = {x_0} ∪ {t_{l, 0} | l : Fin r}`
- `U_1 = {x_1}`
- `U_{k + 2} = {x_{k + 2}} ∪ {t_{k, j} | 1 ≤ j ≤ k + 2}` for `0 ≤ k ≤ r - 2`
- `U_{r + 1} = {t_{r - 1, j} | 1 ≤ j ≤ r}`. -/
theorem isMinor_completeGraph_lowRankGraph {r n : ℕ} (hr : 1 ≤ r) (hrn : r + 1 ≤ n) :
    IsMinor (completeGraph (Fin (r + 2))) (lowRankGraph r n) := by
  rw [isMinor_iff]
  have h1n : 1 < n := by omega
  let B0 : Set (LiftedVar r n) :=
    {v | v = xVar ⟨0, by omega⟩ ∨ ∃ l : Fin r, v = tVar l ⟨0, by omega⟩}
  let B1 : Set (LiftedVar r n) := {xVar ⟨1, h1n⟩}
  let Bmid : ∀ (k : Fin r), k.val + 2 < n → Set (LiftedVar r n) := fun k hk2n ↦
    {v | v = xVar ⟨k.val + 2, hk2n⟩ ∨
      ∃ j : Fin n, 1 ≤ j.val ∧ j.val ≤ k.val + 2 ∧ v = tVar k j}
  let Blast : Set (LiftedVar r n) :=
    {v | ∃ j : Fin n, 1 ≤ j.val ∧ j.val ≤ r ∧ v = tVar ⟨r - 1, by omega⟩ j}
  let B : Fin (r + 2) → Set (LiftedVar r n) := fun a ↦
    if ha0 : a.val = 0 then B0
    else if ha1 : a.val = 1 then B1
    else if har : a.val < r + 1 then
      Bmid ⟨a.val - 2, by omega⟩ (show a.val - 2 + 2 < n from by omega)
    else Blast
  have hB_eq0 : ∀ {a : Fin (r + 2)}, a.val = 0 → B a = B0 := fun ha ↦ by
    dsimp only [B]
    rw [dite_eq_left ha]
  have hB_eq1 : ∀ {a : Fin (r + 2)}, a.val = 1 → B a = B1 := fun ha ↦ by
    dsimp only [B]
    rw [dite_eq_right (by omega), dite_eq_left ha]
  have hB_eqMid : ∀ {a : Fin (r + 2)} (h2 : 2 ≤ a.val) (har : a.val < r + 1),
      B a = Bmid ⟨a.val - 2, by omega⟩ (show a.val - 2 + 2 < n from by omega) := fun h2 har ↦ by
    dsimp only [B]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left har]
  have hB_eqLast : ∀ {a : Fin (r + 2)}, a.val = r + 1 → B a = Blast := fun ha ↦ by
    dsimp only [B]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have hB0_conn : ((lowRankGraph r n).induce B0).Connected := by
    have hto0 : ∀ u (hu : u ∈ B0),
        ((lowRankGraph r n).induce B0).Reachable ⟨u, hu⟩ ⟨xVar ⟨0, by omega⟩, Or.inl rfl⟩ := by
      rintro u (rfl | ⟨l, rfl⟩)
      · exact Reachable.refl _
      · have hadj : ((lowRankGraph r n).induce B0).Adj
            ⟨tVar l ⟨0, by omega⟩, Or.inr ⟨l, rfl⟩⟩ ⟨xVar ⟨0, by omega⟩, Or.inl rfl⟩ := by
          change (lowRankGraph r n).Adj (tVar l ⟨0, by omega⟩) (xVar ⟨0, by omega⟩)
          rw [lowRankGraph_adj_tVar_xVar_iff]
          exact Or.inl rfl
        exact Adj.reachable hadj
    have : Nonempty B0 := ⟨⟨xVar ⟨0, by omega⟩, Or.inl rfl⟩⟩
    exact ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hto0 u hu).trans (hto0 v hv).symm⟩
  have hB1_conn : ((lowRankGraph r n).induce B1).Connected := by
    have : Nonempty B1 := ⟨⟨xVar ⟨1, h1n⟩, rfl⟩⟩
    exact ⟨Preconnected.of_subsingleton⟩
  have hwalk_t : ∀ (k : Fin r) (ub : ℕ) (m : ℕ) (hm1 : 1 ≤ m)
      (hmub : m ≤ ub) (hmn : m < n) (S : Set (LiftedVar r n))
      (hS : ∀ (j : Fin n), 1 ≤ j.val → j.val ≤ ub → tVar k j ∈ S),
      ((lowRankGraph r n).induce S).Reachable
        ⟨tVar k ⟨m, hmn⟩, hS ⟨m, hmn⟩ hm1 hmub⟩
        ⟨tVar k ⟨1, h1n⟩, hS ⟨1, h1n⟩ le_rfl (hm1.trans hmub)⟩ := by
    intro k ub m
    induction m with
    | zero =>
      intro h0
      omega
    | succ m ih =>
      intro hm1_succ hmub hmn S hS
      by_cases hm0 : m = 0
      · subst hm0
        exact Reachable.refl _
      · have hm1 : 1 ≤ m := by omega
        have hm1_ub : m ≤ ub := by omega
        have hmn' : m < n := Nat.lt_of_succ_lt hmn
        have hadj : ((lowRankGraph r n).induce S).Adj
            ⟨tVar k ⟨m + 1, hmn⟩, hS ⟨m + 1, hmn⟩ hm1_succ hmub⟩
            ⟨tVar k ⟨m, hmn'⟩, hS ⟨m, hmn'⟩ hm1 hm1_ub⟩ := by
          change (lowRankGraph r n).Adj (tVar k ⟨m + 1, hmn⟩) (tVar k ⟨m, hmn'⟩)
          rw [lowRankGraph_adj_tVar_tVar_iff]
          exact ⟨rfl, Or.inr rfl⟩
        exact (Adj.reachable hadj).trans (ih hm1 hm1_ub hmn' S hS)
  have hBmid_conn : ∀ (k : Fin r) (hk2n : k.val + 2 < n),
      ((lowRankGraph r n).induce (Bmid k hk2n)).Connected := by
    intro k hk2n
    have h1_le : (⟨1, h1n⟩ : Fin n).val ≤ k.val + 2 := show 1 ≤ k.val + 2 from by omega
    have hk2_ge1 : 1 ≤ (⟨k.val + 2, hk2n⟩ : Fin n).val := show 1 ≤ k.val + 2 from by omega
    have hS : ∀ (j : Fin n), 1 ≤ j.val → j.val ≤ k.val + 2 → tVar k j ∈ Bmid k hk2n :=
      fun j hj1 hj2 ↦ Or.inr ⟨j, hj1, hj2, rfl⟩
    have hto_t1 : ∀ u (hu : u ∈ Bmid k hk2n),
        ((lowRankGraph r n).induce (Bmid k hk2n)).Reachable ⟨u, hu⟩
          ⟨tVar k ⟨1, h1n⟩, hS ⟨1, h1n⟩ le_rfl h1_le⟩ := by
      rintro u (rfl | ⟨j, hj1, hj2, rfl⟩)
      · have hadj : ((lowRankGraph r n).induce (Bmid k hk2n)).Adj
            ⟨xVar ⟨k.val + 2, hk2n⟩, Or.inl rfl⟩
            ⟨tVar k ⟨k.val + 2, hk2n⟩, hS ⟨k.val + 2, hk2n⟩ hk2_ge1 le_rfl⟩ := by
          change (lowRankGraph r n).Adj (xVar ⟨k.val + 2, hk2n⟩) (tVar k ⟨k.val + 2, hk2n⟩)
          rw [lowRankGraph_adj_xVar_tVar_iff]
          exact Or.inl rfl
        exact (Adj.reachable hadj).trans
          (hwalk_t k (k.val + 2) (k.val + 2) hk2_ge1 le_rfl hk2n (Bmid k hk2n) hS)
      · exact hwalk_t k (k.val + 2) j.val hj1 hj2 j.isLt (Bmid k hk2n) hS
    have : Nonempty (Bmid k hk2n) := ⟨⟨xVar ⟨k.val + 2, hk2n⟩, Or.inl rfl⟩⟩
    exact ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hto_t1 u hu).trans (hto_t1 v hv).symm⟩
  have hBlast_conn : ((lowRankGraph r n).induce Blast).Connected := by
    let k : Fin r := ⟨r - 1, by omega⟩
    have hS : ∀ (j : Fin n), 1 ≤ j.val → j.val ≤ r → tVar k j ∈ Blast :=
      fun j hj1 hjr ↦ ⟨j, hj1, hjr, rfl⟩
    have : Nonempty Blast := ⟨⟨tVar k ⟨1, h1n⟩, hS ⟨1, h1n⟩ le_rfl hr⟩⟩
    refine ⟨?_⟩
    rintro ⟨_, j₁, hj₁1, hj₁r, rfl⟩ ⟨_, j₂, hj₂1, hj₂r, rfl⟩
    exact (hwalk_t k r j₁.val hj₁1 hj₁r j₁.isLt Blast hS).trans
      (hwalk_t k r j₂.val hj₂1 hj₂r j₂.isLt Blast hS).symm
  have hB_conn : ∀ a : Fin (r + 2), ((lowRankGraph r n).induce (B a)).Connected := by
    intro a
    by_cases ha0 : a.val = 0
    · rw [hB_eq0 ha0]
      exact hB0_conn
    · by_cases ha1 : a.val = 1
      · rw [hB_eq1 ha1]
        exact hB1_conn
      · by_cases har : a.val < r + 1
        · rw [hB_eqMid (by omega) har]
          exact hBmid_conn _ _
        · have ha_lt : a.val < r + 2 := a.isLt
          rw [hB_eqLast (by omega)]
          exact hBlast_conn
  let owner : LiftedVar r n → Option (Fin (r + 2))
    | .inl i => if hi : i.val < r + 2 then some ⟨i.val, hi⟩ else none
    | .inr (l, j) =>
      if j.val = 0 then some ⟨0, by omega⟩
      else if hj : j.val ≤ l.val + 2 then
        if hl : l.val + 2 < r + 1 then some ⟨l.val + 2, by omega⟩
        else if hjr : j.val ≤ r then some ⟨r + 1, by omega⟩
        else none
      else none
  have hmem_owner : ∀ (a : Fin (r + 2)) (v : LiftedVar r n), v ∈ B a → owner v = some a := by
    intro a v hv
    by_cases ha0 : a.val = 0
    · rw [hB_eq0 ha0] at hv
      rcases hv with rfl | ⟨l, rfl⟩
      · dsimp only [owner, xVar]
        rw [dite_eq_left (by omega)]
        exact congrArg some (Fin.ext ha0.symm)
      · dsimp only [owner, tVar]
        rw [ite_eq_left (by omega)]
        exact congrArg some (Fin.ext ha0.symm)
    · by_cases ha1 : a.val = 1
      · rw [hB_eq1 ha1, Set.mem_singleton_iff] at hv
        subst hv
        dsimp only [owner, xVar]
        rw [dite_eq_left (by omega)]
        exact congrArg some (Fin.ext ha1.symm)
      · by_cases har : a.val < r + 1
        · rw [hB_eqMid (by omega) har] at hv
          rcases hv with rfl | ⟨j, hj1, hja, rfl⟩
          · have hk2_lt : (⟨a.val - 2, by omega⟩ : Fin r).val + 2 < r + 2 :=
              show a.val - 2 + 2 < r + 2 from by omega
            dsimp only [owner, xVar]
            rw [dite_eq_left hk2_lt]
            exact congrArg some (Fin.ext (show a.val - 2 + 2 = a.val from by omega))
          · have hk2_lt1 : (⟨a.val - 2, by omega⟩ : Fin r).val + 2 < r + 1 :=
              show a.val - 2 + 2 < r + 1 from by omega
            dsimp only [owner, tVar]
            rw [ite_eq_right (by omega), dite_eq_left hja, dite_eq_left hk2_lt1]
            exact congrArg some (Fin.ext (show a.val - 2 + 2 = a.val from by omega))
        · have ha_lt : a.val < r + 2 := a.isLt
          have halast : a.val = r + 1 := by omega
          rw [hB_eqLast halast] at hv
          rcases hv with ⟨j, hj1, hjr, rfl⟩
          have hr1_le : j.val ≤ (⟨r - 1, by omega⟩ : Fin r).val + 2 :=
            show j.val ≤ r - 1 + 2 from by omega
          have hr1_not_lt : ¬((⟨r - 1, by omega⟩ : Fin r).val + 2 < r + 1) :=
            show ¬(r - 1 + 2 < r + 1) from by omega
          dsimp only [owner, tVar]
          rw [ite_eq_right (by omega), dite_eq_left hr1_le,
            dite_eq_right hr1_not_lt, dite_eq_left hjr]
          exact congrArg some (Fin.ext halast.symm)
  refine ⟨B, fun a ↦ ⟨(hB_conn a).nonempty.some.1, (hB_conn a).nonempty.some.2⟩,
    hB_conn, ?_, ?_⟩
  · intro a b hab
    rw [Set.disjoint_left]
    intro v hva hvb
    have ho := (hmem_owner a v hva).symm.trans (hmem_owner b v hvb)
    exact hab (Option.some.inj ho)
  · suffices hsym : ∀ a b : Fin (r + 2), a.val < b.val →
        ∃ u ∈ B a, ∃ v ∈ B b, (lowRankGraph r n).Adj u v by
      intro a b hab
      rcases lt_trichotomy a.val b.val with hlt | heq | hgt
      · exact hsym a b hlt
      · exact absurd (Fin.ext heq) hab
      · obtain ⟨u, hu, v, hv, hadj⟩ := hsym b a hgt
        exact ⟨v, hv, u, hu, hadj.symm⟩
    intro a b hab
    have hb_lt : b.val < r + 2 := b.isLt
    by_cases ha0 : a.val = 0
    · rw [hB_eq0 ha0]
      by_cases hb1 : b.val = 1
      · rw [hB_eq1 hb1]
        refine ⟨tVar ⟨0, hr⟩ ⟨0, by omega⟩, Or.inr ⟨⟨0, hr⟩, rfl⟩, xVar ⟨1, by omega⟩, rfl, ?_⟩
        rw [lowRankGraph_adj_tVar_xVar_iff]
        exact Or.inr rfl
      · by_cases hbr : b.val < r + 1
        · rw [hB_eqMid (by omega) hbr]
          let k : Fin r := ⟨b.val - 2, by omega⟩
          have hk1 : (⟨1, by omega⟩ : Fin n).val ≤ k.val + 2 :=
            show 1 ≤ b.val - 2 + 2 from by omega
          refine ⟨tVar k ⟨0, by omega⟩, Or.inr ⟨k, rfl⟩,
            tVar k ⟨1, by omega⟩, Or.inr ⟨⟨1, by omega⟩, le_rfl, hk1, rfl⟩, ?_⟩
          rw [lowRankGraph_adj_tVar_tVar_iff]
          exact ⟨rfl, Or.inl rfl⟩
        · rw [hB_eqLast (by omega)]
          let k : Fin r := ⟨r - 1, by omega⟩
          refine ⟨tVar k ⟨0, by omega⟩, Or.inr ⟨k, rfl⟩,
            tVar k ⟨1, by omega⟩, ⟨⟨1, by omega⟩, le_rfl, hr, rfl⟩, ?_⟩
          rw [lowRankGraph_adj_tVar_tVar_iff]
          exact ⟨rfl, Or.inl rfl⟩
    · by_cases ha1 : a.val = 1
      · rw [hB_eq1 ha1]
        by_cases hbr : b.val < r + 1
        · rw [hB_eqMid (by omega) hbr]
          let k : Fin r := ⟨b.val - 2, by omega⟩
          have hk1 : (⟨1, by omega⟩ : Fin n).val ≤ k.val + 2 :=
            show 1 ≤ b.val - 2 + 2 from by omega
          refine ⟨xVar ⟨1, by omega⟩, rfl,
            tVar k ⟨1, by omega⟩, Or.inr ⟨⟨1, by omega⟩, le_rfl, hk1, rfl⟩, ?_⟩
          rw [lowRankGraph_adj_xVar_tVar_iff]
          exact Or.inl rfl
        · rw [hB_eqLast (by omega)]
          let k : Fin r := ⟨r - 1, by omega⟩
          refine ⟨xVar ⟨1, by omega⟩, rfl,
            tVar k ⟨1, by omega⟩, ⟨⟨1, by omega⟩, le_rfl, hr, rfl⟩, ?_⟩
          rw [lowRankGraph_adj_xVar_tVar_iff]
          exact Or.inl rfl
      · have har : a.val < r + 1 := by omega
        rw [hB_eqMid (by omega) har]
        have ha_ge1 : 1 ≤ (⟨a.val, by omega⟩ : Fin n).val := show 1 ≤ a.val from by omega
        have ha_x : xVar (r := r) ⟨a.val, by omega⟩ =
            xVar (r := r) ⟨(⟨a.val - 2, by omega⟩ : Fin r).val + 2,
              show a.val - 2 + 2 < n from by omega⟩ :=
          congrArg (xVar (r := r)) (Fin.ext (show a.val = a.val - 2 + 2 from by omega))
        by_cases hbr : b.val < r + 1
        · rw [hB_eqMid (by omega) hbr]
          let kb : Fin r := ⟨b.val - 2, by omega⟩
          have ha_kb : (⟨a.val, by omega⟩ : Fin n).val ≤ kb.val + 2 :=
            show a.val ≤ b.val - 2 + 2 from by omega
          refine ⟨xVar ⟨a.val, by omega⟩, Or.inl ha_x,
            tVar kb ⟨a.val, by omega⟩, Or.inr ⟨⟨a.val, by omega⟩, ha_ge1, ha_kb, rfl⟩, ?_⟩
          rw [lowRankGraph_adj_xVar_tVar_iff]
          exact Or.inl rfl
        · rw [hB_eqLast (by omega)]
          let kb : Fin r := ⟨r - 1, by omega⟩
          have ha_r : (⟨a.val, by omega⟩ : Fin n).val ≤ r := show a.val ≤ r from by omega
          refine ⟨xVar ⟨a.val, by omega⟩, Or.inl ha_x,
            tVar kb ⟨a.val, by omega⟩, ⟨⟨a.val, by omega⟩, ha_ge1, ha_r, rfl⟩, ?_⟩
          rw [lowRankGraph_adj_xVar_tVar_iff]
          exact Or.inl rfl

end MinorLowerBounds

/-! ### Theorem 3.3: Exact Treewidth of $G_{r,n}$ -/

section MainTreewidthTheorem

/-- **Theorem 3.3 (`\label{TW}`)**: for every rank `r ≥ 1` and number of variables `n : ℕ`,
the correlative sparsity graph `G_{r,n}` (`lowRankGraph r n`) has treewidth
`tw(G_{r,n}) = min n (r + 1)`.
In particular, when `r + 1 ≤ n`, `tw(G_{r,n}) = r + 1`, so the maximal clique size in an optimal
chordal extension is `tw(G_{r,n}) + 1 = r + 2`, independent of `n`. -/
theorem treewidth_lowRankGraph {r n : ℕ} (hr : 1 ≤ r) :
    (lowRankGraph r n).treewidth = min n (r + 1) := by
  refine le_antisymm ?_ ?_
  · rw [le_min_iff]
    exact ⟨treewidth_le_iff.mpr (hasTreewidthLe_lowRankGraph_n r n),
      treewidth_le_iff.mpr (hasTreewidthLe_lowRankGraph_add_one r n)⟩
  · by_cases hrn : r + 1 ≤ n
    · have hmin : min n (r + 1) = r + 1 := Nat.min_eq_right hrn
      rw [hmin]
      have hminor := (isMinor_completeGraph_lowRankGraph hr hrn).treewidth_le
      rw [treewidth_completeGraph_fin] at hminor
      simpa using hminor
    · have hnr : n ≤ r := by omega
      have hmin : min n (r + 1) = n := Nat.min_eq_left (by omega)
      rw [hmin]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Nat.zero_le _
      · have hminor := (isMinor_completeBipartiteGraph_lowRankGraph (r := r) hn).treewidth_le
        rw [treewidth_completeBipartiteGraph_fin, Nat.min_eq_left hnr] at hminor
        exact hminor

/-- Degenerate rank-zero edge case: for `r = 0`, `lowRankGraph 0 n` has no edges, so its treewidth
equals `0` for every `n : ℕ`. -/
theorem treewidth_lowRankGraph_zero (n : ℕ) :
    (lowRankGraph 0 n).treewidth = 0 := by
  rw [treewidth_eq_zero_iff]
  ext u v
  rcases u with i | ⟨l, _⟩
  · rcases v with j | ⟨l, _⟩
    · simp
    · exact Fin.elim0 l
  · exact Fin.elim0 l

end MainTreewidthTheorem

end Papers.arxiv_2512_08394
