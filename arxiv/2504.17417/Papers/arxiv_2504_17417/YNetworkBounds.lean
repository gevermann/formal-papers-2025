module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs

import Papers.arxiv_2504_17417.Hosoe

/-!
# Structural Output Controllability Bounds for Extended Y-Networks

This module formalizes Section IV.D of Marco Peruzzo, Giacomo Baggio, and
Francesco Ticozzi, *"Obtaining Structural Network Controllability with Higher-Order Local
Dynamics"* (`arXiv:2504.17417`), establishing the necessity of heterogeneous local dynamics and the
general upper and lower bounds on the minimum number of higher-order heterogeneous subsystems
needed to render a Y-network structurally output controllable:

1. **Impossibility under homogeneous local dynamics (Proposition 2)**:
   `FirstOrderNetwork.IsYNetwork.not_isStructurallyOutputControllable_of_isHomogeneous` shows that
   no homogeneous extended network over a Y-network can be structurally output controllable, even
   with arbitrary higher local subsystem orders and arbitrary inter-subsystem/input masks.
2. **Sharp stem-cycle dimension bound and Theorem 3 bounds**:
   - `FirstOrderNetwork.IsYNetwork.exists_genericControllabilityDim_bounds` proves the sharp
     intermediate inequality
     `|V| ≤ d_c(ext) ≤ |Z_a| + ∑_{i ∈ Z_a} (n̂_i - 1) + ∑_{i ∈ Z_c \ Z_a} n̂_i`
     and `d_c(ext) ≤ |Z_a| + ext.higherOrderHeteroCount * ext.maxOrder`, with `|Z_a| ≤ |Z|`.
   - `FirstOrderNetwork.IsYNetwork.card_sub_maxDisjointCoverSize_le_mul_maxOrder` and
     `FirstOrderNetwork.IsYNetwork.div_maxOrder_le_higherOrderHeteroCount` establish the lower
     bound `(n - |Z|) / n̂_M ≤ Ŝ` of Eq..
   - `FirstOrderNetwork.IsYNetwork.exists_higherOrderHetero_le_upper` constructs the witness
     realizing the upper bound `Ŝ = n - |Z|` of Eq..

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrderNetwork.IsYNetwork.not_isStructurallyOutputControllable_of_isHomogeneous`
- `FirstOrderNetwork.IsYNetwork.isDisjointCoverable_iff_stems`
- `FirstOrderNetwork.IsYNetwork.exists_genericControllabilityDim_bounds`
- `FirstOrderNetwork.IsYNetwork.card_sub_maxDisjointCoverSize_le_mul_maxOrder`
- `FirstOrderNetwork.IsYNetwork.div_maxOrder_le_higherOrderHeteroCount`
- `FirstOrderNetwork.IsYNetwork.exists_higherOrderHetero_le_upper`
- `FirstOrderNetwork.minHigherOrderHeteroCount`,
  `FirstOrderNetwork.IsYNetwork.minHigherOrderHeteroCount_bounds`

## Source correspondence

- Section IV.D, Proposition 2 (`\label{prop:not_str_out_ctrb}`, lines 387–405):
  `FirstOrderNetwork.IsYNetwork.not_isStructurallyOutputControllable_of_isHomogeneous`.
- Section IV.D, Theorem 3 (`\label{prop:bounds}`, Eq. `\label{eq:bounds}` and
  Eq. `\label{eq:lower-bound_new}`, lines 412–440):
  `FirstOrderNetwork.IsYNetwork.exists_genericControllabilityDim_bounds`,
  `FirstOrderNetwork.IsYNetwork.card_sub_maxDisjointCoverSize_le_mul_maxOrder`,
  `FirstOrderNetwork.IsYNetwork.div_maxOrder_le_higherOrderHeteroCount`,
  `FirstOrderNetwork.IsYNetwork.exists_higherOrderHetero_le_upper`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17417

/-! ### 1. Local Bridge Equalities and Directed-Walk Collapse -/

section WalkCollapse

private lemma firstOrder_aMask_eq {V U : Type*} [DecidableEq V]
    (net : FirstOrderNetwork V U) (i j : V) :
    net.toStructuredSystem.aMask i j = (decide (i ≠ j) && net.adj j i) := rfl

private lemma firstOrder_bMask_eq {V U : Type*} [DecidableEq V]
    (net : FirstOrderNetwork V U) (i : V) (s : U) :
    net.toStructuredSystem.bMask i s = net.inputAdj s i := rfl

private lemma firstOrder_isStructurallyControllable_iff {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] (net : FirstOrderNetwork V U) :
    net.IsStructurallyControllable ↔ net.toStructuredSystem.IsStructurallyControllable :=
  Iff.rfl

private lemma ext_aMask_eq {V U : Type*} [DecidableEq V]
    (net : FirstOrderNetwork V U) (ext : ExtendedNetwork V U) (p q : ExtState ext.subsysDim) :
    (ext.toStructuredSystem net).aMask p q =
      (if h : p.1 = q.1 then
        ext.isHetero p.1 && ext.intraMask p.1 p.2 (h ▸ q.2)
      else
        net.adj q.1 p.1 && ext.interMask p.1 q.1 p.2 q.2) := rfl

private lemma ext_bMask_eq {V U : Type*} [DecidableEq V]
    (net : FirstOrderNetwork V U) (ext : ExtendedNetwork V U) (p : ExtState ext.subsysDim)
    (s : U) :
    (ext.toStructuredSystem net).bMask p s =
      (net.inputAdj s p.1 && ext.inMask p.1 s p.2) := rfl

private lemma ext_order_eq {V U : Type*} (ext : ExtendedNetwork V U) (i : V) :
    ext.order i = ext.subsysDim i + 1 := rfl

private lemma ext_higherOrderHeteroCount_eq {V U : Type*} [Fintype V]
    (ext : ExtendedNetwork V U) :
    ext.higherOrderHeteroCount =
      (Finset.univ.filter fun i : V ↦ 0 < ext.subsysDim i ∧ ext.isHetero i = true).card := rfl

private lemma mem_allPaths_iff {V U : Type*} {C : StemCycleCover V U}
    {P : List (SystemNode V U)} :
    P ∈ C.allPaths ↔ P ∈ C.stems ∨ P ∈ C.cycles :=
  List.mem_append

private lemma isVertexDisjoint_iff_pairwise {V U : Type*} {C : StemCycleCover V U} :
    C.IsVertexDisjoint ↔ (C.stems ++ C.cycles).Pairwise List.Disjoint :=
  Iff.rfl

private lemma closedWalk_slice_of_not_nodup {α : Type*} {D : Digraph α} {xs : List α}
    (hch : xs.IsChain D.Adj) (hnd : ¬ xs.Nodup) :
    ∃ ys : List α, ∃ (hne : ys ≠ []),
      ys.length < xs.length ∧ ys.IsChain D.Adj ∧ D.Adj (ys.getLast hne) (ys.head hne) := by
  have hninj : ¬ Function.Injective (fun k : Fin xs.length ↦ xs[k]) := by
    simpa [List.nodup_iff_injective_getElem] using hnd
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij_eq, hij_ne⟩ := hninj
  have hne : i ≠ j := fun h ↦ hij_ne (Fin.ext h)
  obtain ⟨a, b, ha, hb, hab, heq⟩ :
      ∃ a b : ℕ, ∃ (_ : a < xs.length) (_ : b < xs.length), a < b ∧ xs[a] = xs[b] := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hi, hj, hlt, hij_eq⟩
    · exact ⟨j, i, hj, hi, hlt, hij_eq.symm⟩
  let ys : List α := (xs.drop a).take (b - a)
  have hmin : min (b - a) (xs.length - a) = b - a := by omega
  have hys_len : ys.length = b - a := by
    simpa [ys, List.length_take, List.length_drop] using hmin
  have hys_ne : ys ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hys_last : ys.getLast hys_ne = xs[b - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]
    simp only [ys, List.getElem_take, List.getElem_drop]
    congr 1; rw [hys_len]; omega
  have hys_head : ys.head hys_ne = xs[a] := by
    rw [List.head_eq_getElem_zero]
    simp only [ys, List.getElem_take, List.getElem_drop, add_zero]
  have hstep : D.Adj (xs[b - 1]'(by omega)) xs[b] := by
    have hget := (List.isChain_iff_getElem.mp hch) (b - 1) (by omega)
    have hidx : (b - 1) + 1 = b := by omega
    simpa [hidx] using hget
  refine ⟨ys, hys_ne, by omega, (hch.drop a).take (b - a), ?_⟩
  rw [hys_last, hys_head, heq]
  exact hstep

private lemma exists_isDirectedCycle_of_closedWalk {α : Type*} {D : Digraph α} :
    ∀ n : ℕ, ∀ xs : List α, xs.length = n → ∀ hne : xs ≠ [],
      xs.IsChain D.Adj → D.Adj (xs.getLast hne) (xs.head hne) →
      ∃ Q : List α, D.IsDirectedCycle Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hlen hne hch hclose
    by_cases hnd : xs.Nodup
    · exact ⟨xs, hne, hnd, hch, hclose⟩
    · obtain ⟨ys, hys_ne, hys_lt, hys_ch, hys_cl⟩ := closedWalk_slice_of_not_nodup hch hnd
      exact ih ys.length (hlen ▸ hys_lt) ys rfl hys_ne hys_ch hys_cl

private lemma nodup_of_isChain_of_acyclic {α : Type*} {D : Digraph α}
    (hacyc : ∀ Q : List α, ¬ D.IsDirectedCycle Q) {P : List α} (hch : P.IsChain D.Adj) :
    P.Nodup := by
  by_contra hnd
  obtain ⟨ys, hne, _, hys_ch, hys_cl⟩ := closedWalk_slice_of_not_nodup hch hnd
  obtain ⟨Q, hQ⟩ := exists_isDirectedCycle_of_closedWalk ys.length ys rfl hne hys_ch hys_cl
  exact hacyc Q hQ

private def collapseRuns {V : Type*} [DecidableEq V] {d : V → ℕ} : List (ExtState d) → List V
  | [] => []
  | [q] => [q.1]
  | q₁ :: q₂ :: rest =>
    if q₁.1 = q₂.1 then collapseRuns (q₂ :: rest) else q₁.1 :: collapseRuns (q₂ :: rest)

private lemma collapseRuns_ne_nil {V : Type*} [DecidableEq V] {d : V → ℕ} :
    ∀ {xs : List (ExtState d)}, xs ≠ [] → collapseRuns xs ≠ []
  | [], hne => (hne rfl).elim
  | [_], _ => List.cons_ne_nil _ _
  | _ :: q₂ :: rest, _ => by
    dsimp [collapseRuns]
    split_ifs
    · exact collapseRuns_ne_nil (List.cons_ne_nil q₂ rest)
    · simp

private lemma collapseRuns_head? {V : Type*} [DecidableEq V] {d : V → ℕ} :
    ∀ xs : List (ExtState d), (collapseRuns xs).head? = xs.head?.map (·.1)
  | [] => rfl
  | [_] => rfl
  | q₁ :: q₂ :: rest => by
    dsimp [collapseRuns]
    split_ifs with h
    · simpa [h] using collapseRuns_head? (q₂ :: rest)
    · rfl

private lemma collapseRuns_getLast? {V : Type*} [DecidableEq V] {d : V → ℕ} :
    ∀ xs : List (ExtState d), (collapseRuns xs).getLast? = xs.getLast?.map (·.1)
  | [] => rfl
  | [_] => rfl
  | _ :: q₂ :: rest => by
    have ih := collapseRuns_getLast? (q₂ :: rest)
    have hne := collapseRuns_ne_nil (List.cons_ne_nil q₂ rest)
    dsimp [collapseRuns]
    split_ifs
    · simpa [List.getLast?_cons_cons] using ih
    · rwa [List.getLast?_cons_of_ne_nil hne, List.getLast?_cons_cons]

private lemma mem_collapseRuns_iff {V : Type*} [DecidableEq V] {d : V → ℕ} :
    ∀ (xs : List (ExtState d)) (i : V), i ∈ collapseRuns xs ↔ ∃ q ∈ xs, q.1 = i
  | [], _ => by simp [collapseRuns]
  | [q], _ => by simp [collapseRuns, eq_comm]
  | q₁ :: q₂ :: rest, i => by
    have ih := mem_collapseRuns_iff (q₂ :: rest) i
    dsimp [collapseRuns]
    split_ifs with h
    · rw [ih]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨q₂, List.mem_cons_self, h.symm⟩
        · exact ⟨q, hq', rfl⟩
    · rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨q, hq, rfl⟩)
        · exact ⟨q₁, List.mem_cons_self, rfl⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact .inl rfl
        · exact .inr ⟨q, hq', rfl⟩

private lemma ext_adj_proj_of_ne {V U : Type*} [DecidableEq V] {net : FirstOrderNetwork V U}
    {ext : ExtendedNetwork V U} {p q : ExtState ext.subsysDim} (hne : p.1 ≠ q.1)
    (hadj : (ext.systemDigraph net).Adj (.inl p) (.inl q)) :
    net.systemDigraph.Adj (.inl p.1) (.inl q.1) := by
  rw [StructuredSystem.systemDigraph_adj_inl_inl, ext_aMask_eq] at hadj
  rw [StructuredSystem.systemDigraph_adj_inl_inl, firstOrder_aMask_eq]
  split_ifs at hadj with h
  · exact (hne.symm h).elim
  · rw [Bool.and_eq_true] at hadj
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hne.symm, hadj.1⟩

private lemma ext_isHetero_of_same_fiber {V U : Type*} [DecidableEq V] {net : FirstOrderNetwork V U}
    {ext : ExtendedNetwork V U} {p q : ExtState ext.subsysDim} (heq : p.1 = q.1)
    (hadj : (ext.systemDigraph net).Adj (.inl p) (.inl q)) :
    ext.isHetero p.1 = true := by
  rw [StructuredSystem.systemDigraph_adj_inl_inl, ext_aMask_eq] at hadj
  split_ifs at hadj with h
  · rw [Bool.and_eq_true] at hadj
    exact heq.symm ▸ hadj.1
  · exact (h heq.symm).elim

private lemma isChain_collapseRuns {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U} :
    ∀ {xs : List (ExtState ext.subsysDim)},
      xs.IsChain (fun p q ↦ (ext.systemDigraph net).Adj (.inl p) (.inl q)) →
      (collapseRuns xs).IsChain (fun a b ↦ net.systemDigraph.Adj (.inl a) (.inl b))
  | [], _ => List.IsChain.nil
  | [q], _ => List.isChain_singleton q.1
  | q₁ :: q₂ :: rest, hch => by
    rw [List.isChain_cons_cons] at hch
    have ih := isChain_collapseRuns hch.2
    dsimp [collapseRuns]
    split_ifs with heq
    · exact ih
    · have hhead : (collapseRuns (q₂ :: rest)).head? = some q₂.1 := collapseRuns_head? (q₂ :: rest)
      cases hcr : collapseRuns (q₂ :: rest) with
      | nil => exact absurd hcr (collapseRuns_ne_nil (List.cons_ne_nil q₂ rest))
      | cons b bs =>
        rw [hcr, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rw [hcr] at ih
        exact List.isChain_cons_cons.mpr ⟨ext_adj_proj_of_ne heq hch.1, ih⟩

private lemma collapseRuns_eq_head_of_mem {V : Type*} [DecidableEq V] {d : V → ℕ}
    {x y : ExtState d} {rest : List (ExtState d)}
    (hnd : (collapseRuns (x :: y :: rest)).Nodup) {w : ExtState d} (hw : w ∈ y :: rest)
    (hweq : w.1 = x.1) : x.1 = y.1 := by
  by_contra hne
  have hcr : collapseRuns (x :: y :: rest) = x.1 :: collapseRuns (y :: rest) := by
    simp [collapseRuns, hne]
  rw [hcr, List.nodup_cons] at hnd
  exact hnd.1 ((mem_collapseRuns_iff (y :: rest) x.1).mpr ⟨w, hw, hweq⟩)

private lemma isHetero_of_dup_fiber {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U} :
    ∀ {xs : List (ExtState ext.subsysDim)},
      xs.IsChain (fun p q ↦ (ext.systemDigraph net).Adj (.inl p) (.inl q)) →
      (collapseRuns xs).Nodup →
      ∀ {a b : ℕ} (ha : a < xs.length) (hb : b < xs.length),
        a < b → xs[a].1 = xs[b].1 → ext.isHetero xs[a].1 = true
  | [], _, _, _, _, ha, _, _, _ => by simp at ha
  | [_], _, _, _, _, ha, hb, _, _ => by simp only [List.length_singleton] at ha hb; omega
  | x :: y :: rest, hch, hnd, a, b, ha, hb, hlt, heq => by
    rw [List.isChain_cons_cons] at hch
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        have hb' : b' < (y :: rest).length := by simp only [List.length_cons] at hb ⊢; omega
        have hxy := collapseRuns_eq_head_of_mem hnd (List.getElem_mem hb') heq.symm
        exact ext_isHetero_of_same_fiber hxy hch.1
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have hnd' : (collapseRuns (y :: rest)).Nodup := by
          dsimp [collapseRuns] at hnd
          split_ifs at hnd
          · exact hnd
          · exact (List.nodup_cons.mp hnd).2
        have ha' : a' < (y :: rest).length := by simp only [List.length_cons] at ha ⊢; omega
        have hb' : b' < (y :: rest).length := by simp only [List.length_cons] at hb ⊢; omega
        exact isHetero_of_dup_fiber hch.2 hnd' ha' hb' (by omega) heq

private lemma isChain_inl_of_isChain_map_inl {V U : Type*} {D : Digraph (SystemNode V U)}
    {xs : List V} (h : (xs.map Sum.inl).IsChain D.Adj) :
    xs.IsChain (fun a b ↦ D.Adj (.inl a) (.inl b)) := by
  rwa [List.isChain_map] at h

private lemma ext_elemCycle_same_fiber_and_isHetero {V U : Type*} [Finite V] [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U} (hY : net.IsYNetwork)
    {Q : List (SystemNode (ExtState ext.subsysDim) U)}
    (hQ : IsElemCycle (ext.systemDigraph net) Q) :
    ∃ i : V, ext.isHetero i = true ∧ ∀ w ∈ Q, ∃ r : Fin (ext.subsysDim i + 1), w = .inl ⟨i, r⟩ := by
  obtain ⟨xs, hxs_ne, _, hQeq⟩ := IsElemCycle.eq_map_inl hQ
  have hQch : Q.IsChain (ext.systemDigraph net).Adj := hQ.2.2.1
  have hQcl : (ext.systemDigraph net).Adj (Q.getLast hQ.1) (Q.head hQ.1) := hQ.2.2.2
  have hxs_ch : xs.IsChain (fun p q ↦ (ext.systemDigraph net).Adj (.inl p) (.inl q)) :=
    isChain_inl_of_isChain_map_inl (hQeq ▸ hQch)
  have hxs_cl :
      (ext.systemDigraph net).Adj (.inl (xs.getLast hxs_ne)) (.inl (xs.head hxs_ne)) := by
    subst hQeq
    simpa only [List.getLast_map, List.head_map] using hQcl
  let ys := collapseRuns xs
  have hys_ne : ys ≠ [] := collapseRuns_ne_nil hxs_ne
  have hys_ch : ys.IsChain (fun a b ↦ net.systemDigraph.Adj (.inl a) (.inl b)) :=
    isChain_collapseRuns hxs_ch
  have hys_nd : ys.Nodup :=
    (List.nodup_map_iff Sum.inl_injective).mp
      (nodup_of_isChain_of_acyclic hY.isAcyclic ((List.isChain_map Sum.inl).mpr hys_ch))
  have hys_len : ys.length ≤ 1 := by
    by_contra hgt
    have hge : 2 ≤ ys.length := by omega
    have hhead : ys.head hys_ne = (xs.head hxs_ne).1 := by
      have hh := collapseRuns_head? xs
      rw [List.head?_eq_some_head hys_ne, List.head?_eq_some_head hxs_ne] at hh
      exact Option.some.inj hh
    have hlast : ys.getLast hys_ne = (xs.getLast hxs_ne).1 := by
      have hl := collapseRuns_getLast? xs
      rw [List.getLast?_eq_some_getLast hys_ne, List.getLast?_eq_some_getLast hxs_ne] at hl
      exact Option.some.inj hl
    by_cases hfl : (xs.getLast hxs_ne).1 = (xs.head hxs_ne).1
    · have h0_lt : 0 < ys.length := by omega
      have hlast_lt : ys.length - 1 < ys.length := by omega
      have h0_eq_last : ys[0]'h0_lt = ys[ys.length - 1]'hlast_lt := by
        rw [← List.head_eq_getElem_zero hys_ne, ← List.getLast_eq_getElem hys_ne, hhead, hlast, hfl]
      have hidx := (List.nodup_iff_injective_getElem.mp hys_nd)
        (a₁ := ⟨0, h0_lt⟩) (a₂ := ⟨ys.length - 1, hlast_lt⟩) h0_eq_last
      have : (0 : ℕ) = ys.length - 1 := Fin.mk.inj hidx
      omega
    · have hcl_net : net.systemDigraph.Adj (.inl (ys.getLast hys_ne)) (.inl (ys.head hys_ne)) := by
        rw [hlast, hhead]
        exact ext_adj_proj_of_ne hfl hxs_cl
      have hymap_ne : (ys.map (Sum.inl : V → SystemNode V U)) ≠ [] :=
        List.map_eq_nil_iff.not.mpr hys_ne
      have hymap_ch : (ys.map (Sum.inl : V → SystemNode V U)).IsChain net.systemDigraph.Adj :=
        (List.isChain_map Sum.inl).mpr hys_ch
      have hymap_cl : net.systemDigraph.Adj
          ((ys.map (Sum.inl : V → SystemNode V U)).getLast hymap_ne)
          ((ys.map (Sum.inl : V → SystemNode V U)).head hymap_ne) := by
        simpa [List.getLast_map, List.head_map] using hcl_net
      obtain ⟨C₀, hC₀⟩ := exists_isDirectedCycle_of_closedWalk _ _ rfl hymap_ne hymap_ch hymap_cl
      exact hY.isAcyclic C₀ hC₀
  cases hys_eq : ys with
  | nil => exact absurd hys_eq hys_ne
  | cons i₀ rest =>
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp [hys_eq] at hys_len
    subst hrest
    have hall : ∀ q ∈ xs, q.1 = i₀ := fun q hq ↦ by
      have hmem : q.1 ∈ ys := (mem_collapseRuns_iff xs q.1).mpr ⟨q, hq, rfl⟩
      simpa [hys_eq] using hmem
    have hhet : ext.isHetero i₀ = true := by
      cases xs with
      | nil => exact (hxs_ne rfl).elim
      | cons q₀ rest₀ =>
        cases rest₀ with
        | nil =>
          have hq₀ : q₀.1 = i₀ := hall q₀ List.mem_cons_self
          have hself : (ext.systemDigraph net).Adj (.inl q₀) (.inl q₀) := by simpa using hxs_cl
          exact hq₀ ▸ ext_isHetero_of_same_fiber rfl hself
        | cons q₁ _ =>
          rw [List.isChain_cons_cons] at hxs_ch
          have hq₀ : q₀.1 = i₀ := hall q₀ List.mem_cons_self
          have hq₁ : q₁.1 = i₀ := hall q₁ (List.mem_cons_of_mem _ List.mem_cons_self)
          exact hq₀ ▸ ext_isHetero_of_same_fiber (hq₀.trans hq₁.symm) hxs_ch.1
    refine ⟨i₀, hhet, fun w hw ↦ ?_⟩
    rw [hQeq, List.mem_map] at hw
    obtain ⟨⟨j, r⟩, hj, rfl⟩ := hw
    have hj_eq : j = i₀ := hall ⟨j, r⟩ hj
    subst hj_eq
    exact ⟨r, rfl⟩

private def collapseStem {V U : Type*} [DecidableEq V] {d : V → ℕ} :
    List (SystemNode (ExtState d) U) → List (SystemNode V U)
  | .inr u :: rest => .inr u :: (collapseRuns (rest.filterMap Sum.getLeft?)).map .inl
  | _ => []

private lemma filterMap_getLeft?_map_inl {α β : Type*} (l : List α) :
    (l.map (Sum.inl : α → α ⊕ β)).filterMap Sum.getLeft? = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma ext_stem_collapse {V U : Type*} [Finite V] [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U} (hY : net.IsYNetwork)
    {S : List (SystemNode (ExtState ext.subsysDim) U)}
    (hS : IsStem (ext.systemDigraph net) S) :
    ∃ (u : U) (xs : List V),
      S.head? = some (.inr u) ∧
      collapseStem S = .inr u :: xs.map .inl ∧
      IsStem net.systemDigraph (collapseStem S) ∧
      (∀ q : ExtState ext.subsysDim, .inl q ∈ S → .inl q.1 ∈ collapseStem S) ∧
      (∀ i : V, ext.isHetero i = false →
        ∀ q₁ q₂ : ExtState ext.subsysDim, .inl q₁ ∈ S → .inl q₂ ∈ S →
          q₁.1 = i → q₂.1 = i → q₁ = q₂) := by
  obtain ⟨u, qs, hqs_ne, _, hSeq⟩ := IsStem.eq_inr_cons_map_inl hS
  have hS_ch := hS.1.isChain
  rw [hSeq] at hS_ch
  cases hqs_eq : qs with
  | nil => exact (hqs_ne hqs_eq).elim
  | cons q₀ _ =>
    rw [hqs_eq, List.map_cons, List.isChain_cons_cons] at hS_ch
    have hq0_adj : (ext.systemDigraph net).Adj (.inr u) (.inl q₀) := hS_ch.1
    have hqs_ch : qs.IsChain (fun p q ↦ (ext.systemDigraph net).Adj (.inl p) (.inl q)) := by
      have htail : (qs.map Sum.inl).IsChain (ext.systemDigraph net).Adj := by
        rw [hqs_eq, List.map_cons]; exact hS_ch.2
      exact isChain_inl_of_isChain_map_inl htail
    have hfm :
        (qs.map
            (Sum.inl : ExtState ext.subsysDim → SystemNode (ExtState ext.subsysDim) U)).filterMap
          Sum.getLeft? = qs := filterMap_getLeft?_map_inl qs
    have hcs_eq : collapseStem S = .inr u :: (collapseRuns qs).map .inl := by
      rw [hSeq, collapseStem, hfm]
    have hys_ne : collapseRuns qs ≠ [] := collapseRuns_ne_nil hqs_ne
    have hys_ch : (collapseRuns qs).IsChain (fun a b ↦ net.systemDigraph.Adj (.inl a) (.inl b)) :=
      isChain_collapseRuns hqs_ch
    have hhead_ys : (collapseRuns qs).head? = some q₀.1 := by
      rw [collapseRuns_head?, hqs_eq]; rfl
    have hlast_ys : ∃ v : V, (collapseRuns qs).getLast? = some v := by
      rw [collapseRuns_getLast?]
      cases hgl : qs.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hqs_ne
      | some ql => exact ⟨ql.1, rfl⟩
    have hnet_head : net.systemDigraph.Adj (.inr u) (.inl q₀.1) := by
      rw [StructuredSystem.systemDigraph_adj_inr_inl, ext_bMask_eq, Bool.and_eq_true] at hq0_adj
      rw [StructuredSystem.systemDigraph_adj_inr_inl, firstOrder_bMask_eq]
      exact hq0_adj.1
    have hcs_ch : (collapseStem S).IsChain net.systemDigraph.Adj := by
      rw [hcs_eq]
      cases hcr : collapseRuns qs with
      | nil => exact (hys_ne hcr).elim
      | cons y₀ yrest =>
        rw [hcr, List.head?_cons, Option.some.injEq] at hhead_ys
        subst hhead_ys
        rw [hcr] at hys_ch
        exact List.isChain_cons_cons.mpr ⟨hnet_head, (List.isChain_map Sum.inl).mpr hys_ch⟩
    have hcs_nd : (collapseStem S).Nodup := nodup_of_isChain_of_acyclic hY.isAcyclic hcs_ch
    have hys_nd : (collapseRuns qs).Nodup := by
      rw [hcs_eq] at hcs_nd
      exact (List.nodup_map_iff Sum.inl_injective).mp (List.nodup_cons.mp hcs_nd).2
    have hcs_stem : IsStem net.systemDigraph (collapseStem S) := by
      refine ⟨⟨by simp [hcs_eq], hcs_nd, hcs_ch⟩, ⟨u, by simp [hcs_eq]⟩, ?_⟩
      obtain ⟨v, hv⟩ := hlast_ys
      refine ⟨v, ?_⟩
      rw [hcs_eq, List.getLast?_cons_of_ne_nil (by simp [hys_ne]), List.getLast?_map, hv]
      rfl
    have hmem_qs : ∀ {q : ExtState ext.subsysDim}, .inl q ∈ S → q ∈ qs := by
      intro q hq
      rw [hSeq, List.mem_cons] at hq
      rcases hq with h | h
      · cases h
      · obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
        exact Sum.inl.inj heq ▸ hx
    refine ⟨u, collapseRuns qs, by simp [hSeq], hcs_eq, hcs_stem, ?_, ?_⟩
    · intro q hq
      rw [hcs_eq]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨q.1, (mem_collapseRuns_iff qs q.1).mpr ⟨q, hmem_qs hq, rfl⟩, rfl⟩)
    · intro i hi q₁ q₂ hq₁ hq₂ h1 h2
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (hmem_qs hq₁)
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem (hmem_qs hq₂)
      by_contra hne
      have hab : a ≠ b := fun h ↦ hne (by subst h; rfl)
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · have hhet := isHetero_of_dup_fiber hqs_ch hys_nd ha hb hlt (h1.trans h2.symm)
        rw [h1, hi] at hhet; cases hhet
      · have hhet := isHetero_of_dup_fiber hqs_ch hys_nd hb ha hlt (h2.trans h1.symm)
        rw [h2, hi] at hhet; cases hhet

private lemma ext_cover_stems_fiber_disjoint {V U : Type*} [Finite V] [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U} (hY : net.IsYNetwork)
    {C : StemCycleCover (ExtState ext.subsysDim) U}
    (hval : C.IsValidIn (ext.systemDigraph net)) (hdisj : C.IsVertexDisjoint)
    {i j : Fin C.stems.length} (hij : i ≠ j) {q₁ q₂ : ExtState ext.subsysDim}
    (hq₁ : Sum.inl q₁ ∈ C.stems[i]) (hq₂ : Sum.inl q₂ ∈ C.stems[j]) : q₁.1 ≠ q₂.1 := by
  intro hfib
  have hncrit := (StemCycleCover.isVertexDisjoint_iff_not_critical hval).mp hdisj
  have hnsame : ¬ C.HasSameInputStems := fun h ↦ hncrit (.inr (.inr (.inr h)))
  obtain ⟨u₁, _, hu₁, hcs₁, hst₁, hm₁, _⟩ :=
    ext_stem_collapse hY (hval.1 C.stems[i] (List.getElem_mem i.isLt))
  obtain ⟨u₂, _, hu₂, hcs₂, hst₂, hm₂, _⟩ :=
    ext_stem_collapse hY (hval.1 C.stems[j] (List.getElem_mem j.isLt))
  have hune : u₁ ≠ u₂ := fun hu ↦ hnsame ⟨i, j, u₁, hij, hu₁, hu ▸ hu₂⟩
  have hdisj_c := hY.stems_disjoint_of_diff_input hst₁ hst₂
    (by rw [hcs₁]; rfl) (by rw [hcs₂]; rfl) hune
  exact hdisj_c (hm₁ q₁ hq₁) (hfib ▸ hm₂ q₂ hq₂)

private lemma card_stemSubsystems_le_maxDisjointCoverSize {V U : Type*} [Finite V] [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U} (hY : net.IsYNetwork)
    {C_ext : StemCycleCover (ExtState ext.subsysDim) U}
    (hval : C_ext.IsValidIn (ext.systemDigraph net)) (hdisj : C_ext.IsVertexDisjoint)
    {Z : Finset V}
    (hZ : ∀ i ∈ Z, ∃ S ∈ C_ext.stems, ∃ r : Fin (ext.subsysDim i + 1), Sum.inl ⟨i, r⟩ ∈ S) :
    Z.card ≤ net.toStructuredSystem.maxDisjointCoverSize := by
  let stems : List (List (SystemNode V U)) := C_ext.stems.map collapseStem
  let C : StemCycleCover V U := ⟨stems, []⟩
  have hC_val : C.IsValidIn net.systemDigraph := by
    refine ⟨fun S hS ↦ ?_, fun _ hQ ↦ by cases hQ⟩
    obtain ⟨S_ext, hS_ext, rfl⟩ := List.mem_map.mp hS
    obtain ⟨_, _, _, _, hst, _, _⟩ := ext_stem_collapse hY (hval.1 S_ext hS_ext)
    exact hst
  have hC_disj : C.IsVertexDisjoint := by
    rw [isVertexDisjoint_iff_pairwise]
    dsimp only [C, stems]
    rw [List.append_nil, List.pairwise_iff_getElem]
    intro a b ha hb hlt
    rw [List.length_map] at ha hb
    rw [List.getElem_map, List.getElem_map]
    have hncrit := (StemCycleCover.isVertexDisjoint_iff_not_critical hval).mp hdisj
    have hnsame : ¬ C_ext.HasSameInputStems := fun h ↦ hncrit (.inr (.inr (.inr h)))
    have hab : (⟨a, ha⟩ : Fin C_ext.stems.length) ≠ ⟨b, hb⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    obtain ⟨u₁, _, hu₁, hcs₁, hst₁, _, _⟩ :=
      ext_stem_collapse hY (hval.1 C_ext.stems[a] (List.getElem_mem ha))
    obtain ⟨u₂, _, hu₂, hcs₂, hst₂, _, _⟩ :=
      ext_stem_collapse hY (hval.1 C_ext.stems[b] (List.getElem_mem hb))
    have hune : u₁ ≠ u₂ := fun hu ↦ hnsame ⟨⟨a, ha⟩, ⟨b, hb⟩, u₁, hab, hu₁, hu ▸ hu₂⟩
    exact hY.stems_disjoint_of_diff_input hst₁ hst₂ (by rw [hcs₁]; rfl) (by rw [hcs₂]; rfl) hune
  have hC_cov : C.CoversSet Z := by
    intro i hi
    obtain ⟨S, hS, r, hrS⟩ := hZ i hi
    obtain ⟨_, _, _, _, _, hm, _⟩ := ext_stem_collapse hY (hval.1 S hS)
    exact ⟨collapseStem S, mem_allPaths_iff.mpr (.inl (List.mem_map.mpr ⟨S, hS, rfl⟩)),
      hm ⟨i, r⟩ hrS⟩
  exact net.toStructuredSystem.card_le_maxDisjointCoverSize ⟨C, hC_val, hC_disj, hC_cov⟩

private lemma ext_cover_stems_unique_fiber {V U : Type*} [Finite V] [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U} (hY : net.IsYNetwork)
    {C_ext : StemCycleCover (ExtState ext.subsysDim) U}
    (hval : C_ext.IsValidIn (ext.systemDigraph net)) (hdisj : C_ext.IsVertexDisjoint)
    {i : V} (hf : ext.isHetero i = false) {q₁ q₂ : ExtState ext.subsysDim}
    (hq₁ : q₁.1 = i) (hq₂ : q₂.1 = i)
    (hP₁ : ∃ P₁ ∈ C_ext.allPaths, Sum.inl q₁ ∈ P₁)
    (hP₂ : ∃ P₂ ∈ C_ext.allPaths, Sum.inl q₂ ∈ P₂) :
    q₁ = q₂ := by
  have in_stems {q : ExtState ext.subsysDim} (hq : q.1 = i)
      (hP : ∃ P ∈ C_ext.allPaths, Sum.inl q ∈ P) : ∃ S ∈ C_ext.stems, Sum.inl q ∈ S := by
    obtain ⟨P, hP, hqP⟩ := hP
    rcases mem_allPaths_iff.mp hP with hS | hQ
    · exact ⟨P, hS, hqP⟩
    · obtain ⟨i₀, hi₀, hall⟩ := ext_elemCycle_same_fiber_and_isHetero hY (hval.2 P hQ)
      obtain ⟨_, hw⟩ := hall (.inl q) hqP
      have hqi₀ : q.1 = i₀ := congrArg (·.1) (Sum.inl.inj hw)
      rw [← hqi₀, hq, hf] at hi₀
      cases hi₀
  obtain ⟨S₁, hS₁, hqS₁⟩ := in_stems hq₁ hP₁
  obtain ⟨S₂, hS₂, hqS₂⟩ := in_stems hq₂ hP₂
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hS₁
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hS₂
  by_cases hab : (⟨a, ha⟩ : Fin C_ext.stems.length) = ⟨b, hb⟩
  · have hab_val : a = b := congrArg Fin.val hab
    subst hab_val
    obtain ⟨_, _, _, _, _, _, huniq⟩ :=
      ext_stem_collapse hY (hval.1 C_ext.stems[a] (List.getElem_mem ha))
    exact huniq i hf q₁ q₂ hqS₁ hqS₂ hq₁ hq₂
  · exact absurd (hq₁.trans hq₂.symm)
      (ext_cover_stems_fiber_disjoint hY hval hdisj hab hqS₁ hqS₂)

end WalkCollapse

/-! ### 2. Impossibility under Homogeneous Local Dynamics (Proposition 2) -/

section HomogeneousImpossibility

/-- **Proposition 2**: if `net` is a Y-network, no extended
network `ext` with homogeneous internal dynamics (`ext.IsHomogeneous`) is structurally output
controllable, regardless of local subsystem dimensions and interconnection/input sparsity masks. -/
theorem FirstOrderNetwork.IsYNetwork.not_isStructurallyOutputControllable_of_isHomogeneous
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (hY : net.IsYNetwork) (hhom : ext.IsHomogeneous) :
    ¬ ext.IsStructurallyOutputControllable net := by
  intro hout
  have hle_dc : Fintype.card V ≤ (ext.toStructuredSystem net).genericControllabilityDim :=
    ExtendedNetwork.card_le_genericControllabilityDim_of_isStructurallyOutputControllable hout
  have hle_max :
      (ext.toStructuredSystem net).genericControllabilityDim ≤
        (ext.toStructuredSystem net).maxDisjointCoverSize :=
    (ext.toStructuredSystem net).genericControllabilityDim_le_maxDisjointCoverSize
  obtain ⟨Z_ext, ⟨C_ext, hval, hdisj, hcov⟩, hZcard⟩ :=
    (ext.toStructuredSystem net).exists_disjointCoverable_card_eq
  let Z : Finset V := Z_ext.image (·.1)
  have hZ_le : Z.card ≤ net.toStructuredSystem.maxDisjointCoverSize := by
    refine card_stemSubsystems_le_maxDisjointCoverSize hY hval hdisj fun i hi ↦ ?_
    obtain ⟨⟨j, r⟩, hqZ, hj⟩ := Finset.mem_image.mp hi
    dsimp at hj
    subst hj
    obtain ⟨P, hP, hrP⟩ := hcov ⟨j, r⟩ hqZ
    rcases mem_allPaths_iff.mp hP with hS | hQ
    · exact ⟨P, hS, r, hrP⟩
    · obtain ⟨i₀, hi₀, _⟩ := ext_elemCycle_same_fiber_and_isHetero hY (hval.2 P hQ)
      rw [hhom i₀] at hi₀; cases hi₀
  have hinj : Set.InjOn (·.1) (Z_ext : Set (ExtState ext.subsysDim)) :=
    fun q₁ hq₁ q₂ hq₂ hfib ↦
      ext_cover_stems_unique_fiber hY hval hdisj (hhom q₁.1) rfl hfib.symm
        (hcov q₁ hq₁) (hcov q₂ hq₂)
  have hZext_eq : Z_ext.card = Z.card := (Finset.card_image_of_injOn hinj).symm
  have hmax_lt : net.toStructuredSystem.maxDisjointCoverSize < Fintype.card V := by
    have hnc : ¬ net.IsStructurallyControllable := hY.not_isStructurallyControllable
    rw [firstOrder_isStructurallyControllable_iff,
      net.toStructuredSystem.isStructurallyControllable_iff_genericControllabilityDim_eq,
      net.toStructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize hY.1] at hnc
    exact lt_of_le_of_ne net.toStructuredSystem.maxDisjointCoverSize_le_card hnc
  omega

end HomogeneousImpossibility

/-! ### 3. Bounds on Higher-Order Heterogeneous Subsystems (Theorem 3) -/

section BoundsTheorem

/-- Sharp intermediate stem-cycle dimension bound for extended
Y-networks: when every heterogeneous subsystem is higher-order, a valid vertex-disjoint
stem-cycle cover of `ext.systemDigraph net` induces subsystem subsets `Z_a, Z_c ⊆ V` with
`|Z_a| ≤ net.toStructuredSystem.maxDisjointCoverSize` and
`|V| ≤ d_c(ext) ≤ |Z_a| + ∑_{i ∈ Z_a} (n̂_i - 1) + ∑_{i ∈ Z_c \ Z_a} n̂_i`, as well as
`d_c(ext) ≤ |Z_a| + ext.higherOrderHeteroCount * ext.maxOrder`. -/
theorem FirstOrderNetwork.IsYNetwork.exists_genericControllabilityDim_bounds
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (hY : net.IsYNetwork) (hout : ext.IsStructurallyOutputControllable net)
    (hhet : ∀ i : V, ext.isHetero i = true → 0 < ext.subsysDim i) :
    ∃ Z_a Z_c : Finset V,
      Z_a.card ≤ net.toStructuredSystem.maxDisjointCoverSize ∧
      Fintype.card V ≤ (ext.toStructuredSystem net).genericControllabilityDim ∧
      (ext.toStructuredSystem net).genericControllabilityDim ≤
        Z_a.card + (∑ i ∈ Z_a, (ext.order i - 1)) + ∑ i ∈ Z_c \ Z_a, ext.order i ∧
      (ext.toStructuredSystem net).genericControllabilityDim ≤
        Z_a.card + ext.higherOrderHeteroCount * ext.maxOrder := by
  classical
  have hle_dc : Fintype.card V ≤ (ext.toStructuredSystem net).genericControllabilityDim :=
    ExtendedNetwork.card_le_genericControllabilityDim_of_isStructurallyOutputControllable hout
  have hle_max :
      (ext.toStructuredSystem net).genericControllabilityDim ≤
        (ext.toStructuredSystem net).maxDisjointCoverSize :=
    (ext.toStructuredSystem net).genericControllabilityDim_le_maxDisjointCoverSize
  obtain ⟨Z_ext, ⟨C_ext, hval, hdisj, hcov⟩, hZcard⟩ :=
    (ext.toStructuredSystem net).exists_disjointCoverable_card_eq
  let Z_a : Finset V := Finset.univ.filter fun i : V ↦
    ∃ S ∈ C_ext.stems, ∃ r : Fin (ext.subsysDim i + 1), Sum.inl ⟨i, r⟩ ∈ S
  let Z_c : Finset V := Finset.univ.filter fun i : V ↦
    ∃ Q ∈ C_ext.cycles, ∃ r : Fin (ext.subsysDim i + 1), Sum.inl ⟨i, r⟩ ∈ Q
  let H : Finset V := Finset.univ.filter fun i : V ↦ 0 < ext.subsysDim i ∧ ext.isHetero i = true
  have hZ_a_le : Z_a.card ≤ net.toStructuredSystem.maxDisjointCoverSize :=
    card_stemSubsystems_le_maxDisjointCoverSize hY hval hdisj fun _ hi ↦
      (Finset.mem_filter.mp hi).2
  have hZc_het : ∀ i ∈ Z_c, ext.isHetero i = true := by
    intro i hi
    obtain ⟨Q, hQ, r, hrQ⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨i₀, hi₀, hall⟩ := ext_elemCycle_same_fiber_and_isHetero hY (hval.2 Q hQ)
    obtain ⟨_, hw⟩ := hall (.inl ⟨i, r⟩) hrQ
    cases Sum.inl.inj hw
    exact hi₀
  have hZc_H : ∀ i ∈ Z_c, i ∈ H := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhet i (hZc_het i hi), hZc_het i hi⟩
  let fiberCard (i : V) : ℕ := (Z_ext.filter fun q : ExtState ext.subsysDim ↦ q.1 = i).card
  have hZext_sum : Z_ext.card = ∑ i : V, fiberCard i :=
    Finset.card_eq_sum_card_fiberwise (f := fun q : ExtState ext.subsysDim ↦ q.1)
      (s := Z_ext) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hfiber_le_order (i : V) : fiberCard i ≤ ext.order i := by
    have hsub :
        (Z_ext.filter fun q : ExtState ext.subsysDim ↦ q.1 = i) ⊆
          (Finset.univ : Finset (Fin (ext.subsysDim i + 1))).image fun r ↦
            (⟨i, r⟩ : ExtState ext.subsysDim) := by
      rintro ⟨j, r⟩ hq
      have hj : j = i := (Finset.mem_filter.mp hq).2
      subst hj
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    calc
      fiberCard i ≤
          ((Finset.univ : Finset (Fin (ext.subsysDim i + 1))).image fun r ↦
            (⟨i, r⟩ : ExtState ext.subsysDim)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (ext.subsysDim i + 1))).card := Finset.card_image_le
      _ = ext.order i := by rw [ext_order_eq, Finset.card_univ, Fintype.card_fin]
  have hfiber_le_one {i : V} (hf : ext.isHetero i = false) : fiberCard i ≤ 1 :=
    Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦
      ext_cover_stems_unique_fiber hY hval hdisj hf
        (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2
        (hcov q₁ (Finset.mem_filter.mp hq₁).1) (hcov q₂ (Finset.mem_filter.mp hq₂).1)
  have hfiber_zero {i : V} (hna : i ∉ Z_a) (hnc : i ∉ Z_c) : fiberCard i = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨j, r⟩ hmem
    have hj : j = i := (Finset.mem_filter.mp hmem).2
    subst hj
    obtain ⟨P, hP, hrP⟩ := hcov ⟨j, r⟩ (Finset.mem_filter.mp hmem).1
    rcases mem_allPaths_iff.mp hP with hS | hQ
    · exact hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hS, r, hrP⟩)
    · exact hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hQ, r, hrP⟩)
  have hfiber_pointwise (i : V) :
      fiberCard i ≤
        (if i ∈ Z_a then 1 else 0) +
          (if i ∈ Z_a ∩ H then ext.order i - 1 else 0) +
          (if i ∈ Z_c \ Z_a then ext.order i else 0) := by
    by_cases hia : i ∈ Z_a
    · by_cases hiH : i ∈ H
      · have hpos := ext.order_pos i
        have h1 := hfiber_le_order i
        simp only [hia, ↓reduceIte, Finset.mem_inter, hiH, and_self, Finset.mem_sdiff,
          not_true_eq_false]
        omega
      · have hnf : ext.isHetero i = false := by
          by_contra ht
          have htrue : ext.isHetero i = true := Bool.eq_true_of_not_eq_false ht
          exact hiH (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hhet i htrue, htrue⟩)
        have h1 := hfiber_le_one hnf
        simp only [hia, ↓reduceIte, Finset.mem_inter, hiH, and_false, Finset.mem_sdiff,
          not_true_eq_false]
        omega
    · by_cases hic : i ∈ Z_c
      · have h1 := hfiber_le_order i
        simp only [hia, ↓reduceIte, Finset.mem_inter, false_and, Finset.mem_sdiff, hic,
          not_false_eq_true, and_self]
        omega
      · simp [hfiber_zero hia hic]
  have hsum_split :
      Z_ext.card ≤
        Z_a.card + (∑ i ∈ Z_a ∩ H, (ext.order i - 1)) + ∑ i ∈ Z_c \ Z_a, ext.order i := by
    rw [hZext_sum]
    calc
      ∑ i : V, fiberCard i
          ≤ ∑ i : V, ((if i ∈ Z_a then 1 else 0) +
              (if i ∈ Z_a ∩ H then ext.order i - 1 else 0) +
              (if i ∈ Z_c \ Z_a then ext.order i else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hfiber_pointwise i
      _ = (∑ i : V, if i ∈ Z_a then 1 else 0) +
            (∑ i : V, if i ∈ Z_a ∩ H then ext.order i - 1 else 0) +
            (∑ i : V, if i ∈ Z_c \ Z_a then ext.order i else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = Z_a.card + (∑ i ∈ Z_a ∩ H, (ext.order i - 1)) + ∑ i ∈ Z_c \ Z_a, ext.order i := by
          simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have hlb_new :
      Z_ext.card ≤ Z_a.card + (∑ i ∈ Z_a, (ext.order i - 1)) + ∑ i ∈ Z_c \ Z_a, ext.order i := by
    refine hsum_split.trans ?_
    gcongr
    exact Finset.inter_subset_left
  have hmul_max :
      (∑ i ∈ Z_a ∩ H, (ext.order i - 1)) + ∑ i ∈ Z_c \ Z_a, ext.order i ≤
        ext.higherOrderHeteroCount * ext.maxOrder := by
    have hdisj_AH : Disjoint (Z_a ∩ H) (Z_c \ Z_a) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).1
    have hsub_H : (Z_a ∩ H) ∪ (Z_c \ Z_a) ⊆ H :=
      Finset.union_subset Finset.inter_subset_right
        fun i hi ↦ hZc_H i (Finset.mem_sdiff.mp hi).1
    calc
      (∑ i ∈ Z_a ∩ H, (ext.order i - 1)) + ∑ i ∈ Z_c \ Z_a, ext.order i
          ≤ (∑ i ∈ Z_a ∩ H, ext.order i) + ∑ i ∈ Z_c \ Z_a, ext.order i := by
          gcongr with i _; omega
      _ = ∑ i ∈ (Z_a ∩ H) ∪ (Z_c \ Z_a), ext.order i := (Finset.sum_union hdisj_AH).symm
      _ ≤ ∑ i ∈ H, ext.order i := Finset.sum_le_sum_of_subset hsub_H
      _ ≤ ∑ _i ∈ H, ext.maxOrder := Finset.sum_le_sum fun i _ ↦ ext.order_le_maxOrder i
      _ = ext.higherOrderHeteroCount * ext.maxOrder := by
          rw [ext_higherOrderHeteroCount_eq]; simp [H]
  refine ⟨Z_a, Z_c, hZ_a_le, hle_dc, hle_max.trans (hZcard ▸ hlb_new), ?_⟩
  have hsum_bound : Z_ext.card ≤ Z_a.card + ext.higherOrderHeteroCount * ext.maxOrder := by
    calc
      Z_ext.card ≤ Z_a.card + (∑ i ∈ Z_a ∩ H, (ext.order i - 1)) +
          ∑ i ∈ Z_c \ Z_a, ext.order i := hsum_split
      _ = Z_a.card + ((∑ i ∈ Z_a ∩ H, (ext.order i - 1)) +
          ∑ i ∈ Z_c \ Z_a, ext.order i) := by rw [add_assoc]
      _ ≤ Z_a.card + ext.higherOrderHeteroCount * ext.maxOrder := Nat.add_le_add_left hmul_max _
  exact hle_max.trans (hZcard ▸ hsum_bound)

/-- **Theorem 3** (`\label{prop:bounds}`, Eq. `\label{eq:bounds}`, lower bound in `ℕ`): for any
extended Y-network that is structurally output controllable and in which every heterogeneous
subsystem is higher-order, `|V| - |Z| ≤ ext.higherOrderHeteroCount * ext.maxOrder`. -/
theorem FirstOrderNetwork.IsYNetwork.card_sub_maxDisjointCoverSize_le_mul_maxOrder
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (hY : net.IsYNetwork) (hout : ext.IsStructurallyOutputControllable net)
    (hhet : ∀ i : V, ext.isHetero i = true → 0 < ext.subsysDim i) :
    Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize ≤
      ext.higherOrderHeteroCount * ext.maxOrder := by
  obtain ⟨_, _, hZa_le, hle_dc, _, hdc_le⟩ :=
    hY.exists_genericControllabilityDim_bounds hout hhet
  omega

/-- **Theorem 3** (`\label{prop:bounds}`, Eq. `\label{eq:bounds}`, lower bound in `ℝ`): for any
extended Y-network over a nonempty state set that is structurally output controllable and in which
every heterogeneous subsystem is higher-order, `(n - |Z|) / n̂_M ≤ Ŝ`. -/
theorem FirstOrderNetwork.IsYNetwork.div_maxOrder_le_higherOrderHeteroCount
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Nonempty V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (hY : net.IsYNetwork) (hout : ext.IsStructurallyOutputControllable net)
    (hhet : ∀ i : V, ext.isHetero i = true → 0 < ext.subsysDim i) :
    ((Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize : ℕ) : ℝ) /
        (ext.maxOrder : ℝ) ≤
      (ext.higherOrderHeteroCount : ℝ) := by
  have hm_pos : (0 : ℝ) < ext.maxOrder := Nat.cast_pos.mpr ext.maxOrder_pos
  rw [div_le_iff₀ hm_pos]
  exact_mod_cast hY.card_sub_maxDisjointCoverSize_le_mul_maxOrder hout hhet

private lemma isStem_liftZero {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} (ext : ExtendedNetwork V U)
    (hin : ∀ i u r, ext.inMask i u r = true)
    (hinter : ∀ i j r c, ext.interMask i j r c = true)
    {S : List (SystemNode V U)} (hS : IsStem net.systemDigraph S) :
    IsStem (ext.systemDigraph net)
      (S.map (Sum.map (fun v : V ↦ (⟨v, ⟨0, Nat.succ_pos _⟩⟩ : ExtState ext.subsysDim)) id)) := by
  let lift0 : V → ExtState ext.subsysDim := fun v ↦ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
  have hlift0_inj : Function.Injective lift0 := fun _ _ h ↦ congrArg (·.1) h
  have hmap_inj : Function.Injective (Sum.map lift0 (id : U → U)) :=
    Sum.map_injective.mpr ⟨hlift0_inj, Function.injective_id⟩
  obtain ⟨hpath, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hS
  refine ⟨⟨List.map_eq_nil_iff.not.mpr hpath.ne_nil, hpath.nodup.map hmap_inj, ?_⟩,
    ⟨u, by rw [List.head?_map, hu]; rfl⟩, ⟨lift0 v, by rw [List.getLast?_map, hv]; rfl⟩⟩
  rw [List.isChain_map]
  refine hpath.isChain.imp fun w₁ w₂ hadj ↦ ?_
  cases w₁ with
  | inr s =>
    cases w₂ with
    | inr t => exact (net.toStructuredSystem.systemDigraph_not_adj_inr _ t hadj).elim
    | inl j =>
      change (ext.systemDigraph net).Adj (.inr s) (.inl (lift0 j))
      rw [StructuredSystem.systemDigraph_adj_inr_inl] at hadj
      rw [StructuredSystem.systemDigraph_adj_inr_inl, ext_bMask_eq, ← firstOrder_bMask_eq,
        Bool.and_eq_true]
      exact ⟨hadj, hin j s _⟩
  | inl i =>
    cases w₂ with
    | inr t => exact (net.toStructuredSystem.systemDigraph_not_adj_inr _ t hadj).elim
    | inl j =>
      change (ext.systemDigraph net).Adj (.inl (lift0 i)) (.inl (lift0 j))
      rw [StructuredSystem.systemDigraph_adj_inl_inl, firstOrder_aMask_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hadj
      have hji : j ≠ i := hadj.1
      rw [StructuredSystem.systemDigraph_adj_inl_inl, ext_aMask_eq]
      split_ifs with h
      · exact (hji h).elim
      · rw [Bool.and_eq_true]
        exact ⟨hadj.2, hinter j i _ _⟩

/-- **Theorem 3** (`\label{prop:bounds}`, Eq. `\label{eq:bounds}`, upper bound): for every
Y-network `net`, replacing every subsystem outside a maximum vertex-disjoint stem-cycle cover
`Z` with a second-order heterogeneous subsystem yields an extended network achieving structural
(state and output) controllability using `|V| - |Z|` higher-order heterogeneous subsystems. -/
theorem FirstOrderNetwork.IsYNetwork.exists_higherOrderHetero_le_upper
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hY : net.IsYNetwork) :
    ∃ ext : ExtendedNetwork V U,
      (∀ i : V, ext.isHetero i = true → 0 < ext.subsysDim i) ∧
      ext.higherOrderHeteroCount = Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize ∧
      ext.IsStructurallyControllable net ∧
      ext.IsStructurallyOutputControllable net := by
  classical
  obtain ⟨Z, ⟨C, hval, hdisj, hcov⟩, hZcard⟩ :=
    net.toStructuredSystem.exists_disjointCoverable_card_eq
  let ext : ExtendedNetwork V U :=
    { subsysDim := fun i ↦ if i ∉ Z then 1 else 0
      isHetero := fun i ↦ decide (i ∉ Z)
      intraMask := fun _ _ _ ↦ true
      interMask := fun _ _ _ _ ↦ true
      inMask := fun _ _ _ ↦ true }
  have hhet : ∀ i : V, ext.isHetero i = true → 0 < ext.subsysDim i := by
    intro i hi
    have hni : i ∉ Z := by simpa [ext] using hi
    simp [ext, hni]
  have hcount :
      ext.higherOrderHeteroCount =
        Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize := by
    have hfilt :
        (Finset.univ.filter fun i : V ↦ 0 < ext.subsysDim i ∧ ext.isHetero i = true) =
          Finset.univ.filter fun i : V ↦ i ∉ Z := by
      ext i
      by_cases hi : i ∈ Z <;> simp [ext, hi]
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : V ↦ i ∈ Z)
    have hZ_eq : (Finset.univ.filter fun i : V ↦ i ∈ Z).card = Z.card := by simp
    rw [ext_higherOrderHeteroCount_eq, hfilt, ← hZcard, Finset.card_univ] at *
    omega
  let lift0 : V → ExtState ext.subsysDim := fun v ↦ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
  let liftF : SystemNode V U → SystemNode (ExtState ext.subsysDim) U := Sum.map lift0 id
  have hlift0_inj : Function.Injective lift0 := fun _ _ h ↦ congrArg (·.1) h
  have hliftF_inj : Function.Injective liftF :=
    Sum.map_injective.mpr ⟨hlift0_inj, Function.injective_id⟩
  have hacc_ext : (ext.toStructuredSystem net).IsInputAccessible := by
    rintro ⟨v, ⟨r, hr⟩⟩
    obtain ⟨S, hS_stem, hS_last⟩ := hY.1 v
    have hS0 : IsStem (ext.systemDigraph net) (S.map liftF) :=
      isStem_liftZero ext (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hS_stem
    have hS0_last : (S.map liftF).getLast? = some (.inl (lift0 v)) := by
      rw [List.getLast?_map, hS_last]; rfl
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨S.map liftF, hS0, hS0_last⟩
    · have hnv : v ∉ Z := by
        intro hv
        have hdim : ext.subsysDim v = 0 := by simp [ext, hv]
        omega
      let q : ExtState ext.subsysDim := ⟨v, ⟨r, hr⟩⟩
      let S₁ : List (SystemNode (ExtState ext.subsysDim) U) := S.map liftF ++ [.inl q]
      have hq_not : .inl q ∉ S.map liftF := by
        intro hmem
        obtain ⟨w, _, hw⟩ := List.mem_map.mp hmem
        cases w with
        | inr _ => cases hw
        | inl x =>
          have hr_zero := congrArg (fun p : ExtState ext.subsysDim ↦ p.2.1) (Sum.inl.inj hw)
          exact hr0 hr_zero.symm
      have hadj : (ext.systemDigraph net).Adj (.inl (lift0 v)) (.inl q) := by
        rw [StructuredSystem.systemDigraph_adj_inl_inl, ext_aMask_eq]
        split_ifs with h
        · rw [Bool.and_eq_true]
          have hq1 : q.1 = v := rfl
          exact ⟨by rw [hq1]; simp [ext, hnv], rfl⟩
        · exact (h rfl).elim
      have hne0 : S.map liftF ≠ [] := hS0.1.ne_nil
      have hS₁_ch : S₁.IsChain (ext.systemDigraph net).Adj := by
        rw [List.isChain_append]
        refine ⟨hS0.1.isChain, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
        rw [hS0_last] at hx
        rw [List.head?_singleton] at hy
        rw [← Option.some.inj hx, ← Option.some.inj hy]
        exact hadj
      have hS₁_nd : S₁.Nodup :=
        List.nodup_append.mpr ⟨hS0.1.nodup, List.nodup_singleton _, fun a ha b hb heq ↦ by
          rw [List.mem_singleton] at hb
          exact hq_not ((heq.trans hb) ▸ ha)⟩
      refine ⟨S₁, ⟨⟨by simp [S₁], hS₁_nd, hS₁_ch⟩, ?_, ?_⟩, ?_⟩
      · obtain ⟨u, hu⟩ := hS0.2.1
        exact ⟨u, by rw [List.head?_append_of_ne_nil _ hne0, hu]⟩
      · exact ⟨q, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)⟩
      · exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
  have hcyc_nil : C.cycles = [] := by
    by_contra hne
    obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil C.cycles hne
    exact hY.isAcyclic Q (hval.2 Q hQ)
  have hmem_Z : ∀ S ∈ C.stems, ∀ v : V, Sum.inl v ∈ S → v ∈ Z := by
    intro S hS v hvS
    by_contra hnv
    have hcov_ins : C.CoversSet (insert v Z) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwZ
      · exact ⟨S, mem_allPaths_iff.mpr (.inl hS), hvS⟩
      · exact hcov w hwZ
    have hle := net.toStructuredSystem.card_le_maxDisjointCoverSize ⟨C, hval, hdisj, hcov_ins⟩
    rw [Finset.card_insert_of_notMem hnv, hZcard] at hle
    omega
  let outZ : Finset (ExtState ext.subsysDim) := Finset.univ.filter fun q ↦ q.1 ∉ Z
  let selfLoops : List (List (SystemNode (ExtState ext.subsysDim) U)) :=
    outZ.toList.map fun q ↦ [.inl q]
  let C_hat : StemCycleCover (ExtState ext.subsysDim) U := ⟨C.stems.map (List.map liftF), selfLoops⟩
  have hChat_val : C_hat.IsValidIn (ext.systemDigraph net) := by
    refine ⟨fun S_hat hS_hat ↦ ?_, fun Q_hat hQ_hat ↦ ?_⟩
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hS_hat
      exact isStem_liftZero ext (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (hval.1 S hS)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ_hat
      have hnq : q.1 ∉ Z := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
      refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, ?_⟩
      rw [List.getLast_singleton, List.head_singleton, StructuredSystem.systemDigraph_adj_inl_inl,
        ext_aMask_eq]
      split_ifs with h
      · rw [Bool.and_eq_true]
        exact ⟨by simp [ext, hnq], rfl⟩
      · exact (h rfl).elim
  have hChat_disj : C_hat.IsVertexDisjoint := by
    rw [isVertexDisjoint_iff_pairwise, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · have hst_pw : C.stems.Pairwise List.Disjoint :=
        (List.pairwise_append.mp (isVertexDisjoint_iff_pairwise.mp hdisj)).1
      exact List.pairwise_map.mpr (hst_pw.imp fun h _ ha hb ↦ by
        obtain ⟨x, hx, heq1⟩ := List.mem_map.mp ha
        obtain ⟨y, hy, heq2⟩ := List.mem_map.mp hb
        exact h hx (hliftF_inj (heq1.trans heq2.symm) ▸ hy))
    · refine List.pairwise_map.mpr (outZ.nodup_toList.imp fun hne _ ha hb ↦ ?_)
      rw [List.mem_singleton] at ha hb
      exact hne (Sum.inl.inj (ha.symm.trans hb))
    · intro S_hat hS_hat Q_hat hQ_hat w hwS hwQ
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hS_hat
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ_hat
      rw [List.mem_singleton] at hwQ
      subst hwQ
      obtain ⟨x, hxS, hxq⟩ := List.mem_map.mp hwS
      cases x with
      | inr _ => cases hxq
      | inl v =>
        have hvZ : v ∈ Z := hmem_Z S hS v hxS
        have hvq : v = q.1 := congrArg (·.1) (Sum.inl.inj hxq)
        have hnq : q.1 ∉ Z := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
        exact hnq (hvq ▸ hvZ)
  have hChat_cov : C_hat.CoversAllStates := by
    intro q
    by_cases hqZ : q.1 ∈ Z
    · have hdim : ext.subsysDim q.1 = 0 := by simp [ext, hqZ]
      have hq_eq : lift0 q.1 = q := by
        rcases q with ⟨v, ⟨r, hr⟩⟩
        have hdim' : ext.subsysDim v = 0 := hdim
        have hr0 : r = 0 := by omega
        subst hr0
        rfl
      obtain ⟨P, hP, hqP⟩ := hcov q.1 hqZ
      have hPst : P ∈ C.stems := by simpa [mem_allPaths_iff, hcyc_nil] using hP
      refine ⟨P.map liftF, mem_allPaths_iff.mpr (.inl (List.mem_map.mpr ⟨P, hPst, rfl⟩)), ?_⟩
      exact List.mem_map.mpr ⟨.inl q.1, hqP, by simp [liftF, hq_eq]⟩
    · have hq_out : q ∈ outZ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqZ⟩
      exact ⟨[.inl q], mem_allPaths_iff.mpr (.inr
        (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq_out, rfl⟩)), List.mem_singleton_self _⟩
  have hctrl : ext.IsStructurallyControllable net :=
    ((ext.toStructuredSystem net).isStructurallyControllable_iff_exists_cover hacc_ext).mpr
      ⟨C_hat, hChat_val, hChat_disj, hChat_cov⟩
  exact ⟨ext, hhet, hcount, hctrl,
    ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable hctrl⟩

/-- Every Y-network has a nonempty state set `V`. -/
theorem FirstOrderNetwork.IsYNetwork.nonempty {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} (hY : net.IsYNetwork) : Nonempty V := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hcov : (⟨[], []⟩ : StemCycleCover V U).CoversAllStates := fun v ↦ isEmptyElim v
  have hval0 : (⟨[], []⟩ : StemCycleCover V U).IsValidIn net.systemDigraph := by
    refine ⟨?_, ?_⟩ <;> (intro _ h; cases h)
  obtain ⟨i, _⟩ := (hY.2 ⟨[], []⟩ List.nodup_nil List.nodup_nil hval0 hcov).1
  exact i.elim0

/-- In a Y-network, a state subset `Z` is covered by vertex-disjoint stems and elementary cycles if
and only if it is covered by vertex-disjoint stems alone (`C.cycles = []`, `paper.tex:415`). -/
theorem FirstOrderNetwork.IsYNetwork.isDisjointCoverable_iff_stems
    {V U : Type*} [Finite V] [DecidableEq V]
    {net : FirstOrderNetwork V U} (hY : net.IsYNetwork) (Z : Finset V) :
    net.toStructuredSystem.IsDisjointCoverable Z ↔
      ∃ C : StemCycleCover V U,
        C.cycles = [] ∧ C.IsValidIn net.systemDigraph ∧ C.IsVertexDisjoint ∧ C.CoversSet Z := by
  refine ⟨fun ⟨C, hval, hdisj, hcov⟩ ↦ ⟨C, ?_, hval, hdisj, hcov⟩,
    fun ⟨C, _, hval, hdisj, hcov⟩ ↦ ⟨C, hval, hdisj, hcov⟩⟩
  by_contra hne
  obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil C.cycles hne
  exact hY.isAcyclic Q (hval.2 Q hQ)

/-- Predicate that `k` higher-order heterogeneous subsystems (with no first-order heterogeneous
subsystems and maximum subsystem order `n̂_M = M`) achieve structural output controllability of
`net`. -/
def FirstOrderNetwork.HasHigherOrderHeteroExtensionOfSize
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (net : FirstOrderNetwork V U) (M k : ℕ) : Prop :=
  ∃ ext : ExtendedNetwork V U,
    (∀ i : V, ext.isHetero i = true → 0 < ext.subsysDim i) ∧
    ext.maxOrder = M ∧
    ext.higherOrderHeteroCount = k ∧
    ext.IsStructurallyOutputControllable net

/-- Minimum number `Ŝ_min` of subsystems turned into higher-order heterogeneous ones (with maximum
subsystem order `n̂_M = M`) to make `net` structurally output controllable (`paper.tex:417`). -/
noncomputable def FirstOrderNetwork.minHigherOrderHeteroCount
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (net : FirstOrderNetwork V U) (M : ℕ) : ℕ :=
  sInf {k : ℕ | net.HasHigherOrderHeteroExtensionOfSize M k}

/-- **Theorem 3** (`\label{prop:bounds}`, Eq. `\label{eq:bounds}`, combined two-sided bound on
`Ŝ_min`): for any Y-network `net` and any maximum subsystem order `M ≥ 2`,
`(n - |Z|) / M ≤ Ŝ_min ≤ n - |Z|`. -/
theorem FirstOrderNetwork.IsYNetwork.minHigherOrderHeteroCount_bounds
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hY : net.IsYNetwork) {M : ℕ} (hM : 2 ≤ M) :
    ((Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize : ℕ) : ℝ) / (M : ℝ) ≤
        (net.minHigherOrderHeteroCount M : ℝ) ∧
      net.minHigherOrderHeteroCount M ≤
        Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize := by
  classical
  have : Nonempty V := hY.nonempty
  obtain ⟨Z, ⟨C, hval, hdisj, hcov⟩, hZcard⟩ :=
    net.toStructuredSystem.exists_disjointCoverable_card_eq
  have hZ_lt : Z.card < Fintype.card V := by
    have hnc : ¬ net.IsStructurallyControllable := hY.not_isStructurallyControllable
    rw [firstOrder_isStructurallyControllable_iff,
      net.toStructuredSystem.isStructurallyControllable_iff_genericControllabilityDim_eq,
      net.toStructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize hY.1, ← hZcard]
      at hnc
    exact lt_of_le_of_ne Z.card_le_univ hnc
  obtain ⟨v₀, hv₀_univ, hv₀_notZ⟩ := Finset.exists_mem_notMem_of_card_lt_card hZ_lt
  let ext : ExtendedNetwork V U :=
    { subsysDim := fun i ↦ if i ∉ Z then M - 1 else 0
      isHetero := fun i ↦ decide (i ∉ Z)
      intraMask := fun _ _ _ ↦ true
      interMask := fun _ _ _ _ ↦ true
      inMask := fun _ _ _ ↦ true }
  have hhet : ∀ i : V, ext.isHetero i = true → 0 < ext.subsysDim i := fun i hi ↦ by
    have hni : i ∉ Z := by simpa [ext] using hi
    simp only [ext, hni, not_false_eq_true, ↓reduceIte]; omega
  have hmax : ext.maxOrder = M := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      rw [ext_order_eq]; dsimp only [ext]; split_ifs <;> omega
    · have hv₀_ord : ext.order v₀ = M := by
        rw [ext_order_eq]; simp only [ext, hv₀_notZ, not_false_eq_true, ↓reduceIte]; omega
      exact hv₀_ord ▸ ext.order_le_maxOrder v₀
  have hcount :
      ext.higherOrderHeteroCount =
        Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize := by
    have hfilt :
        (Finset.univ.filter fun i : V ↦ 0 < ext.subsysDim i ∧ ext.isHetero i = true) =
          Finset.univ.filter fun i : V ↦ i ∉ Z := by
      ext i; by_cases hi : i ∈ Z <;> simp [ext, hi]; omega
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : V ↦ i ∈ Z)
    have hZ_eq : (Finset.univ.filter fun i : V ↦ i ∈ Z).card = Z.card := by simp
    rw [ext_higherOrderHeteroCount_eq, hfilt, ← hZcard, Finset.card_univ] at *
    omega
  let lift0 : V → ExtState ext.subsysDim := fun v ↦ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
  let liftF : SystemNode V U → SystemNode (ExtState ext.subsysDim) U := Sum.map lift0 id
  have hliftF_inj : Function.Injective liftF :=
    Sum.map_injective.mpr ⟨fun _ _ h ↦ congrArg (·.1) h, Function.injective_id⟩
  have hacc_ext : (ext.toStructuredSystem net).IsInputAccessible := by
    rintro ⟨v, ⟨r, hr⟩⟩
    obtain ⟨S, hS_stem, hS_last⟩ := hY.1 v
    have hS0 : IsStem (ext.systemDigraph net) (S.map liftF) :=
      isStem_liftZero ext (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hS_stem
    have hS0_last : (S.map liftF).getLast? = some (.inl (lift0 v)) := by
      rw [List.getLast?_map, hS_last]; rfl
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨S.map liftF, hS0, hS0_last⟩
    · have hnv : v ∉ Z := fun hv ↦ by
        have h0 : ext.subsysDim v = 0 := by simp [ext, hv]
        omega
      let q : ExtState ext.subsysDim := ⟨v, ⟨r, hr⟩⟩
      let S₁ : List (SystemNode (ExtState ext.subsysDim) U) := S.map liftF ++ [.inl q]
      have hq_not : .inl q ∉ S.map liftF := fun hmem ↦ by
        obtain ⟨w, _, hw⟩ := List.mem_map.mp hmem
        cases w with
        | inr _ => cases hw
        | inl _ =>
          exact hr0 (congrArg (fun p : ExtState ext.subsysDim ↦ p.2.1) (Sum.inl.inj hw)).symm
      have hadj : (ext.systemDigraph net).Adj (.inl (lift0 v)) (.inl q) := by
        rw [StructuredSystem.systemDigraph_adj_inl_inl, ext_aMask_eq, dite_eq_left rfl,
          Bool.and_eq_true]
        exact ⟨by simp [ext, q, hnv], rfl⟩
      have hS₁_ch : S₁.IsChain (ext.systemDigraph net).Adj :=
        List.isChain_append.mpr ⟨hS0.1.isChain, List.isChain_singleton _, fun x hx y hy ↦ by
          rw [hS0_last] at hx; rw [List.head?_singleton] at hy
          rw [← Option.some.inj hx, ← Option.some.inj hy]; exact hadj⟩
      have hS₁_nd : S₁.Nodup :=
        List.nodup_append.mpr ⟨hS0.1.nodup, List.nodup_singleton _, fun a ha b hb heq ↦ by
          rw [List.mem_singleton] at hb; exact hq_not ((heq.trans hb) ▸ ha)⟩
      obtain ⟨u, hu⟩ := hS0.2.1
      exact ⟨S₁, ⟨⟨by simp [S₁], hS₁_nd, hS₁_ch⟩,
        ⟨u, by rw [List.head?_append_of_ne_nil _ hS0.1.ne_nil, hu]⟩,
        ⟨q, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)⟩⟩,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)⟩
  have hcyc_nil : C.cycles = [] := by
    by_contra hne
    obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil C.cycles hne
    exact hY.isAcyclic Q (hval.2 Q hQ)
  have hmem_Z : ∀ S ∈ C.stems, ∀ v : V, Sum.inl v ∈ S → v ∈ Z := by
    intro S hS v hvS
    by_contra hnv
    have hcov_ins : C.CoversSet (insert v Z) := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hwZ
      · exact ⟨S, mem_allPaths_iff.mpr (.inl hS), hvS⟩
      · exact hcov w hwZ
    have hle := net.toStructuredSystem.card_le_maxDisjointCoverSize ⟨C, hval, hdisj, hcov_ins⟩
    rw [Finset.card_insert_of_notMem hnv, hZcard] at hle; omega
  let outZ : Finset (ExtState ext.subsysDim) := Finset.univ.filter fun q ↦ q.1 ∉ Z
  let C_hat : StemCycleCover (ExtState ext.subsysDim) U :=
    ⟨C.stems.map (List.map liftF), outZ.toList.map fun q ↦ [.inl q]⟩
  have hChat_val : C_hat.IsValidIn (ext.systemDigraph net) := by
    refine ⟨fun S_hat hS_hat ↦ ?_, fun Q_hat hQ_hat ↦ ?_⟩
    · obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hS_hat
      exact isStem_liftZero ext (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (hval.1 S hS)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ_hat
      have hnq : q.1 ∉ Z := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
      refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, ?_⟩
      rw [List.getLast_singleton, List.head_singleton, StructuredSystem.systemDigraph_adj_inl_inl,
        ext_aMask_eq, dite_eq_left rfl, Bool.and_eq_true]
      exact ⟨by simp [ext, hnq], rfl⟩
  have hChat_disj : C_hat.IsVertexDisjoint := by
    rw [isVertexDisjoint_iff_pairwise, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · have hst_pw : C.stems.Pairwise List.Disjoint :=
        (List.pairwise_append.mp (isVertexDisjoint_iff_pairwise.mp hdisj)).1
      exact List.pairwise_map.mpr (hst_pw.imp fun h _ ha hb ↦ by
        obtain ⟨x, hx, heq1⟩ := List.mem_map.mp ha
        obtain ⟨y, hy, heq2⟩ := List.mem_map.mp hb
        exact h hx (hliftF_inj (heq1.trans heq2.symm) ▸ hy))
    · refine List.pairwise_map.mpr (outZ.nodup_toList.imp fun hne _ ha hb ↦ ?_)
      rw [List.mem_singleton] at ha hb
      exact hne (Sum.inl.inj (ha.symm.trans hb))
    · intro S_hat hS_hat Q_hat hQ_hat w hwS hwQ
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hS_hat
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ_hat
      rw [List.mem_singleton] at hwQ; subst hwQ
      obtain ⟨x, hxS, hxq⟩ := List.mem_map.mp hwS
      cases x with
      | inr _ => cases hxq
      | inl v =>
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
          ((congrArg (·.1) (Sum.inl.inj hxq)) ▸ hmem_Z S hS v hxS)
  have hChat_cov : C_hat.CoversAllStates := fun q ↦ by
    by_cases hqZ : q.1 ∈ Z
    · have hdim : ext.subsysDim q.1 = 0 := by simp [ext, hqZ]
      have hq_eq : lift0 q.1 = q := by
        rcases q with ⟨v, ⟨r, hr⟩⟩
        have hr0 : r = 0 := by have : ext.subsysDim v = 0 := hdim; omega
        subst hr0; rfl
      obtain ⟨P, hP, hqP⟩ := hcov q.1 hqZ
      have hPst : P ∈ C.stems := by simpa [mem_allPaths_iff, hcyc_nil] using hP
      exact ⟨P.map liftF, mem_allPaths_iff.mpr (.inl (List.mem_map.mpr ⟨P, hPst, rfl⟩)),
        List.mem_map.mpr ⟨.inl q.1, hqP, by simp [liftF, hq_eq]⟩⟩
    · have hq_out : q ∈ outZ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqZ⟩
      exact ⟨[.inl q], mem_allPaths_iff.mpr (.inr
        (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq_out, rfl⟩)), List.mem_singleton_self _⟩
  have hctrl : ext.IsStructurallyControllable net :=
    ((ext.toStructuredSystem net).isStructurallyControllable_iff_exists_cover hacc_ext).mpr
      ⟨C_hat, hChat_val, hChat_disj, hChat_cov⟩
  have hmem_set :
      net.HasHigherOrderHeteroExtensionOfSize M
        (Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize) :=
    ⟨ext, hhet, hmax, hcount,
      ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable hctrl⟩
  have hub :
      net.minHigherOrderHeteroCount M ≤
        Fintype.card V - net.toStructuredSystem.maxDisjointCoverSize :=
    Nat.sInf_le hmem_set
  obtain ⟨ext_min, hhet_min, hmax_min, hcnt_min, hout_min⟩ :=
    Nat.sInf_mem (s := {k : ℕ | net.HasHigherOrderHeteroExtensionOfSize M k}) ⟨_, hmem_set⟩
  have hlb := hY.div_maxOrder_le_higherOrderHeteroCount hout_min hhet_min
  rw [hmax_min, hcnt_min] at hlb
  exact ⟨hlb, hub⟩

end BoundsTheorem

end Papers.arxiv_2504_17417
