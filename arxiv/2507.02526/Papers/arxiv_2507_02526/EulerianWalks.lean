module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.SubgraphPredicates
import Mathlib.Tactic.Ring

/-!
# Closed Eulerian Walks and Edge-Subgraph Trails

Eulerianity of edge-subgraphs $E_n(S)$ of $n$-window sequences and bidirectional sequence/trail
constructions inside spanning subdigraphs of $B_k(n - 1)$ (`arXiv:2507.02526v1`, Chris J. Mitchell
and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Degree balance, active vertices, and Eulerianity of `edgeSubgraph n S`**:
   incoming and outgoing arcs at any vertex $v \in \mathbb{Z}_k^{n - 1}$ of $E_n(S)$ correspond to
   single-period window indices with suffix or prefix equal to $v$, matched bijectively by cyclic
   index increment (`IsWindowSequence.inDegree_edgeSubgraph`,
   `IsWindowSequence.outDegree_edgeSubgraph`, `isBalanced_edgeSubgraph_of_isWindowSequence`); active
   vertices coincide with vertices of positive in-degree
   (`isActive_edgeSubgraph_iff_inDegree_pos`) and form a single connected component
   (`isActiveConnected_edgeSubgraph_of_isWindowSequence`), rendering $E_n(S)$ Eulerian
   (`isEulerianDigraph_edgeSubgraph_of_isWindowSequence`).
2. **Closed-circuit reconstruction (`seqOfClosedWalk`)**:
   every positive-length closed walk with duplicate-free arrows in $T \le B_k(n - 1)$ reconstructs
   a periodic $n$-window sequence `seqOfClosedWalk`, yielding `windowSequence_correspondence`.
3. **Canonical closed Eulerian trail (`windowClosedWalk`)**:
   every $n$-window sequence $S$ of period $m$ determines a closed directed Eulerian trail
   `windowClosedWalk hS` of length $m$ in `edgeSubgraph n S`
   (`isEulerianTrail_windowClosedWalk`).

## Main declarations

- `IsWindowSequence.inDegree_edgeSubgraph`, `IsWindowSequence.outDegree_edgeSubgraph`,
  `isBalanced_edgeSubgraph_of_isWindowSequence`, `isActive_edgeSubgraph_iff_exists_seqWindow`,
  `isActive_edgeSubgraph_iff_inDegree_pos`, `isActiveConnected_edgeSubgraph_of_isWindowSequence`,
  `isEulerianDigraph_edgeSubgraph_of_isWindowSequence`
- `seqOfClosedWalk`, `periodic_seqOfClosedWalk`,
  `wordPrefix_and_wordSuffix_seqWindow_seqOfClosedWalk`, `isWindowSequence_seqOfClosedWalk`,
  `edgeSubgraph_seqOfClosedWalk_eq`,
  `exists_isWindowSequence_of_le_zmodDeBruijnDigraph_of_isEulerianDigraph`,
  `windowSequence_correspondence`
- `windowPrefixWalk`, `windowClosedWalk`, `getElem_arrows_windowClosedWalk`,
  `isEulerianTrail_windowClosedWalk`

## Source correspondence

Formalizes the edge-subgraph Eulerianity and walk/circuit reconstruction parts of Section 3.2
(`\label{section:Eulerian_cycles}`,
lines 857–913) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

Formalization note on vertex pruning in Section 3 of `arXiv:2507.02526v1`:
- Definition 3.1 (`\label{definition;Eulerian}`, line 836) and Definition 3.3
  (`\label{definition:En(s)}`, line 863) prune vertices of in-degree $0$ from $E_n(S)$; in our
  spanning-subgraph representation `Digraph (Fin (n - 1) → ZMod k)`, `IsEulerianDigraph` restricts
  connectivity to `Digraph.IsActive` vertices (`IsActiveConnected`), which by
  `isActive_edgeSubgraph_iff_inDegree_pos` are precisely the vertices of $B_k(n - 1)$ with
  in-degree at least $1$.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2507_02526

/-! ### 1. Cyclic Modular Indexing Helpers -/

section CyclicHelpers

private def cycSucc {m : ℕ} (hm : 1 ≤ m) (r : Fin m) : Fin m :=
  if h : r.1 + 1 < m then ⟨r.1 + 1, h⟩ else ⟨0, hm⟩

private def cycPred {m : ℕ} (hm : 1 ≤ m) (r : Fin m) : Fin m :=
  if h : r.1 = 0 then ⟨m - 1, by omega⟩ else ⟨r.1 - 1, by omega⟩

private lemma cycPred_cycSucc {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    cycPred hm (cycSucc hm r) = r := by
  have hr := r.2; ext; by_cases h : r.1 + 1 < m
  · simp only [cycSucc, cycPred, h, ↓reduceDIte, Nat.add_one_ne_zero]; omega
  · simp only [cycSucc, cycPred, h, ↓reduceDIte]; omega

private lemma cycSucc_cycPred {m : ℕ} (hm : 1 ≤ m) (r : Fin m) :
    cycSucc hm (cycPred hm r) = r := by
  have hr := r.2; ext; by_cases h : r.1 = 0
  · have hnot : ¬ m - 1 + 1 < m := by omega
    simp only [cycSucc, cycPred, h, hnot, ↓reduceDIte]
  · have hlt : r.1 - 1 + 1 < m := by omega
    simp only [cycSucc, cycPred, h, hlt, ↓reduceDIte]; omega

private lemma seqWindow_cycSucc {α : Type*} {m : ℕ} (hm : 1 ≤ m) {S : ℤ → α}
    (hper : Periodic S (m : ℤ)) (d : ℕ) (r : Fin m) :
    seqWindow d S ((cycSucc hm r).1 : ℤ) = seqWindow d S ((r.1 : ℤ) + 1) := by
  dsimp only [cycSucc]; split_ifs with h
  · congr 1
  · calc seqWindow d S (0 : ℤ) = seqWindow d S (0 + (m : ℤ)) := (periodic_seqWindow hper d 0).symm
      _ = seqWindow d S ((r.1 : ℤ) + 1) := by congr 1; omega

/-- Canonical modular index of `i : ℤ` in `Fin m` for `1 ≤ m`. -/
def modFin {m : ℕ} (hm : 1 ≤ m) (i : ℤ) : Fin m :=
  ⟨(i % (m : ℤ)).natAbs, by
    have h0 : 0 ≤ i % (m : ℤ) := Int.emod_nonneg i (by omega)
    have h1 : i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos i (by omega)
    omega⟩

@[simp] theorem modFin_val {m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    (modFin hm i).1 = (i % (m : ℤ)).natAbs := rfl

/-- Integer cast of `(modFin hm i).1` equals `i % (m : ℤ)`. -/
theorem intCast_modFin {m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    ((modFin hm i).1 : ℤ) = i % (m : ℤ) :=
  Int.natAbs_of_nonneg (Int.emod_nonneg i (by omega))

/-- `modFin hm i` is congruent to `i` modulo `m`. -/
theorem modFin_modEq {m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    ((modFin hm i).1 : ℤ) ≡ i [ZMOD (m : ℤ)] := by
  rw [intCast_modFin]; exact Int.mod_modEq i (m : ℤ)

/-- `modFin hm i = modFin hm j` if and only if `i ≡ j [ZMOD m]`. -/
theorem modFin_eq_iff_modEq {m : ℕ} (hm : 1 ≤ m) {i j : ℤ} :
    modFin hm i = modFin hm j ↔ i ≡ j [ZMOD (m : ℤ)] := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, intCast_modFin, intCast_modFin]; rfl

/-- `modFin hm (r : ℤ)` reduces to `⟨r, hr⟩` when `r < m`. -/
theorem modFin_natCast_of_lt {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (hr : r < m) :
    modFin hm (r : ℤ) = ⟨r, hr⟩ := by
  ext; rw [← Int.ofNat_inj, intCast_modFin]; exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma modFin_add_one {m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    modFin hm (i + 1) = cycSucc hm (modFin hm i) := by
  set r := modFin hm i
  have hcong : i + 1 ≡ (r.1 : ℤ) + 1 [ZMOD (m : ℤ)] := (modFin_modEq hm i).symm.add_right 1
  dsimp only [cycSucc]; split_ifs with h
  · rw [← modFin_natCast_of_lt hm h, modFin_eq_iff_modEq]
    exact hcong.trans (by push_cast; rfl)
  · have hrm : (r.1 : ℤ) + 1 = (m : ℤ) := by omega
    rw [← modFin_natCast_of_lt hm hm, modFin_eq_iff_modEq]
    exact hcong.trans (by rw [hrm]; exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)

/-- Extensionality for sigma-packed `Digraph.AdjHom` arrows by endpoints. -/
theorem sigma_adjHom_eq {V : Type*} {D : Digraph V}
    {a b : Σ x y, D.AdjHom x y} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨x₁, y₁, e₁⟩; rcases b with ⟨x₂, y₂, e₂⟩
  dsimp only at h1 h2; subst h1; subst h2; simp only [Subsingleton.elim e₁ e₂]

end CyclicHelpers

/-! ### 2. Degree Balance, Active Vertices, and Eulerianity of `edgeSubgraph` -/

section EdgeSubgraphEulerian

/-- For any `k`-ary `n`-window sequence `S` of period `m`, the in-degree of `v` in
`edgeSubgraph n S` equals the number of indices `r : Fin m` whose length-`n` window has suffix `v`.
-/
theorem IsWindowSequence.inDegree_edgeSubgraph {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) (v : Fin (n - 1) → ZMod k) :
    (edgeSubgraph n S).inDegree v =
      #{r : Fin m | wordSuffix (seqWindow n S (r.1 : ℤ)) = v} := by
  classical
  have hn1 : 1 ≤ n := by have := hS.two_le_n; omega
  rw [edgeSubgraph_def, inDegree_wordSubdigraph hS.two_le_n]; symm
  refine Finset.card_bij (fun r _ ↦ seqWindow n S (r.1 : ℤ) ⟨0, hn1⟩) ?_ ?_ ?_
  · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact ⟨r.1, by rw [← hr, consWord_mk_zero_wordSuffix hn1]⟩
  · intro r₁ hr₁ r₂ hr₂ h0; simp only [mem_filter, mem_univ, true_and] at hr₁ hr₂
    apply hS.injective_seqWindow_fin; dsimp only
    rw [← consWord_mk_zero_wordSuffix hn1 (seqWindow n S (r₁.1 : ℤ)),
      ← consWord_mk_zero_wordSuffix hn1 (seqWindow n S (r₂.1 : ℤ)), hr₁, hr₂, h0]
  · intro s hs
    simp only [mem_filter, mem_univ, true_and,
      exists_seqWindow_eq_iff_exists_lt_period hS.one_le_m hS.periodic] at hs
    obtain ⟨r, hr, hcons⟩ := hs
    refine ⟨⟨r, hr⟩, ?_, by simp only [hcons, consWord_mk_zero hn1]⟩
    simp only [mem_filter, mem_univ, true_and]; rw [hcons, wordSuffix_consWord]

/-- For any `k`-ary `n`-window sequence `S` of period `m`, the out-degree of `v` in
`edgeSubgraph n S` equals the number of indices `r : Fin m` whose length-`n` window has prefix `v`.
-/
theorem IsWindowSequence.outDegree_edgeSubgraph {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) (v : Fin (n - 1) → ZMod k) :
    (edgeSubgraph n S).outDegree v =
      #{r : Fin m | wordPrefix (seqWindow n S (r.1 : ℤ)) = v} := by
  classical
  have hn1 : 1 ≤ n := by have := hS.two_le_n; omega
  rw [edgeSubgraph_def, outDegree_wordSubdigraph hS.two_le_n]; symm
  refine Finset.card_bij (fun r _ ↦ seqWindow n S (r.1 : ℤ) ⟨n - 1, by omega⟩) ?_ ?_ ?_
  · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact ⟨r.1, by rw [← hr, snocWord_wordPrefix_last hn1]⟩
  · intro r₁ hr₁ r₂ hr₂ hlast; simp only [mem_filter, mem_univ, true_and] at hr₁ hr₂
    apply hS.injective_seqWindow_fin; dsimp only
    rw [← snocWord_wordPrefix_last hn1 (seqWindow n S (r₁.1 : ℤ)),
      ← snocWord_wordPrefix_last hn1 (seqWindow n S (r₂.1 : ℤ)), hr₁, hr₂, hlast]
  · intro t ht
    simp only [mem_filter, mem_univ, true_and,
      exists_seqWindow_eq_iff_exists_lt_period hS.one_le_m hS.periodic] at ht
    obtain ⟨r, hr, hsnoc⟩ := ht
    refine ⟨⟨r, hr⟩, ?_, by simp only [hsnoc, snocWord_last hn1]⟩
    simp only [mem_filter, mem_univ, true_and]; rw [hsnoc, wordPrefix_snocWord]

/-- The edge-subgraph `edgeSubgraph n S` of any `k`-ary `n`-window sequence `S` of period `m` is
degree-balanced: at every vertex `v`, cyclic index increment bijects incoming window indices with
outgoing window indices. -/
theorem isBalanced_edgeSubgraph_of_isWindowSequence {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) : (edgeSubgraph n S).IsBalanced := by
  rw [Digraph.isBalanced_iff]; intro v
  rw [hS.inDegree_edgeSubgraph v, hS.outDegree_edgeSubgraph v]
  refine Finset.card_bij (fun r _ ↦ cycSucc hS.one_le_m r) ?_ ?_ ?_
  · intro r hr; simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [wordPrefix_seqWindow, seqWindow_cycSucc hS.one_le_m hS.periodic]
    rwa [wordSuffix_seqWindow] at hr
  · intro r₁ _ r₂ _ h; simpa only [cycPred_cycSucc] using congrArg (cycPred hS.one_le_m) h
  · intro r hr; refine ⟨cycPred hS.one_le_m r, ?_, cycSucc_cycPred hS.one_le_m r⟩
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [wordSuffix_seqWindow, ← seqWindow_cycSucc hS.one_le_m hS.periodic, cycSucc_cycPred]
    rwa [wordPrefix_seqWindow] at hr

/-- A vertex `v` is active in `edgeSubgraph n S` if and only if `v` occurs as a length-`(n - 1)`
sliding window of `S`. -/
theorem isActive_edgeSubgraph_iff_exists_seqWindow {k : ℕ} (n : ℕ) (S : ℤ → ZMod k)
    (v : Fin (n - 1) → ZMod k) :
    (edgeSubgraph n S).IsActive v ↔ ∃ i : ℤ, seqWindow (n - 1) S i = v := by
  rw [Digraph.isActive_iff]; constructor
  · rintro ⟨w, hvw | hwv⟩
    · obtain ⟨i, rfl, -⟩ := (edgeSubgraph_adj_iff_exists_index n S v w).mp hvw; exact ⟨i, rfl⟩
    · obtain ⟨i, -, rfl⟩ := (edgeSubgraph_adj_iff_exists_index n S w v).mp hwv; exact ⟨i + 1, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨seqWindow (n - 1) S (i + 1),
      .inl ((edgeSubgraph_adj_iff_exists_index n S _ _).mpr ⟨i, rfl, rfl⟩)⟩

/-- For any `k`-ary `n`-window sequence `S` of period `m`, the active vertices of
`edgeSubgraph n S` are precisely the vertices of `B_k(n - 1)` with positive in-degree. -/
theorem isActive_edgeSubgraph_iff_inDegree_pos {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) {v : Fin (n - 1) → ZMod k} :
    (edgeSubgraph n S).IsActive v ↔ 0 < (edgeSubgraph n S).inDegree v :=
  isActive_iff_inDegree_pos_of_isBalanced (isBalanced_edgeSubgraph_of_isWindowSequence hS)

private lemma reflTransGen_edgeSubgraph_seqWindow_add_nat {k : ℕ} (n : ℕ) (S : ℤ → ZMod k)
    (i : ℤ) : ∀ t : ℕ,
      ReflTransGen (edgeSubgraph n S).Adj
        (seqWindow (n - 1) S i) (seqWindow (n - 1) S (i + (t : ℤ)))
  | 0 => by simp only [Nat.cast_zero, add_zero]; exact .refl
  | t + 1 =>
    (reflTransGen_edgeSubgraph_seqWindow_add_nat n S i t).tail
      ((edgeSubgraph_adj_iff_exists_index n S _ _).mpr
        ⟨i + (t : ℤ), rfl, by congr 1; push_cast; ring⟩)

/-- For any `k`-ary `n`-window sequence `S` of period `m`, `edgeSubgraph n S` is active-connected:
`s_{n - 1}(0)` is active and every pair of active vertices is joined by a directed walk along `S`.
-/
theorem isActiveConnected_edgeSubgraph_of_isWindowSequence {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) : IsActiveConnected (edgeSubgraph n S) := by
  refine isActiveConnected_of_reflTransGen_active
    ⟨seqWindow (n - 1) S 0, (isActive_edgeSubgraph_iff_exists_seqWindow n S _).mpr ⟨0, rfl⟩⟩ ?_
  intro u v hu hv
  rw [isActive_edgeSubgraph_iff_exists_seqWindow,
    exists_seqWindow_eq_iff_exists_lt_period hS.one_le_m hS.periodic] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu; obtain ⟨j, _, rfl⟩ := hv
  have h_to_zero : ReflTransGen (edgeSubgraph n S).Adj
      (seqWindow (n - 1) S (i : ℤ)) (seqWindow (n - 1) S 0) := by
    have hstep := reflTransGen_edgeSubgraph_seqWindow_add_nat n S (i : ℤ) (m - i)
    have hsum : (i : ℤ) + ((m - i : ℕ) : ℤ) = 0 + (m : ℤ) := by omega
    rwa [hsum, periodic_seqWindow hS.periodic (n - 1) 0] at hstep
  have h_from_zero : ReflTransGen (edgeSubgraph n S).Adj
      (seqWindow (n - 1) S 0) (seqWindow (n - 1) S (j : ℤ)) := by
    simpa only [zero_add] using reflTransGen_edgeSubgraph_seqWindow_add_nat n S 0 j
  exact h_to_zero.trans h_from_zero

/-- The edge-subgraph `edgeSubgraph n S` of any `k`-ary `n`-window sequence `S` is an Eulerian
digraph. -/
theorem isEulerianDigraph_edgeSubgraph_of_isWindowSequence {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsWindowSequence k n m S) :
    IsEulerianDigraph (edgeSubgraph n S) :=
  isEulerianDigraph_iff.mpr
    ⟨isActiveConnected_edgeSubgraph_of_isWindowSequence hS,
      isBalanced_edgeSubgraph_of_isWindowSequence hS⟩

end EdgeSubgraphEulerian

/-! ### 3. Reconstructing Periodic Window Sequences from Closed Eulerian Circuits -/

section ClosedCircuitReconstruction

private lemma map_source_arrows {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : TauCeti.ArrowWalk Q s t) : p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast := by
  induction p with
  | nil => simp
  | @cons y z q e ih =>
    have hdrop : (TauCeti.ArrowWalk.vertices q).dropLast ++ [y] =
        TauCeti.ArrowWalk.vertices q := @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s y q
    rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton, ih, hdrop,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_append_of_ne_nil (by simp)]; simp

private lemma closed_arrows_append_eq_cons {V : Type*} {Q : V → V → Type*} {v₀ : V}
    (p : TauCeti.ArrowWalk Q v₀ v₀) :
    p.arrows.map (fun a ↦ a.1) ++ [v₀] = v₀ :: p.arrows.map (fun a ↦ a.2.1) := by
  have hdrop : p.vertices.dropLast ++ [v₀] = p.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ v₀ v₀ p
  rw [map_source_arrows, hdrop]; exact p.vertices_eq_cons_map_target_arrows

/-- Source vertex of the initial arrow in a positive-length closed walk equals its base vertex. -/
theorem closed_arrows_zero_fst {V : Type*} {Q : V → V → Type*} {v₀ : V}
    (p : TauCeti.ArrowWalk Q v₀ v₀) (hm : 1 ≤ p.arrows.length) : (p.arrows[0]'hm).1 = v₀ := by
  have hEq := congrArg (fun l : List V ↦ l[0]?) (closed_arrows_append_eq_cons p)
  have hlen : 0 < (p.arrows.map (fun a ↦ a.1)).length := by rw [List.length_map]; omega
  rw [List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen, List.getElem_map] at hEq
  exact Option.some.inj hEq

private lemma closed_arrows_snd_eq_cycSucc_fst {V : Type*} {Q : V → V → Type*} {v₀ : V}
    (p : TauCeti.ArrowWalk Q v₀ v₀) (hm : 1 ≤ p.arrows.length) (r : Fin p.arrows.length) :
    (p.arrows[r.1]'r.2).2.1 = (p.arrows[(cycSucc hm r).1]'(cycSucc hm r).2).1 := by
  have hlist := closed_arrows_append_eq_cons p
  dsimp only [cycSucc]; split_ifs with hlt
  · have hEq := congrArg (fun l : List V ↦ l[r.1 + 1]?) hlist
    have hlenA : r.1 + 1 < (p.arrows.map (fun a ↦ a.1)).length := by rw [List.length_map]; exact hlt
    have hlenB : r.1 < (p.arrows.map (fun a ↦ a.2.1)).length := by rw [List.length_map]; exact r.2
    rw [List.getElem?_append_left hlenA, List.getElem?_eq_getElem hlenA, List.getElem_map,
      List.getElem?_cons_succ, List.getElem?_eq_getElem hlenB, List.getElem_map] at hEq
    exact (Option.some.inj hEq).symm
  · have hrm : r.1 + 1 = p.arrows.length := by omega
    have hEq := congrArg (fun l : List V ↦ l[p.arrows.length]?) hlist
    have hlenA : (p.arrows.map (fun a ↦ a.1)).length = p.arrows.length := List.length_map _
    have hlenB : r.1 < (p.arrows.map (fun a ↦ a.2.1)).length := by rw [List.length_map]; exact r.2
    rw [← hrm, List.getElem?_cons_succ, List.getElem?_eq_getElem hlenB, List.getElem_map, hrm,
      List.getElem?_append_right (by omega), hlenA, Nat.sub_self, List.getElem?_cons_zero] at hEq
    exact (Option.some.inj hEq).symm.trans (closed_arrows_zero_fst p hm).symm

/-- Target vertex of the `(modFin hm i)`-th arrow equals the source of `(modFin hm (i + 1))`-th. -/
theorem closed_arrows_modFin_snd {V : Type*} {Q : V → V → Type*} {v₀ : V}
    (p : TauCeti.ArrowWalk Q v₀ v₀) (hm : 1 ≤ p.arrows.length) (i : ℤ) :
    (p.arrows[(modFin hm i).1]'(modFin hm i).2).2.1 =
      (p.arrows[(modFin hm (i + 1)).1]'(modFin hm (i + 1)).2).1 := by
  simpa only [modFin_add_one hm i] using closed_arrows_snd_eq_cycSucc_fst p hm (modFin hm i)

/-- The periodic `k`-ary sequence `S : ℤ → ZMod k` reconstructed from a positive-length closed
directed walk `p` in a spanning subdigraph `T` of `B_k(n - 1)`, reading the initial coordinate of
the source vertex of the `(i mod p.arrows.length)`-th traversed arrow. -/
def seqOfClosedWalk {k n : ℕ} (hn : 2 ≤ n) {T : Digraph (Fin (n - 1) → ZMod k)}
    {v₀ : Fin (n - 1) → ZMod k} (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀)
    (hm : 1 ≤ p.arrows.length) (i : ℤ) : ZMod k :=
  (p.arrows[(i % (p.arrows.length : ℤ)).natAbs]'(by
    have h0 : 0 ≤ i % (p.arrows.length : ℤ) := Int.emod_nonneg i (by omega)
    have h1 : i % (p.arrows.length : ℤ) < (p.arrows.length : ℤ) := Int.emod_lt_of_pos i (by omega)
    omega)).1 ⟨0, by omega⟩

lemma seqOfClosedWalk_def {k n : ℕ} (hn : 2 ≤ n) {T : Digraph (Fin (n - 1) → ZMod k)}
    {v₀ : Fin (n - 1) → ZMod k} (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀)
    (hm : 1 ≤ p.arrows.length) :
    seqOfClosedWalk hn p hm =
      fun i ↦ (p.arrows[(i % (p.arrows.length : ℤ)).natAbs]'(by
        have h0 : 0 ≤ i % (p.arrows.length : ℤ) := Int.emod_nonneg i (by omega)
        have h1 : i % (p.arrows.length : ℤ) < (p.arrows.length : ℤ) :=
          Int.emod_lt_of_pos i (by omega)
        omega)).1 ⟨0, by omega⟩ := rfl

/-- Evaluation of `seqOfClosedWalk` via `modFin`. -/
theorem seqOfClosedWalk_eq_modFin {k n : ℕ} (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} {v₀ : Fin (n - 1) → ZMod k}
    (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀) (hm : 1 ≤ p.arrows.length) (i : ℤ) :
    seqOfClosedWalk hn p hm i =
      (p.arrows[(modFin hm i).1]'(modFin hm i).2).1 ⟨0, by omega⟩ := rfl

/-- `seqOfClosedWalk hn p hm` is periodic with period `p.arrows.length`. -/
theorem periodic_seqOfClosedWalk {k n : ℕ} (hn : 2 ≤ n) {T : Digraph (Fin (n - 1) → ZMod k)}
    {v₀ : Fin (n - 1) → ZMod k} (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀)
    (hm : 1 ≤ p.arrows.length) :
    Periodic (seqOfClosedWalk hn p hm) (p.arrows.length : ℤ) := fun i ↦ by
  simp only [seqOfClosedWalk, Int.add_emod_right]

/-- Length-`(n - 1)` window of `seqOfClosedWalk` at index `i` recovers the source vertex of the
`(modFin hm i)`-th traversed arrow. -/
theorem seqWindow_pred_seqOfClosedWalk {k n : ℕ} (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    {v₀ : Fin (n - 1) → ZMod k} (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀)
    (hm : 1 ≤ p.arrows.length) (i : ℤ) :
    seqWindow (n - 1) (seqOfClosedWalk hn p hm) i =
      (p.arrows[(modFin hm i).1]'(modFin hm i).2).1 := by
  suffices hall : ∀ (t : ℕ) (ht : t < n - 1) (j : ℤ),
      (p.arrows[(modFin hm j).1]'(modFin hm j).2).1 ⟨t, ht⟩ =
        seqOfClosedWalk hn p hm (j + (t : ℤ)) by
    ext ⟨t, ht⟩; rw [seqWindow_apply, hall t ht i]
  intro t; induction t with
  | zero => intro ht j; rw [Nat.cast_zero, add_zero, seqOfClosedWalk_eq_modFin]
  | succ t ih =>
    intro ht j
    have hadjT : T.Adj (p.arrows[(modFin hm j).1]'(modFin hm j).2).1
        (p.arrows[(modFin hm j).1]'(modFin hm j).2).2.1 :=
      (p.arrows[(modFin hm j).1]'(modFin hm j).2).2.2.down
    rw [closed_arrows_modFin_snd p hm j] at hadjT
    have hdb := (zmodDeBruijnDigraph_adj k (n - 1) _ _).mp (hT hadjT) t ht
    rw [← hdb, ih (Nat.lt_of_succ_lt ht) (j + 1)]; congr 1; push_cast; ring

/-- Along `p` in `T ≤ zmodDeBruijnDigraph k (n - 1)`, for every `r < p.arrows.length`, the `r`-th
length-`n` sliding window of `seqOfClosedWalk hn p hm` has prefix `(p.arrows[r]).1` and suffix
`(p.arrows[r]).2.1`. -/
theorem wordPrefix_and_wordSuffix_seqWindow_seqOfClosedWalk {k n : ℕ} (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    {v₀ : Fin (n - 1) → ZMod k} (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀)
    (hm : 1 ≤ p.arrows.length) (r : ℕ) (hr : r < p.arrows.length) :
    wordPrefix (seqWindow n (seqOfClosedWalk hn p hm) (r : ℤ)) = (p.arrows[r]'hr).1 ∧
      wordSuffix (seqWindow n (seqOfClosedWalk hn p hm) (r : ℤ)) = (p.arrows[r]'hr).2.1 := by
  refine ⟨?_, ?_⟩
  · rw [wordPrefix_seqWindow, seqWindow_pred_seqOfClosedWalk hn hT p hm (r : ℤ),
      modFin_natCast_of_lt hm hr]
  · rw [wordSuffix_seqWindow, seqWindow_pred_seqOfClosedWalk hn hT p hm ((r : ℤ) + 1),
      ← closed_arrows_modFin_snd p hm (r : ℤ), modFin_natCast_of_lt hm hr]

/-- If `p` is a positive-length closed walk with duplicate-free arrows in
`T ≤ zmodDeBruijnDigraph k (n - 1)` (`2 ≤ k`, `2 ≤ n`), then `seqOfClosedWalk hn p hm` is a
`k`-ary `n`-window sequence of period `p.arrows.length`. -/
theorem isWindowSequence_seqOfClosedWalk {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    {v₀ : Fin (n - 1) → ZMod k} (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀)
    (hm : 1 ≤ p.arrows.length) (hnodup : p.arrows.Nodup) :
    IsWindowSequence k n p.arrows.length (seqOfClosedWalk hn p hm) := by
  refine isWindowSequence_iff.mpr ⟨hk, hn, hm, periodic_seqOfClosedWalk hn p hm, fun i j hij ↦ ?_⟩
  have h1 : (p.arrows[(modFin hm i).1]'(modFin hm i).2).1 =
      (p.arrows[(modFin hm j).1]'(modFin hm j).2).1 := by
    rw [← seqWindow_pred_seqOfClosedWalk hn hT p hm i,
      ← seqWindow_pred_seqOfClosedWalk hn hT p hm j, ← wordPrefix_seqWindow,
      ← wordPrefix_seqWindow, hij]
  have h2 : (p.arrows[(modFin hm i).1]'(modFin hm i).2).2.1 =
      (p.arrows[(modFin hm j).1]'(modFin hm j).2).2.1 := by
    rw [closed_arrows_modFin_snd p hm i, closed_arrows_modFin_snd p hm j,
      ← seqWindow_pred_seqOfClosedWalk hn hT p hm (i + 1),
      ← seqWindow_pred_seqOfClosedWalk hn hT p hm (j + 1), ← wordSuffix_seqWindow,
      ← wordSuffix_seqWindow, hij]
  have hidx : (modFin hm i).1 = (modFin hm j).1 :=
    (hnodup.getElem_inj_iff (hi := (modFin hm i).2) (hj := (modFin hm j).2)).mp
      (sigma_adjHom_eq h1 h2)
  exact (modFin_eq_iff_modEq hm).mp (Fin.ext hidx)

/-- If `p` is a positive-length closed directed Eulerian trail in
`T ≤ zmodDeBruijnDigraph k (n - 1)` (`2 ≤ n`), then the edge-subgraph of `seqOfClosedWalk hn p hm`
equals `T`. -/
theorem edgeSubgraph_seqOfClosedWalk_eq {k n : ℕ} (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    {v₀ : Fin (n - 1) → ZMod k} (p : TauCeti.ArrowWalk T.AdjHom v₀ v₀)
    (hm : 1 ≤ p.arrows.length) (hp : T.IsEulerianTrail p) :
    edgeSubgraph n (seqOfClosedWalk hn p hm) = T := by
  ext x y; rw [edgeSubgraph_adj_iff_exists_index]; constructor
  · rintro ⟨i, rfl, rfl⟩
    rw [seqWindow_pred_seqOfClosedWalk hn hT p hm i,
      seqWindow_pred_seqOfClosedWalk hn hT p hm (i + 1), ← closed_arrows_modFin_snd p hm i]
    exact (p.arrows[(modFin hm i).1]'(modFin hm i).2).2.2.down
  · intro hxy
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem (hp.mem_arrows ⟨x, y, ⟨hxy⟩⟩)
    obtain ⟨hpre, hsuf⟩ := wordPrefix_and_wordSuffix_seqWindow_seqOfClosedWalk hn hT p hm r hr
    rw [wordPrefix_seqWindow] at hpre; rw [wordSuffix_seqWindow] at hsuf
    exact ⟨(r : ℤ), hpre.trans (congrArg Sigma.fst hget),
      hsuf.trans (congrArg (fun b ↦ b.2.1) hget)⟩

/-- Every Eulerian spanning subdigraph `T ≤ zmodDeBruijnDigraph k (n - 1)` (`2 ≤ k`, `2 ≤ n`) with
`m` arcs is the edge-subgraph `edgeSubgraph n S` of some `k`-ary `n`-window sequence `S` of period
`m`. -/
theorem exists_isWindowSequence_of_le_zmodDeBruijnDigraph_of_isEulerianDigraph
    {k n m : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    {T : Digraph (Fin (n - 1) → ZMod k)} (hT : T ≤ zmodDeBruijnDigraph k (n - 1))
    (hEul : IsEulerianDigraph T) (harc : T.arcCount = m) :
    ∃ S : ℤ → ZMod k, IsWindowSequence k n m S ∧ edgeSubgraph n S = T := by
  obtain ⟨hpos, v₀, p, hp⟩ := isEulerianDigraph_iff_exists_closed_isEulerianTrail.mp hEul
  have hlen : p.arrows.length = m := by
    rw [TauCeti.ArrowWalk.length_arrows, hp.length_eq_arcCount, harc]
  have hm : 1 ≤ p.arrows.length := by omega
  refine ⟨seqOfClosedWalk hn p hm, ?_, edgeSubgraph_seqOfClosedWalk_eq hn hT p hm hp⟩
  simpa only [hlen] using isWindowSequence_seqOfClosedWalk hk hn hT p hm hp.nodup_arrows

/-- Subgraph characterization of `k`-ary `n`-window sequences of period `m` (`2 ≤ k`, `2 ≤ n`): a
digraph `T` on `Fin (n - 1) → ZMod k` arises as `edgeSubgraph n S` for some `n`-window sequence `S`
of period `m` if and only if `T ≤ zmodDeBruijnDigraph k (n - 1)`, `T` is Eulerian, and
`T.arcCount = m`. -/
theorem windowSequence_correspondence {k n m : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n)
    (T : Digraph (Fin (n - 1) → ZMod k)) :
    (∃ S : ℤ → ZMod k, IsWindowSequence k n m S ∧ edgeSubgraph n S = T) ↔
      T ≤ zmodDeBruijnDigraph k (n - 1) ∧ IsEulerianDigraph T ∧ T.arcCount = m := by
  refine ⟨?_, fun ⟨hT, hEul, harc⟩ ↦
    exists_isWindowSequence_of_le_zmodDeBruijnDigraph_of_isEulerianDigraph hk hn hT hEul harc⟩
  rintro ⟨S, hS, rfl⟩
  exact ⟨edgeSubgraph_le_zmodDeBruijnDigraph n S,
    isEulerianDigraph_edgeSubgraph_of_isWindowSequence hS, hS.arcCount_edgeSubgraph⟩

end ClosedCircuitReconstruction

/-! ### 4. Canonical Closed Eulerian Trail Associated to a Window Sequence -/

section WindowWalks

/-- Every natural index `t` has a directed step `s_{n - 1}(t) → s_{n - 1}(t + 1)` in
`edgeSubgraph n S`. -/
theorem edgeSubgraph_adj_seqWindow_nat_succ {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) (t : ℕ) :
    (edgeSubgraph n S).Adj (seqWindow (n - 1) S (t : ℤ))
      (seqWindow (n - 1) S ((t + 1 : ℕ) : ℤ)) :=
  (edgeSubgraph_adj_iff_exists_index n S _ _).mpr ⟨(t : ℤ), rfl, by push_cast; rfl⟩

/-- The directed walk of length `t` in `edgeSubgraph n S` from `s_{n - 1}(0)` to `s_{n - 1}(t)`
obtained by stepping through consecutive length-`(n - 1)` sliding windows of `S`. -/
def windowPrefixWalk {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    (t : ℕ) → TauCeti.ArrowWalk (edgeSubgraph n S).AdjHom
      (seqWindow (n - 1) S 0) (seqWindow (n - 1) S (t : ℤ))
  | 0 => TauCeti.ArrowWalk.nil (seqWindow (n - 1) S 0)
  | t + 1 =>
    TauCeti.ArrowWalk.cons (windowPrefixWalk n S t) ⟨edgeSubgraph_adj_seqWindow_nat_succ n S t⟩

@[simp] theorem length_windowPrefixWalk {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) (t : ℕ) :
    (windowPrefixWalk n S t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← TauCeti.ArrowWalk.length_arrows]
    have harrows : (windowPrefixWalk n S (t + 1)).arrows =
        (windowPrefixWalk n S t).arrows ++
          [⟨_, _, ⟨edgeSubgraph_adj_seqWindow_nat_succ n S t⟩⟩] :=
      TauCeti.ArrowWalk.arrows_cons _ _
    rw [harrows, List.length_append, List.length_singleton, TauCeti.ArrowWalk.length_arrows, ih]

private lemma getElem?_arrows_windowPrefixWalk {k : ℕ} (n : ℕ) (S : ℤ → ZMod k) :
    ∀ (t r : ℕ), r < t →
      ∃ e, (windowPrefixWalk n S t).arrows[r]? =
        some ⟨seqWindow (n - 1) S (r : ℤ), seqWindow (n - 1) S ((r : ℤ) + 1), e⟩
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | t + 1, r, hr => by
    have harrows : (windowPrefixWalk n S (t + 1)).arrows =
        (windowPrefixWalk n S t).arrows ++
          [⟨seqWindow (n - 1) S (t : ℤ), seqWindow (n - 1) S (((t + 1 : ℕ) : ℤ)),
            ⟨edgeSubgraph_adj_seqWindow_nat_succ n S t⟩⟩] :=
      TauCeti.ArrowWalk.arrows_cons _ _
    have hlen : (windowPrefixWalk n S t).arrows.length = t := by
      rw [TauCeti.ArrowWalk.length_arrows, length_windowPrefixWalk]
    rw [harrows]; by_cases hlt : r < t
    · rw [List.getElem?_append_left (by omega)]
      exact getElem?_arrows_windowPrefixWalk n S t r hlt
    · obtain rfl : r = t := by omega
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]
      have hcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      exact ⟨⟨(edgeSubgraph_adj_iff_exists_index n S _ _).mpr ⟨(r : ℤ), rfl, rfl⟩⟩,
        congrArg some (sigma_adjHom_eq rfl (by dsimp only; rw [hcast]))⟩

/-- Wraparound step `s_{n - 1}(m - 1) → s_{n - 1}(0)` in `edgeSubgraph n S` for an `n`-window
sequence `S` of period `m`. -/
theorem edgeSubgraph_adj_seqWindow_wrap {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) :
    (edgeSubgraph n S).Adj (seqWindow (n - 1) S ((m - 1 : ℕ) : ℤ)) (seqWindow (n - 1) S 0) :=
  (edgeSubgraph_adj_iff_exists_index n S _ _).mpr
    ⟨((m - 1 : ℕ) : ℤ), rfl, by
      have hm1 : ((m - 1 : ℕ) : ℤ) + 1 = 0 + (m : ℤ) := by have := hS.one_le_m; omega
      rw [hm1, periodic_seqWindow hS.periodic (n - 1) 0]⟩

/-- The canonical closed directed walk of length `m` in `edgeSubgraph n S` associated to an
`n`-window sequence `S` of period `m`, traversing `s_{n - 1}(0) → s_{n - 1}(1) → ⋯ → s_{n - 1}(0)`.
-/
def windowClosedWalk {k n m : ℕ} {S : ℤ → ZMod k} (hS : IsWindowSequence k n m S) :
    TauCeti.ArrowWalk (edgeSubgraph n S).AdjHom
      (seqWindow (n - 1) S 0) (seqWindow (n - 1) S 0) :=
  TauCeti.ArrowWalk.cons (windowPrefixWalk n S (m - 1)) ⟨edgeSubgraph_adj_seqWindow_wrap hS⟩

@[simp] theorem length_windowClosedWalk {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) : (windowClosedWalk hS).length = m := by
  have hm := hS.one_le_m
  rw [← TauCeti.ArrowWalk.length_arrows]
  have harrows : (windowClosedWalk hS).arrows =
      (windowPrefixWalk n S (m - 1)).arrows ++
        [⟨_, _, ⟨edgeSubgraph_adj_seqWindow_wrap hS⟩⟩] :=
    TauCeti.ArrowWalk.arrows_cons _ _
  rw [harrows, List.length_append, List.length_singleton, TauCeti.ArrowWalk.length_arrows,
    length_windowPrefixWalk]; omega

/-- The `r`-th traversed arrow of `windowClosedWalk hS` (`r < m`) joins `s_{n - 1}(r)` to
`s_{n - 1}(r + 1)`. -/
theorem getElem_arrows_windowClosedWalk {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) (r : ℕ) (hr : r < (windowClosedWalk hS).arrows.length) :
    ((windowClosedWalk hS).arrows[r]'hr).1 = seqWindow (n - 1) S (r : ℤ) ∧
      ((windowClosedWalk hS).arrows[r]'hr).2.1 = seqWindow (n - 1) S ((r : ℤ) + 1) := by
  have hr_m : r < m := by rwa [TauCeti.ArrowWalk.length_arrows, length_windowClosedWalk] at hr
  have harrows : (windowClosedWalk hS).arrows =
      (windowPrefixWalk n S (m - 1)).arrows ++
        [⟨seqWindow (n - 1) S ((m - 1 : ℕ) : ℤ), seqWindow (n - 1) S 0,
          ⟨edgeSubgraph_adj_seqWindow_wrap hS⟩⟩] :=
    TauCeti.ArrowWalk.arrows_cons _ _
  have hlen_pre : (windowPrefixWalk n S (m - 1)).arrows.length = m - 1 := by
    rw [TauCeti.ArrowWalk.length_arrows, length_windowPrefixWalk]
  have hget? : some ((windowClosedWalk hS).arrows[r]'hr) =
      ((windowPrefixWalk n S (m - 1)).arrows ++
        [⟨seqWindow (n - 1) S ((m - 1 : ℕ) : ℤ), seqWindow (n - 1) S 0,
          ⟨edgeSubgraph_adj_seqWindow_wrap hS⟩⟩])[r]? :=
    (List.getElem?_eq_getElem hr).symm.trans (congrArg (fun l ↦ l[r]?) harrows)
  by_cases hlt : r < m - 1
  · obtain ⟨e, he⟩ := getElem?_arrows_windowPrefixWalk n S (m - 1) r hlt
    rw [List.getElem?_append_left (by omega), he] at hget?
    have hEq := Option.some.inj hget?
    exact ⟨congrArg Sigma.fst hEq, congrArg (fun b ↦ b.2.1) hEq⟩
  · obtain rfl : r = m - 1 := by omega
    rw [List.getElem?_append_right (by omega), hlen_pre, Nat.sub_self,
      List.getElem?_cons_zero] at hget?
    have hEq := Option.some.inj hget?
    have hm1 : ((m - 1 : ℕ) : ℤ) + 1 = 0 + (m : ℤ) := by have := hS.one_le_m; omega
    refine ⟨congrArg Sigma.fst hEq, (congrArg (fun b ↦ b.2.1) hEq).trans ?_⟩
    rw [hm1, periodic_seqWindow hS.periodic (n - 1) 0]

/-- `windowClosedWalk hS` is a closed directed Eulerian trail in `edgeSubgraph n S`. -/
theorem isEulerianTrail_windowClosedWalk {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsWindowSequence k n m S) :
    (edgeSubgraph n S).IsEulerianTrail (windowClosedWalk hS) := by
  rw [Digraph.isEulerianTrail_iff]
  refine ⟨List.nodup_iff_injective_get.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_, fun a ↦ ?_⟩
  · have hi_m : i < m := by rwa [TauCeti.ArrowWalk.length_arrows, length_windowClosedWalk] at hi
    have hj_m : j < m := by rwa [TauCeti.ArrowWalk.length_arrows, length_windowClosedWalk] at hj
    obtain ⟨hi1, hi2⟩ := getElem_arrows_windowClosedWalk hS i hi
    obtain ⟨hj1, hj2⟩ := getElem_arrows_windowClosedWalk hS j hj
    have hpre : wordPrefix (seqWindow n S (i : ℤ)) = wordPrefix (seqWindow n S (j : ℤ)) := by
      rw [wordPrefix_seqWindow, wordPrefix_seqWindow, ← hi1, ← hj1]
      exact congrArg Sigma.fst hij
    have hsuf : wordSuffix (seqWindow n S (i : ℤ)) = wordSuffix (seqWindow n S (j : ℤ)) := by
      rw [wordSuffix_seqWindow, wordSuffix_seqWindow, ← hi2, ← hj2]
      exact congrArg (fun b ↦ b.2.1) hij
    have hwin_eq := eq_of_wordPrefix_eq_of_wordSuffix_eq hS.two_le_n hpre hsuf
    have hfin := hS.injective_seqWindow_fin (a₁ := ⟨i, hi_m⟩) (a₂ := ⟨j, hj_m⟩) hwin_eq
    exact Fin.ext (Fin.mk.inj hfin)
  · obtain ⟨i, hx, hy⟩ := (edgeSubgraph_adj_iff_exists_index n S a.1 a.2.1).mp a.2.2.down
    let r := modFin hS.one_le_m i
    have hr_len : r.1 < (windowClosedWalk hS).arrows.length := by
      rw [TauCeti.ArrowWalk.length_arrows, length_windowClosedWalk]; exact r.2
    obtain ⟨hr1, hr2⟩ := getElem_arrows_windowClosedWalk hS r.1 hr_len
    have hmod : (r.1 : ℤ) ≡ i [ZMOD (m : ℤ)] := modFin_modEq hS.one_le_m i
    have h1 : ((windowClosedWalk hS).arrows[r.1]'hr_len).1 = a.1 :=
      hr1.trans ((seqWindow_eq_of_modEq hS.periodic (n - 1) hmod).trans hx)
    have h2 : ((windowClosedWalk hS).arrows[r.1]'hr_len).2.1 = a.2.1 :=
      hr2.trans ((seqWindow_eq_of_modEq hS.periodic (n - 1) (hmod.add_right 1)).trans hy)
    exact (sigma_adjHom_eq h1 h2) ▸ List.getElem_mem hr_len

end WindowWalks

end Papers.arxiv_2507_02526
