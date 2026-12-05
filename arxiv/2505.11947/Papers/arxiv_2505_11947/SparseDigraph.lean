module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/


public import Papers.arxiv_2505_11947.Counting

/-!
# Sparse Digraph Indexing, Sequence Dynamic Programming, and Computed Trail Types

Foundational constructive data structures and linear-time primitives for `arXiv:2505.11947v1`
Sections 4–5: sparse adjacency representation (`SparseDigraphAdj`), linear-time arc indexing
(`indexArcs`), iterative linear-time Fibonacci/Lucas/Padovan/Perrin dynamic programming, and
computed maximal zig-zag trail types (`TrailKind`, `CompZigZagTrail`).

## Main declarations

- `SparseDigraphAdj`, `ArcIndexData`, `indexArcs`, `indexArcs_spec`, `indexArcs_binary_bounds`
- `fibWithSteps`, `lucasWithSteps`, `padovanWithSteps`, `perrinWithSteps`
- `TrailKind`, `CompZigZagTrail`, `CompZigZagTrail.toSubdigraph`

## Source correspondence

- `takatora-counting.tex`:
  - Section 2.2, Proposition 5
  - Section 4.1–4.3, Propositions 10, 12, 14
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

/-! ### 1. Sparse Adjacency Representation and Linear-Time Arc Indexing -/

section SparseRepresentation
variable {V : Type*} [Fintype V]

/-- Sparse adjacency-list representation of a finite digraph `N` indexed by `Fin numVerts`. -/
structure SparseDigraphAdj (N : Digraph V) where
  /-- Number of vertices of `N`. -/
  numVerts : ℕ
  /-- Bijection between `Fin numVerts` and the vertex type `V`. -/
  vertEquiv : Fin numVerts ≃ V
  /-- Outgoing neighbor lists for each vertex index `u : Fin numVerts`. -/
  outNbrs : Vector (List (Fin numVerts)) numVerts
  /-- Each outgoing neighbor list is duplicate-free. -/
  outNbrs_nodup : ∀ u : Fin numVerts, (outNbrs[u]).Nodup
  /-- Membership in `outNbrs[u]` matches directed adjacency in `N`. -/
  mem_outNbrs_iff : ∀ u v : Fin numVerts, v ∈ outNbrs[u] ↔ N.Adj (vertEquiv u) (vertEquiv v)

/-- The cardinality of `V` equals `S.numVerts`. -/
theorem SparseDigraphAdj.card_eq_numVerts {N : Digraph V} (S : SparseDigraphAdj N) :
    Fintype.card V = S.numVerts :=
  (Fintype.card_congr S.vertEquiv).symm.trans (Fintype.card_fin S.numVerts)

/-- The length of `S.outNbrs[u]` equals `N.outDegree (S.vertEquiv u)`. -/
theorem SparseDigraphAdj.length_outNbrs_eq_outDegree {N : Digraph V} (S : SparseDigraphAdj N)
    (u : Fin S.numVerts) : (S.outNbrs[u]).length = N.outDegree (S.vertEquiv u) := by
  classical
  have h1 := (List.toFinset_card_of_nodup (S.outNbrs_nodup u)).symm
  have h2 : (S.outNbrs[u]).toFinset.map S.vertEquiv.toEmbedding =
      (Finset.univ : Finset V).filter (fun w ↦ N.Adj (S.vertEquiv u) w) := by
    ext w; simp only [Finset.mem_map, List.mem_toFinset, Equiv.toEmbedding_apply,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv, hw⟩ ↦ hw ▸ (S.mem_outNbrs_iff u v).mp hv, fun hw ↦
      ⟨S.vertEquiv.symm w, (S.mem_outNbrs_iff u _).mpr (by simpa using hw),
        S.vertEquiv.apply_symm_apply w⟩⟩
  rw [h1, ← Finset.card_map S.vertEquiv.toEmbedding, h2, outDegree_def, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [mem_outNeighborSet_iff]

/-- The sum of adjacency-list lengths equals `N.arcCount`. -/
theorem SparseDigraphAdj.sum_length_outNbrs {N : Digraph V} (S : SparseDigraphAdj N) :
    (∑ u : Fin S.numVerts, (S.outNbrs[u]).length) = N.arcCount := by
  classical
  rw [← card_arcFinset N]
  have heq : (∑ u : Fin S.numVerts, (S.outNbrs[u]).length) = ∑ u : Fin S.numVerts,
      ((Finset.univ : Finset (Fin S.numVerts)).filter
        (fun v ↦ N.Adj (S.vertEquiv u) (S.vertEquiv v))).card :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← List.toFinset_card_of_nodup (S.outNbrs_nodup u)]
      congr 1; ext v; simpa using S.mem_outNbrs_iff u v
  let pEqv : (Σ _u : Fin S.numVerts, Fin S.numVerts) ≃ V × V :=
    ⟨fun p ↦ (S.vertEquiv p.1, S.vertEquiv p.2),
      fun q ↦ ⟨S.vertEquiv.symm q.1, S.vertEquiv.symm q.2⟩,
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hfilt : (Finset.univ.sigma fun u : Fin S.numVerts ↦
      (Finset.univ : Finset (Fin S.numVerts)).filter
        (fun v ↦ N.Adj (S.vertEquiv u) (S.vertEquiv v))).map pEqv.toEmbedding = arcFinset N := by
    ext ⟨x, y⟩; simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and, Equiv.toEmbedding_apply, mem_arcFinset_iff, pEqv]
    exact ⟨by rintro ⟨⟨u, v⟩, huv, h⟩; cases h; exact huv,
      fun hxy ↦ ⟨⟨S.vertEquiv.symm x, S.vertEquiv.symm y⟩, by simpa using hxy, by simp⟩⟩
  rw [heq, ← hfilt, Finset.card_map, Finset.card_sigma]

/-- Indexed arc table with per-vertex incoming and outgoing arc-index lists and step count. -/
structure ArcIndexData (numVerts : ℕ) where
  /-- Array of directed arcs `(u, v)` in `Fin numVerts × Fin numVerts`. -/
  arcs : Array (Fin numVerts × Fin numVerts)
  /-- For each vertex `u`, list of indices `i` in `arcs` with `arcs[i].1 = u`. -/
  outArcs : Vector (List ℕ) numVerts
  /-- For each vertex `v`, list of indices `i` in `arcs` with `arcs[i].2 = v`. -/
  inArcs : Vector (List ℕ) numVerts
  /-- Total elementary operations performed while building the index. -/
  steps : ℕ

private def indexOutNbrs {n : ℕ} (u : Fin n) (nbrs : List (Fin n)) (st : ArcIndexData n) :
    ArcIndexData n :=
  match nbrs with
  | [] => st
  | v :: rest =>
    let idx := st.arcs.size
    indexOutNbrs u rest ⟨st.arcs.push (u, v), st.outArcs.set u.1 (idx :: st.outArcs[u]),
      st.inArcs.set v.1 (idx :: st.inArcs[v]), st.steps + 1⟩

omit [Fintype V] in
private def indexVertsAux {N : Digraph V} (S : SparseDigraphAdj N) :
    (k : ℕ) → k ≤ S.numVerts → ArcIndexData S.numVerts → ArcIndexData S.numVerts
  | 0, _, st => st
  | k + 1, hk, st =>
    let st1 := indexOutNbrs ⟨k, hk⟩ (S.outNbrs[k])
      (indexVertsAux S k (Nat.le_of_succ_le hk) st)
    ⟨st1.arcs, st1.outArcs, st1.inArcs, st1.steps + 1⟩

/-- Constructively indexes all arcs of `S : SparseDigraphAdj N` into `arcs`, `outArcs`, and
`inArcs` in `O(|V| + |E(N)|)` elementary steps. -/
def indexArcs {N : Digraph V} (S : SparseDigraphAdj N) : ArcIndexData S.numVerts :=
  indexVertsAux S S.numVerts le_rfl
    ⟨#[], Vector.replicate S.numVerts [], Vector.replicate S.numVerts [], 0⟩

private structure IndexInv {N : Digraph V} (S : SparseDigraphAdj N)
    (k : ℕ) (pending : Option (List (Fin S.numVerts))) (st : ArcIndexData S.numVerts) : Prop where
  nodup : st.arcs.toList.Nodup
  valid : ∀ i : ℕ, (hi : i < st.arcs.size) →
    N.Adj (S.vertEquiv st.arcs[i].1) (S.vertEquiv st.arcs[i].2)
  mem_arcs_iff : ∀ u v : Fin S.numVerts, (u, v) ∈ st.arcs.toList ↔
    (u.1 < k ∧ v ∈ S.outNbrs[u]) ∨
      match pending with | none => False | some p => u.1 = k ∧ v ∈ S.outNbrs[u] ∧ v ∉ p
  out_nodup : ∀ w : Fin S.numVerts, (st.outArcs[w]).Nodup
  in_nodup : ∀ w : Fin S.numVerts, (st.inArcs[w]).Nodup
  mem_outArcs_iff : ∀ w : Fin S.numVerts, ∀ i : ℕ,
    i ∈ st.outArcs[w] ↔ ∃ hi : i < st.arcs.size, st.arcs[i].1 = w
  mem_inArcs_iff : ∀ w : Fin S.numVerts, ∀ i : ℕ,
    i ∈ st.inArcs[w] ↔ ∃ hi : i < st.arcs.size, st.arcs[i].2 = w

private lemma mem_cons_arcs_push_iff {n : ℕ} {arcs : Array (Fin n × Fin n)} {p : Fin n × Fin n}
    {l : Vector (List ℕ) n} {proj : Fin n × Fin n → Fin n}
    (hl : ∀ w : Fin n, ∀ i, i ∈ l[w] ↔ ∃ hi : i < arcs.size, proj arcs[i] = w)
    (w : Fin n) (i : ℕ) :
    i ∈ (l.set (proj p).1 (arcs.size :: l[proj p]))[w.1] ↔
      ∃ hi : i < (arcs.push p).size, proj (arcs.push p)[i] = w := by
  simp only [Array.size_push]
  by_cases hw : w = proj p
  · subst hw; rw [Vector.getElem_set_self, List.mem_cons, hl]
    refine ⟨by rintro (rfl | ⟨h, hpr⟩); exacts [⟨by omega, by simp⟩,
        ⟨by omega, by rw [Array.getElem_push_lt h]; exact hpr⟩],
      fun ⟨h, hpr⟩ ↦ by
        by_cases hilt : i < arcs.size
        · exact .inr ⟨hilt, by rwa [Array.getElem_push_lt hilt] at hpr⟩
        · exact .inl (by omega)⟩
  · rw [Vector.getElem_set_ne (proj p).2 w.2 (Fin.val_ne_of_ne hw).symm,
      show l[w.1] = l[w] from rfl, hl]
    refine ⟨fun ⟨h, hpr⟩ ↦ ⟨by omega, by rw [Array.getElem_push_lt h]; exact hpr⟩,
      fun ⟨h, hpr⟩ ↦ ?_⟩
    by_cases hilt : i < arcs.size
    · exact ⟨hilt, by rwa [Array.getElem_push_lt hilt] at hpr⟩
    · have heq : i = arcs.size := by omega
      subst heq; rw [Array.getElem_push_eq] at hpr; exact absurd hpr.symm hw

private lemma nodup_set_cons {n : ℕ} {l : Vector (List ℕ) n} {m : ℕ} (k : Fin n)
    (hnd : ∀ w : Fin n, (l[w]).Nodup) (hmem : ∀ i ∈ l[k], i < m) (w : Fin n) :
    ((l.set k.1 (m :: l[k]))[w.1]).Nodup := by
  by_cases hwk : w = k
  · subst hwk; rw [Vector.getElem_set_self]
    exact List.nodup_cons.mpr ⟨fun h ↦ absurd (hmem m h) (Nat.lt_irrefl m), hnd w⟩
  · rw [Vector.getElem_set_ne k.2 w.2 (Fin.val_ne_of_ne hwk).symm]; exact hnd w

omit [Fintype V] in
private lemma indexOutNbrs_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (u : Fin S.numVerts) (pending : List (Fin S.numVerts)) (st : ArcIndexData S.numVerts)
    (hp_nodup : pending.Nodup) (hp_sub : ∀ x ∈ pending, x ∈ S.outNbrs[u])
    (hinv : IndexInv S u.1 (some pending) st) :
    let st' := indexOutNbrs u pending st
    IndexInv S u.1 (some []) st' ∧ st'.arcs.size = st.arcs.size + pending.length ∧
      st'.steps = st.steps + pending.length := by
  induction pending generalizing st with
  | nil => exact ⟨hinv, rfl, rfl⟩
  | cons v rest ih =>
    simp only [indexOutNbrs]
    have hv_mem : v ∈ S.outNbrs[u] := hp_sub v List.mem_cons_self
    have hv_nmem : v ∉ rest := (List.nodup_cons.mp hp_nodup).1
    let st1 : ArcIndexData S.numVerts :=
      ⟨st.arcs.push (u, v), st.outArcs.set u.1 (st.arcs.size :: st.outArcs[u]),
        st.inArcs.set v.1 (st.arcs.size :: st.inArcs[v]), st.steps + 1⟩
    have hnot : (u, v) ∉ st.arcs.toList := by
      rw [hinv.mem_arcs_iff]
      rintro (⟨h1, -⟩ | ⟨-, -, h3⟩); exacts [by omega, h3 List.mem_cons_self]
    have hinv1 : IndexInv S u.1 (some rest) st1 :=
      { nodup := by
          change (st.arcs.push (u, v)).toList.Nodup
          rw [Array.toList_push, List.nodup_append]
          exact ⟨hinv.nodup, List.nodup_singleton _, fun _ ha _ hb heq ↦
            hnot (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩
        valid := fun i hi ↦ by
          change N.Adj (S.vertEquiv (st.arcs.push (u, v))[i].1)
            (S.vertEquiv (st.arcs.push (u, v))[i].2)
          rw [Array.size_push] at hi
          by_cases hlt : i < st.arcs.size
          · rw [Array.getElem_push_lt hlt]; exact hinv.valid i hlt
          · have heq : i = st.arcs.size := by omega
            subst heq; rw [Array.getElem_push_eq]; exact (S.mem_outNbrs_iff u v).mp hv_mem
        mem_arcs_iff := fun a b ↦ by
          change (a, b) ∈ (st.arcs.push (u, v)).toList ↔ _
          rw [Array.toList_push, List.mem_append, List.mem_singleton, hinv.mem_arcs_iff]
          constructor
          · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | heq)
            · exact .inl ⟨h1, h2⟩
            · exact .inr ⟨h1, h2, fun hb ↦ h3 (List.mem_cons_of_mem v hb)⟩
            · cases heq; exact .inr ⟨rfl, hv_mem, hv_nmem⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
            · exact .inl (.inl ⟨h1, h2⟩)
            · by_cases hbv : b = v
              · right; cases hbv; exact Prod.ext (Fin.ext h1) rfl
              · exact .inl (.inr ⟨h1, h2, by
                  rw [List.mem_cons]; rintro (rfl | h); exacts [hbv rfl, h3 h]⟩)
        out_nodup := nodup_set_cons u hinv.out_nodup fun i hi ↦ ((hinv.mem_outArcs_iff u i).mp hi).1
        in_nodup := nodup_set_cons v hinv.in_nodup fun i hi ↦ ((hinv.mem_inArcs_iff v i).mp hi).1
        mem_outArcs_iff := mem_cons_arcs_push_iff (p := (u, v)) hinv.mem_outArcs_iff
        mem_inArcs_iff := mem_cons_arcs_push_iff (p := (u, v)) hinv.mem_inArcs_iff }
    obtain ⟨hfin, hsize, hsteps⟩ := ih st1 (List.nodup_cons.mp hp_nodup).2
      (fun x hx ↦ hp_sub x (List.mem_cons_of_mem v hx)) hinv1
    refine ⟨hfin, ?_, ?_⟩
    · change (indexOutNbrs u rest st1).arcs.size = st.arcs.size + (rest.length + 1)
      rw [hsize]; simp [st1, Array.size_push]; omega
    · change (indexOutNbrs u rest st1).steps = st.steps + (rest.length + 1)
      rw [hsteps]; dsimp [st1]; omega

omit [Fintype V] in
private lemma indexVertsAux_spec {N : Digraph V} (S : SparseDigraphAdj N) :
    ∀ (k : ℕ) (hk : k ≤ S.numVerts),
      let st := indexVertsAux S k hk
        ⟨#[], Vector.replicate S.numVerts [], Vector.replicate S.numVerts [], 0⟩
      IndexInv S k none st ∧ st.arcs.size = ∑ j : Fin k, (S.outNbrs[j.1]).length ∧
        st.steps = k + ∑ j : Fin k, (S.outNbrs[j.1]).length := by
  intro k hk; induction k with
  | zero =>
    exact ⟨{ nodup := by simp [indexVertsAux], valid := fun _ hi ↦ by simp [indexVertsAux] at hi,
             mem_arcs_iff := fun _ _ ↦ by simp [indexVertsAux],
             out_nodup := fun _ ↦ by simp [indexVertsAux],
             in_nodup := fun _ ↦ by simp [indexVertsAux],
             mem_outArcs_iff := fun _ _ ↦ by simp [indexVertsAux],
             mem_inArcs_iff := fun _ _ ↦ by simp [indexVertsAux] },
      by simp [indexVertsAux], by simp [indexVertsAux]⟩
  | succ k ih =>
    obtain ⟨hinv0, hsize0, hsteps0⟩ := ih (Nat.le_of_succ_le hk)
    let st0 := indexVertsAux S k (Nat.le_of_succ_le hk)
      ⟨#[], Vector.replicate S.numVerts [], Vector.replicate S.numVerts [], 0⟩
    have hinv_s : IndexInv S k (some S.outNbrs[k]) st0 :=
      { nodup := hinv0.nodup, valid := hinv0.valid, out_nodup := hinv0.out_nodup,
        in_nodup := hinv0.in_nodup, mem_outArcs_iff := hinv0.mem_outArcs_iff,
        mem_inArcs_iff := hinv0.mem_inArcs_iff, mem_arcs_iff := fun u v ↦ by
          rw [hinv0.mem_arcs_iff]; simp only [or_false]
          exact ⟨Or.inl, by
            rintro (h | ⟨h1, h2, h3⟩)
            · exact h
            · have hu : u = ⟨k, hk⟩ := Fin.ext h1; subst hu; exact absurd h2 h3⟩ }
    obtain ⟨hinv1, hsize1, hsteps1⟩ := indexOutNbrs_spec S ⟨k, hk⟩ (S.outNbrs[k]) st0
      (S.outNbrs_nodup ⟨k, hk⟩) (fun _ hx ↦ hx) hinv_s
    refine ⟨{ nodup := hinv1.nodup, valid := hinv1.valid, out_nodup := hinv1.out_nodup,
              in_nodup := hinv1.in_nodup, mem_outArcs_iff := hinv1.mem_outArcs_iff,
              mem_inArcs_iff := hinv1.mem_inArcs_iff, mem_arcs_iff := fun u v ↦ by
                dsimp only [indexVertsAux]; rw [hinv1.mem_arcs_iff]
                simp only [List.not_mem_nil, not_false_eq_true, and_true, or_false]
                exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩,
                  fun ⟨h1, h2⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1)).imp
                    (fun h ↦ ⟨h, h2⟩) (fun h ↦ ⟨h, h2⟩)⟩ }, ?_, ?_⟩
    · dsimp only [indexVertsAux]; change (indexOutNbrs ⟨k, hk⟩ S.outNbrs[k] st0).arcs.size = _
      rw [hsize1, Fin.sum_univ_castSucc, hsize0]; simp
    · dsimp only [indexVertsAux]; change (indexOutNbrs ⟨k, hk⟩ S.outNbrs[k] st0).steps + 1 = _
      rw [hsteps1, hsteps0, Fin.sum_univ_castSucc]; dsimp [st0]; omega

/-- Specification of `indexArcs S`: duplicate-free arc indexing in exact bijection with
`N.arcSet`, complete vertex `outArcs`/`inArcs` lists, and `O(|V| + |E(N)|)` step bound. -/
theorem indexArcs_spec {N : Digraph V} (S : SparseDigraphAdj N) :
    let d := indexArcs S
    d.arcs.toList.Nodup ∧ d.arcs.size = N.arcCount ∧
    (∀ e : V × V, e ∈ N.arcSet ↔ ∃ i : ℕ, ∃ hi : i < d.arcs.size,
      (S.vertEquiv d.arcs[i].1, S.vertEquiv d.arcs[i].2) = e) ∧
    (∀ w : Fin S.numVerts, (d.outArcs[w]).Nodup ∧
      ∀ i : ℕ, i ∈ d.outArcs[w] ↔ ∃ hi : i < d.arcs.size, d.arcs[i].1 = w) ∧
    (∀ w : Fin S.numVerts, (d.inArcs[w]).Nodup ∧
      ∀ i : ℕ, i ∈ d.inArcs[w] ↔ ∃ hi : i < d.arcs.size, d.arcs[i].2 = w) ∧
    N.arcCount ≤ d.steps ∧ d.steps ≤ S.numVerts + N.arcCount := by
  obtain ⟨hinv, hsize, hsteps⟩ := indexVertsAux_spec S S.numVerts le_rfl
  have hsum : (∑ j : Fin S.numVerts, (S.outNbrs[j.1]).length) = N.arcCount := S.sum_length_outNbrs
  refine ⟨hinv.nodup, hsize.trans hsum, fun ⟨x, y⟩ ↦ ⟨fun hxy ↦ ?_, fun ⟨i, hi, heq⟩ ↦ ?_⟩,
    fun w ↦ ⟨hinv.out_nodup w, hinv.mem_outArcs_iff w⟩,
    fun w ↦ ⟨hinv.in_nodup w, hinv.mem_inArcs_iff w⟩,
    by dsimp [indexArcs]; rw [hsteps, hsum]; omega, by dsimp [indexArcs]; rw [hsteps, hsum]⟩
  · let u := S.vertEquiv.symm x; let v := S.vertEquiv.symm y
    have huv : (u, v) ∈ (indexArcs S).arcs.toList := by
      dsimp only [indexArcs]; rw [hinv.mem_arcs_iff]
      exact .inl ⟨u.2, (S.mem_outNbrs_iff u v).mpr (by simpa [u, v] using hxy)⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp huv
    exact ⟨i, hi, by rw [show (indexArcs S).arcs[i] = (u, v) from heq]; simp [u, v]⟩
  · change N.Adj x y; rw [(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm]; exact hinv.valid i hi

omit [Fintype V] in
private lemma card_adjArcList_le {N : Digraph V} (S : SparseDigraphAdj N)
    {d : ArcIndexData S.numVerts} (hd_nd : d.arcs.toList.Nodup) (w : Fin S.numVerts)
    (L : List ℕ) (hL_nd : L.Nodup) (proj other : Fin S.numVerts × Fin S.numVerts → Fin S.numVerts)
    (hpq : ∀ p q, proj p = proj q → other p = other q → p = q)
    (hL : ∀ i ∈ L, ∃ hi : i < d.arcs.size, proj d.arcs[i] = w)
    (T : Finset V) (hT : ∀ i (hi : i < d.arcs.size),
      proj d.arcs[i] = w → S.vertEquiv (other d.arcs[i]) ∈ T) : L.length ≤ T.card := by
  classical
  let f : ℕ → V := fun i ↦
    if hi : i < d.arcs.size then S.vertEquiv (other d.arcs[i]) else S.vertEquiv w
  have hsub : L.toFinset.image f ⊆ T := fun v hv ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hlt, hpr⟩ := hL i (List.mem_toFinset.mp hi)
    simp only [f, hlt, ↓reduceDIte]; exact hT i hlt hpr
  have hinj : Set.InjOn f (L.toFinset : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    obtain ⟨h1, hp1⟩ := hL i₁ (List.mem_toFinset.mp hi₁)
    obtain ⟨h2, hp2⟩ := hL i₂ (List.mem_toFinset.mp hi₂)
    simp only [f, h1, h2, ↓reduceDIte] at heq
    have hpair : d.arcs.toList[i₁] = d.arcs.toList[i₂] :=
      hpq _ _ (hp1.trans hp2.symm) (S.vertEquiv.injective heq)
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hd_nd)
      (a₁ := ⟨i₁, by simpa using h1⟩) (a₂ := ⟨i₂, by simpa using h2⟩) hpair)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hL_nd] at hc

/-- Under `IsRootedBinaryPhylogeneticNetwork N`, `indexArcs S` runs in at most `3 * N.arcCount`
steps and all `outArcs`/`inArcs` adjacency lists have length at most `2`. -/
theorem indexArcs_binary_bounds {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    (indexArcs S).steps ≤ 3 * N.arcCount ∧
    ∀ w : Fin S.numVerts, ((indexArcs S).outArcs[w]).length ≤ 2 ∧
      ((indexArcs S).inArcs[w]).length ≤ 2 := by
  classical
  obtain ⟨hnodup, _, hmem, hout, hin, _, hsteps⟩ := indexArcs_spec S
  have hcard : S.numVerts ≤ 2 * N.arcCount := S.card_eq_numVerts ▸ hN.card_le_two_mul_arcCount
  have harc : ∀ i (hi : i < (indexArcs S).arcs.size),
      N.Adj (S.vertEquiv (indexArcs S).arcs[i].1) (S.vertEquiv (indexArcs S).arcs[i].2) :=
    fun i hi ↦ (hmem _).mpr ⟨i, hi, rfl⟩
  refine ⟨by omega, fun w ↦ ⟨?_, ?_⟩⟩
  · refine (card_adjArcList_le S hnodup w _ (hout w).1 Prod.fst Prod.snd
      (fun _ _ h1 h2 ↦ Prod.ext h1 h2) (fun i hi ↦ (hout w).2 i |>.mp hi)
      (Finset.univ.filter fun v : V ↦ N.Adj (S.vertEquiv w) v) fun i hi hf ↦ by
        simpa [hf] using harc i hi).trans ?_
    rw [show (Finset.univ.filter fun v : V ↦ N.Adj (S.vertEquiv w) v).card =
        N.outDegree (S.vertEquiv w) by
      rw [outDegree_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp [mem_outNeighborSet_iff]]
    exact hN.outDegree_le_two _
  · refine (card_adjArcList_le S hnodup w _ (hin w).1 Prod.snd Prod.fst
      (fun _ _ h1 h2 ↦ Prod.ext h2 h1) (fun i hi ↦ (hin w).2 i |>.mp hi)
      (Finset.univ.filter fun u : V ↦ N.Adj u (S.vertEquiv w)) fun i hi hs ↦ by
        simpa [hs] using harc i hi).trans ?_
    rw [show (Finset.univ.filter fun u : V ↦ N.Adj u (S.vertEquiv w)).card =
        N.inDegree (S.vertEquiv w) by
      rw [inDegree_def, ← Set.ncard_coe_finset]; congr 1; ext u; simp [mem_inNeighborSet_iff]]
    exact hN.inDegree_le_two _

end SparseRepresentation

/-! ### 2. Iterative Linear-Time Integer Sequence Dynamic Programming -/

section SequenceDP

private def seq2Loop : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, _, s => (a, s + 1)
  | n + 1, a, b, s => seq2Loop n b (a + b) (s + 1)

private lemma seq2Loop_spec (f : ℕ → ℕ) (hf : ∀ m, f m + f (m + 1) = f (m + 2)) (n m s : ℕ) :
    (seq2Loop n (f m) (f (m + 1)) s).1 = f (m + n) ∧
    (seq2Loop n (f m) (f (m + 1)) s).2 = s + n + 1 := by
  induction n generalizing m s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hrec := ih (m + 1) (s + 1)
    change (seq2Loop n (f (m + 1)) (f m + f (m + 1)) (s + 1)).1 = _ ∧
      (seq2Loop n (f (m + 1)) (f m + f (m + 1)) (s + 1)).2 = _
    rw [hf m, hrec.1, hrec.2]; exact ⟨congrArg f (by omega), by omega⟩

private def seq3Loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, _, _, s => (a, s + 1)
  | n + 1, a, b, c, s => seq3Loop n b c (a + b) (s + 1)

private lemma seq3Loop_spec (f : ℕ → ℕ) (hf : ∀ m, f m + f (m + 1) = f (m + 3)) (n m s : ℕ) :
    (seq3Loop n (f m) (f (m + 1)) (f (m + 2)) s).1 = f (m + n) ∧
    (seq3Loop n (f m) (f (m + 1)) (f (m + 2)) s).2 = s + n + 1 := by
  induction n generalizing m s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hrec := ih (m + 1) (s + 1)
    change (seq3Loop n (f (m + 1)) (f (m + 2)) (f m + f (m + 1)) (s + 1)).1 = _ ∧
      (seq3Loop n (f (m + 1)) (f (m + 2)) (f m + f (m + 1)) (s + 1)).2 = _
    rw [hf m, hrec.1, hrec.2]; exact ⟨congrArg f (by omega), by omega⟩

/-- Iterative `O(k)` computation of `Nat.fib k` returning `(Nat.fib k, steps)`. -/
def fibWithSteps (k : ℕ) : ℕ × ℕ := seq2Loop k 0 1 0

/-- Exact correctness and linear step bound for `fibWithSteps`. -/
theorem fibWithSteps_spec (k : ℕ) :
    (fibWithSteps k).1 = Nat.fib k ∧ (fibWithSteps k).2 ≤ k + 1 := by
  have h := seq2Loop_spec Nat.fib (fun _ ↦ Nat.fib_add_two.symm) k 0 0
  rw [Nat.fib_zero, Nat.fib_one, Nat.zero_add] at h; exact ⟨h.1, h.2.le⟩

/-- Iterative `O(k)` computation of `Nat.lucas k` returning `(Nat.lucas k, steps)`. -/
def lucasWithSteps (k : ℕ) : ℕ × ℕ := seq2Loop k 2 1 0

/-- Exact correctness and linear step bound for `lucasWithSteps`. -/
theorem lucasWithSteps_spec (k : ℕ) :
    (lucasWithSteps k).1 = Nat.lucas k ∧ (lucasWithSteps k).2 ≤ k + 1 := by
  have h := seq2Loop_spec Nat.lucas (fun m ↦ (Nat.lucas_add_two m).symm) k 0 0
  rw [Nat.lucas_zero, Nat.lucas_one, Nat.zero_add] at h; exact ⟨h.1, h.2.le⟩

/-- Iterative `O(k)` computation of `padovanSeq k` returning `(padovanSeq k, steps)`. -/
def padovanWithSteps (k : ℕ) : ℕ × ℕ := seq3Loop k 0 1 1 0

/-- Exact correctness and linear step bound for `padovanWithSteps`. -/
theorem padovanWithSteps_spec (k : ℕ) :
    (padovanWithSteps k).1 = padovanSeq k ∧ (padovanWithSteps k).2 ≤ k + 1 := by
  have h := seq3Loop_spec padovanSeq
    (fun m ↦ by rw [padovanSeq_add_three m, Nat.add_comm]) k 0 0
  rw [padovanSeq_zero, padovanSeq_one, padovanSeq_two, Nat.zero_add] at h
  exact ⟨h.1, h.2.le⟩

/-- Iterative `O(k)` computation of `Nat.perrin k` returning `(Nat.perrin k, steps)`. -/
def perrinWithSteps (k : ℕ) : ℕ × ℕ := seq3Loop k 3 0 2 0

/-- Exact correctness and linear step bound for `perrinWithSteps`. -/
theorem perrinWithSteps_spec (k : ℕ) :
    (perrinWithSteps k).1 = Nat.perrin k ∧ (perrinWithSteps k).2 ≤ k + 1 := by
  have h := seq3Loop_spec Nat.perrin
    (fun m ↦ by rw [Nat.perrin_add_three m, Nat.add_comm]) k 0 0
  rw [Nat.perrin_zero, Nat.perrin_one, Nat.perrin_two, Nat.zero_add] at h
  exact ⟨h.1, h.2.le⟩

end SequenceDP

/-! ### 3. Linear-Time Maximal Zig-Zag Trail Decomposition (Proposition 5) -/

section TrailDecomposition

/-- Classification of a maximal zig-zag trail into crown, `M`-fence, `N`-fence, or `W`-fence. -/
inductive TrailKind : Type
  /-- Closed alternating zig-zag cycle of even length `≥ 4`. -/
  | crown
  /-- Even-length open alternating zig-zag trail starting and ending with shared tails. -/
  | mFence
  /-- Odd-length open alternating zig-zag trail. -/
  | nFence
  /-- Even-length open alternating zig-zag trail starting and ending with shared heads. -/
  | wFence
  deriving DecidableEq, Repr

/-- Computed maximal zig-zag trail carrying its classification and canonical arc list. -/
structure CompZigZagTrail (V : Type*) where
  /-- Classification of this maximal zig-zag trail. -/
  kind : TrailKind
  /-- Canonically oriented duplicate-free list of directed arcs in the trail. -/
  edgeList : List (V × V)
  /-- The arcs in `edgeList` are pairwise distinct. -/
  nodup : edgeList.Nodup
  /-- Every maximal zig-zag trail contains at least one arc. -/
  nonempty : 1 ≤ edgeList.length

/-- The subdigraph of `N` edge-induced by the arc list of a computed zig-zag trail `t`. -/
def CompZigZagTrail.toSubdigraph {V : Type*} (N : Digraph V) (t : CompZigZagTrail V) :
    Subdigraph N :=
  edgeInduce N {e | e ∈ t.edgeList}

lemma CompZigZagTrail.toSubdigraph_def {V : Type*} (N : Digraph V) (t : CompZigZagTrail V) :
    t.toSubdigraph N = edgeInduce N {e | e ∈ t.edgeList} := by rfl

theorem CompZigZagTrail.mem_edgeSet_toSubdigraph {V : Type*} {N : Digraph V}
    {t : CompZigZagTrail V} (hsub : ∀ e ∈ t.edgeList, e ∈ N.arcSet) {e : V × V} :
    e ∈ (t.toSubdigraph N).edgeSet ↔ e ∈ t.edgeList := by
  rw [toSubdigraph_def, edgeSet_edgeInduce_of_subset (fun _ he ↦ hsub _ he)]; rfl

end TrailDecomposition

end Papers.arxiv_2505_11947
