module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_11656.Defs

/-!
# Vertex Orderings, Forward Walks, and the Vine Lemma in `k`-Ordered Graphs

This module formalizes the first half of Section 4 (`\label{sect:cycles}`, lines 639–859) of
Di Braccio, Katsamaktsis, Ma, Malekshahian, and Zhao, *Leaf-to-leaf paths and cycles in
degree-critical graphs* (arXiv:2504.11656):

1. **Canonical vertex ordering of degree `k`-critical graphs**:
   - `exists_ordering_forwardDeg`: every degree `k`-critical graph
     (`3 ≤ k`, `k + 1 ≤ |V|`) admits a vertex ordering `X : Fin (Fintype.card V) ≃ V` with exact
     forward degrees `k`, `k - 1`, and `|V| - 1 - i`.
   - `exists_isKOrdered`: every degree `k`-critical graph (`3 ≤ k`, `k + 1 ≤ |V|`) admits a
     `k`-ordered vertex ordering (using `SimpleGraph.IsDegreeCritical.le_degree`).
2. **Forward walks (`IsForwardWalk`)**:
   - Recursive predicate `IsForwardWalk` for walks strictly increasing under `X.symm`, together
     with `isForwardWalk_nil`, `isForwardWalk_cons`, `isForwardWalk_append`, `isForwardWalk_copy`,
     `IsForwardWalk.isPath`, `IsForwardWalk.le_symm_of_mem_support`,
     `IsForwardWalk.symm_le_of_mem_support`, `IsForwardWalk.strictMono_getVert`,
     `IsForwardWalk.take`, `IsForwardWalk.drop`, `IsForwardWalk.takeUntil`,
     `IsForwardWalk.dropUntil`, and reachability/existence results in `k`-ordered graphs
     (`IsKOrdered.exists_forward_walk_to_last`, `IsKOrdered.exists_forward_walk_from_first`,
     `IsKOrdered.exists_forward_walk_length_ge_two`).
3. **Vine construction and cycle-length lower bound**:
   - `IsKOrdered.exists_cycle_length_of_max_forward_walk`: in any `k`-ordered graph,
     a longest forward walk `P` starting at a vertex `v₁` before the last two vertices ends at the
     last vertex, has length at least `2`, and yields a simple cycle of length in
     `[P.length + 1, 2 * P.length]`.
   - `IsKOrdered.logb_le_card_cycleLengths_of_forward_walk`: if a
     `k`-ordered graph contains a forward walk of length `ℓ ≥ 2`, then
     `Real.logb 2 (ℓ + 1) - 1 ≤ (cycleLengths G).card`.

## Main declarations

- `exists_ordering_forwardDeg`
- `exists_isKOrdered`
- `IsForwardWalk`, `isForwardWalk_nil`,
  `isForwardWalk_cons`, `isForwardWalk_append`,
  `isForwardWalk_copy`, `IsForwardWalk.isPath`,
  `IsForwardWalk.le_symm_of_mem_support`,
  `IsForwardWalk.symm_le_of_mem_support`,
  `IsForwardWalk.strictMono_getVert`, `IsForwardWalk.take`,
  `IsForwardWalk.drop`, `IsForwardWalk.takeUntil`,
  `IsForwardWalk.dropUntil`
- `IsKOrdered.exists_forward_walk_to_last`
- `IsKOrdered.exists_forward_walk_from_first`
- `IsKOrdered.exists_forward_walk_length_ge_two`
- `IsKOrdered.exists_cycle_length_of_max_forward_walk`
- `IsKOrdered.logb_le_card_cycleLengths_of_forward_walk`

## Source correspondence

Corresponds to Section 4 (`\label{sect:cycles}`, lines 639–859) of
`main.tex` (arXiv:2504.11656):
- Lemma `\label{lem:orien exist}` (lines 649–677): `exists_ordering_forwardDeg`.
- `k`-orderedness of degree `k`-critical graphs (lines 688–690): `exists_isKOrdered`.
- Forward paths (lines 702–704): `IsForwardWalk` and its API.
- Lemma `\label{lem:vine}` (lines 708–858):
  `IsKOrdered.exists_cycle_length_of_max_forward_walk`,
  `IsKOrdered.logb_le_card_cycleLengths_of_forward_walk`.

## Formalization Notes

None. Lemma `\label{lem:vine}` and its core vine claim hold uniformly for all `k : ℕ` (without
requiring `3 ≤ k`), and `IsKOrdered.exists_forward_walk_length_ge_two` holds whenever
`3 ≤ Fintype.card V`; we state them at this natural generality.
-/

public section

namespace Papers.arxiv_2504_11656

open SimpleGraph

/-! ### 1. Canonical Ordering of Degree `k`-Critical Graphs -/

section DegreeCriticalOrdering

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd

private lemma exists_degree_le_of_isDegreeCritical {k : ℕ} (hk : 1 ≤ k)
    (hcard : k + 1 ≤ Fintype.card V) (h : IsDegreeCritical k G) :
    ∃ v : V, G.degree v ≤ k := by
  classical
  by_contra hall; push Not at hall
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  let U : Finset V := Finset.univ.erase w
  have hUne : U.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]; omega)
  obtain ⟨v, _, hdv⟩ := ((isDegreeCritical_def k G).mp h).2 U hUne
    (fun heq ↦ (Finset.mem_erase.mp (heq ▸ Finset.mem_univ w)).1 rfl)
  have hsub : G.neighborFinset v \ {w} ⊆ U.filter (G.Adj v) := fun x hx ↦ by
    obtain ⟨hxN, hxw⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hxw, Finset.mem_univ x⟩,
        (G.mem_neighborFinset v x).mp hxN⟩
  have hle : G.degree v - 1 ≤ (U.filter (G.Adj v)).card := by
    rw [← Finset.card_singleton w, ← G.card_neighborFinset_eq_degree]
    exact le_trans (Finset.le_card_sdiff {w} (G.neighborFinset v)) (Finset.card_le_card hsub)
  have hv := hall v; omega

private lemma sum_forwardDeg_bound (k n : ℕ) (hk : 3 ≤ k) (hcard : k + 1 ≤ n) :
    (∑ i : Fin n,
      if i.val = 0 then k
      else if i.val + k ≤ n then k - 1
      else n - 1 - i.val) + k.choose 2 = (k - 1) * n + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    if j = 0 then k else if j + k ≤ n then k - 1 else n - 1 - j)]
  have hsplit1 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit1, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 n)]
  simp only [↓reduceIte]
  have hsplit2 : Finset.Ico 1 n = Finset.Ico 1 (n - k + 1) ∪ Finset.Ico (n - k + 1) n :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj : Disjoint (Finset.Ico 1 (n - k + 1)) (Finset.Ico (n - k + 1) n) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by rw [Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit2, Finset.sum_union hdisj]
  have hmid : (∑ j ∈ Finset.Ico 1 (n - k + 1),
      if j = 0 then k else if j + k ≤ n then k - 1 else n - 1 - j) = (n - k) * (k - 1) := by
    calc (∑ j ∈ Finset.Ico 1 (n - k + 1),
          if j = 0 then k else if j + k ≤ n then k - 1 else n - 1 - j)
        = ∑ _j ∈ Finset.Ico 1 (n - k + 1), (k - 1) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            simp only [show j ≠ 0 by omega, show j + k ≤ n by omega, ↓reduceIte]
      _ = (n - k) * (k - 1) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; simp
  have htail : (∑ j ∈ Finset.Ico (n - k + 1) n,
      if j = 0 then k else if j + k ≤ n then k - 1 else n - 1 - j) =
      ∑ t ∈ Finset.range (k - 1), t :=
    Finset.sum_bij (fun j _ ↦ n - 1 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun t ht ↦ ⟨n - 1 - t, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at ht; omega),
        by rw [Finset.mem_range] at ht; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        simp only [show j ≠ 0 by omega, show ¬(j + k ≤ n) by omega, ↓reduceIte])
  rw [hmid, htail]
  set S : ℕ := ∑ t ∈ Finset.range (k - 1), t
  have htri : 2 * S = (k - 1) * (k - 2) := by
    simpa [S, mul_comm, Nat.sub_sub] using Finset.sum_range_id_mul_two (k - 1)
  have hch : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hcard
  have h1 : r + 3 - 1 = r + 2 := by omega
  have h2 : r + 3 - 2 = r + 1 := by omega
  have h3 : m + (r + 3 + 1) - (r + 3) = m + 1 := by omega
  rw [h1, h2] at htri; rw [h1] at hch; rw [h1, h3]
  suffices hdouble : 2 * (r + 3 + ((m + 1) * (r + 2) + S) + (r + 3).choose 2) =
      2 * ((r + 2) * (m + (r + 3 + 1)) + 1) by omega
  linarith [htri, hch]

/-- Every degree `k`-critical graph (`3 ≤ k`, `k + 1 ≤ |V|`) admits a vertex ordering
`X : Fin (Fintype.card V) ≃ V` whose forward degrees equal `k` at index `0`, `k - 1` on
`1 ≤ i ≤ |V| - k`, and `|V| - 1 - i` on `|V| - k + 1 ≤ i`. -/
theorem exists_ordering_forwardDeg {k : ℕ} (hk : 3 ≤ k)
    (hcard : k + 1 ≤ Fintype.card V) (h : IsDegreeCritical k G) :
    ∃ X : Fin (Fintype.card V) ≃ V,
      forwardDeg G X ⟨0, by omega⟩ = k ∧
      (∀ i : Fin (Fintype.card V), 1 ≤ i.val → i.val + k ≤ Fintype.card V →
        forwardDeg G X i = k - 1) ∧
      (∀ i : Fin (Fintype.card V), Fintype.card V - k + 1 ≤ i.val →
        forwardDeg G X i = Fintype.card V - 1 - i.val) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨x₀, hx₀⟩ := exists_degree_le_of_isDegreeCritical (by omega : 1 ≤ k) hcard h
  have hbuild : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ L : List V, L.length = m ∧ L.Nodup ∧
        (∀ h0 : 0 < L.length, G.degree L[0] ≤ k) ∧
        ∀ (i : ℕ) (hi : i < L.length), 1 ≤ i →
          ((Finset.univ \ (L.take i).toFinset).filter (G.Adj L[i])).card ≤ k - 1 := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨[x₀], rfl, List.nodup_singleton x₀, fun _ ↦ hx₀, fun i hi h1 ↦ by simp at hi; omega⟩
      · obtain ⟨L, hLlen, hLnodup, hL0, hLi⟩ := ih (by omega) (by omega)
        set U : Finset V := Finset.univ \ L.toFinset
        have hLcard : L.toFinset.card = m := by rw [List.toFinset_card_of_nodup hLnodup, hLlen]
        have hUne : U.Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hLcard]; omega)
        have hUprop : U ≠ Finset.univ := fun heq ↦ by
          have hmem : L[0]'(by omega) ∈ L.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
          exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ _)).2 hmem
        obtain ⟨v, hvU, hdv⟩ := ((isDegreeCritical_def k G).mp h).2 U hUne hUprop
        have hv_notmem : v ∉ L := fun hvL ↦ (Finset.mem_sdiff.mp hvU).2 (List.mem_toFinset.mpr hvL)
        refine ⟨L ++ [v], by simp [hLlen], ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hLnodup, List.nodup_singleton v, fun a ha b hb hab ↦ by
            rw [List.mem_singleton] at hb; subst hb; exact hv_notmem (hab ▸ ha)⟩
        · intro h0
          rw [List.getElem_append_left (by omega)]
          exact hL0 (by omega)
        · intro i hi h1
          by_cases him : i < m
          · rw [List.take_append_of_le_length (by omega), List.getElem_append_left (by omega)]
            exact hLi i (by omega) h1
          · have hieq : i = m := by simp [hLlen] at hi; omega
            have htake : (L ++ [v]).take i = L := by rw [hieq, ← hLlen, List.take_left]
            have hget : (L ++ [v])[i]'hi = v := by
              rw [List.getElem_append_right (by omega)]; simp [hLlen, hieq]
            rw [htake, hget]
            change (U.filter (G.Adj v)).card ≤ k - 1
            omega
  obtain ⟨L, hLlen, hLnodup, hL0, hLi⟩ := hbuild n (by omega) le_rfl
  let f : Fin n → V := fun i ↦ L[i.val]'(by omega)
  have hf_inj : Function.Injective f := fun _ _ hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hLnodup).mp hij)
  set X : Fin n ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [n]⟩)
  have hX_apply : ∀ i : Fin n, X i = L[i.val]'(by omega) := fun _ ↦ rfl
  let u : Fin n → ℕ := fun i ↦
    if i.val = 0 then k else if i.val + k ≤ n then k - 1 else n - 1 - i.val
  have hle_u : ∀ i : Fin n, forwardDeg G X i ≤ u i := fun i ↦ by
    dsimp only [u]
    split_ifs with h0 hmid
    · have hsum := forwardDeg_add_backwardDeg_eq_degree (G := G) X i
      have hdeg : G.degree (X i) ≤ k := by
        have hXi : X i = L[0]'(by omega) := by rw [hX_apply]; congr 1
        rw [hXi]; exact hL0 (by omega)
      omega
    · have hEq : forwardNeighbors G X i =
          (Finset.univ \ (L.take i.val).toFinset).filter (G.Adj (L[i.val]'(by omega))) := by
        ext y
        simp only [mem_forwardNeighbors_iff, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and, List.mem_toFinset, hX_apply]
        have hy_eq : L[(X.symm y).val]'(by omega) = y := by
          rw [← hX_apply (X.symm y), X.apply_symm_apply]
        have hmem_take : y ∈ L.take i.val ↔ (X.symm y).val < i.val := by
          rw [List.mem_iff_getElem]
          refine ⟨?_, fun hlt ↦ ⟨(X.symm y).val, by simp [hLlen]; omega, by
            rw [List.getElem_take]; exact hy_eq⟩⟩
          rintro ⟨j, hj, hjeq⟩
          have hj_lt : j < i.val := by simp [hLlen] at hj; omega
          have hget_eq : L[j]'(by omega) = L[(X.symm y).val]'(by omega) := by
            rw [← List.getElem_take (h := hj), hjeq, hy_eq]
          have : j = (X.symm y).val := (List.Nodup.getElem_inj_iff hLnodup).mp hget_eq
          omega
        rw [hmem_take]
        refine ⟨fun ⟨hadj, hlt⟩ ↦ ⟨by change i.val < (X.symm y).val at hlt; omega, hadj⟩,
          fun ⟨hge, hadj⟩ ↦ ⟨hadj, ?_⟩⟩
        have hne : (X.symm y).val ≠ i.val := fun heq ↦
          hadj.ne (hy_eq.symm.trans (by congr 1)).symm
        change i.val < (X.symm y).val
        omega
      rw [forwardDeg_def, hEq]
      exact hLi i.val (by omega) (by omega)
    · exact forwardDeg_le_sub (G := G) X i
  have hsum_eq : (∑ i : Fin n, forwardDeg G X i) = ∑ i : Fin n, u i := by
    have h1 : (∑ i : Fin n, forwardDeg G X i) = G.edgeFinset.card :=
      sum_forwardDeg_eq_card_edgeFinset (G := G) X
    have h2 : G.edgeFinset.card + k.choose 2 = (k - 1) * n + 1 :=
      ((isDegreeCritical_def k G).mp h).1
    have h3 : (∑ i : Fin n, u i) + k.choose 2 = (k - 1) * n + 1 :=
      sum_forwardDeg_bound k n hk hcard
    omega
  have hall_eq : ∀ i : Fin n, forwardDeg G X i = u i := fun i ↦
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle_u j)).mp hsum_eq i (Finset.mem_univ i)
  refine ⟨X, by simpa [u] using hall_eq ⟨0, by omega⟩, fun i h1 hmid ↦ ?_, fun i htail ↦ ?_⟩
  · have hmid' : i.val + k ≤ n := hmid
    simpa [u, show i.val ≠ 0 by omega, hmid'] using hall_eq i
  · simpa [u, show i.val ≠ 0 by omega, show ¬(i.val + k ≤ n) by omega] using hall_eq i

/-- Every degree `k`-critical graph (`3 ≤ k`, `k + 1 ≤ |V|`) admits a `k`-ordered vertex
ordering. -/
theorem exists_isKOrdered {k : ℕ} (hk : 3 ≤ k)
    (hcard : k + 1 ≤ Fintype.card V) (h : IsDegreeCritical k G) :
    ∃ X : Fin (Fintype.card V) ≃ V, IsKOrdered k G X := by
  obtain ⟨X, h0, hmid, htail⟩ := exists_ordering_forwardDeg hk hcard h
  refine ⟨X, (isKOrdered_def k G X).mpr ⟨?_, ?_, ?_⟩⟩
  · refine ⟨by omega, ?_⟩
    have hpen : forwardDeg G X ⟨Fintype.card V - 2, by omega⟩ = 1 := by
      have := htail ⟨Fintype.card V - 2, by omega⟩ (by dsimp; omega)
      dsimp at this; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [← forwardDeg_def]; omega :
      0 < (forwardNeighbors G X ⟨Fintype.card V - 2, by omega⟩).card)
    obtain ⟨hadj, hlt⟩ := mem_forwardNeighbors_iff.mp hy
    have hlt_val : Fintype.card V - 2 < (X.symm y).val := hlt
    have hy_val : X.symm y = ⟨Fintype.card V - 1, by omega⟩ :=
      Fin.ext (by have := (X.symm y).isLt; dsimp; omega)
    have hy_eq : y = X ⟨Fintype.card V - 1, by omega⟩ := by rw [← hy_val, X.apply_symm_apply]
    rwa [← hy_eq]
  · intro i hi
    by_cases h0i : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0i, h0]; omega
    · by_cases hmi : i.val + k ≤ Fintype.card V
      · rw [hmid i (by omega) hmi]; omega
      · rw [htail i (by omega)]; omega
  · intro i hi
    have hdeg := h.le_degree (by omega : 1 ≤ k) hcard (X i)
    have hsum := forwardDeg_add_backwardDeg_eq_degree (G := G) X i
    by_cases hmi : i.val + k ≤ Fintype.card V
    · have hf := hmid i (by omega) hmi; omega
    · have hf := htail i (by omega); omega

end DegreeCriticalOrdering

/-! ### 2. Forward Walks -/

section ForwardWalks

variable {V : Type*} {G : SimpleGraph V} [Fintype V]

/-- A walk `p : G.Walk u v` is *forward* with respect to a vertex ordering
`X : Fin (Fintype.card V) ≃ V` if every step strictly increases the vertex index `X.symm`. -/
def IsForwardWalk (X : Fin (Fintype.card V) ≃ V) : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := w) _ p => X.symm u < X.symm w ∧ IsForwardWalk X p

section ForwardWalkAPI

variable {X : Fin (Fintype.card V) ≃ V}

@[simp]
theorem isForwardWalk_nil {u : V} : IsForwardWalk X (Walk.nil : G.Walk u u) := trivial

@[simp, grind =]
theorem isForwardWalk_cons {u v w : V} {h : G.Adj u v} {p : G.Walk v w} :
    IsForwardWalk X (Walk.cons h p) ↔ X.symm u < X.symm v ∧ IsForwardWalk X p := Iff.rfl

@[simp, grind =]
theorem isForwardWalk_copy {u v u' v' : V} {p : G.Walk u v} (hu : u = u') (hv : v = v') :
    IsForwardWalk X (p.copy hu hv) ↔ IsForwardWalk X p := by
  subst hu; subst hv; rfl

@[simp, grind =]
theorem isForwardWalk_append {u v w : V} {p : G.Walk u v} {q : G.Walk v w} :
    IsForwardWalk X (p.append q) ↔ IsForwardWalk X p ∧ IsForwardWalk X q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, and_assoc]

/-- Every vertex on a forward walk has index at least that of its starting vertex. -/
theorem IsForwardWalk.le_symm_of_mem_support {u v w : V} {p : G.Walk u v}
    (hp : IsForwardWalk X p) (hw : w ∈ p.support) : X.symm u ≤ X.symm w := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hw; rw [hw]
  | cons _ q ih =>
    simp only [isForwardWalk_cons] at hp; simp only [Walk.support_cons, List.mem_cons] at hw
    exact hw.elim (fun h ↦ h ▸ le_rfl) fun hw ↦ le_of_lt (lt_of_lt_of_le hp.1 (ih hp.2 hw))

/-- Every vertex on a forward walk has index at most that of its ending vertex. -/
theorem IsForwardWalk.symm_le_of_mem_support {u v w : V} {p : G.Walk u v}
    (hp : IsForwardWalk X p) (hw : w ∈ p.support) : X.symm w ≤ X.symm v := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hw; rw [hw]
  | cons _ q ih =>
    simp only [isForwardWalk_cons] at hp; simp only [Walk.support_cons, List.mem_cons] at hw
    exact hw.elim
      (fun h ↦ h ▸ le_of_lt (lt_of_lt_of_le hp.1 (hp.2.le_symm_of_mem_support q.end_mem_support)))
      fun hw ↦ ih hp.2 hw

/-- Every forward walk is a simple path. -/
theorem IsForwardWalk.isPath {u v : V} {p : G.Walk u v} (hp : IsForwardWalk X p) : p.IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | cons _ q ih =>
    simp only [isForwardWalk_cons] at hp
    exact Walk.IsPath.cons (ih hp.2) fun hu ↦
      lt_irrefl _ (lt_of_lt_of_le hp.1 (hp.2.le_symm_of_mem_support hu))

/-- Along a forward walk `p`, vertex indices `X.symm (p.getVert i)` are strictly increasing for
`i ≤ p.length`. -/
theorem IsForwardWalk.strictMono_getVert {u v : V} {p : G.Walk u v} (hp : IsForwardWalk X p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    X.symm (p.getVert i) < X.symm (p.getVert j) := by
  induction p generalizing i j with
  | nil => simp at hj; omega
  | cons _ q ih =>
    simp only [isForwardWalk_cons] at hp
    match i, j with
    | 0, j' + 1 =>
      simp only [Walk.getVert_zero, Walk.getVert_cons_succ]
      exact lt_of_lt_of_le hp.1 (hp.2.le_symm_of_mem_support (q.getVert_mem_support j'))
    | i' + 1, j' + 1 =>
      simp only [Walk.getVert_cons_succ]; simp only [Walk.length_cons] at hj
      exact ih hp.2 (by omega) (by omega)

/-- Any prefix `p.take n` of a forward walk is forward. -/
theorem IsForwardWalk.take {u v : V} {p : G.Walk u v} (hp : IsForwardWalk X p) (n : ℕ) :
    IsForwardWalk X (p.take n) :=
  (isForwardWalk_append.mp (by rw [p.append_take_drop_eq n]; exact hp)).1

/-- Any suffix `p.drop n` of a forward walk is forward. -/
theorem IsForwardWalk.drop {u v : V} {p : G.Walk u v} (hp : IsForwardWalk X p) (n : ℕ) :
    IsForwardWalk X (p.drop n) :=
  (isForwardWalk_append.mp (by rw [p.append_take_drop_eq n]; exact hp)).2

/-- Truncating a forward walk at a vertex on its support yields a forward walk. -/
theorem IsForwardWalk.takeUntil [DecidableEq V] {u v w : V} {p : G.Walk u v}
    (hp : IsForwardWalk X p) (hw : w ∈ p.support) : IsForwardWalk X (p.takeUntil w hw) :=
  (isForwardWalk_append.mp (by rw [p.take_spec hw]; exact hp)).1

/-- Dropping the prefix of a forward walk up to a vertex on its support yields a forward walk. -/
theorem IsForwardWalk.dropUntil [DecidableEq V] {u v w : V} {p : G.Walk u v}
    (hp : IsForwardWalk X p) (hw : w ∈ p.support) : IsForwardWalk X (p.dropUntil w hw) :=
  (isForwardWalk_append.mp (by rw [p.take_spec hw]; exact hp)).2

private lemma IsForwardWalk.lt_symm_of_mem_support_tail {u v w : V} {p : G.Walk u v}
    (hp : IsForwardWalk X p) (hw : w ∈ p.support.tail) : X.symm u < X.symm w := by
  cases p with
  | nil => simp at hw
  | cons h q =>
    simp only [isForwardWalk_cons] at hp
    simp only [Walk.support_cons, List.tail_cons] at hw
    exact lt_of_lt_of_le hp.1 (hp.2.le_symm_of_mem_support hw)

private lemma IsForwardWalk.monotone_getVert {u v : V} {p : G.Walk u v} (hp : IsForwardWalk X p)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    X.symm (p.getVert i) ≤ X.symm (p.getVert j) :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ le_of_lt (hp.strictMono_getVert hlt hj)

private lemma IsForwardWalk.val_getVert_add_two_lt {u v : V} {p : G.Walk u v}
    (hp : IsForwardWalk X p) {a : ℕ} (ha : a + 2 ≤ p.length) :
    (X.symm (p.getVert a)).val + 2 < Fintype.card V := by
  have h1 : (X.symm (p.getVert a)).val < (X.symm (p.getVert (a + 1))).val :=
    hp.strictMono_getVert (by omega) (by omega)
  have h2 : (X.symm (p.getVert (a + 1))).val < (X.symm (p.getVert (a + 2))).val :=
    hp.strictMono_getVert (by omega) ha
  have h3 := (X.symm (p.getVert (a + 2))).isLt
  omega

end ForwardWalkAPI

section KOrderedForwardWalks

variable [DecidableRel G.Adj]

private lemma IsKOrdered.exists_forward_neighbor_ne {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) {u : V} (hu : (X.symm u).val + 2 < Fintype.card V) (forbid : V) :
    ∃ w : V, w ≠ forbid ∧ G.Adj u w ∧ X.symm u < X.symm w := by
  classical
  have hfwd2 : 2 ≤ (forwardNeighbors G X (X.symm u)).card := by
    rw [← forwardDeg_def]; exact (((isKOrdered_def k G X).mp h).2.1 (X.symm u) hu).1
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (s := forwardNeighbors G X (X.symm u)) (a := forbid)
    omega : 0 < ((forwardNeighbors G X (X.symm u)).erase forbid).card)
  obtain ⟨hw_ne, hw_mem⟩ := Finset.mem_erase.mp hw
  obtain ⟨hadj, hlt⟩ := mem_forwardNeighbors_iff.mp hw_mem
  rw [X.apply_symm_apply] at hadj
  exact ⟨w, hw_ne, hadj, hlt⟩

/-- In a `k`-ordered graph, every vertex has a forward walk to the last vertex `X (|V| - 1)`. -/
theorem IsKOrdered.exists_forward_walk_to_last {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) (u : V) :
    ∃ p : G.Walk u (X ⟨Fintype.card V - 1, by have := h.two_le_card; omega⟩),
      IsForwardWalk X p := by
  have h2 := h.two_le_card
  have hrec : ∀ d : ℕ, ∀ u : V, Fintype.card V - 1 - (X.symm u).val ≤ d →
      ∃ p : G.Walk u (X ⟨Fintype.card V - 1, by omega⟩), IsForwardWalk X p := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hu_eq : u = X ⟨Fintype.card V - 1, by omega⟩ := by
        rw [← show X.symm u = ⟨Fintype.card V - 1, by omega⟩ from
          Fin.ext (by have := (X.symm u).isLt; dsimp; omega), X.apply_symm_apply]
      exact ⟨Walk.nil.copy hu_eq.symm rfl, by simp⟩
    | succ d ih =>
      intro u hu
      by_cases hlast : (X.symm u).val + 1 < Fintype.card V
      · have hfwd := h.forwardDeg_ge_one_of_lt_last hlast
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [← forwardDeg_def]; omega :
          0 < (forwardNeighbors G X (X.symm u)).card)
        obtain ⟨hadj, hlt⟩ := mem_forwardNeighbors_iff.mp hw
        rw [X.apply_symm_apply] at hadj
        have hlt_val : (X.symm u).val < (X.symm w).val := hlt
        obtain ⟨q, hq⟩ := ih w (by have := (X.symm w).isLt; omega)
        exact ⟨Walk.cons hadj q, hlt, hq⟩
      · exact ih u (by have := (X.symm u).isLt; omega)
  exact hrec (Fintype.card V) u (by omega)

/-- In a `k`-ordered graph, every vertex is reachable by a forward walk from the first vertex
`X 0`. -/
theorem IsKOrdered.exists_forward_walk_from_first {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) (v : V) :
    ∃ p : G.Walk (X ⟨0, by have := h.two_le_card; omega⟩) v, IsForwardWalk X p := by
  have h2 := h.two_le_card
  have hrec : ∀ d : ℕ, ∀ v : V, (X.symm v).val ≤ d →
      ∃ p : G.Walk (X ⟨0, by omega⟩) v, IsForwardWalk X p := by
    intro d; induction d with
    | zero =>
      intro v hv
      have hv_eq : v = X ⟨0, by omega⟩ := by
        rw [← show X.symm v = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega), X.apply_symm_apply]
      exact ⟨Walk.nil.copy rfl hv_eq.symm, by simp⟩
    | succ d ih =>
      intro v hv
      by_cases hpos : 0 < (X.symm v).val
      · have hbwd := ((isKOrdered_def k G X).mp h).2.2 (X.symm v) hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [← backwardDeg_def]; omega :
          0 < (backwardNeighbors G X (X.symm v)).card)
        obtain ⟨hadj, hlt⟩ := mem_backwardNeighbors_iff.mp hw
        rw [X.apply_symm_apply] at hadj
        have hlt_val : (X.symm w).val < (X.symm v).val := hlt
        obtain ⟨q, hq⟩ := ih w (by omega)
        exact ⟨q.append (Walk.cons hadj.symm Walk.nil),
          isForwardWalk_append.mpr ⟨hq, hlt, trivial⟩⟩
      · exact ih v (by omega)
  exact hrec (Fintype.card V) v (by omega)

private lemma IsKOrdered.exists_forward_walk_to_last_length_ge_two {k : ℕ}
    {X : Fin (Fintype.card V) ≃ V} (h : IsKOrdered k G X) {u : V}
    (hu : (X.symm u).val + 2 < Fintype.card V) :
    ∃ p : G.Walk u (X ⟨Fintype.card V - 1, by have := h.two_le_card; omega⟩),
      IsForwardWalk X p ∧ 2 ≤ p.length := by
  have h2 := h.two_le_card
  obtain ⟨w, hw_ne, hadj, hlt⟩ :=
    IsKOrdered.exists_forward_neighbor_ne h hu (X ⟨Fintype.card V - 1, by omega⟩)
  obtain ⟨q, hq⟩ := h.exists_forward_walk_to_last w
  have hq_pos : 1 ≤ q.length := by cases q with | nil => exact absurd rfl hw_ne | cons _ _ => simp
  exact ⟨Walk.cons hadj q, ⟨hlt, hq⟩, by simp; omega⟩

/-- Every `k`-ordered graph on at least `3` vertices contains a forward walk of length at
least `2`. -/
theorem IsKOrdered.exists_forward_walk_length_ge_two {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) (hcard : 3 ≤ Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v), IsForwardWalk X p ∧ 2 ≤ p.length := by
  let u : V := X ⟨0, by omega⟩
  obtain ⟨p, hp, hlen⟩ :=
    IsKOrdered.exists_forward_walk_to_last_length_ge_two h (u := u) (by simp [u]; omega)
  exact ⟨u, X ⟨Fintype.card V - 1, by omega⟩, p, hp, hlen⟩

end KOrderedForwardWalks

end ForwardWalks

/-! ### 3. The Vine Lemma -/

private lemma not_mem_support_tail_of_isPath {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ _ =>
    have hnodup := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1

section VineHelpers

variable {V : Type*} {G : SimpleGraph V} [Fintype V]

private lemma max_forward_subwalk_le {X : Fin (Fintype.card V) ≃ V} {v₁ v_end : V}
    {P : G.Walk v₁ v_end} (hP : IsForwardWalk X P)
    (hP_max : ∀ (w : V) (R : G.Walk v₁ w), IsForwardWalk X R → R.length ≤ P.length)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.length)
    {R : G.Walk (P.getVert i) (P.getVert j)} (hR : IsForwardWalk X R) :
    R.length ≤ j - i := by
  let W : G.Walk v₁ v_end := ((P.take i).append R).append (P.drop j)
  have hW : IsForwardWalk X W :=
    isForwardWalk_append.mpr ⟨isForwardWalk_append.mpr ⟨hP.take i, hR⟩, hP.drop j⟩
  have hW_len : W.length = i + R.length + (P.length - j) := by
    simp only [W, Walk.length_append, Walk.take_length, Walk.drop_length]
    rw [Nat.min_eq_left (by omega)]
  have hle := hP_max v_end W hW
  omega

private lemma vine_close_cycle {X : Fin (Fintype.card V) ≃ V} {v₁ v_end : V}
    {P : G.Walk v₁ v_end} (hP : IsForwardWalk X P) (hL2 : 2 ≤ P.length)
    (A : G.Walk (P.getVert 0) (P.getVert P.length))
    (B : G.Walk (P.getVert 0) (P.getVert (P.length - 1)))
    (hAp : A.IsPath) (hBp : B.IsPath)
    (hAB : ∀ w, w ∈ A.support → w ∈ B.support → w = P.getVert 0)
    (hlen_lo : P.length ≤ A.length + B.length)
    (hlen_hi : A.length + B.length ≤ 2 * P.length - 1) :
    ∃ l ∈ (cycleLengths G), P.length + 1 ≤ l ∧ l ≤ 2 * P.length := by
  have hadj : G.Adj (P.getVert (P.length - 1)) (P.getVert P.length) := by
    have h := P.adj_getVert_succ (i := P.length - 1) (by omega)
    have hsucc : P.length - 1 + 1 = P.length := by omega
    rwa [hsucc] at h
  let W : G.Walk (P.getVert P.length) (P.getVert (P.length - 1)) := A.reverse.append B
  have hW_path : W.IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hAp.reverse, hBp.tail, List.disjoint_left.mpr fun w hwA hwB ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hwA
    exact not_mem_support_tail_of_isPath hBp (hAB w hwA (List.mem_of_mem_tail hwB) ▸ hwB)
  have hedge_notmem : s(P.getVert (P.length - 1), P.getVert P.length) ∉ W.edges := by
    simp only [W, Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
    rintro (heA | heB)
    · have heq : P.getVert (P.length - 1) = P.getVert 0 :=
        hAB _ (Walk.fst_mem_support_of_mem_edges A heA) B.end_mem_support
      have hlt := hP.strictMono_getVert (i := 0) (j := P.length - 1) (by omega) (by omega)
      rw [heq] at hlt; exact lt_irrefl _ hlt
    · have heq : P.getVert P.length = P.getVert 0 :=
        hAB _ A.end_mem_support (Walk.snd_mem_support_of_mem_edges B heB)
      have hlt := hP.strictMono_getVert (i := 0) (j := P.length) (by omega) le_rfl
      rw [heq] at hlt; exact lt_irrefl _ hlt
  let C : G.Walk (P.getVert (P.length - 1)) (P.getVert (P.length - 1)) := Walk.cons hadj W
  have hC_cyc : C.IsCycle := (Walk.cons_isCycle_iff W hadj).mpr ⟨hW_path, hedge_notmem⟩
  have hC_len : C.length = A.length + B.length + 1 := by
    simp [C, W, Walk.length_append, Walk.length_reverse]
  exact ⟨C.length, mem_cycleLengths_iff.mpr ⟨P.getVert (P.length - 1), C, hC_cyc, rfl⟩,
    by omega, by omega⟩

end VineHelpers

section VineLemma

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private lemma exists_vine_chord {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) {v₁ v_end : V} {P : G.Walk v₁ v_end} (hP : IsForwardWalk X P)
    (hP_max : ∀ (w : V) (R : G.Walk v₁ w), IsForwardWalk X R → R.length ≤ P.length)
    (hv_end : v_end = X ⟨Fintype.card V - 1, by have := h.two_le_card; omega⟩)
    {a : ℕ} (ha : a + 2 ≤ P.length) :
    ∃ (q : ℕ) (Q : G.Walk (P.getVert a) (P.getVert q)),
      a + 2 ≤ q ∧ q ≤ P.length ∧ IsForwardWalk X Q ∧ 1 ≤ Q.length ∧ Q.length ≤ q - a ∧
      ∀ w ∈ Q.support, w ∈ P.support → w = P.getVert a ∨ w = P.getVert q := by
  classical
  obtain ⟨c, hc_ne, hadj_c, hlt_c⟩ :=
    IsKOrdered.exists_forward_neighbor_ne h (hP.val_getVert_add_two_lt ha) (P.getVert (a + 1))
  obtain ⟨R₀, hR₀⟩ := h.exists_forward_walk_to_last c
  let R : G.Walk c v_end := R₀.copy rfl hv_end.symm
  have hR : IsForwardWalk X R := (isForwardWalk_copy rfl hv_end.symm).mpr hR₀
  have hex : ∃ t : ℕ, t ≤ R.length ∧ R.getVert t ∈ P.support :=
    ⟨R.length, le_rfl, by rw [Walk.getVert_length]; exact P.end_mem_support⟩
  let t : ℕ := Nat.find hex
  have ht_spec : t ≤ R.length ∧ R.getVert t ∈ P.support := Nat.find_spec hex
  have ht_min : ∀ s < t, R.getVert s ∉ P.support := fun s hs hmem ↦
    Nat.find_min hex hs ⟨by omega, hmem⟩
  obtain ⟨q, hq_eq, hq_le⟩ := Walk.mem_support_iff_exists_getVert.mp ht_spec.2
  let Q : G.Walk (P.getVert a) (P.getVert q) :=
    Walk.cons hadj_c ((R.take t).copy rfl hq_eq.symm)
  have hQ_fwd : IsForwardWalk X Q := by
    simp only [Q, isForwardWalk_cons, isForwardWalk_copy]; exact ⟨hlt_c, hR.take t⟩
  have hQ_len : Q.length = t + 1 := by
    simp only [Q, Walk.length_cons, Walk.length_copy, Walk.take_length, Nat.min_eq_left ht_spec.1]
  have ha_lt_q : a < q := by
    have hlt_aq : X.symm (P.getVert a) < X.symm (P.getVert q) := by
      simpa [Walk.getVert_zero, Walk.getVert_length] using
        hQ_fwd.strictMono_getVert (i := 0) (j := Q.length) (by omega) le_rfl
    by_contra hge
    exact not_lt_of_ge (hP.monotone_getVert (by omega) (by omega)) hlt_aq
  have hQ_le : Q.length ≤ q - a := max_forward_subwalk_le hP hP_max (by omega) hq_le hQ_fwd
  have ha2_le_q : a + 2 ≤ q := by
    by_contra hlt_q
    have hq_succ : q = a + 1 := by omega
    have ht0 : t = 0 := by omega
    exact hc_ne (by rw [← Walk.getVert_zero R, ← ht0, ← hq_eq, hq_succ])
  refine ⟨q, Q, ha2_le_q, hq_le, hQ_fwd, by omega, hQ_le, fun w hwQ hwP ↦ ?_⟩
  simp only [Q, Walk.support_cons, List.mem_cons, Walk.support_copy] at hwQ
  rcases hwQ with rfl | hwR
  · exact Or.inl rfl
  · obtain ⟨s, hs_eq, hs_le⟩ := Walk.mem_support_iff_exists_getVert.mp hwR
    rw [Walk.take_length, Nat.min_eq_left ht_spec.1] at hs_le
    rw [Walk.take_getVert, Nat.min_eq_right hs_le] at hs_eq
    by_cases hst : s < t
    · exact absurd (hs_eq ▸ hwP) (ht_min s hst)
    · exact Or.inr (by rw [← hs_eq, show s = t by omega, hq_eq])

private lemma exists_vine_pair {k : ℕ} {X : Fin (Fintype.card V) ≃ V}
    (h : IsKOrdered k G X) {v₁ v_end : V} {P : G.Walk v₁ v_end} (hP : IsForwardWalk X P)
    (hP_max : ∀ (w : V) (R : G.Walk v₁ w), IsForwardWalk X R → R.length ≤ P.length)
    (hv_end : v_end = X ⟨Fintype.card V - 1, by have := h.two_le_card; omega⟩)
    (hL2 : 2 ≤ P.length) :
    ∃ (A : G.Walk (P.getVert 0) (P.getVert P.length))
      (B : G.Walk (P.getVert 0) (P.getVert (P.length - 1))),
      A.IsPath ∧ B.IsPath ∧
      (∀ w, w ∈ A.support → w ∈ B.support → w = P.getVert 0) ∧
      P.length ≤ A.length + B.length ∧ A.length + B.length ≤ 2 * P.length - 1 := by
  classical
  set L : ℕ := P.length
  let Inv : ℕ → Prop := fun q ↦
    2 ≤ q ∧ q ≤ L ∧
    ∃ (A : G.Walk (P.getVert 0) (P.getVert q))
      (B : G.Walk (P.getVert 0) (P.getVert (q - 1)))
      (a : ℕ) (Q : G.Walk (P.getVert a) (P.getVert q)),
      A.IsPath ∧ B.IsPath ∧
      (∀ w, w ∈ A.support → w ∈ B.support → w = P.getVert 0) ∧
      (∀ w ∈ B.support, X.symm w ≤ X.symm (P.getVert (q - 1))) ∧
      (∀ w ∈ A.support, X.symm w ≤ X.symm (P.getVert (q - 1)) ∨ w ∈ Q.support) ∧
      IsForwardWalk X Q ∧
      q ≤ A.length + B.length ∧ A.length + B.length ≤ 2 * q - 1
  obtain ⟨q₁, Q₁, hq₁_ge, hq₁_le, hQ₁_fwd, hQ₁_pos, hQ₁_len, hQ₁_inter⟩ :=
    exists_vine_chord h hP hP_max hv_end (a := 0) (by omega)
  have hInv₁ : Inv q₁ := by
    let B₁ : G.Walk (P.getVert 0) (P.getVert (q₁ - 1)) :=
      (P.take (q₁ - 1)).copy (Walk.getVert_zero P).symm rfl
    have hB₁_fwd : IsForwardWalk X B₁ := (isForwardWalk_copy _ rfl).mpr (hP.take (q₁ - 1))
    have hB₁_len : B₁.length = q₁ - 1 := by
      simp only [B₁, Walk.length_copy, Walk.take_length]; exact Nat.min_eq_left (by omega)
    have hB₁_sub : ∀ w ∈ B₁.support, w ∈ P.support := fun w hw ↦ by
      simp only [B₁, Walk.support_copy, Walk.support_take] at hw
      exact List.mem_of_mem_take hw
    refine ⟨by omega, hq₁_le, Q₁, B₁, 0, Q₁, hQ₁_fwd.isPath, hB₁_fwd.isPath, ?_,
      fun _ hwB ↦ hB₁_fwd.symm_le_of_mem_support hwB, fun _ hwA ↦ Or.inr hwA,
      hQ₁_fwd, by omega, by omega⟩
    intro w hwA hwB
    rcases hQ₁_inter w hwA (hB₁_sub w hwB) with rfl | rfl
    · rfl
    · exact absurd (hP.strictMono_getVert (i := q₁ - 1) (j := q₁) (by omega) hq₁_le)
        (not_lt_of_ge (hB₁_fwd.symm_le_of_mem_support hwB))
  have hstep : ∀ q : ℕ, q < L → Inv q → ∃ q', q + 1 ≤ q' ∧ Inv q' := by
    intro q hqL ⟨hq2, hqle, A, B, a, Q, hAp, hBp, hAB, hB_le, hA_loc, hQ_fwd, hlen_lo, hlen_hi⟩
    have hA_le_q : ∀ w ∈ A.support, X.symm w ≤ X.symm (P.getVert q) := fun w hw ↦
      (hA_loc w hw).elim (fun hle ↦ le_trans hle (hP.monotone_getVert (by omega) hqle))
        fun hwQ ↦ hQ_fwd.symm_le_of_mem_support hwQ
    obtain ⟨q', Q', hq'_ge, hq'_le, hQ'_fwd, hQ'_pos, hQ'_len, hQ'_inter⟩ :=
      exists_vine_chord h hP hP_max hv_end (a := q - 1) (by omega)
    let S : G.Walk (P.getVert q) (P.getVert (q' - 1)) :=
      ((P.drop q).take (q' - 1 - q)).copy rfl (by rw [Walk.drop_getVert]; congr 1; omega)
    have hS_fwd : IsForwardWalk X S :=
      (isForwardWalk_copy rfl _).mpr ((hP.drop q).take (q' - 1 - q))
    have hS_len : S.length = q' - 1 - q := by
      simp only [S, Walk.length_copy, Walk.take_length, Walk.drop_length]
      exact Nat.min_eq_left (by omega)
    have hS_sub : ∀ w ∈ S.support, w ∈ P.support := fun w hw ↦ by
      simp only [S, Walk.support_copy, Walk.support_take,
        Walk.drop_support_eq_support_drop_min] at hw
      exact List.mem_of_mem_drop (List.mem_of_mem_take hw)
    let A' : G.Walk (P.getVert 0) (P.getVert q') := B.append Q'
    let B' : G.Walk (P.getVert 0) (P.getVert (q' - 1)) := A.append S
    have hA'_path : A'.IsPath := by
      rw [Walk.isPath_append]
      exact ⟨hBp, hQ'_fwd.isPath.tail, List.disjoint_left.mpr fun w hwB hwQ' ↦
        not_lt_of_ge (hB_le w hwB) (hQ'_fwd.lt_symm_of_mem_support_tail hwQ')⟩
    have hB'_path : B'.IsPath := by
      rw [Walk.isPath_append]
      exact ⟨hAp, hS_fwd.isPath.tail, List.disjoint_left.mpr fun w hwA hwS ↦
        not_lt_of_ge (hA_le_q w hwA) (hS_fwd.lt_symm_of_mem_support_tail hwS)⟩
    have hA'B' : ∀ w, w ∈ A'.support → w ∈ B'.support → w = P.getVert 0 := by
      intro w hwA' hwB'
      simp only [A', B', Walk.support_append, List.mem_append] at hwA' hwB'
      rcases hwA' with hwB | hwQ' <;> rcases hwB' with hwA | hwS
      · exact hAB w hwA hwB
      · have h1 := le_trans (hB_le w hwB) (hP.monotone_getVert (by omega) hqle)
        exact absurd (lt_of_le_of_lt h1 (hS_fwd.lt_symm_of_mem_support_tail hwS)) (lt_irrefl _)
      · have hwQ'_mem : w ∈ Q'.support := List.mem_of_mem_tail hwQ'
        have hw_gt := hQ'_fwd.lt_symm_of_mem_support_tail hwQ'
        have hwQ : w ∈ Q.support := (hA_loc w hwA).resolve_left (not_le_of_gt hw_gt)
        have hw_ne_start : w ≠ P.getVert (q - 1) := fun heq ↦ by
          rw [heq] at hw_gt; exact lt_irrefl _ hw_gt
        have hw_ne_end : w ≠ P.getVert q := fun heq ↦ by
          subst heq
          rcases hQ'_inter (P.getVert q) hwQ'_mem (P.getVert_mem_support q) with he1 | he2
          · exact hw_ne_start he1
          · have hlt := hP.strictMono_getVert (i := q) (j := q') (by omega) hq'_le
            rw [he2] at hlt; exact lt_irrefl _ hlt
        let R₁ : G.Walk (P.getVert (q - 1)) w := Q'.takeUntil w hwQ'_mem
        let R₂ : G.Walk w (P.getVert q) := Q.dropUntil w hwQ
        have hR₁_pos : 1 ≤ R₁.length := by
          cases hR1 : R₁ with | nil => exact absurd rfl hw_ne_start.symm | cons _ _ => simp
        have hR₂_pos : 1 ≤ R₂.length := by
          cases hR2 : R₂ with | nil => exact absurd rfl hw_ne_end | cons _ _ => simp
        have hlen_le := max_forward_subwalk_le hP hP_max (i := q - 1) (j := q)
          (by omega) hqle (R := R₁.append R₂)
          (isForwardWalk_append.mpr ⟨hQ'_fwd.takeUntil hwQ'_mem, hQ_fwd.dropUntil hwQ⟩)
        rw [Walk.length_append] at hlen_le; omega
      · have hwQ'_mem : w ∈ Q'.support := List.mem_of_mem_tail hwQ'
        have hwS_mem : w ∈ S.support := List.mem_of_mem_tail hwS
        have hw_lt := hQ'_fwd.lt_symm_of_mem_support_tail hwQ'
        have hw_le := hS_fwd.symm_le_of_mem_support hwS_mem
        rcases hQ'_inter w hwQ'_mem (hS_sub w hwS_mem) with rfl | rfl
        · exact absurd hw_lt (lt_irrefl _)
        · exact absurd (hP.strictMono_getVert (i := q' - 1) (j := q') (by omega) hq'_le)
            (not_lt_of_ge hw_le)
    refine ⟨q', by omega, by omega, hq'_le, A', B', q - 1, Q', hA'_path, hB'_path, hA'B',
      fun w hwB' ↦ ?_, fun w hwA' ↦ ?_, hQ'_fwd,
      by simp [A', B', hS_len]; omega, by simp [A', B', hS_len]; omega⟩
    · simp only [B', Walk.support_append, List.mem_append] at hwB'
      exact hwB'.elim
        (fun hwA ↦ le_trans (hA_le_q w hwA) (hP.monotone_getVert (by omega) (by omega)))
        fun hwS ↦ hS_fwd.symm_le_of_mem_support (List.mem_of_mem_tail hwS)
    · simp only [A', Walk.support_append, List.mem_append] at hwA'
      exact hwA'.elim
        (fun hwB ↦ Or.inl (le_trans (hB_le w hwB) (hP.monotone_getVert (by omega) (by omega))))
        fun hwQ' ↦ Or.inr (List.mem_of_mem_tail hwQ')
  have hreach : ∀ d : ℕ, ∀ q : ℕ, L - q ≤ d → Inv q → Inv L := by
    intro d; induction d with
    | zero => intro q hq hInv; exact (show q = L by have := hInv.2.1; omega) ▸ hInv
    | succ d ih =>
      intro q hq hInv
      by_cases hqL : q < L
      · obtain ⟨q', hqq', hInv'⟩ := hstep q hqL hInv; exact ih q' (by omega) hInv'
      · exact (show q = L by have := hInv.2.1; omega) ▸ hInv
  obtain ⟨_, _, A, B, _, _, hAp, hBp, hAB, _, _, _, hlen_lo, hlen_hi⟩ :=
    hreach L q₁ (by omega) hInv₁
  exact ⟨A, B, hAp, hBp, hAB, hlen_lo, hlen_hi⟩

/-- **Core vine cycle claim**: in any `k`-ordered graph, a longest forward walk `P` starting at a
vertex `v₁` before the last two vertices ends at the last vertex `X (|V| - 1)`, has length at
least `2`, and yields a simple cycle of length in `[P.length + 1, 2 * P.length]`. -/
theorem IsKOrdered.exists_cycle_length_of_max_forward_walk {k : ℕ}
    {X : Fin (Fintype.card V) ≃ V} (h : IsKOrdered k G X) {v₁ v_end : V}
    (hv₁ : (X.symm v₁).val + 2 < Fintype.card V) {P : G.Walk v₁ v_end} (hP : IsForwardWalk X P)
    (hP_max : ∀ (w : V) (R : G.Walk v₁ w), IsForwardWalk X R → R.length ≤ P.length) :
    v_end = X ⟨Fintype.card V - 1, by have := h.two_le_card; omega⟩ ∧
      2 ≤ P.length ∧
      ∃ l ∈ (cycleLengths G), P.length + 1 ≤ l ∧ l ≤ 2 * P.length := by
  have h2 := h.two_le_card
  have hv_end : v_end = X ⟨Fintype.card V - 1, by omega⟩ := by
    by_contra hne
    have hlt : (X.symm v_end).val + 1 < Fintype.card V := by
      have his := (X.symm v_end).isLt
      have hne_val : (X.symm v_end).val ≠ Fintype.card V - 1 := fun heq ↦ hne <| by
        rw [← show X.symm v_end = ⟨Fintype.card V - 1, by omega⟩ from Fin.ext heq,
          X.apply_symm_apply]
      omega
    have hfwd := h.forwardDeg_ge_one_of_lt_last hlt
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [← forwardDeg_def]; omega :
      0 < (forwardNeighbors G X (X.symm v_end)).card)
    obtain ⟨hadj, hltw⟩ := mem_forwardNeighbors_iff.mp hw
    rw [X.apply_symm_apply] at hadj
    have hle := hP_max w (P.append (Walk.cons hadj Walk.nil))
      (isForwardWalk_append.mpr ⟨hP, hltw, trivial⟩)
    simp at hle
  have hL2 : 2 ≤ P.length := by
    obtain ⟨R, hR, hRlen⟩ := IsKOrdered.exists_forward_walk_to_last_length_ge_two h hv₁
    have := hP_max _ R hR; omega
  obtain ⟨A, B, hAp, hBp, hAB, hlen_lo, hlen_hi⟩ := exists_vine_pair h hP hP_max hv_end hL2
  exact ⟨hv_end, hL2, vine_close_cycle hP hL2 A B hAp hBp hAB hlen_lo hlen_hi⟩

/-- **Vine lemma**: if a `k`-ordered graph contains a forward walk of length `ℓ ≥ 2`, then it has
at least `Real.logb 2 (ℓ + 1) - 1` distinct cycle lengths. -/
theorem IsKOrdered.logb_le_card_cycleLengths_of_forward_walk {k ℓ : ℕ}
    {X : Fin (Fintype.card V) ≃ V} (h : IsKOrdered k G X) (hℓ : 2 ≤ ℓ)
    (hp : ∃ (u v : V) (p : G.Walk u v), IsForwardWalk X p ∧ p.length = ℓ) :
    Real.logb 2 ((ℓ : ℝ) + 1) - 1 ≤ ((cycleLengths G).card : ℝ) := by
  classical
  let lengths : Finset ℕ := (Finset.range (Fintype.card V)).filter fun len ↦
    ∃ (u v : V) (q : G.Walk u v), IsForwardWalk X q ∧ q.length = len
  have hℓ_mem : ℓ ∈ lengths := by
    obtain ⟨u, v, p, hp_fwd, hp_len⟩ := hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hp_len ▸ hp_fwd.isPath.length_lt),
      u, v, p, hp_fwd, hp_len⟩
  have hℓ_le_M : ℓ ≤ lengths.max' ⟨ℓ, hℓ_mem⟩ := Finset.le_max' lengths ℓ hℓ_mem
  obtain ⟨u₀, v_end, Q, hQ_fwd, hQ_len⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem lengths ⟨ℓ, hℓ_mem⟩)).2
  have hQ_max : ∀ (a b : V) (R : G.Walk a b), IsForwardWalk X R → R.length ≤ Q.length :=
    fun a b R hR ↦ hQ_len ▸ Finset.le_max' lengths R.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hR.isPath.length_lt, a, b, R, hR, rfl⟩)
  have hinterval : ∀ t : ℕ, 2 ≤ t → t ≤ ℓ → ∃ l ∈ (cycleLengths G), t + 1 ≤ l ∧ l ≤ 2 * t := by
    intro t ht2 htℓ
    let P : G.Walk (Q.getVert (Q.length - t)) v_end := Q.drop (Q.length - t)
    have hP_fwd : IsForwardWalk X P := hQ_fwd.drop (Q.length - t)
    have hP_len : P.length = t := by simp only [P, Walk.drop_length]; omega
    have hP_max : ∀ (w : V) (R : G.Walk (Q.getVert (Q.length - t)) w),
        IsForwardWalk X R → R.length ≤ P.length := fun w R hR ↦ by
      have hle := hQ_max u₀ w ((Q.take (Q.length - t)).append R)
        (isForwardWalk_append.mpr ⟨hQ_fwd.take _, hR⟩)
      simp only [Walk.length_append, Walk.take_length,
        Nat.min_eq_left (by omega : Q.length - t ≤ Q.length)] at hle
      omega
    have hv₁_lt : (X.symm (Q.getVert (Q.length - t))).val + 2 < Fintype.card V := by
      simpa [P] using hP_fwd.val_getVert_add_two_lt (a := 0) (by omega)
    obtain ⟨_, _, l, hl_mem, hl_lo, hl_hi⟩ :=
      IsKOrdered.exists_cycle_length_of_max_forward_walk h hv₁_lt hP_fwd hP_max
    rw [hP_len] at hl_lo hl_hi; exact ⟨l, hl_mem, hl_lo, hl_hi⟩
  let m : ℕ := Nat.log 2 ℓ
  have hdyadic : ∀ s ∈ Finset.Icc 1 m,
      ∃ l ∈ (cycleLengths G), 2 ^ s + 1 ≤ l ∧ l ≤ 2 ^ (s + 1) := fun s hs ↦ by
    obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hs
    have h2s_ge : 2 ≤ 2 ^ s :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hs1)
    have h2s_le : 2 ^ s ≤ ℓ :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hsm) (Nat.pow_log_le_self 2 (by omega))
    obtain ⟨l, hl_mem, hl_lo, hl_hi⟩ := hinterval (2 ^ s) h2s_ge h2s_le
    exact ⟨l, hl_mem, hl_lo, by rw [pow_succ']; exact hl_hi⟩
  let f : ℕ → ℕ := fun s ↦ if hs : s ∈ Finset.Icc 1 m then (hdyadic s hs).choose else 0
  have hf_mem : ∀ s ∈ Finset.Icc 1 m,
      f s ∈ (cycleLengths G) ∧ 2 ^ s + 1 ≤ f s ∧ f s ≤ 2 ^ (s + 1) := fun s hs ↦ by
    simp only [f, hs, ↓reduceDIte]; exact (hdyadic s hs).choose_spec
  have hcard_le : m ≤ (cycleLengths G).card := by
    have hle : (Finset.Icc 1 m).card ≤ (cycleLengths G).card :=
      Finset.card_le_card_of_injOn f (fun s hs ↦ (hf_mem s hs).1)
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          obtain ⟨_, h1_lo, h1_hi⟩ := hf_mem s₁ hs₁; obtain ⟨_, h2_lo, h2_hi⟩ := hf_mem s₂ hs₂
          rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
          · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt; omega
          · rfl
          · have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt; omega)
    simpa [Nat.card_Icc] using hle
  have hpow_gt : ℓ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have hpow_le : ((ℓ : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast (by omega : ℓ + 1 ≤ 2 ^ (m + 1))
  have hlog_le : Real.logb 2 ((ℓ : ℝ) + 1) ≤ (m : ℝ) + 1 := calc
    Real.logb 2 ((ℓ : ℝ) + 1) ≤ Real.logb 2 ((2 : ℝ) ^ (m + 1)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
    _ = ((m + 1 : ℕ) : ℝ) * Real.logb 2 2 := Real.logb_pow 2 2 (m + 1)
    _ = (m : ℝ) + 1 := by
      rw [Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add, Nat.cast_one]
  linarith [(by exact_mod_cast hcard_le : (m : ℝ) ≤ ((cycleLengths G).card : ℝ))]

end VineLemma

end Papers.arxiv_2504_11656
