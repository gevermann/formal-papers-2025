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


public import Papers.arxiv_2505_11947.TrailDecomposition

/-!
# Linear-Time Support Network Counting and Reticulation Minimization

Constructive linear-time algorithms and formal correctness/step-count proofs for
`arXiv:2505.11947v1` Sections 4–5: linear-time support tree/network counting
(`Eq. (2)`, `Propositions 10, 12, 14`) and linear-time reticulation minimization (`Problem 1`,
`Theorem 15`).

## Main declarations

- `countSupportTreesWithSteps`, `countSupportTreesWithSteps_spec`
- `countSupportNetworksWithSteps`, `countSupportNetworksWithSteps_spec`
- `countMinimalSupportNetworksWithSteps`, `countMinimalSupportNetworksWithSteps_spec`
- `countMinimumSupportNetworksWithSteps`, `countMinimumSupportNetworksWithSteps_spec`
- `CompZigZagTrail.mem_arcSet_of_mem_edgeList`, `CompZigZagTrail.edgeEquiv`
- `reticulationMinimization`, `reticulationMinimization_spec`

## Source correspondence

- `takatora-counting.tex`:
  - Section 2.2, Eq. `(2)`
  - Section 4.1–4.3, Propositions 10, 12, 14
  - Section 5, Problem 1 and Theorem 15
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

/-! ### 4. Linear-Time Support Network Counting Algorithms -/

section SupportCounting
variable {V : Type*} [Fintype V]

private lemma prod_zigZagDecomp_eq_list_map {N : Digraph V} {L : List (CompZigZagTrail V)}
    (hnd : (L.map (CompZigZagTrail.toSubdigraph N)).Nodup)
    (hcov : ∀ Z : Subdigraph N, Z ∈ zigZagDecomp N ↔ ∃ t ∈ L, t.toSubdigraph N = Z)
    (f : Subdigraph N → ℕ) :
    (∏ Z ∈ zigZagDecomp N, f Z) = (L.map (fun t ↦ f (t.toSubdigraph N))).prod := by
  classical
  have hfin : (L.map (CompZigZagTrail.toSubdigraph N)).toFinset = zigZagDecomp N := by
    ext Z; rw [List.mem_toFinset, List.mem_map, hcov Z]
  rw [← hfin, List.prod_toFinset _ hnd, List.map_map]; rfl

private lemma foldl_prod_steps {α : Type*} (L : List α) (val cost : α → ℕ) (a s : ℕ) :
    (L.foldl (fun p t ↦ (p.1 * val t, p.2 + cost t)) (a, s)).1 = a * (L.map val).prod ∧
    (L.foldl (fun p t ↦ (p.1 * val t, p.2 + cost t)) (a, s)).2 = s + (L.map cost).sum := by
  induction L generalizing a s with
  | nil => simp
  | cons x t ih =>
    obtain ⟨h1, h2⟩ := ih (a * val x) (s + cost x)
    simpa [mul_assoc, add_assoc] using And.intro h1 h2

private lemma sum_edgeList_length_eq {N : Digraph V} {L : List (CompZigZagTrail V)}
    (hnd : (L.map (CompZigZagTrail.toSubdigraph N)).Nodup)
    (hcov : ∀ Z : Subdigraph N, Z ∈ zigZagDecomp N ↔ ∃ t ∈ L, t.toSubdigraph N = Z)
    (hlen : ∀ t ∈ L, (t.toSubdigraph N).edgeCount = t.edgeList.length)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    (L.map (fun t ↦ t.edgeList.length)).sum = N.arcCount := by
  classical
  have hfin : (L.map (CompZigZagTrail.toSubdigraph N)).toFinset = zigZagDecomp N := by
    ext Z; rw [List.mem_toFinset, List.mem_map, hcov Z]
  have hsum : (L.map (fun t ↦ (t.toSubdigraph N).edgeCount)).sum =
      (L.map (fun t ↦ t.edgeList.length)).sum := by
    congr 1; exact List.map_congr_left fun t ht ↦ hlen t ht
  have hmap : L.map (fun t ↦ (t.toSubdigraph N).edgeCount) =
      (L.map (CompZigZagTrail.toSubdigraph N)).map Subdigraph.edgeCount := by
    rw [List.map_map]; rfl
  rw [← hsum, hmap, ← List.sum_toFinset _ hnd, hfin]
  exact hN.sum_edgeCount_zigZagDecomp

private lemma length_decomp_le_arcCount {N : Digraph V} {L : List (CompZigZagTrail V)}
    (hsum : (L.map (fun t ↦ t.edgeList.length)).sum = N.arcCount) :
    L.length ≤ N.arcCount := by
  have hle : L.length ≤ (L.map (fun t ↦ t.edgeList.length)).sum := by
    clear hsum
    induction L with
    | nil => simp
    | cons t ts ih =>
      have h1 := t.nonempty
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega

/-- Linear-time algorithm computing `(supportTrees N).card` together with step count. -/
def countSupportTreesWithSteps {N : Digraph V} (S : SparseDigraphAdj N) : ℕ × ℕ :=
  let dec := compZigZagDecomp S
  dec.1.foldl (fun p t ↦
    let fac := match t.kind with
      | .crown => 2 | .mFence => t.edgeList.length / 2 | .nFence => 1 | .wFence => 0
    (p.1 * fac, p.2 + 1)) (1, dec.2)

/-- Exact correctness and linear step bound for `countSupportTreesWithSteps`. -/
theorem countSupportTreesWithSteps_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let res := countSupportTreesWithSteps S
    res.1 = (supportTrees N).card ∧ N.arcCount ≤ res.2 ∧ res.2 ≤ 16 * N.arcCount := by
  classical
  obtain ⟨_, hnd, hcov, hlen, hkind, _, hs_lo, hs_hi⟩ := compZigZagDecomp_spec S hN
  set dec := compZigZagDecomp S
  have hfl := foldl_prod_steps dec.1 (fun t ↦ match t.kind with
    | .crown => 2 | .mFence => t.edgeList.length / 2 | .nFence => 1 | .wFence => 0)
    (fun _ ↦ 1) 1 dec.2
  have hsum := sum_edgeList_length_eq hnd hcov hlen hN
  have hdl := length_decomp_le_arcCount hsum
  refine ⟨?_, by dsimp [countSupportTreesWithSteps]; rw [hfl.2]; omega,
    by dsimp [countSupportTreesWithSteps]; rw [hfl.2]; simp only [List.map_const',
      List.sum_replicate,
      smul_eq_mul, mul_one]; omega⟩
  rw [countSupportTreesWithSteps, hfl.1, one_mul, hN.card_supportTrees_eq_prod,
    prod_zigZagDecomp_eq_list_map hnd hcov]
  congr 1; refine List.map_congr_left fun t ht ↦ ?_
  have hk := hkind t ht; have hl := hlen t ht
  cases htk : t.kind
  · have hC := hk.1.mp htk
    have hnW : ¬ IsWFence N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨hC, h⟩
    have hnN : ¬ IsNFence N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.1 ⟨hC, h⟩
    simp [hnW, hnN, hC]
  · have hM := hk.2.1.mp htk
    have hnW : ¬ IsWFence N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.2.2.2.1 ⟨hM, h⟩
    have hnN : ¬ IsNFence N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.2.2.1 ⟨hM, h⟩
    have hnC : ¬ IsCrown N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.1 ⟨h, hM⟩
    simp [hnW, hnN, hnC, hl]
  · have hNf := hk.2.2.1.mp htk
    have hnW : ¬ IsWFence N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.2.2.2.2 ⟨hNf, h⟩
    simp [hnW, hNf]
  · simp [hk.2.2.2.mp htk]

/-- Linear-time algorithm computing `(supportNetworks N).card` together with step count. -/
def countSupportNetworksWithSteps {N : Digraph V} (S : SparseDigraphAdj N) : ℕ × ℕ :=
  let dec := compZigZagDecomp S
  dec.1.foldl (fun p t ↦
    let r := match t.kind with
      | .crown => lucasWithSteps t.edgeList.length
      | _ => fibWithSteps t.edgeList.length
    (p.1 * r.1, p.2 + r.2)) (1, dec.2)

/-- Exact correctness and linear step bound for `countSupportNetworksWithSteps`. -/
theorem countSupportNetworksWithSteps_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let res := countSupportNetworksWithSteps S
    res.1 = (supportNetworks N).card ∧ N.arcCount ≤ res.2 ∧ res.2 ≤ 16 * N.arcCount := by
  classical
  obtain ⟨_, hnd, hcov, hlen, hkind, _, hs_lo, hs_hi⟩ := compZigZagDecomp_spec S hN
  set dec := compZigZagDecomp S
  let val : CompZigZagTrail V → ℕ := fun t ↦ match t.kind with
    | .crown => (lucasWithSteps t.edgeList.length).1
    | _ => (fibWithSteps t.edgeList.length).1
  let cost : CompZigZagTrail V → ℕ := fun t ↦ match t.kind with
    | .crown => (lucasWithSteps t.edgeList.length).2
    | _ => (fibWithSteps t.edgeList.length).2
  have hfl := foldl_prod_steps dec.1 val cost 1 dec.2
  have hsum := sum_edgeList_length_eq hnd hcov hlen hN
  have hdl := length_decomp_le_arcCount hsum
  have hcost_le : (dec.1.map cost).sum ≤ N.arcCount + dec.1.length := by
    have hle : (dec.1.map cost).sum ≤ (dec.1.map fun t ↦ t.edgeList.length + 1).sum := by
      induction dec.1 with
      | nil => simp
      | cons t ts ih =>
        have hc : cost t ≤ t.edgeList.length + 1 := by
          cases htk : t.kind <;> simp only [cost, htk]
          · exact (lucasWithSteps_spec _).2
          · exact (fibWithSteps_spec _).2
          · exact (fibWithSteps_spec _).2
          · exact (fibWithSteps_spec _).2
        simp only [List.map_cons, List.sum_cons]; omega
    have hsum1 : (dec.1.map fun t ↦ t.edgeList.length + 1).sum =
        (dec.1.map fun t ↦ t.edgeList.length).sum + dec.1.length := by
      induction dec.1 with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    omega
  have hfn : (fun (p : ℕ × ℕ) (t : CompZigZagTrail V) ↦
      let r := match t.kind with
        | .crown => lucasWithSteps t.edgeList.length
        | _ => fibWithSteps t.edgeList.length
      (p.1 * r.1, p.2 + r.2)) = (fun p t ↦ (p.1 * val t, p.2 + cost t)) := by
    funext p t; cases hk : t.kind <;> simp [val, cost, hk]
  have hcount_eq : countSupportNetworksWithSteps S =
      dec.1.foldl (fun p t ↦ (p.1 * val t, p.2 + cost t)) (1, dec.2) := by
    dsimp only [countSupportNetworksWithSteps]; rw [hfn]
  refine ⟨?_, by rw [hcount_eq, hfl.2]; omega, by rw [hcount_eq, hfl.2]; omega⟩
  rw [hcount_eq]
  rw [hfl.1, one_mul, hN.card_supportNetworks_eq_prod]
  have hf_eq : (zigZagDecomp N).filter (IsFence N) =
      (zigZagDecomp N).filter fun Z ↦ ¬ IsCrown N Z := by
    ext Z; simp only [Finset.mem_filter, isFence_iff]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, mem_zigZagDecomp_iff.mp h1, h3⟩⟩
  rw [hf_eq]
  have hcomb : (∏ Z ∈ (zigZagDecomp N).filter (fun Z ↦ ¬ IsCrown N Z), Nat.fib Z.edgeCount) *
      (∏ Z ∈ (zigZagDecomp N).filter (IsCrown N), Nat.lucas Z.edgeCount) =
      ∏ Z ∈ zigZagDecomp N,
        (if IsCrown N Z then Nat.lucas Z.edgeCount else Nat.fib Z.edgeCount) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (zigZagDecomp N) (IsCrown N), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun Z hZ ↦ by simp [(Finset.mem_filter.mp hZ).2]
    · exact Finset.prod_congr rfl fun Z hZ ↦ by simp [(Finset.mem_filter.mp hZ).2]
  rw [hcomb, prod_zigZagDecomp_eq_list_map hnd hcov]
  congr 1; refine List.map_congr_left fun t ht ↦ ?_
  have hk := hkind t ht; have hl := hlen t ht
  cases htk : t.kind
  · simp [val, htk, hk.1.mp htk, hl, (lucasWithSteps_spec _).1]
  · have hnC : ¬ IsCrown N (t.toSubdigraph N) :=
      fun h ↦ hN.disjoint_trail_types.1 ⟨h, hk.2.1.mp htk⟩
    simp [val, htk, hnC, hl, (fibWithSteps_spec _).1]
  · have hnC : ¬ IsCrown N (t.toSubdigraph N) :=
      fun h ↦ hN.disjoint_trail_types.2.1 ⟨h, hk.2.2.1.mp htk⟩
    simp [val, htk, hnC, hl, (fibWithSteps_spec _).1]
  · have hnC : ¬ IsCrown N (t.toSubdigraph N) :=
      fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨h, hk.2.2.2.mp htk⟩
    simp [val, htk, hnC, hl, (fibWithSteps_spec _).1]

/-- Linear-time algorithm computing `(minimalSupportNetworks N).card` together with step count. -/
def countMinimalSupportNetworksWithSteps {N : Digraph V} (S : SparseDigraphAdj N) : ℕ × ℕ :=
  let dec := compZigZagDecomp S
  dec.1.foldl (fun p t ↦
    let r := match t.kind with
      | .crown => perrinWithSteps t.edgeList.length
      | _ => padovanWithSteps t.edgeList.length
    (p.1 * r.1, p.2 + r.2)) (1, dec.2)

/-- Exact correctness and linear step bound for `countMinimalSupportNetworksWithSteps`. -/
theorem countMinimalSupportNetworksWithSteps_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let res := countMinimalSupportNetworksWithSteps S
    res.1 = (minimalSupportNetworks N).card ∧ N.arcCount ≤ res.2 ∧ res.2 ≤ 16 * N.arcCount := by
  classical
  obtain ⟨_, hnd, hcov, hlen, hkind, _, hs_lo, hs_hi⟩ := compZigZagDecomp_spec S hN
  set dec := compZigZagDecomp S
  let val : CompZigZagTrail V → ℕ := fun t ↦ match t.kind with
    | .crown => (perrinWithSteps t.edgeList.length).1
    | _ => (padovanWithSteps t.edgeList.length).1
  let cost : CompZigZagTrail V → ℕ := fun t ↦ match t.kind with
    | .crown => (perrinWithSteps t.edgeList.length).2
    | _ => (padovanWithSteps t.edgeList.length).2
  have hfl := foldl_prod_steps dec.1 val cost 1 dec.2
  have hsum := sum_edgeList_length_eq hnd hcov hlen hN
  have hdl := length_decomp_le_arcCount hsum
  have hcost_le : (dec.1.map cost).sum ≤ N.arcCount + dec.1.length := by
    have hle : (dec.1.map cost).sum ≤ (dec.1.map fun t ↦ t.edgeList.length + 1).sum := by
      induction dec.1 with
      | nil => simp
      | cons t ts ih =>
        have hc : cost t ≤ t.edgeList.length + 1 := by
          cases htk : t.kind <;> simp only [cost, htk]
          · exact (perrinWithSteps_spec _).2
          · exact (padovanWithSteps_spec _).2
          · exact (padovanWithSteps_spec _).2
          · exact (padovanWithSteps_spec _).2
        simp only [List.map_cons, List.sum_cons]; omega
    have hsum1 : (dec.1.map fun t ↦ t.edgeList.length + 1).sum =
        (dec.1.map fun t ↦ t.edgeList.length).sum + dec.1.length := by
      induction dec.1 with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    omega
  have hfn : (fun (p : ℕ × ℕ) (t : CompZigZagTrail V) ↦
      let r := match t.kind with
        | .crown => perrinWithSteps t.edgeList.length
        | _ => padovanWithSteps t.edgeList.length
      (p.1 * r.1, p.2 + r.2)) = (fun p t ↦ (p.1 * val t, p.2 + cost t)) := by
    funext p t; cases hk : t.kind <;> simp [val, cost, hk]
  have hcount_eq : countMinimalSupportNetworksWithSteps S =
      dec.1.foldl (fun p t ↦ (p.1 * val t, p.2 + cost t)) (1, dec.2) := by
    dsimp only [countMinimalSupportNetworksWithSteps]; rw [hfn]
  refine ⟨?_, by rw [hcount_eq, hfl.2]; omega, by rw [hcount_eq, hfl.2]; omega⟩
  rw [hcount_eq]
  rw [hfl.1, one_mul, hN.card_minimalSupportNetworks_eq_prod]
  have hf_eq : (zigZagDecomp N).filter (IsFence N) =
      (zigZagDecomp N).filter fun Z ↦ ¬ IsCrown N Z := by
    ext Z; simp only [Finset.mem_filter, isFence_iff]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, mem_zigZagDecomp_iff.mp h1, h3⟩⟩
  rw [hf_eq]
  have hcomb : (∏ Z ∈ (zigZagDecomp N).filter (fun Z ↦ ¬ IsCrown N Z), padovanSeq Z.edgeCount) *
      (∏ Z ∈ (zigZagDecomp N).filter (IsCrown N), Nat.perrin Z.edgeCount) =
      ∏ Z ∈ zigZagDecomp N,
        (if IsCrown N Z then Nat.perrin Z.edgeCount else padovanSeq Z.edgeCount) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (zigZagDecomp N) (IsCrown N), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun Z hZ ↦ by simp [(Finset.mem_filter.mp hZ).2]
    · exact Finset.prod_congr rfl fun Z hZ ↦ by simp [(Finset.mem_filter.mp hZ).2]
  rw [hcomb, prod_zigZagDecomp_eq_list_map hnd hcov]
  congr 1; refine List.map_congr_left fun t ht ↦ ?_
  have hk := hkind t ht; have hl := hlen t ht
  cases htk : t.kind
  · simp [val, htk, hk.1.mp htk, hl, (perrinWithSteps_spec _).1]
  · have hnC : ¬ IsCrown N (t.toSubdigraph N) :=
      fun h ↦ hN.disjoint_trail_types.1 ⟨h, hk.2.1.mp htk⟩
    simp [val, htk, hnC, hl, (padovanWithSteps_spec _).1]
  · have hnC : ¬ IsCrown N (t.toSubdigraph N) :=
      fun h ↦ hN.disjoint_trail_types.2.1 ⟨h, hk.2.2.1.mp htk⟩
    simp [val, htk, hnC, hl, (padovanWithSteps_spec _).1]
  · have hnC : ¬ IsCrown N (t.toSubdigraph N) :=
      fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨h, hk.2.2.2.mp htk⟩
    simp [val, htk, hnC, hl, (padovanWithSteps_spec _).1]

/-- Linear-time algorithm computing `(minimumSupportNetworks N).card` together with step count. -/
def countMinimumSupportNetworksWithSteps {N : Digraph V} (S : SparseDigraphAdj N) : ℕ × ℕ :=
  let dec := compZigZagDecomp S
  dec.1.foldl (fun p t ↦
    let fac := match t.kind with
      | .crown => 2 | .mFence | .wFence => t.edgeList.length / 2 | .nFence => 1
    (p.1 * fac, p.2 + 1)) (1, dec.2)

/-- Exact correctness and linear step bound for `countMinimumSupportNetworksWithSteps`. -/
theorem countMinimumSupportNetworksWithSteps_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let res := countMinimumSupportNetworksWithSteps S
    res.1 = (minimumSupportNetworks N).card ∧ N.arcCount ≤ res.2 ∧ res.2 ≤ 16 * N.arcCount := by
  classical
  obtain ⟨_, hnd, hcov, hlen, hkind, _, hs_lo, hs_hi⟩ := compZigZagDecomp_spec S hN
  set dec := compZigZagDecomp S
  have hfl := foldl_prod_steps dec.1 (fun t ↦ match t.kind with
    | .crown => 2 | .mFence | .wFence => t.edgeList.length / 2 | .nFence => 1) (fun _ ↦ 1) 1 dec.2
  have hsum := sum_edgeList_length_eq hnd hcov hlen hN
  have hdl := length_decomp_le_arcCount hsum
  refine ⟨?_, by dsimp [countMinimumSupportNetworksWithSteps]; rw [hfl.2]; omega,
    by dsimp [countMinimumSupportNetworksWithSteps]; rw [hfl.2]; simp only [List.map_const',
      List.sum_replicate, smul_eq_mul, mul_one]; omega⟩
  rw [countMinimumSupportNetworksWithSteps, hfl.1, one_mul, hN.card_minimumSupportNetworks_eq_prod]
  let f : Subdigraph N → ℕ :=
    fun Z ↦ if IsCrown N Z then 2 else if IsNFence N Z then 1 else Z.edgeCount / 2
  have hprod : 2 ^ ((zigZagDecomp N).filter (IsCrown N)).card *
      ∏ Z ∈ (zigZagDecomp N).filter (fun Z ↦ IsMFence N Z ∨ IsWFence N Z), (Z.edgeCount / 2) =
      ∏ Z ∈ zigZagDecomp N, f Z := by
    let K := (zigZagDecomp N).filter (IsCrown N)
    let MW := (zigZagDecomp N).filter (fun Z ↦ IsMFence N Z ∨ IsWFence N Z)
    let Nf := (zigZagDecomp N).filter (IsNFence N)
    have hK_MW : Disjoint K MW := Finset.disjoint_left.mpr fun Z h1 h2 ↦ by
      have hC := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp h2).2 with hM | hW
      exacts [hN.disjoint_trail_types.1 ⟨hC, hM⟩, hN.disjoint_trail_types.2.2.1 ⟨hC, hW⟩]
    have hKMW_N : Disjoint (K ∪ MW) Nf := Finset.disjoint_left.mpr fun Z h1 h2 ↦ by
      have hNf := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hK | hMW
      · exact hN.disjoint_trail_types.2.1 ⟨(Finset.mem_filter.mp hK).2, hNf⟩
      · rcases (Finset.mem_filter.mp hMW).2 with hM | hW
        exacts [hN.disjoint_trail_types.2.2.2.1 ⟨hM, hNf⟩,
          hN.disjoint_trail_types.2.2.2.2.2 ⟨hNf, hW⟩]
    have hu : (K ∪ MW) ∪ Nf = zigZagDecomp N := by
      ext Z; simp only [K, MW, Nf, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h, fun hZ ↦ ?_⟩
      rcases hN.crown_or_mFence_or_nFence_or_wFence hZ with h | h | h | h
      · exact .inl (.inl ⟨hZ, h⟩)
      · exact .inl (.inr ⟨hZ, .inl h⟩)
      · exact .inr ⟨hZ, h⟩
      · exact .inl (.inr ⟨hZ, .inr h⟩)
    have hK : ∏ Z ∈ K, f Z = 2 ^ K.card := by
      rw [← Finset.prod_const (b := 2)]
      exact Finset.prod_congr rfl fun Z hZ ↦ by simp [f, (Finset.mem_filter.mp hZ).2]
    have hMW : ∏ Z ∈ MW, f Z = ∏ Z ∈ MW, Z.edgeCount / 2 := Finset.prod_congr rfl fun Z hZ ↦ by
      rcases (Finset.mem_filter.mp hZ).2 with hM | hW
      · have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.1 ⟨h, hM⟩
        have hnN : ¬ IsNFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.1 ⟨hM, h⟩
        simp [f, hnC, hnN]
      · have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨h, hW⟩
        have hnN : ¬ IsNFence N Z := fun h ↦ hN.disjoint_trail_types.2.2.2.2.2 ⟨h, hW⟩
        simp [f, hnC, hnN]
    have hNf : ∏ Z ∈ Nf, f Z = 1 := Finset.prod_eq_one fun Z hZ ↦ by
      have hN' := (Finset.mem_filter.mp hZ).2
      have hnC : ¬ IsCrown N Z := fun h ↦ hN.disjoint_trail_types.2.1 ⟨h, hN'⟩
      simp [f, hnC, hN']
    calc 2 ^ K.card * ∏ Z ∈ MW, (Z.edgeCount / 2)
        = (∏ Z ∈ K, f Z) * (∏ Z ∈ MW, f Z) * (∏ Z ∈ Nf, f Z) := by rw [hK, hMW, hNf, mul_one]
      _ = ∏ Z ∈ (K ∪ MW) ∪ Nf, f Z := by rw [Finset.prod_union hKMW_N, Finset.prod_union hK_MW]
      _ = ∏ Z ∈ zigZagDecomp N, f Z := by rw [hu]
  rw [hprod, prod_zigZagDecomp_eq_list_map hnd hcov]
  congr 1; refine List.map_congr_left fun t ht ↦ ?_
  have hk := hkind t ht; have hl := hlen t ht
  cases htk : t.kind
  · simp [f, hk.1.mp htk]
  · have hM := hk.2.1.mp htk
    have hnC : ¬ IsCrown N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.1 ⟨h, hM⟩
    have hnN : ¬ IsNFence N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.2.2.1 ⟨hM, h⟩
    simp [f, hnC, hnN, hl]
  · have hNf := hk.2.2.1.mp htk
    have hnC : ¬ IsCrown N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.1 ⟨h, hNf⟩
    simp [f, hnC, hNf]
  · have hW := hk.2.2.2.mp htk
    have hnC : ¬ IsCrown N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.2.1 ⟨h, hW⟩
    have hnN : ¬ IsNFence N (t.toSubdigraph N) := fun h ↦ hN.disjoint_trail_types.2.2.2.2.2 ⟨h, hW⟩
    simp [f, hnC, hnN, hl]

end SupportCounting

/-! ### 5. Linear-Time Reticulation Minimization (Problem 1 & Theorem 15) -/

section ReticulationMinimization
variable {V : Type*} [Fintype V] [DecidableEq V]

private def selectTrailArcs {α : Type*} (kind : TrailKind) : List α → ℕ → List α
  | [], _ => []
  | a :: rest, k =>
    let keep : Bool := match kind with
      | .crown | .nFence => decide (k % 2 = 0)
      | .mFence | .wFence => decide (k = 0 ∨ k % 2 = 1)
    if keep then a :: selectTrailArcs kind rest (k + 1) else selectTrailArcs kind rest (k + 1)

private lemma mem_selectTrailArcs_iff {α : Type*} (kind : TrailKind) (L : List α)
    (hnd : L.Nodup) (k₀ : ℕ) (a : α) :
    a ∈ selectTrailArcs kind L k₀ ↔ ∃ (i : ℕ) (hi : i < L.length), L[i] = a ∧
      match kind with
      | .crown | .nFence => (k₀ + i) % 2 = 0
      | .mFence | .wFence => k₀ + i = 0 ∨ (k₀ + i) % 2 = 1 := by
  induction L generalizing k₀ with
  | nil => simp [selectTrailArcs]
  | cons x t ih =>
    have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
    dsimp [selectTrailArcs]; split_ifs with hkeep
    · rw [List.mem_cons, ih hndt (k₀ + 1)]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨i, hi, heq, hpar⟩)
        · exact ⟨0, by simp, rfl, by cases kind <;> simpa using hkeep⟩
        · exact ⟨i + 1, by simp at hi ⊢; omega, heq, by
            cases kind <;> simp only [add_assoc, Nat.add_comm 1 i] at hpar ⊢ <;> exact hpar⟩
      · rintro ⟨i, hi, heq, hpar⟩; cases i with
        | zero => exact .inl heq.symm
        | succ i =>
          right; exact ⟨i, by simp at hi ⊢; omega, heq, by
            cases kind <;> simp only [add_assoc, Nat.add_comm i 1] at hpar ⊢ <;> exact hpar⟩
    · rw [ih hndt (k₀ + 1)]
      refine ⟨fun ⟨i, hi, heq, hpar⟩ ↦ ⟨i + 1, by simp at hi ⊢; omega, heq, by
          cases kind <;> simp only [add_assoc, Nat.add_comm 1 i] at hpar ⊢ <;> exact hpar⟩,
        fun ⟨i, hi, heq, hpar⟩ ↦ ?_⟩
      cases i with
      | zero => cases kind <;> simp at hpar hkeep <;> omega
      | succ i =>
        exact ⟨i, by simp at hi ⊢; omega, heq, by
          cases kind <;> simp only [add_assoc, Nat.add_comm i 1] at hpar ⊢ <;> exact hpar⟩

/-- Linear-time reticulation minimization algorithm returning `(r*, G*, steps)` where
`G* ∈ minimumSupportNetworks N` achieves base tier `r* = r*(N)`. -/
def reticulationMinimization {N : Digraph V} (S : SparseDigraphAdj N) : ℕ × Digraph V × ℕ :=
  let dec := compZigZagDecomp S
  let res := dec.1.foldl (fun p t ↦
    let sel := selectTrailArcs t.kind t.edgeList 0
    let rInc := if t.kind = .wFence then 1 else 0
    (p.1 + rInc, sel ++ p.2.1, p.2.2 + t.edgeList.length)) (0, [], dec.2)
  (res.1, ofArcSet (res.2.1.toFinset : Set (V × V)), res.2.2)

end ReticulationMinimization

section ReticulationHelpers

private lemma foldl_reticulation_inv {W α : Type*} (L : List (CompZigZagTrail W))
    (sel : CompZigZagTrail W → List α) (r0 : ℕ) (acc : List α) (s0 : ℕ) :
    let res := L.foldl (fun p t ↦
      (p.1 + (if t.kind = .wFence then 1 else 0), sel t ++ p.2.1, p.2.2 + t.edgeList.length))
      (r0, acc, s0)
    res.1 = r0 + (L.filter (fun t ↦ t.kind = .wFence)).length ∧
    (∀ a, a ∈ res.2.1 ↔ a ∈ acc ∨ ∃ t ∈ L, a ∈ sel t) ∧
    res.2.2 = s0 + (L.map (fun t ↦ t.edgeList.length)).sum := by
  induction L generalizing r0 acc s0 with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨h1, h2, h3⟩ := ih (r0 + if t.kind = .wFence then 1 else 0) (sel t ++ acc)
      (s0 + t.edgeList.length)
    refine ⟨?_, fun a ↦ ?_, ?_⟩
    · simp only [List.foldl_cons, List.filter_cons]; rw [h1]
      by_cases hw : t.kind = .wFence
      · simp only [hw, ↓reduceIte, decide_true, List.length_cons]; omega
      · simp only [hw, ↓reduceIte, decide_false, Bool.false_eq_true, add_zero]
    · simp only [List.foldl_cons] at h2 ⊢; rw [h2 a, List.mem_append, List.exists_mem_cons_iff]
      tauto
    · simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [h3]; omega

/-- Every arc in `t.edgeList` belongs to `N.arcSet` whenever `(t.toSubdigraph N).edgeCount =
t.edgeList.length`. -/
theorem CompZigZagTrail.mem_arcSet_of_mem_edgeList {W : Type*} [Fintype W] {N : Digraph W}
    {t : CompZigZagTrail W} (hlen : (t.toSubdigraph N).edgeCount = t.edgeList.length) {e : W × W}
    (he : e ∈ t.edgeList) : e ∈ N.arcSet := by
  classical
  have hsub : (t.toSubdigraph N).edgeFinset ⊆ t.edgeList.toFinset := fun x hx ↦ by
    have hx' : x ∈ (t.toSubdigraph N).edgeSet :=
      (t.toSubdigraph N).mem_edgeSet_iff.mpr ((t.toSubdigraph N).mem_edgeFinset_iff.mp hx)
    rw [CompZigZagTrail.toSubdigraph_def, edgeSet_edgeInduce] at hx'
    exact List.mem_toFinset.mpr hx'.2
  have hcard : t.edgeList.toFinset.card ≤ (t.toSubdigraph N).edgeFinset.card := by
    rw [List.toFinset_card_of_nodup t.nodup, ← Subdigraph.edgeCount_def, hlen]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : e ∈ (t.toSubdigraph N).edgeFinset := heq ▸ List.mem_toFinset.mpr he
  exact (t.toSubdigraph N).edgeSet_subset_arcSet
    ((t.toSubdigraph N).mem_edgeSet_iff.mpr ((t.toSubdigraph N).mem_edgeFinset_iff.mp hmem))

/-- Canonical equivalence `Fin (t.toSubdigraph N).edgeCount ≃ (t.toSubdigraph N).edgeSet` induced
by `t.edgeList`. -/
noncomputable def CompZigZagTrail.edgeEquiv {W : Type*} [Fintype W] {N : Digraph W}
    (t : CompZigZagTrail W) (hlen : (t.toSubdigraph N).edgeCount = t.edgeList.length) :
    Fin (t.toSubdigraph N).edgeCount ≃ (t.toSubdigraph N).edgeSet :=
  Equiv.ofBijective
    (fun i ↦ ⟨t.edgeList[i.1]'(hlen ▸ i.2),
      (CompZigZagTrail.mem_edgeSet_toSubdigraph (fun _ hx ↦
        t.mem_arcSet_of_mem_edgeList hlen hx)).mpr (List.getElem_mem _)⟩)
    ⟨fun i j h ↦ by
      have hv : t.edgeList[i.1]'(hlen ▸ i.2) = t.edgeList[j.1]'(hlen ▸ j.2) :=
        congrArg Subtype.val h
      have hfin : (⟨i.1, hlen ▸ i.2⟩ : Fin t.edgeList.length) = ⟨j.1, hlen ▸ j.2⟩ :=
        (List.nodup_iff_injective_getElem.mp t.nodup) hv
      exact Fin.ext (congrArg (Fin.val (n := t.edgeList.length)) hfin),
    fun ⟨x, hx⟩ ↦ by
      have hxL : x ∈ t.edgeList := (CompZigZagTrail.mem_edgeSet_toSubdigraph (fun _ hy ↦
        t.mem_arcSet_of_mem_edgeList hlen hy)).mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxL
      exact ⟨⟨i, hlen.symm ▸ hi⟩, rfl⟩⟩

@[simp] theorem CompZigZagTrail.edgeEquiv_apply {W : Type*} [Fintype W] {N : Digraph W}
    (t : CompZigZagTrail W) (hlen : (t.toSubdigraph N).edgeCount = t.edgeList.length)
    (i : Fin (t.toSubdigraph N).edgeCount) :
    (t.edgeEquiv hlen i).1 = t.edgeList[i.1]'(hlen ▸ i.2) := by
  unfold CompZigZagTrail.edgeEquiv; rfl

end ReticulationHelpers

section ReticulationMinimizationSpec
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `reticulationMinimization S` runs in linear time (`N.arcCount ≤ steps ≤ 16 * N.arcCount`) and
produces `r* = baseTier N` equal to the number of `W`-fences together with a minimum support network
`G* ∈ minimumSupportNetworks N` satisfying `r(G*) = r*`, and when `N` is tree-based, `r* = 0` and
`G* ∈ supportTrees N`. -/
theorem reticulationMinimization_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) [dW : DecidablePred (IsWFence N)] :
    let (rStar, G, steps) := reticulationMinimization S
    G ∈ minimumSupportNetworks N ∧
    reticulationCount G = rStar ∧
    rStar = baseTier N ∧
    rStar = ((zigZagDecomp N).filter (IsWFence N)).card ∧
    (IsTreeBased N → rStar = 0 ∧ G ∈ supportTrees N) ∧
    N.arcCount ≤ steps ∧ steps ≤ 16 * N.arcCount := by
  classical
  obtain ⟨ht_mem, hnd, hcov, hlen, hkind, hadj, hs_lo, hs_hi⟩ := compZigZagDecomp_spec S hN
  set dec := compZigZagDecomp S
  have hsum := sum_edgeList_length_eq hnd hcov hlen hN
  have hfl := foldl_reticulation_inv dec.1 (fun t ↦ selectTrailArcs t.kind t.edgeList 0) 0 [] dec.2
  dsimp only [reticulationMinimization]
  set res := dec.1.foldl _ (0, [], dec.2)
  set Sfin : Finset (V × V) := res.2.1.toFinset
  have hsub_all : ∀ t ∈ dec.1, ∀ x ∈ t.edgeList, x ∈ N.arcSet := fun t ht _ hx ↦
    t.mem_arcSet_of_mem_edgeList (hlen t ht) hx
  have hS_sub : (Sfin : Set (V × V)) ⊆ N.arcSet := fun e he ↦ by
    rw [Finset.mem_coe, List.mem_toFinset] at he
    obtain ⟨t, ht, hsel⟩ := ((hfl.2.1 e).mp he).resolve_left (by simp)
    rw [mem_selectTrailArcs_iff t.kind t.edgeList t.nodup 0 e] at hsel
    obtain ⟨i, hi, rfl, -⟩ := hsel
    exact hsub_all t ht _ (List.getElem_mem hi)
  have hC_adm : IsCAdmissible N (Sfin : Set (V × V)) := by
    rw [hN.isCAdmissible_iff_forall_zigZagDecomp hS_sub]
    intro Z hZ
    obtain ⟨t, ht, rfl⟩ := (hcov Z).mp hZ
    set Zt := t.toSubdigraph N
    have hsub_t : ∀ x ∈ t.edgeList, x ∈ N.arcSet := hsub_all t ht
    have hinter : (Sfin : Set (V × V)) ∩ Zt.edgeSet =
        {e | e ∈ selectTrailArcs t.kind t.edgeList 0} := by
      ext e; simp only [Set.mem_inter_iff, Sfin, Finset.mem_coe, List.mem_toFinset,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨heS, heZ⟩
        obtain ⟨t', ht', hsel'⟩ := ((hfl.2.1 e).mp heS).resolve_left (by simp)
        have he_t' : e ∈ t'.edgeList := by
          rw [mem_selectTrailArcs_iff t'.kind t'.edgeList t'.nodup 0 e] at hsel'
          obtain ⟨i, hi, rfl, -⟩ := hsel'; exact List.getElem_mem hi
        have heZ' : e ∈ (t'.toSubdigraph N).edgeSet :=
          (CompZigZagTrail.mem_edgeSet_toSubdigraph (hsub_all t' ht')).mpr he_t'
        have hZeq : t'.toSubdigraph N = t.toSubdigraph N :=
          (hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet
            (Zt.edgeSet_subset_arcSet heZ)).unique ⟨ht_mem t' ht', heZ'⟩ ⟨ht_mem t ht, heZ⟩
        have hteq : t' = t := by
          exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).mp hnd t' ht' t ht hZeq
        exact hteq ▸ hsel'
      · intro hsel
        have he_t : e ∈ t.edgeList := by
          rw [mem_selectTrailArcs_iff t.kind t.edgeList t.nodup 0 e] at hsel
          obtain ⟨i, hi, rfl, -⟩ := hsel; exact List.getElem_mem hi
        exact ⟨(hfl.2.1 e).mpr (.inr ⟨t, ht, hsel⟩),
          (CompZigZagTrail.mem_edgeSet_toSubdigraph hsub_t).mpr he_t⟩
    rw [hinter]
    let eZ : Fin Zt.edgeCount ≃ Zt.edgeSet := t.edgeEquiv (hlen t ht)
    let b : Fin Zt.edgeCount → Bool := fun i ↦
      match t.kind with
      | .crown | .nFence => decide (i.1 % 2 = 0)
      | .mFence | .wFence => decide (i.1 = 0 ∨ i.1 % 2 = 1)
    have hset_eq : ((bitSeqEquivEdgeSubset eZ b).1 : Set (V × V)) =
        {e | e ∈ selectTrailArcs t.kind t.edgeList 0} := by
      ext e; simp only [Set.mem_ofPred_eq, mem_selectTrailArcs_iff t.kind t.edgeList t.nodup 0 e,
        zero_add]
      constructor
      · intro he
        have heZ : e ∈ Zt.edgeSet := (bitSeqEquivEdgeSubset eZ b).2 he
        obtain ⟨i, hi⟩ := eZ.surjective ⟨e, heZ⟩
        have hei : e = (eZ i).1 := (congrArg Subtype.val hi).symm
        rw [hei, mem_coe_bitSeqEquivEdgeSubset_iff] at he
        refine ⟨i.1, (hlen t ht) ▸ i.2, hei.symm, ?_⟩
        cases hk : t.kind <;> simp only [b, hk, decide_eq_true_eq] at he ⊢ <;> exact he
      · rintro ⟨i, hi, rfl, hpar⟩
        have hi' : i < Zt.edgeCount := (hlen t ht).symm ▸ hi
        change (eZ ⟨i, hi'⟩).1 ∈ ((bitSeqEquivEdgeSubset eZ b).1 : Set (V × V))
        rw [mem_coe_bitSeqEquivEdgeSubset_iff]
        cases hk : t.kind <;> simp only [b, hk, decide_eq_true_eq] at hpar ⊢ <;> exact hpar
    rw [← hset_eq, IsRootedBinaryPhylogeneticNetwork.isCAdmissibleOn_iff_bitSeq eZ b]
    have hchain_lin : ∀ i : ℕ, (hi : i + 1 < Zt.edgeCount) →
        AreZigZagAdj (eZ ⟨i, Nat.lt_of_succ_lt hi⟩).1 (eZ ⟨i + 1, hi⟩).1 := fun i hi ↦
      (hadj t ht).1 i ((hlen t ht) ▸ hi)
    cases hk : t.kind
    · have hC : IsCrown N Zt := (hkind t ht).1.mp hk
      have hchain_c : ∀ i : Fin Zt.edgeCount,
          AreZigZagAdj (eZ i).1
            (eZ ⟨(i.1 + 1) % Zt.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩).1 := fun i ↦ by
        by_cases hil : i.1 + 1 < Zt.edgeCount
        · simpa [Nat.mod_eq_of_lt hil] using hchain_lin i.1 hil
        · have heq : i.1 = Zt.edgeCount - 1 := by omega
          have hmod : (i.1 + 1) % Zt.edgeCount = 0 := by
            rw [show i.1 + 1 = Zt.edgeCount by omega, Nat.mod_self]
          have hclose := (hadj t ht).2 hk
          dsimp only [eZ]
          rw [CompZigZagTrail.edgeEquiv_apply, CompZigZagTrail.edgeEquiv_apply]
          have h1 : t.edgeList[i.1]'(hlen t ht ▸ i.2) =
              t.edgeList[t.edgeList.length - 1]'(by have := t.nonempty; omega) := by
            congr 1; rw [heq, hlen t ht]
          have h2 : t.edgeList[(i.1 + 1) % Zt.edgeCount]'(hlen t ht ▸ Nat.mod_lt _ (Fin.pos i)) =
              t.edgeList[0]'t.nonempty := by congr 1
          rw [h1, h2]; exact hclose
      have hAA_iff : ∀ b',
          IsAAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
          CrownASeq Zt.edgeCount b' := fun b' ↦ by
        rw [hN.isAAdmissibleOn_crown_iff_bitSeq hC eZ hchain_c b', crownASeq_def]
      have hb_cseq : CrownCSeq Zt.edgeCount b := by
        rw [crownCSeq_iff_of_even hC.2.1 hC.2.2.1, crownTreeSeq_iff]
        left; funext i; simp [b, hk, Nat.even_iff]
      simp_rw [hAA_iff, ← bitWeight_def]; rw [← crownCSeq_def]; exact hb_cseq
    · have hM : IsMFence N Zt := (hkind t ht).2.1.mp hk
      have hF : IsFence N Zt := hM.1
      have hAA_iff : ∀ b',
          IsAAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
          FenceASeq Zt.edgeCount b' := fun b' ↦ by
        rw [hN.isAAdmissibleOn_fence_iff_bitSeq hF eZ hchain_lin b', fenceASeq_def]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ ⟨h1, h2⟩, h3⟩,
          fun ⟨h12, h3⟩ ↦ ⟨(h12 hF.one_le_edgeCount).1, (h12 hF.one_le_edgeCount).2, h3⟩⟩
      have hb_cseq : FenceCSeq Zt.edgeCount b := by
        rw [fenceCSeq_iff_of_even hM.2.1 hM.2.2.1, mFenceTreeSeq_iff hM.2.1 hM.2.2.1]
        obtain ⟨r, hr⟩ := hM.2.1
        refine ⟨0, Nat.zero_le _, by simp [b, hk], by simp [b, hk]; omega,
          fun _ hk0 ↦ by omega, fun k _ hk' ↦ ?_⟩
        simp [b, hk]
      simp_rw [hAA_iff, ← bitWeight_def]; rw [← fenceCSeq_def]; exact hb_cseq
    · have hNf : IsNFence N Zt := (hkind t ht).2.2.1.mp hk
      have hF : IsFence N Zt := hNf.1
      have hAA_iff : ∀ b',
          IsAAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
          FenceASeq Zt.edgeCount b' := fun b' ↦ by
        rw [hN.isAAdmissibleOn_fence_iff_bitSeq hF eZ hchain_lin b', fenceASeq_def]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ ⟨h1, h2⟩, h3⟩,
          fun ⟨h12, h3⟩ ↦ ⟨(h12 hF.one_le_edgeCount).1, (h12 hF.one_le_edgeCount).2, h3⟩⟩
      have hb_cseq : FenceCSeq Zt.edgeCount b := by
        rw [fenceCSeq_iff_of_odd hNf.2.1, nFenceTreeSeq_def]
        intro i; simp [b, hk, Nat.even_iff]
      simp_rw [hAA_iff, ← bitWeight_def]; rw [← fenceCSeq_def]; exact hb_cseq
    · have hW : IsWFence N Zt := (hkind t ht).2.2.2.mp hk
      have hF : IsFence N Zt := hW.1
      have hAA_iff : ∀ b',
          IsAAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
          FenceASeq Zt.edgeCount b' := fun b' ↦ by
        rw [hN.isAAdmissibleOn_fence_iff_bitSeq hF eZ hchain_lin b', fenceASeq_def]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ ⟨h1, h2⟩, h3⟩,
          fun ⟨h12, h3⟩ ↦ ⟨(h12 hF.one_le_edgeCount).1, (h12 hF.one_le_edgeCount).2, h3⟩⟩
      have hb_cseq : FenceCSeq Zt.edgeCount b := by
        rw [fenceCSeq_iff_of_even hW.2.1 hW.2.2.1, mFenceTreeSeq_iff hW.2.1 hW.2.2.1]
        obtain ⟨r, hr⟩ := hW.2.1
        refine ⟨0, Nat.zero_le _, by simp [b, hk], by simp [b, hk]; omega,
          fun _ hk0 ↦ by omega, fun k _ hk' ↦ ?_⟩
        simp [b, hk]
      simp_rw [hAA_iff, ← bitWeight_def]; rw [← fenceCSeq_def]; exact hb_cseq
  have hG_min : ofArcSet (Sfin : Set (V × V)) ∈ minimumSupportNetworks N := by
    have h := (hN.isMinimumSupportNetwork_edgeInduce_iff hS_sub).mpr hC_adm
    rw [spanningCoe_edgeInduce_of_subset hS_sub] at h; exact h.2
  have hr_eq_w : res.1 = ((zigZagDecomp N).filter (IsWFence N)).card := by
    rw [hfl.1, zero_add]
    have hnd_f : ((dec.1.filter (fun t ↦ decide (t.kind = .wFence))).map
        (CompZigZagTrail.toSubdigraph N)).Nodup :=
      hnd.sublist ((List.filter_sublist).map _)
    have hset : ((dec.1.filter (fun t ↦ decide (t.kind = .wFence))).map
        (CompZigZagTrail.toSubdigraph N)).toFinset = (zigZagDecomp N).filter (IsWFence N) := by
      ext Z; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Finset.mem_filter]
      constructor
      · rintro ⟨t, ⟨ht, htw⟩, rfl⟩
        exact ⟨ht_mem t ht, (hkind t ht).2.2.2.mp htw⟩
      · rintro ⟨hZ, hZW⟩
        obtain ⟨t, ht, rfl⟩ := (hcov Z).mp hZ
        exact ⟨t, ⟨ht, (hkind t ht).2.2.2.mpr hZW⟩, rfl⟩
    rw [← hset, List.toFinset_card_of_nodup hnd_f, List.length_map]
  have hret_eq : reticulationCount (ofArcSet (Sfin : Set (V × V))) = res.1 := by
    rw [hr_eq_w, hN.reticulationCount_eq_card_wFences_of_mem_minimumSupportNetworks hG_min]
  have hbase_eq : res.1 = baseTier N := by
    rw [hr_eq_w, hN.baseTier_eq_card_wFences]
  refine ⟨hG_min, hret_eq, hbase_eq, hr_eq_w, fun hTB ↦ ?_, by omega, by omega⟩
  have hr0 : res.1 = 0 := by
    rw [hr_eq_w, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hN.isTreeBased_iff_forall_zigZagDecomp_not_isWFence.mp hTB
  exact ⟨hr0, hN.minimumSupportNetworks_eq_supportTrees hTB ▸ hG_min⟩

end ReticulationMinimizationSpec

end Papers.arxiv_2505_11947
