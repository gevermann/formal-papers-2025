module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.Persistence0D

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Push

/-!
# Adjacent Transposition Foundation for 0-Dimensional Elder-Rule Persistence

This module develops the prefix-graph isomorphism and birth-index comparison machinery for two
`Nodup` vertex orderings `ord₁, ord₂` that differ by swapping adjacent positions `k` and `k + 1`
(`u = ord₁[k]`, `v = ord₁[k + 1]`), and proves Cases A & B (`S_u = ∅ ∧ S_v = ∅`). Cases C, D,
and E are proved in `TranspositionCases.lean`.

## Main definitions

* `AdjacentSwap`: predicate that `ord₁, ord₂ : List V` are `Nodup` and differ by swapping
  adjacent entries `k` and `k + 1`.
* `adjV`: components of `prefixGraph G ord₁ k` adjacent in `G` to `v = ord₁[k + 1]`.
* `prefixIsoLe`, `prefixIsoGe`: identity graph isomorphisms on prefixes of length `≤ k` and
  `≥ k + 2`.

## Main results

* `birth_unique_dgm0AllVertexPairs`: every vertex is the birth vertex of at most one pair.
* `elderStepPairs_eq_of_lt`, `elderStepPairs_ge_eq_of_not_both_empty`: invariance of steps
  `m < k`, and of steps `m ≥ k + 2` whenever `S_u.Nonempty ∨ S_v.Nonempty`.
* `elderStepPairs_k_k1_empty_of_AB`, `transposition_step_AB`: complete classification of
  Cases A and B (`S_u = ∅ ∧ S_v = ∅`).
-/

namespace Papers.arxiv_2505_04048

public section

/-! ## Adjacent Swaps and Prefix Graph Isomorphisms -/

/-- Two `Nodup` vertex orderings `ord₁, ord₂` differ by swapping adjacent entries `k` and
`k + 1`. -/
structure AdjacentSwap {V : Type*} (ord₁ ord₂ : List V) (k : ℕ) : Prop where
  /-- `ord₁` has no duplicates. -/
  nodup₁ : ord₁.Nodup
  /-- `ord₂` has no duplicates. -/
  nodup₂ : ord₂.Nodup
  /-- Equal lengths. -/
  len_eq : ord₁.length = ord₂.length
  /-- Index `k + 1` is in bounds. -/
  hk : k + 1 < ord₁.length
  /-- Position `k` of `ord₂` holds `ord₁[k + 1]`. -/
  swap_k : ord₂[k]'(by omega) = ord₁[k + 1]'(by omega)
  /-- Position `k + 1` of `ord₂` holds `ord₁[k]`. -/
  swap_k1 : ord₂[k + 1]'(by omega) = ord₁[k]'(by omega)
  /-- All other entries coincide. -/
  eq_other : ∀ (j : ℕ) (hj₁ : j < ord₁.length), j ≠ k → j ≠ k + 1 →
    ord₂[j]'(by omega) = ord₁[j]'hj₁

/-- The vertex `u = ord₁[k] = ord₂[k + 1]`. -/
def AdjacentSwap.u {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : V :=
  ord₁[k]'(by have := h.hk; omega)

theorem AdjacentSwap.u_eq {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : h.u = ord₁[k]'(by have := h.hk; omega) := by
  rfl

/-- The vertex `v = ord₁[k + 1] = ord₂[k]`. -/
def AdjacentSwap.v {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : V :=
  ord₁[k + 1]'h.hk

theorem AdjacentSwap.v_eq {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : h.v = ord₁[k + 1]'h.hk := by
  rfl

theorem AdjacentSwap.u_ne_v {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : h.u ≠ h.v := by
  intro heq
  let i₁ : Fin ord₁.length := ⟨k, by have := h.hk; omega⟩
  let i₂ : Fin ord₁.length := ⟨k + 1, h.hk⟩
  have h12 : ord₁[i₁] = ord₁[i₂] := heq
  have : k = k + 1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12)
  omega

/-- Symmetry of `AdjacentSwap`. -/
theorem AdjacentSwap.symm {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : AdjacentSwap ord₂ ord₁ k where
  nodup₁ := h.nodup₂
  nodup₂ := h.nodup₁
  len_eq := h.len_eq.symm
  hk := by have := h.len_eq; have := h.hk; omega
  swap_k := h.swap_k1.symm
  swap_k1 := h.swap_k.symm
  eq_other j hj hne1 hne2 :=
    (h.eq_other j (by have := h.len_eq; omega) hne1 hne2).symm

theorem AdjacentSwap.symm_u {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : h.symm.u = h.v :=
  h.swap_k

theorem AdjacentSwap.symm_v {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : h.symm.v = h.u :=
  h.swap_k1

theorem AdjacentSwap.mem_iff {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) (x : V) : x ∈ ord₁ ↔ x ∈ ord₂ := by
  have h1 : ∀ {a b : List V} (hs : AdjacentSwap a b k), x ∈ a → x ∈ b := by
    intro a b hs hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h1 : i = k
    · subst h1
      have : b[i + 1]'(by have := hs.len_eq; have := hs.hk; omega) = a[i]'hi := hs.swap_k1
      rw [← this]; exact List.getElem_mem _
    · by_cases h2 : i = k + 1
      · subst h2
        have : b[k]'(by have := hs.len_eq; have := hs.hk; omega) = a[k + 1]'hi := hs.swap_k
        rw [← this]; exact List.getElem_mem _
      · have : b[i]'(by have := hs.len_eq; omega) = a[i]'hi := hs.eq_other i hi h1 h2
        rw [← this]; exact List.getElem_mem _
  exact ⟨h1 h, h1 h.symm⟩

/-- Components of `prefixGraph G ord₁ k` adjacent in `G` to `v = ord₁[k + 1]`. -/
def adjV {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) : Set (prefixGraph G ord₁ k).ConnectedComponent :=
  {c | ∃ x : {x : V // x ∈ prefixVerts ord₁ k},
    (prefixGraph G ord₁ k).connectedComponentMk x = c ∧ G.Adj x.1 h.v}

theorem mem_adjV_iff {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) (c : (prefixGraph G ord₁ k).ConnectedComponent) :
    c ∈ adjV G h ↔ ∃ x : {x : V // x ∈ prefixVerts ord₁ k},
      (prefixGraph G ord₁ k).connectedComponentMk x = c ∧ G.Adj x.1 h.v := by
  rfl

/-- Prefix sets coincide for `m ≤ k`. -/
theorem prefixVerts_eq_of_le {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k) :
    prefixVerts ord₁ m = prefixVerts ord₂ m := by
  ext x
  simp only [mem_prefixVerts_iff]
  constructor
  · rintro ⟨j, hjm, rfl⟩
    refine ⟨⟨j.1, by have := h.len_eq; omega⟩, hjm, ?_⟩
    exact h.eq_other j.1 j.2 (by omega) (by omega)
  · rintro ⟨j, hjm, rfl⟩
    refine ⟨⟨j.1, by have := h.len_eq; omega⟩, hjm, ?_⟩
    exact (h.eq_other j.1 (by have := h.len_eq; omega) (by omega) (by omega)).symm

/-- Prefix sets coincide for `m ≥ k + 2`. -/
theorem prefixVerts_eq_of_ge {V : Type*} {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m) :
    prefixVerts ord₁ m = prefixVerts ord₂ m := by
  have h1 : ∀ {a b : List V} (hs : AdjacentSwap a b k) {x : V},
      x ∈ prefixVerts a m → x ∈ prefixVerts b m := by
    intro a b hs x hx
    obtain ⟨j, hjm, rfl⟩ := (mem_prefixVerts_iff a m x).mp hx
    rw [mem_prefixVerts_iff]
    by_cases h1 : j.1 = k
    · refine ⟨⟨k + 1, by have := hs.len_eq; have := hs.hk; omega⟩, (show k + 1 < m by omega), ?_⟩
      change b[k + 1]'(by have := hs.len_eq; have := hs.hk; omega) = a[j.1]'j.2
      rw [hs.swap_k1]; simp only [h1]
    · by_cases h2 : j.1 = k + 1
      · refine ⟨⟨k, by have := hs.len_eq; have := hs.hk; omega⟩, (show k < m by omega), ?_⟩
        change b[k]'(by have := hs.len_eq; have := hs.hk; omega) = a[j.1]'j.2
        rw [hs.swap_k]; simp only [h2]
      · refine ⟨⟨j.1, by have := hs.len_eq; omega⟩, hjm, ?_⟩
        exact hs.eq_other j.1 j.2 h1 h2
  ext x
  exact ⟨h1 h, h1 h.symm⟩

/-- Identity graph isomorphism `prefixGraph G ord₁ m ≃g prefixGraph G ord₂ m` for `m ≤ k`. -/
def prefixIsoLe {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k) :
    prefixGraph G ord₁ m ≃g prefixGraph G ord₂ m where
  toFun x := ⟨x.1, (prefixVerts_eq_of_le h hm) ▸ x.2⟩
  invFun x := ⟨x.1, (prefixVerts_eq_of_le h hm).symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro x y; simp [prefixGraph_adj_iff]

theorem prefixIsoLe_apply_val {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k) (x : { x // x ∈ prefixVerts ord₁ m }) :
    ((prefixIsoLe G h hm x) : V) = x.1 := by rfl

theorem prefixIsoLe_symm_apply_val {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k) (x : { x // x ∈ prefixVerts ord₂ m }) :
    ((prefixIsoLe G h hm).symm x : V) = x.1 := by rfl

/-- Identity graph isomorphism `prefixGraph G ord₁ m ≃g prefixGraph G ord₂ m` for `m ≥ k + 2`. -/
def prefixIsoGe {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m) :
    prefixGraph G ord₁ m ≃g prefixGraph G ord₂ m where
  toFun x := ⟨x.1, (prefixVerts_eq_of_ge h hm) ▸ x.2⟩
  invFun x := ⟨x.1, (prefixVerts_eq_of_ge h hm).symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by intro x y; simp [prefixGraph_adj_iff]

theorem prefixIsoGe_apply_val {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (x : { x // x ∈ prefixVerts ord₁ m }) :
    ((prefixIsoGe G h hm x) : V) = x.1 := by rfl

theorem prefixIsoGe_symm_apply_val {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (x : { x // x ∈ prefixVerts ord₂ m }) :
    ((prefixIsoGe G h hm).symm x : V) = x.1 := by rfl

theorem map_prefixIsoLe_symm_apply {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map (prefixIsoLe G h hm).symm.toHom
      (SimpleGraph.ConnectedComponent.map (prefixIsoLe G h hm).toHom c) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ x => rfl

theorem map_prefixIsoLe_apply_symm {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k)
    (c : (prefixGraph G ord₂ m).ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map (prefixIsoLe G h hm).toHom
      (SimpleGraph.ConnectedComponent.map (prefixIsoLe G h hm).symm.toHom c) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ x => rfl

theorem map_prefixIsoLe_injective {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k) :
    Function.Injective (SimpleGraph.ConnectedComponent.map (prefixIsoLe G h hm).toHom) := by
  intro c₁ c₂ heq
  have := congrArg (SimpleGraph.ConnectedComponent.map (prefixIsoLe G h hm).symm.toHom) heq
  rwa [map_prefixIsoLe_symm_apply, map_prefixIsoLe_symm_apply] at this

theorem map_prefixIsoGe_symm_apply {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).symm.toHom
      (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ x => rfl

theorem map_prefixIsoGe_apply_symm {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (c : (prefixGraph G ord₂ m).ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom
      (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).symm.toHom c) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with | _ x => rfl

/-- Helper: transport a birth-index upper bound across an identity-on-`V` graph isomorphism. -/
private theorem compBirthIdx_le_of_val_iso {V : Type*} {G : SimpleGraph V} {ord₁ ord₂ : List V}
    {m : ℕ} (e : prefixGraph G ord₁ m ≃g prefixGraph G ord₂ m)
    (he : ∀ x, (e x).1 = x.1)
    {c : (prefixGraph G ord₁ m).ConnectedComponent} {j₁ j₂ : ℕ}
    (hj₁ : j₁ < ord₁.length) (hj₁m : j₁ < m) (hj₂ : j₂ < ord₂.length) (hj₂m : j₂ < m)
    (hveq : ord₂[j₂]'hj₂ = ord₁[j₁]'hj₁)
    (hc : (prefixGraph G ord₁ m).connectedComponentMk
      ⟨ord₁[j₁]'hj₁, (mem_prefixVerts_iff ord₁ m _).mpr ⟨⟨j₁, hj₁⟩, hj₁m, rfl⟩⟩ = c) :
    compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) ≤ j₂ := by
  refine compBirthIdx_le (j := ⟨j₂, hj₂⟩) hj₂m ?_
  rw [← hc]
  change (prefixGraph G ord₂ m).connectedComponentMk _ =
    (prefixGraph G ord₂ m).connectedComponentMk (e _)
  congr 1; apply Subtype.ext
  rw [he]; exact hveq

private theorem compBirthIdx_map_le_of_eq_other {V : Type*} {G : SimpleGraph V}
    {ord₁ ord₂ : List V} {k m : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (e : prefixGraph G ord₁ m ≃g prefixGraph G ord₂ m)
    (he : ∀ x, (e x).1 = x.1) (c : (prefixGraph G ord₁ m).ConnectedComponent)
    (hne1 : compBirthIdx c ≠ k) (hne2 : compBirthIdx c ≠ k + 1) :
    compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) ≤ compBirthIdx c := by
  obtain ⟨hj, hjm, hc⟩ := compBirthIdx_spec c
  exact compBirthIdx_le_of_val_iso e he hj hjm (by have := h.len_eq; omega) hjm
    (h.eq_other (compBirthIdx c) hj hne1 hne2) hc

/-- `prefixIsoLe` preserves `compBirthIdx` and `compBirthVert`. -/
theorem compBirthIdx_prefixIsoLe {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) :
    compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixIsoLe G h hm).toHom c) =
      compBirthIdx c := by
  let e := prefixIsoLe G h hm
  let c' := SimpleGraph.ConnectedComponent.map e.toHom c
  obtain ⟨_, hjm, _⟩ := compBirthIdx_spec c
  obtain ⟨_, hjm', _⟩ := compBirthIdx_spec c'
  have hle1 : compBirthIdx c' ≤ compBirthIdx c :=
    compBirthIdx_map_le_of_eq_other h e (fun _ => rfl) c (by omega) (by omega)
  have hle2 : compBirthIdx c ≤ compBirthIdx c' := by
    rw [← map_prefixIsoLe_symm_apply G h hm c]
    exact compBirthIdx_map_le_of_eq_other h.symm e.symm (fun _ => rfl) c' (by omega) (by omega)
  exact le_antisymm hle1 hle2

theorem compBirthVert_prefixIsoLe {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m ≤ k)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) :
    compBirthVert (SimpleGraph.ConnectedComponent.map (prefixIsoLe G h hm).toHom c) =
      compBirthVert c := by
  rw [compBirthVert_eq, compBirthVert_eq]
  have hi := compBirthIdx_prefixIsoLe G h hm c
  obtain ⟨hj, hjm, _⟩ := compBirthIdx_spec c
  have hget : ord₂[compBirthIdx c]'(by have := h.len_eq; omega) = ord₁[compBirthIdx c]'hj :=
    h.eq_other (compBirthIdx c) hj (by omega) (by omega)
  simp only [hi, hget]

/-- For every step `m < k`, `elderStepPairs` is unchanged by an adjacent swap at `(k, k + 1)`. -/
theorem elderStepPairs_eq_of_lt {V : Type*} [Finite V] (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : m < k) (p : V × V) :
    p ∈ elderStepPairs G ord₂ ⟨m, by have := h.len_eq; have := h.hk; omega⟩ ↔
      p ∈ elderStepPairs G ord₁ ⟨m, by have := h.hk; omega⟩ := by
  let e := prefixIsoLe G h (le_of_lt hm)
  have hm_eq : ord₂[m]'(by have := h.len_eq; have := h.hk; omega) =
      ord₁[m]'(by have := h.hk; omega) :=
    h.eq_other m (by have := h.hk; omega) (by omega) (by omega)
  have hadj_iff : ∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
      SimpleGraph.ConnectedComponent.map e.toHom c ∈
        adjPrevComps G ord₂ ⟨m, by have := h.len_eq; have := h.hk; omega⟩ ↔
      c ∈ adjPrevComps G ord₁ ⟨m, by have := h.hk; omega⟩ := by
    intro c
    rw [mem_adjPrevComps_iff, mem_adjPrevComps_iff]
    constructor
    · rintro ⟨x, hx, hadj⟩
      refine ⟨e.symm x, ?_, by simpa [e, prefixIsoLe, hm_eq] using hadj⟩
      rw [← map_prefixIsoLe_symm_apply G h (le_of_lt hm) c, ← hx]; rfl
    · rintro ⟨x, hx, hadj⟩
      exact ⟨e x, by rw [← hx]; rfl, by simpa [e, prefixIsoLe, hm_eq] using hadj⟩
  rw [mem_elderStepPairs_iff, mem_elderStepPairs_iff]
  constructor
  · rintro ⟨c', hc', ⟨c₁', hc₁', hlt'⟩, rfl⟩
    let c := SimpleGraph.ConnectedComponent.map e.symm.toHom c'
    let c₁ := SimpleGraph.ConnectedComponent.map e.symm.toHom c₁'
    have hc_eq := map_prefixIsoLe_apply_symm G h (le_of_lt hm) c'
    have hc₁_eq := map_prefixIsoLe_apply_symm G h (le_of_lt hm) c₁'
    rw [← hc_eq, hadj_iff] at hc'
    rw [← hc₁_eq, hadj_iff] at hc₁'
    rw [← hc_eq, ← hc₁_eq, compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe] at hlt'
    refine ⟨c, hc', ⟨c₁, hc₁', hlt'⟩, ?_⟩
    rw [← hc_eq, compBirthVert_prefixIsoLe]
    exact Prod.ext rfl hm_eq
  · rintro ⟨c, hc, ⟨c₁, hc₁, hlt⟩, rfl⟩
    refine ⟨SimpleGraph.ConnectedComponent.map e.toHom c, (hadj_iff c).mpr hc,
      ⟨SimpleGraph.ConnectedComponent.map e.toHom c₁, (hadj_iff c₁).mpr hc₁, ?_⟩, ?_⟩
    · rw [compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]; exact hlt
    · rw [compBirthVert_prefixIsoLe]; exact Prod.ext rfl hm_eq.symm

/-! ## Birth-Vertex Uniqueness and Index Ordering -/

/-- Every vertex is the birth vertex of at most one pair in `dgm0AllVertexPairs G ord`. -/
theorem birth_unique_dgm0AllVertexPairs {V : Type*} [Finite V] (G : SimpleGraph V) {ord : List V}
    (hnodup : ord.Nodup) {b d₁ d₂ : V}
    (h₁ : (b, d₁) ∈ dgm0AllVertexPairs G ord) (h₂ : (b, d₂) ∈ dgm0AllVertexPairs G ord) :
    d₁ = d₂ := by
  obtain ⟨k₁, hk₁⟩ := (mem_dgm0AllVertexPairs_iff G ord _).mp h₁
  obtain ⟨k₂, hk₂⟩ := (mem_dgm0AllVertexPairs_iff G ord _).mp h₂
  have hnot_lt : ∀ {i₁ i₂ : Fin ord.length} {e₁ e₂ : V},
      i₁.1 < i₂.1 → (b, e₁) ∈ elderStepPairs G ord i₁ →
      (b, e₂) ∈ elderStepPairs G ord i₂ → False := by
    intro i₁ i₂ e₁ e₂ hlt hi₁ hi₂
    obtain ⟨c₁, hc₁, ⟨c₁', hc₁', hbirth_lt⟩, hpeq₁⟩ := (mem_elderStepPairs_iff G ord i₁ _).mp hi₁
    obtain ⟨c₂, _, _, hpeq₂⟩ := (mem_elderStepPairs_iff G ord i₂ _).mp hi₂
    have hb₁ : compBirthVert c₁ = b := (congrArg Prod.fst hpeq₁).symm
    have hb₂ : compBirthVert c₂ = b := (congrArg Prod.fst hpeq₂).symm
    obtain ⟨hj₁, hji₁, hcmk₁⟩ := compBirthIdx_spec c₁
    obtain ⟨hj₂, hji₂, hcmk₂⟩ := compBirthIdx_spec c₂
    obtain ⟨hj', hji', hcmk'⟩ := compBirthIdx_spec c₁'
    obtain ⟨u₁, hu₁c, hu₁adj⟩ := (mem_adjPrevComps_iff G ord i₁ c₁).mp hc₁
    obtain ⟨u', hu'c, hu'adj⟩ := (mem_adjPrevComps_iff G ord i₁ c₁').mp hc₁'
    let incl : prefixGraph G ord i₁.1 →g prefixGraph G ord i₂.1 :=
      { toFun := fun y => ⟨y.1, by
          obtain ⟨j, hj, hjeq⟩ := (mem_prefixVerts_iff ord i₁.1 y.1).mp y.2
          exact (mem_prefixVerts_iff ord i₂.1 y.1).mpr ⟨j, by omega, hjeq⟩⟩
        map_rel' := fun hadj =>
          (prefixGraph_adj_iff G ord i₂.1 _ _).mpr ((prefixGraph_adj_iff G ord i₁.1 _ _).mp hadj) }
    let bi₁ : {x : V // x ∈ prefixVerts ord i₁.1} :=
      ⟨ord[compBirthIdx c₁], (mem_prefixVerts_iff ord i₁.1 _).mpr ⟨⟨_, hj₁⟩, hji₁, rfl⟩⟩
    let bi' : {x : V // x ∈ prefixVerts ord i₁.1} :=
      ⟨ord[compBirthIdx c₁'], (mem_prefixVerts_iff ord i₁.1 _).mpr ⟨⟨_, hj'⟩, hji', rfl⟩⟩
    let vi₁ : {x : V // x ∈ prefixVerts ord i₂.1} :=
      ⟨ord[i₁], (mem_prefixVerts_iff ord i₂.1 _).mpr ⟨i₁, hlt, rfl⟩⟩
    have hr1 : (prefixGraph G ord i₂.1).Reachable (incl bi₁) (incl u₁) :=
      (SimpleGraph.ConnectedComponent.exact (hcmk₁.trans hu₁c.symm)).map incl
    have hr2 : (prefixGraph G ord i₂.1).Adj (incl u₁) vi₁ :=
      (prefixGraph_adj_iff G ord i₂.1 _ _).mpr hu₁adj
    have hr3 : (prefixGraph G ord i₂.1).Adj vi₁ (incl u') :=
      (prefixGraph_adj_iff G ord i₂.1 _ _).mpr hu'adj.symm
    have hr4 : (prefixGraph G ord i₂.1).Reachable (incl u') (incl bi') :=
      (SimpleGraph.ConnectedComponent.exact (hu'c.trans hcmk'.symm)).map incl
    have hreach : (prefixGraph G ord i₂.1).Reachable (incl bi') (incl bi₁) :=
      (hr1.trans (hr2.reachable.trans (hr3.reachable.trans hr4))).symm
    have hidx_eq : compBirthIdx c₁ = compBirthIdx c₂ := by
      let idx₁ : Fin ord.length := ⟨compBirthIdx c₁, hj₁⟩
      let idx₂ : Fin ord.length := ⟨compBirthIdx c₂, hj₂⟩
      have heqv : ord[idx₁] = ord[idx₂] :=
        (compBirthVert_eq c₁).symm.trans (hb₁.trans (hb₂.symm.trans (compBirthVert_eq c₂)))
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) heqv)
    have hbi₁_eq_c2 : (prefixGraph G ord i₂.1).connectedComponentMk (incl bi₁) = c₂ := by
      rw [← hcmk₂]
      congr 1; apply Subtype.ext
      change ord[compBirthIdx c₁]'hj₁ = ord[compBirthIdx c₂]'hj₂
      simp only [hidx_eq]
    have hle : compBirthIdx c₂ ≤ compBirthIdx c₁' := by
      refine compBirthIdx_le (j := ⟨compBirthIdx c₁', hj'⟩)
        (show compBirthIdx c₁' < i₂.1 by omega) ?_
      exact (SimpleGraph.ConnectedComponent.sound hreach).trans hbi₁_eq_c2
    omega
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · exact absurd (hnot_lt hlt hk₁ hk₂) id
  · obtain ⟨_, _, _, hpeq₁⟩ := (mem_elderStepPairs_iff G ord k₁ _).mp hk₁
    obtain ⟨_, _, _, hpeq₂⟩ := (mem_elderStepPairs_iff G ord k₂ _).mp hk₂
    have h1 : d₁ = ord[k₁] := congrArg Prod.snd hpeq₁
    have h2 : d₂ = ord[k₂] := congrArg Prod.snd hpeq₂
    rw [h1, h2]
    exact congrArg (fun i : Fin ord.length => ord[i]) (Fin.ext heq)
  · exact absurd (hnot_lt hgt hk₂ hk₁) id

/-- Every pair `(b, d) ∈ dgm0AllVertexPairs G ord` has birth index strictly less than death
index. -/
theorem dgm0AllVertexPairs_idx_lt {V : Type*} [Finite V] (G : SimpleGraph V) (ord : List V)
    {b d : V} (hp : (b, d) ∈ dgm0AllVertexPairs G ord) :
    ∃ i j : Fin ord.length, i.1 < j.1 ∧ ord[i] = b ∧ ord[j] = d := by
  obtain ⟨k, hk⟩ := (mem_dgm0AllVertexPairs_iff G ord _).mp hp
  obtain ⟨c, _, _, hpeq⟩ := (mem_elderStepPairs_iff G ord k _).mp hk
  obtain ⟨hj, hjk, _⟩ := compBirthIdx_spec c
  exact ⟨⟨compBirthIdx c, hj⟩, k, hjk,
    (compBirthVert_eq c).symm.trans (congrArg Prod.fst hpeq).symm,
    (congrArg Prod.snd hpeq).symm⟩

/-! ## Component Birth Indices at Steps `m ≥ k + 2` -/

theorem compBirth_prefixIsoGe_lt {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) (hlt : compBirthIdx c < k) :
    compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) =
      compBirthIdx c ∧
    compBirthVert (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) =
      compBirthVert c := by
  let e := prefixIsoGe G h hm
  let c' := SimpleGraph.ConnectedComponent.map e.toHom c
  obtain ⟨hj, _, _⟩ := compBirthIdx_spec c
  obtain ⟨hj', _, _⟩ := compBirthIdx_spec c'
  have hle1 : compBirthIdx c' ≤ compBirthIdx c :=
    compBirthIdx_map_le_of_eq_other h e (fun _ => rfl) c (by omega) (by omega)
  have hle2 : compBirthIdx c ≤ compBirthIdx c' := by
    rw [← map_prefixIsoGe_symm_apply G h hm c]
    exact compBirthIdx_map_le_of_eq_other h.symm e.symm (fun _ => rfl) c' (by omega) (by omega)
  have hi : compBirthIdx c' = compBirthIdx c := le_antisymm hle1 hle2
  refine ⟨hi, ?_⟩
  rw [compBirthVert_eq, compBirthVert_eq]
  have heqv := h.eq_other (compBirthIdx c) hj (by omega) (by omega)
  change ord₂[compBirthIdx c']'hj' = ord₁[compBirthIdx c]'hj
  simp only [hi]; exact heqv

theorem compBirth_prefixIsoGe_gt {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) (hgt : k + 1 < compBirthIdx c) :
    compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) =
      compBirthIdx c ∧
    compBirthVert (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) =
      compBirthVert c := by
  let e := prefixIsoGe G h hm
  let c' := SimpleGraph.ConnectedComponent.map e.toHom c
  obtain ⟨hj, _, _⟩ := compBirthIdx_spec c
  obtain ⟨hj', hjm', hc'⟩ := compBirthIdx_spec c'
  have hle1 : compBirthIdx c' ≤ compBirthIdx c :=
    compBirthIdx_map_le_of_eq_other h e (fun _ => rfl) c (by omega) (by omega)
  have hgt' : k + 1 < compBirthIdx c' := by
    by_contra hle; push Not at hle
    have hpull : ∀ (j : ℕ) (hj1 : j < ord₁.length) (hj1m : j < m)
        (heq : ord₁[j]'hj1 = ord₂[compBirthIdx c']'hj'), compBirthIdx c ≤ j := by
      intro j hj1 hj1m heq
      rw [← map_prefixIsoGe_symm_apply G h hm c]
      exact compBirthIdx_le_of_val_iso e.symm (fun _ => rfl) hj' hjm' hj1 hj1m heq hc'
    by_cases hck : compBirthIdx c' = k
    · have heq : ord₁[k + 1]'h.hk = ord₂[compBirthIdx c']'hj' := by
        simp only [hck]; exact h.swap_k.symm
      have := hpull (k + 1) h.hk (by omega) heq; omega
    · by_cases hck1 : compBirthIdx c' = k + 1
      · have heq : ord₁[k]'(by have := h.hk; omega) = ord₂[compBirthIdx c']'hj' := by
          simp only [hck1]; exact h.swap_k1.symm
        have := hpull k (by have := h.hk; omega) (by omega) heq; omega
      · have := hpull (compBirthIdx c') (by have := h.len_eq; omega) hjm'
          (h.eq_other (compBirthIdx c') (by have := h.len_eq; omega) hck hck1).symm
        omega
  have hle2 : compBirthIdx c ≤ compBirthIdx c' := by
    rw [← map_prefixIsoGe_symm_apply G h hm c]
    exact compBirthIdx_le_of_val_iso e.symm (fun _ => rfl) hj' hjm'
      (by have := h.len_eq; omega) hjm'
      (h.eq_other (compBirthIdx c') (by have := h.len_eq; omega) (by omega) (by omega)).symm hc'
  have hi : compBirthIdx c' = compBirthIdx c := le_antisymm hle1 hle2
  refine ⟨hi, ?_⟩
  rw [compBirthVert_eq, compBirthVert_eq]
  have heqv := h.eq_other (compBirthIdx c) hj (by omega) (by omega)
  change ord₂[compBirthIdx c']'hj' = ord₁[compBirthIdx c]'hj
  simp only [hi]; exact heqv

theorem compBirth_prefixIsoGe_eq_k {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) (heq : compBirthIdx c = k) :
    let v_pt : {x : V // x ∈ prefixVerts ord₁ m} :=
      ⟨h.v, (mem_prefixVerts_iff ord₁ m _).mpr
        ⟨⟨k + 1, h.hk⟩, (show k + 1 < m by omega), h.v_eq.symm⟩⟩
    let c' := SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c
    ((prefixGraph G ord₁ m).connectedComponentMk v_pt = c →
      compBirthIdx c' = k ∧ compBirthVert c' = h.v) ∧
    ((prefixGraph G ord₁ m).connectedComponentMk v_pt ≠ c →
      compBirthIdx c' = k + 1 ∧ compBirthVert c' = h.u) := by
  intro v_pt c'
  let e := prefixIsoGe G h hm
  obtain ⟨hj, hjm, hc⟩ := compBirthIdx_spec c
  obtain ⟨hj', hjm', hc'⟩ := compBirthIdx_spec c'
  have hge_k : k ≤ compBirthIdx c' := by
    by_contra hlt; push Not at hlt
    have hle : compBirthIdx c ≤ compBirthIdx c' := by
      rw [← map_prefixIsoGe_symm_apply G h hm c]
      exact compBirthIdx_le_of_val_iso e.symm (fun _ => rfl) hj' hjm'
        (by have := h.len_eq; omega) hjm'
        (h.eq_other (compBirthIdx c') (by have := h.len_eq; omega) (by omega) (by omega)).symm hc'
    omega
  have hle_k1 : compBirthIdx c' ≤ k + 1 := by
    have hveq : ord₂[k + 1]'(by have := h.len_eq; have := h.hk; omega) =
        ord₁[compBirthIdx c]'hj := by rw [h.swap_k1]; simp only [heq]
    exact compBirthIdx_le_of_val_iso e (fun _ => rfl) hj hjm
      (by have := h.len_eq; have := h.hk; omega) (by omega) hveq hc
  constructor
  · intro hv_mem
    have hle_k : compBirthIdx c' ≤ k :=
      compBirthIdx_le_of_val_iso e (fun _ => rfl) h.hk (by omega)
        (by have := h.len_eq; have := h.hk; omega) (by omega) h.swap_k hv_mem
    have hi : compBirthIdx c' = k := by omega
    refine ⟨hi, ?_⟩
    rw [compBirthVert_eq]
    change ord₂[compBirthIdx c']'hj' = h.v
    simp only [hi]; exact h.swap_k
  · intro hv_nmem
    have hne_k : compBirthIdx c' ≠ k := by
      intro hck
      apply hv_nmem
      rw [← map_prefixIsoGe_symm_apply G h hm c]
      change _ = SimpleGraph.ConnectedComponent.map e.symm.toHom c'
      rw [← hc']
      change (prefixGraph G ord₁ m).connectedComponentMk v_pt =
        (prefixGraph G ord₁ m).connectedComponentMk (e.symm _)
      congr 1; apply Subtype.ext
      change h.v = ord₂[compBirthIdx c']'hj'
      simp only [hck]; exact h.swap_k.symm
    have hi : compBirthIdx c' = k + 1 := by omega
    refine ⟨hi, ?_⟩
    rw [compBirthVert_eq]
    change ord₂[compBirthIdx c']'hj' = h.u
    simp only [hi]; exact h.swap_k1

theorem compBirth_prefixIsoGe_eq_k1 {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) (heq : compBirthIdx c = k + 1) :
    compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) = k ∧
    compBirthVert (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) = h.v := by
  let e := prefixIsoGe G h hm
  let c' := SimpleGraph.ConnectedComponent.map e.toHom c
  obtain ⟨hj, hjm, hc⟩ := compBirthIdx_spec c
  obtain ⟨hj', hjm', hc'⟩ := compBirthIdx_spec c'
  have hge_k : k ≤ compBirthIdx c' := by
    by_contra hlt; push Not at hlt
    have hle : compBirthIdx c ≤ compBirthIdx c' := by
      rw [← map_prefixIsoGe_symm_apply G h hm c]
      exact compBirthIdx_le_of_val_iso e.symm (fun _ => rfl) hj' hjm'
        (by have := h.len_eq; omega) hjm'
        (h.eq_other (compBirthIdx c') (by have := h.len_eq; omega) (by omega) (by omega)).symm hc'
    omega
  have hle_k : compBirthIdx c' ≤ k := by
    have hveq : ord₂[k]'(by have := h.len_eq; have := h.hk; omega) =
        ord₁[compBirthIdx c]'hj := by rw [h.swap_k]; simp only [heq]
    exact compBirthIdx_le_of_val_iso e (fun _ => rfl) hj hjm
      (by have := h.len_eq; have := h.hk; omega) (by omega) hveq hc
  have hi : compBirthIdx c' = k := by omega
  refine ⟨hi, ?_⟩
  rw [compBirthVert_eq]
  change ord₂[compBirthIdx c']'hj' = h.v
  simp only [hi]; exact h.swap_k

/-- Adjacency to `ord[m]` transports cleanly along `prefixIsoGe` for `m ≥ k + 2`. -/
theorem adjPrevComps_prefixIsoGe_iff {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m) (hml : m < ord₁.length)
    (c : (prefixGraph G ord₁ m).ConnectedComponent) :
    SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c ∈
      adjPrevComps G ord₂ ⟨m, by have := h.len_eq; omega⟩ ↔
    c ∈ adjPrevComps G ord₁ ⟨m, hml⟩ := by
  let e := prefixIsoGe G h hm
  have hm_eq : ord₂[m]'(by have := h.len_eq; omega) = ord₁[m]'hml :=
    h.eq_other m hml (by omega) (by omega)
  rw [mem_adjPrevComps_iff, mem_adjPrevComps_iff]
  constructor
  · rintro ⟨x, hx, hadj⟩
    refine ⟨e.symm x, ?_, by simpa [e, prefixIsoGe, hm_eq] using hadj⟩
    rw [← map_prefixIsoGe_symm_apply G h hm c, ← hx]; rfl
  · rintro ⟨x, hx, hadj⟩
    exact ⟨e x, by rw [← hx]; rfl, by simpa [e, prefixIsoGe, hm_eq] using hadj⟩

private theorem compBirthIdx_u_lt_of_adjU {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (hSu : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩).Nonempty) :
    compBirthIdx ((prefixGraph G ord₁ m).connectedComponentMk
      ⟨h.u, (mem_prefixVerts_iff ord₁ m _).mpr
        ⟨⟨k, by have := h.hk; omega⟩, (show k < m by omega), rfl⟩⟩) < k := by
  obtain ⟨c₀, hc₀⟩ := hSu
  obtain ⟨x, _, hadj⟩ := (mem_adjPrevComps_iff G ord₁ _ c₀).mp hc₀
  obtain ⟨j, hjk, hjeq⟩ := (mem_prefixVerts_iff ord₁ k x.1).mp x.2
  have hreach : (prefixGraph G ord₁ m).Reachable
      ⟨ord₁[j], (mem_prefixVerts_iff ord₁ m _).mpr ⟨j, (show j.1 < m by omega), rfl⟩⟩
      ⟨h.u, (mem_prefixVerts_iff ord₁ m _).mpr
        ⟨⟨k, by have := h.hk; omega⟩, (show k < m by omega), rfl⟩⟩ :=
    SimpleGraph.Adj.reachable ((prefixGraph_adj_iff G ord₁ m _ _).mpr
      (by simpa [hjeq, AdjacentSwap.u_eq] using hadj))
  have hle := compBirthIdx_le (j := j) (show j.1 < m by omega)
    (SimpleGraph.ConnectedComponent.sound hreach)
  omega

private theorem compBirthIdx_v_lt_of_adjV {V : Type*} (G : SimpleGraph V) {ord₁ ord₂ : List V}
    {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k) {m : ℕ} (hm : k + 2 ≤ m)
    (hSv : (adjV G h).Nonempty) :
    compBirthIdx ((prefixGraph G ord₁ m).connectedComponentMk
      ⟨h.v, (mem_prefixVerts_iff ord₁ m _).mpr
        ⟨⟨k + 1, h.hk⟩, (show k + 1 < m by omega), h.v_eq.symm⟩⟩) < k := by
  obtain ⟨c₀, hc₀⟩ := hSv
  obtain ⟨x, _, hadj⟩ := (mem_adjV_iff G h c₀).mp hc₀
  obtain ⟨j, hjk, hjeq⟩ := (mem_prefixVerts_iff ord₁ k x.1).mp x.2
  have hreach : (prefixGraph G ord₁ m).Reachable
      ⟨ord₁[j], (mem_prefixVerts_iff ord₁ m _).mpr ⟨j, (show j.1 < m by omega), rfl⟩⟩
      ⟨h.v, (mem_prefixVerts_iff ord₁ m _).mpr
        ⟨⟨k + 1, h.hk⟩, (show k + 1 < m by omega), h.v_eq.symm⟩⟩ :=
    SimpleGraph.Adj.reachable ((prefixGraph_adj_iff G ord₁ m _ _).mpr
      (by simpa [hjeq, AdjacentSwap.u_eq] using hadj))
  have hle := compBirthIdx_le (j := j) (show j.1 < m by omega)
    (SimpleGraph.ConnectedComponent.sound hreach)
  omega

private theorem prefixIsoGe_birth_order_of_lt_k {V : Type*} (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    {m : ℕ} (hm : k + 2 ≤ m)
    (hless :
      compBirthIdx ((prefixGraph G ord₁ m).connectedComponentMk
        ⟨h.u, (mem_prefixVerts_iff ord₁ m _).mpr
          ⟨⟨k, by have := h.hk; omega⟩, (show k < m by omega), rfl⟩⟩) < k ∨
      compBirthIdx ((prefixGraph G ord₁ m).connectedComponentMk
        ⟨h.v, (mem_prefixVerts_iff ord₁ m _).mpr
          ⟨⟨k + 1, h.hk⟩, (show k + 1 < m by omega), rfl⟩⟩) < k) :
    (∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
      compBirthVert (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) =
        compBirthVert c) ∧
    (∀ c₁ c₂ : (prefixGraph G ord₁ m).ConnectedComponent,
      compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c₁) <
        compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c₂) ↔
      compBirthIdx c₁ < compBirthIdx c₂) := by
  let e := prefixIsoGe G h hm
  let cu := (prefixGraph G ord₁ m).connectedComponentMk
    ⟨h.u, (mem_prefixVerts_iff ord₁ m _).mpr
      ⟨⟨k, by have := h.hk; omega⟩, (show k < m by omega), rfl⟩⟩
  let cv := (prefixGraph G ord₁ m).connectedComponentMk
    ⟨h.v, (mem_prefixVerts_iff ord₁ m _).mpr
      ⟨⟨k + 1, h.hk⟩, (show k + 1 < m by omega), rfl⟩⟩
  have hcomp_cu : ∀ c, compBirthIdx c = k → c = cu := fun c hck => by
    obtain ⟨hj, _, hc⟩ := compBirthIdx_spec c
    rw [← hc]; congr 1; apply Subtype.ext
    change ord₁[compBirthIdx c]'hj = h.u; simp only [hck]; rfl
  have hcomp_cv : ∀ c, compBirthIdx c = k + 1 → c = cv := fun c hck1 => by
    obtain ⟨hj, _, hc⟩ := compBirthIdx_spec c
    rw [← hc]; congr 1; apply Subtype.ext
    change ord₁[compBirthIdx c]'hj = h.v; simp only [hck1]; rfl
  refine ⟨?_, ?_⟩
  · intro c
    by_cases hlt : compBirthIdx c < k
    · exact (compBirth_prefixIsoGe_lt G h hm c hlt).2
    · by_cases hgt : k + 1 < compBirthIdx c
      · exact (compBirth_prefixIsoGe_gt G h hm c hgt).2
      · by_cases hck : compBirthIdx c = k
        · have hcu := hcomp_cu c hck
          have hne_v : cv ≠ c := fun heq => by
            rcases hless with hu | hv
            · change compBirthIdx cu < k at hu; rw [← hcu] at hu; omega
            · change compBirthIdx cv < k at hv; rw [heq] at hv; omega
          have h2 := (compBirth_prefixIsoGe_eq_k G h hm c hck).2 hne_v
          rw [h2.2, compBirthVert_eq]; simp only [hck]; rfl
        · have hck1 : compBirthIdx c = k + 1 := by omega
          have h2 := compBirth_prefixIsoGe_eq_k1 G h hm c hck1
          rw [h2.2, compBirthVert_eq]; simp only [hck1]; rfl
  · have hidx : ∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
        (compBirthIdx c < k → compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) =
          compBirthIdx c) ∧
        (k + 1 < compBirthIdx c → compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) =
          compBirthIdx c) ∧
        (compBirthIdx c = k → compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) =
          k + 1) ∧
        (compBirthIdx c = k + 1 → compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) =
          k) := fun c =>
      ⟨fun hlt => (compBirth_prefixIsoGe_lt G h hm c hlt).1,
        fun hgt => (compBirth_prefixIsoGe_gt G h hm c hgt).1,
        fun hck => ((compBirth_prefixIsoGe_eq_k G h hm c hck).2 fun heq => by
          have hcu := hcomp_cu c hck
          change cv = c at heq
          rcases hless with hu | hv
          · change compBirthIdx cu < k at hu; rw [← hcu] at hu; omega
          · change compBirthIdx cv < k at hv; rw [heq] at hv; omega).1,
        fun hck1 => (compBirth_prefixIsoGe_eq_k1 G h hm c hck1).1⟩
    have hno_both : ∀ c₁ c₂ : (prefixGraph G ord₁ m).ConnectedComponent,
        ¬(compBirthIdx c₁ = k ∧ compBirthIdx c₂ = k + 1) := by
      rintro c₁ c₂ ⟨h1, h2⟩
      have hcu := hcomp_cu c₁ h1
      have hcv := hcomp_cv c₂ h2
      rcases hless with hu | hv
      · change compBirthIdx cu < k at hu; rw [← hcu] at hu; omega
      · change compBirthIdx cv < k at hv; rw [← hcv] at hv; omega
    intro c₁ c₂
    have ha := hidx c₁; have hb := hidx c₂
    have hnb1 := hno_both c₁ c₂; have hnb2 := hno_both c₂ c₁
    by_cases h1a : compBirthIdx c₁ < k
    · by_cases h2a : compBirthIdx c₂ < k
      · rw [ha.1 h1a, hb.1 h2a]
      · by_cases h2b : k + 1 < compBirthIdx c₂
        · rw [ha.1 h1a, hb.2.1 h2b]
        · by_cases h2c : compBirthIdx c₂ = k
          · rw [ha.1 h1a, hb.2.2.1 h2c]; omega
          · rw [ha.1 h1a, hb.2.2.2 (by omega)]; omega
    · by_cases h1b : k + 1 < compBirthIdx c₁
      · by_cases h2a : compBirthIdx c₂ < k
        · rw [ha.2.1 h1b, hb.1 h2a]
        · by_cases h2b : k + 1 < compBirthIdx c₂
          · rw [ha.2.1 h1b, hb.2.1 h2b]
          · by_cases h2c : compBirthIdx c₂ = k
            · rw [ha.2.1 h1b, hb.2.2.1 h2c]; omega
            · rw [ha.2.1 h1b, hb.2.2.2 (by omega)]; omega
      · by_cases h1c : compBirthIdx c₁ = k
        · by_cases h2a : compBirthIdx c₂ < k
          · rw [ha.2.2.1 h1c, hb.1 h2a]; omega
          · by_cases h2b : k + 1 < compBirthIdx c₂
            · rw [ha.2.2.1 h1c, hb.2.1 h2b]; omega
            · by_cases h2c : compBirthIdx c₂ = k
              · rw [ha.2.2.1 h1c, hb.2.2.1 h2c]; omega
              · exact absurd ⟨h1c, by omega⟩ hnb1
        · have h1d : compBirthIdx c₁ = k + 1 := by omega
          by_cases h2a : compBirthIdx c₂ < k
          · rw [ha.2.2.2 h1d, hb.1 h2a]; omega
          · by_cases h2b : k + 1 < compBirthIdx c₂
            · rw [ha.2.2.2 h1d, hb.2.1 h2b]; omega
            · by_cases h2c : compBirthIdx c₂ = k
              · exact absurd ⟨h2c, h1d⟩ hnb2
              · rw [ha.2.2.2 h1d, hb.2.2.2 (by omega)]; omega

/-- For `m ≥ k + 2`, if `S_u.Nonempty ∨ S_v.Nonempty`, then `prefixIsoGe` preserves both
`compBirthVert` and the strict ordering of `compBirthIdx`. -/
theorem prefixIsoGe_birth_order_of_not_both_empty {V : Type*} (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hne : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩).Nonempty ∨ (adjV G h).Nonempty)
    {m : ℕ} (hm : k + 2 ≤ m) :
    (∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
      compBirthVert (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c) =
        compBirthVert c) ∧
    (∀ c₁ c₂ : (prefixGraph G ord₁ m).ConnectedComponent,
      compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c₁) <
        compBirthIdx (SimpleGraph.ConnectedComponent.map (prefixIsoGe G h hm).toHom c₂) ↔
      compBirthIdx c₁ < compBirthIdx c₂) := by
  refine prefixIsoGe_birth_order_of_lt_k G h hm ?_
  rcases hne with hSu | hSv
  · exact Or.inl (compBirthIdx_u_lt_of_adjU G h hm hSu)
  · exact Or.inr (compBirthIdx_v_lt_of_adjV G h hm hSv)

private theorem elderStepPairs_ge_eq_of_lt_k {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    {m : ℕ} (hm : k + 2 ≤ m) (hml : m < ord₁.length)
    (hless :
      compBirthIdx ((prefixGraph G ord₁ m).connectedComponentMk
        ⟨h.u, (mem_prefixVerts_iff ord₁ m _).mpr
          ⟨⟨k, by have := h.hk; omega⟩, (show k < m by omega), rfl⟩⟩) < k ∨
      compBirthIdx ((prefixGraph G ord₁ m).connectedComponentMk
        ⟨h.v, (mem_prefixVerts_iff ord₁ m _).mpr
          ⟨⟨k + 1, h.hk⟩, (show k + 1 < m by omega), rfl⟩⟩) < k)
    (p : V × V) :
    p ∈ elderStepPairs G ord₂ ⟨m, by have := h.len_eq; omega⟩ ↔
      p ∈ elderStepPairs G ord₁ ⟨m, hml⟩ := by
  let e := prefixIsoGe G h hm
  have hm_eq : ord₂[m]'(by have := h.len_eq; omega) = ord₁[m]'hml :=
    h.eq_other m hml (by omega) (by omega)
  obtain ⟨hbv_eq, hord_iff⟩ := prefixIsoGe_birth_order_of_lt_k G h hm hless
  rw [mem_elderStepPairs_iff, mem_elderStepPairs_iff]
  constructor
  · rintro ⟨c', hc', ⟨c₁', hc₁', hlt'⟩, rfl⟩
    let c := SimpleGraph.ConnectedComponent.map e.symm.toHom c'
    let c₁ := SimpleGraph.ConnectedComponent.map e.symm.toHom c₁'
    have hce := map_prefixIsoGe_apply_symm G h hm c'
    have hc₁e := map_prefixIsoGe_apply_symm G h hm c₁'
    rw [← hce, adjPrevComps_prefixIsoGe_iff G h hm hml] at hc'
    rw [← hc₁e, adjPrevComps_prefixIsoGe_iff G h hm hml] at hc₁'
    rw [← hce, ← hc₁e, hord_iff] at hlt'
    refine ⟨c, hc', ⟨c₁, hc₁', hlt'⟩, ?_⟩
    rw [← hce, hbv_eq]; exact Prod.ext rfl hm_eq
  · rintro ⟨c, hc, ⟨c₁, hc₁, hlt⟩, rfl⟩
    refine ⟨SimpleGraph.ConnectedComponent.map e.toHom c,
      (adjPrevComps_prefixIsoGe_iff G h hm hml c).mpr hc,
      ⟨SimpleGraph.ConnectedComponent.map e.toHom c₁,
        (adjPrevComps_prefixIsoGe_iff G h hm hml c₁).mpr hc₁, (hord_iff c₁ c).mpr hlt⟩, ?_⟩
    rw [hbv_eq]; exact Prod.ext rfl hm_eq.symm

/-- For every `m ≥ k + 2`, if `S_u.Nonempty ∨ S_v.Nonempty`, then `elderStepPairs` at `m` is
unchanged across the swap. -/
theorem elderStepPairs_ge_eq_of_not_both_empty {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hne : (adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩).Nonempty ∨ (adjV G h).Nonempty)
    {m : ℕ} (hm : k + 2 ≤ m) (hml : m < ord₁.length) (p : V × V) :
    p ∈ elderStepPairs G ord₂ ⟨m, by have := h.len_eq; omega⟩ ↔
      p ∈ elderStepPairs G ord₁ ⟨m, hml⟩ := by
  refine elderStepPairs_ge_eq_of_lt_k G h hm hml ?_ p
  rcases hne with hSu | hSv
  · exact Or.inl (compBirthIdx_u_lt_of_adjU G h hm hSu)
  · exact Or.inr (compBirthIdx_v_lt_of_adjV G h hm hSv)

/-! ## Cases A & B (`S_u = ∅ ∧ S_v = ∅`) -/

/-- When `S_u = ∅` and `S_v = ∅`, neither `ord₁` nor `ord₂` has any deaths at steps `k` or
`k + 1`. -/
theorem elderStepPairs_k_k1_empty_of_AB {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hSu : adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ = ∅)
    (hSv : adjV G h = ∅) :
    elderStepPairs G ord₁ ⟨k, by have := h.hk; omega⟩ = [] ∧
    elderStepPairs G ord₁ ⟨k + 1, h.hk⟩ = [] ∧
    elderStepPairs G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ = [] ∧
    elderStepPairs G ord₂ ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ = [] := by
  have hnil : ∀ (a : List V) (i : Fin a.length),
      (∀ c₁ ∈ adjPrevComps G a i, ∀ c₂ ∈ adjPrevComps G a i, c₁ = c₂) →
      elderStepPairs G a i = [] := by
    intro a i hsub
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    obtain ⟨c, hc, ⟨c', hc', hlt⟩, _⟩ := (mem_elderStepPairs_iff G a i p).mp hp
    rw [hsub c hc c' hc'] at hlt
    exact lt_irrefl _ hlt
  have hSu₂ : adjPrevComps G ord₂ ⟨k, by have := h.len_eq; have := h.hk; omega⟩ = ∅ := by
    ext c'
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hc'
    obtain ⟨x, _, hadj⟩ := (mem_adjPrevComps_iff G ord₂ _ c').mp hc'
    have hx₁ : x.1 ∈ prefixVerts ord₁ k := (prefixVerts_eq_of_le h le_rfl).symm ▸ x.2
    have hmem : (prefixGraph G ord₁ k).connectedComponentMk ⟨x.1, hx₁⟩ ∈ adjV G h :=
      (mem_adjV_iff G h _).mpr ⟨⟨x.1, hx₁⟩, rfl, by
        have hv : ord₂[k]'(by have := h.len_eq; have := h.hk; omega) = h.v := h.swap_k
        exact hv ▸ hadj⟩
    rw [hSv] at hmem; exact hmem
  have hk1_sub : ∀ {a b : List V} (hs : AdjacentSwap a b k),
      adjPrevComps G a ⟨k, by have := hs.hk; omega⟩ = ∅ → adjV G hs = ∅ →
      ∀ c₁ ∈ adjPrevComps G a ⟨k + 1, hs.hk⟩, ∀ c₂ ∈ adjPrevComps G a ⟨k + 1, hs.hk⟩, c₁ = c₂ := by
    intro a b hs _ hSv_a c₁ hc₁ c₂ hc₂
    have honly : ∀ c ∈ adjPrevComps G a ⟨k + 1, hs.hk⟩,
        c = (prefixGraph G a (k + 1)).connectedComponentMk
          ⟨hs.u, (mem_prefixVerts_iff a (k + 1) _).mpr
            ⟨⟨k, by have := hs.hk; omega⟩, Nat.lt_succ_self k, rfl⟩⟩ := by
      intro c hc
      obtain ⟨x, hx, hadj⟩ := (mem_adjPrevComps_iff G a _ c).mp hc
      obtain ⟨j, hjk1, hjeq⟩ := (mem_prefixVerts_iff a (k + 1) x.1).mp x.2
      by_cases hjk : j.1 < k
      · have hmem : (prefixGraph G a k).connectedComponentMk
            ⟨x.1, (mem_prefixVerts_iff a k _).mpr ⟨j, hjk, hjeq⟩⟩ ∈ adjV G hs :=
          (mem_adjV_iff G hs _).mpr ⟨_, rfl, hadj⟩
        rw [hSv_a] at hmem; cases hmem
      · have hjk_eq : j.1 = k := by omega
        rw [← hx]; congr 1; apply Subtype.ext
        rw [← hjeq]; change a[j.1]'j.2 = a[k]'(by have := hs.hk; omega); simp only [hjk_eq]
    rw [honly c₁ hc₁, honly c₂ hc₂]
  have hSv₂ : adjV G h.symm = ∅ := by
    ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hc
    obtain ⟨x, _, hadj⟩ := (mem_adjV_iff G h.symm c).mp hc
    have hx₁ : x.1 ∈ prefixVerts ord₁ k := (prefixVerts_eq_of_le h le_rfl).symm ▸ x.2
    have hmem : (prefixGraph G ord₁ k).connectedComponentMk ⟨x.1, hx₁⟩ ∈
        adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ :=
      (mem_adjPrevComps_iff G ord₁ _ _).mpr
        ⟨⟨x.1, hx₁⟩, rfl, by
          have hu : h.symm.v = ord₁[k]'(by have := h.hk; omega) := h.symm_v
          exact hu ▸ hadj⟩
    rw [hSu] at hmem; exact hmem
  refine ⟨hnil ord₁ _ (fun c hc => by rw [hSu] at hc; cases hc),
    hnil ord₁ _ (hk1_sub h hSu hSv),
    hnil ord₂ _ (fun c hc => by rw [hSu₂] at hc; cases hc),
    hnil ord₂ _ (hk1_sub h.symm hSu₂ hSv₂)⟩

/-- **Cases A & B (`S_u = ∅ ∧ S_v = ∅`)** at step `m ≥ k + 2`: every step `m ≥ k + 2` is either
identical, a single birth-swap merge `(v, w) ↦ (u, w)` (Case A1b), or a single `C_{uv}` death
swap `(u, w) ↦ (v, w)` (Case B or post-merge Case A1b). -/
theorem transposition_step_AB {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    {m : ℕ} (hm : k + 2 ≤ m) (hml : m < ord₁.length) :
    let cu := (prefixGraph G ord₁ m).connectedComponentMk
      ⟨h.u, (mem_prefixVerts_iff ord₁ m _).mpr
        ⟨⟨k, by have := h.hk; omega⟩, (show k < m by omega), h.u_eq.symm⟩⟩
    let cv := (prefixGraph G ord₁ m).connectedComponentMk
      ⟨h.v, (mem_prefixVerts_iff ord₁ m _).mpr
        ⟨⟨k + 1, h.hk⟩, (show k + 1 < m by omega), h.v_eq.symm⟩⟩
    let w := ord₁[m]'hml
    let E₁ := elderStepPairs G ord₁ ⟨m, hml⟩
    let E₂ := elderStepPairs G ord₂ ⟨m, by have := h.len_eq; omega⟩
    (∀ p, p.1 ≠ h.u → p.1 ≠ h.v → (p ∈ E₁ ↔ p ∈ E₂)) ∧
    ((compBirthIdx cu = k ∧ compBirthIdx cv = k + 1 ∧
      cu ∈ adjPrevComps G ord₁ ⟨m, hml⟩ ∧ cv ∈ adjPrevComps G ord₁ ⟨m, hml⟩ ∧
      ∀ c₀ ∈ adjPrevComps G ord₁ ⟨m, hml⟩, k ≤ compBirthIdx c₀) →
      (h.v, w) ∈ E₁ ∧ (h.u, w) ∉ E₁ ∧ (h.u, w) ∈ E₂ ∧ (h.v, w) ∉ E₂) ∧
    ((cu = cv ∧ compBirthIdx cu = k ∧ cu ∈ adjPrevComps G ord₁ ⟨m, hml⟩ ∧
      ∃ c₀ ∈ adjPrevComps G ord₁ ⟨m, hml⟩, compBirthIdx c₀ < k) →
      (h.u, w) ∈ E₁ ∧ (h.v, w) ∉ E₁ ∧ (h.v, w) ∈ E₂ ∧ (h.u, w) ∉ E₂) ∧
    (¬(compBirthIdx cu = k ∧ compBirthIdx cv = k + 1 ∧
      cu ∈ adjPrevComps G ord₁ ⟨m, hml⟩ ∧ cv ∈ adjPrevComps G ord₁ ⟨m, hml⟩ ∧
      ∀ c₀ ∈ adjPrevComps G ord₁ ⟨m, hml⟩, k ≤ compBirthIdx c₀) →
     ¬(cu = cv ∧ compBirthIdx cu = k ∧ cu ∈ adjPrevComps G ord₁ ⟨m, hml⟩ ∧
      ∃ c₀ ∈ adjPrevComps G ord₁ ⟨m, hml⟩, compBirthIdx c₀ < k) →
      ∀ p, p ∈ E₁ ↔ p ∈ E₂) := by
  classical
  intro cu cv w E₁ E₂
  let e := prefixIsoGe G h hm
  have hm_eq : ord₂[m]'(by have := h.len_eq; omega) = w :=
    h.eq_other m hml (by omega) (by omega)
  have hcu_le : compBirthIdx cu ≤ k :=
    compBirthIdx_le (j := ⟨k, by have := h.hk; omega⟩) (show k < m by omega) rfl
  have hcv_le : compBirthIdx cv ≤ k + 1 :=
    compBirthIdx_le (j := ⟨k + 1, h.hk⟩) (show k + 1 < m by omega) rfl
  have hmap_other : ∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
      compBirthIdx c ≠ k → compBirthIdx c ≠ k + 1 →
      compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) = compBirthIdx c ∧
      compBirthVert (SimpleGraph.ConnectedComponent.map e.toHom c) = compBirthVert c := by
    intro c h1 h2
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact compBirth_prefixIsoGe_lt G h hm c hlt
    · exact compBirth_prefixIsoGe_gt G h hm c (by omega)
  have hcomp_eq_cu : ∀ c, compBirthIdx c = k → c = cu := fun c hck => by
    obtain ⟨hj, _, hc⟩ := compBirthIdx_spec c
    rw [← hc]; congr 1; apply Subtype.ext
    change ord₁[compBirthIdx c]'hj = h.u; simp only [hck]; rfl
  have hcomp_eq_cv : ∀ c, compBirthIdx c = k + 1 → c = cv := fun c hck1 => by
    obtain ⟨hj, _, hc⟩ := compBirthIdx_spec c
    rw [← hc]; congr 1; apply Subtype.ext
    change ord₁[compBirthIdx c]'hj = h.v; simp only [hck1]; rfl
  by_cases hless : compBirthIdx cu < k ∨ compBirthIdx cv < k
  · have heq := elderStepPairs_ge_eq_of_lt_k G h hm hml hless
    refine ⟨fun p _ _ => (heq p).symm,
      fun ⟨h1, h2, _⟩ => by rcases hless with hu | hv <;> omega,
      fun ⟨heqc, h1, _⟩ => by rcases hless with hu | hv <;> [omega; (rw [← heqc] at hv; omega)],
      fun _ _ p => (heq p).symm⟩
  push Not at hless
  have hcu_k : compBirthIdx cu = k := by omega
  by_cases huv : cu = cv
  · have hcu' : compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom cu) = k ∧
        compBirthVert (SimpleGraph.ConnectedComponent.map e.toHom cu) = h.v :=
      (compBirth_prefixIsoGe_eq_k G h hm cu hcu_k).1 huv.symm
    have hidx_all : ∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
        compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) = compBirthIdx c := by
      intro c
      by_cases hck : compBirthIdx c = k
      · rw [hcomp_eq_cu c hck, hcu'.1, hcu_k]
      · have hck1 : compBirthIdx c ≠ k + 1 := fun h1 => by
          have := hcomp_eq_cv c h1; rw [← huv] at this; rw [this] at h1; omega
        exact (hmap_other c hck hck1).1
    have hbv_all : ∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
        compBirthVert (SimpleGraph.ConnectedComponent.map e.toHom c) =
          if c = cu then h.v else compBirthVert c := by
      intro c
      split_ifs with hcc
      · subst hcc; exact hcu'.2
      · have hck : compBirthIdx c ≠ k := fun h1 => hcc (hcomp_eq_cu c h1)
        have hck1 : compBirthIdx c ≠ k + 1 := fun h1 => by
          have := hcomp_eq_cv c h1; rw [← huv] at this; rw [this] at h1; omega
        exact (hmap_other c hck hck1).2
    have hcu_bv : compBirthVert cu = h.u := by rw [compBirthVert_eq]; simp only [hcu_k]; rfl
    have hbv_ne_uv : ∀ c, c ≠ cu → compBirthVert c ≠ h.u ∧ compBirthVert c ≠ h.v := by
      intro c hne
      have hck : compBirthIdx c ≠ k := fun h1 => hne (hcomp_eq_cu c h1)
      have hck1 : compBirthIdx c ≠ k + 1 := fun h1 => by
        have := hcomp_eq_cv c h1; rw [← huv] at this; rw [this] at h1; omega
      obtain ⟨hj, _, _⟩ := compBirthIdx_spec c
      constructor
      · intro heq
        let i₁ : Fin ord₁.length := ⟨compBirthIdx c, hj⟩
        let i₂ : Fin ord₁.length := ⟨k, by have := h.hk; omega⟩
        have h12 : ord₁[i₁] = ord₁[i₂] := (compBirthVert_eq c).symm.trans (heq.trans h.u_eq)
        exact hck (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12))
      · intro heq
        let i₁ : Fin ord₁.length := ⟨compBirthIdx c, hj⟩
        let i₂ : Fin ord₁.length := ⟨k + 1, h.hk⟩
        have h12 : ord₁[i₁] = ord₁[i₂] := (compBirthVert_eq c).symm.trans (heq.trans h.v_eq)
        exact hck1 (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12))
    have hE2_iff : ∀ p, p ∈ E₂ ↔ ∃ c ∈ adjPrevComps G ord₁ ⟨m, hml⟩,
        (∃ c₀ ∈ adjPrevComps G ord₁ ⟨m, hml⟩, compBirthIdx c₀ < compBirthIdx c) ∧
        p = (if c = cu then h.v else compBirthVert c, w) := by
      intro p
      rw [mem_elderStepPairs_iff]
      constructor
      · rintro ⟨c', hc', ⟨c₀', hc₀', hlt'⟩, rfl⟩
        let c := SimpleGraph.ConnectedComponent.map e.symm.toHom c'
        let c₀ := SimpleGraph.ConnectedComponent.map e.symm.toHom c₀'
        have hce := map_prefixIsoGe_apply_symm G h hm c'
        have hc₀e := map_prefixIsoGe_apply_symm G h hm c₀'
        rw [← hce, adjPrevComps_prefixIsoGe_iff G h hm hml] at hc'
        rw [← hc₀e, adjPrevComps_prefixIsoGe_iff G h hm hml] at hc₀'
        rw [← hce, ← hc₀e, hidx_all, hidx_all] at hlt'
        refine ⟨c, hc', ⟨c₀, hc₀', hlt'⟩, ?_⟩
        rw [← hce, hbv_all]; exact Prod.ext rfl hm_eq
      · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
        refine ⟨SimpleGraph.ConnectedComponent.map e.toHom c,
          (adjPrevComps_prefixIsoGe_iff G h hm hml c).mpr hc,
          ⟨SimpleGraph.ConnectedComponent.map e.toHom c₀,
            (adjPrevComps_prefixIsoGe_iff G h hm hml c₀).mpr hc₀,
            by rw [hidx_all, hidx_all]; exact hlt⟩, ?_⟩
        rw [hbv_all]; exact Prod.ext rfl hm_eq.symm
    refine ⟨?_, fun ⟨_, hcv1, _⟩ => by rw [← huv] at hcv1; omega, ?_, ?_⟩
    · intro p hnu hnv
      rw [mem_elderStepPairs_iff, hE2_iff]
      constructor
      · rintro ⟨c, hc, hlt, rfl⟩
        have hne : c ≠ cu := fun h1 => hnu (by rw [h1, hcu_bv])
        exact ⟨c, hc, hlt, by simp [hne, w]⟩
      · rintro ⟨c, hc, hlt, rfl⟩
        have hne : c ≠ cu := fun h1 => hnv (by simp [h1])
        exact ⟨c, hc, hlt, by simp [hne, w]⟩
    · rintro ⟨_, _, hcu_adj, ⟨c₀, hc₀_adj, hlt₀⟩⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (mem_elderStepPairs_iff G ord₁ _ _).mpr
          ⟨cu, hcu_adj, ⟨c₀, hc₀_adj, by omega⟩, by simp [hcu_bv, w]⟩
      · intro hv1
        obtain ⟨c, _, _, hpeq⟩ := (mem_elderStepPairs_iff G ord₁ _ _).mp hv1
        by_cases hcc : c = cu
        · exact h.u_ne_v (by rw [← hcu_bv, ← hcc]; exact (congrArg Prod.fst hpeq).symm)
        · exact (hbv_ne_uv c hcc).2 (congrArg Prod.fst hpeq).symm
      · exact (hE2_iff _).mpr ⟨cu, hcu_adj, ⟨c₀, hc₀_adj, by omega⟩, by simp⟩
      · intro hu2
        obtain ⟨c, _, _, hpeq⟩ := (hE2_iff _).mp hu2
        by_cases hcc : c = cu
        · simp only [hcc, ↓reduceIte] at hpeq
          exact h.u_ne_v (congrArg Prod.fst hpeq)
        · simp only [hcc, ↓reduceIte] at hpeq
          exact (hbv_ne_uv c hcc).1 (congrArg Prod.fst hpeq).symm
    · intro _ hnotB p
      have hcu_ndie : ¬(cu ∈ adjPrevComps G ord₁ ⟨m, hml⟩ ∧
          ∃ c₀ ∈ adjPrevComps G ord₁ ⟨m, hml⟩, compBirthIdx c₀ < k) :=
        fun ⟨h1, h2⟩ => hnotB ⟨huv, hcu_k, h1, h2⟩
      rw [mem_elderStepPairs_iff, hE2_iff]
      constructor
      · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
        have hne : c ≠ cu := fun h1 => hcu_ndie ⟨h1 ▸ hc, c₀, hc₀, by rw [← hcu_k, ← h1]; exact hlt⟩
        exact ⟨c, hc, ⟨c₀, hc₀, hlt⟩, by simp [hne, w]⟩
      · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
        have hne : c ≠ cu := fun h1 => hcu_ndie ⟨h1 ▸ hc, c₀, hc₀, by rw [← hcu_k, ← h1]; exact hlt⟩
        exact ⟨c, hc, ⟨c₀, hc₀, hlt⟩, by simp [hne, w]⟩
  · have hcv_k1 : compBirthIdx cv = k + 1 := by
      have hne : compBirthIdx cv ≠ k := fun h1 => huv (hcomp_eq_cu cv h1).symm
      omega
    have hcu' : compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom cu) = k + 1 ∧
        compBirthVert (SimpleGraph.ConnectedComponent.map e.toHom cu) = h.u :=
      (compBirth_prefixIsoGe_eq_k G h hm cu hcu_k).2 (Ne.symm huv)
    have hcv' : compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom cv) = k ∧
        compBirthVert (SimpleGraph.ConnectedComponent.map e.toHom cv) = h.v :=
      compBirth_prefixIsoGe_eq_k1 G h hm cv hcv_k1
    have hbv_all : ∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
        compBirthVert (SimpleGraph.ConnectedComponent.map e.toHom c) = compBirthVert c := by
      intro c
      by_cases hck : compBirthIdx c = k
      · rw [hcomp_eq_cu c hck, hcu'.2, compBirthVert_eq]; simp only [hcu_k]; rfl
      · by_cases hck1 : compBirthIdx c = k + 1
        · rw [hcomp_eq_cv c hck1, hcv'.2, compBirthVert_eq]; simp only [hcv_k1]; rfl
        · exact (hmap_other c hck hck1).2
    have hidx_map : ∀ c : (prefixGraph G ord₁ m).ConnectedComponent,
        compBirthIdx (SimpleGraph.ConnectedComponent.map e.toHom c) =
          if c = cu then k + 1 else if c = cv then k else compBirthIdx c := by
      intro c
      split_ifs with h1 h2
      · subst h1; exact hcu'.1
      · subst h2; exact hcv'.1
      · exact (hmap_other c (fun hck => h1 (hcomp_eq_cu c hck))
          (fun hck1 => h2 (hcomp_eq_cv c hck1))).1
    have hcu_bv : compBirthVert cu = h.u := by rw [compBirthVert_eq]; simp only [hcu_k]; rfl
    have hcv_bv : compBirthVert cv = h.v := by rw [compBirthVert_eq]; simp only [hcv_k1]; rfl
    have hE2_iff : ∀ p, p ∈ E₂ ↔ ∃ c ∈ adjPrevComps G ord₁ ⟨m, hml⟩,
        (∃ c₀ ∈ adjPrevComps G ord₁ ⟨m, hml⟩,
          (if c₀ = cu then k + 1 else if c₀ = cv then k else compBirthIdx c₀) <
          (if c = cu then k + 1 else if c = cv then k else compBirthIdx c)) ∧
        p = (compBirthVert c, w) := by
      intro p
      rw [mem_elderStepPairs_iff]
      constructor
      · rintro ⟨c', hc', ⟨c₀', hc₀', hlt'⟩, rfl⟩
        let c := SimpleGraph.ConnectedComponent.map e.symm.toHom c'
        let c₀ := SimpleGraph.ConnectedComponent.map e.symm.toHom c₀'
        have hce := map_prefixIsoGe_apply_symm G h hm c'
        have hc₀e := map_prefixIsoGe_apply_symm G h hm c₀'
        rw [← hce, adjPrevComps_prefixIsoGe_iff G h hm hml] at hc'
        rw [← hc₀e, adjPrevComps_prefixIsoGe_iff G h hm hml] at hc₀'
        rw [← hce, ← hc₀e, hidx_map, hidx_map] at hlt'
        refine ⟨c, hc', ⟨c₀, hc₀', hlt'⟩, ?_⟩
        rw [← hce, hbv_all]; exact Prod.ext rfl hm_eq
      · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
        refine ⟨SimpleGraph.ConnectedComponent.map e.toHom c,
          (adjPrevComps_prefixIsoGe_iff G h hm hml c).mpr hc,
          ⟨SimpleGraph.ConnectedComponent.map e.toHom c₀,
            (adjPrevComps_prefixIsoGe_iff G h hm hml c₀).mpr hc₀,
            by rw [hidx_map, hidx_map]; exact hlt⟩, ?_⟩
        rw [hbv_all]; exact Prod.ext rfl hm_eq.symm
    have hlt_other : ∀ c c₀ : (prefixGraph G ord₁ m).ConnectedComponent,
        c ≠ cu → c ≠ cv →
        ((if c₀ = cu then k + 1 else if c₀ = cv then k else compBirthIdx c₀) <
          (if c = cu then k + 1 else if c = cv then k else compBirthIdx c) ↔
          compBirthIdx c₀ < compBirthIdx c) := by
      intro c c₀ hncu hncv
      have hck : compBirthIdx c ≠ k := fun h1 => hncu (hcomp_eq_cu c h1)
      have hck1 : compBirthIdx c ≠ k + 1 := fun h1 => hncv (hcomp_eq_cv c h1)
      simp only [hncu, hncv, ↓reduceIte]
      split_ifs with h0u h0v
      · subst h0u; omega
      · subst h0v; omega
      · exact Iff.rfl
    have hbv_inj : ∀ c₁ c₂ : (prefixGraph G ord₁ m).ConnectedComponent,
        compBirthVert c₁ = compBirthVert c₂ → c₁ = c₂ := by
      intro c₁ c₂ heq
      obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c₁
      obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec c₂
      let i₁ : Fin ord₁.length := ⟨compBirthIdx c₁, hj₁⟩
      let i₂ : Fin ord₁.length := ⟨compBirthIdx c₂, hj₂⟩
      have h12 : ord₁[i₁] = ord₁[i₂] :=
        (compBirthVert_eq c₁).symm.trans (heq.trans (compBirthVert_eq c₂))
      exact compBirthIdx_injective (congrArg Fin.val
        ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12))
    refine ⟨?_, ?_, fun ⟨heq, _⟩ => absurd heq huv, ?_⟩
    · intro p hnu hnv
      rw [mem_elderStepPairs_iff, hE2_iff]
      constructor
      · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
        have hncu : c ≠ cu := fun h1 => hnu (by rw [h1, hcu_bv])
        have hncv : c ≠ cv := fun h1 => hnv (by rw [h1, hcv_bv])
        exact ⟨c, hc, ⟨c₀, hc₀, (hlt_other c c₀ hncu hncv).mpr hlt⟩, rfl⟩
      · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
        have hncu : c ≠ cu := fun h1 => hnu (by rw [h1, hcu_bv])
        have hncv : c ≠ cv := fun h1 => hnv (by rw [h1, hcv_bv])
        exact ⟨c, hc, ⟨c₀, hc₀, (hlt_other c c₀ hncu hncv).mp hlt⟩, rfl⟩
    · rintro ⟨_, _, hcu_adj, hcv_adj, hge_k⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (mem_elderStepPairs_iff G ord₁ _ _).mpr
          ⟨cv, hcv_adj, ⟨cu, hcu_adj, by omega⟩, by simp [hcv_bv, w]⟩
      · intro hu1
        obtain ⟨c, _, ⟨c₀, hc₀, hlt⟩, hpeq⟩ := (mem_elderStepPairs_iff G ord₁ _ _).mp hu1
        have hce : c = cu := hbv_inj c cu ((congrArg Prod.fst hpeq).symm.trans hcu_bv.symm)
        have := hge_k c₀ hc₀
        rw [hce, hcu_k] at hlt; omega
      · exact (hE2_iff _).mpr ⟨cu, hcu_adj, ⟨cv, hcv_adj, by simp [Ne.symm huv]⟩, by simp [hcu_bv]⟩
      · intro hv2
        obtain ⟨c, _, ⟨c₀, hc₀, hlt⟩, hpeq⟩ := (hE2_iff _).mp hv2
        have hce : c = cv := hbv_inj c cv ((congrArg Prod.fst hpeq).symm.trans hcv_bv.symm)
        rw [hce] at hlt
        simp only [Ne.symm huv, ↓reduceIte] at hlt
        split_ifs at hlt with h0u h0v
        · omega
        · omega
        · have := hge_k c₀ hc₀; omega
    · intro hnotA _ p
      by_cases hcond : ∃ c₀ ∈ adjPrevComps G ord₁ ⟨m, hml⟩, compBirthIdx c₀ < k
      · obtain ⟨c_old, hc_old, hlt_old⟩ := hcond
        have hnc_old_u : c_old ≠ cu := fun h1 => by rw [h1, hcu_k] at hlt_old; omega
        have hnc_old_v : c_old ≠ cv := fun h1 => by rw [h1, hcv_k1] at hlt_old; omega
        rw [mem_elderStepPairs_iff, hE2_iff]
        constructor
        · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
          by_cases h1 : c = cu
          · subst h1
            exact ⟨cu, hc, ⟨c_old, hc_old, by simp [hnc_old_u, hnc_old_v]; omega⟩, rfl⟩
          · by_cases h2 : c = cv
            · subst h2
              exact ⟨cv, hc, ⟨c_old, hc_old, by simp [hnc_old_u, hnc_old_v, Ne.symm huv]; omega⟩,
                rfl⟩
            · exact ⟨c, hc, ⟨c₀, hc₀, (hlt_other c c₀ h1 h2).mpr hlt⟩, rfl⟩
        · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
          by_cases h1 : c = cu
          · subst h1
            exact ⟨cu, hc, ⟨c_old, hc_old, by omega⟩, rfl⟩
          · by_cases h2 : c = cv
            · subst h2
              exact ⟨cv, hc, ⟨c_old, hc_old, by omega⟩, rfl⟩
            · exact ⟨c, hc, ⟨c₀, hc₀, (hlt_other c c₀ h1 h2).mp hlt⟩, rfl⟩
      · push Not at hcond
        have hnot_both : ¬(cu ∈ adjPrevComps G ord₁ ⟨m, hml⟩ ∧ cv ∈ adjPrevComps G ord₁ ⟨m, hml⟩) :=
          fun ⟨hu, hv⟩ => hnotA ⟨hcu_k, hcv_k1, hu, hv, hcond⟩
        rw [mem_elderStepPairs_iff, hE2_iff]
        constructor
        · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
          have hncu : c ≠ cu := fun h1 => by
            have := hcond c₀ hc₀; rw [h1, hcu_k] at hlt; omega
          have hncv : c ≠ cv := fun h1 => by
            have h0ge := hcond c₀ hc₀
            rw [h1, hcv_k1] at hlt
            have h0k : compBirthIdx c₀ = k := by omega
            exact hnot_both ⟨hcomp_eq_cu c₀ h0k ▸ hc₀, h1 ▸ hc⟩
          exact ⟨c, hc, ⟨c₀, hc₀, (hlt_other c c₀ hncu hncv).mpr hlt⟩, rfl⟩
        · rintro ⟨c, hc, ⟨c₀, hc₀, hlt⟩, rfl⟩
          have hncv : c ≠ cv := fun h1 => by
            rw [h1] at hlt; simp only [Ne.symm huv, ↓reduceIte] at hlt
            split_ifs at hlt with h0u h0v
            · omega
            · omega
            · have := hcond c₀ hc₀; omega
          have hncu : c ≠ cu := fun h1 => by
            rw [h1] at hlt; simp only [↓reduceIte] at hlt
            split_ifs at hlt with h0u h0v
            · omega
            · exact hnot_both ⟨h1 ▸ hc, h0v ▸ hc₀⟩
            · have h0ge := hcond c₀ hc₀
              have h0k : compBirthIdx c₀ = k := by omega
              exact h0u (hcomp_eq_cu c₀ h0k)
          exact ⟨c, hc, ⟨c₀, hc₀, (hlt_other c c₀ hncu hncv).mp hlt⟩, rfl⟩

end

end Papers.arxiv_2505_04048
