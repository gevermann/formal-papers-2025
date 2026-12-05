module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalContraction
public import Papers.arxiv_2512_08554.InducedTrees

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Section 2 Preliminaries: Path Reorganization, Claim 2.2, and Observation 2.3

This module formalizes Claim 2.2 (`claim:adjacentorinducepaths`) and Observation 2.3
(`obs:belongcpg`) of Alexandre Dupont-Bouillard, *Extended formulations for induced tree and path
polytopes of chordal graphs* (`arXiv:2512.08554`), together with induced-path surgery lemmas used
throughout Sections 2.1 and 2.2:

## Main results

- `disjoint_no_edges_of_common_extremity_not_adj`, `adj_or_isInducedPath_union` (Claim 2.2,
  `claim:adjacentorinducepaths`): if `P₁, P₂` are induced paths of a chordal graph sharing an
  extremity `u` with distinct neighbors `u₁ ∈ P₁`, `u₂ ∈ P₂`, then either `u₁` and `u₂` are
  adjacent or `P₁ ∪ P₂` induces a path.
- `extIncidence_mem_pathCone` (Observation 2.3, `obs:belongcpg`): for every finite simple graph
  `G` and every induced path `P` of `G`, `ξ^P ∈ 𝒞_P(G)`.
- Induced-path surgery helpers (`IsInducedPath.split_at_interior`,
  `isInducedPath_insert_of_unique_neighbor_extremity`, `isInducedPath_erase_extremity`,
  `isInducedPath_union_of_common_extremity`, `restrictExt_mem_pathCone`,
  `isInducedPath_liftFinsetDel`).
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph

/-! ### Induced-Path Structural Toolkit and Surgery Lemmas -/

/-- Reversal automorphism of `pathGraph n` sending `i` to `n - 1 - i`. -/
private def pathGraphRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toFun i := Fin.rev i
  invFun i := Fin.rev i
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev
  map_rel_iff' := by
    intro i j
    simp only [Equiv.coe_fn_mk, pathGraph_adj, Fin.val_rev]
    omega

/-- In `pathGraph n`, a vertex `i` has degree `≤ 1` iff `i.val = 0 ∨ i.val + 1 = n`. -/
private theorem pathGraph_extremity_iff {n : ℕ} (_hn : 0 < n) (i : Fin n) :
    (∀ a b : Fin n, (pathGraph n).Adj i a → (pathGraph n).Adj i b → a = b) ↔
      i.val = 0 ∨ i.val + 1 = n := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    let a : Fin n := ⟨i.val - 1, by omega⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    have ha : (pathGraph n).Adj i a := by simp [pathGraph_adj, a]; omega
    have hb : (pathGraph n).Adj i b := by simp [pathGraph_adj, b]
    have hab := h a b ha hb
    have hval := congrArg Fin.val hab
    dsimp only [a, b] at hval
    omega
  · rintro (h0 | hn1) a b ha hb
    · rw [pathGraph_adj] at ha hb
      apply Fin.ext; omega
    · rw [pathGraph_adj] at ha hb
      apply Fin.ext; omega

/-- If `u` is an extremity of an induced path `P`, there is an isomorphism
`e : pathGraph n ≃g G[P]` (`n ≥ 1`) with `e 0 = ⟨u, hu⟩`. -/
theorem IsInducedPath.exists_iso_zero_of_isPathExtremity {V : Type*} {G : SimpleGraph V}
    {P : Finset V} (hP : IsInducedPath G P) {u : V} (hu : IsPathExtremity G P u) :
    ∃ (n : ℕ) (hn : 0 < n) (e : pathGraph n ≃g G.induce (P : Set V)),
      e ⟨0, hn⟩ = ⟨u, (isPathExtremity_iff.mp hu).1⟩ := by
  obtain ⟨huP, hu_uniq⟩ := isPathExtremity_iff.mp hu
  obtain ⟨n, hn, ⟨e⟩⟩ := isInducedPath_iff.mp hP
  let i₀ : Fin n := e.symm ⟨u, huP⟩
  have hdeg : ∀ a b : Fin n, (pathGraph n).Adj i₀ a → (pathGraph n).Adj i₀ b → a = b := by
    intro a b ha hb
    have hea : G.Adj u (e a).1 := by
      have := e.map_rel_iff.mpr ha
      simpa [i₀] using this
    have heb : G.Adj u (e b).1 := by
      have := e.map_rel_iff.mpr hb
      simpa [i₀] using this
    exact e.injective (Subtype.ext (hu_uniq (e a).1 (e a).2 (e b).1 (e b).2 hea heb))
  rcases (pathGraph_extremity_iff hn i₀).mp hdeg with h0 | hn1
  · refine ⟨n, hn, e, ?_⟩
    have hi : i₀ = ⟨0, hn⟩ := Fin.ext h0
    simpa [i₀, hi] using e.apply_symm_apply ⟨u, huP⟩
  · refine ⟨n, hn, (pathGraphRevIso n).trans e, ?_⟩
    have hrev : Fin.rev (⟨0, hn⟩ : Fin n) = i₀ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    simp [pathGraphRevIso, hrev, i₀]

/-- If `u` is an extremity of an induced path `P` and `P ≠ {u}`, then `u` has a unique neighbor
in `P`. -/
theorem IsInducedPath.exists_unique_neighbor_of_extremity {V : Type*} {G : SimpleGraph V}
    {P : Finset V} (hP : IsInducedPath G P) {u : V} (hu : IsPathExtremity G P u) (hne : P ≠ {u}) :
    ∃! w, w ∈ P ∧ G.Adj u w := by
  obtain ⟨huP, hu_uniq⟩ := isPathExtremity_iff.mp hu
  obtain ⟨n, hn, e, he0⟩ := hP.exists_iso_zero_of_isPathExtremity hu
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    apply hne
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      have hi : e.symm ⟨x, hx⟩ = ⟨0, hn⟩ := Subsingleton.elim _ _
      have hx' := e.apply_symm_apply ⟨x, hx⟩
      rw [hi, he0] at hx'
      exact congrArg Subtype.val hx'.symm
    · rintro rfl; exact huP
  let w := (e ⟨1, by omega⟩).1
  have hwP : w ∈ P := (e ⟨1, by omega⟩).2
  have huw : G.Adj u w := by
    have h01 : (pathGraph n).Adj ⟨0, hn⟩ ⟨1, by omega⟩ := by simp [pathGraph_adj]
    have := e.map_rel_iff.mpr h01
    simpa [he0, w] using this
  exact ⟨w, ⟨hwP, huw⟩, fun y ⟨hyP, huy⟩ ↦ hu_uniq y hyP w hwP huy huw⟩

/-- If `u` lies in the interior of an induced path `P`, then `u` has exactly two neighbors in `P`,
which are distinct and non-adjacent. -/
theorem IsInducedPath.exists_two_neighbors_of_interior {V : Type*} {G : SimpleGraph V}
    {P : Finset V} (hP : IsInducedPath G P) {u : V} (hu : IsPathInterior G P u) :
    ∃ a b : V, a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ G.Adj u a ∧ G.Adj u b ∧ ¬ G.Adj a b ∧
      ∀ w ∈ P, G.Adj u w → w = a ∨ w = b := by
  obtain ⟨huP, a, haP, b, hbP, hab, hua, hub⟩ := isPathInterior_iff.mp hu
  refine ⟨a, b, haP, hbP, hab, hua, hub, ?_, ?_⟩
  · intro hab_adj
    have htri := hP.isInducedTree.inter_clique_le_two (K := ({u, a, b} : Set V)) (by
      intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hua
      · exact hub
      · exact hua.symm
      · exact absurd rfl hxy
      · exact hab_adj
      · exact hub.symm
      · exact hab_adj.symm
      · exact absurd rfl hxy) huP haP hbP (by simp) (by simp) (by simp)
    rcases htri with h | h | h
    · exact hua.ne h
    · exact hub.ne h
    · exact hab h
  · intro w hwP huw
    rcases hP.card_neighbors_le_two huP haP hbP hwP hua hub huw with h | h | h
    · exact absurd h hab
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Splitting an induced path `P` at an interior vertex `u` with a chosen neighbor `a ∈ P` into
two induced paths `P₁, P₂` sharing only `u`, with `a ∈ P₁`, no cross-edges, and exact incidence
vector decomposition `ξ^P = ξ^{P₁} + ξ^{P₂} - ξ^{{u}}`. -/
theorem IsInducedPath.split_at_interior {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} (hP : IsInducedPath G P) {u a : V} (hu : IsPathInterior G P u)
    (haP : a ∈ P) (hua : G.Adj u a) :
    ∃ P₁ P₂ : Finset V,
      IsInducedPath G P₁ ∧ IsInducedPath G P₂ ∧
      P₁ ∪ P₂ = P ∧ P₁ ∩ P₂ = {u} ∧
      IsPathExtremity G P₁ u ∧ IsPathExtremity G P₂ u ∧
      a ∈ P₁ ∧ P₁ ≠ {u} ∧ P₂ ≠ {u} ∧
      (∀ x ∈ P₁, x ≠ u → ∀ y ∈ P₂, y ≠ u → x ≠ y ∧ ¬ G.Adj x y) ∧
      extIncidenceInt G P =
        extIncidenceInt G P₁ + extIncidenceInt G P₂ - extIncidenceInt G {u} := by
  classical
  obtain ⟨huP, x₀, hx₀P, y₀, hy₀P, hxy₀, hux₀, huy₀⟩ := isPathInterior_iff.mp hu
  obtain ⟨n, hn, ⟨e⟩⟩ := isInducedPath_iff.mp hP
  let iu := e.symm ⟨u, huP⟩
  let ia := e.symm ⟨a, haP⟩
  have hiu_not_ext : ¬ (iu.val = 0 ∨ iu.val + 1 = n) := by
    intro h
    have hdeg := (pathGraph_extremity_iff hn iu).mpr h
    have hx' : (pathGraph n).Adj iu (e.symm ⟨x₀, hx₀P⟩) := (e.symm.map_rel_iff).mpr hux₀
    have hy' : (pathGraph n).Adj iu (e.symm ⟨y₀, hy₀P⟩) := (e.symm.map_rel_iff).mpr huy₀
    exact hxy₀ (congrArg Subtype.val (e.symm.injective (hdeg _ _ hx' hy')))
  have hiu_gt : 0 < iu.val := by omega
  have hiu_lt : iu.val + 1 < n := by omega
  -- Possibly reverse `e` so that `ia.val = iu.val - 1` (i.e. `a` is on the left side `0 .. iu`)
  have hex_oriented : ∃ e' : pathGraph n ≃g G.induce (P : Set V),
      let k := (e'.symm ⟨u, huP⟩).val
      0 < k ∧ k + 1 < n ∧ (e'.symm ⟨a, haP⟩).val + 1 = k := by
    have hadj_ia : (pathGraph n).Adj iu ia := (e.symm.map_rel_iff).mpr hua
    rw [pathGraph_adj] at hadj_ia
    rcases hadj_ia with hleft | hright
    · refine ⟨(pathGraphRevIso n).trans e, ?_⟩
      dsimp only
      have hk : (((pathGraphRevIso n).trans e).symm ⟨u, huP⟩).val = n - 1 - iu.val := by
        have h1 : ((pathGraphRevIso n).trans e).symm ⟨u, huP⟩ = Fin.rev iu := rfl
        rw [h1, Fin.val_rev]
        omega
      have ha' : (((pathGraphRevIso n).trans e).symm ⟨a, haP⟩).val = n - 1 - ia.val := by
        have h1 : ((pathGraphRevIso n).trans e).symm ⟨a, haP⟩ = Fin.rev ia := rfl
        rw [h1, Fin.val_rev]
        omega
      rw [hk, ha']; omega
    · refine ⟨e, ?_⟩
      dsimp only [iu, ia] at hright hiu_gt hiu_lt ⊢
      omega
  obtain ⟨e', hk_gt, hk_lt, ha_left⟩ := hex_oriented
  let k := (e'.symm ⟨u, huP⟩).val
  have he'k : e' ⟨k, by omega⟩ = ⟨u, huP⟩ := by
    have : (⟨k, by omega⟩ : Fin n) = e'.symm ⟨u, huP⟩ := Fin.ext rfl
    rw [this, e'.apply_symm_apply]
  have he'a : e' ⟨k - 1, by omega⟩ = ⟨a, haP⟩ := by
    have : (⟨k - 1, by omega⟩ : Fin n) = e'.symm ⟨a, haP⟩ := Fin.ext (by dsimp only; omega)
    rw [this, e'.apply_symm_apply]
  let P₁ : Finset V := (Finset.univ : Finset (Fin (k + 1))).image fun j ↦ (e' ⟨j.val, by omega⟩).1
  let P₂ : Finset V :=
    (Finset.univ : Finset (Fin (n - k))).image fun j ↦ (e' ⟨k + j.val, by omega⟩).1
  have hmem1 : ∀ x : V, x ∈ P₁ ↔ ∃ (h : x ∈ P), (e'.symm ⟨x, h⟩).val ≤ k := by
    intro x
    simp only [P₁, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨(e' ⟨j.val, by omega⟩).2, ?_⟩
      rw [show (⟨(e' ⟨j.val, by omega⟩).1, (e' ⟨j.val, by omega⟩).2⟩ : (P : Set V)) =
        e' ⟨j.val, by omega⟩ from Subtype.ext rfl, e'.symm_apply_apply]
      dsimp only
      omega
    · rintro ⟨hxP, hle⟩
      refine ⟨⟨(e'.symm ⟨x, hxP⟩).val, by omega⟩, ?_⟩
      have : (⟨(e'.symm ⟨x, hxP⟩).val, by omega⟩ : Fin n) = e'.symm ⟨x, hxP⟩ := Fin.ext rfl
      rw [this, e'.apply_symm_apply]
  have hmem2 : ∀ x : V, x ∈ P₂ ↔ ∃ (h : x ∈ P), k ≤ (e'.symm ⟨x, h⟩).val := by
    intro x
    simp only [P₂, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨(e' ⟨k + j.val, by omega⟩).2, ?_⟩
      rw [show (⟨(e' ⟨k + j.val, by omega⟩).1, (e' ⟨k + j.val, by omega⟩).2⟩ : (P : Set V)) =
        e' ⟨k + j.val, by omega⟩ from Subtype.ext rfl, e'.symm_apply_apply]
      dsimp only
      omega
    · rintro ⟨hxP, hge⟩
      refine ⟨⟨(e'.symm ⟨x, hxP⟩).val - k, by omega⟩, ?_⟩
      have : (⟨k + ((e'.symm ⟨x, hxP⟩).val - k), by omega⟩ : Fin n) = e'.symm ⟨x, hxP⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [this, e'.apply_symm_apply]
  have hP₁_iso : pathGraph (k + 1) ≃g G.induce (P₁ : Set V) :=
    { toFun := fun j ↦ ⟨(e' ⟨j.val, by omega⟩).1,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      invFun := fun x ↦ ⟨(e'.symm ⟨x.1, ((hmem1 x.1).mp x.2).1⟩).val,
        by have := ((hmem1 x.1).mp x.2).2; omega⟩
      left_inv := fun j ↦ by
        apply Fin.ext
        dsimp only
        have hsym : e'.symm (e' ⟨j.val, by omega⟩) = ⟨j.val, by omega⟩ := e'.symm_apply_apply _
        exact congrArg Fin.val hsym
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hxP : x ∈ P := ((hmem1 x).mp hx).1
        have : (⟨(e'.symm ⟨x, hxP⟩).val, by omega⟩ : Fin n) = e'.symm ⟨x, hxP⟩ := Fin.ext rfl
        rw [this, e'.apply_symm_apply]
      map_rel_iff' := @fun j₁ j₂ ↦ by
        have hrel := e'.map_rel_iff (a := ⟨j₁.val, by omega⟩) (b := ⟨j₂.val, by omega⟩)
        simpa [pathGraph_adj] using hrel }
  have hP₂_iso : pathGraph (n - k) ≃g G.induce (P₂ : Set V) :=
    { toFun := fun j ↦ ⟨(e' ⟨k + j.val, by omega⟩).1,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      invFun := fun x ↦ ⟨(e'.symm ⟨x.1, ((hmem2 x.1).mp x.2).1⟩).val - k,
        by have := (e'.symm ⟨x.1, ((hmem2 x.1).mp x.2).1⟩).isLt; omega⟩
      left_inv := fun j ↦ by
        apply Fin.ext
        dsimp only
        rw [show (⟨(e' ⟨k + j.val, by omega⟩).1, _⟩ : (P : Set V)) =
          e' ⟨k + j.val, by omega⟩ from Subtype.ext rfl, e'.symm_apply_apply]
        dsimp only
        omega
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hxP : x ∈ P := ((hmem2 x).mp hx).1
        have hge : k ≤ (e'.symm ⟨x, hxP⟩).val := ((hmem2 x).mp hx).2
        have : (⟨k + ((e'.symm ⟨x, hxP⟩).val - k), by omega⟩ : Fin n) = e'.symm ⟨x, hxP⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [this, e'.apply_symm_apply]
      map_rel_iff' := @fun j₁ j₂ ↦ by
        have hrel := e'.map_rel_iff (a := ⟨k + j₁.val, by omega⟩) (b := ⟨k + j₂.val, by omega⟩)
        simp only [pathGraph_adj] at hrel ⊢
        exact ⟨fun h ↦ by have := hrel.mp h; omega, fun h ↦ hrel.mpr (by omega)⟩ }
  have hP₁ : IsInducedPath G P₁ := isInducedPath_iff.mpr ⟨k + 1, by omega, ⟨hP₁_iso⟩⟩
  have hP₂ : IsInducedPath G P₂ := isInducedPath_iff.mpr ⟨n - k, by omega, ⟨hP₂_iso⟩⟩
  have hunion : P₁ ∪ P₂ = P := by
    ext x
    rw [Finset.mem_union, hmem1, hmem2]
    constructor
    · rintro (⟨hxP, _⟩ | ⟨hxP, _⟩) <;> exact hxP
    · intro hxP
      by_cases hle : (e'.symm ⟨x, hxP⟩).val ≤ k
      · exact Or.inl ⟨hxP, hle⟩
      · exact Or.inr ⟨hxP, by omega⟩
  have hinter : P₁ ∩ P₂ = {u} := by
    ext x
    rw [Finset.mem_inter, hmem1, hmem2, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxP, hle⟩, ⟨_, hge⟩⟩
      have hidx : e'.symm ⟨x, hxP⟩ = e'.symm ⟨u, huP⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (e'.symm.injective hidx)
    · rintro rfl
      exact ⟨⟨huP, le_rfl⟩, ⟨huP, le_rfl⟩⟩
  have hu1 : u ∈ P₁ := (hmem1 u).mpr ⟨huP, le_rfl⟩
  have hu2 : u ∈ P₂ := (hmem2 u).mpr ⟨huP, le_rfl⟩
  have ha1 : a ∈ P₁ := (hmem1 a).mpr ⟨haP, by omega⟩
  have hP₁_ne : P₁ ≠ {u} := by
    intro h
    have : a = u := Finset.mem_singleton.mp (h ▸ ha1)
    exact hua.ne this.symm
  have hP₂_ne : P₂ ≠ {u} := by
    intro h
    let b := (e' ⟨k + 1, by omega⟩).1
    have hb2 : b ∈ P₂ := Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
    have hbu : b = u := Finset.mem_singleton.mp (h ▸ hb2)
    have hidx : (⟨k + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
      e'.injective (Subtype.ext (hbu.trans (congrArg Subtype.val he'k).symm))
    have := congrArg Fin.val hidx
    dsimp only at this; omega
  have hext1 : IsPathExtremity G P₁ u := by
    rw [isPathExtremity_iff]
    refine ⟨hu1, fun x hx y hy hux huy ↦ ?_⟩
    obtain ⟨hxP, hxle⟩ := (hmem1 x).mp hx
    obtain ⟨hyP, hyle⟩ := (hmem1 y).mp hy
    have hux' : (pathGraph n).Adj (e'.symm ⟨u, huP⟩) (e'.symm ⟨x, hxP⟩) :=
      (e'.symm.map_rel_iff).mpr hux
    have huy' : (pathGraph n).Adj (e'.symm ⟨u, huP⟩) (e'.symm ⟨y, hyP⟩) :=
      (e'.symm.map_rel_iff).mpr huy
    rw [pathGraph_adj] at hux' huy'
    have hxy : e'.symm ⟨x, hxP⟩ = e'.symm ⟨y, hyP⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (e'.symm.injective hxy)
  have hext2 : IsPathExtremity G P₂ u := by
    rw [isPathExtremity_iff]
    refine ⟨hu2, fun x hx y hy hux huy ↦ ?_⟩
    obtain ⟨hxP, hxge⟩ := (hmem2 x).mp hx
    obtain ⟨hyP, hyge⟩ := (hmem2 y).mp hy
    have hux' : (pathGraph n).Adj (e'.symm ⟨u, huP⟩) (e'.symm ⟨x, hxP⟩) :=
      (e'.symm.map_rel_iff).mpr hux
    have huy' : (pathGraph n).Adj (e'.symm ⟨u, huP⟩) (e'.symm ⟨y, hyP⟩) :=
      (e'.symm.map_rel_iff).mpr huy
    rw [pathGraph_adj] at hux' huy'
    have hxy : e'.symm ⟨x, hxP⟩ = e'.symm ⟨y, hyP⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (e'.symm.injective hxy)
  have hnocross : ∀ x ∈ P₁, x ≠ u → ∀ y ∈ P₂, y ≠ u → x ≠ y ∧ ¬ G.Adj x y := by
    intro x hx1 hxu y hy2 hyu
    obtain ⟨hxP, hxle⟩ := (hmem1 x).mp hx1
    obtain ⟨hyP, hyge⟩ := (hmem2 y).mp hy2
    have hxlt : (e'.symm ⟨x, hxP⟩).val < k := by
      by_contra h
      have heq : e'.symm ⟨x, hxP⟩ = e'.symm ⟨u, huP⟩ := Fin.ext (by omega)
      exact hxu (congrArg Subtype.val (e'.symm.injective heq))
    have hygt : k < (e'.symm ⟨y, hyP⟩).val := by
      by_contra h
      have heq : e'.symm ⟨y, hyP⟩ = e'.symm ⟨u, huP⟩ := Fin.ext (by omega)
      exact hyu (congrArg Subtype.val (e'.symm.injective heq))
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · subst hxy; omega
    · have hadj' : (pathGraph n).Adj (e'.symm ⟨x, hxP⟩) (e'.symm ⟨y, hyP⟩) :=
        (e'.symm.map_rel_iff).mpr hxy
      rw [pathGraph_adj] at hadj'
      omega
  have hinc : extIncidenceInt G P =
      extIncidenceInt G P₁ + extIncidenceInt G P₂ - extIncidenceInt G {u} := by
    funext idx
    simp only [Pi.sub_apply, Pi.add_apply]
    cases idx with
    | inl x =>
      rw [extIncidenceInt_inl, extIncidenceInt_inl, extIncidenceInt_inl, extIncidenceInt_inl]
      have hx_or : x ∈ P ↔ x ∈ P₁ ∨ x ∈ P₂ := by rw [← hunion, Finset.mem_union]
      have hx_and : x ∈ P₁ ∧ x ∈ P₂ ↔ x = u := by
        rw [← Finset.mem_inter, hinter, Finset.mem_singleton]
      by_cases h1 : x ∈ P₁ <;> by_cases h2 : x ∈ P₂
      · have hxu : x = u := hx_and.mp ⟨h1, h2⟩
        subst hxu
        simp [h1, h2, hx_or.mpr (Or.inl h1)]
      · have hxu : x ≠ u := fun h ↦ h2 (hx_and.mpr h).2
        simp [h1, h2, hx_or.mpr (Or.inl h1), hxu]
      · have hxu : x ≠ u := fun h ↦ h1 (hx_and.mpr h).1
        simp [h1, h2, hx_or.mpr (Or.inr h2), hxu]
      · have hxu : x ≠ u := fun h ↦ h1 (hx_and.mpr h).1
        have hxP : x ∉ P := fun h ↦ (hx_or.mp h).elim h1 h2
        simp [h1, h2, hxP, hxu]
    | inr e =>
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hsing0 : extIncidenceInt G {u} (.inr ⟨s(x, y), he⟩) = 0 :=
          extIncidenceInt_inr_of_notMem G fun h ↦
            G.ne_of_adj he ((Finset.mem_singleton.mp (h x (Sym2.mem_mk_left x y))).trans
              (Finset.mem_singleton.mp (h y (Sym2.mem_mk_right x y))).symm)
        rw [hsing0, sub_zero]
        have hall_iff : ∀ S : Finset V, (∀ z ∈ s(x, y), z ∈ S) ↔ x ∈ S ∧ y ∈ S := fun S ↦ by
          simp only [Sym2.mem_iff]
          exact ⟨fun h ↦ ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩,
            fun ⟨hx, hy⟩ z hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
        have hnot_both : ¬ ((x ∈ P₁ ∧ y ∈ P₁) ∧ (x ∈ P₂ ∧ y ∈ P₂)) := by
          rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩
          have hxu : x = u := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩)
          have hyu : y = u := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hy1, hy2⟩)
          exact G.ne_of_adj he (hxu.trans hyu.symm)
        have hP_iff : (x ∈ P ∧ y ∈ P) ↔ (x ∈ P₁ ∧ y ∈ P₁) ∨ (x ∈ P₂ ∧ y ∈ P₂) := by
          constructor
          · rintro ⟨hxP, hyP⟩
            rw [← hunion, Finset.mem_union] at hxP hyP
            rcases hxP with hx1 | hx2 <;> rcases hyP with hy1 | hy2
            · exact Or.inl ⟨hx1, hy1⟩
            · by_cases hxu : x = u
              · exact Or.inr ⟨hxu ▸ hu2, hy2⟩
              · by_cases hyu : y = u
                · exact Or.inl ⟨hx1, hyu ▸ hu1⟩
                · exact absurd he (hnocross x hx1 hxu y hy2 hyu).2
            · by_cases hxu : x = u
              · exact Or.inl ⟨hxu ▸ hu1, hy1⟩
              · by_cases hyu : y = u
                · exact Or.inr ⟨hx2, hyu ▸ hu2⟩
                · exact absurd he.symm (hnocross y hy1 hyu x hx2 hxu).2
            · exact Or.inr ⟨hx2, hy2⟩
          · rintro (⟨hx1, hy1⟩ | ⟨hx2, hy2⟩)
            · exact ⟨hunion ▸ Finset.mem_union_left _ hx1, hunion ▸ Finset.mem_union_left _ hy1⟩
            · exact ⟨hunion ▸ Finset.mem_union_right _ hx2, hunion ▸ Finset.mem_union_right _ hy2⟩
        by_cases h1 : x ∈ P₁ ∧ y ∈ P₁
        · have h2 : ¬ (x ∈ P₂ ∧ y ∈ P₂) := fun h2 ↦ hnot_both ⟨h1, h2⟩
          rw [extIncidenceInt_inr_of_mem G ((hall_iff P).mpr (hP_iff.mpr (Or.inl h1))),
            extIncidenceInt_inr_of_mem G ((hall_iff P₁).mpr h1),
            extIncidenceInt_inr_of_notMem G (mt (hall_iff P₂).mp h2), add_zero]
        · by_cases h2 : x ∈ P₂ ∧ y ∈ P₂
          · rw [extIncidenceInt_inr_of_mem G ((hall_iff P).mpr (hP_iff.mpr (Or.inr h2))),
              extIncidenceInt_inr_of_notMem G (mt (hall_iff P₁).mp h1),
              extIncidenceInt_inr_of_mem G ((hall_iff P₂).mpr h2), zero_add]
          · have hP0 : ¬ (x ∈ P ∧ y ∈ P) := fun h ↦ (hP_iff.mp h).elim h1 h2
            rw [extIncidenceInt_inr_of_notMem G (mt (hall_iff P).mp hP0),
              extIncidenceInt_inr_of_notMem G (mt (hall_iff P₁).mp h1),
              extIncidenceInt_inr_of_notMem G (mt (hall_iff P₂).mp h2), add_zero]
  exact ⟨P₁, P₂, hP₁, hP₂, hunion, hinter, hext1, hext2, ha1, hP₁_ne, hP₂_ne, hnocross, hinc⟩

/-- Attaching a vertex `v ∉ P` adjacent to a unique vertex `u ∈ P` which is an extremity of an
induced path `P` produces an induced path `insert v P`. -/
theorem isInducedPath_insert_of_unique_neighbor_extremity {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : Finset V} (hP : IsInducedPath G P) {v u : V}
    (hvP : v ∉ P) (hu : IsPathExtremity G P u) (hvu : G.Adj v u)
    (huniq : ∀ w ∈ P, G.Adj v w → w = u) :
    IsInducedPath G (insert v P) := by
  obtain ⟨n, hn, e, he0⟩ := hP.exists_iso_zero_of_isPathExtremity hu
  refine isInducedPath_iff.mpr ⟨n + 1, by omega, ⟨?_⟩⟩
  refine
    { toFun := fun i ↦
        if hi : i.val = 0 then ⟨v, Finset.mem_insert_self v P⟩
        else ⟨(e ⟨i.val - 1, by omega⟩).1, Finset.mem_insert_of_mem (e ⟨i.val - 1, by omega⟩).2⟩
      invFun := fun x ↦
        if hx : x.1 = v then ⟨0, by omega⟩
        else ⟨(e.symm ⟨x.1, by
            rcases Finset.mem_insert.mp x.2 with h | h
            · exact absurd h hx
            · exact h⟩).val + 1, by omega⟩
      left_inv := fun i ↦ by
        apply Fin.ext
        by_cases hi : i.val = 0
        · simp [hi]
        · simp only [hi, dite_false]
          have hne : (e ⟨i.val - 1, by omega⟩).1 ≠ v := fun h ↦
            hvP (h ▸ (e ⟨i.val - 1, by omega⟩).2)
          simp only [hne, dite_false]
          rw [show (⟨(e ⟨i.val - 1, by omega⟩).1, _⟩ : (P : Set V)) =
            e ⟨i.val - 1, by omega⟩ from Subtype.ext rfl, e.symm_apply_apply]
          dsimp only
          omega
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        by_cases hxv : x = v
        · simp [hxv]
        · simp only [hxv, dite_false]
          have hxP : x ∈ P := (Finset.mem_insert.mp hx).resolve_left hxv
          have hne : (e.symm ⟨x, hxP⟩).val + 1 ≠ 0 := by omega
          simp only [hne, dite_false, Nat.add_sub_cancel]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxP⟩)
      map_rel_iff' := @fun i j ↦ by
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · simp only [Equiv.coe_fn_mk, hi, hj, dite_true, pathGraph_adj]
          simp
        · simp only [Equiv.coe_fn_mk, hi, hj, dite_true, dite_false]
          constructor
          · intro hadj
            have hEq : (e ⟨j.val - 1, by omega⟩).1 = u :=
              huniq _ (e ⟨j.val - 1, by omega⟩).2 hadj
            have hj0 : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ :=
              e.injective (Subtype.ext (hEq.trans (congrArg Subtype.val he0).symm))
            have := congrArg Fin.val hj0
            dsimp only at this
            rw [pathGraph_adj]; omega
          · intro hp
            rw [pathGraph_adj] at hp
            have hj1 : (⟨j.val - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
            change G.Adj v (e ⟨j.val - 1, by omega⟩).1
            rw [hj1, he0]
            exact hvu
        · simp only [Equiv.coe_fn_mk, hi, hj, dite_true, dite_false]
          constructor
          · intro hadj
            have hEq : (e ⟨i.val - 1, by omega⟩).1 = u :=
              huniq _ (e ⟨i.val - 1, by omega⟩).2 hadj.symm
            have hi0 : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ :=
              e.injective (Subtype.ext (hEq.trans (congrArg Subtype.val he0).symm))
            have := congrArg Fin.val hi0
            dsimp only at this
            rw [pathGraph_adj]; omega
          · intro hp
            rw [pathGraph_adj] at hp
            have hi1 : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
            change G.Adj (e ⟨i.val - 1, by omega⟩).1 v
            rw [hi1, he0]
            exact hvu.symm
        · simp only [Equiv.coe_fn_mk, hi, hj, dite_false]
          have hrel := e.map_rel_iff (a := ⟨i.val - 1, by omega⟩) (b := ⟨j.val - 1, by omega⟩)
          simp only [pathGraph_adj] at hrel ⊢
          exact ⟨fun h ↦ by have := hrel.mp h; omega, fun h ↦ hrel.mpr (by omega)⟩ }

/-- Erasing an extremity `v` from an induced path `P ≠ {v}` yields an induced path `P.erase v`
in which the unique neighbor `u` of `v` in `P` is an extremity. -/
theorem isInducedPath_erase_extremity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} (hP : IsInducedPath G P) {v u : V} (hv : IsPathExtremity G P v)
    (huP : u ∈ P) (hvu : G.Adj v u) :
    IsInducedPath G (P.erase v) ∧ IsPathExtremity G (P.erase v) u := by
  obtain ⟨hvP, _⟩ := isPathExtremity_iff.mp hv
  obtain ⟨n, hn, e, he0⟩ := hP.exists_iso_zero_of_isPathExtremity hv
  have hne : P ≠ {v} := fun h ↦ hvu.ne (Finset.mem_singleton.mp (h ▸ huP)).symm
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    apply hne
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      have hi : e.symm ⟨x, hx⟩ = ⟨0, hn⟩ := Subsingleton.elim _ _
      have hx' := e.apply_symm_apply ⟨x, hx⟩
      rw [hi, he0] at hx'
      exact congrArg Subtype.val hx'.symm
    · rintro rfl; exact hvP
  have hmem_erase : ∀ x : V, x ∈ P.erase v ↔ ∃ (h : x ∈ P), 0 < (e.symm ⟨x, h⟩).val := by
    intro x
    rw [Finset.mem_erase]
    constructor
    · rintro ⟨hxv, hxP⟩
      refine ⟨hxP, ?_⟩
      by_contra h0
      have hi : e.symm ⟨x, hxP⟩ = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
      have hx' := e.apply_symm_apply ⟨x, hxP⟩
      rw [hi, he0] at hx'
      exact hxv (congrArg Subtype.val hx'.symm)
    · rintro ⟨hxP, hpos⟩
      refine ⟨fun hxv ↦ ?_, hxP⟩
      subst hxv
      have hi : e.symm ⟨x, hxP⟩ = ⟨0, hn⟩ := e.injective (by rw [e.apply_symm_apply, he0])
      have := congrArg Fin.val hi
      dsimp only at this; omega
  let e' : pathGraph (n - 1) ≃g G.induce (P.erase v : Set V) :=
    { toFun := fun i ↦ ⟨(e ⟨i.val + 1, by omega⟩).1, (hmem_erase _).mpr
        ⟨(e ⟨i.val + 1, by omega⟩).2, by
          rw [show (⟨(e ⟨i.val + 1, by omega⟩).1, (e ⟨i.val + 1, by omega⟩).2⟩ : (P : Set V)) =
            e ⟨i.val + 1, by omega⟩ from Subtype.ext rfl, e.symm_apply_apply]
          dsimp only; omega⟩⟩
      invFun := fun x ↦ ⟨(e.symm ⟨x.1, ((hmem_erase x.1).mp x.2).1⟩).val - 1,
        by have := (e.symm ⟨x.1, ((hmem_erase x.1).mp x.2).1⟩).isLt; omega⟩
      left_inv := fun i ↦ by
        apply Fin.ext
        dsimp only
        rw [show (⟨(e ⟨i.val + 1, by omega⟩).1, _⟩ : (P : Set V)) =
          e ⟨i.val + 1, by omega⟩ from Subtype.ext rfl, e.symm_apply_apply]
        dsimp only; omega
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        dsimp only
        have hxP := ((hmem_erase x).mp hx).1
        have hpos := ((hmem_erase x).mp hx).2
        have : (⟨(e.symm ⟨x, hxP⟩).val - 1 + 1, by omega⟩ : Fin n) = e.symm ⟨x, hxP⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [this, e.apply_symm_apply]
      map_rel_iff' := @fun i j ↦ by
        have hrel := e.map_rel_iff (a := ⟨i.val + 1, by omega⟩) (b := ⟨j.val + 1, by omega⟩)
        simp only [pathGraph_adj] at hrel ⊢
        exact ⟨fun h ↦ by have := hrel.mp h; omega, fun h ↦ hrel.mpr (by omega)⟩ }
  refine ⟨isInducedPath_iff.mpr ⟨n - 1, by omega, ⟨e'⟩⟩, ?_⟩
  have hu_mem : u ∈ P.erase v := Finset.mem_erase.mpr ⟨hvu.ne.symm, huP⟩
  rw [isPathExtremity_iff]
  refine ⟨hu_mem, fun a ha b hb hua hub ↦ ?_⟩
  have haP := (Finset.mem_erase.mp ha).2
  have hbP := (Finset.mem_erase.mp hb).2
  have hiu : (e.symm ⟨u, huP⟩).val = 1 := by
    have hadj : (pathGraph n).Adj (e.symm ⟨v, hvP⟩) (e.symm ⟨u, huP⟩) :=
      (e.symm.map_rel_iff (a := ⟨v, hvP⟩) (b := ⟨u, huP⟩)).mpr hvu
    have h0 : e.symm ⟨v, hvP⟩ = ⟨0, hn⟩ := e.injective (by rw [e.apply_symm_apply, he0])
    rw [h0, pathGraph_adj] at hadj
    dsimp only at hadj
    omega
  have ha' : (pathGraph n).Adj (e.symm ⟨u, huP⟩) (e.symm ⟨a, haP⟩) := (e.symm.map_rel_iff).mpr hua
  have hb' : (pathGraph n).Adj (e.symm ⟨u, huP⟩) (e.symm ⟨b, hbP⟩) := (e.symm.map_rel_iff).mpr hub
  have hapos := ((hmem_erase a).mp ha).2
  have hbpos := ((hmem_erase b).mp hb).2
  rw [pathGraph_adj, hiu] at ha' hb'
  have hab : e.symm ⟨a, haP⟩ = e.symm ⟨b, hbP⟩ := Fin.ext (by omega)
  exact congrArg Subtype.val (e.symm.injective hab)

/-- Gluing two induced paths `P₁, P₂` sharing a common extremity `u` with `(P₁ \ {u})` and
`(P₂ \ {u})` disjoint and having no cross-edges yields an induced path `P₁ ∪ P₂` with
`ξ^{P₁ ∪ P₂} = ξ^{P₁} + ξ^{P₂} - ξ^{{u}}`. -/
theorem isInducedPath_union_of_common_extremity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P₁ P₂ : Finset V} (hP₁ : IsInducedPath G P₁) (hP₂ : IsInducedPath G P₂)
    {u : V} (hu₁ : IsPathExtremity G P₁ u) (hu₂ : IsPathExtremity G P₂ u)
    (hdisj : ∀ x ∈ P₁, x ≠ u → ∀ y ∈ P₂, y ≠ u → x ≠ y ∧ ¬ G.Adj x y) :
    IsInducedPath G (P₁ ∪ P₂) ∧
    extIncidenceInt G (P₁ ∪ P₂) =
      extIncidenceInt G P₁ + extIncidenceInt G P₂ - extIncidenceInt G {u} := by
  classical
  obtain ⟨hu₁P, _⟩ := isPathExtremity_iff.mp hu₁
  obtain ⟨hu₂P, _⟩ := isPathExtremity_iff.mp hu₂
  obtain ⟨n₁, hn₁, e₁, he₁0⟩ := hP₁.exists_iso_zero_of_isPathExtremity hu₁
  obtain ⟨n₂, hn₂, e₂, he₂0⟩ := hP₂.exists_iso_zero_of_isPathExtremity hu₂
  -- Reverse `e₁` so `u` sits at index `n₁ - 1`
  let f₁ : pathGraph n₁ ≃g G.induce (P₁ : Set V) := (pathGraphRevIso n₁).trans e₁
  have hf₁_last : f₁ ⟨n₁ - 1, by omega⟩ = ⟨u, hu₁P⟩ := by
    have hrev : Fin.rev (⟨n₁ - 1, by omega⟩ : Fin n₁) = ⟨0, hn₁⟩ := by
      apply Fin.ext; simp [Fin.val_rev]; omega
    simpa [f₁, pathGraphRevIso, hrev] using he₁0
  have h1_lt_ne : ∀ (i : Fin n₁), i.val < n₁ - 1 → (f₁ i).1 ≠ u := by
    intro i hi h
    have heq := f₁.injective (Subtype.ext (h.trans (congrArg Subtype.val hf₁_last).symm))
    have := congrArg Fin.val heq; dsimp only at this; omega
  have h2_gt_ne : ∀ (j : Fin n₂), 0 < j.val → (e₂ j).1 ≠ u := by
    intro j hj h
    have heq := e₂.injective (Subtype.ext (h.trans (congrArg Subtype.val he₂0).symm))
    have := congrArg Fin.val heq; dsimp only at this; omega
  let N := n₁ + n₂ - 1
  have hN : 0 < N := by omega
  let toF (t : Fin N) : (P₁ ∪ P₂ : Finset V) :=
    if ht : t.val < n₁ then
      ⟨(f₁ ⟨t.val, ht⟩).1, Finset.mem_union_left P₂ (f₁ ⟨t.val, ht⟩).2⟩
    else
      ⟨(e₂ ⟨t.val - (n₁ - 1), by omega⟩).1,
        Finset.mem_union_right P₁ (e₂ ⟨t.val - (n₁ - 1), by omega⟩).2⟩
  let invF (x : (P₁ ∪ P₂ : Finset V)) : Fin N :=
    if hx : x.1 ∈ P₁ then
      ⟨(f₁.symm ⟨x.1, hx⟩).val, by have := (f₁.symm ⟨x.1, hx⟩).isLt; omega⟩
    else
      have hx2 : x.1 ∈ P₂ := (Finset.mem_union.mp x.2).resolve_left hx
      ⟨(n₁ - 1) + (e₂.symm ⟨x.1, hx2⟩).val, by
        have := (e₂.symm ⟨x.1, hx2⟩).isLt; omega⟩
  have hiso : pathGraph N ≃g G.induce (P₁ ∪ P₂ : Finset V) :=
    { toFun := toF
      invFun := invF
      left_inv := fun t ↦ by
        apply Fin.ext
        by_cases ht : t.val < n₁
        · simp only [toF, ht, dite_true, invF]
          simp
        · simp only [toF, ht, dite_false, invF]
          have hpos : 0 < t.val - (n₁ - 1) := by omega
          have hne_u : (e₂ ⟨t.val - (n₁ - 1), by omega⟩).1 ≠ u := h2_gt_ne _ hpos
          have hnot1 : (e₂ ⟨t.val - (n₁ - 1), by omega⟩).1 ∉ P₁ := fun h1 ↦
            (hdisj _ h1 hne_u _ (e₂ ⟨t.val - (n₁ - 1), by omega⟩).2 hne_u).1 rfl
          simp only [hnot1, dite_false]
          rw [show (⟨(e₂ ⟨t.val - (n₁ - 1), by omega⟩).1, _⟩ : (P₂ : Set V)) =
            e₂ ⟨t.val - (n₁ - 1), by omega⟩ from Subtype.ext rfl, e₂.symm_apply_apply]
          dsimp only; omega
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        by_cases hx1 : x ∈ P₁
        · simp only [invF, hx1, dite_true, toF]
          have hlt : (f₁.symm ⟨x, hx1⟩).val < n₁ := (f₁.symm ⟨x, hx1⟩).isLt
          simp only [hlt, dite_true]
          exact congrArg Subtype.val (f₁.apply_symm_apply ⟨x, hx1⟩)
        · simp only [invF, hx1, dite_false, toF]
          have hx2 : x ∈ P₂ := (Finset.mem_union.mp hx).resolve_left hx1
          have hxu : x ≠ u := fun h ↦ hx1 (h ▸ hu₁P)
          have hpos : 0 < (e₂.symm ⟨x, hx2⟩).val := by
            by_contra h0
            have heq : e₂.symm ⟨x, hx2⟩ = ⟨0, hn₂⟩ := Fin.ext (by dsimp only; omega)
            have hx' := e₂.apply_symm_apply ⟨x, hx2⟩
            rw [heq, he₂0] at hx'
            exact hxu (congrArg Subtype.val hx'.symm)
          have hnot_lt : ¬ (n₁ - 1) + (e₂.symm ⟨x, hx2⟩).val < n₁ := by omega
          simp only [hnot_lt, dite_false]
          have : (⟨(n₁ - 1) + (e₂.symm ⟨x, hx2⟩).val - (n₁ - 1), by omega⟩ : Fin n₂) =
              e₂.symm ⟨x, hx2⟩ := Fin.ext (by dsimp only; omega)
          rw [this, e₂.apply_symm_apply]
      map_rel_iff' := @fun t₁ t₂ ↦ by
        by_cases h1 : t₁.val < n₁ <;> by_cases h2 : t₂.val < n₁
        · simp only [Equiv.coe_fn_mk, toF, h1, h2, dite_true]
          have hrel := f₁.map_rel_iff (a := ⟨t₁.val, h1⟩) (b := ⟨t₂.val, h2⟩)
          simpa [pathGraph_adj] using hrel
        · simp only [Equiv.coe_fn_mk, toF, h1, h2, dite_true, dite_false]
          have hpos2 : 0 < t₂.val - (n₁ - 1) := by omega
          have hne2 : (e₂ ⟨t₂.val - (n₁ - 1), by omega⟩).1 ≠ u := h2_gt_ne _ hpos2
          by_cases h1_eq : t₁.val = n₁ - 1
          · have hf : f₁ ⟨t₁.val, h1⟩ = ⟨u, hu₁P⟩ := by
              have : (⟨t₁.val, h1⟩ : Fin n₁) = ⟨n₁ - 1, by omega⟩ := Fin.ext h1_eq
              rw [this, hf₁_last]
            change G.Adj (f₁ ⟨t₁.val, h1⟩).1 (e₂ ⟨t₂.val - (n₁ - 1), by omega⟩).1 ↔ _
            rw [hf]
            have hrel := e₂.map_rel_iff (a := ⟨0, hn₂⟩) (b := ⟨t₂.val - (n₁ - 1), by omega⟩)
            rw [he₂0] at hrel
            simp only [pathGraph_adj] at hrel ⊢
            constructor <;> intro h
            · have := hrel.mp h; omega
            · exact hrel.mpr (by omega)
          · have hne1 : (f₁ ⟨t₁.val, h1⟩).1 ≠ u := h1_lt_ne ⟨t₁.val, h1⟩ (by dsimp only; omega)
            have hna : ¬ G.Adj (f₁ ⟨t₁.val, h1⟩).1 (e₂ ⟨t₂.val - (n₁ - 1), by omega⟩).1 :=
              (hdisj _ (f₁ ⟨t₁.val, h1⟩).2 hne1 _ (e₂ ⟨t₂.val - (n₁ - 1), by omega⟩).2 hne2).2
            have hnp : ¬ (pathGraph N).Adj t₁ t₂ := by rw [pathGraph_adj]; omega
            exact ⟨fun h ↦ absurd h hna, fun h ↦ absurd h hnp⟩
        · simp only [Equiv.coe_fn_mk, toF, h1, h2, dite_true, dite_false]
          have hpos1 : 0 < t₁.val - (n₁ - 1) := by omega
          have hne1 : (e₂ ⟨t₁.val - (n₁ - 1), by omega⟩).1 ≠ u := h2_gt_ne _ hpos1
          by_cases h2_eq : t₂.val = n₁ - 1
          · have hf : f₁ ⟨t₂.val, h2⟩ = ⟨u, hu₁P⟩ := by
              have : (⟨t₂.val, h2⟩ : Fin n₁) = ⟨n₁ - 1, by omega⟩ := Fin.ext h2_eq
              rw [this, hf₁_last]
            change G.Adj (e₂ ⟨t₁.val - (n₁ - 1), by omega⟩).1 (f₁ ⟨t₂.val, h2⟩).1 ↔ _
            rw [hf]
            have hrel := e₂.map_rel_iff (a := ⟨t₁.val - (n₁ - 1), by omega⟩) (b := ⟨0, hn₂⟩)
            rw [he₂0] at hrel
            simp only [pathGraph_adj] at hrel ⊢
            constructor <;> intro h
            · have := hrel.mp h; omega
            · exact hrel.mpr (by omega)
          · have hne2 : (f₁ ⟨t₂.val, h2⟩).1 ≠ u := h1_lt_ne ⟨t₂.val, h2⟩ (by dsimp only; omega)
            have hna : ¬ G.Adj (e₂ ⟨t₁.val - (n₁ - 1), by omega⟩).1 (f₁ ⟨t₂.val, h2⟩).1 :=
              fun h ↦ (hdisj _ (f₁ ⟨t₂.val, h2⟩).2 hne2 _
                (e₂ ⟨t₁.val - (n₁ - 1), by omega⟩).2 hne1).2 h.symm
            have hnp : ¬ (pathGraph N).Adj t₁ t₂ := by rw [pathGraph_adj]; omega
            exact ⟨fun h ↦ absurd h hna, fun h ↦ absurd h hnp⟩
        · simp only [Equiv.coe_fn_mk, toF, h1, h2, dite_false]
          have hrel := e₂.map_rel_iff (a := ⟨t₁.val - (n₁ - 1), by omega⟩)
            (b := ⟨t₂.val - (n₁ - 1), by omega⟩)
          simp only [pathGraph_adj] at hrel ⊢
          constructor <;> intro h
          · have := hrel.mp h; omega
          · exact hrel.mpr (by omega) }
  refine ⟨isInducedPath_iff.mpr ⟨N, hN, ⟨hiso⟩⟩, ?_⟩
  -- Prove `ξ^{P₁ ∪ P₂} = ξ^{P₁} + ξ^{P₂} - ξ^{{u}}`
  have hinter : P₁ ∩ P₂ = {u} := by
    ext x
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx1, hx2⟩
      by_contra hxu
      exact (hdisj x hx1 hxu x hx2 hxu).1 rfl
    · rintro rfl; exact ⟨hu₁P, hu₂P⟩
  funext idx
  simp only [Pi.sub_apply, Pi.add_apply]
  cases idx with
  | inl x =>
    rw [extIncidenceInt_inl, extIncidenceInt_inl, extIncidenceInt_inl, extIncidenceInt_inl]
    have hx_and : x ∈ P₁ ∧ x ∈ P₂ ↔ x = u := by
      rw [← Finset.mem_inter, hinter, Finset.mem_singleton]
    by_cases h1 : x ∈ P₁ <;> by_cases h2 : x ∈ P₂
    · have hxu := hx_and.mp ⟨h1, h2⟩
      subst hxu
      simp [h1, h2]
    · have hxu : x ≠ u := fun h ↦ h2 (hx_and.mpr h).2
      simp [h1, h2, hxu]
    · have hxu : x ≠ u := fun h ↦ h1 (hx_and.mpr h).1
      simp [h1, h2, hxu]
    · have hxu : x ≠ u := fun h ↦ h1 (hx_and.mpr h).1
      simp [h1, h2, hxu]
  | inr e =>
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hsing0 : extIncidenceInt G {u} (.inr ⟨s(x, y), he⟩) = 0 :=
        extIncidenceInt_inr_of_notMem G fun h ↦
          G.ne_of_adj he ((Finset.mem_singleton.mp (h x (Sym2.mem_mk_left x y))).trans
            (Finset.mem_singleton.mp (h y (Sym2.mem_mk_right x y))).symm)
      rw [hsing0, sub_zero]
      have hall_iff : ∀ S : Finset V, (∀ z ∈ s(x, y), z ∈ S) ↔ x ∈ S ∧ y ∈ S := fun S ↦ by
        simp only [Sym2.mem_iff]
        exact ⟨fun h ↦ ⟨h x (Or.inl rfl), h y (Or.inr rfl)⟩,
          fun ⟨hx, hy⟩ z hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
      have hnot_both : ¬ ((x ∈ P₁ ∧ y ∈ P₁) ∧ (x ∈ P₂ ∧ y ∈ P₂)) := by
        rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩
        have hxu : x = u := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hx1, hx2⟩)
        have hyu : y = u := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hy1, hy2⟩)
        exact G.ne_of_adj he (hxu.trans hyu.symm)
      have hU_iff : (x ∈ P₁ ∪ P₂ ∧ y ∈ P₁ ∪ P₂) ↔ (x ∈ P₁ ∧ y ∈ P₁) ∨ (x ∈ P₂ ∧ y ∈ P₂) := by
        constructor
        · rintro ⟨hxU, hyU⟩
          rw [Finset.mem_union] at hxU hyU
          rcases hxU with hx1 | hx2 <;> rcases hyU with hy1 | hy2
          · exact Or.inl ⟨hx1, hy1⟩
          · by_cases hxu : x = u
            · exact Or.inr ⟨hxu ▸ hu₂P, hy2⟩
            · by_cases hyu : y = u
              · exact Or.inl ⟨hx1, hyu ▸ hu₁P⟩
              · exact absurd he (hdisj x hx1 hxu y hy2 hyu).2
          · by_cases hxu : x = u
            · exact Or.inl ⟨hxu ▸ hu₁P, hy1⟩
            · by_cases hyu : y = u
              · exact Or.inr ⟨hx2, hyu ▸ hu₂P⟩
              · exact absurd he.symm (hdisj y hy1 hyu x hx2 hxu).2
          · exact Or.inr ⟨hx2, hy2⟩
        · rintro (⟨hx1, hy1⟩ | ⟨hx2, hy2⟩)
          · exact ⟨Finset.mem_union_left _ hx1, Finset.mem_union_left _ hy1⟩
          · exact ⟨Finset.mem_union_right _ hx2, Finset.mem_union_right _ hy2⟩
      by_cases h1 : x ∈ P₁ ∧ y ∈ P₁
      · have h2 : ¬ (x ∈ P₂ ∧ y ∈ P₂) := fun h2 ↦ hnot_both ⟨h1, h2⟩
        rw [extIncidenceInt_inr_of_mem G ((hall_iff _).mpr (hU_iff.mpr (Or.inl h1))),
          extIncidenceInt_inr_of_mem G ((hall_iff P₁).mpr h1),
          extIncidenceInt_inr_of_notMem G (mt (hall_iff P₂).mp h2), add_zero]
      · by_cases h2 : x ∈ P₂ ∧ y ∈ P₂
        · rw [extIncidenceInt_inr_of_mem G ((hall_iff _).mpr (hU_iff.mpr (Or.inr h2))),
            extIncidenceInt_inr_of_notMem G (mt (hall_iff P₁).mp h1),
            extIncidenceInt_inr_of_mem G ((hall_iff P₂).mpr h2), zero_add]
        · have hU0 : ¬ (x ∈ P₁ ∪ P₂ ∧ y ∈ P₁ ∪ P₂) := fun h ↦ (hU_iff.mp h).elim h1 h2
          rw [extIncidenceInt_inr_of_notMem G (mt (hall_iff _).mp hU0),
            extIncidenceInt_inr_of_notMem G (mt (hall_iff P₁).mp h1),
            extIncidenceInt_inr_of_notMem G (mt (hall_iff P₂).mp h2), add_zero]

/-! ### Claim 2.2: Adjacent Neighbors or Induced-Path Union -/

/-- Stronger structural form of **Claim 2.2**: if `P₁, P₂` are induced paths of a chordal graph
sharing an extremity `u` whose neighbors `u₁ ∈ P₁`, `u₂ ∈ P₂` are distinct and non-adjacent, then
`P₁ \ {u}` and `P₂ \ {u}` are disjoint with no edges between them (so `P₁ ∪ P₂` is an induced path
with `ξ^{P₁ ∪ P₂} = ξ^{P₁} + ξ^{P₂} - ξ^{{u}}`). -/
theorem disjoint_no_edges_of_common_extremity_not_adj {V : Type*}
    {G : SimpleGraph V} (hG : G.IsChordal) {P₁ P₂ : Finset V}
    (hP₁ : IsInducedPath G P₁) (hP₂ : IsInducedPath G P₂)
    {u u₁ u₂ : V} (hu₁ : IsPathExtremity G P₁ u) (hu₂ : IsPathExtremity G P₂ u)
    (h1P : u₁ ∈ P₁) (h2P : u₂ ∈ P₂) (h1adj : G.Adj u u₁) (h2adj : G.Adj u u₂)
    (hne : u₁ ≠ u₂) (hnotadj : ¬ G.Adj u₁ u₂) :
    ∀ x ∈ P₁, x ≠ u → ∀ y ∈ P₂, y ≠ u → x ≠ y ∧ ¬ G.Adj x y := by
  classical
  obtain ⟨_, hu₁_uniq⟩ := isPathExtremity_iff.mp hu₁
  obtain ⟨_, hu₂_uniq⟩ := isPathExtremity_iff.mp hu₂
  let S : Finset V := (P₁ ∪ P₂).erase u
  have hu₁S : u₁ ∈ S := Finset.mem_erase.mpr ⟨h1adj.ne.symm, Finset.mem_union_left P₂ h1P⟩
  have hu₂S : u₂ ∈ S := Finset.mem_erase.mpr ⟨h2adj.ne.symm, Finset.mem_union_right P₁ h2P⟩
  -- Every `x ∈ P₁ \ {u}` is reachable from `u₁` in `G[S]`, and every `y ∈ P₂ \ {u}` from `u₂`
  have hreach1 : ∀ x (hx : x ∈ P₁) (hxu : x ≠ u),
      (G.induce (S : Set V)).Reachable ⟨u₁, hu₁S⟩
        ⟨x, Finset.mem_erase.mpr ⟨hxu, Finset.mem_union_left P₂ hx⟩⟩ := by
    intro x hx hxu
    have hT := (isInducedPath_erase_extremity hP₁ hu₁ h1P h1adj).1.isInducedTree
    obtain ⟨p⟩ := (isInducedTree_iff.mp hT).connected
      ⟨u₁, Finset.mem_erase.mpr ⟨h1adj.ne.symm, h1P⟩⟩
      ⟨x, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
    let emb : G.induce (P₁.erase u : Set V) →g G.induce (S : Set V) :=
      ⟨fun z ↦ ⟨z.1, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp z.2).1, Finset.mem_union_left P₂ (Finset.mem_erase.mp z.2).2⟩⟩,
        fun h ↦ h⟩
    exact ⟨p.map emb⟩
  have hreach2 : ∀ y (hy : y ∈ P₂) (hyu : y ≠ u),
      (G.induce (S : Set V)).Reachable
        ⟨y, Finset.mem_erase.mpr ⟨hyu, Finset.mem_union_right P₁ hy⟩⟩ ⟨u₂, hu₂S⟩ := by
    intro y hy hyu
    have hT := (isInducedPath_erase_extremity hP₂ hu₂ h2P h2adj).1.isInducedTree
    obtain ⟨p⟩ := (isInducedTree_iff.mp hT).connected
      ⟨y, Finset.mem_erase.mpr ⟨hyu, hy⟩⟩
      ⟨u₂, Finset.mem_erase.mpr ⟨h2adj.ne.symm, h2P⟩⟩
    let emb : G.induce (P₂.erase u : Set V) →g G.induce (S : Set V) :=
      ⟨fun z ↦ ⟨z.1, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp z.2).1, Finset.mem_union_right P₁ (Finset.mem_erase.mp z.2).2⟩⟩,
        fun h ↦ h⟩
    exact ⟨p.map emb⟩
  -- Suppose for contradiction there is a walk in `G[S]` from `u₁` to `u₂`
  have hnot_reach : ¬ (G.induce (S : Set V)).Reachable ⟨u₁, hu₁S⟩ ⟨u₂, hu₂S⟩ := by
    intro hreach
    have hex_len : ∃ d : ℕ, ∃ q : (G.induce (S : Set V)).Walk ⟨u₁, hu₁S⟩ ⟨u₂, hu₂S⟩,
        q.length = d := by
      obtain ⟨q⟩ := hreach
      exact ⟨q.length, q, rfl⟩
    let d := Nat.find hex_len
    obtain ⟨q, hq_len⟩ := Nat.find_spec hex_len
    have hq_min : ∀ q' : (G.induce (S : Set V)).Walk ⟨u₁, hu₁S⟩ ⟨u₂, hu₂S⟩,
        d ≤ q'.length := fun q' ↦ Nat.find_min' hex_len ⟨q', rfl⟩
    have hd_ge : 2 ≤ d := by
      by_contra hlt
      have : d = 0 ∨ d = 1 := by omega
      rcases this with h0 | h1
      · have hnil : q.Nil := Walk.length_eq_zero_iff.mp (hq_len.trans h0)
        exact hne (congrArg Subtype.val (Walk.Nil.eq hnil))
      · cases q with
        | nil => simp at hq_len; omega
        | cons hstep rest =>
          simp only [Walk.length_cons] at hq_len
          have hnil : rest.Nil := Walk.length_eq_zero_iff.mp (by omega)
          cases rest with
          | nil => exact hnotadj hstep
          | cons _ _ => exact absurd hnil (by simp)
    have hq_path : q.IsPath := by
      by_contra hnp
      have hnd : ¬ q.support.Nodup := fun h ↦ hnp (Walk.IsPath.mk' h)
      have hdup : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ k₂ ≤ q.length ∧ q.getVert k₁ = q.getVert k₂ := by
        rw [List.nodup_iff_injective_getElem] at hnd
        simp only [Function.Injective, not_forall] at hnd
        obtain ⟨idx₁, idx₂, heq, hne⟩ := hnd
        have hlen : q.support.length = q.length + 1 := Walk.length_support q
        have hget : ∀ {x y : (S : Set V)} (r : (G.induce (S : Set V)).Walk x y) {k : ℕ}
            (hk : k < r.support.length), r.support[k]'hk = r.getVert k := by
          intro x y r
          induction r with
          | nil =>
            intro k hk; cases k with
            | zero => rfl
            | succ k' => simp at hk
          | cons _ _ ih =>
            intro k hk; cases k with
            | zero => rfl
            | succ k' => exact ih (by simpa using hk)
        rw [hget q idx₁.isLt, hget q idx₂.isLt] at heq
        have hne_val : idx₁.val ≠ idx₂.val := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact ⟨idx₁.val, idx₂.val, hlt, by omega, heq⟩
        · exact ⟨idx₂.val, idx₁.val, hgt, by omega, heq.symm⟩
      obtain ⟨k₁, k₂, hk12, hk2, hget_eq⟩ := hdup
      let q1 := q.takeUntil (q.getVert k₁) (Walk.getVert_mem_support q k₁)
      obtain ⟨q2, hq2_len⟩ := exists_suffix_walk_from_getVert q hk2
      have hq1_len : q1.length ≤ k₁ := length_takeUntil_getVert_le q k₁
      let q' := q1.append (q2.copy hget_eq.symm rfl)
      have hlt : q'.length < d := by
        rw [Walk.length_append, Walk.length_copy]; omega
      exact not_le_of_gt hlt (hq_min q')
    -- No chord along `q`
    have hq_chordless : ∀ k₁ k₂ : ℕ, k₁ + 2 ≤ k₂ → k₂ ≤ d →
        ¬ G.Adj (q.getVert k₁).1 (q.getVert k₂).1 := by
      intro k₁ k₂ hk12 hk2 hch
      let q1 := q.takeUntil (q.getVert k₁) (Walk.getVert_mem_support q k₁)
      have hq1_len : q1.length ≤ k₁ := length_takeUntil_getVert_le q k₁
      obtain ⟨q2, hq2_len⟩ := exists_suffix_walk_from_getVert q (by omega : k₂ ≤ q.length)
      have hch_ind : (G.induce (S : Set V)).Adj (q.getVert k₁) (q.getVert k₂) := hch
      let q' := q1.append (Walk.cons hch_ind q2)
      have hlt : q'.length < d := by
        rw [Walk.length_append, Walk.length_cons]; omega
      exact not_le_of_gt hlt (hq_min q')
    -- No internal vertex of `q` is adjacent to `u`!
    have hno_u_int : ∀ k : ℕ, 0 < k → k < d → ¬ G.Adj u (q.getVert k).1 := by
      intro k hk0 hkd hadju
      have hkS : (q.getVert k).1 ∈ S := (q.getVert k).2
      have hkU := (Finset.mem_erase.mp hkS).2
      rcases Finset.mem_union.mp hkU with hk1 | hk2
      · have heq : (q.getVert k).1 = u₁ := hu₁_uniq _ hk1 u₁ h1P hadju h1adj
        have hidx : k = 0 := hq_path.getVert_injOn (by simp; omega) (by simp)
          (Subtype.ext (heq.trans (by simp)))
        omega
      · have heq : (q.getVert k).1 = u₂ := hu₂_uniq _ hk2 u₂ h2P hadju h2adj
        have hidx : k = q.length := hq_path.getVert_injOn (by simp; omega) (by simp)
          (Subtype.ext (heq.trans (by simp)))
        omega
    -- Construct the chordless cycle `(u, q.getVert 0, ..., q.getVert d)` of length `d + 2 ≥ 4`!
    let w : Fin (d + 2) → V := fun i ↦
      if hi : i.val = 0 then u else (q.getVert (i.val - 1)).1
    have hw_inj : Function.Injective w := by
      intro i j hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact Fin.ext (hi.trans hj.symm)
      · simp only [w, hi, hj, dite_true, dite_false] at hij
        exact absurd (hij ▸ (q.getVert (j.val - 1)).2) (Finset.notMem_erase u _)
      · simp only [w, hi, hj, dite_true, dite_false] at hij
        exact absurd (hij.symm ▸ (q.getVert (i.val - 1)).2) (Finset.notMem_erase u _)
      · simp only [w, hi, hj, dite_false] at hij
        have hk := hq_path.getVert_injOn (by simp; omega) (by simp; omega) (Subtype.ext hij)
        exact Fin.ext (by omega)
    refine not_isChordal_of_cycle_seq (m := d + 2) (by omega) w hw_inj ?_ ?_ hG
    · intro i
      by_cases hi : i.val = 0
      · have hsucc : (i + ⟨1, by omega⟩).val = 1 := by
          simp [Fin.val_add, hi, Nat.mod_eq_of_lt (by omega : 1 < d + 2)]
        simp only [w, hi, hsucc, dite_true, show ¬ (1 : ℕ) = 0 by omega, dite_false,
          Nat.sub_self, Walk.getVert_zero]
        exact h1adj
      · by_cases hlast : i.val = d + 1
        · have hsucc : (i + ⟨1, by omega⟩).val = 0 := by
            simp [Fin.val_add, hlast]
          simp only [w, hsucc, dite_true, hlast, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
          dsimp only [d]
          rw [← hq_len, Walk.getVert_length]
          exact h2adj.symm
        · have hsucc : (i + ⟨1, by omega⟩).val = i.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.val + 1 < d + 2)]
          simp only [w, hi, hsucc, show ¬ i.val + 1 = 0 by omega, dite_false,
            Nat.add_sub_cancel]
          have hstep := Walk.adj_getVert_succ q (i := i.val - 1) (by omega)
          have hsub : i.val - 1 + 1 = i.val := by omega
          rw [hsub] at hstep
          exact hstep
    · intro i j hne' hne1 hne2
      by_cases hi : i.val = 0
      · have hj0 : j.val ≠ 0 := fun h ↦ hne' (Fin.ext (h.trans hi.symm))
        have hj1 : j.val ≠ 1 := fun h ↦ hne1 (Fin.ext (by
          rw [h]; simp [Fin.val_add, hi, Nat.mod_eq_of_lt (by omega : 1 < d + 2)]))
        have hjd : j.val ≠ d + 1 := fun h ↦ hne2 (Fin.ext (by
          rw [hi]; simp [Fin.val_add, h]))
        simp only [w, hi, hj0, dite_true, dite_false]
        exact hno_u_int (j.val - 1) (by omega) (by omega)
      · by_cases hj : j.val = 0
        · have hi1 : i.val ≠ 1 := fun h ↦ hne2 (Fin.ext (by
            rw [h]; simp [Fin.val_add, hj, Nat.mod_eq_of_lt (by omega : 1 < d + 2)]))
          have hid : i.val ≠ d + 1 := fun h ↦ hne1 (Fin.ext (by
            rw [hj]; simp [Fin.val_add, h]))
          simp only [w, hi, hj, dite_true, dite_false]
          exact fun h ↦ hno_u_int (i.val - 1) (by omega) (by omega) h.symm
        · simp only [w, hi, hj, dite_false]
          have hne_val : i.val ≠ j.val := fun h ↦ hne' (Fin.ext h.symm)
          have hne_succ1 : j.val ≠ i.val + 1 := fun h ↦ hne1 (Fin.ext (by
            rw [h]; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.val + 1 < d + 2)]))
          have hne_succ2 : i.val ≠ j.val + 1 := fun h ↦ hne2 (Fin.ext (by
            rw [h]; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : j.val + 1 < d + 2)]))
          by_cases hlt : i.val < j.val
          · exact hq_chordless (i.val - 1) (j.val - 1) (by omega) (by omega)
          · exact fun h ↦ hq_chordless (j.val - 1) (i.val - 1) (by omega) (by omega) h.symm
  -- Now deduce disjointness and no cross-edges
  intro x hx1 hxu y hy2 hyu
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · subst hxy
    exact hnot_reach ((hreach1 x hx1 hxu).trans (hreach2 x hy2 hyu))
  · have hxy_ind : (G.induce (S : Set V)).Adj
        ⟨x, Finset.mem_erase.mpr ⟨hxu, Finset.mem_union_left P₂ hx1⟩⟩
        ⟨y, Finset.mem_erase.mpr ⟨hyu, Finset.mem_union_right P₁ hy2⟩⟩ := hxy
    exact hnot_reach ((hreach1 x hx1 hxu).trans ((Adj.reachable hxy_ind).trans (hreach2 y hy2 hyu)))

/-- **Claim 2.2** (`claim:adjacentorinducepaths`, `main.tex:460-463`):
Given two induced paths `P₁, P₂` of a chordal graph sharing a common extremity `u` whose neighbor
`u₁` in `P₁` is distinct from its neighbor `u₂` in `P₂`, either `u₁` is adjacent to `u₂` or
`P₁ ∪ P₂` induces a path. -/
theorem adj_or_isInducedPath_union {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsChordal) {P₁ P₂ : Finset V} (hP₁ : IsInducedPath G P₁) (hP₂ : IsInducedPath G P₂)
    {u u₁ u₂ : V} (hu₁ : IsPathExtremity G P₁ u) (hu₂ : IsPathExtremity G P₂ u)
    (h1P : u₁ ∈ P₁) (h2P : u₂ ∈ P₂) (h1adj : G.Adj u u₁) (h2adj : G.Adj u u₂)
    (hne : u₁ ≠ u₂) :
    G.Adj u₁ u₂ ∨ IsInducedPath G (P₁ ∪ P₂) := by
  by_cases hadj : G.Adj u₁ u₂
  · exact Or.inl hadj
  · right
    exact (isInducedPath_union_of_common_extremity hP₁ hP₂ hu₁ hu₂
      (disjoint_no_edges_of_common_extremity_not_adj hG hP₁ hP₂ hu₁ hu₂ h1P h2P h1adj h2adj hne
        hadj)).1

/-! ### Observation 2.3 and Restriction/Lift for `𝒞_P(G)` -/

/-- **Observation 2.3** (`obs:belongcpg`, `main.tex:523-525`):
For every finite simple graph `G` (in particular, every chordal graph) and every induced path `P`
of `G`, the extended incidence vector `ξ^P` belongs to `𝒞_P(G)`. -/
theorem extIncidence_mem_pathCone {V : Type*} [Fintype V] {G : SimpleGraph V} {P : Finset V}
    (hP : IsInducedPath G P) : extIncidence G P ∈ pathCone G := by
  classical
  rw [mem_pathCone_iff]
  refine ⟨fun v ↦ by rcases extIncidence_binary G P (.inl v) with h | h <;> linarith,
    fun e ↦ by rcases extIncidence_binary G P (.inr e) with h | h <;> linarith,
    fun w K hKsub hKcl ↦ ?_⟩
  rw [pathInequalityLHS_eq]
  by_cases hwP : w ∈ P
  · rw [extIncidence_inl_of_mem G hwP, mul_one]
    let SK : Finset V := K.filter fun u ↦ G.Adj w u ∧ u ∈ P
    let SC : Finset V := (commonNeighborsFinset G (insert w (K : Set V))).filter
      fun u ↦ G.Adj w u ∧ u ∈ P
    have hsumK : ∑ u ∈ K, edgeVal (extIncidence G P) w u = (SK.card : ℝ) := by
      have h1 : ∑ u ∈ K, edgeVal (extIncidence G P) w u =
          ∑ u ∈ K, if G.Adj w u ∧ u ∈ P then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [edgeVal_extIncidence]
        by_cases h : G.Adj w u ∧ u ∈ P <;> simp [h, hwP]
      rw [h1, Finset.sum_boole]
    have hsumC : ∑ u ∈ commonNeighborsFinset G (insert w (K : Set V)),
        edgeVal (extIncidence G P) w u = (SC.card : ℝ) := by
      have h1 : ∑ u ∈ commonNeighborsFinset G (insert w (K : Set V)),
          edgeVal (extIncidence G P) w u =
          ∑ u ∈ commonNeighborsFinset G (insert w (K : Set V)),
            if G.Adj w u ∧ u ∈ P then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [edgeVal_extIncidence]
        by_cases h : G.Adj w u ∧ u ∈ P <;> simp [h, hwP]
      rw [h1, Finset.sum_boole]
    rw [hsumK, hsumC]
    -- `w ∪ K` is a clique, so `SK.card ≤ 1`
    have hKw_cl : G.IsClique (insert w (K : Set V)) := by
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haK <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbK
      · exact absurd rfl hab
      · exact hKsub hbK
      · exact (hKsub haK).symm
      · exact hKcl haK hbK hab
    have hSK_le : SK.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨haK, hwa, haP⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbK, hwb, hbP⟩ := Finset.mem_filter.mp hb
      have htri := hP.isInducedTree.inter_clique_le_two hKw_cl hwP haP hbP
        (Set.mem_insert w _) (Set.mem_insert_of_mem w haK) (Set.mem_insert_of_mem w hbK)
      rcases htri with h | h | h
      · exact absurd h hwa.ne
      · exact absurd h hwb.ne
      · exact h
    -- If `SK.Nonempty`, then `SC = ∅` (any `a ∈ SK, b ∈ SC` form triangle `{w, a, b}` in `P`!)
    by_cases hSK0 : SK.card = 0
    · have hSC_le : SC.card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
        obtain ⟨_, hwa, haP⟩ := Finset.mem_filter.mp ha
        obtain ⟨_, hwb, hbP⟩ := Finset.mem_filter.mp hb
        obtain ⟨_, hwc, hcP⟩ := Finset.mem_filter.mp hc
        rcases hP.card_neighbors_le_two hwP haP hbP hcP hwa hwb hwc with h | h | h
        · exact hab h
        · exact hac h
        · exact hbc h
      have hnat : SC.card + 2 * SK.card ≤ 2 := by omega
      exact_mod_cast hnat
    · have hSK1 : SK.card = 1 := by omega
      obtain ⟨a, haSK⟩ := Finset.card_pos.mp (by omega : 0 < SK.card)
      obtain ⟨haK, hwa, haP⟩ := Finset.mem_filter.mp haSK
      have hSC0 : SC.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro b hbSC
        obtain ⟨hbC, hwb, hbP⟩ := Finset.mem_filter.mp hbSC
        rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at hbC
        have hab : G.Adj a b := (hbC.2 a (Set.mem_insert_of_mem w haK)).symm
        have htri_cl : G.IsClique ({w, a, b} : Set V) := by
          intro x hx y hy hxy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hwa
          · exact hwb
          · exact hwa.symm
          · exact absurd rfl hxy
          · exact hab
          · exact hwb.symm
          · exact hab.symm
          · exact absurd rfl hxy
        have htri := hP.isInducedTree.inter_clique_le_two htri_cl hwP haP hbP
          (by simp) (by simp) (by simp)
        rcases htri with h | h | h
        · exact hwa.ne h
        · exact hwb.ne h
        · exact hab.ne h
      have hnat : SC.card + 2 * SK.card ≤ 2 := by omega
      exact_mod_cast hnat
  · rw [extIncidence_inl_of_notMem G hwP, mul_zero]
    have h0 : ∀ u : V, edgeVal (extIncidence G P) w u = 0 := fun u ↦
      edgeVal_extIncidence_of_not fun h ↦ hwP h.2.1
    simp [h0]

/-- Restricting a point of `𝒞_P(G)` to `G \ v` yields a point of `𝒞_P(G \ v)`. -/
theorem restrictExt_mem_pathCone {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} {z : ExtVec G} (hz : z ∈ pathCone G) :
    restrictExt G v z ∈ pathCone (G.induce {x : V | x ≠ v}) := by
  classical
  obtain ⟨hzv, hze, hcl⟩ := mem_pathCone_iff.mp hz
  rw [mem_pathCone_iff]
  refine ⟨fun x ↦ hzv x.1, fun e ↦ hze _, fun w K' hK'sub hK'cl ↦ ?_⟩
  rw [pathInequalityLHS_eq]
  let K : Finset V := liftFinsetDel v K'
  have hKsub : (K : Set V) ⊆ G.neighborSet w.1 := by
    intro x hx
    obtain ⟨hxne, hxK'⟩ := mem_liftFinsetDel_iff.mp hx
    exact hK'sub hxK'
  have hKcl : G.IsClique (K : Set V) := by
    intro a ha b hb hab
    obtain ⟨hane, haK'⟩ := mem_liftFinsetDel_iff.mp ha
    obtain ⟨hbne, hbK'⟩ := mem_liftFinsetDel_iff.mp hb
    exact hK'cl haK' hbK' fun h ↦ hab (congrArg Subtype.val h)
  have hsumK : ∑ u ∈ K', edgeVal (restrictExt G v z) w u = ∑ u ∈ K, edgeVal z w.1 u := by
    rw [show K = liftFinsetDel v K' from rfl, sum_liftFinsetDel]
    refine Finset.sum_congr rfl fun u _ ↦ edgeVal_restrictExt G v z w u
  have hCsub : liftFinsetDel v (commonNeighborsFinset (G.induce {x : V | x ≠ v})
      (insert w (K' : Set {x : V // x ≠ v}))) ⊆
      commonNeighborsFinset G (insert w.1 (K : Set V)) := by
    intro x hx
    obtain ⟨hxne, hxC'⟩ := mem_liftFinsetDel_iff.mp hx
    rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at hxC' ⊢
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Set.mem_insert_iff.mp hmem with rfl | hxK
      · exact hxC'.1 (Set.mem_insert w _)
      · exact hxC'.1 (Set.mem_insert_of_mem w ((mem_liftFinsetDel_iff.mp hxK).2))
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hyK
      · exact hxC'.2 w (Set.mem_insert w _)
      · obtain ⟨hyne, hyK'⟩ := mem_liftFinsetDel_iff.mp hyK
        exact hxC'.2 ⟨y, hyne⟩ (Set.mem_insert_of_mem w hyK')
  have hsumC : ∑ u ∈ commonNeighborsFinset (G.induce {x : V | x ≠ v})
      (insert w (K' : Set {x : V // x ≠ v})), edgeVal (restrictExt G v z) w u ≤
      ∑ u ∈ commonNeighborsFinset G (insert w.1 (K : Set V)), edgeVal z w.1 u := by
    calc ∑ u ∈ commonNeighborsFinset (G.induce {x : V | x ≠ v})
            (insert w (K' : Set {x : V // x ≠ v})), edgeVal (restrictExt G v z) w u
        = ∑ u ∈ liftFinsetDel v (commonNeighborsFinset (G.induce {x : V | x ≠ v})
            (insert w (K' : Set {x : V // x ≠ v}))), edgeVal z w.1 u := by
          rw [sum_liftFinsetDel]
          refine Finset.sum_congr rfl fun u _ ↦ edgeVal_restrictExt G v z w u
      _ ≤ ∑ u ∈ commonNeighborsFinset G (insert w.1 (K : Set V)), edgeVal z w.1 u :=
          Finset.sum_le_sum_of_subset_of_nonneg hCsub fun u _ _ ↦ edgeVal_nonneg hze w.1 u
  have hineq := hcl w.1 K hKsub hKcl
  rw [pathInequalityLHS_eq] at hineq
  change _ ≤ 2 * z (.inl w.1)
  linarith

/-- Lifting an induced path of `G \ v` to `G` yields an induced path of `G`. -/
theorem isInducedPath_liftFinsetDel {V : Type*} {G : SimpleGraph V} {v : V}
    {W' : Finset {x : V // x ≠ v}} (hP : IsInducedPath (G.induce {x : V | x ≠ v}) W') :
    IsInducedPath G (liftFinsetDel v W') := by
  obtain ⟨n, hn, ⟨e₀⟩⟩ := isInducedPath_iff.mp hP
  let e : (G.induce {x : V | x ≠ v}).induce (W' : Set {x : V // x ≠ v}) ≃g
      G.induce (liftFinsetDel v W' : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, mem_liftFinsetDel_iff.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, (mem_liftFinsetDel_iff.mp y.2).1⟩, (mem_liftFinsetDel_iff.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact isInducedPath_iff.mpr ⟨n, hn, ⟨e₀.trans e⟩⟩

end Papers.arxiv_2512_08554
