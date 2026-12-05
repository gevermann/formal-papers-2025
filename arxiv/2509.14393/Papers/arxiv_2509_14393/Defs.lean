module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richter Jordaan, "Ideally connected
   cographs and chordal graphs", arXiv:2509.14393, https://arxiv.org/abs/2509.14393, DOI:
   https://doi.org/10.1016/j.disc.2025.114819. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card

/-!
# Core Definitions, Local Connectivity, $\kappa$-Clique Cuts, and Nested Split Partitions

This module formalizes the foundational definitions, Menger connectivity bridges, saturation
properties, $\kappa$-clique cut decompositions, and nested-neighborhood split characterizations
from Section 1 (`intro.tex`) of Richter Jordaan, *Ideally connected cographs and chordal graphs*
(`arXiv:2509.14393`), proved under standard Lean axioms on canonical `SimpleGraph` carriers:

1. **Internally disjoint path families, saturation, and local connectivity**:
   `HasInternallyDisjointPaths`, first-neighbor injection and degree bounds, `Saturates`,
   `saturates_of_eq_ncard_neighborSet`, `localConnectivity`, separator upper bounds, and Menger's
   identity expressing global `vertexConnectivity` as the infimum of `localConnectivity` over
   distinct vertex pairs.
2. **Ideal connectedness, maximal connectivity, and strong $m$-Menger connectivity**:
   `IsIdeallyConnected`, `IsMaximallyConnected`, `IsStronglyMengerConnected`, isomorphism
   invariance, `⊥`/`⊤` base instances, and `IsIdeallyConnected.isMaximallyConnected`.
3. **Gluing along induced subgraphs, clique cuts, $\kappa$-clique cuts, and $S$-subgraphs**:
   `GluesAlong`, `IsCliqueCut`, `IsKappaCliqueCut`, `sSubgraphSet`, `sSubgraph`, component
   domination (`IsKappaCliqueCut.exists_adj_mem_component`), and $S$-subgraph degree formulas.
4. **Nested neighborhoods and threshold split partitions**:
   `HasNestedNeighborhoods` (monotone, adjacent-step, and pairwise-comparability forms),
   `isThresholdGraph_iff_exists_isSplitPartition_hasNestedNeighborhoods`, and
   `exists_maxClique_isSplitPartition_hasNestedNeighborhoods`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2509_14393

/-! ### 1. Internally disjoint path families, saturation, and local connectivity -/

/-- A simple graph `G` has `k` internally disjoint `u`–`v` paths if there exists an injective
`Fin k`-indexed family of `u`–`v` paths whose supports pairwise intersect only in `{u, v}`. -/
def HasInternallyDisjointPaths {V : Type*} (G : SimpleGraph V) (u v : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
    Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)

/-- Definitional expansion of `HasInternallyDisjointPaths`. -/
theorem hasInternallyDisjointPaths_def {V : Type*} (G : SimpleGraph V) (u v : V) (k : ℕ) :
    HasInternallyDisjointPaths G u v k =
      (∃ P : Fin k → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) := by rfl

-- `@[simp]` omitted on `hasInternallyDisjointPaths_iff` so `hasInternallyDisjointPaths_zero`
-- stays in `simpNF`.
/-- Logical characterization of `HasInternallyDisjointPaths`. -/
@[grind =]
theorem hasInternallyDisjointPaths_iff {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ} :
    HasInternallyDisjointPaths G u v k ↔
      ∃ P : Fin k → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by rfl

/-- Every pair of vertices admits `0` internally disjoint paths. -/
@[simp]
theorem hasInternallyDisjointPaths_zero {V : Type*} (G : SimpleGraph V) (u v : V) :
    HasInternallyDisjointPaths G u v 0 :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Antitonicity of `HasInternallyDisjointPaths` in the path count `k`. -/
theorem HasInternallyDisjointPaths.anti {V : Type*} {G : SimpleGraph V} {u v : V} {k l : ℕ}
    (hkl : k ≤ l) (h : HasInternallyDisjointPaths G u v l) :
    HasInternallyDisjointPaths G u v k := by
  rcases h with ⟨P, hinj, hpath, hdisj⟩
  exact ⟨P ∘ Fin.castLE hkl, hinj.comp (Fin.castLE_injective hkl), fun i ↦ hpath _,
    fun i j hij ↦ hdisj ((Fin.castLE_injective hkl).ne hij)⟩

/-- Symmetry of `HasInternallyDisjointPaths` via walk reversal. -/
theorem HasInternallyDisjointPaths.symm {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (h : HasInternallyDisjointPaths G u v k) :
    HasInternallyDisjointPaths G v u k := by
  rcases h with ⟨P, hinj, hpath, hdisj⟩
  refine ⟨fun i ↦ (P i).reverse, ?_, fun i ↦ (hpath i).reverse, ?_⟩
  · intro i j hij
    apply hinj
    simpa using congrArg Walk.reverse hij
  · intro i j hij
    rw [Walk.internallyDisjoint_def]
    intro w hw₁ hw₂
    simp only [Walk.support_reverse, List.mem_reverse] at hw₁ hw₂
    exact (Walk.internallyDisjoint_def.mp (hdisj hij) w hw₁ hw₂).symm

/-- Commutativity of `HasInternallyDisjointPaths` in the endpoints `u` and `v`. -/
theorem hasInternallyDisjointPaths_comm {V : Type*} (G : SimpleGraph V) (u v : V) (k : ℕ) :
    HasInternallyDisjointPaths G u v k ↔ HasInternallyDisjointPaths G v u k :=
  ⟨HasInternallyDisjointPaths.symm, HasInternallyDisjointPaths.symm⟩

private theorem walk_map_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) :
    ∀ {u v : V} {p q : G.Walk u v}, p.map f = q.map f → p = q
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => nomatch h
  | _, _, .cons _ _, .nil, h => nomatch h
  | _, _, .cons _ p, .cons _ q, h => by
    have h1 : f (p.getVert 0) = f (q.getVert 0) := by
      simpa using congrArg (fun r ↦ r.getVert 1) h
    simp only [Walk.getVert_zero] at h1
    obtain rfl := hf h1
    simp only [Walk.map_cons, Walk.cons.injEq, true_and] at h
    rw [walk_map_injective f hf (eq_of_heq h)]

/-- Pushing internally disjoint paths forward along an injective graph homomorphism. -/
theorem HasInternallyDisjointPaths.map_injective {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) {u v : V} {k : ℕ}
    (h : HasInternallyDisjointPaths G u v k) :
    HasInternallyDisjointPaths H (f u) (f v) k := by
  rcases h with ⟨P, hinj, hpath, hdisj⟩
  refine ⟨fun i ↦ (P i).map f, ?_, ?_, ?_⟩
  · intro i j hij
    exact hinj (walk_map_injective f hf hij)
  · intro i
    rw [Walk.isPath_def, Walk.support_map]
    exact (hpath i).support_nodup.map hf
  · intro i j hij
    rw [Walk.internallyDisjoint_def]
    intro w hw₁ hw₂
    rw [Walk.support_map, List.mem_map] at hw₁ hw₂
    rcases hw₁ with ⟨x₁, hx₁, rfl⟩
    rcases hw₂ with ⟨x₂, hx₂, hfx⟩
    have hx12 := hf hfx
    subst hx12
    rcases Walk.internallyDisjoint_def.mp (hdisj hij) x₂ hx₁ hx₂ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Monotonicity of `HasInternallyDisjointPaths` with respect to subgraph inclusion `G ≤ H`. -/
theorem HasInternallyDisjointPaths.mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    {u v : V} {k : ℕ} (h : HasInternallyDisjointPaths G u v k) :
    HasInternallyDisjointPaths H u v k :=
  h.map_injective (Hom.ofLE hle) Function.injective_id

/-- Lifting internally disjoint paths from an induced subgraph `G.induce S` to `G`. -/
theorem HasInternallyDisjointPaths.induce_le {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} {k : ℕ} (h : HasInternallyDisjointPaths (G.induce S) u v k) :
    HasInternallyDisjointPaths G u.1 v.1 k :=
  h.map_injective (Embedding.induce S).toHom Subtype.val_injective

/-- Invariance of `HasInternallyDisjointPaths` under graph isomorphism. -/
theorem Iso.hasInternallyDisjointPaths_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} {k : ℕ} :
    HasInternallyDisjointPaths H (e u) (e v) k ↔ HasInternallyDisjointPaths G u v k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_injective e.toHom e.injective⟩
  simpa using h.map_injective e.symm.toHom e.symm.injective

/-- For distinct endpoints `u ≠ v`, the first vertex after `u` on any `u`–`v` walk belongs to
`G.neighborSet u`. -/
theorem getVert_one_mem_neighborSet {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    ∀ p : G.Walk u v, p.getVert 1 ∈ G.neighborSet u
  | .nil => (hne rfl).elim
  | .cons hadj _ => by simpa using hadj

/-- For distinct endpoints `u ≠ v`, the first vertex after `u` on any `u`–`v` walk belongs to
`p.support`. -/
theorem getVert_one_mem_support {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    ∀ p : G.Walk u v, p.getVert 1 ∈ p.support
  | .nil => (hne rfl).elim
  | .cons _ q => by
    rw [Walk.support_cons]
    simp [q.start_mem_support]

/-- A `u`–`v` path whose first step reaches `v` is the single-edge walk `hadj.toWalk`. -/
theorem eq_toWalk_of_getVert_one_eq {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    ∀ {p : G.Walk u v}, p.IsPath → p.getVert 1 = v → ∃ hadj : G.Adj u v, p = hadj.toWalk
  | .nil, _, _ => (hne rfl).elim
  | .cons hadj .nil, _, _ => ⟨hadj, rfl⟩
  | .cons _ (.cons _ r), hp, h1 => by
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at h1
    subst h1
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff] at hp
    exact (hp.1.2 r.end_mem_support).elim

/-- When `hadj : G.Adj u v`, a `u`–`v` path equals `hadj.toWalk` if and only if its first vertex
after `u` is `v`. -/
theorem eq_toWalk_iff_getVert_one_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {p : G.Walk u v} (hp : p.IsPath) :
    p = hadj.toWalk ↔ p.getVert 1 = v := by
  refine ⟨fun h ↦ by subst h; rfl, fun h1 ↦ ?_⟩
  rcases eq_toWalk_of_getVert_one_eq hadj.ne hp h1 with ⟨_, rfl⟩
  rfl

/-- Any `u`–`v` walk with `u ≠ v` whose first vertex after `u` is distinct from `v` has length at
least `2`. -/
theorem two_le_length_of_getVert_one_ne {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v) :
    ∀ {p : G.Walk u v}, p.getVert 1 ≠ v → 2 ≤ p.length
  | .nil, _ => (hne rfl).elim
  | .cons _ .nil, h1 => (h1 rfl).elim
  | .cons _ (.cons _ _), _ => by simp

private theorem injective_getVert_one {V : Type*} {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    {k : ℕ} {P : Fin k → G.Walk u v} (hinj : Function.Injective P)
    (hpath : ∀ i, (P i).IsPath) (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Function.Injective
      (fun i : Fin k ↦ (⟨(P i).getVert 1, getVert_one_mem_neighborSet hne (P i)⟩ :
        G.neighborSet u)) := by
  intro i j hij
  by_contra hne_ij
  have hw : (P i).getVert 1 = (P j).getVert 1 := congrArg Subtype.val hij
  have hmem_i : (P i).getVert 1 ∈ (P i).support := getVert_one_mem_support hne (P i)
  have hmem_j : (P i).getVert 1 ∈ (P j).support := hw ▸ getVert_one_mem_support hne (P j)
  have hadj : G.Adj u ((P i).getVert 1) := getVert_one_mem_neighborSet hne (P i)
  rcases Walk.internallyDisjoint_def.mp (hdisj hne_ij) _ hmem_i hmem_j with hu | hv
  · exact hadj.ne' hu
  · rcases eq_toWalk_of_getVert_one_eq hne (hpath i) hv with ⟨_, hPi⟩
    rcases eq_toWalk_of_getVert_one_eq hne (hpath j) (hw.symm.trans hv) with ⟨_, hPj⟩
    exact hne_ij (hinj (hPi.trans hPj.symm))

/-- The number of internally disjoint `u`–`v` paths (`u ≠ v`) is at most
`(G.neighborSet u).ncard`. -/
theorem HasInternallyDisjointPaths.le_ncard_neighborSet_left {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} {k : ℕ} (hne : u ≠ v)
    (h : HasInternallyDisjointPaths G u v k) :
    k ≤ (G.neighborSet u).ncard := by
  rcases h with ⟨P, hinj, hpath, hdisj⟩
  have hle := Nat.card_le_card_of_injective _ (injective_getVert_one hne hinj hpath hdisj)
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at hle

/-- The number of internally disjoint `u`–`v` paths (`u ≠ v`) is at most
`(G.neighborSet v).ncard`. -/
theorem HasInternallyDisjointPaths.le_ncard_neighborSet_right {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} {k : ℕ} (hne : u ≠ v)
    (h : HasInternallyDisjointPaths G u v k) :
    k ≤ (G.neighborSet v).ncard :=
  h.symm.le_ncard_neighborSet_left hne.symm

/-- The number of internally disjoint `u`–`v` paths (`u ≠ v`) is bounded above by
`min (G.neighborSet u).ncard (G.neighborSet v).ncard`. -/
theorem HasInternallyDisjointPaths.le_min_ncard_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} {k : ℕ} (hne : u ≠ v)
    (h : HasInternallyDisjointPaths G u v k) :
    k ≤ min (G.neighborSet u).ncard (G.neighborSet v).ncard :=
  le_min (h.le_ncard_neighborSet_left hne) (h.le_ncard_neighborSet_right hne)

/-- A family `P` of `u`–`v` walks saturates `u` in `G` if every neighbor of `u` other than `v`
lies on the support of a unique walk in `P`. -/
def Saturates {V : Type*} (G : SimpleGraph V) {u v : V} {k : ℕ}
    (P : Fin k → G.Walk u v) : Prop :=
  ∀ w ∈ G.neighborSet u \ {v}, ∃! i : Fin k, w ∈ (P i).support

/-- Definitional expansion of `Saturates`. -/
theorem saturates_def {V : Type*} (G : SimpleGraph V) {u v : V} {k : ℕ}
    (P : Fin k → G.Walk u v) :
    Saturates G P = (∀ w ∈ G.neighborSet u \ {v}, ∃! i : Fin k, w ∈ (P i).support) := by rfl

/-- Logical characterization of `Saturates`. -/
@[simp, grind =]
theorem saturates_iff {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    {P : Fin k → G.Walk u v} :
    Saturates G P ↔ ∀ w ∈ G.neighborSet u \ {v}, ∃! i : Fin k, w ∈ (P i).support := by rfl

/-- An injective family of `(G.neighborSet u).ncard` internally disjoint `u`–`v` paths induces a
bijection from `Fin (G.neighborSet u).ncard` onto `G.neighborSet u` via first-step vertices. -/
theorem bijective_getVert_one_of_eq_ncard_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    {P : Fin (G.neighborSet u).ncard → G.Walk u v} (hinj : Function.Injective P)
    (hpath : ∀ i, (P i).IsPath) (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Function.Bijective
      (fun i : Fin (G.neighborSet u).ncard ↦
        (⟨(P i).getVert 1, getVert_one_mem_neighborSet hne (P i)⟩ : G.neighborSet u)) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (G.neighborSet u)
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective_getVert_one hne hinj hpath hdisj, ?_⟩
  rw [Fintype.card_fin, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- In an injective family of `(G.neighborSet u).ncard` internally disjoint `u`–`v` paths, a
neighbor `w ∈ G.neighborSet u \ {v}` lies on `P i` if and only if `w` is the first vertex of `P i`
after `u`. -/
theorem mem_support_iff_eq_getVert_one_of_eq_ncard_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    {P : Fin (G.neighborSet u).ncard → G.Walk u v} (hinj : Function.Injective P)
    (hpath : ∀ i, (P i).IsPath) (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (i : Fin (G.neighborSet u).ncard) {w : V} (hw : w ∈ G.neighborSet u \ {v}) :
    w ∈ (P i).support ↔ w = (P i).getVert 1 := by
  refine ⟨fun hmem ↦ ?_, fun h ↦ h ▸ getVert_one_mem_support hne (P i)⟩
  have hbij := bijective_getVert_one_of_eq_ncard_neighborSet hne hinj hpath hdisj
  rcases hbij.surjective ⟨w, hw.1⟩ with ⟨i₀, hi₀⟩
  have hi₀_val : (P i₀).getVert 1 = w := congrArg Subtype.val hi₀
  by_cases hij : i = i₀
  · exact hij ▸ hi₀_val.symm
  · have hmem₀ : w ∈ (P i₀).support := hi₀_val ▸ getVert_one_mem_support hne (P i₀)
    rcases Walk.internallyDisjoint_def.mp (hdisj hij) w hmem hmem₀ with rfl | rfl
    · exact (hw.1.ne rfl).elim
    · exact (hw.2 rfl).elim

/-- Any injective family of `(G.neighborSet u).ncard` internally disjoint `u`–`v` paths (`u ≠ v`)
saturates `u`. -/
theorem saturates_of_eq_ncard_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hne : u ≠ v)
    {P : Fin (G.neighborSet u).ncard → G.Walk u v} (hinj : Function.Injective P)
    (hpath : ∀ i, (P i).IsPath) (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Saturates G P := by
  intro w hw
  have hbij := bijective_getVert_one_of_eq_ncard_neighborSet hne hinj hpath hdisj
  rcases hbij.surjective ⟨w, hw.1⟩ with ⟨i₀, hi₀⟩
  have hi₀_val : (P i₀).getVert 1 = w := congrArg Subtype.val hi₀
  refine ⟨i₀, hi₀_val ▸ getVert_one_mem_support hne (P i₀), fun j hj ↦ ?_⟩
  have hj_val : w = (P j).getVert 1 :=
    (mem_support_iff_eq_getVert_one_of_eq_ncard_neighborSet hne hinj hpath hdisj j hw).mp hj
  exact hbij.injective (Subtype.ext (hj_val.symm.trans hi₀_val.symm))

/-- When `hadj : G.Adj u v`, an injective family of `(G.neighborSet u).ncard` internally disjoint
`u`–`v` paths contains `hadj.toWalk` at a unique index `i`, and every `j ≠ i` satisfies
`2 ≤ (P j).length` and `v ≠ (P j).getVert 1`. -/
theorem existsUnique_eq_toWalk_of_eq_ncard_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} {P : Fin (G.neighborSet u).ncard → G.Walk u v}
    (hinj : Function.Injective P) (hpath : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) (hadj : G.Adj u v) :
    (∃! i : Fin (G.neighborSet u).ncard, P i = hadj.toWalk) ∧
      ∀ (i j : Fin (G.neighborSet u).ncard), P i = hadj.toWalk → j ≠ i →
        2 ≤ (P j).length ∧ v ≠ (P j).getVert 1 := by
  have hbij := bijective_getVert_one_of_eq_ncard_neighborSet hadj.ne hinj hpath hdisj
  rcases hbij.surjective ⟨v, hadj⟩ with ⟨i₀, hi₀⟩
  have hi₀_val : (P i₀).getVert 1 = v := congrArg Subtype.val hi₀
  have hPi₀ : P i₀ = hadj.toWalk := (eq_toWalk_iff_getVert_one_eq hadj (hpath i₀)).mpr hi₀_val
  refine ⟨⟨i₀, hPi₀, fun j hj ↦ ?_⟩, fun i j hi hji ↦ ?_⟩
  · have hj_val : (P j).getVert 1 = v := (eq_toWalk_iff_getVert_one_eq hadj (hpath j)).mp hj
    exact hbij.injective (Subtype.ext (hj_val.trans hi₀_val.symm))
  · have hne_walk : P j ≠ hadj.toWalk := fun hj ↦ hji (hinj (hj.trans hi.symm))
    have hj_ne : (P j).getVert 1 ≠ v :=
      mt (eq_toWalk_iff_getVert_one_eq hadj (hpath j)).mpr hne_walk
    exact ⟨two_le_length_of_getVert_one_ne hadj.ne hj_ne, hj_ne.symm⟩

/-- Local vertex connectivity `κ_G(u, v)` between vertices `u` and `v` in `G`, defined as the
maximum number `k ≤ Nat.card V` of internally disjoint `u`–`v` paths in `G`. -/
noncomputable def localConnectivity {V : Type*} (G : SimpleGraph V) (u v : V) : ℕ :=
  sSup {k : ℕ | k ≤ Nat.card V ∧ HasInternallyDisjointPaths G u v k}

/-- Definitional expansion of `localConnectivity`. -/
theorem localConnectivity_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    localConnectivity G u v =
      sSup {k : ℕ | k ≤ Nat.card V ∧ HasInternallyDisjointPaths G u v k} := by rfl

private theorem bddAbove_localConnectivity_set {V : Type*} (G : SimpleGraph V) (u v : V) :
    BddAbove {k : ℕ | k ≤ Nat.card V ∧ HasInternallyDisjointPaths G u v k} :=
  ⟨Nat.card V, fun _ hk ↦ hk.1⟩

private theorem nonempty_localConnectivity_set {V : Type*} (G : SimpleGraph V) (u v : V) :
    {k : ℕ | k ≤ Nat.card V ∧ HasInternallyDisjointPaths G u v k}.Nonempty :=
  ⟨0, Nat.zero_le _, hasInternallyDisjointPaths_zero G u v⟩

/-- Vertices `u` and `v` are joined by `localConnectivity G u v` internally disjoint paths. -/
theorem hasInternallyDisjointPaths_localConnectivity {V : Type*} {G : SimpleGraph V} {u v : V} :
    HasInternallyDisjointPaths G u v (localConnectivity G u v) :=
  (Nat.sSup_mem (nonempty_localConnectivity_set G u v)
    (bddAbove_localConnectivity_set G u v)).2

/-- On a finite graph with `u ≠ v`, `k ≤ localConnectivity G u v` holds if and only if `G` admits
`k` internally disjoint `u`–`v` paths. -/
theorem le_localConnectivity_iff {V : Type*} [Finite V] {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) {k : ℕ} :
    k ≤ localConnectivity G u v ↔ HasInternallyDisjointPaths G u v k := by
  refine ⟨fun hle ↦ hasInternallyDisjointPaths_localConnectivity.anti hle, fun hk ↦ ?_⟩
  apply le_csSup (bddAbove_localConnectivity_set G u v)
  refine ⟨?_, hk⟩
  calc
    k ≤ (G.neighborSet u).ncard := hk.le_ncard_neighborSet_left hne
    _ ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card V := Set.ncard_univ V

/-- Symmetry of `localConnectivity` in `u` and `v`. -/
theorem localConnectivity_comm {V : Type*} (G : SimpleGraph V) (u v : V) :
    localConnectivity G u v = localConnectivity G v u := by
  simp_rw [localConnectivity_def, hasInternallyDisjointPaths_comm G u v]

/-- Monotonicity of `localConnectivity` under graph inclusion `G ≤ H` for `u ≠ v`. -/
theorem localConnectivity_mono {V : Type*} [Finite V] {G H : SimpleGraph V} (hle : G ≤ H)
    {u v : V} (hne : u ≠ v) :
    localConnectivity G u v ≤ localConnectivity H u v :=
  (le_localConnectivity_iff hne).mpr (hasInternallyDisjointPaths_localConnectivity.mono hle)

/-- Local connectivity in an induced subgraph `G.induce S` is bounded above by local connectivity
in `G`. -/
theorem localConnectivity_induce_le {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    {u v : S} (hne : u ≠ v) :
    localConnectivity (G.induce S) u v ≤ localConnectivity G u.1 v.1 :=
  (le_localConnectivity_iff (Subtype.coe_ne_coe.mpr hne)).mpr
    hasInternallyDisjointPaths_localConnectivity.induce_le

/-- Invariance of `localConnectivity` under graph isomorphism. -/
theorem Iso.localConnectivity_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    localConnectivity H (e u) (e v) = localConnectivity G u v := by
  have hcard : Nat.card W = Nat.card V := Nat.card_congr e.toEquiv.symm
  simp_rw [localConnectivity_def, hcard, Iso.hasInternallyDisjointPaths_iff e]

/-- Bridge between `(G.neighborSet u).ncard` and `G.degree u` on finite decidable graphs. -/
theorem ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (G.neighborSet u).ncard = G.degree u :=
  (congrArg Set.ncard (G.coe_neighborFinset u).symm).trans
    ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree u))

/-- For distinct vertices `u ≠ v`, `localConnectivity G u v` is at most
`min (G.neighborSet u).ncard (G.neighborSet v).ncard`. -/
theorem localConnectivity_le_min_ncard_neighborSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) :
    localConnectivity G u v ≤ min (G.neighborSet u).ncard (G.neighborSet v).ncard :=
  hasInternallyDisjointPaths_localConnectivity.le_min_ncard_neighborSet hne

/-- For distinct vertices `u ≠ v`, `localConnectivity G u v` is at most
`min (G.degree u) (G.degree v)`. -/
theorem localConnectivity_le_min_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) :
    localConnectivity G u v ≤ min (G.degree u) (G.degree v) := by
  rw [← ncard_neighborSet_eq_degree G u, ← ncard_neighborSet_eq_degree G v]
  exact localConnectivity_le_min_ncard_neighborSet hne

/-- Weak Menger duality: if `S` is a `u`–`v` vertex separator in `G`, then
`localConnectivity G u v ≤ S.ncard`. -/
theorem localConnectivity_le_ncard_of_isVertexSep {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} {S : Set V} (hsep : G.IsVertexSep u v S) :
    localConnectivity G u v ≤ S.ncard := by
  classical
  let _ := Fintype.ofFinite V
  have hsep' : G.IsVertexSep u v (S.toFinset : Set V) := by
    rwa [Set.coe_toFinset]
  rcases isVertexSep_iff_not_reachable_induce_compl.mp hsep' with ⟨hu, hv, hnreach⟩
  rcases (hasInternallyDisjointPaths_localConnectivity (G := G) (u := u) (v := v)) with
    ⟨P, _, _, hdisj⟩
  have hu' : u ∉ S.toFinset := Finset.mem_coe.not.mp hu
  have hv' : v ∉ S.toFinset := Finset.mem_coe.not.mp hv
  have hle := card_le_card_of_not_reachable_induce hdisj hu' hv' hnreach
  simpa [Set.ncard_eq_toFinset_card'] using hle

/-- Global vertex connectivity is bounded above by `localConnectivity G u v` for any `u ≠ v`. -/
theorem vertexConnectivity_le_localConnectivity {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hne : u ≠ v) :
    G.vertexConnectivity ≤ (localConnectivity G u v : ℕ∞) := by
  have _ : Nonempty V := ⟨u⟩
  set k := G.vertexConnectivity.toNat
  have hk_eq : (k : ℕ∞) = G.vertexConnectivity := ENat.natCast_toNat G.vertexConnectivity_ne_top
  have hconn : G.IsVertexConnected k :=
    (isVertexConnected_iff_le_vertexConnectivity k).mpr hk_eq.le
  have hk_lt : k < Nat.card V := hconn.add_one_le_natCard
  have hpaths : HasInternallyDisjointPaths G u v k :=
    (isVertexConnected_iff_forall_exists_paths hk_lt).mp hconn u v hne
  rw [← hk_eq]
  exact_mod_cast (le_localConnectivity_iff hne).mpr hpaths

/-- Menger's global formula: on a finite nontrivial graph `G`, `G.vertexConnectivity` equals the
infimum of `localConnectivity G u v` over all distinct pairs `u ≠ v`. -/
theorem vertexConnectivity_eq_iInf_localConnectivity {V : Type*} [Finite V] [Nontrivial V]
    (G : SimpleGraph V) :
    G.vertexConnectivity = ⨅ (u : V) (v : {v : V // u ≠ v}), (localConnectivity G u v : ℕ∞) := by
  apply le_antisymm
  · exact le_iInf₂ fun u v ↦ vertexConnectivity_le_localConnectivity v.2
  · obtain ⟨u₀, v₀, hne₀⟩ := exists_pair_ne V
    set R := ⨅ (u : V) (v : {v : V // u ≠ v}), (localConnectivity G u v : ℕ∞)
    have hR_le₀ : R ≤ (localConnectivity G u₀ v₀ : ℕ∞) :=
      (iInf_le _ u₀).trans (iInf_le _ (⟨v₀, hne₀⟩ : {v : V // u₀ ≠ v}))
    have hR_top : R ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hR_le₀
    set k := R.toNat
    have hk_eq : (k : ℕ∞) = R := ENat.natCast_toNat hR_top
    have hk_le₀ : k ≤ localConnectivity G u₀ v₀ := by
      exact_mod_cast hk_eq.trans_le hR_le₀
    have hdeg_lt : (G.neighborSet u₀).ncard < Nat.card V := by
      rw [← Set.ncard_univ V]
      refine Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.mpr
        ⟨Set.subset_univ _, fun huniv ↦ ?_⟩) (Set.toFinite _)
      exact G.loopless.irrefl u₀ (huniv (Set.mem_univ u₀))
    have hk_lt : k < Nat.card V :=
      (hk_le₀.trans ((localConnectivity_le_min_ncard_neighborSet hne₀).trans
        (min_le_left _ _))).trans_lt hdeg_lt
    have hconn : G.IsVertexConnected k := by
      refine (isVertexConnected_iff_forall_exists_paths hk_lt).mpr fun s t hst ↦ ?_
      have hkle : k ≤ localConnectivity G s t := by
        have hle : (k : ℕ∞) ≤ (localConnectivity G s t : ℕ∞) :=
          hk_eq.trans_le ((iInf_le _ s).trans (iInf_le _ (⟨t, hst⟩ : {v : V // s ≠ v})))
        exact_mod_cast hle
      exact (le_localConnectivity_iff hst).mp hkle
    rw [← hk_eq]
    exact (isVertexConnected_iff_le_vertexConnectivity k).mp hconn

/-! ### 2. Ideal connectedness, maximally connected, and strongly $m$-Menger connected graphs -/

/-- A graph `G` is ideally connected if `localConnectivity G u v` attains the degree upper bound
`min (G.neighborSet u).ncard (G.neighborSet v).ncard` for every pair of distinct vertices. -/
def IsIdeallyConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v →
    localConnectivity G u v = min (G.neighborSet u).ncard (G.neighborSet v).ncard

/-- Definitional expansion of `IsIdeallyConnected`. -/
theorem isIdeallyConnected_def {V : Type*} (G : SimpleGraph V) :
    IsIdeallyConnected G =
      (∀ ⦃u v : V⦄, u ≠ v →
        localConnectivity G u v = min (G.neighborSet u).ncard (G.neighborSet v).ncard) := by rfl

-- `@[simp]` omitted on `isIdeallyConnected_iff` so `isIdeallyConnected_bot` and
-- `isIdeallyConnected_top` stay in `simpNF`.
/-- Logical characterization of `IsIdeallyConnected`. -/
@[grind =]
theorem isIdeallyConnected_iff {V : Type*} {G : SimpleGraph V} :
    IsIdeallyConnected G ↔
      ∀ ⦃u v : V⦄, u ≠ v →
        localConnectivity G u v = min (G.neighborSet u).ncard (G.neighborSet v).ncard := by rfl

/-- Characterization of `IsIdeallyConnected` in terms of `SimpleGraph.degree`. -/
theorem isIdeallyConnected_iff_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsIdeallyConnected G ↔
      ∀ ⦃u v : V⦄, u ≠ v → localConnectivity G u v = min (G.degree u) (G.degree v) := by
  simp_rw [isIdeallyConnected_iff, ncard_neighborSet_eq_degree]

/-- On finite graphs, `G` is ideally connected if and only if every distinct pair `u ≠ v` with
`(G.neighborSet u).ncard ≤ (G.neighborSet v).ncard` admits `(G.neighborSet u).ncard` internally
disjoint `u`–`v` paths. -/
theorem isIdeallyConnected_iff_forall_le {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsIdeallyConnected G ↔
      ∀ ⦃u v : V⦄, u ≠ v → (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard →
        HasInternallyDisjointPaths G u v (G.neighborSet u).ncard := by
  rw [isIdeallyConnected_iff]
  refine ⟨fun hG u v hne hle ↦ ?_, fun h u v hne ↦ ?_⟩
  · refine (le_localConnectivity_iff hne).mp ?_
    rw [hG hne, min_eq_left hle]
  · apply le_antisymm (localConnectivity_le_min_ncard_neighborSet hne)
    rcases le_total (G.neighborSet u).ncard (G.neighborSet v).ncard with hle | hle
    · rw [min_eq_left hle]
      exact (le_localConnectivity_iff hne).mpr (h hne hle)
    · rw [min_eq_right hle]
      exact (le_localConnectivity_iff hne).mpr (h hne.symm hle).symm

private theorem ncard_neighborSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) :
    (H.neighborSet (e u)).ncard = (G.neighborSet u).ncard := by
  have heq : H.neighborSet (e u) = e '' G.neighborSet u := by
    ext w
    refine ⟨fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩, ?_⟩
    · exact e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact hw)
    · rintro ⟨x, hx, rfl⟩
      exact e.map_rel_iff.mpr hx
  rw [heq, Set.ncard_image_of_injective _ e.injective]

/-- Invariance of `IsIdeallyConnected` under graph isomorphism. -/
theorem Iso.isIdeallyConnected_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsIdeallyConnected H ↔ IsIdeallyConnected G := by
  rw [Papers.arxiv_2509_14393.isIdeallyConnected_iff,
    Papers.arxiv_2509_14393.isIdeallyConnected_iff]
  refine ⟨fun hH u v hne ↦ ?_, fun hG u v hne ↦ ?_⟩
  · have h := hH (e.injective.ne hne)
    rwa [Iso.localConnectivity_eq e u v, ncard_neighborSet_iso e u,
      ncard_neighborSet_iso e v] at h
  · have h := hG (e.symm.injective.ne hne)
    rwa [Iso.localConnectivity_eq e.symm u v, ncard_neighborSet_iso e.symm u,
      ncard_neighborSet_iso e.symm v] at h

/-- Every graph on a subsingleton vertex type is vacuously ideally connected. -/
theorem isIdeallyConnected_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    IsIdeallyConnected G :=
  fun u v hne ↦ (hne (Subsingleton.elim u v)).elim

/-- Every finite empty graph `⊥` is ideally connected. -/
@[simp]
theorem isIdeallyConnected_bot {V : Type*} [Finite V] :
    IsIdeallyConnected (⊥ : SimpleGraph V) := by
  rw [isIdeallyConnected_iff_forall_le]
  intro u _ _ _
  rw [neighborSet_bot, Set.ncard_empty]
  exact hasInternallyDisjointPaths_zero _ _ _

/-- Every finite complete graph `⊤` is ideally connected. -/
@[simp]
theorem isIdeallyConnected_top {V : Type*} [Finite V] :
    IsIdeallyConnected (⊤ : SimpleGraph V) := by
  rw [isIdeallyConnected_iff]
  intro u v hne
  apply le_antisymm (localConnectivity_le_min_ncard_neighborSet hne)
  have hconn := vertexConnectivity_le_localConnectivity (G := (⊤ : SimpleGraph V)) hne
  rw [vertexConnectivity_top] at hconn
  have hnu : ((⊤ : SimpleGraph V).neighborSet u).ncard = Nat.card V - 1 := by
    rw [neighborSet_top]
    have hadd := Set.ncard_add_ncard_compl ({u} : Set V)
    rw [Set.ncard_singleton] at hadd
    omega
  have hnv : ((⊤ : SimpleGraph V).neighborSet v).ncard = Nat.card V - 1 := by
    rw [neighborSet_top]
    have hadd := Set.ncard_add_ncard_compl ({v} : Set V)
    rw [Set.ncard_singleton] at hadd
    omega
  have hcard : ENat.card V = (Nat.card V : ℕ∞) := by
    let _ := Fintype.ofFinite V
    rw [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]
  rw [hnu, hnv, min_self]
  rw [hcard] at hconn
  exact_mod_cast hconn

/-- A finite graph `G` is maximally connected if its vertex connectivity equals its minimum
degree. -/
def IsMaximallyConnected {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  G.vertexConnectivity = (G.minDegree : ℕ∞)

/-- Definitional expansion of `IsMaximallyConnected`. -/
theorem isMaximallyConnected_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsMaximallyConnected G = (G.vertexConnectivity = (G.minDegree : ℕ∞)) := by rfl

/-- Logical characterization of `IsMaximallyConnected`. -/
@[simp, grind =]
theorem isMaximallyConnected_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsMaximallyConnected G ↔ G.vertexConnectivity = (G.minDegree : ℕ∞) := by rfl

/-- Every finite nontrivial ideally connected graph is maximally connected. -/
theorem IsIdeallyConnected.isMaximallyConnected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsIdeallyConnected G) :
    IsMaximallyConnected G := by
  rw [isMaximallyConnected_iff, vertexConnectivity_eq_iInf_localConnectivity]
  apply le_antisymm
  · obtain ⟨u₀, hu₀⟩ := G.exists_minimal_degree_vertex
    obtain ⟨v₀, hv₀⟩ := exists_ne u₀
    refine (iInf₂_le u₀ ⟨v₀, hv₀.symm⟩).trans ?_
    rw [(isIdeallyConnected_iff_degree.mp hG) hv₀.symm, ← hu₀]
    exact_mod_cast min_le_left _ _
  · refine le_iInf₂ fun u v ↦ ?_
    rw [(isIdeallyConnected_iff_degree.mp hG) v.2]
    exact_mod_cast le_min (G.minDegree_le_degree u) (G.minDegree_le_degree v.1)

/-- A graph `G` is strongly `m`-Menger connected if deleting any set `F` of at most `m` vertices
leaves an ideally connected induced subgraph `G.induce Fᶜ`. -/
def IsStronglyMengerConnected {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ ⦃F : Set V⦄, F.ncard ≤ m → IsIdeallyConnected (G.induce Fᶜ)

/-- Definitional expansion of `IsStronglyMengerConnected`. -/
theorem isStronglyMengerConnected_def {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    IsStronglyMengerConnected G m =
      (∀ ⦃F : Set V⦄, F.ncard ≤ m → IsIdeallyConnected (G.induce Fᶜ)) := by rfl

/-- Logical characterization of `IsStronglyMengerConnected`. -/
@[simp, grind =]
theorem isStronglyMengerConnected_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} :
    IsStronglyMengerConnected G m ↔
      ∀ ⦃F : Set V⦄, F.ncard ≤ m → IsIdeallyConnected (G.induce Fᶜ) := by rfl

/-- On finite vertex types, `G` is ideally connected if and only if `G` is strongly `0`-Menger
connected. -/
theorem isIdeallyConnected_iff_isStronglyMengerConnected_zero {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    IsIdeallyConnected G ↔ IsStronglyMengerConnected G 0 := by
  let univIso : G.induce (Set.univ : Set V) ≃g G :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := Iff.rfl }
  refine ⟨fun hG F hF ↦ ?_, fun h ↦ ?_⟩
  · have hF0 : F = ∅ := (Set.ncard_eq_zero (Set.toFinite F)).mp (Nat.eq_zero_of_le_zero hF)
    subst hF0
    rw [Set.compl_empty]
    exact (Iso.isIdeallyConnected_iff univIso).mp hG
  · have hempty : IsIdeallyConnected (G.induce (∅ : Set V)ᶜ) := h (by simp)
    rw [Set.compl_empty] at hempty
    exact (Iso.isIdeallyConnected_iff univIso).mpr hempty

/-! ### 3. Gluing along $H$, clique cuts, $\kappa$-clique cuts, and $S$-subgraphs -/

/-- A graph `G` arises from induced subgraphs on `V₁` and `V₂` by gluing along `H` when `H ⊆ V₁`,
`H ⊆ V₂`, `V₁ ∪ V₂ = Set.univ`, `V₁ ∩ V₂ = H`, and every edge of `G` lies entirely inside `V₁` or
entirely inside `V₂` (no cross-edges between `V₁ \ H` and `V₂ \ H`). -/
def GluesAlong {V : Type*} (G : SimpleGraph V) (V₁ V₂ H : Set V) : Prop :=
  H ⊆ V₁ ∧ H ⊆ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = H ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)

/-- Definitional expansion of `GluesAlong`. -/
theorem gluesAlong_def {V : Type*} (G : SimpleGraph V) (V₁ V₂ H : Set V) :
    GluesAlong G V₁ V₂ H =
      (H ⊆ V₁ ∧ H ⊆ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = H ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)) := by rfl

/-- Logical characterization of `GluesAlong`. -/
@[simp, grind =]
theorem gluesAlong_iff {V : Type*} {G : SimpleGraph V} {V₁ V₂ H : Set V} :
    GluesAlong G V₁ V₂ H ↔
      H ⊆ V₁ ∧ H ⊆ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = H ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂) := by rfl

/-- A vertex subset `S` is a clique cut of `G` if `G` is connected, `G - S` is not preconnected
(so `G - S` has at least two vertices in distinct connected components), and `S` is a clique in
`G`. -/
def IsCliqueCut {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.Connected ∧ ¬ (G.induce Sᶜ).Preconnected ∧ G.IsClique S

/-- Definitional expansion of `IsCliqueCut`. -/
theorem isCliqueCut_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsCliqueCut G S = (G.Connected ∧ ¬ (G.induce Sᶜ).Preconnected ∧ G.IsClique S) := by rfl

/-- Logical characterization of `IsCliqueCut`. -/
@[simp, grind =]
theorem isCliqueCut_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsCliqueCut G S ↔ G.Connected ∧ ¬ (G.induce Sᶜ).Preconnected ∧ G.IsClique S := by rfl

/-- A vertex subset `S` is a `κ`-clique cut of `G` if `S` is a clique cut in a non-complete graph
`G` with `(S.ncard : ℕ∞) = G.vertexConnectivity`. -/
def IsKappaCliqueCut {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  IsCliqueCut G S ∧ G ≠ ⊤ ∧ (S.ncard : ℕ∞) = G.vertexConnectivity

/-- Definitional expansion of `IsKappaCliqueCut`. -/
theorem isKappaCliqueCut_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsKappaCliqueCut G S =
      (IsCliqueCut G S ∧ G ≠ ⊤ ∧ (S.ncard : ℕ∞) = G.vertexConnectivity) := by rfl

/-- Logical characterization of `IsKappaCliqueCut`. -/
@[simp, grind =]
theorem isKappaCliqueCut_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsKappaCliqueCut G S ↔
      IsCliqueCut G S ∧ G ≠ ⊤ ∧ (S.ncard : ℕ∞) = G.vertexConnectivity := by rfl

/-- Underlying clique cut of a `κ`-clique cut. -/
theorem IsKappaCliqueCut.isCliqueCut {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : IsCliqueCut G S := hS.1

/-- A graph admitting a `κ`-clique cut is connected. -/
theorem IsKappaCliqueCut.connected {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : G.Connected := hS.1.1

/-- Removing a `κ`-clique cut `S` leaves `G - S` non-preconnected. -/
theorem IsKappaCliqueCut.not_preconnected_induce_compl {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : ¬ (G.induce Sᶜ).Preconnected := hS.1.2.1

/-- Removing a `κ`-clique cut `S` disconnects `G`. -/
theorem IsKappaCliqueCut.not_connected_induce_compl {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : ¬ (G.induce Sᶜ).Connected :=
  fun hc ↦ hS.1.2.1 hc.preconnected

/-- Every `κ`-clique cut `S` is a clique in `G`. -/
theorem IsKappaCliqueCut.isClique {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : G.IsClique S := hS.1.2.2

/-- A graph admitting a `κ`-clique cut is not complete. -/
theorem IsKappaCliqueCut.ne_top {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : G ≠ ⊤ := hS.2.1

/-- The cardinality of a `κ`-clique cut equals `G.vertexConnectivity`. -/
theorem IsKappaCliqueCut.ncard_eq_vertexConnectivity {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : (S.ncard : ℕ∞) = G.vertexConnectivity := hS.2.2

/-- Vertex set `V(C) ∪ S` of the `S`-subgraph associated with a connected component `C` of
`G - S` (exposed so subtype constructors `⟨s, Or.inr hs⟩` elaborate cleanly). -/
@[expose]
def sSubgraphSet {V : Type*} {G : SimpleGraph V} (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp ∪ S

/-- Definitional expansion of `sSubgraphSet`. -/
theorem sSubgraphSet_def {V : Type*} {G : SimpleGraph V} (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    sSubgraphSet S C = Subtype.val '' C.supp ∪ S := rfl

/-- Membership characterization for `sSubgraphSet S C`. -/
@[grind =]
theorem mem_sSubgraphSet_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {x : V} :
    x ∈ sSubgraphSet S C ↔ (∃ hx : x ∉ S, (⟨x, hx⟩ : ↑Sᶜ) ∈ C.supp) ∨ x ∈ S := by
  simp [sSubgraphSet_def]

/-- The `S`-subgraph `G[V(C) ∪ S]` associated with a connected component `C` of `G - S`. -/
abbrev sSubgraph {V : Type*} (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) : SimpleGraph (sSubgraphSet S C) :=
  G.induce (sSubgraphSet S C)

/-- Every `κ`-clique cut has `1 ≤ S.ncard`. -/
theorem IsKappaCliqueCut.ncard_pos {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : 1 ≤ S.ncard := by
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hS.ne_top
    ext u v
    exact ⟨fun h ↦ h.ne, fun h ↦ (h (Subsingleton.elim u v)).elim⟩
  have h1 : G.IsVertexConnected 1 := isVertexConnected_one.mpr ⟨hS.connected, hnt⟩
  have _ : Nonempty V := hS.connected.nonempty
  have hle : (1 : ℕ∞) ≤ (S.ncard : ℕ∞) :=
    hS.ncard_eq_vertexConnectivity.symm ▸ (isVertexConnected_iff_le_vertexConnectivity 1).mp h1
  exact_mod_cast hle

/-- Every `κ`-clique cut `S` is nonempty. -/
theorem IsKappaCliqueCut.nonempty_cut {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : S.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hpos := hS.ncard_pos
  simp [hempty] at hpos

/-- The complement `Sᶜ` of any `κ`-clique cut `S` is nonempty. -/
theorem IsKappaCliqueCut.nonempty_compl {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : Sᶜ.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
  apply hS.ne_top
  ext u v
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  exact hS.isClique (hempty ▸ Set.mem_univ u) (hempty ▸ Set.mem_univ v) hne

/-- Removing a `κ`-clique cut `S` leaves at least two connected components in `G.induce Sᶜ`. -/
theorem IsKappaCliqueCut.nontrivial_connectedComponent {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : IsKappaCliqueCut G S) :
    Nontrivial (G.induce Sᶜ).ConnectedComponent := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  apply hS.not_connected_induce_compl
  have _ : Nonempty (↑Sᶜ) := hS.nonempty_compl.to_subtype
  exact ⟨fun x y ↦ ConnectedComponent.exact (Subsingleton.elim _ _)⟩

/-- On a finite graph, the complement `Sᶜ` of a `κ`-clique cut has at least `2` vertices. -/
theorem IsKappaCliqueCut.two_le_ncard_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsKappaCliqueCut G S) : 2 ≤ Sᶜ.ncard := by
  have _ : Nontrivial (G.induce Sᶜ).ConnectedComponent := hS.nontrivial_connectedComponent
  obtain ⟨C₁, C₂, hne⟩ := exists_pair_ne (G.induce Sᶜ).ConnectedComponent
  obtain ⟨x, hx⟩ := C₁.nonempty_supp
  obtain ⟨y, hy⟩ := C₂.nonempty_supp
  have hxy : x.1 ≠ y.1 := by
    intro heq
    have hxy' : x = y := Subtype.ext heq
    subst hxy'
    rw [ConnectedComponent.mem_supp_iff] at hx hy
    exact hne (hx.symm.trans hy)
  calc
    2 = ({x.1, y.1} : Set V).ncard := (Set.ncard_pair hxy).symm
    _ ≤ Sᶜ.ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro z (rfl | rfl)
      · exact x.2
      · exact y.2

/-- Any finite graph admitting a `κ`-clique cut has at least `3` vertices. -/
theorem IsKappaCliqueCut.three_le_natCard {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsKappaCliqueCut G S) : 3 ≤ Nat.card V := by
  have hadd := Set.ncard_add_ncard_compl S
  have h1 := hS.ncard_pos
  have h2 := hS.two_le_ncard_compl
  omega

/-- A graph with a `κ`-clique cut `S` is `S.ncard`-vertex-connected. -/
theorem IsKappaCliqueCut.isVertexConnected {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) : G.IsVertexConnected S.ncard := by
  have _ : Nonempty V := hS.connected.nonempty
  exact (isVertexConnected_iff_le_vertexConnectivity S.ncard).mpr
    hS.ncard_eq_vertexConnectivity.le

/-- Every vertex in a finite graph with a `κ`-clique cut `S` has degree at least `S.ncard`. -/
theorem IsKappaCliqueCut.ncard_le_ncard_neighborSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsKappaCliqueCut G S) (v : V) :
    S.ncard ≤ (G.neighborSet v).ncard := by
  have hcard := hS.three_le_natCard
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v
  have hle : (S.ncard : ℕ∞) ≤ (localConnectivity G v u : ℕ∞) :=
    hS.ncard_eq_vertexConnectivity.trans_le (vertexConnectivity_le_localConnectivity huv.symm)
  have hle_nat : S.ncard ≤ localConnectivity G v u := by exact_mod_cast hle
  exact hle_nat.trans
    ((localConnectivity_le_min_ncard_neighborSet huv.symm).trans (min_le_left _ _))

private theorem walk_stays_in_component {V : Type*} {G : SimpleGraph V} {S : Set V} {s : V}
    {C : (G.induce Sᶜ).ConnectedComponent}
    (hno : ∀ z : ↑Sᶜ, z ∈ C.supp → ¬ G.Adj s z.1) {b : V} :
    ∀ {a : V} (p : G.Walk a b), a ∈ Subtype.val '' C.supp →
      (∀ w ∈ p.support, w ∉ S \ {s}) → b ∈ Subtype.val '' C.supp
  | _, .nil, ha, _ => ha
  | _, @Walk.cons _ _ _ c _ hadj q, ha, hp => by
    rcases ha with ⟨z, hz, rfl⟩
    have hc_mem : c ∈ (Walk.cons hadj q).support := by
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ q.start_mem_support
    have hc_not_diff : c ∉ S \ {s} := hp c hc_mem
    by_cases hcS : c ∈ S
    · have hcs : c = s := by
        by_contra hne
        exact hc_not_diff ⟨hcS, hne⟩
      subst hcs
      exact (hno z hz hadj.symm).elim
    · have hadj' : (G.induce Sᶜ).Adj z ⟨c, hcS⟩ := hadj
      have hcC : (⟨c, hcS⟩ : ↑Sᶜ) ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hz ⊢
        exact (ConnectedComponent.sound ⟨hadj'.toWalk⟩).symm.trans hz
      refine walk_stays_in_component hno q ⟨⟨c, hcS⟩, hcC, rfl⟩ fun w hw ↦ hp w ?_
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ hw

/-- Every vertex `s ∈ S` of a `κ`-clique cut `S` has at least one neighbor in every connected
component `C` of `G - S`. -/
theorem IsKappaCliqueCut.exists_adj_mem_component {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsKappaCliqueCut G S) {s : V} (hs : s ∈ S)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    ∃ z : ↑Sᶜ, z ∈ C.supp ∧ G.Adj s z.1 := by
  by_contra! hno
  have _ : Nontrivial (G.induce Sᶜ).ConnectedComponent := hS.nontrivial_connectedComponent
  obtain ⟨C', hC'⟩ := exists_ne C
  obtain ⟨x, hx⟩ := C.nonempty_supp
  obtain ⟨y, hy⟩ := C'.nonempty_supp
  have hencard : (S \ {s}).encard < (S.ncard : ℕ∞) := by
    rw [← (Set.toFinite (S \ {s})).cast_ncard_eq, Set.ncard_sdiff_singleton_of_mem hs]
    have hpos := hS.ncard_pos
    exact_mod_cast Nat.sub_lt hpos Nat.zero_lt_one
  have hx_not : x.1 ∉ S \ {s} := fun h ↦ x.2 h.1
  have hy_not : y.1 ∉ S \ {s} := fun h ↦ y.2 h.1
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp
    (hS.isVertexConnected.isVertexReachable x.1 y.1) hencard hx_not hy_not
  rcases walk_stays_in_component hno p ⟨x, hx, rfl⟩ hp with ⟨z, hz, hzy⟩
  have hzy' : z = y := Subtype.ext hzy
  subst hzy'
  rw [ConnectedComponent.mem_supp_iff] at hz hy
  exact hC' (hy.symm.trans hz)

private theorem ncard_neighborSet_sSubgraph_eq {V : Type*} {G : SimpleGraph V} {S : Set V}
    (C : (G.induce Sᶜ).ConnectedComponent) (x : sSubgraphSet S C) :
    ((sSubgraph G S C).neighborSet x).ncard =
      (G.neighborSet x.1 ∩ sSubgraphSet S C).ncard := by
  have himg : Subtype.val '' ((sSubgraph G S C).neighborSet x) =
      G.neighborSet x.1 ∩ sSubgraphSet S C := by
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
    · rintro ⟨hw_adj, hw_mem⟩
      exact ⟨⟨w, hw_mem⟩, hw_adj, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Every vertex `u` of an `S`-subgraph outside `S` has the same degree in `sSubgraph G S C` as
in `G`. -/
theorem ncard_neighborSet_sSubgraph_of_notMem {V : Type*} {G : SimpleGraph V} {S : Set V}
    (C : (G.induce Sᶜ).ConnectedComponent) {u : sSubgraphSet S C} (hu : u.1 ∉ S) :
    ((sSubgraph G S C).neighborSet u).ncard = (G.neighborSet u.1).ncard := by
  rw [ncard_neighborSet_sSubgraph_eq]
  have huC : (⟨u.1, hu⟩ : ↑Sᶜ) ∈ C.supp := by
    rcases mem_sSubgraphSet_iff.mp u.2 with ⟨_, hC⟩ | hS
    · exact hC
    · exact (hu hS).elim
  have hsub : G.neighborSet u.1 ⊆ sSubgraphSet S C := by
    intro w hw
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · refine mem_sSubgraphSet_iff.mpr (Or.inl ⟨hwS, ?_⟩)
      have hadj' : (G.induce Sᶜ).Adj ⟨u.1, hu⟩ ⟨w, hwS⟩ := hw
      rw [ConnectedComponent.mem_supp_iff] at huC ⊢
      exact (ConnectedComponent.sound ⟨hadj'.toWalk⟩).symm.trans huC
  rw [Set.inter_eq_left.mpr hsub]

/-- Every vertex `s ∈ S` of a `κ`-clique cut has strictly smaller degree in each `S`-subgraph
`sSubgraph G S C` than in `G`. -/
theorem IsKappaCliqueCut.ncard_neighborSet_sSubgraph_lt_of_mem {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsKappaCliqueCut G S)
    (C : (G.induce Sᶜ).ConnectedComponent) {s : V} (hs : s ∈ S) :
    ((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard < (G.neighborSet s).ncard := by
  rw [ncard_neighborSet_sSubgraph_eq]
  have _ : Nontrivial (G.induce Sᶜ).ConnectedComponent := hS.nontrivial_connectedComponent
  obtain ⟨C', hC'⟩ := exists_ne C
  obtain ⟨z, hzC', hadj⟩ := hS.exists_adj_mem_component hs C'
  refine Set.ncard_lt_ncard (ssubset_iff_subset_not_subset.mpr
    ⟨Set.inter_subset_left, fun hsub ↦ ?_⟩) (Set.toFinite _)
  have hz_mem : z.1 ∈ sSubgraphSet S C := (hsub hadj).2
  rcases mem_sSubgraphSet_iff.mp hz_mem with ⟨_, hzC⟩ | hzS
  · rw [ConnectedComponent.mem_supp_iff] at hzC hzC'
    exact hC' (hzC'.symm.trans hzC)
  · exact z.2 hzS

/-- Every vertex `s ∈ S` of a `κ`-clique cut has degree at least `S.ncard` in every `S`-subgraph
`sSubgraph G S C`. -/
theorem IsKappaCliqueCut.ncard_neighborSet_sSubgraph_ge_of_mem {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsKappaCliqueCut G S)
    (C : (G.induce Sᶜ).ConnectedComponent) {s : V} (hs : s ∈ S) :
    S.ncard ≤ ((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard := by
  rw [ncard_neighborSet_sSubgraph_eq]
  obtain ⟨z, hzC, hadj⟩ := hS.exists_adj_mem_component hs C
  have hsub : insert z.1 (S \ {s}) ⊆ G.neighborSet s ∩ sSubgraphSet S C := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨hxS, hxs⟩
    · exact ⟨hadj, Or.inl ⟨z, hzC, rfl⟩⟩
    · exact ⟨hS.isClique hs hxS (Ne.symm hxs), Or.inr hxS⟩
  have hcard : (insert z.1 (S \ {s})).ncard = S.ncard := by
    have hz_not : z.1 ∉ S \ {s} := fun h ↦ z.2 h.1
    rw [Set.ncard_insert_of_notMem hz_not (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hs]
    have hpos := hS.ncard_pos
    omega
  exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Degree decomposition of `s ∈ S` across the `S`-subgraphs `sSubgraph G S C`. -/
theorem IsKappaCliqueCut.ncard_neighborSet_eq_sum_sSubgraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsKappaCliqueCut G S)
    [Fintype (G.induce Sᶜ).ConnectedComponent] {s : V} (hs : s ∈ S) :
    (G.neighborSet s).ncard =
      (S.ncard - 1) +
        ∑ C : (G.induce Sᶜ).ConnectedComponent,
          (((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard - (S.ncard - 1)) := by
  classical
  let _ := Fintype.ofFinite V
  have hS_inter : G.neighborSet s ∩ S = S \ {s} := by
    ext x
    refine ⟨fun ⟨hadj, hxS⟩ ↦ ⟨hxS, hadj.ne'⟩, fun ⟨hxS, hxs⟩ ↦ ?_⟩
    exact ⟨hS.isClique hs hxS (Ne.symm hxs), hxS⟩
  have hterm : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      ((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard - (S.ncard - 1) =
        (G.neighborSet s ∩ Subtype.val '' C.supp).ncard := by
    intro C
    rw [ncard_neighborSet_sSubgraph_eq]
    change (G.neighborSet s ∩ (Subtype.val '' C.supp ∪ S)).ncard - (S.ncard - 1) = _
    rw [Set.inter_union_distrib_left, hS_inter]
    have hdisj : Disjoint (G.neighborSet s ∩ Subtype.val '' C.supp) (S \ {s}) := by
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨_, z, _, rfl⟩ ⟨hzS, _⟩
      exact z.2 hzS
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hs]
    omega
  simp_rw [hterm]
  have hpart : (G.neighborSet s \ S).toFinset =
      Finset.univ.biUnion fun C : (G.induce Sᶜ).ConnectedComponent ↦
        (G.neighborSet s ∩ Subtype.val '' C.supp).toFinset := by
    ext x
    simp only [Set.mem_toFinset, Set.mem_sdiff, mem_neighborSet, mem_biUnion, mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨hadj, hxS⟩ ↦ ⟨(G.induce Sᶜ).connectedComponentMk ⟨x, hxS⟩, hadj, x, hxS,
      rfl, rfl⟩, ?_⟩
    rintro ⟨C, hadj, y, hyS, _, rfl⟩
    exact ⟨hadj, hyS⟩
  have hpw : ((univ : Finset (G.induce Sᶜ).ConnectedComponent) :
      Set (G.induce Sᶜ).ConnectedComponent).PairwiseDisjoint
      (fun C ↦ (G.neighborSet s ∩ Subtype.val '' C.supp).toFinset) := by
    intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    rw [Set.mem_toFinset] at hx₁ hx₂
    rcases hx₁.2 with ⟨z₁, hz₁, rfl⟩
    rcases hx₂.2 with ⟨z₂, hz₂, hval⟩
    obtain rfl : z₁ = z₂ := Subtype.ext hval.symm
    rw [ConnectedComponent.mem_supp_iff] at hz₁ hz₂
    exact hz₁.symm.trans hz₂
  have hsum : ∑ C : (G.induce Sᶜ).ConnectedComponent,
      (G.neighborSet s ∩ Subtype.val '' C.supp).ncard = (G.neighborSet s \ S).ncard := by
    simp_rw [Set.ncard_eq_toFinset_card']
    rw [hpart, Finset.card_biUnion hpw]
  rw [hsum]
  have hunion : G.neighborSet s = (G.neighborSet s ∩ S) ∪ (G.neighborSet s \ S) :=
    (Set.inter_union_sdiff _ _).symm
  have hdisj : Disjoint (G.neighborSet s ∩ S) (G.neighborSet s \ S) :=
    Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
  calc
    (G.neighborSet s).ncard
      = ((G.neighborSet s ∩ S) ∪ (G.neighborSet s \ S)).ncard := congrArg Set.ncard hunion
    _ = (G.neighborSet s ∩ S).ncard + (G.neighborSet s \ S).ncard :=
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    _ = (S.ncard - 1) + (G.neighborSet s \ S).ncard := by
      rw [hS_inter, Set.ncard_sdiff_singleton_of_mem hs]

/-! ### 4. Nested neighborhoods and the threshold graph split bridge -/

/-- A vertex subset `U` has the nested neighborhood property in `G` if `U` admits an enumeration
`σ : Fin U.ncard ≃ U` along which neighborhoods `G.neighborSet (σ i).1` are monotone with respect
to set inclusion. -/
def HasNestedNeighborhoods {V : Type*} (G : SimpleGraph V) (U : Set V) : Prop :=
  ∃ σ : Fin U.ncard ≃ U,
    ∀ ⦃i j : Fin U.ncard⦄, i ≤ j → G.neighborSet (σ i).1 ⊆ G.neighborSet (σ j).1

/-- Definitional expansion of `HasNestedNeighborhoods`. -/
theorem hasNestedNeighborhoods_def {V : Type*} (G : SimpleGraph V) (U : Set V) :
    HasNestedNeighborhoods G U =
      (∃ σ : Fin U.ncard ≃ U,
        ∀ ⦃i j : Fin U.ncard⦄, i ≤ j → G.neighborSet (σ i).1 ⊆ G.neighborSet (σ j).1) := by rfl

/-- Logical characterization of `HasNestedNeighborhoods`. -/
@[grind =]
theorem hasNestedNeighborhoods_iff {V : Type*} {G : SimpleGraph V} {U : Set V} :
    HasNestedNeighborhoods G U ↔
      ∃ σ : Fin U.ncard ≃ U,
        ∀ ⦃i j : Fin U.ncard⦄, i ≤ j → G.neighborSet (σ i).1 ⊆ G.neighborSet (σ j).1 := by rfl

/-- Equivalence of `HasNestedNeighborhoods` with the adjacent-step inclusion condition
`N_G(v_i) ⊆ N_G(v_{i+1})`. -/
theorem hasNestedNeighborhoods_iff_succ {V : Type*} {G : SimpleGraph V} {U : Set V} :
    HasNestedNeighborhoods G U ↔
      ∃ σ : Fin U.ncard ≃ U,
        ∀ (i : Fin U.ncard) (hi : i.1 + 1 < U.ncard),
          G.neighborSet (σ i).1 ⊆ G.neighborSet (σ ⟨i.1 + 1, hi⟩).1 := by
  rw [hasNestedNeighborhoods_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, fun i hi ↦ hσ (Nat.le_succ i.1)⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ, ?_⟩⟩
  intro i j hij
  have haux : ∀ k : ℕ, i.1 ≤ k → ∀ hk : k < U.ncard,
      G.neighborSet (σ i).1 ⊆ G.neighborSet (σ ⟨k, hk⟩).1 := by
    intro k hik
    induction k, hik using Nat.le_induction with
    | base => intro _; exact Set.Subset.rfl
    | succ m _ ih =>
      intro hm1
      exact (ih (Nat.lt_of_succ_lt hm1)).trans (hσ ⟨m, Nat.lt_of_succ_lt hm1⟩ hm1)
  exact haux j.1 hij j.2

/-- On finite vertex types, `HasNestedNeighborhoods G U` holds if and only if the neighborhoods of
any two vertices in `U` are comparable under `⊆`. -/
theorem hasNestedNeighborhoods_iff_pairwise_subset {V : Type*} [Finite V] {G : SimpleGraph V}
    {U : Set V} :
    HasNestedNeighborhoods G U ↔
      ∀ ⦃u v : V⦄, u ∈ U → v ∈ U →
        G.neighborSet u ⊆ G.neighborSet v ∨ G.neighborSet v ⊆ G.neighborSet u := by
  rw [hasNestedNeighborhoods_iff]
  refine ⟨fun ⟨σ, hσ⟩ u v hu hv ↦ ?_, fun hpair ↦ ?_⟩
  · let i := σ.symm ⟨u, hu⟩
    let j := σ.symm ⟨v, hv⟩
    have hi : (σ i).1 = u := congrArg Subtype.val (σ.apply_symm_apply ⟨u, hu⟩)
    have hj : (σ j).1 = v := congrArg Subtype.val (σ.apply_symm_apply ⟨v, hv⟩)
    rcases le_total i j with hij | hji
    · exact Or.inl (hi ▸ hj ▸ hσ hij)
    · exact Or.inr (hj ▸ hi ▸ hσ hji)
  · classical
    let _ := Fintype.ofFinite V
    have heq : U.ncard = Fintype.card U := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    let e₀ : Fin U.ncard ≃ U := (finCongr heq).trans (Fintype.equivFin U).symm
    let f : Fin U.ncard → ℕ := fun i ↦ (G.neighborSet (e₀ i).1).ncard
    let π : Equiv.Perm (Fin U.ncard) := Tuple.sort f
    let σ : Fin U.ncard ≃ U := π.trans e₀
    refine ⟨σ, fun i j hij ↦ ?_⟩
    have hmon : (G.neighborSet (σ i).1).ncard ≤ (G.neighborSet (σ j).1).ncard :=
      Tuple.monotone_sort f hij
    rcases hpair (σ i).2 (σ j).2 with hsub | hsub
    · exact hsub
    · have heq_set := Set.eq_of_subset_of_ncard_le hsub hmon (Set.toFinite _)
      exact heq_set.symm.subset

/-- Hereditary closure of `HasNestedNeighborhoods` under subset inclusion on finite graphs. -/
theorem HasNestedNeighborhoods.mono {V : Type*} [Finite V] {G : SimpleGraph V} {U W : Set V}
    (hW : HasNestedNeighborhoods G W) (hUW : U ⊆ W) :
    HasNestedNeighborhoods G U := by
  rw [hasNestedNeighborhoods_iff_pairwise_subset] at hW ⊢
  exact fun u v hu hv ↦ hW (hUW hu) (hUW hv)

/-- A finite graph `G` is a threshold graph if and only if `G` admits a split partition `(K, I)`
whose independent part `I` has the nested neighborhood property in `G`. -/
theorem isThresholdGraph_iff_exists_isSplitPartition_hasNestedNeighborhoods {V : Type*}
    [Finite V] {G : SimpleGraph V} :
    G.IsThresholdGraph ↔
      ∃ K I : Set V, G.IsSplitPartition K I ∧ HasNestedNeighborhoods G I := by
  refine ⟨fun hG ↦ ?_, ?_⟩
  · rcases hG.isSplit with ⟨K, I, hKI⟩
    refine ⟨K, I, hKI, hasNestedNeighborhoods_iff_pairwise_subset.mpr ?_⟩
    rcases isThresholdGraph_iff.mp hG with ⟨w, t, rfl⟩
    intro u v hu hv
    rcases le_total (w u) (w v) with hw | hw
    · refine Or.inl fun z hz ↦ weightedThresholdGraph_neighbor_mono hz hw ?_
      rintro rfl
      have hadj : (weightedThresholdGraph w t).Adj u v := hz
      exact hKI.isIndepSet hu hv hadj.ne hadj
    · refine Or.inr fun z hz ↦ weightedThresholdGraph_neighbor_mono hz hw ?_
      rintro rfl
      have hadj : (weightedThresholdGraph w t).Adj v u := hz
      exact hKI.isIndepSet hv hu hadj.ne hadj
  · rintro ⟨K, I, hKI, hnest⟩
    have hsplit : G.IsSplit := ⟨K, I, hKI⟩
    rw [isThresholdGraph_iff_forbidden]
    refine ⟨⟨fun f ↦ ?_⟩, hsplit.isEmpty_cycleGraph_four_embedding,
      hsplit.isEmpty_twoK2Graph_embedding⟩
    have hf0 : f 0 ∈ I := by
      rcases hKI.mem_or_mem (f 0) with hf0K | hf0I
      · have hf2I : f 2 ∈ I := (hKI.mem_or_mem (f 2)).resolve_left fun hf2K ↦ by
          have hadj : (pathGraph 4).Adj 0 2 :=
            f.map_rel_iff.mp (hKI.isClique hf0K hf2K (f.injective.ne (by decide)))
          exact absurd hadj (by decide)
        have hf3I : f 3 ∈ I := (hKI.mem_or_mem (f 3)).resolve_left fun hf3K ↦ by
          have hadj : (pathGraph 4).Adj 0 3 :=
            f.map_rel_iff.mp (hKI.isClique hf0K hf3K (f.injective.ne (by decide)))
          exact absurd hadj (by decide)
        have hadj23 : G.Adj (f 2) (f 3) := f.map_rel_iff.mpr (by decide)
        exact (hKI.isIndepSet hf2I hf3I hadj23.ne hadj23).elim
      · exact hf0I
    have hf3 : f 3 ∈ I := by
      rcases hKI.mem_or_mem (f 3) with hf3K | hf3I
      · have hf1I : f 1 ∈ I := (hKI.mem_or_mem (f 1)).resolve_left fun hf1K ↦ by
          have hadj : (pathGraph 4).Adj 1 3 :=
            f.map_rel_iff.mp (hKI.isClique hf1K hf3K (f.injective.ne (by decide)))
          exact absurd hadj (by decide)
        have hadj01 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
        exact (hKI.isIndepSet hf0 hf1I hadj01.ne hadj01).elim
      · exact hf3I
    rcases (hasNestedNeighborhoods_iff_pairwise_subset.mp hnest) hf0 hf3 with hsub | hsub
    · have hadj01 : G.Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
      have hadj31 : (pathGraph 4).Adj 3 1 := f.map_rel_iff.mp (hsub hadj01)
      exact absurd hadj31 (by decide)
    · have hadj32 : G.Adj (f 3) (f 2) := f.map_rel_iff.mpr (by decide)
      have hadj02 : (pathGraph 4).Adj 0 2 := f.map_rel_iff.mp (hsub hadj32)
      exact absurd hadj02 (by decide)

private theorem neighborSet_subset_clique_of_isSplitPartition {V : Type*} {G : SimpleGraph V}
    {K I : Set V} (hKI : G.IsSplitPartition K I) {v : V} (hv : v ∈ I) :
    G.neighborSet v ⊆ K := by
  intro w hw
  exact (hKI.mem_or_mem w).resolve_right fun hwI ↦ hKI.isIndepSet hv hwI hw.ne hw

/-- Every finite threshold graph `G` admits a split partition `(K, I)` in which `K` is a maximum
clique (`K.ncard = G.cliqueNum`), `I` has the nested neighborhood property, and every `v ∈ I`
satisfies `G.neighborSet v ⊂ K`. -/
theorem exists_maxClique_isSplitPartition_hasNestedNeighborhoods {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    ∃ K I : Set V, G.IsSplitPartition K I ∧ K.ncard = G.cliqueNum ∧
      HasNestedNeighborhoods G I ∧ ∀ v ∈ I, G.neighborSet v ⊂ K := by
  classical
  let _ := Fintype.ofFinite V
  rcases isThresholdGraph_iff_exists_isSplitPartition_hasNestedNeighborhoods.mp hG with
    ⟨K₀, I₀, hKI₀, hnest₀⟩
  suffices ∃ K I : Set V, G.IsSplitPartition K I ∧ HasNestedNeighborhoods G I ∧
      ∀ v ∈ I, G.neighborSet v ⊂ K by
    rcases this with ⟨K, I, hKI, hnest, hssub⟩
    refine ⟨K, I, hKI, ?_, hnest, hssub⟩
    have hcliq : G.IsClique (K.toFinset : Set V) := by simpa using hKI.isClique
    have hind : G.IsIndepSet (K.toFinset : Set V)ᶜ := by
      simpa [← hKI.eq_compl_right] using hKI.isIndepSet
    have hmax : ∀ u ∉ K.toFinset, ∃ s ∈ K.toFinset, ¬ G.Adj u s := by
      intro u hu
      have huI : u ∈ I := (hKI.mem_or_mem u).resolve_left (Set.mem_toFinset.not.mp hu)
      obtain ⟨s, hsK, hns⟩ := Set.exists_of_ssubset (hssub u huI)
      exact ⟨s, Set.mem_toFinset.mpr hsK, hns⟩
    rw [cliqueNum_eq_card_of_isClique_of_isIndepSet_compl hcliq hind hmax,
      Set.ncard_eq_toFinset_card']
  by_cases hex : ∃ v₀ ∈ I₀, K₀ ⊆ G.neighborSet v₀
  · rcases hex with ⟨v₀, hv₀, hsub₀⟩
    have hKI' : G.IsSplitPartition (insert v₀ K₀) (I₀ \ {v₀}) := by
      refine ⟨Set.disjoint_left.mpr fun x hxK hxI ↦ ?_, ?_,
          hKI₀.isClique.insert fun k hk _ ↦ hsub₀ hk,
          hKI₀.isIndepSet.mono Set.sdiff_subset⟩
      · rcases Set.mem_insert_iff.mp hxK with rfl | hxK₀
        · exact hxI.2 rfl
        · exact Set.disjoint_left.mp hKI₀.disjoint hxK₀ hxI.1
      · ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_univ, iff_true]
        by_cases hxv : x = v₀
        · exact Or.inl (Or.inl hxv)
        · exact (hKI₀.mem_or_mem x).imp Or.inr fun hxI₀ ↦ ⟨hxI₀, hxv⟩
    refine ⟨insert v₀ K₀, I₀ \ {v₀}, hKI', hnest₀.mono Set.sdiff_subset, fun v hv ↦ ?_⟩
    refine ssubset_iff_subset_not_subset.mpr
      ⟨neighborSet_subset_clique_of_isSplitPartition hKI' hv, fun hsub ↦ ?_⟩
    have hadj : G.Adj v v₀ := hsub (Set.mem_insert v₀ K₀)
    exact hKI₀.isIndepSet hv.1 hv₀ hv.2 hadj
  · push Not at hex
    refine ⟨K₀, I₀, hKI₀, hnest₀, fun v hv ↦ ?_⟩
    exact ssubset_iff_subset_not_subset.mpr
      ⟨neighborSet_subset_clique_of_isSplitPartition hKI₀ hv, hex v hv⟩

end Papers.arxiv_2509_14393
