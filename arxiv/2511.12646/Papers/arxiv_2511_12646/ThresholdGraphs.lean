module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjin Wu, Ulrik Brandes, "Global
   synchronization beyond dense graphs: the case of threshold graphs", arXiv:2511.12646,
   https://arxiv.org/abs/2511.12646. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12646.Defs
public import PaperLib.Combinatorics.SimpleGraph.ThresholdCreation
public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import PaperLib.Analysis.Convex.Majorization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold Graph Characterizations, Density, Majorization, and Minimum Degrees

This module formalizes Section 2 of Wu–Brandes (`arXiv:2511.12646`, `02_threshold_graphs.tex`)
under standard Lean axioms on canonical `SimpleGraph`, `TauCeti.MajorizedBy`, and
`IsThresholdConstructible` carriers:

1. **Five-way characterization**:
   - `HasNonstrictThresholdWeights` and `isThresholdGraph_iff_hasNonstrictThresholdWeights`.
   - `HasNestedNeighborhoods` and `isThresholdGraph_iff_hasNestedNeighborhoods`.
   - `isThresholdConstructible_iff_exists_creationThresholdGraph` and
     `isThresholdGraph_iff_isThresholdConstructible`.
   - Five-way `List.TFAE` equivalence `tfae_isThresholdGraph`.
2. **Realizing all edge densities**: `exists_thresholdGraph_card_edges`.
3. **Peled–Srinivasan majorization**:
   - `IsThresholdDegreeSeq`, `StrictlyMajorizedBy`, and
     `isThresholdDegreeSeq_iff_not_strictlyMajorized`.
4. **Realizing all minimum degrees**:
   - `exists_thresholdGraph_connected_minDegree` and
     `exists_thresholdGraph_connected_degree_bounds`.

## Formalization Notes

None in this module. Note that in the density lemma for `n = 2, 3`, `m < n - 1` still implies
`m ≤ (n - 1).choose 2`, even though `n - 1 ≤ (n - 1).choose 2` itself holds only for `n ≥ 4`.
-/

public section

namespace Papers.arxiv_2511_12646

open SimpleGraph

/-! ### Characterizations of Threshold Graphs -/

section Characterization

/-- A simple graph admits *nonstrict threshold weights* if there exist vertex weights `w : V → ℝ`
and a threshold `t : ℝ` such that distinct vertices `u ≠ v` are adjacent iff `t ≤ w u + w v`. -/
def HasNonstrictThresholdWeights {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (w : V → ℝ) (t : ℝ), ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ t ≤ w u + w v

/-- Definitional unfolding of `HasNonstrictThresholdWeights`. -/
theorem hasNonstrictThresholdWeights_def {V : Type*} (G : SimpleGraph V) :
    HasNonstrictThresholdWeights G =
      (∃ (w : V → ℝ) (t : ℝ), ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ t ≤ w u + w v) := by
  rw [HasNonstrictThresholdWeights]

/-- Logical characterization of `HasNonstrictThresholdWeights`. -/
@[simp] theorem hasNonstrictThresholdWeights_iff {V : Type*} {G : SimpleGraph V} :
    HasNonstrictThresholdWeights G ↔
      ∃ (w : V → ℝ) (t : ℝ), ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ t ≤ w u + w v := by
  rw [hasNonstrictThresholdWeights_def]

/-- A simple graph has *nested neighborhoods* if for every pair of distinct vertices `u ≠ v`,
either `N(u) ⊆ N[v]` or `N(v) ⊆ N[u]`. -/
def HasNestedNeighborhoods {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v →
    G.neighborSet u ⊆ insert v (G.neighborSet v) ∨ G.neighborSet v ⊆ insert u (G.neighborSet u)

/-- Definitional unfolding of `HasNestedNeighborhoods`. -/
theorem hasNestedNeighborhoods_def {V : Type*} (G : SimpleGraph V) :
    HasNestedNeighborhoods G = (∀ u v : V, u ≠ v →
      G.neighborSet u ⊆ insert v (G.neighborSet v) ∨
        G.neighborSet v ⊆ insert u (G.neighborSet u)) := by
  rw [HasNestedNeighborhoods]

/-- Logical characterization of `HasNestedNeighborhoods`. -/
@[simp] theorem hasNestedNeighborhoods_iff {V : Type*} {G : SimpleGraph V} :
    HasNestedNeighborhoods G ↔ ∀ u v : V, u ≠ v →
      G.neighborSet u ⊆ insert v (G.neighborSet v) ∨
        G.neighborSet v ⊆ insert u (G.neighborSet u) := by
  rw [hasNestedNeighborhoods_def]

/-- On any finite graph, strict threshold weights (`SimpleGraph.IsThresholdGraph`) are equivalent
to nonstrict threshold weights (`HasNonstrictThresholdWeights`). -/
theorem isThresholdGraph_iff_hasNonstrictThresholdWeights {V : Type*} [Finite V]
    {G : SimpleGraph V} : G.IsThresholdGraph ↔ HasNonstrictThresholdWeights G := by
  cases nonempty_fintype V; classical
  rw [SimpleGraph.isThresholdGraph_iff, hasNonstrictThresholdWeights_iff]
  constructor
  · rintro ⟨w, t, rfl⟩
    let P : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ t < w p.1 + w p.2
    by_cases hP : P.Nonempty
    · let S : Finset ℝ := P.image fun p ↦ w p.1 + w p.2
      let t' : ℝ := S.min' (hP.image _)
      have ht' : t < t' := (Finset.lt_min'_iff _ _).mpr fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact (Finset.mem_filter.mp hp).2.2
      refine ⟨w, t', fun u v ↦ ?_⟩
      rw [SimpleGraph.weightedThresholdGraph_adj]
      refine and_congr_right fun huv ↦ ⟨fun hlt ↦ Finset.min'_le S _ ?_, lt_of_lt_of_le ht'⟩
      exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩, rfl⟩
    · refine ⟨fun _ ↦ 0, 1, fun u v ↦ ?_⟩
      rw [SimpleGraph.weightedThresholdGraph_adj]
      exact ⟨fun ⟨huv, hlt⟩ ↦ False.elim
        (hP ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩⟩),
        fun ⟨_, hle⟩ ↦ by linarith⟩
  · rintro ⟨w, t, hadj⟩
    let Q : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ w p.1 + w p.2 < t
    by_cases hQ : Q.Nonempty
    · let S : Finset ℝ := Q.image fun p ↦ w p.1 + w p.2
      let m : ℝ := S.max' (hQ.image _)
      have hm : m < t := (Finset.max'_lt_iff _ _).mpr fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact (Finset.mem_filter.mp hp).2.2
      refine ⟨w, (m + t) / 2, ?_⟩; ext u v
      rw [hadj, SimpleGraph.weightedThresholdGraph_adj]
      refine and_congr_right fun huv ↦ ⟨fun _ ↦ by linarith, fun hlt ↦ ?_⟩
      by_contra! hlt'
      have hle : w u + w v ≤ m := Finset.le_max' S _ (Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt'⟩, rfl⟩)
      linarith
    · refine ⟨w, t - 1, ?_⟩; ext u v
      rw [hadj, SimpleGraph.weightedThresholdGraph_adj]
      refine and_congr_right fun huv ↦ ⟨fun _ ↦ by linarith, fun _ ↦ ?_⟩
      by_contra! hlt'
      exact hQ ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt'⟩⟩

/-- Every threshold graph has nested neighborhoods. -/
theorem hasNestedNeighborhoods_of_isThresholdGraph {V : Type*} {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) : HasNestedNeighborhoods G := by
  rw [SimpleGraph.isThresholdGraph_iff] at hG
  rcases hG with ⟨w, t, rfl⟩
  intro u v _
  have hstep : ∀ {a b : V}, w a ≤ w b →
      (weightedThresholdGraph w t).neighborSet a ⊆
        insert b ((weightedThresholdGraph w t).neighborSet b) := by
    intro a b hw z hz; rw [SimpleGraph.mem_neighborSet] at hz
    by_cases hzb : z = b
    · exact hzb ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem b
        (SimpleGraph.weightedThresholdGraph_neighbor_mono hz hw (Ne.symm hzb))
  exact (le_total (w u) (w v)).imp hstep hstep

/-- Any graph with nested neighborhoods excludes induced `P₄`, `C₄`, and `2K₂`. -/
theorem HasNestedNeighborhoods.isEmpty_forbidden {V : Type*} {G : SimpleGraph V}
    (hG : HasNestedNeighborhoods G) :
    IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧
      IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.twoK2Graph ↪g G) := by
  have h4 : ∀ {a b c d : V}, a ≠ b → c ≠ b → d ≠ a →
      G.Adj a c → G.Adj b d → ¬ G.Adj b c → ¬ G.Adj a d → False := by
    intro a b c d hab hcb hda hac hbd hbc had
    rcases hG a b hab with h | h
    · exact (h hac).elim hcb hbc
    · exact (h hbd).elim hda had
  refine ⟨⟨fun f ↦ h4 (a := f 0) (b := f 3) (c := f 1) (d := f 2)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_adj_iff.mpr (by rw [SimpleGraph.pathGraph_adj]; decide))
      (f.map_adj_iff.mpr (by rw [SimpleGraph.pathGraph_adj]; decide))
      (by rw [f.map_adj_iff, SimpleGraph.pathGraph_adj]; decide)
      (by rw [f.map_adj_iff, SimpleGraph.pathGraph_adj]; decide)⟩,
    ⟨fun f ↦ h4 (a := f 0) (b := f 1) (c := f 3) (d := f 2)
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_adj_iff.mpr (by rw [SimpleGraph.cycleGraph_adj]; decide))
      (f.map_adj_iff.mpr (by rw [SimpleGraph.cycleGraph_adj]; decide))
      (by rw [f.map_adj_iff, SimpleGraph.cycleGraph_adj]; decide)
      (by rw [f.map_adj_iff, SimpleGraph.cycleGraph_adj]; decide)⟩,
    ⟨fun f ↦ h4 (a := f (.inl 0)) (b := f (.inr 0)) (c := f (.inl 1)) (d := f (.inr 1))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_adj_iff.mpr (SimpleGraph.twoK2Graph_adj_inl.mpr (by decide)))
      (f.map_adj_iff.mpr (SimpleGraph.twoK2Graph_adj_inr.mpr (by decide)))
      (by rw [f.map_adj_iff, SimpleGraph.twoK2Graph_adj]
          rintro (⟨_, _, _, ha, _⟩ | ⟨_, _, _, _, ha⟩) <;> cases ha)
      (by rw [f.map_adj_iff, SimpleGraph.twoK2Graph_adj]
          rintro (⟨_, _, _, _, ha⟩ | ⟨_, _, _, ha, _⟩) <;> cases ha)⟩⟩

/-- On any finite graph, being a threshold graph is equivalent to having nested neighborhoods. -/
theorem isThresholdGraph_iff_hasNestedNeighborhoods {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.IsThresholdGraph ↔ HasNestedNeighborhoods G :=
  ⟨hasNestedNeighborhoods_of_isThresholdGraph, fun h ↦
    SimpleGraph.isThresholdGraph_iff_isEmpty_forbidden.mpr h.isEmpty_forbidden⟩

private def isoInduceCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) (v₀ : V) :
    H.induce ({e.symm v₀}ᶜ : Set W) ≃g G.induce ({v₀}ᶜ : Set V) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (Set.mem_singleton_iff.mpr
        (by simp [← Set.mem_singleton_iff.mp h]))⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (Set.mem_singleton_iff.mpr
        (e.symm.injective (Set.mem_singleton_iff.mp h)))⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' := fun {x y} ↦ e.map_rel_iff

/-- Constructibility of threshold graphs is invariant under graph isomorphism across arbitrary
universes. -/
theorem isThresholdConstructible_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) (hG : IsThresholdConstructible G) : IsThresholdConstructible H := by
  induction hG generalizing W with
  | singleton => let := e.toEquiv.unique; exact IsThresholdConstructible.singleton H
  | @addIsolated _ _ v₀ hv₀ _ ih =>
    exact IsThresholdConstructible.addIsolated (e.symm v₀)
      (fun x hx ↦ hv₀ (e x) (by simpa using e.map_adj_iff.mpr hx)) (ih (isoInduceCompl e v₀))
  | @addUniversal _ _ v₀ hv₀ _ ih =>
    exact IsThresholdConstructible.addUniversal (e.symm v₀)
      (fun x hx ↦ e.map_adj_iff.mp (by
        simpa using hv₀ fun h ↦ hx (e.injective (by simpa using h))))
      (ih (isoInduceCompl e v₀))

/-- Graph isomorphism preserves `IsThresholdConstructible`. -/
theorem isThresholdConstructible_iff_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsThresholdConstructible G ↔ IsThresholdConstructible H :=
  ⟨isThresholdConstructible_of_iso e.symm, isThresholdConstructible_of_iso e⟩

private noncomputable def creationAppendEquiv {V : Type*} {G : SimpleGraph V} (v₀ : V)
    (b : List Bool) (a : Bool) (e' : G.induce ({v₀}ᶜ : Set V) ≃g creationThresholdGraph b) :
    V ≃ Fin (b ++ [a]).length := by
  classical
  refine
    { toFun := fun v ↦ if hv : v = v₀ then ⟨b.length, by simp⟩
        else ⟨(e' ⟨v, hv⟩).1, Nat.lt_succ_of_lt (e' ⟨v, hv⟩).isLt |>.trans_eq (by simp)⟩
      invFun := fun i ↦ if hi : i.1 < b.length then (e'.symm ⟨i.1, hi⟩).1 else v₀
      left_inv := fun v ↦ by
        by_cases hv : v = v₀
        · simp [hv]
        · simp [hv, (e' ⟨v, hv⟩).isLt]
      right_inv := fun i ↦ by
        dsimp only; by_cases hi : i.1 < b.length
        · have hne : (e'.symm ⟨i.1, hi⟩).1 ≠ v₀ := (e'.symm ⟨i.1, hi⟩).2
          simp [hi, hne]
        · have hlt : i.1 < b.length + 1 := by simpa using i.isLt
          simp [Fin.ext_iff, show i.1 = b.length by omega] }

private noncomputable def creationAppendIso {V : Type*} {G : SimpleGraph V} (v₀ : V)
    (b : List Bool) (a : Bool) (e' : G.induce ({v₀}ᶜ : Set V) ≃g creationThresholdGraph b)
    (hstep : ∀ y, y ≠ v₀ → (G.Adj v₀ y ↔ a = true)) :
    G ≃g creationThresholdGraph (b ++ [a]) := by
  classical
  refine { toEquiv := creationAppendEquiv v₀ b a e', map_rel_iff' := fun {x y} ↦ ?_ }
  dsimp only [creationAppendEquiv, Equiv.coe_fn_mk]
  by_cases hx : x = v₀ <;> by_cases hy : y = v₀
  · subst hx hy; simp
  · subst hx
    have hlt := (e' ⟨y, hy⟩).isLt
    have hne : (⟨b.length, by simp⟩ : Fin (b ++ [a]).length) ≠
        ⟨(e' ⟨y, hy⟩).1, Nat.lt_succ_of_lt hlt |>.trans_eq (by simp)⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [↓reduceDIte, hy, creationThresholdGraph_adj, hne, ne_eq, not_false_eq_true,
      true_and]
    rw [List.getElem_append_right (le_max_left _ _)]; simp [hstep y hy]
  · subst hy
    have hlt := (e' ⟨x, hx⟩).isLt
    have hne : (⟨(e' ⟨x, hx⟩).1, Nat.lt_succ_of_lt hlt |>.trans_eq (by simp)⟩ :
          Fin (b ++ [a]).length) ≠ ⟨b.length, by simp⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp only [hx, ↓reduceDIte, creationThresholdGraph_adj, hne, ne_eq, not_false_eq_true,
      true_and]
    rw [List.getElem_append_right (le_max_right _ _), G.adj_comm]; simp [hstep x hx]
  · simp only [hx, ↓reduceDIte, hy, creationThresholdGraph_adj, ne_eq, Fin.ext_iff]
    rw [List.getElem_append_left (max_lt (e' ⟨x, hx⟩).isLt (e' ⟨y, hy⟩).isLt)]
    simpa only [induce_adj, creationThresholdGraph_adj, ne_eq, Fin.ext_iff] using
      e'.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

private def creationThresholdDropLastIso (b : List Bool) (a : Bool) :
    (SimpleGraph.creationThresholdGraph (b ++ [a])).induce
        ({(⟨b.length, by simp⟩ : Fin (b ++ [a]).length)}ᶜ : Set (Fin (b ++ [a]).length)) ≃g
      SimpleGraph.creationThresholdGraph b where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, Nat.lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (by simpa using x.1.isLt)) (fun h ↦ x.2 (Fin.ext h))⟩
      invFun := fun i ↦ ⟨⟨i.1, Nat.lt_succ_of_lt i.isLt |>.trans_eq (by simp)⟩,
        fun h ↦ Nat.ne_of_lt i.isLt (congrArg Fin.val h)⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  map_rel_iff' {x y} := by
    have hx : x.1.1 < b.length := Nat.lt_of_le_of_ne
      (Nat.lt_succ_iff.mp (by simpa using x.1.isLt)) (fun h ↦ x.2 (Fin.ext h))
    have hy : y.1.1 < b.length := Nat.lt_of_le_of_ne
      (Nat.lt_succ_iff.mp (by simpa using y.1.isLt)) (fun h ↦ y.2 (Fin.ext h))
    simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, SimpleGraph.creationThresholdGraph_adj,
      ne_eq, Fin.ext_iff]
    rw [List.getElem_append_left (max_lt hx hy)]

/-- Every nonempty creation threshold graph `creationThresholdGraph b` is constructible. -/
theorem isThresholdConstructible_creationThresholdGraph (b : List Bool) (hb : 0 < b.length) :
    IsThresholdConstructible (SimpleGraph.creationThresholdGraph b) := by
  induction b using List.reverseRecOn with
  | nil => simp at hb
  | append_singleton b' a ih =>
    cases b' with
    | nil =>
      let : Unique (Fin [a].length) := inferInstanceAs (Unique (Fin 1))
      exact IsThresholdConstructible.singleton (SimpleGraph.creationThresholdGraph [a])
    | cons x xs =>
      let vLast : Fin ((x :: xs) ++ [a]).length := ⟨(x :: xs).length, by simp⟩
      have hind := isThresholdConstructible_of_iso
        (creationThresholdDropLastIso (x :: xs) a) (ih (by simp))
      have hw_le : ∀ w : Fin ((x :: xs) ++ [a]).length,
          max vLast.1 w.1 = (x :: xs).length := fun w ↦ by
        have hw : w.1 < (x :: xs).length + 1 := by simpa using w.isLt
        dsimp only [vLast]; omega
      cases a
      · refine IsThresholdConstructible.addIsolated vLast (fun w hw ↦ ?_) hind
        rw [SimpleGraph.creationThresholdGraph_adj] at hw
        have htrue := hw.2; rw [List.getElem_append_right (by rw [hw_le w])] at htrue
        simp [hw_le w] at htrue
      · refine IsThresholdConstructible.addUniversal vLast (fun w hw ↦ ?_) hind
        rw [SimpleGraph.creationThresholdGraph_adj]
        refine ⟨hw, ?_⟩; rw [List.getElem_append_right (by rw [hw_le w])]; simp [hw_le w]

/-- Inductive threshold constructibility (`IsThresholdConstructible`) is equivalent to being
isomorphic to `creationThresholdGraph b` for a nonempty binary sequence `b`. -/
theorem isThresholdConstructible_iff_exists_creationThresholdGraph {V : Type*}
    (G : SimpleGraph V) :
    IsThresholdConstructible G ↔
      ∃ b : List Bool, 0 < b.length ∧ Nonempty (G ≃g SimpleGraph.creationThresholdGraph b) := by
  refine ⟨fun hG ↦ ?_, fun ⟨b, hb, ⟨e⟩⟩ ↦
    isThresholdConstructible_of_iso e (isThresholdConstructible_creationThresholdGraph b hb)⟩
  induction hG with
  | @singleton W _ G' =>
    let : Unique (Fin [false].length) := inferInstanceAs (Unique (Fin 1))
    let eqv : W ≃ Fin [false].length :=
      { toFun := fun _ ↦ default
        invFun := fun _ ↦ default
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _ }
    refine ⟨[false], by decide, ⟨{ toEquiv := eqv, map_rel_iff' := fun {x y} ↦ ?_ }⟩⟩
    obtain rfl : x = y := Subsingleton.elim x y
    simp
  | @addIsolated _ _ v₀ hv₀ _ ih =>
    rcases ih with ⟨b', _, ⟨e'⟩⟩
    exact ⟨b' ++ [false], by simp, ⟨creationAppendIso v₀ b' false e' fun y _ ↦ by simp [hv₀ y]⟩⟩
  | @addUniversal _ _ v₀ hv₀ _ ih =>
    rcases ih with ⟨b', _, ⟨e'⟩⟩
    exact ⟨b' ++ [true], by simp,
      ⟨creationAppendIso v₀ b' true e' fun y hy ↦ by simp [hv₀ hy.symm]⟩⟩

/-- On finite nonempty graphs, `G.IsThresholdGraph` is equivalent to `IsThresholdConstructible G`.
-/
theorem isThresholdGraph_iff_isThresholdConstructible {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} : G.IsThresholdGraph ↔ IsThresholdConstructible G := by
  refine ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩
  · rcases SimpleGraph.isThresholdGraph_iff_exists_creationThresholdGraph.mp hG with ⟨b, _, ⟨e⟩⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact (isThresholdConstructible_iff_exists_creationThresholdGraph G).mpr
      ⟨b, Fin.pos (e v₀), ⟨e⟩⟩
  · rcases (isThresholdConstructible_iff_exists_creationThresholdGraph G).mp hG with ⟨b, _, ⟨e⟩⟩
    exact e.isThresholdGraph_iff.mpr (SimpleGraph.isThresholdGraph_creationThresholdGraph b)

/-- Five-way characterization of threshold graphs (`tfae_isThresholdGraph`): being a weighted
threshold graph, being inductively threshold-constructible, admitting nonstrict threshold weights,
excluding induced `{P₄, C₄, 2K₂}`, and having nested neighborhoods are all equivalent. -/
theorem tfae_isThresholdGraph {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    List.TFAE [G.IsThresholdGraph, IsThresholdConstructible G, HasNonstrictThresholdWeights G,
      IsEmpty (SimpleGraph.pathGraph 4 ↪g G) ∧ IsEmpty (SimpleGraph.cycleGraph 4 ↪g G) ∧
        IsEmpty (SimpleGraph.twoK2Graph ↪g G), HasNestedNeighborhoods G] := by
  tfae_have 1 ↔ 2 := isThresholdGraph_iff_isThresholdConstructible
  tfae_have 1 ↔ 3 := isThresholdGraph_iff_hasNonstrictThresholdWeights
  tfae_have 1 ↔ 4 := SimpleGraph.isThresholdGraph_iff_isEmpty_forbidden
  tfae_have 1 ↔ 5 := isThresholdGraph_iff_hasNestedNeighborhoods
  tfae_finish

end Characterization

/-! ### Realizing All Edge Densities -/

section Density

private lemma creationThresholdGraph_append_card_edges (b : List Bool) (a : Bool) :
    (SimpleGraph.creationThresholdGraph (b ++ [a])).edgeFinset.card =
      (SimpleGraph.creationThresholdGraph b).edgeFinset.card + if a then b.length else 0 := by
  let G' := SimpleGraph.creationThresholdGraph (b ++ [a])
  let G := SimpleGraph.creationThresholdGraph b
  let e : Fin (b.length + 1) ≃ Fin (b ++ [a]).length := finCongr (by simp)
  have hdeg_sum : ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      ∑ x : W, H.degree x = ∑ x : W, ∑ y : W, if H.Adj x y then 1 else 0 := by
    intro W _ H _
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
      ← Finset.sum_filter]
    congr 1; ext y; simp
  have hadj_cc : ∀ i j : Fin b.length,
      G'.Adj (e i.castSucc) (e j.castSucc) ↔ G.Adj i j := by
    intro i j
    simp only [G', G, e, SimpleGraph.creationThresholdGraph_adj, ne_eq, Fin.ext_iff,
      Fin.val_cast, Fin.val_castSucc, finCongr_apply]
    rw [List.getElem_append_left (max_lt i.isLt j.isLt)]
  have hadj_cl : ∀ i : Fin b.length,
      G'.Adj (e i.castSucc) (e (Fin.last b.length)) ↔ a = true := by
    intro i
    simp only [G', e, SimpleGraph.creationThresholdGraph_adj, ne_eq, Fin.ext_iff,
      Fin.val_cast, Fin.val_castSucc, Fin.val_last, finCongr_apply]
    rw [List.getElem_append_right (le_max_right _ _)]
    simp [Nat.ne_of_lt i.isLt]
  have hadj_lc : ∀ j : Fin b.length,
      G'.Adj (e (Fin.last b.length)) (e j.castSucc) ↔ a = true := fun j ↦ by
    rw [G'.adj_comm, hadj_cl j]
  have hsum : ∑ x, G'.degree x =
      (∑ i, G.degree i) + 2 * (if a then b.length else 0) := by
    rw [hdeg_sum G', hdeg_sum G, ← Equiv.sum_comp e fun x ↦ ∑ y, if G'.Adj x y then 1 else 0]
    have hin : ∀ x : Fin (b.length + 1),
        (∑ y : Fin (b ++ [a]).length, if G'.Adj (e x) y then 1 else 0) =
          ∑ y : Fin (b.length + 1), if G'.Adj (e x) (e y) then 1 else 0 :=
      fun x ↦ (Equiv.sum_comp e fun y ↦ if G'.Adj (e x) y then 1 else 0).symm
    simp_rw [hin, Fin.sum_univ_castSucc, hadj_cc, hadj_cl, hadj_lc, G'.loopless.irrefl]
    simp [Finset.sum_add_distrib]
    cases a <;> simp; ring
  have h1 := G'.sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  dsimp only [G', G] at h1 h2 hsum
  omega

private lemma le_choose_two_of_lt_succ {k m : ℕ} (hm : m < k + 1) : m ≤ (k + 1).choose 2 := by
  rcases k with _ | k'
  · simp; omega
  · rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hle : k' + 1 ≤ (k' + 1 + 1) * (k' + 1) / 2 :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega

private lemma exists_creationThresholdGraph_card_edges :
    ∀ n : ℕ, 0 < n → ∀ m : ℕ, m ≤ n.choose 2 →
      ∃ b : List Bool, b.length = n ∧
        (SimpleGraph.creationThresholdGraph b).edgeFinset.card = m ∧
        (n - 1 ≤ m → (SimpleGraph.creationThresholdGraph b).Connected)
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, m, hm => by
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    refine ⟨[false], rfl, ?_, fun _ ↦ ?_⟩
    · have h0 := (SimpleGraph.creationThresholdGraph [false]).sum_degrees_eq_twice_card_edges
      have hdeg : ∀ v : Fin [false].length,
          (SimpleGraph.creationThresholdGraph [false]).degree v = 0 := fun v ↦
        ((SimpleGraph.creationThresholdGraph [false]).degree_eq_zero v).mpr
          fun w hw ↦ hw.ne (Fin.ext (by
            have hv : v.1 < 1 := by simp
            have hw' : w.1 < 1 := by simp
            omega))
      simp_rw [hdeg, Finset.sum_const_zero] at h0
      omega
    · exact (SimpleGraph.connected_creationThresholdGraph_iff (by simp)).mpr (.inl rfl)
  | k + 2, _, m, hm => by
    by_cases hlt : m < k + 1
    · obtain ⟨b', hlen', hcard', _⟩ :=
        exists_creationThresholdGraph_card_edges (k + 1) (by omega) m
          (le_choose_two_of_lt_succ hlt)
      refine ⟨b' ++ [false], by simp [hlen'], ?_, fun hge ↦ by omega⟩
      rw [creationThresholdGraph_append_card_edges, hcard']; simp
    · have hchoose : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      obtain ⟨b', hlen', hcard', _⟩ :=
        exists_creationThresholdGraph_card_edges (k + 1) (by omega) (m - (k + 1)) (by omega)
      refine ⟨b' ++ [true], by simp [hlen'], ?_, fun _ ↦ ?_⟩
      · rw [creationThresholdGraph_append_card_edges, hcard', hlen']; simp; omega
      · refine (SimpleGraph.connected_creationThresholdGraph_iff (by simp)).mpr (.inr ?_)
        rw [List.getElem_append_right (by simp)]
        simp

/-- **Lemma on realizing all edge densities**: for any `n > 0` and `m ≤ n.choose 2`, there exists
a threshold graph on `Fin n` with `m` edges, which is connected whenever `n - 1 ≤ m`. -/
theorem exists_thresholdGraph_card_edges {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : m ≤ n.choose 2) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsThresholdGraph ∧ G.edgeFinset.card = m ∧ (n - 1 ≤ m → G.Connected) := by
  obtain ⟨b, hlen, hcard, hconn⟩ := exists_creationThresholdGraph_card_edges n hn m hm
  let e : Fin n ≃ Fin b.length := finCongr hlen.symm
  let G : SimpleGraph (Fin n) := (SimpleGraph.creationThresholdGraph b).comap e
  classical
  let iso : G ≃g SimpleGraph.creationThresholdGraph b := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨G, inferInstance,
    iso.isThresholdGraph_iff.mpr (SimpleGraph.isThresholdGraph_creationThresholdGraph b),
    ?_, fun hge ↦ iso.connected_iff.mpr (hconn hge)⟩
  rw [iso.card_edgeFinset_eq, hcard]

end Density

/-! ### Degree Sequence Majorization (Peled–Srinivasan) -/

section Majorization

/-- A degree sequence `d : Fin n → ℕ` is a *threshold sequence* if it is the degree sequence of
some threshold graph on `Fin n`. -/
def IsThresholdDegreeSeq {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsThresholdGraph ∧ ∀ i, G.degree i = d i

/-- Definitional unfolding of `IsThresholdDegreeSeq`. -/
theorem isThresholdDegreeSeq_def {n : ℕ} (d : Fin n → ℕ) :
    IsThresholdDegreeSeq d =
      (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsThresholdGraph ∧ ∀ i, G.degree i = d i) := by
  rw [IsThresholdDegreeSeq]

/-- Logical characterization of `IsThresholdDegreeSeq`. -/
@[simp]
theorem isThresholdDegreeSeq_iff {n : ℕ} {d : Fin n → ℕ} :
    IsThresholdDegreeSeq d ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsThresholdGraph ∧ ∀ i, G.degree i = d i := by
  rw [isThresholdDegreeSeq_def]

/-- `IsThresholdDegreeSeq` is invariant under permuting the vertex indices. -/
theorem isThresholdDegreeSeq_comp_perm {n : ℕ} {d : Fin n → ℕ} (σ : Equiv.Perm (Fin n)) :
    IsThresholdDegreeSeq (d ∘ σ) ↔ IsThresholdDegreeSeq d := by
  classical
  constructor
  · rintro ⟨G, _, hG, hdeg⟩
    let H : SimpleGraph (Fin n) := G.comap σ.symm
    let iso : H ≃g G := { toEquiv := σ.symm, map_rel_iff' := Iff.rfl }
    refine ⟨H, inferInstance, iso.isThresholdGraph_iff.mpr hG, fun i ↦ ?_⟩
    have hd : G.degree (σ.symm i) = H.degree i := iso.degree_eq i
    rw [← hd]
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hdeg (σ.symm i)
  · rintro ⟨G, _, hG, hdeg⟩
    let H : SimpleGraph (Fin n) := G.comap σ
    let iso : H ≃g G := { toEquiv := σ, map_rel_iff' := Iff.rfl }
    refine ⟨H, inferInstance, iso.isThresholdGraph_iff.mpr hG, fun i ↦ ?_⟩
    have hd : G.degree (iso i) = H.degree i := iso.degree_eq i
    rw [← hd]
    exact hdeg (σ i)

/-- `StrictlyMajorizedBy d d'` holds when `d` is majorized by `d'` (`d ≺ d'`, i.e. `d'`
majorizes `d`) and their nonincreasing rearrangements are distinct. -/
def StrictlyMajorizedBy {n : ℕ} (d d' : Fin n → ℕ) : Prop :=
  TauCeti.MajorizedBy (fun i ↦ (d i : ℝ)) (fun i ↦ (d' i : ℝ)) ∧
    TauCeti.decSort (fun i ↦ (d i : ℝ)) ≠ TauCeti.decSort (fun i ↦ (d' i : ℝ))

/-- Definitional unfolding of `StrictlyMajorizedBy`. -/
theorem strictlyMajorizedBy_def {n : ℕ} (d d' : Fin n → ℕ) :
    StrictlyMajorizedBy d d' =
      (TauCeti.MajorizedBy (fun i ↦ (d i : ℝ)) (fun i ↦ (d' i : ℝ)) ∧
        TauCeti.decSort (fun i ↦ (d i : ℝ)) ≠ TauCeti.decSort (fun i ↦ (d' i : ℝ))) := by
  rw [StrictlyMajorizedBy]

/-- Logical characterization of `StrictlyMajorizedBy`. -/
@[simp]
theorem strictlyMajorizedBy_iff {n : ℕ} {d d' : Fin n → ℕ} :
    StrictlyMajorizedBy d d' ↔
      TauCeti.MajorizedBy (fun i ↦ (d i : ℝ)) (fun i ↦ (d' i : ℝ)) ∧
        TauCeti.decSort (fun i ↦ (d i : ℝ)) ≠ TauCeti.decSort (fun i ↦ (d' i : ℝ)) := by
  rw [strictlyMajorizedBy_def]

private def permConsSuccAbove {m : ℕ} (v₀ : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases v₀ (fun j ↦ v₀.succAbove (τ j))
  invFun := v₀.succAboveCases 0 (fun j ↦ (τ.symm j).succ)
  left_inv x := by cases x using Fin.cases <;> simp
  right_inv y := by cases y using v₀.succAboveCases <;> simp

private lemma incSort_cons_of_min {m : ℕ} (x : Fin (m + 1) → ℝ) (v₀ : Fin (m + 1))
    (hmin : ∀ i, x v₀ ≤ x i) :
    TauCeti.incSort x = Fin.cons (x v₀) (TauCeti.incSort (x ∘ v₀.succAbove)) := by
  obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_incSort (x ∘ v₀.succAbove)
  let u : Fin (m + 1) → ℝ := Fin.cons (x v₀) (TauCeti.incSort (x ∘ v₀.succAbove))
  have hmono : Monotone u := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact le_rfl
      | succ j => simp only [u, Fin.cons_zero, Fin.cons_succ]; rw [hτ]; exact hmin _
    | succ i =>
      cases b using Fin.cases with
      | zero => exact absurd hab (by simp)
      | succ j =>
        exact TauCeti.incSort_monotone (x ∘ v₀.succAbove) (Fin.succ_le_succ_iff.mp hab)
  have hu_eq : u = x ∘ permConsSuccAbove v₀ τ := by
    ext k
    cases k using Fin.cases with
    | zero => simp [u, permConsSuccAbove]
    | succ j =>
      simp only [u, Fin.cons_succ, Function.comp_apply, permConsSuccAbove, Equiv.coe_fn_mk,
        Fin.cases_succ]
      rw [hτ]; rfl
  have hperm : TauCeti.incSort x = TauCeti.incSort u := by
    rw [hu_eq, TauCeti.incSort_comp_perm]
  exact hperm.trans (TauCeti.incSort_eq_self_of_monotone hmono)

private lemma decSort_cons_of_max {m : ℕ} (x : Fin (m + 1) → ℝ) (v₀ : Fin (m + 1))
    (hmax : ∀ i, x i ≤ x v₀) :
    TauCeti.decSort x = Fin.cons (x v₀) (TauCeti.decSort (x ∘ v₀.succAbove)) := by
  have hinc := incSort_cons_of_min (-x) v₀ fun i ↦ neg_le_neg (hmax i)
  have hneg_cons :
      -Fin.cons ((-x) v₀) (TauCeti.incSort ((-x) ∘ v₀.succAbove)) =
        Fin.cons (α := fun _ ↦ ℝ) (x v₀) (-TauCeti.incSort (-(x ∘ v₀.succAbove))) := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ _ => rfl
  calc
    TauCeti.decSort x = -TauCeti.incSort (-x) := by rw [TauCeti.incSort_neg, neg_neg]
    _ = -Fin.cons ((-x) v₀) (TauCeti.incSort ((-x) ∘ v₀.succAbove)) := by rw [hinc]
    _ = Fin.cons (x v₀) (-TauCeti.incSort (-(x ∘ v₀.succAbove))) := hneg_cons
    _ = Fin.cons (x v₀) (TauCeti.decSort (x ∘ v₀.succAbove)) := by
      rw [TauCeti.incSort_neg, neg_neg]

private lemma prefixSum_cons {m : ℕ} (k : ℕ) (c : ℝ) (z : Fin m → ℝ) :
    TauCeti.prefixSum (k + 1) (Fin.cons c z) = c + TauCeti.prefixSum k z := by
  simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_succ,
    Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_zero, Fin.val_succ,
    Nat.succ_lt_succ_iff, Fin.cons_succ]

private lemma majorizedBy_of_incSort_cons {m : ℕ} {x y : Fin (m + 1) → ℝ}
    {x₁ y₁ : Fin m → ℝ} {c : ℝ} (hxy : TauCeti.MajorizedBy x y)
    (hx : TauCeti.incSort x = Fin.cons c (TauCeti.incSort x₁))
    (hy : TauCeti.incSort y = Fin.cons c (TauCeti.incSort y₁)) :
    TauCeti.MajorizedBy x₁ y₁ := by
  rw [TauCeti.majorizedBy_def]
  refine ⟨TauCeti.weaklySupermajorizedBy_def.mpr fun k ↦ ?_, ?_⟩
  · have hk := TauCeti.weaklySupermajorizedBy_def.mp hxy.weaklySupermajorizedBy (k + 1)
    rw [hx, hy, prefixSum_cons, prefixSum_cons] at hk; linarith
  · have hx' : ∑ i, x i = c + ∑ j, x₁ j := by
      rw [← TauCeti.sum_incSort x, hx, Fin.sum_univ_succ, Fin.cons_zero]
      simp [TauCeti.sum_incSort]
    have hy' : ∑ i, y i = c + ∑ j, y₁ j := by
      rw [← TauCeti.sum_incSort y, hy, Fin.sum_univ_succ, Fin.cons_zero]
      simp [TauCeti.sum_incSort]
    linarith [hxy.sum_eq]

private lemma majorizedBy_of_decSort_cons {m : ℕ} {x y : Fin (m + 1) → ℝ}
    {x₁ y₁ : Fin m → ℝ} {c : ℝ} (hxy : TauCeti.MajorizedBy x y)
    (hx : TauCeti.decSort x = Fin.cons c (TauCeti.decSort x₁))
    (hy : TauCeti.decSort y = Fin.cons c (TauCeti.decSort y₁)) :
    TauCeti.MajorizedBy x₁ y₁ := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, ?_⟩
  · have hk := TauCeti.weaklySubmajorizedBy_def.mp hxy.weaklySubmajorizedBy (k + 1)
    rw [hx, hy, prefixSum_cons, prefixSum_cons] at hk; linarith
  · have hx' : ∑ i, x i = c + ∑ j, x₁ j := by
      rw [← TauCeti.sum_decSort x, hx, Fin.sum_univ_succ, Fin.cons_zero]
      simp [TauCeti.sum_decSort]
    have hy' : ∑ i, y i = c + ∑ j, y₁ j := by
      rw [← TauCeti.sum_decSort y, hy, Fin.sum_univ_succ, Fin.cons_zero]
      simp [TauCeti.sum_decSort]
    linarith [hxy.sum_eq]

private lemma majorizedBy_add_const {n : ℕ} {x y : Fin n → ℝ} (c : ℝ)
    (h : TauCeti.MajorizedBy x y) :
    TauCeti.MajorizedBy (fun i ↦ x i + c) (fun i ↦ y i + c) := by
  have hmono : Monotone (fun r : ℝ ↦ r + c) := fun _ _ hab ↦ by linarith
  have hpsum : ∀ z : Fin n → ℝ, ∀ k : ℕ,
      TauCeti.prefixSum k (fun i ↦ TauCeti.decSort z i + c) =
        TauCeti.prefixSum k (TauCeti.decSort z) + ∑ _i : Fin n with _i.1 < k, c := by
    intro z k; simp [TauCeti.prefixSum_def, Finset.sum_add_distrib]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, by simp [Finset.sum_add_distrib, h.sum_eq]⟩
  have hdx := TauCeti.decSort_comp_monotone hmono x
  have hdy := TauCeti.decSort_comp_monotone hmono y
  change TauCeti.decSort (fun i ↦ x i + c) = fun i ↦ TauCeti.decSort x i + c at hdx
  change TauCeti.decSort (fun i ↦ y i + c) = fun i ↦ TauCeti.decSort y i + c at hdy
  rw [hdx, hdy, hpsum x k, hpsum y k]
  linarith [TauCeti.weaklySubmajorizedBy_def.mp h.weaklySubmajorizedBy k]

private lemma degree_comap_succAbove_of_isIsolated {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    [DecidableRel G.Adj] {v₀ : Fin (m + 1)} (hv₀ : G.IsIsolated v₀)
    [DecidableRel (G.comap v₀.succAbove).Adj] (j : Fin m) :
    (G.comap v₀.succAbove).degree j = G.degree (v₀.succAbove j) := by
  let f : Fin m ↪ Fin (m + 1) := ⟨v₀.succAbove, Fin.succAbove_right_injective⟩
  have hnf : G.neighborFinset (v₀.succAbove j) =
      ((G.comap v₀.succAbove).neighborFinset j).map f := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, SimpleGraph.comap_adj, f]
    exact ⟨fun hy ↦
      let ⟨x, hx⟩ := Fin.exists_succAbove_eq (fun h ↦ by subst h; exact hv₀ _ hy.symm)
      ⟨x, hx ▸ hy, hx⟩, fun ⟨x, hx, h⟩ ↦ h ▸ hx⟩
  simp only [SimpleGraph.degree, hnf, Finset.card_map]

private lemma degree_comap_succAbove_of_isUniversal {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    [DecidableRel G.Adj] {v₀ : Fin (m + 1)} (hv₀ : G.IsUniversal v₀)
    [DecidableRel (G.comap v₀.succAbove).Adj] (j : Fin m) :
    G.degree (v₀.succAbove j) = (G.comap v₀.succAbove).degree j + 1 := by
  let f : Fin m ↪ Fin (m + 1) := ⟨v₀.succAbove, Fin.succAbove_right_injective⟩
  have hnotmem : v₀ ∉ ((G.comap v₀.succAbove).neighborFinset j).map f := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨x, _, hx⟩; exact Fin.succAbove_ne v₀ x hx
  have hnf : G.neighborFinset (v₀.succAbove j) =
      insert v₀ (((G.comap v₀.succAbove).neighborFinset j).map f) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
      SimpleGraph.comap_adj, f]
    refine ⟨fun hy ↦ if h : y = v₀ then .inl h else
        let ⟨x, hx⟩ := Fin.exists_succAbove_eq h; .inr ⟨x, hx ▸ hy, hx⟩, ?_⟩
    rintro (hy0 | ⟨x, hx, rfl⟩)
    · rw [hy0]; exact (hv₀ (Fin.succAbove_ne v₀ j).symm).symm
    · exact hx
  simp only [SimpleGraph.degree, hnf, Finset.card_insert_of_notMem hnotmem, Finset.card_map]

private lemma not_strictlyMajorized_of_threshold_aux :
    ∀ (n : ℕ) {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj],
      G.IsThresholdGraph →
      ¬ StrictlyMajorizedBy (fun i ↦ G.degree i) (fun i ↦ H.degree i)
  | 0, G, H, _, _, _, hmaj => hmaj.2 (funext fun i ↦ i.elim0)
  | m + 1, G, H, _, _, hG, hmaj => by
    classical
    obtain ⟨hP4, hC4, h2K2⟩ := SimpleGraph.isThresholdGraph_iff_isEmpty_forbidden.mp hG
    obtain ⟨v₀, hv₀⟩ :=
      SimpleGraph.exists_isolated_or_isUniversal_of_isEmpty_forbidden hP4 hC4 h2K2
    let x : Fin (m + 1) → ℝ := fun i ↦ (G.degree i : ℝ)
    let y : Fin (m + 1) → ℝ := fun i ↦ (H.degree i : ℝ)
    let G₁ := G.comap v₀.succAbove
    have hG₁_thresh : G₁.IsThresholdGraph := SimpleGraph.Embedding.isThresholdGraph
      { toFun := v₀.succAbove, inj' := Fin.succAbove_right_injective, map_rel_iff' := Iff.rfl } hG
    rcases hv₀ with hiso | huniv
    · have hxv₀ : x v₀ = 0 := by simp [x, (G.degree_eq_zero v₀).mpr hiso]
      have hinc1 : TauCeti.incSort y 0 ≤ TauCeti.incSort x 0 := by
        have hk := TauCeti.weaklySupermajorizedBy_def.mp hmaj.1.weaklySupermajorizedBy 1
        simpa [TauCeti.prefixSum_succ (Nat.zero_lt_succ m), TauCeti.prefixSum_zero, x, y] using hk
      have hincx0 : TauCeti.incSort x 0 ≤ 0 :=
        (TauCeti.incSort_zero_le x (Nat.zero_lt_succ m) v₀).trans_eq hxv₀
      let w₀ : Fin (m + 1) := Tuple.sort y 0
      have hyw₀ : y w₀ = 0 := by
        have hy0 : 0 ≤ y w₀ := by dsimp [y]; positivity
        have : y w₀ = TauCeti.incSort y 0 := by rw [TauCeti.incSort_def]; rfl
        linarith
      have hw₀_iso : H.IsIsolated w₀ :=
        (H.degree_eq_zero w₀).mp (by dsimp [y] at hyw₀; exact_mod_cast hyw₀)
      have hxcons := incSort_cons_of_min x v₀ fun i ↦ by rw [hxv₀]; dsimp [x]; positivity
      have hycons := incSort_cons_of_min y w₀ fun i ↦ by rw [hyw₀]; dsimp [y]; positivity
      rw [hxv₀] at hxcons; rw [hyw₀] at hycons
      let H₁ := H.comap w₀.succAbove
      have hG₁_deg : (fun j ↦ (G₁.degree j : ℝ)) = x ∘ v₀.succAbove := by
        ext j; simp [G₁, x, degree_comap_succAbove_of_isIsolated hiso j]
      have hH₁_deg : (fun j ↦ (H₁.degree j : ℝ)) = y ∘ w₀.succAbove := by
        ext j; simp [H₁, y, degree_comap_succAbove_of_isIsolated hw₀_iso j]
      refine not_strictlyMajorized_of_threshold_aux m (H := H₁) hG₁_thresh
        ⟨?_, fun heq ↦ hmaj.2 ?_⟩
      · rw [hG₁_deg, hH₁_deg]; exact majorizedBy_of_incSort_cons hmaj.1 hxcons hycons
      · rw [hG₁_deg, hH₁_deg] at heq
        have hinc_eq : TauCeti.incSort (x ∘ v₀.succAbove) =
            TauCeti.incSort (y ∘ w₀.succAbove) := by
          ext j; have hr := congrFun heq j.rev
          simpa [TauCeti.incSort_eq_decSort_rev] using hr
        ext i
        have hr := congrFun (by rw [hxcons, hycons, hinc_eq] :
          TauCeti.incSort x = TauCeti.incSort y) i.rev
        simpa [TauCeti.decSort_eq_incSort_rev] using hr
    · have hxv₀ : x v₀ = m := by
        dsimp [x]; exact_mod_cast (by simpa using (G.degree_eq_card_sub_one v₀).mpr huniv)
      have hx_max : ∀ i, x i ≤ x v₀ := fun i ↦ by
        rw [hxv₀]; dsimp [x]
        exact_mod_cast Nat.lt_succ_iff.mp (by simpa using G.degree_lt_card_verts i)
      have hy_ub : ∀ i, y i ≤ m := fun i ↦ by
        dsimp [y]; exact_mod_cast Nat.lt_succ_iff.mp (by simpa using H.degree_lt_card_verts i)
      have hdec1 : TauCeti.decSort x 0 ≤ TauCeti.decSort y 0 := by
        have hk := TauCeti.weaklySubmajorizedBy_def.mp hmaj.1.weaklySubmajorizedBy 1
        simpa [TauCeti.prefixSum_succ (Nat.zero_lt_succ m), TauCeti.prefixSum_zero, x, y] using hk
      let w₀ : Fin (m + 1) := Tuple.sortDesc y 0
      have hyw₀ : y w₀ = m := by
        have hx0 : (m : ℝ) ≤ TauCeti.decSort x 0 :=
          hxv₀ ▸ TauCeti.le_decSort_zero x (Nat.zero_lt_succ m) v₀
        have hy0 : y w₀ = TauCeti.decSort y 0 := by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
        linarith [hy_ub w₀]
      have hw₀_univ : H.IsUniversal w₀ :=
        (H.degree_eq_card_sub_one w₀).mp (by
          dsimp [y] at hyw₀
          simp only [Fintype.card_fin, Nat.add_sub_cancel]
          exact_mod_cast hyw₀)
      have hxcons := decSort_cons_of_max x v₀ hx_max
      have hycons := decSort_cons_of_max y w₀ fun i ↦ hyw₀ ▸ hy_ub i
      rw [hxv₀] at hxcons; rw [hyw₀] at hycons
      have hmaj_sub := majorizedBy_of_decSort_cons hmaj.1 hxcons hycons
      have hne_sub : TauCeti.decSort (x ∘ v₀.succAbove) ≠
          TauCeti.decSort (y ∘ w₀.succAbove) := fun heq ↦ hmaj.2 (by rw [hxcons, hycons, heq])
      let H₁ := H.comap w₀.succAbove
      have hG₁_deg : (fun j ↦ (G₁.degree j : ℝ)) = fun j ↦ (x ∘ v₀.succAbove) j + (-1) := by
        ext j; have hd := degree_comap_succAbove_of_isUniversal huniv j
        have hd' : (G₁.degree j : ℝ) + 1 = (x ∘ v₀.succAbove) j := by
          dsimp [x, Function.comp_apply]; exact_mod_cast hd.symm
        linarith
      have hH₁_deg : (fun j ↦ (H₁.degree j : ℝ)) = fun j ↦ (y ∘ w₀.succAbove) j + (-1) := by
        ext j; have hd := degree_comap_succAbove_of_isUniversal hw₀_univ j
        have hd' : (H₁.degree j : ℝ) + 1 = (y ∘ w₀.succAbove) j := by
          dsimp [y, Function.comp_apply]; exact_mod_cast hd.symm
        linarith
      refine not_strictlyMajorized_of_threshold_aux m (H := H₁) hG₁_thresh
        ⟨?_, fun heq ↦ hne_sub ?_⟩
      · rw [hG₁_deg, hH₁_deg]; exact majorizedBy_add_const (-1) hmaj_sub
      · rw [hG₁_deg, hH₁_deg] at heq
        have hmono : Monotone (fun r : ℝ ↦ r + (-1 : ℝ)) := fun _ _ h ↦ by linarith
        have h1 := TauCeti.decSort_comp_monotone hmono (x ∘ v₀.succAbove)
        have h2 := TauCeti.decSort_comp_monotone hmono (y ∘ w₀.succAbove)
        change TauCeti.decSort (fun j ↦ (x ∘ v₀.succAbove) j + (-1)) =
          fun j ↦ TauCeti.decSort (x ∘ v₀.succAbove) j + (-1) at h1
        change TauCeti.decSort (fun j ↦ (y ∘ w₀.succAbove) j + (-1)) =
          fun j ↦ TauCeti.decSort (y ∘ w₀.succAbove) j + (-1) at h2
        rw [h1, h2] at heq
        ext j; have hj := congrFun heq j; linarith

private lemma sym2_self_ne_mk {V : Type*} {x u w : V} (huw : u ≠ w) : s(x, x) ≠ s(u, w) := by
  intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huw rfl

private def edgeSwap {V : Type*} (G : SimpleGraph V) (u v w : V) (huw : u ≠ w)
    (_hvw : v ≠ w) : SimpleGraph V where
  Adj x y := s(x, y) ≠ s(v, w) ∧ (s(x, y) = s(u, w) ∨ G.Adj x y)
  symm := ⟨fun {x y} h ↦ by simpa only [Sym2.eq_swap, G.adj_comm] using h⟩
  loopless := ⟨fun x ⟨_, h2⟩ ↦ h2.elim (sym2_self_ne_mk huw) (G.loopless.irrefl x)⟩

private lemma edgeSwap_degree_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hadj_vw : G.Adj v w) (hnadj_uw : ¬ G.Adj u w)
    [DecidableRel (edgeSwap G u v w huw hvw).Adj] :
    (edgeSwap G u v w huw hvw).degree u = G.degree u + 1 ∧
      (edgeSwap G u v w huw hvw).degree v = G.degree v - 1 ∧
      (edgeSwap G u v w huw hvw).degree w = G.degree w ∧
      ∀ x : V, x ≠ u → x ≠ v → x ≠ w →
        (edgeSwap G u v w huw hvw).degree x = G.degree x := by
  classical
  let G' := edgeSwap G u v w huw hvw
  have hG' : ∀ x y, G'.Adj x y ↔ s(x, y) ≠ s(v, w) ∧ (s(x, y) = s(u, w) ∨ G.Adj x y) :=
    fun _ _ ↦ Iff.rfl
  have hne_uw_vw : s(u, w) ≠ s(v, w) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have h1 : G'.neighborFinset u = insert w (G.neighborFinset u) := by
    ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hG']
    constructor
    · rintro ⟨_, hz | hz⟩
      · rw [Sym2.eq_iff] at hz; rcases hz with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact .inl rfl
        · contradiction
      · exact .inr hz
    · rintro (rfl | hz)
      · exact ⟨hne_uw_vw, .inl rfl⟩
      · refine ⟨fun h ↦ ?_, .inr hz⟩
        rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
  have h2 : G'.neighborFinset v = (G.neighborFinset v).erase w := by
    ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hG']
    constructor
    · rintro ⟨hne, hz | hz⟩
      · rw [Sym2.eq_iff] at hz; rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      · exact ⟨fun hzw ↦ hne (by rw [hzw]), hz⟩
    · rintro ⟨hzw, hz⟩
      refine ⟨fun h ↦ ?_, .inr hz⟩
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> contradiction
  have h3 : G'.neighborFinset w = insert u ((G.neighborFinset w).erase v) := by
    ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, hG']
    constructor
    · rintro ⟨hne, hz | hz⟩
      · rw [Sym2.eq_iff] at hz; rcases hz with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · contradiction
        · exact .inl rfl
      · exact .inr ⟨fun hzv ↦ hne (by rw [hzv, Sym2.eq_swap]), hz⟩
    · rintro (hzu | ⟨hzv, hz⟩)
      · rw [hzu]
        exact ⟨fun h ↦ hne_uw_vw (Sym2.eq_swap (a := w) (b := u) ▸ h),
          .inl (Sym2.eq_swap (a := w) (b := u))⟩
      · refine ⟨fun h ↦ ?_, .inr hz⟩
        rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
  have h4 : ∀ x : V, x ≠ u → x ≠ v → x ≠ w → G'.neighborFinset x = G.neighborFinset x := by
    intro x hxu hxv hxw; ext z
    have hs1 : s(x, z) ≠ s(v, w) := fun h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
    have hs2 : s(x, z) ≠ s(u, w) := fun h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
    simp [SimpleGraph.mem_neighborFinset, hG', hs1, hs2]
  have hv_mem : v ∈ G.neighborFinset w := by simp [hadj_vw.symm]
  have hu_nmem : u ∉ (G.neighborFinset w).erase v := by
    simp [huv, show ¬ G.Adj w u from fun h ↦ hnadj_uw h.symm]
  have hpos : 0 < (G.neighborFinset w).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
  refine ⟨?_, ?_, ?_, fun x hxu hxv hxw ↦ ?_⟩
  · change (G'.neighborFinset u).card = (G.neighborFinset u).card + 1
    rw [h1, Finset.card_insert_of_notMem (by simp [hnadj_uw])]
  · change (G'.neighborFinset v).card = (G.neighborFinset v).card - 1
    rw [h2, Finset.card_erase_of_mem (by simp [hadj_vw])]
  · change (G'.neighborFinset w).card = (G.neighborFinset w).card
    rw [h3, Finset.card_insert_of_notMem hu_nmem, Finset.card_erase_of_mem hv_mem]; omega
  · change (G'.neighborFinset x).card = (G.neighborFinset x).card
    rw [h4 x hxu hxv hxw]

private lemma strictlyMajorized_edgeSwap {n : ℕ} (d d' : Fin n → ℕ)
    {u v : Fin n} (huv : u ≠ v) (hle : d v ≤ d u) (hpos : 1 ≤ d v)
    (hdu : d' u = d u + 1) (hdv : d' v = d v - 1) (hother : ∀ x, x ≠ u → x ≠ v → d' x = d x) :
    StrictlyMajorizedBy d d' := by
  classical
  let dR : Fin n → ℝ := fun k ↦ (d k : ℝ)
  let dR' : Fin n → ℝ := fun k ↦ (d' k : ℝ)
  let y : Fin n → ℝ := TauCeti.decSort dR'
  have hy_anti : Antitone y := TauCeti.decSort_antitone dR'
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort dR'
  have hσ_val : ∀ k, y k = dR' (σ k) := fun k ↦ congrFun hσ k
  let Su := Finset.univ.filter fun k : Fin n ↦ y k = dR' u
  let Sv := Finset.univ.filter fun k : Fin n ↦ y k = dR' v
  have hSu : Su.Nonempty :=
    ⟨σ.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσ_val]⟩⟩
  have hSv : Sv.Nonempty :=
    ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσ_val]⟩⟩
  let i : Fin n := Su.max' hSu
  let j : Fin n := Sv.min' hSv
  have hdv' : (d' v : ℝ) = (d v : ℝ) - 1 := by rw [hdv, Nat.cast_sub hpos]; norm_num
  have hyi : y i = (d u : ℝ) + 1 := by
    have := (Finset.mem_filter.mp (Su.max'_mem hSu)).2; simpa [dR', hdu] using this
  have hyj : y j = (d v : ℝ) - 1 := by
    have := (Finset.mem_filter.mp (Sv.min'_mem hSv)).2; simpa [dR', hdv'] using this
  have hle_r : (d v : ℝ) ≤ (d u : ℝ) := by exact_mod_cast hle
  have hij : i < j := by by_contra! hji; have := hy_anti hji; linarith
  have hi_gt_int : ∀ k, i < k → y k ≤ (d u : ℝ) := fun k hik ↦ by
    have hk_ne : y k ≠ dR' u := fun h ↦
      not_lt_of_ge (Finset.le_max' Su k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hik
    have hk_lt : y k < (d u : ℝ) + 1 :=
      lt_of_le_of_ne (hyi ▸ hy_anti hik.le) (by simpa [dR', hdu] using hk_ne)
    have hk_lt' : (d' (σ k) : ℝ) < ((d u + 1 : ℕ) : ℝ) := by
      have h1 := hσ_val k
      dsimp only [y, dR'] at h1 hk_lt
      rw [← h1]; push_cast; exact hk_lt
    have hnat : d' (σ k) < d u + 1 := by exact_mod_cast hk_lt'
    have hnat' : (d' (σ k) : ℝ) ≤ (d u : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hnat
    have h1 := hσ_val k
    dsimp only [dR'] at h1; rwa [h1]
  have hj_lt_int : ∀ k, k < j → (d v : ℝ) ≤ y k := fun k hkj ↦ by
    have hk_ne : y k ≠ dR' v := fun h ↦
      not_lt_of_ge (Finset.min'_le Sv k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hkj
    have hk_gt : (d v : ℝ) - 1 < y k :=
      lt_of_le_of_ne (hyj ▸ hy_anti hkj.le) fun h ↦ hk_ne (by dsimp [dR']; linarith)
    have hnat : ((d v - 1 : ℕ) : ℝ) < (d' (σ k) : ℝ) := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
      have h1 := hσ_val k
      dsimp only [y, dR'] at h1 hk_gt
      rwa [← h1]
    have hnat' : d v - 1 < d' (σ k) := by exact_mod_cast hnat
    have hnat'' : (d v : ℝ) ≤ (d' (σ k) : ℝ) := by
      exact_mod_cast (show d v ≤ d' (σ k) by omega)
    have h1 := hσ_val k
    dsimp only [dR'] at h1; rwa [h1]
  let x' : Fin n → ℝ := TauCeti.robinHood y i j 1
  have hx'_anti : Antitone x' := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · by_cases hai : a = i
      · subst hai; dsimp only [x']; rw [TauCeti.robinHood_apply_left y hij.ne 1, hyi]
        by_cases hbj : b = j
        · subst hbj; rw [TauCeti.robinHood_apply_right y hij.ne 1, hyj]; linarith
        · rw [TauCeti.robinHood_apply_of_ne y hlt.ne' hbj 1]; linarith [hi_gt_int b hlt]
      · by_cases hbj : b = j
        · subst hbj; dsimp only [x']; rw [TauCeti.robinHood_apply_right y hij.ne 1, hyj,
            TauCeti.robinHood_apply_of_ne y hai hlt.ne 1]; linarith [hj_lt_int a hlt]
        · have hb_le : x' b ≤ y b := if hbi : b = i then by
              subst hbi; dsimp only [x']; rw [TauCeti.robinHood_apply_left y hij.ne 1]; linarith
            else by dsimp only [x']; rw [TauCeti.robinHood_apply_of_ne y hbi hbj 1]
          have ha_ge : y a ≤ x' a := if haj : a = j then by
              subst haj; dsimp only [x']; rw [TauCeti.robinHood_apply_right y hij.ne 1]; linarith
            else by dsimp only [x']; rw [TauCeti.robinHood_apply_of_ne y hai haj 1]
          exact hb_le.trans ((hy_anti hab).trans ha_ge)
  have hstep : TauCeti.IsAntitoneRobinHoodStep y x' :=
    TauCeti.isAntitoneRobinHoodStep_iff.mpr ⟨hy_anti, hx'_anti, i, j, 1, hij, by norm_num,
      by linarith, rfl⟩
  let u' := σ.symm u
  let v' := σ.symm v
  have hiu' : y i = y u' := by simp [hyi, hσ_val, u', dR', hdu]
  have hjv' : y j = y v' := by simp [hyj, hσ_val, v', dR', hdv']
  have hiv' : i ≠ v' := fun h ↦ by linarith [h ▸ hjv']
  have huv' : u' ≠ v' := σ.symm.injective.ne huv
  let τ₁ := Equiv.swap i u'
  let τ₂ := Equiv.swap j v'
  let ρ := σ * τ₁ * τ₂
  have hρi : ρ i = u := by simp [ρ, τ₂, Equiv.swap_apply_of_ne_of_ne hij.ne hiv', τ₁, u']
  have hρj : ρ j = v := by simp [ρ, τ₂, τ₁, Equiv.swap_apply_of_ne_of_ne hiv'.symm huv'.symm, v']
  have hτ₁ : ∀ k, y (τ₁ k) = y k := fun k ↦ by
    by_cases h1 : k = i
    · subst h1; simp [τ₁, hiu']
    · by_cases h2 : k = u'
      · subst h2; simp [τ₁, hiu']
      · simp [τ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hτ₂ : ∀ k, y (τ₂ k) = y k := fun k ↦ by
    by_cases h1 : k = j
    · subst h1; simp [τ₂, hjv']
    · by_cases h2 : k = v'
      · subst h2; simp [τ₂, hjv']
      · simp [τ₂, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hx'_eq : x' = dR ∘ ρ := by
    ext k; dsimp only [x']
    by_cases hki : k = i
    · subst hki; rw [TauCeti.robinHood_apply_left y hij.ne 1, hyi, Function.comp_apply, hρi]
      simp [dR]
    · by_cases hkj : k = j
      · subst hkj; rw [TauCeti.robinHood_apply_right y hij.ne 1, hyj, Function.comp_apply, hρj]
        simp [dR]
      · rw [TauCeti.robinHood_apply_of_ne y hki hkj 1, Function.comp_apply]
        have hku : ρ k ≠ u := fun h ↦ hki (ρ.injective (h.trans hρi.symm))
        have hkv : ρ k ≠ v := fun h ↦ hkj (ρ.injective (h.trans hρj.symm))
        have hy_perm : y k = dR' (ρ k) := by
          calc
            y k = y (τ₁ (τ₂ k)) := by rw [hτ₁, hτ₂]
            _ = dR' (σ (τ₁ (τ₂ k))) := hσ_val _
            _ = dR' (ρ k) := rfl
        rw [hy_perm]; simp [dR', dR, hother (ρ k) hku hkv]
  refine ⟨?_, fun heq ↦ ?_⟩
  · have h1 := hstep.majorizedBy.comp_perm_left ρ.symm
    have h2 : x' ∘ ρ.symm = dR := by rw [hx'_eq]; ext k; simp
    have h3 : y ∘ σ.symm = dR' := by dsimp only [y]; rw [hσ]; ext k; simp
    rw [h2] at h1
    exact (h1.comp_perm_right σ.symm).trans (by rw [h3]; exact TauCeti.MajorizedBy.refl _)
  · have hdx : TauCeti.decSort dR = x' := by
      have : TauCeti.decSort dR = TauCeti.decSort (dR ∘ ρ) :=
        (TauCeti.decSort_comp_perm dR ρ).symm
      rw [this, ← hx'_eq, TauCeti.decSort_eq_self_of_antitone hx'_anti]
    have hval := congrFun heq i
    change TauCeti.decSort dR i = y i at hval
    dsimp only [x'] at hdx
    rw [hdx, TauCeti.robinHood_apply_left y hij.ne 1] at hval
    linarith

/-- **Peled–Srinivasan Theorem**: a graphical degree sequence is a threshold degree sequence if
and only if it is not strictly majorized by any other graphical degree sequence. -/
theorem isThresholdDegreeSeq_iff_not_strictlyMajorized {n : ℕ} {d : Fin n → ℕ}
    (hd : SimpleGraph.IsGraphical d) :
    IsThresholdDegreeSeq d ↔
      ¬ ∃ d' : Fin n → ℕ, SimpleGraph.IsGraphical d' ∧ StrictlyMajorizedBy d d' := by
  classical
  constructor
  · rintro ⟨G, _, hG, hdegG⟩ ⟨d', hd', hmaj⟩
    rcases (SimpleGraph.isGraphical_iff_exists_degree d').mp hd' with ⟨H, _, hdegH⟩
    have hd_eq : (fun i ↦ G.degree i) = d := funext hdegG
    have hd'_eq : (fun i ↦ H.degree i) = d' := funext hdegH
    rw [← hd_eq, ← hd'_eq] at hmaj
    exact not_strictlyMajorized_of_threshold_aux n hG hmaj
  · intro hmax
    rcases (SimpleGraph.isGraphical_iff_exists_degree d).mp hd with ⟨G, _, hdegG⟩
    refine ⟨G, inferInstance, ?_, hdegG⟩
    rw [isThresholdGraph_iff_hasNestedNeighborhoods]
    have hstep : ∀ a b : Fin n, a ≠ b → G.degree a ≤ G.degree b →
        G.neighborSet a ⊆ insert b (G.neighborSet b) := by
      intro a b hab hle
      by_contra hsub
      rcases Set.not_subset.mp hsub with ⟨w, haw, hwnb⟩
      simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, not_or] at haw hwnb
      let G' := edgeSwap G b a w (Ne.symm hwnb.1) (G.ne_of_adj haw)
      have hdegs := edgeSwap_degree_eq hab.symm (Ne.symm hwnb.1) (G.ne_of_adj haw) haw hwnb.2
      let d' : Fin n → ℕ := fun x ↦ G'.degree x
      have hpos : 1 ≤ d a := by
        rw [← hdegG a]; exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset a w).mpr haw⟩
      have hstrict : StrictlyMajorizedBy d d' := by
        refine strictlyMajorized_edgeSwap d d' hab.symm
          (by rw [← hdegG a, ← hdegG b]; exact hle) hpos
          (by rw [← hdegG b]; exact hdegs.1) (by rw [← hdegG a]; exact hdegs.2.1)
          (fun x hxb hxa ↦ ?_)
        by_cases hxw : x = w
        · rw [← hdegG x, hxw]; exact hdegs.2.2.1
        · rw [← hdegG x]; exact hdegs.2.2.2 x hxb hxa hxw
      exact hmax ⟨d', SimpleGraph.isGraphical_degree G', hstrict⟩
    intro u v huv
    rcases le_total (G.degree u) (G.degree v) with hle | hle
    · exact .inl (hstep u v huv hle)
    · exact .inr (hstep v u huv.symm hle)

end Majorization

/-! ### Realizing All Minimum Degrees -/

section MinDegree

/-- Explicit degree-bound version of realizing all minimum degrees: for `n ≥ 2` and
`1 ≤ k ≤ n - 1`, `creationThresholdGraph (0^(n - k) 1^k)` is a connected threshold graph on `Fin n`
with minimum degree `k`, all degrees at least `k`, and a vertex of degree `k`. -/
theorem exists_thresholdGraph_connected_degree_bounds {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n - 1) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsThresholdGraph ∧ G.Connected ∧ G.minDegree = k ∧
        (∀ v, k ≤ G.degree v) ∧ (∃ v, G.degree v = k) := by
  let b : List Bool := List.replicate (n - k) false ++ List.replicate k true
  have hlen : b.length = n := by simp [b]; omega
  let e : Fin n ≃ Fin b.length := finCongr hlen.symm
  let G : SimpleGraph (Fin n) := (SimpleGraph.creationThresholdGraph b).comap e
  classical
  let iso : G ≃g SimpleGraph.creationThresholdGraph b := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hthresh : G.IsThresholdGraph :=
    iso.isThresholdGraph_iff.mpr (SimpleGraph.isThresholdGraph_creationThresholdGraph b)
  have hconn : G.Connected := by
    rw [iso.connected_iff]
    refine (SimpleGraph.connected_creationThresholdGraph_iff (by omega)).mpr (.inr ?_)
    rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
    simp [b]
  let Gb := SimpleGraph.creationThresholdGraph b
  have hdeg_lo : ∀ u : Fin b.length, u.1 < n - k → Gb.degree u = k := by
    intro u hu
    let f : Fin k ↪ Fin b.length :=
      ⟨fun j ↦ ⟨(n - k) + j.1, by rw [hlen]; omega⟩,
        fun x y h ↦ Fin.ext (by
          have h' : (n - k) + x.1 = (n - k) + y.1 := congrArg Fin.val h; omega)⟩
    have hf : ∀ j : Fin k, (f j).1 = (n - k) + j.1 := fun _ ↦ rfl
    have hnf : Gb.neighborFinset u = Finset.univ.map f := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and,
        Gb, SimpleGraph.creationThresholdGraph_adj]
      constructor
      · rintro ⟨_, htrue⟩
        have hge : n - k ≤ w.1 := by
          by_contra! hwlt
          rw [List.getElem_append_left (by rw [List.length_replicate]; exact max_lt hu hwlt)]
            at htrue
          simp at htrue
        exact ⟨⟨w.1 - (n - k), by rw [hlen] at *; omega⟩, Fin.ext (by rw [hf]; dsimp; omega)⟩
      · rintro ⟨j, rfl⟩
        refine ⟨Fin.ne_of_val_ne (by rw [hf]; omega), ?_⟩
        rw [List.getElem_append_right (by rw [List.length_replicate, hf]; omega)]
        simp [b]
    simp only [SimpleGraph.degree, hnf, Finset.card_map, Finset.card_fin]
  have hdeg_hi : ∀ u : Fin b.length, n - k ≤ u.1 → Gb.degree u = n - 1 := by
    intro u hu
    have hnf : Gb.neighborFinset u = Finset.univ.erase u := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true,
        Gb, SimpleGraph.creationThresholdGraph_adj]
      refine ⟨fun h ↦ h.1.symm, fun hne ↦ ⟨hne.symm, ?_⟩⟩
      rw [List.getElem_append_right
        (by rw [List.length_replicate]; exact le_trans hu (le_max_left _ _))]
      simp [b]
    simp [SimpleGraph.degree, hnf, hlen]
  have h_all : ∀ v : Fin n, k ≤ G.degree v := fun v ↦ by
    have hd : Gb.degree (e v) = G.degree v := iso.degree_eq v
    rw [← hd]
    rcases lt_or_ge (e v).1 (n - k) with hlt | hge
    · rw [hdeg_lo (e v) hlt]
    · rw [hdeg_hi (e v) hge]; exact hk₂
  let v₀ : Fin n := ⟨0, by omega⟩
  have hv₀ : G.degree v₀ = k := by
    have hd : Gb.degree (e v₀) = G.degree v₀ := iso.degree_eq v₀
    rw [← hd]; exact hdeg_lo (e v₀) (by simp [e, v₀]; omega)
  have : Nonempty (Fin n) := ⟨v₀⟩
  exact ⟨G, inferInstance, hthresh, hconn,
    le_antisymm ((G.minDegree_le_degree v₀).trans_eq hv₀)
      (G.le_minDegree_of_forall_le_degree k h_all), h_all, ⟨v₀, hv₀⟩⟩

/-- **Theorem on realizing all minimum degrees**: for every `n ≥ 2` and `1 ≤ k ≤ n - 1`, there
exists a connected threshold graph on `Fin n` with minimum degree `k`. -/
theorem exists_thresholdGraph_connected_minDegree {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ n - 1) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsThresholdGraph ∧ G.Connected ∧ G.minDegree = k := by
  obtain ⟨G, hdec, hthresh, hconn, hmin, _, _⟩ :=
    exists_thresholdGraph_connected_degree_bounds hn hk₁ hk₂
  exact ⟨G, hdec, hthresh, hconn, hmin⟩

end MinDegree

end Papers.arxiv_2511_12646
