module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11760.PerfectTrees

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_11760.Concluding

/-!
# Perfect Ternary Trees

Formalizes the perfect ternary tree AR-graph characterization and sharp `K_{1,3}` counterexample
from Section 6 of Manattu and Lakshmanan S (`arXiv:2502.11760v1`), proving under standard Lean
axioms that:

- at depth `r = 1`, `perfectTree 1 3` ($T_{1,3}$) is isomorphic to the star $K_{1,3}$ and hence
  is not an AR-graph;
- `perfectTree r 3` ($T_{r,3}$) is an AR-graph if and only if `r ≠ 1`.

This module also provides the ternary edge-count formula, `Sym2`-based perfect-tree labeling
infrastructure, and the canonical labeling `ternaryLabelAt` reused by `GluedTernaryTrees`.

## Main declarations

- `Papers.arxiv_2502_11760.not_isARGraph_perfectTree_one_three`: $T_{1,3} \cong K_{1,3}$ is not
  an AR-graph.
- `Papers.arxiv_2502_11760.isARGraph_perfectTree_three`: Every $T_{r,3}$ with `2 ≤ r` is an
  AR-graph.
- `Papers.arxiv_2502_11760.isARGraph_perfectTree_three_of_ne_one`,
  `Papers.arxiv_2502_11760.isARGraph_perfectTree_three_iff`: Sharp characterization
  `IsARGraph (perfectTree r 3) ↔ r ≠ 1`.
- `Papers.arxiv_2502_11760.ternaryEdgeCount`, `Papers.arxiv_2502_11760.ternaryLabelAt`,
  `Papers.arxiv_2502_11760.mkTreeSym2Labeling`,
  `Papers.arxiv_2502_11760.isARVertex_ternaryLabelAt`: Shared ternary tree labeling API.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:435-447`: Perfect ternary tree theorem and labeling construction
  (`isARGraph_perfectTree_three`, `not_isARGraph_perfectTree_one_three`).

## Formalization Notes

- At depth `r = 1`, `perfectTree 1 3` ($T_{1,3}$) is isomorphic to $K_{1,3}$, which is not an
  AR-graph (`not_isARGraph_perfectTree_one_three`). The sharp repaired characterizations are
  `isARGraph_perfectTree_three` (`2 ≤ r`) and `isARGraph_perfectTree_three_iff` (`r ≠ 1`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-! ### Arithmetic, Word-Index, and Subset-Sum Helpers -/

/-- Number of edges `3 * (3 ^ r - 1) / 2` in the perfect ternary tree $T_{r,3}$ of depth `r`. -/
def ternaryEdgeCount (r : ℕ) : ℕ :=
  3 * (3 ^ r - 1) / 2

/-- Unfolding formula for `ternaryEdgeCount r`. -/
lemma ternaryEdgeCount_def (r : ℕ) : ternaryEdgeCount r = 3 * (3 ^ r - 1) / 2 := by rfl

private lemma two_dvd_three_pow_sub_one (r : ℕ) : 2 ∣ 3 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    rw [show 3 ^ (k + 1) - 1 = 2 * 3 ^ k + (3 ^ k - 1) by omega]
    exact dvd_add (dvd_mul_right 2 _) ih

/-- `3` divides `ternaryEdgeCount r` for every `r`. -/
lemma three_dvd_ternaryEdgeCount (r : ℕ) : 3 ∣ ternaryEdgeCount r := by
  rcases two_dvd_three_pow_sub_one r with ⟨q, hq⟩
  exact ⟨q, by dsimp [ternaryEdgeCount]; rw [hq]; omega⟩

/-- Edge count of $T_{2,3}$ (`12`). -/
lemma ternaryEdgeCount_two : ternaryEdgeCount 2 = 12 := by decide

/-- Edge count of $T_{3,3}$ (`39`). -/
lemma ternaryEdgeCount_three : ternaryEdgeCount 3 = 39 := by decide

/-- Recurrence `ternaryEdgeCount (r + 1) = ternaryEdgeCount r + 3 ^ (r + 1)`. -/
lemma ternaryEdgeCount_succ (r : ℕ) :
    ternaryEdgeCount (r + 1) = ternaryEdgeCount r + 3 ^ (r + 1) := by
  rcases two_dvd_three_pow_sub_one r with ⟨q, hq⟩
  have hk : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
  have hpow : 3 ^ (r + 1) = 3 * 3 ^ r := by ring
  dsimp [ternaryEdgeCount]; omega

/-- Monotonicity of `ternaryEdgeCount`. -/
lemma ternaryEdgeCount_mono {a b : ℕ} (hab : a ≤ b) :
    ternaryEdgeCount a ≤ ternaryEdgeCount b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans
        (by rw [ternaryEdgeCount_succ]; exact Nat.le_add_right _ _)
    · exact le_rfl

/-- Lower bound `12 ≤ ternaryEdgeCount r` for `2 ≤ r`. -/
lemma ternaryEdgeCount_ge_12 {r : ℕ} (hr : 2 ≤ r) : 12 ≤ ternaryEdgeCount r :=
  ternaryEdgeCount_two ▸ ternaryEdgeCount_mono hr

/-- Lower bound `39 ≤ ternaryEdgeCount r` for `3 ≤ r`. -/
lemma ternaryEdgeCount_ge_39 {r : ℕ} (hr : 3 ≤ r) : 39 ≤ ternaryEdgeCount r :=
  ternaryEdgeCount_three ▸ ternaryEdgeCount_mono hr

/-- Lower bound `120 ≤ ternaryEdgeCount r` for `4 ≤ r`. -/
lemma ternaryEdgeCount_ge_120 {r : ℕ} (hr : 4 ≤ r) : 120 ≤ ternaryEdgeCount r :=
  (by decide : ternaryEdgeCount 4 = 120) ▸ ternaryEdgeCount_mono hr

private lemma treeVertex_eq_of_heq' {r t : ℕ} {d₁ d₂ : Fin (r + 1)} {w₁ : Fin d₁.val → Fin t}
    {w₂ : Fin d₂.val → Fin t} (hd : d₁.val = d₂.val)
    (hw : ∀ i : Fin d₁.val, w₁ i = w₂ ⟨i.val, hd ▸ i.isLt⟩) :
    (⟨d₁, w₁⟩ : TreeVertex r t) = ⟨d₂, w₂⟩ := by
  have hd' : d₁ = d₂ := Fin.ext hd
  subst hd'; congr 1; funext i; exact hw i

private lemma image_univ_fin3 (f : Fin 3 → ℕ) :
    (univ : Finset (Fin 3)).image f = {f 0, f 1, f 2} := by
  ext z; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  exact ⟨fun ⟨a, h⟩ ↦ by fin_cases a <;> simp [← h],
    fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩⟩

private lemma dss_tri3 {a b c : ℕ} (h : 0 < a ∧ a < b ∧ b < c ∧ a + b ≠ c) :
    DistinctSubsetSums ({a, b, c} : Finset ℕ) :=
  (distinctSubsetSums_triple_of_lt h.1 h.2.1 h.2.2.1).mpr h.2.2.2

private lemma dss_quad4 {a b c d : ℕ}
    (h : 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ a + b ≠ c ∧ d ∉ forbiddenFourthValues a b c) :
    DistinctSubsetSums ({a, b, c, d} : Finset ℕ) := by
  have hA := (distinctSubsetSums_triple_of_lt h.1 h.2.1 h.2.2.1).mpr h.2.2.2.2.1
  exact (distinctSubsetSums_quadruple_iff h.2.1 h.2.2.1 hA (by omega)
    (by simp; omega)).mpr h.2.2.2.2.2

private lemma dss_ap1_insert {k a : ℕ} (ha_lo : 2 < a) (ha_hi : a < k - 1) :
    DistinctSubsetSums ({k, k + 1, k + 2, a} : Finset ℕ) :=
  distinctSubsetSums_ap_three_insert (d := 1) rfl rfl (by omega) (by omega)
    (by omega) (by simp; omega) (by simp; omega)

/-! ### `Sym2`-Based Edge Labelings on `perfectTree r 3` -/

/-- Characterization of children `w` of `⟨d, u⟩` in `perfectTree r 3`. -/
lemma isTreeChild_child_iff {r : ℕ} {d : Fin (r + 1)} {u : Fin d.val → Fin 3}
    {w : TreeVertex r 3} :
    IsTreeChild ⟨d, u⟩ w ↔
      ∃ hlt : d.val < r, ∃ a : Fin 3,
        w = ⟨⟨d.val + 1, by omega⟩, Fin.snoc (α := fun _ ↦ Fin 3) u a⟩ := by
  rw [isTreeChild_def]
  constructor
  · rintro ⟨h, hw⟩
    dsimp at h hw
    have hlt : d.val < r := by have := w.1.isLt; omega
    refine ⟨hlt, w.2 ⟨d.val, by omega⟩, treeVertex_eq_of_heq' h fun i ↦ ?_⟩
    have hi : i.val ≤ d.val := by have := i.isLt; omega
    rcases eq_or_lt_of_le hi with heq | hlti
    · have hlast : (⟨i.val, h ▸ i.isLt⟩ : Fin (d.val + 1)) = Fin.last d.val := Fin.ext heq
      rw [hlast, Fin.snoc_last]
      exact congrArg w.2 (Fin.ext heq)
    · have hcs : (⟨i.val, h ▸ i.isLt⟩ : Fin (d.val + 1)) =
          (⟨i.val, hlti⟩ : Fin d.val).castSucc := Fin.ext rfl
      rw [hcs, Fin.snoc_castSucc, ← hw ⟨i.val, hlti⟩]
  · rintro ⟨hlt, a, rfl⟩
    exact ⟨rfl, fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin 3) a u i⟩

/-- Characterization of parents `w` of `⟨d, u⟩` in `perfectTree r 3`. -/
lemma isTreeChild_parent_iff {r : ℕ} {d : Fin (r + 1)} {u : Fin d.val → Fin 3}
    {w : TreeVertex r 3} :
    IsTreeChild w ⟨d, u⟩ ↔
      ∃ hpos : 0 < d.val,
        w = ⟨⟨d.val - 1, by have := d.isLt; omega⟩,
          fun i ↦ u ⟨i.val, by have := i.isLt; dsimp at this; omega⟩⟩ := by
  rw [isTreeChild_def]
  constructor
  · rintro ⟨h, hw⟩
    dsimp at h hw
    have hpos : 0 < d.val := by omega
    exact ⟨hpos, treeVertex_eq_of_heq' (by dsimp; omega) fun i ↦ (hw i).symm⟩
  · rintro ⟨hpos, rfl⟩
    exact ⟨by dsimp; omega, fun _ ↦ rfl⟩

private def treePairWeight {r : ℕ} (φ : ℕ → ℕ → ℕ) (u v : TreeVertex r 3) : ℕ :=
  if u.1.val < v.1.val then φ u.1.val (wordIndex v.2)
  else if v.1.val < u.1.val then φ v.1.val (wordIndex u.2)
  else 0

private lemma treePairWeight_symm {r : ℕ} (φ : ℕ → ℕ → ℕ) (u v : TreeVertex r 3) :
    treePairWeight φ u v = treePairWeight φ v u := by
  dsimp [treePairWeight]; split_ifs <;> first | rfl | omega

/-- Symmetric edge labeling on `perfectTree r 3` determined by parent depth `d` and child
`wordIndex`. -/
def mkTreeSym2Labeling {r : ℕ} (φ : ℕ → ℕ → ℕ) : (perfectTree r 3).EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨treePairWeight φ, treePairWeight_symm φ⟩ e.1

/-- Evaluation of `mkTreeSym2Labeling φ` along a parent-to-child edge `IsTreeChild u v`. -/
lemma mkTreeSym2Labeling_of_isTreeChild {r : ℕ} (φ : ℕ → ℕ → ℕ)
    {u v : TreeVertex r 3} (huv : IsTreeChild u v)
    (he : (perfectTree r 3).Adj u v := (perfectTree_adj u v).mpr (Or.inl huv)) :
    mkTreeSym2Labeling φ ⟨s(u, v), he⟩ = φ u.1.val (wordIndex v.2) := by
  obtain ⟨hd, _⟩ := (isTreeChild_def u v).mp huv
  dsimp [mkTreeSym2Labeling, treePairWeight]
  split_ifs <;> first | rfl | omega

/-- Evaluation of `mkTreeSym2Labeling φ` along a child-to-parent edge `IsTreeChild v u`. -/
lemma mkTreeSym2Labeling_of_isTreeParent {r : ℕ} (φ : ℕ → ℕ → ℕ)
    {u v : TreeVertex r 3} (hvu : IsTreeChild v u)
    (he : (perfectTree r 3).Adj u v := (perfectTree_adj u v).mpr (Or.inr hvu)) :
    mkTreeSym2Labeling φ ⟨s(u, v), he⟩ = φ v.1.val (wordIndex u.2) := by
  obtain ⟨hd, _⟩ := (isTreeChild_def v u).mp hvu
  dsimp [mkTreeSym2Labeling, treePairWeight]
  split_ifs <;> first | rfl | omega

/-- Orient any edge of `perfectTree r 3` from parent `u` to child `v`. -/
lemma exists_directed_treeEdge {r : ℕ} (e : (perfectTree r 3).edgeSet) :
    ∃ u v : TreeVertex r 3, IsTreeChild u v ∧ e.1 = s(u, v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf u v =>
    rcases (perfectTree_adj u v).mp he with huv | hvu
    · exact ⟨u, v, huv, rfl⟩
    · exact ⟨v, u, hvu, Sym2.eq_swap⟩

/-- Uniqueness of the parent of a vertex `v` in `perfectTree r 3`. -/
lemma treeVertex_unique_parent {r : ℕ} {u₁ u₂ v : TreeVertex r 3}
    (h₁ : IsTreeChild u₁ v) (h₂ : IsTreeChild u₂ v) : u₁ = u₂ := by
  obtain ⟨hd₁, hw₁⟩ := (isTreeChild_def u₁ v).mp h₁
  obtain ⟨hd₂, hw₂⟩ := (isTreeChild_def u₂ v).mp h₂
  rcases u₁ with ⟨d₁, w₁⟩; rcases u₂ with ⟨d₂, w₂⟩
  dsimp at hd₁ hd₂ hw₁ hw₂
  refine treeVertex_eq_of_heq' (by omega) fun i ↦ ?_
  rw [← hw₁ i, hw₂ ⟨i.val, by omega⟩]

private lemma mkTreeSym2Labeling_injective {r : ℕ} {φ : ℕ → ℕ → ℕ}
    (hφ : ∀ d₁ < r, ∀ y₁ < 3 ^ (d₁ + 1), ∀ d₂ < r, ∀ y₂ < 3 ^ (d₂ + 1),
      φ d₁ y₁ = φ d₂ y₂ → d₁ = d₂ ∧ y₁ = y₂) :
    Function.Injective (@mkTreeSym2Labeling r φ) := by
  intro e₁ e₂ h
  obtain ⟨u₁, v₁, huv₁, he₁⟩ := exists_directed_treeEdge e₁
  obtain ⟨u₂, v₂, huv₂, he₂⟩ := exists_directed_treeEdge e₂
  have hs₁ : e₁ = ⟨s(u₁, v₁), (perfectTree_adj u₁ v₁).mpr (Or.inl huv₁)⟩ := Subtype.ext he₁
  have hs₂ : e₂ = ⟨s(u₂, v₂), (perfectTree_adj u₂ v₂).mpr (Or.inl huv₂)⟩ := Subtype.ext he₂
  rw [hs₁, hs₂, mkTreeSym2Labeling_of_isTreeChild φ huv₁,
    mkTreeSym2Labeling_of_isTreeChild φ huv₂] at h
  obtain ⟨hd₁, _⟩ := (isTreeChild_def u₁ v₁).mp huv₁
  obtain ⟨hd₂, _⟩ := (isTreeChild_def u₂ v₂).mp huv₂
  have hy₁ : wordIndex v₁.2 < 3 ^ (u₁.1.val + 1) := by
    rw [← hd₁]; exact wordIndex_lt (by decide : 1 ≤ 3) v₁.2
  have hy₂ : wordIndex v₂.2 < 3 ^ (u₂.1.val + 1) := by
    rw [← hd₂]; exact wordIndex_lt (by decide : 1 ≤ 3) v₂.2
  obtain ⟨_, hy⟩ := hφ u₁.1.val (by have := v₁.1.isLt; omega) (wordIndex v₁.2) hy₁
    u₂.1.val (by have := v₂.1.isLt; omega) (wordIndex v₂.2) hy₂ h
  have hv : v₁ = v₂ := by
    rcases v₁ with ⟨dv₁, wv₁⟩; rcases v₂ with ⟨dv₂, wv₂⟩
    have hdv : dv₁ = dv₂ := Fin.ext (by dsimp at hd₁ hd₂; omega)
    subst hdv; congr 1; exact wordIndex_injective hy
  subst hv
  have hu : u₁ = u₂ := treeVertex_unique_parent huv₁ huv₂
  subst hu; exact Subtype.ext (he₁.trans he₂.symm)

/-- Incident edge labels at the root of `perfectTree r 3` under `mkTreeSym2Labeling φ`. -/
lemma incidentLabelFinset_mkTreeSym2Labeling_root {r : ℕ} (hr : 1 ≤ r) (φ : ℕ → ℕ → ℕ)
    {d : Fin (r + 1)} (hd0 : d.val = 0) (u : Fin d.val → Fin 3) :
    incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling φ) ⟨d, u⟩ =
      univ.image (fun a : Fin 3 ↦ φ 0 a.val) := by
  have hu0 : wordIndex u = 0 := by
    have : d.val = 0 := hd0
    rcases d with ⟨dv, hdv⟩; dsimp at this; subst this; exact wordIndex_zero u
  ext z; simp only [mem_incidentLabelFinset_iff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (perfectTree_adj _ w).mp hw with hchild | hpar
    · obtain ⟨_, a, rfl⟩ := isTreeChild_child_iff.mp hchild
      refine ⟨a, ?_⟩
      rw [mkTreeSym2Labeling_of_isTreeChild φ (isTreeChild_child_iff.mpr ⟨by omega, a, rfl⟩)]
      dsimp only; rw [wordIndex_snoc, hu0, mul_zero, zero_add, hd0]
    · obtain ⟨hpos, _⟩ := isTreeChild_parent_iff.mp hpar
      omega
  · rintro ⟨a, rfl⟩
    have hchild : IsTreeChild ⟨d, u⟩
        ⟨⟨d.val + 1, by omega⟩, Fin.snoc (α := fun _ ↦ Fin 3) u a⟩ :=
      isTreeChild_child_iff.mpr ⟨by omega, a, rfl⟩
    refine ⟨_, (perfectTree_adj _ _).mpr (Or.inl hchild), ?_⟩
    rw [mkTreeSym2Labeling_of_isTreeChild φ hchild]
    dsimp only; rw [wordIndex_snoc, hu0, mul_zero, zero_add, hd0]

/-- Incident edge labels at an interior vertex of `perfectTree r 3` under `mkTreeSym2Labeling φ`.
-/
lemma incidentLabelFinset_mkTreeSym2Labeling_interior {r : ℕ} (φ : ℕ → ℕ → ℕ)
    {d : Fin (r + 1)} (hd_pos : 0 < d.val) (hd_lt : d.val < r) (u : Fin d.val → Fin 3) :
    incidentLabelFinset (perfectTree r 3) (mkTreeSym2Labeling φ) ⟨d, u⟩ =
      insert (φ (d.val - 1) (wordIndex u))
        (univ.image fun a : Fin 3 ↦ φ d.val (3 * wordIndex u + a.val)) := by
  ext z; simp only [mem_incidentLabelFinset_iff, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (perfectTree_adj _ w).mp hw with hchild | hpar
    · obtain ⟨_, a, rfl⟩ := isTreeChild_child_iff.mp hchild
      right; refine ⟨a, ?_⟩
      rw [mkTreeSym2Labeling_of_isTreeChild φ (isTreeChild_child_iff.mpr ⟨hd_lt, a, rfl⟩),
        wordIndex_snoc]
    · obtain ⟨_, rfl⟩ := isTreeChild_parent_iff.mp hpar
      left
      rw [mkTreeSym2Labeling_of_isTreeParent φ (isTreeChild_parent_iff.mpr ⟨hd_pos, rfl⟩)]
  · rintro (rfl | ⟨a, rfl⟩)
    · have hpar : IsTreeChild
          ⟨⟨d.val - 1, by have := d.isLt; omega⟩,
            fun i ↦ u ⟨i.val, by have := i.isLt; dsimp at this; omega⟩⟩ ⟨d, u⟩ :=
        isTreeChild_parent_iff.mpr ⟨hd_pos, rfl⟩
      refine ⟨_, (perfectTree_adj _ _).mpr (Or.inr hpar), ?_⟩
      rw [mkTreeSym2Labeling_of_isTreeParent φ hpar]
    · have hchild : IsTreeChild ⟨d, u⟩
          ⟨⟨d.val + 1, by omega⟩, Fin.snoc (α := fun _ ↦ Fin 3) u a⟩ :=
        isTreeChild_child_iff.mpr ⟨hd_lt, a, rfl⟩
      refine ⟨_, (perfectTree_adj _ _).mpr (Or.inl hchild), ?_⟩
      rw [mkTreeSym2Labeling_of_isTreeChild φ hchild, wordIndex_snoc]

/-! ### Sharp `K_{1,3}` Counterexample and Perfect Ternary Trees $T_{r,3}$ -/

/-- The depth-1 perfect ternary tree $T_{1,3}$ is isomorphic to the star $K_{1,3}$ and is
therefore not an AR-graph. -/
theorem not_isARGraph_perfectTree_one_three : ¬ IsARGraph (perfectTree 1 3) :=
  fun h ↦ not_isARGraph_completeBipartiteGraph_one (by decide : 2 < 3)
    (IsARGraph.of_iso ((gluedTreeOneIso 1 3).symm.trans (gluedTreeDepthOneIso 3 1)) h)

/-- Canonical top-down edge-label assignment on `perfectTree r 3` at parent depth `d` and
child `wordIndex` `y`, matching the paper's $T_{3,3}$ base labeling for `d ≤ 2`. -/
def ternaryLabelAt : ℕ → ℕ → ℕ
  | 0, y => 2 * y + 1
  | 1, y => if y = 0 then 2 else if y = 1 then 4 else if y = 2 then 12 else y + 3
  | 2, y =>
    if y = 0 then 13
    else if y = 1 then 14
    else if y = 2 then 17
    else if y = 3 then 15
    else if y = 4 then 16
    else if y = 5 then 18
    else 13 + y
  | d + 3, y => ternaryEdgeCount (d + 3) + y + 1

/-- Depth-`0` formula for `ternaryLabelAt`. -/
lemma ternaryLabelAt_zero (y : ℕ) : ternaryLabelAt 0 y = 2 * y + 1 := by rfl

/-- Depth-`1` formula for `ternaryLabelAt`. -/
lemma ternaryLabelAt_one (y : ℕ) :
    ternaryLabelAt 1 y =
      if y = 0 then 2 else if y = 1 then 4 else if y = 2 then 12 else y + 3 := by rfl

/-- Depth-`2` formula for `ternaryLabelAt`. -/
lemma ternaryLabelAt_two (y : ℕ) :
    ternaryLabelAt 2 y =
      if y = 0 then 13
      else if y = 1 then 14
      else if y = 2 then 17
      else if y = 3 then 15
      else if y = 4 then 16
      else if y = 5 then 18
      else 13 + y := by rfl

/-- Formula for `ternaryLabelAt d y` at depths `3 ≤ d`. -/
lemma ternaryLabelAt_ge_three {d y : ℕ} (hd : 3 ≤ d) :
    ternaryLabelAt d y = ternaryEdgeCount d + y + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

/-- Per-level range bounds for `ternaryLabelAt`. -/
lemma ternaryLabelAt_bounds {d y : ℕ} (hy : y < 3 ^ (d + 1)) :
    (d = 0 → 1 ≤ ternaryLabelAt 0 y ∧ ternaryLabelAt 0 y ≤ 5) ∧
      (d ≤ 1 → 1 ≤ ternaryLabelAt d y ∧ ternaryLabelAt d y ≤ 12) ∧
      (d = 2 → 13 ≤ ternaryLabelAt 2 y ∧ ternaryLabelAt 2 y ≤ 39) ∧
      (3 ≤ d →
        ternaryEdgeCount d + 1 ≤ ternaryLabelAt d y ∧
          ternaryLabelAt d y ≤ ternaryEdgeCount (d + 1)) := by
  rcases d with _ | _ | _ | k
  · have : y < 3 := by simpa using hy
    refine ⟨fun _ ↦ by dsimp [ternaryLabelAt]; omega,
      fun _ ↦ by dsimp [ternaryLabelAt]; omega,
      fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  · have : y < 9 := by simpa using hy
    refine ⟨fun h ↦ absurd h (by omega),
      fun _ ↦ by dsimp [ternaryLabelAt]; split_ifs <;> omega,
      fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  · have : y < 27 := by simpa using hy
    refine ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega),
      fun _ ↦ by dsimp [ternaryLabelAt]; split_ifs <;> omega, fun h ↦ absurd h (by omega)⟩
  · have hsucc := ternaryEdgeCount_succ (k + 3)
    refine ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega),
      fun h ↦ absurd h (by omega), fun _ ↦ ?_⟩
    rw [show k + 1 + 1 + 1 = k + 3 from rfl] at hy ⊢
    dsimp [ternaryLabelAt]; omega

/-- Global range bounds `1 ≤ ternaryLabelAt d y ≤ ternaryEdgeCount r` for `d < r`. -/
lemma ternaryLabelAt_bounds_of_lt {r d y : ℕ} (hr : 2 ≤ r) (hd : d < r)
    (hy : y < 3 ^ (d + 1)) :
    1 ≤ ternaryLabelAt d y ∧ ternaryLabelAt d y ≤ ternaryEdgeCount r := by
  have hb := ternaryLabelAt_bounds hy
  rcases Nat.lt_or_ge d 2 with hlt2 | hge2
  · have h12 := ternaryEdgeCount_ge_12 hr; have := hb.2.1 (by omega); omega
  · rcases eq_or_lt_of_le hge2 with rfl | hgt2
    · have h39 := ternaryEdgeCount_ge_39 (by omega : 3 ≤ r); have := hb.2.2.1 rfl; omega
    · have := hb.2.2.2 (by omega)
      have := ternaryEdgeCount_mono (by omega : d + 1 ≤ r)
      omega

private lemma ternaryLabelAt_ne_of_lt {d₁ y₁ d₂ y₂ : ℕ} (hy₁ : y₁ < 3 ^ (d₁ + 1))
    (hy₂ : y₂ < 3 ^ (d₂ + 1)) (hlt : d₁ < d₂) :
    ternaryLabelAt d₁ y₁ ≠ ternaryLabelAt d₂ y₂ := by
  intro h
  have hb₁ := ternaryLabelAt_bounds hy₁
  have hb₂ := ternaryLabelAt_bounds hy₂
  rcases Nat.lt_or_ge d₁ 2 with hd₁ | hd₁
  · rcases eq_or_ne d₂ 1 with rfl | hne1
    · have hd0 : d₁ = 0 := by omega
      subst hd0
      have : y₁ < 3 := by simpa using hy₁
      have : y₂ < 9 := by simpa using hy₂
      dsimp [ternaryLabelAt] at h; split_ifs at h <;> omega
    · have h1 := (hb₁.2.1 (by omega)).2
      rcases eq_or_lt_of_le (by omega : 2 ≤ d₂) with rfl | hd₂
      · have h2 := (hb₂.2.2.1 rfl).1; omega
      · have h2 := (hb₂.2.2.2 (by omega)).1
        have := ternaryEdgeCount_ge_39 (r := d₂) (by omega); omega
  · rcases eq_or_lt_of_le hd₁ with rfl | hd₁gt
    · have h1 := (hb₁.2.2.1 rfl).2
      have h2 := (hb₂.2.2.2 (by omega)).1
      have := ternaryEdgeCount_ge_39 (r := d₂) (by omega); omega
    · have h1 := (hb₁.2.2.2 (by omega)).2
      have h2 := (hb₂.2.2.2 (by omega)).1
      have := ternaryEdgeCount_mono (by omega : d₁ + 1 ≤ d₂)
      omega

/-- Injectivity of `ternaryLabelAt` on valid `(depth, childIndex)` pairs. -/
lemma ternaryLabelAt_inj {d₁ y₁ d₂ y₂ : ℕ} (hy₁ : y₁ < 3 ^ (d₁ + 1))
    (hy₂ : y₂ < 3 ^ (d₂ + 1)) (h : ternaryLabelAt d₁ y₁ = ternaryLabelAt d₂ y₂) :
    d₁ = d₂ ∧ y₁ = y₂ := by
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · exact absurd h (ternaryLabelAt_ne_of_lt hy₁ hy₂ hlt)
  · refine ⟨rfl, ?_⟩
    rcases d₁ with _ | _ | _ | k
    · dsimp [ternaryLabelAt] at h; omega
    · have : y₁ < 9 := by simpa using hy₁
      have : y₂ < 9 := by simpa using hy₂
      dsimp [ternaryLabelAt] at h; split_ifs at h <;> omega
    · have : y₁ < 27 := by simpa using hy₁
      have : y₂ < 27 := by simpa using hy₂
      dsimp [ternaryLabelAt] at h; split_ifs at h <;> omega
    · dsimp [ternaryLabelAt] at h; omega
  · exact absurd h.symm (ternaryLabelAt_ne_of_lt hy₂ hy₁ hgt)

private lemma dss_ternary_d1 {x : ℕ} (hx : x < 3) :
    DistinctSubsetSums (insert (ternaryLabelAt 0 x)
      (univ.image fun a : Fin 3 ↦ ternaryLabelAt 1 (3 * x + a.val))) := by
  rw [image_univ_fin3]
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
  · have heq : insert (ternaryLabelAt 0 0) {ternaryLabelAt 1 (3 * 0 + (0 : Fin 3).val),
        ternaryLabelAt 1 (3 * 0 + (1 : Fin 3).val),
        ternaryLabelAt 1 (3 * 0 + (2 : Fin 3).val)} = insert 12 ({1, 2, 4} : Finset ℕ) := by
      ext z; simp [ternaryLabelAt]; omega
    rw [heq]
    exact distinctSubsetSums_insert_gt_sum (dss_tri3 (by omega))
      (by decide : (∑ y ∈ ({1, 2, 4} : Finset ℕ), y) < 12)
  · have heq : insert (ternaryLabelAt 0 1) {ternaryLabelAt 1 (3 * 1 + (0 : Fin 3).val),
        ternaryLabelAt 1 (3 * 1 + (1 : Fin 3).val),
        ternaryLabelAt 1 (3 * 1 + (2 : Fin 3).val)} = ({6, 7, 8, 3} : Finset ℕ) := by
      ext z; simp [ternaryLabelAt]; omega
    rw [heq]; exact dss_ap1_insert (by omega) (by omega)
  · have heq : insert (ternaryLabelAt 0 2) {ternaryLabelAt 1 (3 * 2 + (0 : Fin 3).val),
        ternaryLabelAt 1 (3 * 2 + (1 : Fin 3).val),
        ternaryLabelAt 1 (3 * 2 + (2 : Fin 3).val)} = ({9, 10, 11, 5} : Finset ℕ) := by
      ext z; simp [ternaryLabelAt]; omega
    rw [heq]; exact dss_ap1_insert (by omega) (by omega)

private lemma dss_ternary_d2 {x : ℕ} (hx : x < 9) :
    DistinctSubsetSums (insert (ternaryLabelAt 1 x)
      (univ.image fun a : Fin 3 ↦ ternaryLabelAt 2 (3 * x + a.val))) := by
  rw [image_univ_fin3]
  by_cases hx0 : x = 0
  · subst hx0
    have heq : insert (ternaryLabelAt 1 0) {ternaryLabelAt 2 (3 * 0 + (0 : Fin 3).val),
        ternaryLabelAt 2 (3 * 0 + (1 : Fin 3).val),
        ternaryLabelAt 2 (3 * 0 + (2 : Fin 3).val)} = ({2, 13, 14, 17} : Finset ℕ) := by
      ext z; simp [ternaryLabelAt]
    rw [heq]; exact dss_quad4 (by simp only [mem_forbiddenFourthValues_iff]; decide)
  · by_cases hx1 : x = 1
    · subst hx1
      have heq : insert (ternaryLabelAt 1 1) {ternaryLabelAt 2 (3 * 1 + (0 : Fin 3).val),
          ternaryLabelAt 2 (3 * 1 + (1 : Fin 3).val),
          ternaryLabelAt 2 (3 * 1 + (2 : Fin 3).val)} = ({4, 15, 16, 18} : Finset ℕ) := by
        ext z; simp [ternaryLabelAt]
      rw [heq]; exact dss_quad4 (by simp only [mem_forbiddenFourthValues_iff]; decide)
    · have ha_lo : 6 ≤ ternaryLabelAt 1 x := by dsimp [ternaryLabelAt]; split_ifs <;> omega
      have ha_hi : ternaryLabelAt 1 x ≤ 12 := by dsimp [ternaryLabelAt]; split_ifs <;> omega
      have hc0 : ternaryLabelAt 2 (3 * x + (0 : Fin 3).val) = 13 + 3 * x := by
        dsimp [ternaryLabelAt]; split_ifs <;> omega
      have hc1 : ternaryLabelAt 2 (3 * x + (1 : Fin 3).val) = 14 + 3 * x := by
        dsimp [ternaryLabelAt]; split_ifs <;> omega
      have hc2 : ternaryLabelAt 2 (3 * x + (2 : Fin 3).val) = 15 + 3 * x := by
        dsimp [ternaryLabelAt]; split_ifs <;> omega
      have heq : insert (ternaryLabelAt 1 x) {ternaryLabelAt 2 (3 * x + (0 : Fin 3).val),
          ternaryLabelAt 2 (3 * x + (1 : Fin 3).val),
          ternaryLabelAt 2 (3 * x + (2 : Fin 3).val)} =
          ({13 + 3 * x, 13 + 3 * x + 1, 13 + 3 * x + 2, ternaryLabelAt 1 x} : Finset ℕ) := by
        rw [hc0, hc1, hc2]; ext z; simp only [mem_insert, mem_singleton]; omega
      rw [heq]; exact dss_ap1_insert (k := 13 + 3 * x) (by omega) (by omega)

private lemma dss_ternary_d3 {d x : ℕ} (hd : 3 ≤ d) (hx : x < 3 ^ d) :
    DistinctSubsetSums (insert (ternaryLabelAt (d - 1) x)
      (univ.image fun a : Fin 3 ↦ ternaryLabelAt d (3 * x + a.val))) := by
  let k := ternaryEdgeCount d + 3 * x + 1
  have ha_bounds : 13 ≤ ternaryLabelAt (d - 1) x ∧ ternaryLabelAt (d - 1) x < k - 1 := by
    rcases eq_or_lt_of_le hd with rfl | hd4
    · have h39 := ternaryEdgeCount_three
      have hb2 := (ternaryLabelAt_bounds (d := 2) (y := x) (by simpa using hx)).2.2.1 rfl
      by_cases hx0 : x = 0
      · subst hx0; change 13 ≤ 13 ∧ 13 < _; dsimp [k]; omega
      · dsimp [k]; omega
    · have hpar : ternaryLabelAt (d - 1) x = ternaryEdgeCount (d - 1) + x + 1 := by
        rw [show d - 1 = (d - 4) + 3 by omega]; rfl
      have h39 := ternaryEdgeCount_ge_39 (by omega : 3 ≤ d - 1)
      have hsucc : ternaryEdgeCount d = ternaryEdgeCount (d - 1) + 3 ^ d := by
        have := ternaryEdgeCount_succ (d - 1); rwa [Nat.sub_add_cancel (by omega)] at this
      have hpow : 27 ≤ 3 ^ d :=
        (by decide : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by omega) hd)
      dsimp [k]; by_cases hx0 : x = 0 <;> omega
  have hchild : ∀ b : Fin 3, ternaryLabelAt d (3 * x + b.val) = k + b.val := by
    intro b; rw [show d = (d - 3) + 3 by omega]; dsimp [ternaryLabelAt, k]
    rw [show (d - 3) + 3 = d by omega]; omega
  rw [image_univ_fin3, hchild 0, hchild 1, hchild 2]
  have heq : insert (ternaryLabelAt (d - 1) x) {k + (0 : Fin 3).val, k + (1 : Fin 3).val,
      k + (2 : Fin 3).val} = ({k, k + 1, k + 2, ternaryLabelAt (d - 1) x} : Finset ℕ) := by
    ext z; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mem_insert, mem_singleton]; tauto
  rw [heq]; exact dss_ap1_insert (by omega) ha_bounds.2

private lemma dss_ternary_interior {d x : ℕ} (hd_pos : 0 < d) (hx : x < 3 ^ d) :
    DistinctSubsetSums (insert (ternaryLabelAt (d - 1) x)
      (univ.image fun a : Fin 3 ↦ ternaryLabelAt d (3 * x + a.val))) := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
  · exact dss_ternary_d1 (by simpa using hx)
  · exact dss_ternary_d2 (by simpa using hx)
  · exact dss_ternary_d3 hd3 hx

/-- Every vertex of `perfectTree r 3` (`2 ≤ r`) is an AR-vertex under
`mkTreeSym2Labeling ternaryLabelAt`. -/
theorem isARVertex_ternaryLabelAt {r : ℕ} (hr : 2 ≤ r) (v : TreeVertex r 3) :
    IsARVertex (perfectTree r 3) (mkTreeSym2Labeling ternaryLabelAt) v := by
  have hinj : Function.Injective (@mkTreeSym2Labeling r ternaryLabelAt) :=
    mkTreeSym2Labeling_injective fun _ _ _ hy₁ _ _ _ hy₂ h ↦ ternaryLabelAt_inj hy₁ hy₂ h
  rcases v with ⟨d, u⟩
  by_cases hd0 : d.val = 0
  · rw [isARVertex_iff_incidentLabelFinset hinj,
      incidentLabelFinset_mkTreeSym2Labeling_root (by omega : 1 ≤ r) ternaryLabelAt hd0 u,
      image_univ_fin3]
    have heq : ({ternaryLabelAt 0 (0 : Fin 3).val, ternaryLabelAt 0 (1 : Fin 3).val,
        ternaryLabelAt 0 (2 : Fin 3).val} : Finset ℕ) = {1, 3, 5} := by
      ext z; simp [ternaryLabelAt]
    rw [heq]; exact distinctSubsetSums_of_card_le_three_of_odd (by decide) (by decide)
  · by_cases hdr : d.val = r
    · refine isARVertex_of_degree_le_two hinj (fun e ↦ ?_)
        (by rw [degree_perfectTree_leaf (by omega : 1 ≤ r) hdr u]; omega)
      obtain ⟨u₀, v₀, huv₀, he₀⟩ := exists_directed_treeEdge e
      have hs : e = ⟨s(u₀, v₀), (perfectTree_adj u₀ v₀).mpr (Or.inl huv₀)⟩ := Subtype.ext he₀
      rw [hs, mkTreeSym2Labeling_of_isTreeChild ternaryLabelAt huv₀]
      obtain ⟨hd₀, _⟩ := (isTreeChild_def u₀ v₀).mp huv₀
      have hy₀ : wordIndex v₀.2 < 3 ^ (u₀.1.val + 1) := by
        rw [← hd₀]; exact wordIndex_lt (by decide : 1 ≤ 3) v₀.2
      exact (ternaryLabelAt_bounds_of_lt hr (by have := v₀.1.isLt; omega) hy₀).1
    · have hd_pos : 0 < d.val := Nat.pos_of_ne_zero hd0
      have hd_lt : d.val < r := by have := d.isLt; omega
      rw [isARVertex_iff_incidentLabelFinset hinj,
        incidentLabelFinset_mkTreeSym2Labeling_interior ternaryLabelAt hd_pos hd_lt u]
      exact dss_ternary_interior hd_pos (wordIndex_lt (by decide : 1 ≤ 3) u)

/-- Every perfect ternary tree $T_{r,3}$ of depth `r ≥ 2` is an AR-graph. -/
theorem isARGraph_perfectTree_three {r : ℕ} (hr : 2 ≤ r) : IsARGraph (perfectTree r 3) := by
  have hinj : Function.Injective (@mkTreeSym2Labeling r ternaryLabelAt) :=
    mkTreeSym2Labeling_injective fun _ _ _ hy₁ _ _ _ hy₂ h ↦ ternaryLabelAt_inj hy₁ hy₂ h
  rw [isARGraph_def, card_edgeFinset_perfectTree_three]
  refine ⟨mkTreeSym2Labeling ternaryLabelAt,
    isARLabelingWithBound_def.mpr ⟨isARLabeling_def.mpr
      ⟨hinj, fun v ↦ isARVertex_ternaryLabelAt hr v⟩, fun e ↦ ?_⟩⟩
  obtain ⟨u₀, v₀, huv₀, he₀⟩ := exists_directed_treeEdge e
  have hs : e = ⟨s(u₀, v₀), (perfectTree_adj u₀ v₀).mpr (Or.inl huv₀)⟩ := Subtype.ext he₀
  rw [hs, mkTreeSym2Labeling_of_isTreeChild ternaryLabelAt huv₀]
  obtain ⟨hd₀, _⟩ := (isTreeChild_def u₀ v₀).mp huv₀
  have hy₀ : wordIndex v₀.2 < 3 ^ (u₀.1.val + 1) := by
    rw [← hd₀]; exact wordIndex_lt (by decide : 1 ≤ 3) v₀.2
  exact ternaryLabelAt_bounds_of_lt hr (by have := v₀.1.isLt; omega) hy₀

/-- Every perfect ternary tree $T_{r,3}$ of depth `r ≠ 1` is an AR-graph. -/
theorem isARGraph_perfectTree_three_of_ne_one {r : ℕ} (hr : r ≠ 1) :
    IsARGraph (perfectTree r 3) := by
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · exact isARGraph_of_card_edgeFinset_eq_zero (perfectTree 0 3) (by simp)
  · exact isARGraph_perfectTree_three (by omega)

/-- The perfect ternary tree $T_{r,3}$ is an AR-graph if and only if `r ≠ 1`. -/
theorem isARGraph_perfectTree_three_iff {r : ℕ} :
    IsARGraph (perfectTree r 3) ↔ r ≠ 1 :=
  ⟨fun h h1 ↦ not_isARGraph_perfectTree_one_three (h1 ▸ h), isARGraph_perfectTree_three_of_ne_one⟩

end Papers.arxiv_2502_11760
