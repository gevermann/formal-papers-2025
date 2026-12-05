module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. A. Buslov (Vasily Buslov), "Digraphs of potential barriers: properties of their tree
structure and algorithm for constructing minimum spanning forests", arXiv:2504.14484
(2025-04-20), https://arxiv.org/abs/2504.14484. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.EnteringForest
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Linarith

/-!
# Definitions and Basic Weight Algebra for Potential Barrier Digraphs

This module formalizes Sections 1–3 of V. A. Buslov, *Digraphs of potential barriers: properties
of their tree structure and algorithm for constructing minimum spanning forests*
(`arXiv:2504.14484`, snapshot dated 2025-04-20):

1. **Directed arc weights on subsets and total weights (`arcWeightOn`, `arcWeight`)**: Eq. (1),
   additivity across disjoint vertex sets, preservation under `Digraph.replaceOutArcs`, and
   restriction to `Digraph.restrictVerts` when no arcs leave the subset.
2. **Spanning entering forests and minimum weights (`enteringForestsK`, `phi`,
   `minEnteringForestsK`)**: Eq. (2), empty-forest and one-arc base cases (`phi_card`,
   `phi_zero_of_nonempty`, `phi_card_sub_one`), and induced subforest families
   `enteringForestsKRestrict` / `minEnteringForestsKRestrict`.
3. **Pseudo-descendants and descendants (`IsPseudoDescendant`, `IsDescendant`,
   `IsAnyDescendant`)**: exact tree-agreement outside the replaced component and arc-weight
   decomposition.
4. **Rooted and unrooted subset tree/forest minima (`lambdaBulletAt`, `lambdaBullet`,
   `muBulletAt`, `muBullet`, `muCirc`, `IsExitingTreeOn`, `lambdaCircAt`, `lambdaCirc`)**:
   Eqs. (3)–(10) using `WithTop ℝ` so empty families evaluate canonically to `⊤` (`∞`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `arcWeightOn`, `arcWeight`, `arcWeightOn_replaceOutArcs_of_subset`, `arcWeight_replaceOutArcs`
- `withTopSub`
- `IsEnteringForestK`, `enteringForestsK`, `phi`, `IsMinEnteringForestK`, `minEnteringForestsK`
- `IsPseudoDescendant`, `IsDescendant`, `IsAnyDescendant`
- `enteringTreesOn`, `enteringTreesOnUnion`, `lambdaBulletAt`, `lambdaBullet`,
  `minEnteringTreesOnAt`, `minEnteringTreesOn`
- `enteringForestsBulletAt`, `muBulletAt`, `muBullet`, `enteringForestsCirc`, `muCirc`
- `IsExitingTreeOn`, `exitingTreesOn`, `exitingTreesOnUnion`, `lambdaCircAt`, `lambdaCirc`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Section 1, Eq. (1): `arcWeightOn`, `arcWeight`, `arcWeightOn_eq_arcWeight_restrictVerts`.
  - Section 1, Eq. (2): `enteringForestsK`, `phi`, `minEnteringForestsK`, `phi_card`,
    `phi_zero_of_nonempty`, `phi_card_sub_one`.
  - Section 1 (`lines 91–102`): `enteringForestsKRestrict`, `minEnteringForestsKRestrict`,
    `IsPseudoDescendant`, `IsDescendant`, `IsAnyDescendant`.
  - Section 2.2, Eqs. (3)–(6): `enteringTreesOn`, `enteringTreesOnUnion`, `lambdaBulletAt`,
    `lambdaBullet`, `minEnteringTreesOnAt`, `minEnteringTreesOn`, `enteringForestsBulletAt`,
    `muBulletAt`, `muBullet`, `enteringForestsCirc`, `muCirc`.
  - Section 3, Eqs. (7)–(10): `IsExitingTreeOn`, `exitingTreesOn`, `exitingTreesOnUnion`,
    `lambdaCircAt`, `lambdaCirc`, `isExitingTreeOn_iff_exists_restrictVerts`,
    `arcWeight_of_isExitingTreeOn`, `lambdaCirc_eq_inf_lambdaCircAt`.

-/

@[expose] public section

open Finset Function Relation Digraph SimpleGraph

namespace Papers.arxiv_2504_14484

section WithTopHelpers

/-- Subtraction on `WithTop ℝ`: yields `a - r` when the right operand is finite `(r : ℝ)`, and `⊤`
when either operand is `⊤`. -/
noncomputable def withTopSub (a b : WithTop ℝ) : WithTop ℝ :=
  match b with
  | (r : ℝ) => a + ((-r : ℝ) : WithTop ℝ)
  | ⊤ => ⊤

lemma withTopSub_def (a b : WithTop ℝ) :
    withTopSub a b = match b with
      | (r : ℝ) => a + ((-r : ℝ) : WithTop ℝ)
      | ⊤ => ⊤ := rfl

@[simp] theorem withTopSub_coe (a : WithTop ℝ) (r : ℝ) :
    withTopSub a (r : WithTop ℝ) = a + ((-r : ℝ) : WithTop ℝ) := rfl

theorem withTopSub_coe_coe (x y : ℝ) :
    withTopSub (x : WithTop ℝ) (y : WithTop ℝ) = ((x - y : ℝ) : WithTop ℝ) := by
  change (x : WithTop ℝ) + ((-y : ℝ) : WithTop ℝ) = ((x - y : ℝ) : WithTop ℝ)
  rw [← WithTop.coe_add, ← sub_eq_add_neg]

@[simp] theorem withTopSub_top_left (b : WithTop ℝ) : withTopSub ⊤ b = ⊤ := by
  cases b <;> rfl

@[simp] theorem withTopSub_top_right (a : WithTop ℝ) : withTopSub a ⊤ = ⊤ := rfl

theorem withTopSub_le_withTopSub_of_le {a₁ a₂ : WithTop ℝ} {r : ℝ} (h : a₁ ≤ a₂) :
    withTopSub a₁ (r : WithTop ℝ) ≤ withTopSub a₂ (r : WithTop ℝ) := by
  simpa [withTopSub] using add_le_add_right h ((-r : ℝ) : WithTop ℝ)

theorem finset_inf_add_const {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) (c : WithTop ℝ) :
    s.inf f + c = s.inf (fun i ↦ f i + c) := by
  refine Finset.apply_inf_eq_inf_comp (fun x : WithTop ℝ ↦ x + c) ?_ ?_
  · intro x y
    induction x using WithTop.recTopCoe with
    | top =>
      induction c using WithTop.recTopCoe <;> simp
    | coe x =>
      induction y using WithTop.recTopCoe with
      | top =>
        induction c using WithTop.recTopCoe <;> simp
      | coe y =>
        induction c using WithTop.recTopCoe with
        | top => simp
        | coe c =>
          norm_cast
          exact min_add x y c
  · simp

theorem finset_inf_withTopSub_coe {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) (r : ℝ) :
    withTopSub (s.inf f) (r : WithTop ℝ) = s.inf (fun i ↦ withTopSub (f i) (r : WithTop ℝ)) := by
  simpa [withTopSub] using finset_inf_add_const s f ((-r : ℝ) : WithTop ℝ)

theorem coe_finset_inf_real {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.inf (fun i ↦ (f i : WithTop ℝ)) = ((s.inf' hs f : ℝ) : WithTop ℝ) := by
  rw [← Finset.inf'_eq_inf hs]
  refine Finset.Nonempty.cons_induction (hs := hs) ?_ ?_
  · intro i; simp
  · intro a t ha ht ih
    rw [Finset.inf'_cons ht, Finset.inf'_cons ht, ih]
    norm_cast

end WithTopHelpers

section FiniteSubgraphs

/-- Finite set of all digraphs on a finite vertex type `V` satisfying predicate `p`. -/
noncomputable def digraphFinset {V : Type*} [Fintype V] (p : Digraph V → Prop) :
    Finset (Digraph V) :=
  let _ : Finite (Digraph V) := Finite.of_injective Digraph.Adj fun D₁ D₂ h ↦ by
    ext u v; exact (congrFun (congrFun h u) v).to_iff
  (Set.toFinite {D : Digraph V | p D}).toFinset

@[simp] theorem mem_digraphFinset_iff {V : Type*} [Fintype V] {p : Digraph V → Prop}
    {D : Digraph V} : D ∈ digraphFinset p ↔ p D := by
  simp [digraphFinset]

/-- Finite set of all simple graphs on a finite vertex type `V` satisfying predicate `p`. -/
noncomputable def simpleGraphFinset {V : Type*} [Fintype V] (p : SimpleGraph V → Prop) :
    Finset (SimpleGraph V) :=
  let _ : Finite (SimpleGraph V) := Finite.of_injective SimpleGraph.Adj fun G₁ G₂ h ↦ by
    ext u v; exact (congrFun (congrFun h u) v).to_iff
  (Set.toFinite {G : SimpleGraph V | p G}).toFinset

@[simp] theorem mem_simpleGraphFinset_iff {V : Type*} [Fintype V] {p : SimpleGraph V → Prop}
    {G : SimpleGraph V} : G ∈ simpleGraphFinset p ↔ p G := by
  simp [simpleGraphFinset]

/-- Finite set of all arcs `(i, j)` of a digraph `D` on a finite vertex type `V`. -/
noncomputable def arcFinset {V : Type*} [Fintype V] (D : Digraph V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun p ↦ D.Adj p.1 p.2) (Classical.decPred _) Finset.univ

@[simp] theorem mem_arcFinset_iff {V : Type*} [Fintype V] {D : Digraph V} {p : V × V} :
    p ∈ arcFinset D ↔ D.Adj p.1 p.2 := by
  simp [arcFinset]

end FiniteSubgraphs

section ArcWeights
variable {V : Type*} [Fintype V]

/-- Directed arc weight $\Upsilon^G_{\mathcal{S}}$ of a digraph `G` on vertex subset `S`: the sum
of `v i j` over all arcs `(i, j) ∈ A(G)` whose tail `i` lies in `S`. -/
noncomputable def arcWeightOn (v : V → V → ℝ) (G : Digraph V) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j : V, by classical exact if G.Adj i j then v i j else 0

lemma arcWeightOn_def (v : V → V → ℝ) (G : Digraph V) (S : Finset V) :
    arcWeightOn v G S =
      ∑ i ∈ S, ∑ j : V, by classical exact if G.Adj i j then v i j else 0 := rfl

/-- Total directed arc weight $\Upsilon^G = \Upsilon^G_{\mathcal{N}}$ of a digraph `G`. -/
noncomputable def arcWeight (v : V → V → ℝ) (G : Digraph V) : ℝ :=
  arcWeightOn v G Finset.univ

lemma arcWeight_def (v : V → V → ℝ) (G : Digraph V) :
    arcWeight v G = arcWeightOn v G Finset.univ := rfl

@[simp] theorem arcWeightOn_empty (v : V → V → ℝ) (G : Digraph V) :
    arcWeightOn v G ∅ = 0 := by
  simp [arcWeightOn_def]

@[simp] theorem arcWeightOn_bot (v : V → V → ℝ) (S : Finset V) :
    arcWeightOn v (⊥ : Digraph V) S = 0 := by
  simp [arcWeightOn_def]

@[simp] theorem arcWeight_bot (v : V → V → ℝ) :
    arcWeight v (⊥ : Digraph V) = 0 := by
  simp [arcWeight_def]

theorem arcWeightOn_singleton (v : V → V → ℝ) (G : Digraph V) (i : V) :
    arcWeightOn v G {i} = ∑ j : V, by classical exact if G.Adj i j then v i j else 0 := by
  simp [arcWeightOn_def]

theorem arcWeightOn_congr {v : V → V → ℝ} {G₁ G₂ : Digraph V} {S : Finset V}
    (h : ∀ i ∈ S, ∀ j : V, G₁.Adj i j ↔ G₂.Adj i j) :
    arcWeightOn v G₁ S = arcWeightOn v G₂ S := by
  classical
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [h i hi j]

theorem arcWeightOn_union [DecidableEq V] (v : V → V → ℝ) (G : Digraph V) {S T : Finset V}
    (hdj : Disjoint S T) :
    arcWeightOn v G (S ∪ T) = arcWeightOn v G S + arcWeightOn v G T := by
  simp [arcWeightOn_def, Finset.sum_union hdj]

theorem arcWeightOn_biUnion {ι : Type*} [DecidableEq V] (v : V → V → ℝ) (G : Digraph V)
    (s : Finset ι) (f : ι → Finset V) (hdj : (s : Set ι).PairwiseDisjoint f) :
    arcWeightOn v G (s.biUnion f) = ∑ x ∈ s, arcWeightOn v G (f x) := by
  simp [arcWeightOn_def, Finset.sum_biUnion hdj]

theorem arcWeightOn_add_sdiff [DecidableEq V] (v : V → V → ℝ) (G : Digraph V) {S T : Finset V}
    (hTS : T ⊆ S) :
    arcWeightOn v G T + arcWeightOn v G (S \ T) = arcWeightOn v G S := by
  rw [← arcWeightOn_union v G disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hTS]

theorem arcWeightOn_sdiff [DecidableEq V] (v : V → V → ℝ) (G : Digraph V) {S T : Finset V}
    (hTS : T ⊆ S) :
    arcWeightOn v G (S \ T) = arcWeightOn v G S - arcWeightOn v G T := by
  linarith [arcWeightOn_add_sdiff v G hTS]

theorem arcWeightOn_add_compl [DecidableEq V] (v : V → V → ℝ) (G : Digraph V) (S : Finset V) :
    arcWeightOn v G S + arcWeightOn v G (Finset.univ \ S) = arcWeight v G :=
  arcWeightOn_add_sdiff v G (Finset.subset_univ S)

theorem arcWeightOn_replaceOutArcs_of_subset (v : V → V → ℝ) (F G : Digraph V) (D S : Finset V)
    (hSD : S ⊆ D) :
    arcWeightOn v (F.replaceOutArcs G (D : Set V)) S = arcWeightOn v G S :=
  arcWeightOn_congr fun i hi _ ↦ by
    simp [replaceOutArcs_adj, Finset.mem_coe.mpr (hSD hi)]

theorem arcWeightOn_replaceOutArcs_of_disjoint (v : V → V → ℝ) (F G : Digraph V) (D S : Finset V)
    (hdj : Disjoint S D) :
    arcWeightOn v (F.replaceOutArcs G (D : Set V)) S = arcWeightOn v F S :=
  arcWeightOn_congr fun i hi _ ↦ by
    have hiD : i ∉ D := Finset.disjoint_left.mp hdj hi
    simp [replaceOutArcs_adj, hiD]

theorem arcWeight_replaceOutArcs (v : V → V → ℝ) (F G : Digraph V) (D : Finset V) :
    arcWeight v (F.replaceOutArcs G (D : Set V)) =
      arcWeight v F - arcWeightOn v F D + arcWeightOn v G D := by
  classical
  have h1 := arcWeightOn_add_compl v (F.replaceOutArcs G (D : Set V)) D
  have h2 := arcWeightOn_add_compl v F D
  rw [arcWeightOn_replaceOutArcs_of_subset v F G D D Subset.rfl,
    arcWeightOn_replaceOutArcs_of_disjoint v F G D (Finset.univ \ D)
      disjoint_sdiff_self_left] at h1
  linarith

theorem arcWeightOn_eq_arcWeight_restrictVerts (v : V → V → ℝ) (G : Digraph V) (S : Finset V)
    (hout : G.outCutSet (S : Set V) = ∅) :
    arcWeightOn v G S = arcWeight v (G.restrictVerts (S : Set V)) := by
  classical
  have hout' : ∀ i ∈ S, ∀ j : V, G.Adj i j → j ∈ S := by
    intro i hi j hij
    by_contra hj
    have hmem : j ∈ G.outCutSet (S : Set V) := ⟨hj, i, hi, hij⟩
    rw [hout] at hmem
    exact hmem
  have hsum_compl : arcWeightOn v (G.restrictVerts (S : Set V)) (Finset.univ \ S) = 0 := by
    simp only [arcWeightOn_def]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    exact ite_eq_right (fun hij : (G.restrictVerts (S : Set V)).Adj i j ↦ (hiS hij.2.1).elim)
  rw [← arcWeightOn_add_compl v (G.restrictVerts (S : Set V)) S, hsum_compl, add_zero]
  refine arcWeightOn_congr fun i hi j ↦ ?_
  simp only [Digraph.restrictVerts_adj, Finset.mem_coe]
  exact ⟨fun hij ↦ ⟨hij, hi, hout' i hi j hij⟩, (·.1)⟩

theorem arcWeight_eq_arcWeightOn_of_supportedOn (v : V → V → ℝ) {T : Digraph V} {S : Finset V}
    (hsupp : T.SupportedOn (S : Set V)) :
    arcWeight v T = arcWeightOn v T S := by
  classical
  have hcompl : arcWeightOn v T (Finset.univ \ S) = 0 := by
    simp only [arcWeightOn_def]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    exact ite_eq_right (fun hij : T.Adj i j ↦ (hiS (hsupp hij).1).elim)
  rw [← arcWeightOn_add_compl v T S, hcompl, add_zero]

theorem arcWeightOn_eq_arcWeight_of_supportedOn (v : V → V → ℝ) {T : Digraph V} {S : Finset V}
    (hsupp : T.SupportedOn (S : Set V)) :
    arcWeightOn v T S = arcWeight v T :=
  (arcWeight_eq_arcWeightOn_of_supportedOn v hsupp).symm

theorem arcWeight_of_single_arc (v : V → V → ℝ) {T : Digraph V} {a b : V}
    (hT : ∀ i j : V, T.Adj i j ↔ i = a ∧ j = b) :
    arcWeight v T = v a b := by
  classical
  simp only [arcWeight_def, arcWeightOn_def, hT]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

theorem arcWeightOn_eq_sum_outArcs_of_isEnteringForest (v : V → V → ℝ) {F : Digraph V}
    (S : Finset V) (f : V → V)
    (hf : ∀ i ∈ S, ∀ j : V, F.Adj i j ↔ j = f i ∧ ¬ F.IsSink i) :
    arcWeightOn v F S = ∑ i ∈ S, by classical exact if F.IsSink i then 0 else v i (f i) := by
  classical
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hs : F.IsSink i
  · simp only [hs, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hs j]
  · simp only [hs, ↓reduceIte]
    rw [Finset.sum_eq_single (f i)]
    · simp [(hf i hi (f i)).mpr ⟨rfl, hs⟩]
    · intro j _ hj
      have hnot : ¬ F.Adj i j := fun hadj ↦ hj ((hf i hi j).mp hadj).1
      simp [hnot]
    · intro hmem; exact (hmem (Finset.mem_univ (f i))).elim

theorem arcWeightOn_of_isEnteringForest_sum (v : V → V → ℝ) {F : Digraph V}
    (hF : F.IsEnteringForest) (S : Finset V) :
    arcWeightOn v F S =
      ∑ i ∈ S, by classical exact
        if h : ∃ j : V, F.Adj i j then v i h.choose else 0 := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hex
  · rw [Finset.sum_eq_single hex.choose]
    · simp [hex.choose_spec]
    · intro j _ hj
      have hnot : ¬ F.Adj i j := fun hadj ↦ hj (hF.eq_of_adj_left hadj hex.choose_spec)
      simp [hnot]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun hadj ↦ (hex ⟨j, hadj⟩).elim)

end ArcWeights

section SpanningForests
variable {V : Type*} [Fintype V]

/-- Predicate for `F` being a spanning entering forest of `D` with `k` trees
(`F ∈ \mathcal{F}^k`). -/
def IsEnteringForestK (D F : Digraph V) (k : ℕ) : Prop :=
  F ≤ D ∧ F.IsEnteringForest ∧ F.enteringRootFinset.card = k

lemma isEnteringForestK_def (D F : Digraph V) (k : ℕ) :
    IsEnteringForestK D F k ↔ F ≤ D ∧ F.IsEnteringForest ∧ F.enteringRootFinset.card = k := Iff.rfl

/-- The finite set $\mathcal{F}^k$ of spanning entering forests of `D` consisting of `k` trees. -/
noncomputable def enteringForestsK (D : Digraph V) (k : ℕ) : Finset (Digraph V) :=
  digraphFinset (fun F ↦ IsEnteringForestK D F k)

@[simp] theorem mem_enteringForestsK_iff {D F : Digraph V} {k : ℕ} :
    F ∈ enteringForestsK D k ↔ F ≤ D ∧ F.IsEnteringForest ∧ F.enteringRootFinset.card = k := by
  simp [enteringForestsK, isEnteringForestK_def]

/-- Minimum total weight $\phi^k = \min_{F \in \mathcal{F}^k} \Upsilon^F$, defaulting to `⊤` (`∞`)
when $\mathcal{F}^k = \emptyset$. -/
noncomputable def phi (D : Digraph V) (v : V → V → ℝ) (k : ℕ) : WithTop ℝ :=
  (enteringForestsK D k).inf (fun F ↦ (arcWeight v F : WithTop ℝ))

lemma phi_def (D : Digraph V) (v : V → V → ℝ) (k : ℕ) :
    phi D v k = (enteringForestsK D k).inf (fun F ↦ (arcWeight v F : WithTop ℝ)) := rfl

/-- Predicate for `F` being a minimal $k$-tree spanning entering forest
($F \in \tilde{\mathcal{F}}^k$). -/
def IsMinEnteringForestK (D : Digraph V) (v : V → V → ℝ) (k : ℕ) (F : Digraph V) : Prop :=
  F ∈ enteringForestsK D k ∧ (arcWeight v F : WithTop ℝ) = phi D v k

/-- The finite set $\tilde{\mathcal{F}}^k$ of minimal spanning entering forests with `k` trees. -/
noncomputable def minEnteringForestsK (D : Digraph V) (v : V → V → ℝ) (k : ℕ) :
    Finset (Digraph V) :=
  digraphFinset (IsMinEnteringForestK D v k)

@[simp] theorem mem_minEnteringForestsK_iff {D F : Digraph V} {v : V → V → ℝ} {k : ℕ} :
    F ∈ minEnteringForestsK D v k ↔
      F ∈ enteringForestsK D k ∧ (arcWeight v F : WithTop ℝ) = phi D v k := by
  simp [minEnteringForestsK, IsMinEnteringForestK]

theorem phi_le_arcWeight {D F : Digraph V} {v : V → V → ℝ} {k : ℕ}
    (hF : F ∈ enteringForestsK D k) : phi D v k ≤ (arcWeight v F : WithTop ℝ) :=
  Finset.inf_le hF

theorem exists_mem_minEnteringForestsK {D : Digraph V} (v : V → V → ℝ) {k : ℕ}
    (hne : (enteringForestsK D k).Nonempty) :
    ∃ F, F ∈ minEnteringForestsK D v k := by
  obtain ⟨F, hF, heq⟩ := Finset.exists_mem_eq_inf (enteringForestsK D k) hne
    (fun F ↦ (arcWeight v F : WithTop ℝ))
  exact ⟨F, mem_minEnteringForestsK_iff.mpr ⟨hF, heq.symm⟩⟩

theorem isMinEnteringForestK_iff_forall {D F : Digraph V} {v : V → V → ℝ} {k : ℕ} :
    F ∈ minEnteringForestsK D v k ↔
      F ∈ enteringForestsK D k ∧ ∀ G ∈ enteringForestsK D k, arcWeight v F ≤ arcWeight v G := by
  rw [mem_minEnteringForestsK_iff]
  refine and_congr_right fun hF ↦ ?_
  constructor
  · intro heq G hG
    have hle : (arcWeight v F : WithTop ℝ) ≤ (arcWeight v G : WithTop ℝ) :=
      heq ▸ phi_le_arcWeight hG
    exact WithTop.coe_le_coe.mp hle
  · intro hmin
    refine le_antisymm ?_ (phi_le_arcWeight hF)
    exact Finset.le_inf fun G hG ↦ WithTop.coe_le_coe.mpr (hmin G hG)

/-- Induced subdigraph family $\mathcal{F}^k|_{\mathcal{S}}$. -/
noncomputable def enteringForestsKRestrict (D : Digraph V) (k : ℕ) (S : Finset V) :
    Finset (Digraph V) :=
  digraphFinset (fun H ↦ ∃ F ∈ enteringForestsK D k, H = F.restrictVerts (S : Set V))

@[simp] theorem mem_enteringForestsKRestrict_iff {D : Digraph V} {k : ℕ} {S : Finset V}
    {H : Digraph V} :
    H ∈ enteringForestsKRestrict D k S ↔
      ∃ F ∈ enteringForestsK D k, H = F.restrictVerts (S : Set V) := by
  simp [enteringForestsKRestrict]

/-- Induced minimal-subdigraph family $\tilde{\mathcal{F}}^k|_{\mathcal{S}}$. -/
noncomputable def minEnteringForestsKRestrict (D : Digraph V) (v : V → V → ℝ) (k : ℕ)
    (S : Finset V) : Finset (Digraph V) :=
  digraphFinset (fun H ↦ ∃ F ∈ minEnteringForestsK D v k, H = F.restrictVerts (S : Set V))

@[simp] theorem mem_minEnteringForestsKRestrict_iff {D : Digraph V} {v : V → V → ℝ} {k : ℕ}
    {S : Finset V} {H : Digraph V} :
    H ∈ minEnteringForestsKRestrict D v k S ↔
      ∃ F ∈ minEnteringForestsK D v k, H = F.restrictVerts (S : Set V) := by
  simp [minEnteringForestsKRestrict]

theorem eq_bot_of_card_enteringRootFinset_eq_card {F : Digraph V}
    (hcard : F.enteringRootFinset.card = Fintype.card V) :
    F = ⊥ := by
  have huniv : F.enteringRootFinset = Finset.univ :=
    Finset.eq_univ_of_card F.enteringRootFinset hcard
  ext u v
  simp only [Digraph.bot_adj, iff_false]
  have hs : F.IsSink u := mem_enteringRootFinset_iff.mp (huniv ▸ Finset.mem_univ u)
  exact hs v

theorem enteringForestsK_card (D : Digraph V) :
    enteringForestsK D (Fintype.card V) = {⊥} := by
  ext F
  simp only [mem_enteringForestsK_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, hc⟩ ↦ eq_bot_of_card_enteringRootFinset_eq_card hc, ?_⟩
  rintro rfl
  simp

/-- For any digraph on `N` vertices, $\mathcal{F}^N = \{\bot\}$ and $\phi^N = 0$. -/
@[simp] theorem phi_card (D : Digraph V) (v : V → V → ℝ) :
    phi D v (Fintype.card V) = (0 : ℝ) := by
  simp [phi_def, enteringForestsK_card]

/-- When the vertex set is nonempty, $\mathcal{F}^0 = \emptyset$ and $\phi^0 = \infty$. -/
@[simp] theorem phi_zero_of_nonempty [Nonempty V] (D : Digraph V) (v : V → V → ℝ) :
    phi D v 0 = ⊤ := by
  have hemp : enteringForestsK D 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro F hF
    rw [mem_enteringForestsK_iff] at hF
    obtain ⟨r, hr, _⟩ := hF.2.1.existsUnique_root_reflTransGen (Classical.arbitrary V)
    have hmem : r ∈ F.enteringRootFinset := mem_enteringRootFinset_iff.mpr hr.1
    have hpos : 0 < F.enteringRootFinset.card := Finset.card_pos.mpr ⟨r, hmem⟩
    omega
  simp [phi_def, hemp]

/-- For a loopless digraph `D` on `N` vertices (`2 ≤ N`), every forest in $\mathcal{F}^{N-1}$
consists of a single arc `(i, j) ∈ A(D)`, and
$\phi^{N-1} = \min_{(i,j) \in \mathcal{A}D} v_{ij}$. -/
theorem phi_card_sub_one {D : Digraph V} (hD : D.IsLoopless) (v : V → V → ℝ)
    (hN : 2 ≤ Fintype.card V) :
    phi D v (Fintype.card V - 1) =
      (arcFinset D).inf (fun p ↦ (v p.1 p.2 : WithTop ℝ)) := by
  classical
  rw [phi_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun p hp ↦ ?_
    obtain ⟨a, b⟩ := p
    have hadj : D.Adj a b := mem_arcFinset_iff.mp hp
    have hne : a ≠ b := hD.ne_of_adj hadj
    let F : Digraph V := ⟨fun i j ↦ i = a ∧ j = b⟩
    have hF_le : F ≤ D := by
      intro i j ⟨hi, hj⟩; subst hi; subst hj; exact hadj
    have hF_forest : F.IsEnteringForest := by
      rw [isEnteringForest_iff]
      refine ⟨fun x hx ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩
      obtain ⟨w, hxw, hwx⟩ := TransGen.head'_iff.mp hx
      rcases Relation.ReflTransGen.cases_head hwx with rfl | ⟨z, hwz, _⟩
      · exact hne (hxw.1.symm.trans hxw.2)
      · exact hne (hwz.1.symm.trans hxw.2)
    have hF_roots : F.enteringRootFinset = Finset.univ.erase a := by
      ext r
      simp only [mem_enteringRootFinset_iff, isSink_iff, Finset.mem_erase, Finset.mem_univ,
        and_true, F]
      exact ⟨fun h ha ↦ h b ⟨ha, rfl⟩, fun h w ⟨ha, _⟩ ↦ h ha⟩
    have hF_card : F.enteringRootFinset.card = Fintype.card V - 1 := by
      rw [hF_roots, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    have hF_mem : F ∈ enteringForestsK D (Fintype.card V - 1) :=
      mem_enteringForestsK_iff.mpr ⟨hF_le, hF_forest, hF_card⟩
    have hw : arcWeight v F = v a b := arcWeight_of_single_arc v (fun _ _ ↦ Iff.rfl)
    simpa [hw] using
      Finset.inf_le (f := fun F ↦ (arcWeight v F : WithTop ℝ)) hF_mem
  · refine Finset.le_inf fun F hF ↦ ?_
    rw [mem_enteringForestsK_iff] at hF
    obtain ⟨hF_le, hF_forest, hF_card⟩ := hF
    have harc := hF_forest.arcCount_add_card_enteringRootFinset
    have harc_one : F.arcCount = 1 := by omega
    rw [arcCount_eq_card_filter] at harc_one
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_eq_one.mp harc_one
    have hab_adj : F.Adj a b := by
      have : (a, b) ∈ Finset.univ.filter (fun p : V × V ↦ F.Adj p.1 p.2) :=
        hab ▸ Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
    have hF_iff : ∀ i j : V, F.Adj i j ↔ i = a ∧ j = b := by
      intro i j
      constructor
      · intro hij
        have hm : (i, j) ∈ Finset.univ.filter (fun p : V × V ↦ F.Adj p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        rw [hab, Finset.mem_singleton] at hm
        exact ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩
      · rintro ⟨rfl, rfl⟩; exact hab_adj
    have hw : arcWeight v F = v a b := arcWeight_of_single_arc v hF_iff
    rw [hw]
    exact Finset.inf_le (f := fun p : V × V ↦ (v p.1 p.2 : WithTop ℝ))
      ((mem_arcFinset_iff (p := (a, b))).mpr (hF_le hab_adj))

end SpanningForests

section Descendants

section Basic
variable {V : Type*}

/-- `G` is a pseudo-descendant of `F` by root `j` ($G \in \mathcal{P}^F_j$):
`F` and `G` are spanning entering forests of `D` with $\mathcal{K}_G = \mathcal{K}_F \setminus
\{j\}$ and $G|_{\mathcal{V}T^F_q} = T^F_q$ for all $q \in \mathcal{K}_G$. -/
def IsPseudoDescendant (D F G : Digraph V) (j : V) : Prop :=
  F ≤ D ∧ F.IsEnteringForest ∧ G ≤ D ∧ G.IsEnteringForest ∧
    j ∈ F.enteringRoots ∧ G.enteringRoots = F.enteringRoots \ {j} ∧
    ∀ q ∈ G.enteringRoots,
      G.restrictVerts (F.enteringTreeVerts q) = F.restrictVerts (F.enteringTreeVerts q)

lemma isPseudoDescendant_def (D F G : Digraph V) (j : V) :
    IsPseudoDescendant D F G j ↔
      F ≤ D ∧ F.IsEnteringForest ∧ G ≤ D ∧ G.IsEnteringForest ∧
        j ∈ F.enteringRoots ∧ G.enteringRoots = F.enteringRoots \ {j} ∧
        ∀ q ∈ G.enteringRoots,
          G.restrictVerts (F.enteringTreeVerts q) = F.restrictVerts (F.enteringTreeVerts q) :=
  Iff.rfl

/-- `G` is a descendant of `F` by root `j` ($G \in \mathcal{R}^F_j$):
`G \in \mathcal{P}^F_j` and $G|_{\mathcal{V}T^F_j}$ is an entering tree. -/
def IsDescendant (D F G : Digraph V) (j : V) : Prop :=
  IsPseudoDescendant D F G j ∧ (G.induce (F.enteringTreeVerts j)).IsEnteringTree

lemma isDescendant_def (D F G : Digraph V) (j : V) :
    IsDescendant D F G j ↔
      IsPseudoDescendant D F G j ∧ (G.induce (F.enteringTreeVerts j)).IsEnteringTree :=
  Iff.rfl

/-- `G` is a descendant of `F`
($G \in \mathcal{R}^F = \bigcup_{j \in \mathcal{K}_F} \mathcal{R}^F_j$). -/
def IsAnyDescendant (D F G : Digraph V) : Prop :=
  ∃ j ∈ F.enteringRoots, IsDescendant D F G j

theorem IsPseudoDescendant.adj_iff_of_notMem_enteringTreeVerts [Finite V] {D F G : Digraph V}
    {j : V} (h : IsPseudoDescendant D F G j) {u w : V} (hu : u ∉ F.enteringTreeVerts j) :
    G.Adj u w ↔ F.Adj u w := by
  obtain ⟨q, ⟨hq, huq⟩, _⟩ := h.2.1.existsUnique_root_reflTransGen u
  have hqj : q ≠ j := fun h' ↦ hu (h' ▸ huq)
  have hqG : q ∈ G.enteringRoots := by
    rw [h.2.2.2.2.2.1]
    exact ⟨hq, hqj⟩
  have heq := h.2.2.2.2.2.2 q hqG
  by_cases huq_eq : u = q
  · subst huq_eq
    have hsF : F.IsSink u := hq
    have hsG : G.IsSink u := mem_enteringRoots_iff.mp hqG
    exact ⟨fun hadj ↦ (hsG w hadj).elim, fun hadj ↦ (hsF w hadj).elim⟩
  · have hstep : ∃ y, F.Adj u y := by
      cases huq using Relation.ReflTransGen.head_induction_on with
      | refl => exact (huq_eq rfl).elim
      | @head c d hcd _ => exact ⟨d, hcd⟩
    obtain ⟨y, huy⟩ := hstep
    have hyq : y ∈ F.enteringTreeVerts q := by
      rcases (h.2.1.reflTransGen_iff_of_adj huy).mp huq with hqu | hyq
      · exact (hq y (hqu ▸ huy)).elim
      · exact hyq
    have hrest : (G.restrictVerts (F.enteringTreeVerts q)).Adj u y := by
      rw [heq]; exact ⟨huy, huq, hyq⟩
    have huyG : G.Adj u y := hrest.1
    exact ⟨fun huw ↦ (h.2.2.2.1.eq_of_adj_left huw huyG) ▸ huy,
      fun huw ↦ (h.2.1.eq_of_adj_left huw huy) ▸ huyG⟩

end Basic

section Finite
variable {V : Type*} [Fintype V]

theorem IsPseudoDescendant.card_roots_pred {D F G : Digraph V} {j : V}
    (h : IsPseudoDescendant D F G j) :
    G.enteringRootFinset.card + 1 = F.enteringRootFinset.card := by
  classical
  have hsub : G.enteringRootFinset ∪ {j} = F.enteringRootFinset := by
    ext x
    have hx : x ∈ G.enteringRoots ↔ x ∈ F.enteringRoots ∧ x ≠ j := by
      rw [h.2.2.2.2.2.1, Set.mem_sdiff, Set.mem_singleton_iff]
    simp only [Finset.mem_union, Finset.mem_singleton, mem_enteringRootFinset_iff,
      ← mem_enteringRoots_iff]
    constructor
    · rintro (hg | rfl)
      · exact (hx.mp hg).1
      · exact h.2.2.2.2.1
    · intro hf
      by_cases hxj : x = j
      · exact .inr hxj
      · exact .inl (hx.mpr ⟨hf, hxj⟩)
  have hnot : j ∉ G.enteringRootFinset := by
    intro hm
    have hmem : j ∈ G.enteringRoots := mem_enteringRootFinset_iff.mp hm
    rw [h.2.2.2.2.2.1] at hmem
    exact hmem.2 rfl
  rw [← hsub, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot),
    Finset.card_singleton]

theorem IsPseudoDescendant.mem_enteringForestsK {D F G : Digraph V} {j : V} {k : ℕ}
    (hF : F ∈ enteringForestsK D k) (h : IsPseudoDescendant D F G j) :
    G ∈ enteringForestsK D (k - 1) := by
  rw [mem_enteringForestsK_iff] at hF ⊢
  have hc := h.card_roots_pred
  exact ⟨h.2.2.1, h.2.2.2.1, by omega⟩

theorem IsPseudoDescendant.arcWeight_eq_add_sub {D F G : Digraph V} {j : V}
    (v : V → V → ℝ) (h : IsPseudoDescendant D F G j) :
    arcWeight v G =
      arcWeight v F - arcWeightOn v F (F.enteringTreeFinset j) +
        arcWeightOn v G (F.enteringTreeFinset j) := by
  classical
  let S := F.enteringTreeFinset j
  have hcompl : arcWeightOn v G (Finset.univ \ S) = arcWeightOn v F (Finset.univ \ S) := by
    refine arcWeightOn_congr fun u hu w ↦ ?_
    have hu_not : u ∉ F.enteringTreeVerts j := by
      simpa [S] using (Finset.mem_sdiff.mp hu).2
    exact h.adj_iff_of_notMem_enteringTreeVerts hu_not
  have hG := arcWeightOn_add_compl v G S
  have hF := arcWeightOn_add_compl v F S
  rw [hcompl] at hG
  linarith

theorem IsPseudoDescendant.disjoint_enteringRootFinset {D F G : Digraph V} {j : V}
    (h : IsPseudoDescendant D F G j) :
    Disjoint G.enteringRootFinset (F.enteringTreeFinset j) := by
  rw [Finset.disjoint_left]
  intro r hrG hrS
  have hrF : F.IsSink r := by
    have hr := mem_enteringRootFinset_iff.mp hrG
    have hr' : r ∈ G.enteringRoots := hr
    rw [h.2.2.2.2.2.1] at hr'
    exact hr'.1
  have hrj : r = j := h.2.1.eq_root_of_mem_enteringTreeVerts hrF h.2.2.2.2.1
    (self_mem_enteringTreeVerts F r)
    (mem_enteringTreeVerts_iff.mpr (mem_enteringTreeFinset_iff.mp hrS))
  have hmem : j ∈ G.enteringRoots := hrj ▸ mem_enteringRootFinset_iff.mp hrG
  rw [h.2.2.2.2.2.1] at hmem
  exact hmem.2 rfl

end Finite

end Descendants

section SubsetMinima
variable {V : Type*} [Fintype V]

/-- The set $\mathcal{T}^{\bullet q}_{\mathcal{S}}$ of entering trees of `D` on `S` rooted at `q`.
-/
noncomputable def enteringTreesOn (D : Digraph V) (S : Finset V) (q : V) :
    Finset (Digraph V) :=
  digraphFinset (fun T ↦ D.IsEnteringTreeOn (S : Set V) q T)

@[simp] theorem mem_enteringTreesOn_iff {D : Digraph V} {S : Finset V} {q : V} {T : Digraph V} :
    T ∈ enteringTreesOn D S q ↔ D.IsEnteringTreeOn (S : Set V) q T := by
  simp [enteringTreesOn]

/-- The union $\mathcal{T}^{\bullet}_{\mathcal{S}} = \bigcup_{q \in \mathcal{S}}
\mathcal{T}^{\bullet q}_{\mathcal{S}}$. -/
noncomputable def enteringTreesOnUnion (D : Digraph V) (S : Finset V) :
    Finset (Digraph V) :=
  digraphFinset (fun T ↦ ∃ q ∈ S, D.IsEnteringTreeOn (S : Set V) q T)

@[simp] theorem mem_enteringTreesOnUnion_iff {D : Digraph V} {S : Finset V} {T : Digraph V} :
    T ∈ enteringTreesOnUnion D S ↔ ∃ q ∈ S, D.IsEnteringTreeOn (S : Set V) q T := by
  simp [enteringTreesOnUnion]

theorem pairwiseDisjoint_enteringTreesOn (D : Digraph V) (S : Finset V) :
    (S : Set V).PairwiseDisjoint (enteringTreesOn D S) := by
  intro q₁ hq₁ q₂ hq₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro T hT₁ hT₂
  rw [mem_enteringTreesOn_iff] at hT₁ hT₂
  exact hne (hT₁.isSink.eq_of_reflTransGen (hT₂.reaches hq₁)).symm

theorem enteringTreesOnUnion_eq_biUnion [DecidableEq (Digraph V)] (D : Digraph V) (S : Finset V) :
    enteringTreesOnUnion D S = S.biUnion (enteringTreesOn D S) := by
  ext T
  simp [mem_enteringTreesOnUnion_iff, mem_enteringTreesOn_iff]

/-- Rooted subset tree minimum $\lambda^{\bullet q}_{\mathcal{S}} =
\min_{T \in \mathcal{T}^{\bullet q}_{\mathcal{S}}} \Upsilon^T$. -/
noncomputable def lambdaBulletAt (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    WithTop ℝ :=
  (enteringTreesOn D S q).inf (fun T ↦ (arcWeight v T : WithTop ℝ))

lemma lambdaBulletAt_def (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    lambdaBulletAt D v S q =
      (enteringTreesOn D S q).inf (fun T ↦ (arcWeight v T : WithTop ℝ)) := rfl

/-- Subset tree minimum $\lambda^\bullet_{\mathcal{S}} = \min_{q \in \mathcal{S}}
\lambda^{\bullet q}_{\mathcal{S}}$. -/
noncomputable def lambdaBullet (D : Digraph V) (v : V → V → ℝ) (S : Finset V) : WithTop ℝ :=
  S.inf (fun q ↦ lambdaBulletAt D v S q)

lemma lambdaBullet_def (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    lambdaBullet D v S = S.inf (fun q ↦ lambdaBulletAt D v S q) := rfl

/-- Unrooted subset tree minimum expressed as a single infimum over
$\mathcal{T}^\bullet_{\mathcal{S}}$:
$\lambda^\bullet_{\mathcal{S}} = \min_{T \in \mathcal{T}^\bullet_{\mathcal{S}}} \Upsilon^T$. -/
theorem lambdaBullet_eq_inf_union (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    lambdaBullet D v S = (enteringTreesOnUnion D S).inf (fun T ↦ (arcWeight v T : WithTop ℝ)) := by
  classical
  rw [lambdaBullet, enteringTreesOnUnion_eq_biUnion, Finset.inf_biUnion]
  rfl

/-- Minimal rooted subset trees $\tilde{\mathcal{T}}^{\bullet q}_{\mathcal{S}}$. -/
noncomputable def minEnteringTreesOnAt (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    Finset (Digraph V) :=
  digraphFinset (fun T ↦ T ∈ enteringTreesOn D S q ∧
    (arcWeight v T : WithTop ℝ) = lambdaBulletAt D v S q)

@[simp] theorem mem_minEnteringTreesOnAt_iff {D : Digraph V} {v : V → V → ℝ} {S : Finset V}
    {q : V} {T : Digraph V} :
    T ∈ minEnteringTreesOnAt D v S q ↔
      T ∈ enteringTreesOn D S q ∧ (arcWeight v T : WithTop ℝ) = lambdaBulletAt D v S q := by
  simp [minEnteringTreesOnAt]

/-- Minimal subset trees $\tilde{\mathcal{T}}^\bullet_{\mathcal{S}}$. -/
noncomputable def minEnteringTreesOn (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    Finset (Digraph V) :=
  digraphFinset (fun T ↦ T ∈ enteringTreesOnUnion D S ∧
    (arcWeight v T : WithTop ℝ) = lambdaBullet D v S)

@[simp] theorem mem_minEnteringTreesOn_iff {D : Digraph V} {v : V → V → ℝ} {S : Finset V}
    {T : Digraph V} :
    T ∈ minEnteringTreesOn D v S ↔
      T ∈ enteringTreesOnUnion D S ∧ (arcWeight v T : WithTop ℝ) = lambdaBullet D v S := by
  simp [minEnteringTreesOn]

/-- Spanning entering forests $\mathcal{F}^{\bullet q}_{\mathcal{S}}$ whose unique root inside
`S` is `q ∈ S`. -/
noncomputable def enteringForestsBulletAt (D : Digraph V) (S : Finset V) (q : V) :
    Finset (Digraph V) :=
  digraphFinset (fun F ↦ F ≤ D ∧ F.IsEnteringForest ∧ q ∈ S ∧ F.IsSink q ∧
    ∀ r ∈ S, F.IsSink r → r = q)

@[simp] theorem mem_enteringForestsBulletAt_iff {D : Digraph V} {S : Finset V} {q : V}
    {F : Digraph V} :
    F ∈ enteringForestsBulletAt D S q ↔
      F ≤ D ∧ F.IsEnteringForest ∧ q ∈ S ∧ F.IsSink q ∧ ∀ r ∈ S, F.IsSink r → r = q := by
  simp [enteringForestsBulletAt]

theorem mem_enteringForestsBulletAt_iff_inter_eq_singleton {D : Digraph V} {S : Finset V} {q : V}
    {F : Digraph V} :
    F ∈ enteringForestsBulletAt D S q ↔
      F ≤ D ∧ F.IsEnteringForest ∧ F.enteringRoots ∩ (S : Set V) = {q} := by
  rw [mem_enteringForestsBulletAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hqS, hqs, huniq⟩
    ext r
    simp only [Set.mem_inter_iff, mem_enteringRoots_iff, Finset.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun ⟨hrs, hrS⟩ ↦ huniq r hrS hrs, fun hr ↦ hr ▸ ⟨hqs, hqS⟩⟩
  · intro heq
    have hq : q ∈ F.enteringRoots ∩ (S : Set V) := heq ▸ Set.mem_singleton q
    refine ⟨hq.2, hq.1, fun r hrS hrs ↦ ?_⟩
    have hr : r ∈ F.enteringRoots ∩ (S : Set V) := ⟨hrs, hrS⟩
    rw [heq, Set.mem_singleton_iff] at hr
    exact hr

/-- Rooted forest minimum $\mu^{\bullet q}_{\mathcal{S}} =
\min_{F \in \mathcal{F}^{\bullet q}_{\mathcal{S}}} \Upsilon^F_{\mathcal{S}}$. -/
noncomputable def muBulletAt (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    WithTop ℝ :=
  (enteringForestsBulletAt D S q).inf (fun F ↦ (arcWeightOn v F S : WithTop ℝ))

lemma muBulletAt_def (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    muBulletAt D v S q =
      (enteringForestsBulletAt D S q).inf (fun F ↦ (arcWeightOn v F S : WithTop ℝ)) := rfl

/-- Forest minimum $\mu^\bullet_{\mathcal{S}} = \min_{q \in \mathcal{S}}
\mu^{\bullet q}_{\mathcal{S}}$. -/
noncomputable def muBullet (D : Digraph V) (v : V → V → ℝ) (S : Finset V) : WithTop ℝ :=
  S.inf (fun q ↦ muBulletAt D v S q)

lemma muBullet_def (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    muBullet D v S = S.inf (fun q ↦ muBulletAt D v S q) := rfl

/-- Spanning entering forests $\mathcal{F}^\circ_{\mathcal{S}}$ having no roots in `S` (arcs leave
every vertex of `S`). -/
noncomputable def enteringForestsCirc (D : Digraph V) (S : Finset V) : Finset (Digraph V) :=
  digraphFinset (fun F ↦ F ≤ D ∧ F.IsEnteringForest ∧ ∀ q ∈ S, ¬ F.IsSink q)

@[simp] theorem mem_enteringForestsCirc_iff {D : Digraph V} {S : Finset V} {F : Digraph V} :
    F ∈ enteringForestsCirc D S ↔ F ≤ D ∧ F.IsEnteringForest ∧ ∀ q ∈ S, ¬ F.IsSink q := by
  simp [enteringForestsCirc]

theorem mem_enteringForestsCirc_iff_disjoint {D : Digraph V} {S : Finset V} {F : Digraph V} :
    F ∈ enteringForestsCirc D S ↔
      F ≤ D ∧ F.IsEnteringForest ∧ Disjoint F.enteringRootFinset S := by
  rw [mem_enteringForestsCirc_iff, Finset.disjoint_left]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_enteringRootFinset_iff]
  exact ⟨fun h q hq1 hq2 ↦ h q hq2 hq1, fun h q hq2 hq1 ↦ h hq1 hq2⟩

/-- Root-free forest minimum $\mu^\circ_{\mathcal{S}} =
\min_{F \in \mathcal{F}^\circ_{\mathcal{S}}} \Upsilon^F_{\mathcal{S}}$. -/
noncomputable def muCirc (D : Digraph V) (v : V → V → ℝ) (S : Finset V) : WithTop ℝ :=
  (enteringForestsCirc D S).inf (fun F ↦ (arcWeightOn v F S : WithTop ℝ))

lemma muCirc_def (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    muCirc D v S = (enteringForestsCirc D S).inf (fun F ↦ (arcWeightOn v F S : WithTop ℝ)) := rfl

end SubsetMinima

section ExitingTrees

section DefsAndStruct
variable {V : Type*}

/-- `T` is an exiting tree of `D` on `S` via vertex `q`
($T \in \mathcal{T}^{\circ q}_{\mathcal{S}}$): there exists a root `r ∉ S` such that `T` is an
entering tree of `D` on `S ∪ {r}` rooted at `r` and `T|_S` is an entering tree of `D` on `S`
rooted at `q`. -/
def IsExitingTreeOn (D : Digraph V) (S : Finset V) (q : V) (T : Digraph V) : Prop :=
  ∃ r ∉ S, D.IsEnteringTreeOn (insert r (S : Set V)) r T ∧
    D.IsEnteringTreeOn (S : Set V) q (T.restrictVerts (S : Set V))

lemma isExitingTreeOn_def (D : Digraph V) (S : Finset V) (q : V) (T : Digraph V) :
    IsExitingTreeOn D S q T ↔
      ∃ r ∉ S, D.IsEnteringTreeOn (insert r (S : Set V)) r T ∧
        D.IsEnteringTreeOn (S : Set V) q (T.restrictVerts (S : Set V)) := Iff.rfl

/-- Explicit structural decomposition of $T \in \mathcal{T}^{\circ q}_{\mathcal{S}}$:
$q \in \mathcal{S}$, there is a unique root $r \notin \mathcal{S}$ with $(q, r) \in \mathcal{A}D$,
$T|_{\mathcal{S}} \in \mathcal{T}^{\bullet q}_{\mathcal{S}}$, and the arcs of $T$ are precisely
those of $T|_{\mathcal{S}}$ together with $(q, r)$. -/
theorem isExitingTreeOn_iff_exists_restrictVerts {D : Digraph V} {S : Finset V} {q : V}
    {T : Digraph V} :
    IsExitingTreeOn D S q T ↔
      q ∈ S ∧ ∃ r ∉ S, D.Adj q r ∧
        D.IsEnteringTreeOn (S : Set V) q (T.restrictVerts (S : Set V)) ∧
        ∀ u w : V,
          T.Adj u w ↔ (T.restrictVerts (S : Set V)).Adj u w ∨ (u = q ∧ w = r) := by
  constructor
  · rintro ⟨r, hrS, hTr, hTq⟩
    have hqS : q ∈ S := Finset.mem_coe.mp hTq.root_mem
    refine ⟨hqS, r, hrS, ?_, hTq, fun u w ↦ ?_⟩
    · have hqr : ReflTransGen T.Adj q r := hTr.reaches (Or.inr (Finset.mem_coe.mpr hqS))
      have hq_ne_r : q ≠ r := fun heq ↦ hrS (heq ▸ hqS)
      cases hqr using Relation.ReflTransGen.head_induction_on with
      | refl => exact (hq_ne_r rfl).elim
      | @head c d hcd hdr =>
        have hdS : d ∉ S := by
          intro hd
          have hTcd : (T.restrictVerts (S : Set V)).Adj q d := ⟨hcd, hqS, hd⟩
          exact hTq.isSink d hTcd
        have hdr_mem : d ∈ insert r (S : Set V) := (hTr.supportedOn hcd).2
        rcases Set.mem_insert_iff.mp hdr_mem with rfl | hd_in
        · exact hTr.le hcd
        · exact (hdS (Finset.mem_coe.mp hd_in)).elim
    · constructor
      · intro huw
        have hu_mem : u ∈ insert r (S : Set V) := (hTr.supportedOn huw).1
        have hw_mem : w ∈ insert r (S : Set V) := (hTr.supportedOn huw).2
        rcases Set.mem_insert_iff.mp hu_mem with rfl | huS
        · exact (hTr.isSink w huw).elim
        · by_cases hwS : w ∈ (S : Set V)
          · exact Or.inl ⟨huw, huS, hwS⟩
          · have hwr : w = r := (Set.mem_insert_iff.mp hw_mem).resolve_right hwS
            have huq : u = q := by
              by_contra hune
              have hre : ReflTransGen (T.restrictVerts (S : Set V)).Adj u q :=
                hTq.reaches huS
              cases hre using Relation.ReflTransGen.head_induction_on with
              | refl => exact hune rfl
              | @head _ z huz _ =>
                have hwz : w = z := hTr.isEnteringForest.eq_of_adj_left huw huz.1
                exact hwS (hwz ▸ huz.2.2)
            exact Or.inr ⟨huq, hwr⟩
      · rintro (huw | ⟨huq, hwr⟩)
        · exact huw.1
        · rw [huq, hwr]
          have hqr : ReflTransGen T.Adj q r := hTr.reaches (Or.inr (Finset.mem_coe.mpr hqS))
          have hq_ne_r : q ≠ r := fun heq ↦ hrS (heq ▸ hqS)
          cases hqr using Relation.ReflTransGen.head_induction_on with
          | refl => exact (hq_ne_r rfl).elim
          | @head _ d hqd _ =>
            have hdS : d ∉ S := fun hd ↦ hTq.isSink d ⟨hqd, hqS, hd⟩
            have hdr : d = r := (Set.mem_insert_iff.mp (hTr.supportedOn hqd).2).resolve_right
              (by simpa using hdS)
            exact hdr ▸ hqd
  · rintro ⟨hqS, r, hrS, hDqr, hTq, harcs⟩
    refine ⟨r, hrS, ?_, hTq⟩
    have hT_le : T ≤ D := fun u w huw ↦ by
      rcases (harcs u w).mp huw with hrest | ⟨rfl, rfl⟩
      · exact hTq.le hrest
      · exact hDqr
    have hT_supp : T.SupportedOn (insert r (S : Set V)) := fun u w huw ↦ by
      rcases (harcs u w).mp huw with hrest | ⟨rfl, rfl⟩
      · exact ⟨.inr (hTq.supportedOn hrest).1, .inr (hTq.supportedOn hrest).2⟩
      · exact ⟨.inr (Finset.mem_coe.mpr hqS), .inl rfl⟩
    have hT_sink : T.IsSink r := fun w hrw ↦ by
      rcases (harcs r w).mp hrw with hrest | ⟨hrq, _⟩
      · exact hrS (Finset.mem_coe.mp (hTq.supportedOn hrest).1)
      · exact hrS (hrq ▸ hqS)
    have hT_sub : ∀ u v₁ v₂ : V, T.Adj u v₁ → T.Adj u v₂ → v₁ = v₂ := by
      intro u v₁ v₂ h₁ h₂
      rcases (harcs u v₁).mp h₁ with h1 | ⟨h1q, h1r⟩ <;>
        rcases (harcs u v₂).mp h₂ with h2 | ⟨h2q, h2r⟩
      · exact hTq.isEnteringForest.eq_of_adj_left h1 h2
      · rw [h2q] at h1; exact (hTq.isSink v₁ h1).elim
      · rw [h1q] at h2; exact (hTq.isSink v₂ h2).elim
      · exact h1r.trans h2r.symm
    have hT_qr : T.Adj q r := (harcs q r).mpr (Or.inr ⟨rfl, rfl⟩)
    have hT_reach : ∀ x ∈ insert r (S : Set V), ReflTransGen T.Adj x r := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · exact .refl
      · have hlift : ∀ {a b : V}, ReflTransGen (T.restrictVerts (S : Set V)).Adj a b →
            ReflTransGen T.Adj a b := by
          intro a b hab
          induction hab with
          | refl => exact .refl
          | tail _ hcd ih => exact ih.tail ((harcs _ _).mpr (Or.inl hcd))
        exact (hlift (hTq.reaches hxS)).tail hT_qr
    have hT_acyc : T.IsAcyclic := by
      intro x hx
      obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
      have hstep : ∀ {a b : V}, T.Adj a b → ReflTransGen T.Adj b a → False := by
        intro a b hab hba
        have hlift_res : ∀ {u w : V}, ReflTransGen T.Adj u w → u ∈ (S : Set V) →
            w ∈ (S : Set V) →
            (∀ z, ReflTransGen T.Adj u z → ReflTransGen T.Adj z w → z ≠ r) →
            ReflTransGen (T.restrictVerts (S : Set V)).Adj u w := by
          intro u w huw huS hwS havoid
          induction huw with
          | refl => exact .refl
          | @tail c d huc hcd ih =>
            rcases (harcs c d).mp hcd with hrest | ⟨_, hdr⟩
            · have hcS : c ∈ (S : Set V) := (hTq.supportedOn hrest).1
              have havoid_c : ∀ z, ReflTransGen T.Adj u z → ReflTransGen T.Adj z c → z ≠ r :=
                fun z huz hzc ↦ havoid z huz (hzc.tail hcd)
              exact (ih hcS havoid_c).tail hrest
            · exact (havoid r (hdr ▸ huc.tail hcd) (hdr ▸ ReflTransGen.refl) rfl).elim
        have har : ∀ z, ReflTransGen T.Adj a z → ReflTransGen T.Adj z a → z ≠ r := by
          intro z _ hza hzr
          subst hzr
          cases hza using Relation.ReflTransGen.head_induction_on with
          | refl =>
            rcases Set.mem_insert_iff.mp (hT_supp hab).1 with hr_eq | haS
            · exact hT_sink b (hr_eq ▸ hab)
            · exact hrS (Finset.mem_coe.mp haS)
          | @head _ _ hrz _ => exact hT_sink _ hrz
        have haS : a ∈ (S : Set V) := by
          rcases Set.mem_insert_iff.mp (hT_supp hab).1 with ha_eq | haS
          · exact (hT_sink b (ha_eq ▸ hab)).elim
          · exact Finset.mem_coe.mp haS
        have hbS : b ∈ (S : Set V) := by
          rcases Set.mem_insert_iff.mp (hT_supp hab).2 with hb_eq | hbS
          · exact (har r (.single (hb_eq ▸ hab)) (hb_eq ▸ hba) rfl).elim
          · exact Finset.mem_coe.mp hbS
        have hres1 : ReflTransGen (T.restrictVerts (S : Set V)).Adj a b :=
          hlift_res (.single hab) haS hbS fun z haz hzb ↦ har z haz (hzb.trans hba)
        have hres2 : ReflTransGen (T.restrictVerts (S : Set V)).Adj b a :=
          hlift_res hba hbS haS fun z hbz hza ↦ har z (.head hab hbz) hza
        have ha_cyc : TransGen (T.restrictVerts (S : Set V)).Adj a a := by
          rcases Relation.ReflTransGen.cases_head hres1 with rfl | ⟨w, haw, hwa⟩
          · rcases (harcs a a).mp hab with hrest | ⟨_, har_eq⟩
            · exact (hTq.isEnteringForest.isLoopless.not_adj_self a hrest).elim
            · exact (hrS (har_eq ▸ haS)).elim
          · exact .head' haw (hwa.trans hres2)
        exact hTq.isEnteringForest.isAcyclic a ha_cyc
      exact hstep hxy hyx
    exact ⟨hT_le, hT_supp, isEnteringForest_iff.mpr ⟨hT_acyc, hT_sub⟩,
      Set.mem_insert r (S : Set V), hT_sink, hT_reach⟩

end DefsAndStruct

section Finite
variable {V : Type*} [Fintype V]

/-- For an exiting tree `T ∈ \mathcal{T}^{\circ q}_{\mathcal{S}}` with exiting arc `(q, r)`,
$\Upsilon^T = \Upsilon^{T|_{\mathcal{S}}} + v_{qr}$. -/
theorem arcWeight_of_isExitingTreeOn (v : V → V → ℝ) {D : Digraph V} {S : Finset V} {q r : V}
    {T : Digraph V} (hT : IsExitingTreeOn D S q T) (hqr : T.Adj q r) (hrS : r ∉ S) :
    arcWeight v T = arcWeight v (T.restrictVerts (S : Set V)) + v q r := by
  classical
  obtain ⟨hqS, r', _, _, hTq, harcs⟩ := isExitingTreeOn_iff_exists_restrictVerts.mp hT
  have hrr' : r = r' := by
    rcases (harcs q r).mp hqr with hrest | ⟨_, h2⟩
    · exact (hrS (Finset.mem_coe.mp (hTq.supportedOn hrest).2)).elim
    · exact h2
  subst hrr'
  have hT_supp : T.SupportedOn (insert r (S : Set V)) := fun u w huw ↦ by
    rcases (harcs u w).mp huw with hrest | ⟨rfl, rfl⟩
    · exact ⟨.inr (hTq.supportedOn hrest).1, .inr (hTq.supportedOn hrest).2⟩
    · exact ⟨.inr (Finset.mem_coe.mpr hqS), .inl rfl⟩
  have hcompl_T : arcWeightOn v T (Finset.univ \ insert r S) = 0 := by
    simp only [arcWeightOn_def]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hi_not : i ∉ insert r (S : Set V) := by
      simpa using (Finset.mem_sdiff.mp hi).2
    exact ite_eq_right (fun hij : T.Adj i j ↦ (hi_not (hT_supp hij).1).elim)
  have hT_split : arcWeight v T = arcWeightOn v T (insert r S) := by
    rw [← arcWeightOn_add_compl v T (insert r S), hcompl_T, add_zero]
  have hr_sink : T.IsSink r := fun w hw ↦ by
    rcases (harcs r w).mp hw with hrest | ⟨hrq, _⟩
    · exact hrS (Finset.mem_coe.mp (hTq.supportedOn hrest).1)
    · exact hrS (hrq ▸ hqS)
  have hr_zero : arcWeightOn v T {r} = 0 := by
    simp only [arcWeightOn_singleton]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hr_sink j]
  have hS_split : arcWeightOn v T (insert r S) = arcWeightOn v T S := by
    rw [← Finset.singleton_union, arcWeightOn_union v T (Finset.disjoint_singleton_left.mpr hrS),
      hr_zero, zero_add]
  rw [hT_split, hS_split, arcWeight_eq_arcWeightOn_of_supportedOn v hTq.supportedOn]
  have hq_sub : arcWeightOn v T S =
      arcWeightOn v T (S.erase q) + arcWeightOn v T {q} := by
    rw [← arcWeightOn_union v T (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase q S)),
      Finset.union_comm, Finset.singleton_union, Finset.insert_erase hqS]
  have hq_sub_res : arcWeightOn v (T.restrictVerts (S : Set V)) S =
      arcWeightOn v (T.restrictVerts (S : Set V)) (S.erase q) +
        arcWeightOn v (T.restrictVerts (S : Set V)) {q} := by
    rw [← arcWeightOn_union v _ (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase q S)),
      Finset.union_comm, Finset.singleton_union, Finset.insert_erase hqS]
  have h_erase : arcWeightOn v T (S.erase q) =
      arcWeightOn v (T.restrictVerts (S : Set V)) (S.erase q) := by
    refine arcWeightOn_congr fun i hi j ↦ ?_
    have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
    exact (harcs i j).trans (by simp [hiq])
  have hq_res_zero : arcWeightOn v (T.restrictVerts (S : Set V)) {q} = 0 := by
    simp only [arcWeightOn_singleton]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun hj ↦ (hTq.isSink j hj).elim)
  have hq_T : arcWeightOn v T {q} = v q r := by
    simp only [arcWeightOn_singleton]
    rw [Finset.sum_eq_single r]
    · simp [hqr]
    · intro j _ hjr
      have hnot : ¬ T.Adj q j := by
        intro hqj
        rcases (harcs q j).mp hqj with hrest | ⟨_, hjr'⟩
        · exact hTq.isSink j hrest
        · exact hjr hjr'
      simp [hnot]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  rw [hq_sub, hq_sub_res, h_erase, hq_res_zero, hq_T, add_zero]

/-- The finite set $\mathcal{T}^{\circ q}_{\mathcal{S}}$ of exiting trees on `S` via `q`. -/
noncomputable def exitingTreesOn (D : Digraph V) (S : Finset V) (q : V) :
    Finset (Digraph V) :=
  digraphFinset (fun T ↦ IsExitingTreeOn D S q T)

@[simp] theorem mem_exitingTreesOn_iff {D : Digraph V} {S : Finset V} {q : V} {T : Digraph V} :
    T ∈ exitingTreesOn D S q ↔ IsExitingTreeOn D S q T := by
  simp [exitingTreesOn]

/-- The union $\mathcal{T}^\circ_{\mathcal{S}} = \bigcup_{q \in \mathcal{S}}
\mathcal{T}^{\circ q}_{\mathcal{S}}$. -/
noncomputable def exitingTreesOnUnion (D : Digraph V) (S : Finset V) :
    Finset (Digraph V) :=
  digraphFinset (fun T ↦ ∃ q ∈ S, IsExitingTreeOn D S q T)

@[simp] theorem mem_exitingTreesOnUnion_iff {D : Digraph V} {S : Finset V} {T : Digraph V} :
    T ∈ exitingTreesOnUnion D S ↔ ∃ q ∈ S, IsExitingTreeOn D S q T := by
  simp [exitingTreesOnUnion]

theorem pairwiseDisjoint_exitingTreesOn (D : Digraph V) (S : Finset V) :
    (S : Set V).PairwiseDisjoint (exitingTreesOn D S) := by
  intro q₁ hq₁ q₂ hq₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro T hT₁ hT₂
  rw [mem_exitingTreesOn_iff] at hT₁ hT₂
  rcases hT₁ with ⟨_, _, _, hTq₁⟩
  rcases hT₂ with ⟨_, _, _, hTq₂⟩
  exact hne (hTq₁.isSink.eq_of_reflTransGen (hTq₂.reaches hq₁)).symm

theorem exitingTreesOnUnion_eq_biUnion [DecidableEq (Digraph V)] (D : Digraph V) (S : Finset V) :
    exitingTreesOnUnion D S = S.biUnion (exitingTreesOn D S) := by
  ext T
  simp [mem_exitingTreesOnUnion_iff, mem_exitingTreesOn_iff]

/-- Exiting tree minimum via `q`: $\lambda^{\circ q}_{\mathcal{S}} =
\min_{T \in \mathcal{T}^{\circ q}_{\mathcal{S}}} \Upsilon^T$. -/
noncomputable def lambdaCircAt (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    WithTop ℝ :=
  (exitingTreesOn D S q).inf (fun T ↦ (arcWeight v T : WithTop ℝ))

lemma lambdaCircAt_def (D : Digraph V) (v : V → V → ℝ) (S : Finset V) (q : V) :
    lambdaCircAt D v S q = (exitingTreesOn D S q).inf (fun T ↦ (arcWeight v T : WithTop ℝ)) := rfl

/-- Exiting tree minimum $\lambda^\circ_{\mathcal{S}} =
\min_{T \in \mathcal{T}^\circ_{\mathcal{S}}} \Upsilon^T$. -/
noncomputable def lambdaCirc (D : Digraph V) (v : V → V → ℝ) (S : Finset V) : WithTop ℝ :=
  (exitingTreesOnUnion D S).inf (fun T ↦ (arcWeight v T : WithTop ℝ))

lemma lambdaCirc_def (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    lambdaCirc D v S = (exitingTreesOnUnion D S).inf (fun T ↦ (arcWeight v T : WithTop ℝ)) := rfl

/-- Root-indexed infimum formula for the exiting tree minimum:
$\lambda^\circ_{\mathcal{S}} = \min_{q \in \mathcal{S}} \lambda^{\circ q}_{\mathcal{S}}$. -/
theorem lambdaCirc_eq_inf_lambdaCircAt (D : Digraph V) (v : V → V → ℝ) (S : Finset V) :
    lambdaCirc D v S = S.inf (fun q ↦ lambdaCircAt D v S q) := by
  classical
  rw [lambdaCirc, exitingTreesOnUnion_eq_biUnion, Finset.inf_biUnion]
  rfl

end Finite

end ExitingTrees

end Papers.arxiv_2504_14484
