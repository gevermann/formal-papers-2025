module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Order.LiminfLimsup

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminary Identities for Cherry Counting

Core definitions, single-edge-swap first Zagreb index identities, edge/cherry densities, and
constrained extremal graph families under standard Lean axioms for the refinement of the
Ahlswede--Katona theorem on counting copies of the 2-edge star $S_2$ (cherries) in graphs under
independent-set degree constraints (`arXiv:2510.19681`).

## Main declarations

* **Cherry graph and Zagreb--cherry identity**: `cherryGraph`,
  `copyCount_cherryGraph_eq_sum_choose_two`, `sum_degree_sq_eq_two_mul_copyCount_add_two_mul_edges`,
  `firstZagrebIndex_eq_two_mul_copyCount_add_two_mul_edges`,
  `copyCount_cherryGraph_le_iff_firstZagrebIndex_le`,
  `copyCount_cherryGraph_eq_iff_firstZagrebIndex_eq`.
* **Single-edge swap and Zagreb difference**: `edgeSwapGraph`, `card_edgeFinset_edgeSwapGraph`,
  `cast_degree_edgeSwapGraph`, `degree_edgeSwapGraph_of_ne`, `degree_edgeSwapGraph_pivot_of_ne`,
  `firstZagrebIndex_edgeSwapGraph_of_disjoint`, `firstZagrebIndex_edgeSwapGraph_of_not_disjoint`.
* **Edge/cherry densities, subset minimum degree, and extremal families**:
  `graphEdgeDensity`, `cherryDensity`, `mul_cherryDensity_eq_firstZagrebIndex_sub`, `minDegreeOn`,
  `graphFamilyEdges`, `constrainedGraphFamily`, `mem_constrainedGraphFamily_iff_degree`,
  `mem_constrainedGraphFamily_iff_card_ge`, `maxCherryCount`, `maxCherryDensity`,
  `exists_mem_constrainedGraphFamily_eq_maxCherryDensity`,
  `exists_mem_constrainedGraphFamily_eq_maxCherryCount`, `asymptoticCherryDensity`.
* **Equivalence invariance helpers**: `degree_comap_equiv`, `card_edgeFinset_comap_equiv`,
  `firstZagrebIndex_comap_equiv`.

## Source correspondence

Corresponds to Sections 1.1 and 2 (`Star_main_revision.tex`,
lines 129--219 and 370--400): `\label{Problem:this-note-counting-star}`, and
`\label{FACT:Z_{1}(G)-del-uv-add-xy}` (`arXiv:2510.19681`).

## Formalization Notes

None in the definitions and preliminary identities formalized in this module.
-/

public section

open Finset Filter

namespace Papers.arxiv_2510_19681

/-! ### 1. The 2-Edge Star (Cherry) and Zagreb--Cherry Identity -/

/-- The 2-edge star $S_2$ (cherry), realized as `SimpleGraph.starGraph 0` on `Fin 3`. -/
def cherryGraph : SimpleGraph (Fin 3) := SimpleGraph.starGraph 0

/-- Definitional unfolding of `cherryGraph`. -/
theorem cherryGraph_def : cherryGraph = SimpleGraph.starGraph 0 := by rfl

@[simp, grind =]
theorem cherryGraph_adj {x y : Fin 3} :
    cherryGraph.Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0) := by exact SimpleGraph.starGraph_adj

instance instDecidableRelCherryGraphAdj : DecidableRel cherryGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ cherryGraph_adj.symm

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ k 1

private lemma two_mul_choose_two_eq_mul_pred (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [choose_two_succ, mul_add, ih]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma two_mul_choose_two_add_self (d : ℕ) : 2 * d.choose 2 + d = d ^ 2 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [choose_two_succ, mul_add]
    linarith [ih, show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]

private lemma card_iso_cherryGraph : Nat.card (cherryGraph ≃g cherryGraph) = 2 := by
  let e : (cherryGraph ≃g cherryGraph) ≃
      {σ : Equiv.Perm (Fin 3) // ∀ a b : Fin 3, cherryGraph.Adj (σ a) (σ b) ↔
        cherryGraph.Adj a b} :=
    ⟨fun φ ↦ ⟨φ.toEquiv, fun _ _ ↦ φ.map_rel_iff⟩, fun φ ↦ ⟨φ.1, φ.2 _ _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma labelledCopyCount_cherryGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.labelledCopyCount cherryGraph = ∑ v : V, G.degree v * (G.degree v - 1) := by
  classical
  let T := Σ (v : V) (x : G.neighborFinset v), (G.neighborFinset v).erase x.1
  let e : SimpleGraph.Copy cherryGraph G ≃ T :=
    { toFun := fun f ↦
        ⟨f 0, ⟨f 1, (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj (by decide))⟩,
          ⟨f 2, Finset.mem_erase.mpr ⟨fun h ↦ absurd (f.injective h) (by decide),
            (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj (by decide))⟩⟩⟩
      invFun := fun ⟨v, ⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
        have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (Finset.mem_erase.mp hy).2
        have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
        { toHom := ⟨![v, x, y], by
            intro a b hab; fin_cases a <;> fin_cases b
            exacts [absurd hab (by decide), hvx, hvy, hvx.symm, absurd hab (by decide),
              absurd hab (by decide), hvy.symm, absurd hab (by decide),
              absurd hab (by decide)]⟩
          injective' := by
            intro a b hab; fin_cases a <;> fin_cases b
            exacts [rfl, absurd hab hvx.ne, absurd hab hvy.ne, absurd hab hvx.ne.symm, rfl,
              absurd hab hyx.symm, absurd hab hvy.ne.symm, absurd hab hyx, rfl] }
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [SimpleGraph.labelledCopyCount, Fintype.card_eq_nat_card, Nat.card_congr e,
    Nat.card_eq_fintype_card]
  simp only [T, Fintype.card_sigma, Fintype.card_coe]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcard : ∀ x : G.neighborFinset v, #((G.neighborFinset v).erase x.1) = G.degree v - 1 :=
    fun x ↦ by rw [Finset.card_erase_of_mem x.2, G.card_neighborFinset_eq_degree]
  simp [hcard, G.card_neighborFinset_eq_degree]

/-- The number of unlabelled copies of `cherryGraph` ($S_2$) in `G` equals
$\sum_{v \in V} \binom{d_G(v)}{2}$. -/
theorem copyCount_cherryGraph_eq_sum_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.copyCount cherryGraph = ∑ v : V, (G.degree v).choose 2 := by
  have horb := SimpleGraph.labelledCopyCount_eq_card_iso_mul_copyCount G cherryGraph
  rw [card_iso_cherryGraph, labelledCopyCount_cherryGraph_eq] at horb
  have hsum : ∑ v : V, G.degree v * (G.degree v - 1) = 2 * ∑ v : V, (G.degree v).choose 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ (two_mul_choose_two_eq_mul_pred (G.degree v)).symm
  omega

/-- Natural-number degree-square sum identity:
$\sum_{v \in V} d_G(v)^2 = 2 N(S_2, G) + 2 |E(G)|$. -/
theorem sum_degree_sq_eq_two_mul_copyCount_add_two_mul_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v ^ 2 = 2 * G.copyCount cherryGraph + 2 * #G.edgeFinset := by
  calc ∑ v : V, G.degree v ^ 2
      = ∑ v : V, (2 * (G.degree v).choose 2 + G.degree v) :=
        Finset.sum_congr rfl fun v _ ↦ (two_mul_choose_two_add_self (G.degree v)).symm
    _ = 2 * (∑ v : V, (G.degree v).choose 2) + ∑ v : V, G.degree v := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * G.copyCount cherryGraph + 2 * #G.edgeFinset := by
        rw [copyCount_cherryGraph_eq_sum_choose_two, G.sum_degrees_eq_twice_card_edges]

/-- Real-valued identity relating the first Zagreb index and the cherry copy count:
$Z_1(G) = 2 N(S_2, G) + 2 |E(G)|$. -/
theorem firstZagrebIndex_eq_two_mul_copyCount_add_two_mul_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex = 2 * (G.copyCount cherryGraph : ℝ) + 2 * (#G.edgeFinset : ℝ) := by
  rw [G.firstZagrebIndex_eq_sum_degree_sq]
  exact_mod_cast sum_degree_sq_eq_two_mul_copyCount_add_two_mul_edges G

/-- For two finite simple graphs with the same number of edges, comparing cherry counts is
equivalent to comparing first Zagreb indices. -/
theorem copyCount_cherryGraph_le_iff_firstZagrebIndex_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hm : #G.edgeFinset = #H.edgeFinset) :
    G.copyCount cherryGraph ≤ H.copyCount cherryGraph ↔
      G.firstZagrebIndex ≤ H.firstZagrebIndex := by
  rw [firstZagrebIndex_eq_two_mul_copyCount_add_two_mul_edges G,
    firstZagrebIndex_eq_two_mul_copyCount_add_two_mul_edges H, hm]
  constructor
  · intro h; linarith [show (G.copyCount cherryGraph : ℝ) ≤ H.copyCount cherryGraph from mod_cast h]
  · intro h; exact_mod_cast (by linarith : (G.copyCount cherryGraph : ℝ) ≤ H.copyCount cherryGraph)

/-- Equality counterpart of `copyCount_cherryGraph_le_iff_firstZagrebIndex_le`. -/
theorem copyCount_cherryGraph_eq_iff_firstZagrebIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hm : #G.edgeFinset = #H.edgeFinset) :
    G.copyCount cherryGraph = H.copyCount cherryGraph ↔
      G.firstZagrebIndex = H.firstZagrebIndex := by
  rw [le_antisymm_iff, copyCount_cherryGraph_le_iff_firstZagrebIndex_le hm,
    copyCount_cherryGraph_le_iff_firstZagrebIndex_le hm.symm, le_antisymm_iff]

/-! ### 2. Single-Edge Swap and First Zagreb Index Difference -/

/-- The graph $\hat{G} = (G \setminus \{uv\}) \cup \{xy\}$ obtained from `G` by deleting `{u, v}`
and adding `{x, y}`. -/
def edgeSwapGraph {V : Type*} (G : SimpleGraph V) (u v x y : V) : SimpleGraph V :=
  (G.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge x y

/-- Definitional unfolding of `edgeSwapGraph`. -/
theorem edgeSwapGraph_def {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    edgeSwapGraph G u v x y = (G.deleteEdges {s(u, v)}) ⊔ SimpleGraph.edge x y := by rfl

@[simp, grind =]
theorem edgeSwapGraph_adj {V : Type*} {G : SimpleGraph V} {u v x y a b : V} :
    (edgeSwapGraph G u v x y).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u, v)) ∨ (s(a, b) = s(x, y) ∧ a ≠ b) := by
  unfold edgeSwapGraph
  simp [SimpleGraph.edge]

instance instDecidableRelEdgeSwapGraphAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v x y : V) : DecidableRel (edgeSwapGraph G u v x y).Adj :=
  fun _ _ ↦ decidable_of_iff _ edgeSwapGraph_adj.symm

/-- Edge finset of `edgeSwapGraph G u v x y` when `uv ∈ E(G)` and `x ≠ y`. -/
theorem edgeFinset_edgeSwapGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v x y : V} (_huv : G.Adj u v) (hxy_ne : x ≠ y) :
    (edgeSwapGraph G u v x y).edgeFinset = insert s(x, y) (G.edgeFinset.erase s(u, v)) := by
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, edgeSwapGraph_adj,
    Finset.mem_insert, Finset.mem_erase]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hab, hne⟩ | ⟨heq, _⟩
    exacts [Or.inr ⟨hne, hab⟩, Or.inl heq]
  · rcases h with heq | ⟨hne, hab⟩
    · refine Or.inr ⟨heq, ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hxy_ne, hxy_ne.symm]
    · exact Or.inl ⟨hab, hne⟩

/-- Deleting an existing edge `uv` and adding a missing non-loop edge `xy` preserves
`#edgeFinset`. -/
theorem card_edgeFinset_edgeSwapGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x y : V}
    (huv : G.Adj u v) (hxy_ne : x ≠ y) (hxy : ¬ G.Adj x y) :
    #(edgeSwapGraph G u v x y).edgeFinset = #G.edgeFinset := by
  have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have hnotmem : s(x, y) ∉ G.edgeFinset.erase s(u, v) :=
    fun hm ↦ hxy (G.mem_edgeFinset.mp (Finset.mem_of_mem_erase hm))
  rw [edgeFinset_edgeSwapGraph G huv hxy_ne, Finset.card_insert_of_notMem hnotmem,
    Finset.card_erase_of_mem hmem, Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨_, hmem⟩)]

private lemma degree_sup_edge_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {a b : V} (hab_ne : a ≠ b) (hab : ¬ H.Adj a b)
    (w : V) :
    ((H ⊔ SimpleGraph.edge a b).degree w : ℝ) =
      (H.degree w : ℝ) + (if w = a then 1 else 0) + (if w = b then 1 else 0) := by
  rw [← (H ⊔ SimpleGraph.edge a b).card_neighborFinset_eq_degree,
    ← H.card_neighborFinset_eq_degree]
  by_cases hwa : w = a
  · subst hwa
    have hnb : (H ⊔ SimpleGraph.edge w b).neighborFinset w = insert b (H.neighborFinset w) := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, Finset.mem_insert]
      grind
    simp [hnb, Finset.card_insert_of_notMem (by simp [hab] : b ∉ H.neighborFinset w), hab_ne]
  · by_cases hwb : w = b
    · subst hwb
      have hnb : (H ⊔ SimpleGraph.edge a w).neighborFinset w = insert a (H.neighborFinset w) := by
        ext z; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, Finset.mem_insert]
        grind
      simp [hnb, Finset.card_insert_of_notMem (by simp [H.adj_comm, hab] : a ∉ H.neighborFinset w),
        hwa]
    · have hnb : (H ⊔ SimpleGraph.edge a b).neighborFinset w = H.neighborFinset w := by
        ext z; simp [SimpleGraph.edge_adj, hwa, hwb]
      simp [hnb, hwa, hwb]

/-- Exact real-valued vertex degree formula in `edgeSwapGraph G u v x y` when `uv ∈ E(G)` and
`xy ∉ E(G)` (`x ≠ y`). -/
theorem cast_degree_edgeSwapGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x y : V}
    (huv : G.Adj u v) (hxy_ne : x ≠ y) (hxy : ¬ G.Adj x y) (w : V) :
    ((edgeSwapGraph G u v x y).degree w : ℝ) =
      (G.degree w : ℝ) + (if w = x then 1 else 0) + (if w = y then 1 else 0) -
        (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  let H := G.deleteEdges {s(u, v)}
  have hHG : H ⊔ SimpleGraph.edge u v = G := by
    ext a b
    simp only [H, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      SimpleGraph.adj_edge, eq_comm (a := s(u, v))]
    refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
    · rcases h with ⟨hab, _⟩ | ⟨heq, _⟩
      exacts [hab, G.mem_edgeSet.mp (heq ▸ G.mem_edgeSet.mpr huv)]
    · by_cases heq : s(a, b) = s(u, v)
      exacts [Or.inr ⟨heq, hab.ne⟩, Or.inl ⟨hab, heq⟩]
  have h1 := degree_sup_edge_of_not_adj H huv.ne (by simp [H]) w
  have h2 := degree_sup_edge_of_not_adj H hxy_ne (fun h ↦ hxy h.1) w
  have hdegG : ((H ⊔ SimpleGraph.edge u v).degree w : ℝ) = G.degree w := by
    congr 1; rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet, hHG]
  have hdegS : ((H ⊔ SimpleGraph.edge x y).degree w : ℝ) =
      (edgeSwapGraph G u v x y).degree w := by
    congr 1
    rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet, edgeSwapGraph_def]
  linarith

/-- A vertex outside `{u, v, x, y}` has the same degree in `edgeSwapGraph G u v x y` as in `G`. -/
theorem degree_edgeSwapGraph_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x y w : V}
    (huv : G.Adj u v) (hxy_ne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hwu : w ≠ u) (hwv : w ≠ v) (hwx : w ≠ x) (hwy : w ≠ y) :
    (edgeSwapGraph G u v x y).degree w = G.degree w := by
  have h := cast_degree_edgeSwapGraph G huv hxy_ne hxy w
  simp only [hwu, hwv, hwx, hwy, ↓reduceIte, add_zero, sub_zero] at h
  exact_mod_cast h

/-- Under a pivot edge-swap `(G \ {uv}) ∪ {uy}` (`uv ∈ E(G)`, `u ≠ y`, `uy ∉ E(G)`), every vertex
`w ∉ {v, y}` (including `u`) retains its degree. -/
theorem degree_edgeSwapGraph_pivot_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v y w : V}
    (huv : G.Adj u v) (huy_ne : u ≠ y) (huy : ¬ G.Adj u y) (hwv : w ≠ v) (hwy : w ≠ y) :
    (edgeSwapGraph G u v u y).degree w = G.degree w := by
  have h := cast_degree_edgeSwapGraph G huv huy_ne huy w
  simp only [hwv, hwy, ↓reduceIte] at h
  have hR : ((edgeSwapGraph G u v u y).degree w : ℝ) = G.degree w := by
    by_cases hwu : w = u <;> simp only [hwu, ↓reduceIte] at h <;> linarith
  exact_mod_cast hR

private lemma sum_indicator_mul_indicator {V : Type*} [Fintype V] [DecidableEq V] (a b : V) :
    (∑ w : V, (if w = a then (1 : ℝ) else 0) * (if w = b then (1 : ℝ) else 0)) =
      if a = b then 1 else 0 := by
  have hcongr : ∀ w : V, (if w = a then (1 : ℝ) else 0) * (if w = b then (1 : ℝ) else 0) =
      if w = a then (if a = b then 1 else 0) else 0 := fun w ↦ by split_ifs <;> simp_all
  simp [hcongr]

private lemma firstZagrebIndex_edgeSwapGraph_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x y : V}
    (huv : G.Adj u v) (hxy_ne : x ≠ y) (hxy : ¬ G.Adj x y) :
    (edgeSwapGraph G u v x y).firstZagrebIndex - G.firstZagrebIndex =
      2 * ((G.degree x : ℝ) + G.degree y - G.degree u - G.degree v) +
        (4 - 2 * ((if x = u then 1 else 0) + (if x = v then 1 else 0) +
          (if y = u then 1 else 0) + (if y = v then 1 else 0))) := by
  rw [(edgeSwapGraph G u v x y).firstZagrebIndex_eq_sum_degree_sq,
    G.firstZagrebIndex_eq_sum_degree_sq, ← Finset.sum_sub_distrib]
  let ix (w : V) : ℝ := if w = x then 1 else 0
  let iy (w : V) : ℝ := if w = y then 1 else 0
  let iu (w : V) : ℝ := if w = u then 1 else 0
  let iv (w : V) : ℝ := if w = v then 1 else 0
  have hterm : ∀ w : V, ((edgeSwapGraph G u v x y).degree w : ℝ) ^ 2 - (G.degree w : ℝ) ^ 2 =
      2 * ((G.degree w : ℝ) * ix w + (G.degree w : ℝ) * iy w -
        (G.degree w : ℝ) * iu w - (G.degree w : ℝ) * iv w) +
        (ix w * ix w + iy w * iy w + iu w * iu w + iv w * iv w +
          2 * (ix w * iy w) + 2 * (iu w * iv w) -
          2 * (ix w * iu w + ix w * iv w + iy w * iu w + iy w * iv w)) := fun w ↦ by
    rw [cast_degree_edgeSwapGraph G huv hxy_ne hxy w]; dsimp only [ix, iy, iu, iv]; ring
  simp_rw [hterm]
  have hdeg : ∀ a : V, ∑ w : V, (G.degree w : ℝ) * (if w = a then 1 else 0) = G.degree a :=
    fun a ↦ by simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ix, iy, iu, iv,
    hdeg, sum_indicator_mul_indicator, ↓reduceIte, hxy_ne, huv.ne]
  ring

/-- First Zagreb index difference under deleting edge `uv` and adding edge `xy` when
`{u, v} ∩ {x, y} = ∅`:
$Z_1(\hat{G}) - Z_1(G) = 2(d_G(x) + d_G(y) - d_G(u) - d_G(v)) + 4$. -/
theorem firstZagrebIndex_edgeSwapGraph_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x y : V}
    (huv : G.Adj u v) (hxy_ne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hdisj : Disjoint ({u, v} : Set V) {x, y}) :
    (edgeSwapGraph G u v x y).firstZagrebIndex - G.firstZagrebIndex =
      2 * ((G.degree x : ℝ) + G.degree y - G.degree u - G.degree v) + 4 := by
  rw [Set.disjoint_iff_forall_ne] at hdisj
  have hxu : x ≠ u := (hdisj (by simp) (by simp)).symm
  have hxv : x ≠ v := (hdisj (by simp) (by simp)).symm
  have hyu : y ≠ u := (hdisj (by simp) (by simp)).symm
  have hyv : y ≠ v := (hdisj (by simp) (by simp)).symm
  rw [firstZagrebIndex_edgeSwapGraph_aux G huv hxy_ne hxy]
  simp only [hxu, hxv, hyu, hyv, ↓reduceIte]; ring

/-- First Zagreb index difference under deleting edge `uv` and adding edge `xy` when
`{u, v} ∩ {x, y} ≠ ∅`:
$Z_1(\hat{G}) - Z_1(G) = 2(d_G(x) + d_G(y) - d_G(u) - d_G(v)) + 2$. -/
theorem firstZagrebIndex_edgeSwapGraph_of_not_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x y : V}
    (huv : G.Adj u v) (hxy_ne : x ≠ y) (hxy : ¬ G.Adj x y)
    (hinter : ({u, v} : Set V) ∩ {x, y} ≠ ∅) :
    (edgeSwapGraph G u v x y).firstZagrebIndex - G.firstZagrebIndex =
      2 * ((G.degree x : ℝ) + G.degree y - G.degree u - G.degree v) + 2 := by
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hinter
  have hs_ne : s(x, y) ≠ s(u, v) := fun h ↦ hxy (G.mem_edgeSet.mp (h ▸ G.mem_edgeSet.mpr huv))
  have hone : (if x = u then (1 : ℝ) else 0) + (if x = v then 1 else 0) +
      (if y = u then 1 else 0) + (if y = v then 1 else 0) = 1 := by
    rcases hz with ⟨rfl | rfl, rfl | rfl⟩
    · simp [huv.ne, hxy_ne.symm, show y ≠ v from fun h ↦ hs_ne (by subst h; rfl)]
    · simp [hxy_ne, show x ≠ v from fun h ↦ hs_ne (by subst h; exact Sym2.eq_swap), huv.ne]
    · simp [huv.ne.symm, show y ≠ u from fun h ↦ hs_ne (by subst h; exact Sym2.eq_swap),
        hxy_ne.symm]
    · simp [show x ≠ u from fun h ↦ hs_ne (by subst h; rfl), hxy_ne, huv.ne.symm]
  rw [firstZagrebIndex_edgeSwapGraph_aux G huv hxy_ne hxy, hone]; ring

/-! ### 3. Densities, Subset Minimum Degree, and Constrained Extremal Families -/

/-- The edge density $\rho(G) = |E(G)| / \binom{|V|}{2}$ of a finite simple graph `G`. -/
noncomputable def graphEdgeDensity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ)

/-- Definitional unfolding of `graphEdgeDensity`. -/
theorem graphEdgeDensity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeDensity G = (G.edgeSet.ncard : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by rfl

/-- Expression of `graphEdgeDensity` in terms of `#G.edgeFinset`. -/
theorem graphEdgeDensity_eq_card_edgeFinset_div {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    graphEdgeDensity G = (#G.edgeFinset : ℝ) / ((Fintype.card V).choose 2 : ℝ) := by
  rw [graphEdgeDensity_def, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

/-- Edge density is nonnegative. -/
theorem graphEdgeDensity_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ graphEdgeDensity G := by unfold graphEdgeDensity; positivity

/-- Edge density is at most `1`. -/
theorem graphEdgeDensity_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdgeDensity G ≤ 1 := by
  classical
  rw [graphEdgeDensity_eq_card_edgeFinset_div]
  by_cases h0 : (Fintype.card V).choose 2 = 0
  · simp [h0]
  · exact div_le_one_of_le₀ (mod_cast G.card_edgeFinset_le_card_choose_two) (by positivity)

/-- The cherry ($S_2$) density $\rho(S_2, G) = N(S_2, G) / \bigl(3 \binom{|V|}{3}\bigr)$. -/
noncomputable def cherryDensity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.copyCount cherryGraph : ℝ) / (3 * ((Fintype.card V).choose 3 : ℝ))

/-- Definitional unfolding of `cherryDensity`. -/
theorem cherryDensity_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cherryDensity G =
      (G.copyCount cherryGraph : ℝ) / (3 * ((Fintype.card V).choose 3 : ℝ)) := by rfl

/-- Cherry density is nonnegative. -/
theorem cherryDensity_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ cherryDensity G := by unfold cherryDensity; positivity

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have h3 : (3 : ℕ).factorial = 6 := by decide
  have hdesc : n.descFactorial 3 = n * (n - 1) * (n - 2) := by simp [Nat.descFactorial_succ]; ring
  rw [h3, hdesc] at h; omega

/-- Cherry density is at most `1`. -/
theorem cherryDensity_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    cherryDensity G ≤ 1 := by
  classical
  rw [cherryDensity_def]
  by_cases h3 : (Fintype.card V).choose 3 = 0
  · simp [h3]
  · refine div_le_one_of_le₀ ?_ (by positivity)
    have hn3 : 3 ≤ Fintype.card V := by
      by_contra hlt; exact h3 (Nat.choose_eq_zero_of_lt (by omega))
    have hdeg : ∀ v : V, (G.degree v).choose 2 ≤ (Fintype.card V - 1).choose 2 := fun v ↦
      Nat.choose_le_choose 2 (by have := G.degree_lt_card_verts v; omega)
    have hsum : ∑ v : V, (G.degree v).choose 2 ≤
        Fintype.card V * (Fintype.card V - 1).choose 2 :=
      (Finset.sum_le_sum fun v _ ↦ hdeg v).trans_eq (by simp)
    have h2 := two_mul_choose_two_eq_mul_pred (Fintype.card V - 1)
    rw [show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] at h2
    have hmul : 2 * (Fintype.card V * (Fintype.card V - 1).choose 2) =
        6 * (Fintype.card V).choose 3 := by
      calc 2 * (Fintype.card V * (Fintype.card V - 1).choose 2)
          = Fintype.card V * (2 * (Fintype.card V - 1).choose 2) := by ring
        _ = Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by rw [h2]; ring
        _ = 6 * (Fintype.card V).choose 3 := (six_mul_choose_three _).symm
    rw [copyCount_cherryGraph_eq_sum_choose_two]
    exact_mod_cast (by omega : ∑ v : V, (G.degree v).choose 2 ≤ 3 * (Fintype.card V).choose 3)

/-- Exact algebraic bridge between `cherryDensity` and `firstZagrebIndex` for `3 ≤ Fintype.card V`:
$n(n - 1)(n - 2)\,\rho(S_2, G) = Z_1(G) - 2|E(G)|$. -/
theorem mul_cherryDensity_eq_firstZagrebIndex_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) * (Fintype.card V - 1) * (Fintype.card V - 2)) * cherryDensity G =
      G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ) := by
  have h6R : (6 : ℝ) * ((Fintype.card V).choose 3 : ℝ) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1) * (Fintype.card V - 2) := by
    have hcast : ((6 * (Fintype.card V).choose 3 : ℕ) : ℝ) =
        ((Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast (six_mul_choose_three (Fintype.card V))
    simpa [Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_sub (by omega : 2 ≤ Fintype.card V)] using hcast
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [← h6R, cherryDensity_def, firstZagrebIndex_eq_two_mul_copyCount_add_two_mul_edges]
  field_simp [hpos.ne']; ring

/-- The minimum vertex degree $\delta_G(S) = \min\{d_G(v) : v \in S\}$ on `S ⊆ V(G)`
(`⊤` on `∅`). -/
noncomputable def minDegreeOn {V : Type*} (G : SimpleGraph V) (S : Finset V) : WithTop ℕ :=
  S.inf fun v ↦ ((G.neighborSet v).ncard : WithTop ℕ)

/-- Definitional unfolding of `minDegreeOn`. -/
theorem minDegreeOn_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    minDegreeOn G S = S.inf fun v ↦ ((G.neighborSet v).ncard : WithTop ℕ) := by rfl

@[simp, grind =]
theorem le_minDegreeOn_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {k : ℕ} :
    (k : WithTop ℕ) ≤ minDegreeOn G S ↔ ∀ v ∈ S, k ≤ G.degree v := by unfold minDegreeOn; simp

@[simp, grind =]
theorem minDegreeOn_empty {V : Type*} (G : SimpleGraph V) : minDegreeOn G ∅ = ⊤ := by
  unfold minDegreeOn; simp

/-- The family $\mathcal{G}(n, m)$ of simple graphs on `Fin n` with `m` edges. -/
def graphFamilyEdges (n m : ℕ) : Set (SimpleGraph (Fin n)) := {G | G.edgeSet.ncard = m}

/-- Definitional unfolding of `graphFamilyEdges`. -/
theorem graphFamilyEdges_def (n m : ℕ) : graphFamilyEdges n m = {G | G.edgeSet.ncard = m} := by rfl

@[simp, grind =]
theorem mem_graphFamilyEdges_iff {n m : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ graphFamilyEdges n m ↔ G.edgeSet.ncard = m := by rfl

/-- Characterization of `G ∈ graphFamilyEdges n m` via `#G.edgeFinset = m`. -/
theorem mem_graphFamilyEdges_iff_card_edgeFinset {n m : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] : G ∈ graphFamilyEdges n m ↔ #G.edgeFinset = m := by
  rw [mem_graphFamilyEdges_iff, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

/-- The constrained graph family $\mathcal{G}(n, m, \ell, k)$ of graphs on `Fin n` with `m` edges
containing an independent set `I` of size `l` with $\delta_G(I) \ge k$. -/
def constrainedGraphFamily (n m l k : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G ∈ graphFamilyEdges n m |
    ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ #I = l ∧
      (k : WithTop ℕ) ≤ minDegreeOn G I}

/-- Definitional unfolding of `constrainedGraphFamily`. -/
theorem constrainedGraphFamily_def (n m l k : ℕ) :
    constrainedGraphFamily n m l k =
      {G ∈ graphFamilyEdges n m |
        ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ #I = l ∧
          (k : WithTop ℕ) ≤ minDegreeOn G I} := by rfl

@[simp, grind =]
theorem mem_constrainedGraphFamily_iff {n m l k : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ constrainedGraphFamily n m l k ↔
      G ∈ graphFamilyEdges n m ∧
        ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ #I = l ∧
          (k : WithTop ℕ) ≤ minDegreeOn G I := by rfl

/-- Characterization of `constrainedGraphFamily` using `#G.edgeFinset` and vertex degrees. -/
theorem mem_constrainedGraphFamily_iff_degree {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] :
    G ∈ constrainedGraphFamily n m l k ↔
      #G.edgeFinset = m ∧
        ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ #I = l ∧
          ∀ v ∈ I, k ≤ G.degree v := by
  rw [mem_constrainedGraphFamily_iff, mem_graphFamilyEdges_iff_card_edgeFinset]
  simp only [le_minDegreeOn_iff]

/-- Requiring `#I = l` is equivalent to requiring `l ≤ #I` in `constrainedGraphFamily`. -/
theorem mem_constrainedGraphFamily_iff_card_ge {n m l k : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ constrainedGraphFamily n m l k ↔
      G ∈ graphFamilyEdges n m ∧
        ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ l ≤ #I ∧
          (k : WithTop ℕ) ≤ minDegreeOn G I := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨I, hI, hcard, hdeg⟩ ↦ ⟨I, hI, hcard.ge, hdeg⟩, ?_⟩
  rintro ⟨I, hI, hle, hdeg⟩
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨J, hI.mono (Finset.coe_subset.mpr hJI), hJcard, hdeg.trans (Finset.inf_mono hJI)⟩

/-- Maximum cherry count $\max\{N(S_2, G) : G \in \mathcal{G}(n, m, \ell, k)\}$ (`0` if empty). -/
noncomputable def maxCherryCount (n m l k : ℕ) : ℕ :=
  sSup ((fun G ↦ G.copyCount cherryGraph) '' constrainedGraphFamily n m l k)

/-- Definitional unfolding of `maxCherryCount`. -/
theorem maxCherryCount_def (n m l k : ℕ) :
    maxCherryCount n m l k =
      sSup ((fun G ↦ G.copyCount cherryGraph) '' constrainedGraphFamily n m l k) := by rfl

/-- Maximum cherry density $\max\{\rho(S_2, G) : G \in \mathcal{G}(n, m, \ell, k)\}$
(`0` if empty). -/
noncomputable def maxCherryDensity (n m l k : ℕ) : ℝ :=
  sSup (cherryDensity '' constrainedGraphFamily n m l k)

/-- Definitional unfolding of `maxCherryDensity`. -/
theorem maxCherryDensity_def (n m l k : ℕ) :
    maxCherryDensity n m l k = sSup (cherryDensity '' constrainedGraphFamily n m l k) := by rfl

/-- Every graph in `constrainedGraphFamily n m l k` has cherry count `≤ maxCherryCount n m l k`. -/
theorem copyCount_le_maxCherryCount {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ constrainedGraphFamily n m l k) :
    G.copyCount cherryGraph ≤ maxCherryCount n m l k :=
  le_csSup ((Set.toFinite _).image _).bddAbove (Set.mem_image_of_mem _ hG)

/-- Every graph in `constrainedGraphFamily n m l k` has cherry density `≤ maxCherryDensity`. -/
theorem cherryDensity_le_maxCherryDensity {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ constrainedGraphFamily n m l k) :
    cherryDensity G ≤ maxCherryDensity n m l k :=
  le_csSup ((Set.toFinite _).image _).bddAbove (Set.mem_image_of_mem _ hG)

/-- Attainment of `maxCherryDensity` when `constrainedGraphFamily n m l k` is nonempty. -/
theorem exists_mem_constrainedGraphFamily_eq_maxCherryDensity {n m l k : ℕ}
    (hne : (constrainedGraphFamily n m l k).Nonempty) :
    ∃ G ∈ constrainedGraphFamily n m l k, cherryDensity G = maxCherryDensity n m l k :=
  (Set.mem_image _ _ _).mp <| (hne.image cherryDensity).csSup_mem ((Set.toFinite _).image _)

/-- Attainment of `maxCherryCount` when `constrainedGraphFamily n m l k` is nonempty. -/
theorem exists_mem_constrainedGraphFamily_eq_maxCherryCount {n m l k : ℕ}
    (hne : (constrainedGraphFamily n m l k).Nonempty) :
    ∃ G ∈ constrainedGraphFamily n m l k, G.copyCount cherryGraph = maxCherryCount n m l k :=
  (Set.mem_image _ _ _).mp <| (hne.image _).csSup_mem ((Set.toFinite _).image _)

/-- Upper bound criterion for `maxCherryDensity n m l k`. -/
theorem maxCherryDensity_le_of_forall {n m l k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ G ∈ constrainedGraphFamily n m l k, cherryDensity G ≤ B) :
    maxCherryDensity n m l k ≤ B := by
  by_cases hne : (constrainedGraphFamily n m l k).Nonempty
  · obtain ⟨G, hG, hEq⟩ := exists_mem_constrainedGraphFamily_eq_maxCherryDensity hne
    exact hEq ▸ h G hG
  · rw [maxCherryDensity_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty,
      Real.sSup_empty]
    exact hB

/-- `maxCherryDensity` is nonnegative. -/
theorem maxCherryDensity_nonneg (n m l k : ℕ) : 0 ≤ maxCherryDensity n m l k := by
  by_cases hne : (constrainedGraphFamily n m l k).Nonempty
  · obtain ⟨G, _, hG⟩ := exists_mem_constrainedGraphFamily_eq_maxCherryDensity hne
    exact hG ▸ cherryDensity_nonneg G
  · rw [maxCherryDensity_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty,
      Real.sSup_empty]

/-- `maxCherryDensity` is at most `1`. -/
theorem maxCherryDensity_le_one (n m l k : ℕ) : maxCherryDensity n m l k ≤ 1 :=
  maxCherryDensity_le_of_forall zero_le_one fun G _ ↦ cherryDensity_le_one G

/-- The asymptotic extremal cherry density
$I(S_2, \rho, \alpha, \beta) = \limsup_{n \to \infty} \max\{\rho(S_2, G) :
G \in \mathcal{G}(n, \lfloor \rho \binom{n}{2} \rfloor, \lfloor \alpha n \rfloor,
\lfloor \beta n \rfloor)\}$. -/
noncomputable def asymptoticCherryDensity (ρ α β : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊)
    Filter.atTop

/-- Definitional unfolding of `asymptoticCherryDensity`. -/
theorem asymptoticCherryDensity_def (ρ α β : ℝ) :
    asymptoticCherryDensity ρ α β =
      Filter.limsup
        (fun n : ℕ ↦ maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊)
        Filter.atTop := by rfl

/-- Eventual upper bounds on `maxCherryDensity` pass to `asymptoticCherryDensity`. -/
theorem asymptoticCherryDensity_le_of_eventually {ρ α β B : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop,
      maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ ≤ B) :
    asymptoticCherryDensity ρ α β ≤ B :=
  Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun n ↦ maxCherryDensity_nonneg n _ _ _))
    h

/-- Frequent lower bounds on `maxCherryDensity` pass to `asymptoticCherryDensity`. -/
theorem le_asymptoticCherryDensity_of_frequently {ρ α β B : ℝ}
    (h : ∃ᶠ n : ℕ in Filter.atTop,
      B ≤ maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊) :
    B ≤ asymptoticCherryDensity ρ α β :=
  Filter.le_limsup_of_frequently_le h
    (Filter.isBoundedUnder_of ⟨1, fun n ↦ maxCherryDensity_le_one n _ _ _⟩)

/-- `asymptoticCherryDensity` is nonnegative. -/
theorem asymptoticCherryDensity_nonneg (ρ α β : ℝ) : 0 ≤ asymptoticCherryDensity ρ α β :=
  le_asymptoticCherryDensity_of_frequently
    (Filter.Frequently.of_forall fun n ↦ maxCherryDensity_nonneg n _ _ _)

/-- `asymptoticCherryDensity` is at most `1`. -/
theorem asymptoticCherryDensity_le_one (ρ α β : ℝ) : asymptoticCherryDensity ρ α β ≤ 1 :=
  asymptoticCherryDensity_le_of_eventually
    (Filter.Eventually.of_forall fun n ↦ maxCherryDensity_le_one n _ _ _)

/-- Pulling back a finite simple graph along an equivalence `σ : V ≃ W` maps `degree x` to
`G.degree (σ x)`. -/
theorem degree_comap_equiv {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (σ : V ≃ W) [DecidableRel (G.comap σ).Adj] (x : V) :
    (G.comap σ).degree x = G.degree (σ x) := by
  rw [← (G.comap σ).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have heq : (G.comap σ).neighborFinset x =
      (G.neighborFinset (σ x)).map σ.symm.toEmbedding := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Finset.mem_map,
      Equiv.toEmbedding_apply]
    exact ⟨fun h ↦ ⟨σ y, h, σ.symm_apply_apply y⟩,
      fun ⟨z, hz, hzy⟩ ↦ by subst hzy; simpa using hz⟩
  rw [heq, Finset.card_map]

/-- Pulling back a graph along an equivalence `σ : V ≃ W` preserves `#edgeFinset`. -/
theorem card_edgeFinset_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (σ : V ≃ W) [DecidableRel (G.comap σ).Adj] :
    #(G.comap σ).edgeFinset = #G.edgeFinset := by
  have hsum : ∑ v : V, (G.comap σ).degree v = ∑ w : W, G.degree w := by
    simp_rw [degree_comap_equiv G σ]; exact Equiv.sum_comp σ fun w ↦ G.degree w
  have h1 := (G.comap σ).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges; omega

/-- Pulling back a finite simple graph along an equivalence `σ : V ≃ W` preserves
`firstZagrebIndex`. -/
theorem firstZagrebIndex_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (σ : V ≃ W) [DecidableRel (G.comap σ).Adj] :
    (G.comap σ).firstZagrebIndex = G.firstZagrebIndex := by
  rw [(G.comap σ).firstZagrebIndex_eq_sum_degree_sq, G.firstZagrebIndex_eq_sum_degree_sq]
  simp_rw [degree_comap_equiv G σ]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

end Papers.arxiv_2510_19681
