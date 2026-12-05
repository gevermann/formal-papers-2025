module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O.
   Andriantiana, "On the average size of $1$-nearly independent vertex sets in graphs",
   arXiv:2510.23670, https://arxiv.org/abs/2510.23670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2510_23670.SpecialGraphs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Further Bounds on $\sigma_0$ and $\sigma_1 / \sigma_0$

This module formalizes Section 5 of Dossou-Olory and Andriantiana, *On the average size of
$1$-nearly independent vertex sets in graphs* (`arXiv:2510.23670`), establishing lower and upper
bounds for $\sigma_0(G - (N[v] \cup N[u])) / \sigma_0(G)$ along an edge $uv \in E(G)$, additivity
of $\sigma_1 / \sigma_0$ under disjoint union, exact values on small paths and cycles, and the
sharp lower bound $\sigma_1(G) / \sigma_0(G) \ge 1/3$ for graphs with no isolated vertices and
maximum degree at most $2$.

## Main declarations

- `sigma_zero_le_two_pow_mul_deleteVerts`: exponential vertex-deletion bound
  $\sigma_0(G - A) \le 2^{|B \setminus A|} \sigma_0(G - B)$ for $A \subseteq B$.
- `sigma_zero_eq_three_terms`: three-term expansion
  $\sigma_0(G) = \sigma_0(G - \{u, v\}) + \sigma_0(G - N[u]) + \sigma_0(G - N[v])$ for $uv \in E$.
- `sigma_zero_edge_ratio_bounds`, `sigma_zero_edge_ratio_lower_simple`: lower and upper bounds on
  $\sigma_0(G - (N(v) \cup N(u))) / \sigma_0(G)$.
- `sigma_one_div_sigma_zero_sum`: disjoint-union additivity
  $\sigma_1(G_1 \cup G_2) / \sigma_0(G_1 \cup G_2) = \sigma_1(G_1) / \sigma_0(G_1)
  + \sigma_1(G_2) / \sigma_0(G_2)$.
- `sigma_ratio_pathGraph_two`, `sigma_ratio_pathGraph_three`, `sigma_ratio_cycleGraph_three`,
  `sigma_ratio_pathGraph_four`, `sigma_ratio_cycleGraph_four`, `sigma_ratio_pathGraph_five`:
  exact values of $\sigma_1 / \sigma_0$ on $P_2, P_3, C_3, P_4, C_4, P_5$.
- `sigma_one_div_sigma_zero_ge_one_third`, `sigma_one_div_sigma_zero_eq_one_third_iff`: sharp lower
  bound $\sigma_1(G) / \sigma_0(G) \ge 1/3$ for graphs with $1 \le \deg(v) \le 2$ and
  characterization of equality by $G \simeq P_2$.

## Source correspondence

- Section 5 (`\label{Sect:Furth}`): `\label{lem:help}` and `\label{prop:1sur3}` (lines 1065--1192).
-/

public section

namespace Papers.arxiv_2510_23670

open Finset SimpleGraph

section EdgeRatioBounds

/-- Iterated vertex-deletion inequality $\sigma_0(G - A) \le 2^{|B \setminus A|} \sigma_0(G - B)$
for subsets $A \subseteq B \subseteq V(G)$. -/
theorem sigma_zero_le_two_pow_mul_deleteVerts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A B : Finset V} (hAB : A ⊆ B) :
    sigma (deleteVerts G A) 0 ≤ 2 ^ (B \ A).card * sigma (deleteVerts G B) 0 := by
  classical
  have haux : ∀ k : ℕ, ∀ {A B : Finset V}, A ⊆ B → (B \ A).card = k →
      sigma (deleteVerts G A) 0 ≤ 2 ^ k * sigma (deleteVerts G B) 0 := by
    intro k
    induction k with
    | zero =>
      intro A B hAB hk
      have hsdiff : B \ A = ∅ := Finset.card_eq_zero.mp hk
      have hBA : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hsdiff
      have heq : A = B := Finset.Subset.antisymm hAB hBA
      subst heq
      simp
    | succ m ih =>
      intro A B hAB hk
      have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      rw [Finset.mem_sdiff] at hw
      have hstep := sigma_zero_deleteVerts_eq_add G A hw.2
      have hsub : insert w A ⊆ A ∪ G.closedNeighborFinset w := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact Finset.mem_union_right _
            ((SimpleGraph.mem_closedNeighborFinset G x _).mpr (Or.inl rfl))
        · exact Finset.mem_union_left _ hxA
      have hanti := sigma_deleteVerts_anti G hsub 0
      have hle2 : sigma (deleteVerts G A) 0 ≤ 2 * sigma (deleteVerts G (insert w A)) 0 := by
        omega
      have hinsB : insert w A ⊆ B := Finset.insert_subset hw.1 hAB
      have hcard' : (B \ insert w A).card = m := by
        have h1 : B \ insert w A = (B \ A).erase w := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [h1, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hw), hk]
        omega
      have hrec := ih hinsB hcard'
      calc sigma (deleteVerts G A) 0
          ≤ 2 * sigma (deleteVerts G (insert w A)) 0 := hle2
        _ ≤ 2 * (2 ^ m * sigma (deleteVerts G B) 0) := Nat.mul_le_mul_left 2 hrec
        _ = 2 ^ (m + 1) * sigma (deleteVerts G B) 0 := by rw [pow_succ', mul_assoc]
  exact haux (B \ A).card hAB rfl

/-- Three-term decomposition $\sigma_0(G) = \sigma_0(G - \{u, v\}) + \sigma_0(G - N[u])
+ \sigma_0(G - N[v])$ along any edge $uv \in E(G)$. -/
theorem sigma_zero_eq_three_terms {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    sigma G 0 =
      sigma (deleteVerts G {u, v}) 0 +
        sigma (deleteVerts G (G.closedNeighborFinset u)) 0 +
        sigma (deleteVerts G (G.closedNeighborFinset v)) 0 := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hu_not_v : u ∉ ({v} : Finset V) := by simp [huv_ne]
  have h1 := sigma_zero_eq_delete_vertex G v
  have h2 := sigma_zero_deleteVerts_eq_add G {v} hu_not_v
  have hunion : ({v} : Finset V) ∪ G.closedNeighborFinset u = G.closedNeighborFinset u := by
    ext w
    simp only [Finset.mem_union, Finset.mem_singleton, SimpleGraph.mem_closedNeighborFinset]
    constructor
    · rintro (rfl | h)
      · exact Or.inr huv
      · exact h
    · intro h
      exact Or.inr h
  rw [hunion] at h2
  rw [h1, h2, add_assoc, add_comm (sigma (deleteVerts G (G.closedNeighborFinset u)) 0)]

/-- Lower and upper bounds on $\sigma_0(G - (N(v) \cup N(u))) / \sigma_0(G)$ along an edge
$uv \in E(G)$. -/
theorem sigma_zero_edge_ratio_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    let l := (edgeNeighborFinset G s(u, v)).card
    let mu := (G.closedNeighborFinset u).card
    let mv := (G.closedNeighborFinset v).card
    (1 : ℚ) / ((2 ^ (l - 2) + 2 ^ (l - mu) + 2 ^ (l - mv) + 1 : ℕ) : ℚ) ≤
      (sigma (deleteVerts G (edgeNeighborFinset G s(u, v))) 0 : ℚ) / (sigma G 0 : ℚ) ∧
    (sigma (deleteVerts G (edgeNeighborFinset G s(u, v))) 0 : ℚ) / (sigma G 0 : ℚ) ≤
      1 - (sigma (deleteVerts G {v}) 0 : ℚ) / (sigma G 0 : ℚ) := by
  intro l mu mv
  let Euv := edgeNeighborFinset G s(u, v)
  have hEuv : Euv = G.closedNeighborFinset v ∪ G.closedNeighborFinset u := by
    simp [Euv, edgeNeighborFinset_mk, closedNeighborFinset_union_of_adj G huv]
  have hNv_sub : G.closedNeighborFinset v ⊆ Euv := by
    rw [hEuv]
    exact Finset.subset_union_left
  have hNu_sub : G.closedNeighborFinset u ⊆ Euv := by
    rw [hEuv]
    exact Finset.subset_union_right
  have huv_sub : ({u, v} : Finset V) ⊆ Euv := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwv
    · exact hNu_sub ((SimpleGraph.mem_closedNeighborFinset G w _).mpr (Or.inl rfl))
    · rw [Finset.mem_singleton.mp hwv]
      exact hNv_sub ((SimpleGraph.mem_closedNeighborFinset G v _).mpr (Or.inl rfl))
  have huv_card : ({u, v} : Finset V).card = 2 := Finset.card_pair (G.ne_of_adj huv)
  have hb1 := sigma_zero_le_two_pow_mul_deleteVerts G huv_sub
  have hb2 := sigma_zero_le_two_pow_mul_deleteVerts G hNu_sub
  have hb3 := sigma_zero_le_two_pow_mul_deleteVerts G hNv_sub
  rw [Finset.card_sdiff_of_subset huv_sub, huv_card] at hb1
  rw [Finset.card_sdiff_of_subset hNu_sub] at hb2
  rw [Finset.card_sdiff_of_subset hNv_sub] at hb3
  have hsig_pos : 0 < sigma (deleteVerts G Euv) 0 := sigma_zero_pos _
  have hthree := sigma_zero_eq_three_terms G huv
  have hnat_lo : sigma G 0 ≤
      (2 ^ (l - 2) + 2 ^ (l - mu) + 2 ^ (l - mv) + 1) * sigma (deleteVerts G Euv) 0 := by
    change sigma G 0 ≤
      (2 ^ (Euv.card - 2) + 2 ^ (Euv.card - (G.closedNeighborFinset u).card) +
        2 ^ (Euv.card - (G.closedNeighborFinset v).card) + 1) * sigma (deleteVerts G Euv) 0
    have hsum3 : sigma G 0 ≤
        (2 ^ (Euv.card - 2) + 2 ^ (Euv.card - (G.closedNeighborFinset u).card) +
          2 ^ (Euv.card - (G.closedNeighborFinset v).card)) * sigma (deleteVerts G Euv) 0 := by
      calc sigma G 0
          = sigma (deleteVerts G {u, v}) 0 + sigma (deleteVerts G (G.closedNeighborFinset u)) 0 +
              sigma (deleteVerts G (G.closedNeighborFinset v)) 0 := hthree
        _ ≤ 2 ^ (Euv.card - 2) * sigma (deleteVerts G Euv) 0 +
              2 ^ (Euv.card - (G.closedNeighborFinset u).card) * sigma (deleteVerts G Euv) 0 +
              2 ^ (Euv.card - (G.closedNeighborFinset v).card) * sigma (deleteVerts G Euv) 0 := by
            omega
        _ = (2 ^ (Euv.card - 2) + 2 ^ (Euv.card - (G.closedNeighborFinset u).card) +
              2 ^ (Euv.card - (G.closedNeighborFinset v).card)) * sigma (deleteVerts G Euv) 0 := by
            ring
    nlinarith
  have hG_pos : (0 : ℚ) < (sigma G 0 : ℚ) := Nat.cast_pos.mpr (sigma_zero_pos G)
  have hden_pos : (0 : ℚ) < ((2 ^ (l - 2) + 2 ^ (l - mu) + 2 ^ (l - mv) + 1 : ℕ) : ℚ) := by
    positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hden_pos hG_pos]
    have hq : (sigma G 0 : ℚ) ≤
        ((2 ^ (l - 2) + 2 ^ (l - mu) + 2 ^ (l - mv) + 1 : ℕ) : ℚ) *
          (sigma (deleteVerts G Euv) 0 : ℚ) := by
      exact_mod_cast hnat_lo
    linarith
  · have hanti_v := sigma_deleteVerts_anti G hNv_sub 0
    have hv_eq := sigma_zero_eq_delete_vertex G v
    have hnat_hi : sigma (deleteVerts G {v}) 0 + sigma (deleteVerts G Euv) 0 ≤ sigma G 0 := by
      omega
    have hq_hi : (sigma (deleteVerts G {v}) 0 : ℚ) + (sigma (deleteVerts G Euv) 0 : ℚ) ≤
        (sigma G 0 : ℚ) := by
      exact_mod_cast hnat_hi
    have hG_ne : (sigma G 0 : ℚ) ≠ 0 := hG_pos.ne'
    rw [le_sub_iff_add_le, add_comm, ← add_div, div_le_one₀ hG_pos]
    exact hq_hi

/-- Simplified lower bound
$1 / (3 \cdot 2^{l_{uv} - 2} + 1) \le \sigma_0(G - (N(v) \cup N(u))) / \sigma_0(G)$ along an edge
$uv \in E(G)$. -/
theorem sigma_zero_edge_ratio_lower_simple {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (1 : ℚ) / ((3 * 2 ^ ((edgeNeighborFinset G s(u, v)).card - 2) + 1 : ℕ) : ℚ) ≤
      (sigma (deleteVerts G (edgeNeighborFinset G s(u, v))) 0 : ℚ) / (sigma G 0 : ℚ) := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hmu2 : 2 ≤ (G.closedNeighborFinset u).card := by
    have hsub : ({u, v} : Finset V) ⊆ G.closedNeighborFinset u := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact (SimpleGraph.mem_closedNeighborFinset G w _).mpr (Or.inl rfl)
      · rw [Finset.mem_singleton.mp hwv]
        exact (SimpleGraph.mem_closedNeighborFinset G u _).mpr (Or.inr huv)
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv_ne).symm
      _ ≤ (G.closedNeighborFinset u).card := Finset.card_le_card hsub
  have hmv2 : 2 ≤ (G.closedNeighborFinset v).card := by
    have hsub : ({u, v} : Finset V) ⊆ G.closedNeighborFinset v := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact (SimpleGraph.mem_closedNeighborFinset G v _).mpr (Or.inr huv.symm)
      · rw [Finset.mem_singleton.mp hwv]
        exact (SimpleGraph.mem_closedNeighborFinset G v _).mpr (Or.inl rfl)
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv_ne).symm
      _ ≤ (G.closedNeighborFinset v).card := Finset.card_le_card hsub
  let l := (edgeNeighborFinset G s(u, v)).card
  let mu := (G.closedNeighborFinset u).card
  let mv := (G.closedNeighborFinset v).card
  have hp1 : 2 ^ (l - mu) ≤ 2 ^ (l - 2) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hmu2 l)
  have hp2 : 2 ^ (l - mv) ≤ 2 ^ (l - 2) :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hmv2 l)
  have hden_le :
      ((2 ^ (l - 2) + 2 ^ (l - mu) + 2 ^ (l - mv) + 1 : ℕ) : ℚ) ≤
        ((3 * 2 ^ (l - 2) + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 2 ^ (l - 2) + 2 ^ (l - mu) + 2 ^ (l - mv) + 1 ≤ 3 * 2 ^ (l - 2) + 1 by
      omega)
  have hden1_pos : (0 : ℚ) < ((2 ^ (l - 2) + 2 ^ (l - mu) + 2 ^ (l - mv) + 1 : ℕ) : ℚ) := by
    positivity
  have hinv_le :
      (1 : ℚ) / ((3 * 2 ^ (l - 2) + 1 : ℕ) : ℚ) ≤
        (1 : ℚ) / ((2 ^ (l - 2) + 2 ^ (l - mu) + 2 ^ (l - mv) + 1 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_left zero_le_one hden1_pos hden_le
  exact le_trans hinv_le (sigma_zero_edge_ratio_bounds G huv).1

end EdgeRatioBounds

section SmallGraphsAndDisjointUnion

/-- Additivity of $\sigma_1 / \sigma_0$ under disjoint union of finite simple graphs. -/
theorem sigma_one_div_sigma_zero_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (sigma (G₁ ⊕g G₂) 1 : ℚ) / (sigma (G₁ ⊕g G₂) 0 : ℚ) =
      (sigma G₁ 1 : ℚ) / (sigma G₁ 0 : ℚ) + (sigma G₂ 1 : ℚ) / (sigma G₂ 0 : ℚ) := by
  have h1 : (sigma G₁ 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (sigma_zero_ne_zero G₁)
  have h2 : (sigma G₂ 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (sigma_zero_ne_zero G₂)
  rw [sigma_one_sum, sigma_zero_sum]
  push_cast
  field_simp

private lemma sigma_eq_card_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ) :
    sigma G l =
      (Finset.univ.filter
        (fun S : Finset V ↦ (G.induce (S : Set V)).edgeFinset.card = l)).card := by
  classical
  rw [sigma_def]
  congr 1
  ext S
  simp [isNearlyIndepSet_def]

/-- Exact ratio $\sigma_1(P_2) / \sigma_0(P_2) = 1/3$. -/
theorem sigma_ratio_pathGraph_two :
    (sigma (SimpleGraph.pathGraph 2) 1 : ℚ) / (sigma (SimpleGraph.pathGraph 2) 0 : ℚ) = 1 / 3 := by
  rw [sigma_eq_card_filter _ 1, sigma_eq_card_filter _ 0]
  have h1 : (Finset.univ.filter fun S : Finset (Fin 2) ↦
      ((SimpleGraph.pathGraph 2).induce (S : Set (Fin 2))).edgeFinset.card = 1).card = 1 := by
    decide
  have h0 : (Finset.univ.filter fun S : Finset (Fin 2) ↦
      ((SimpleGraph.pathGraph 2).induce (S : Set (Fin 2))).edgeFinset.card = 0).card = 3 := by
    decide
  rw [h1, h0]
  norm_num

/-- Exact ratio $\sigma_1(P_3) / \sigma_0(P_3) = 2/5$. -/
theorem sigma_ratio_pathGraph_three :
    (sigma (SimpleGraph.pathGraph 3) 1 : ℚ) / (sigma (SimpleGraph.pathGraph 3) 0 : ℚ) = 2 / 5 := by
  rw [sigma_eq_card_filter _ 1, sigma_eq_card_filter _ 0]
  have h1 : (Finset.univ.filter fun S : Finset (Fin 3) ↦
      ((SimpleGraph.pathGraph 3).induce (S : Set (Fin 3))).edgeFinset.card = 1).card = 2 := by
    decide
  have h0 : (Finset.univ.filter fun S : Finset (Fin 3) ↦
      ((SimpleGraph.pathGraph 3).induce (S : Set (Fin 3))).edgeFinset.card = 0).card = 5 := by
    decide
  rw [h1, h0]
  norm_num

/-- Exact ratio $\sigma_1(C_3) / \sigma_0(C_3) = 3/4$. -/
theorem sigma_ratio_cycleGraph_three :
    (sigma (SimpleGraph.cycleGraph 3) 1 : ℚ) / (sigma (SimpleGraph.cycleGraph 3) 0 : ℚ) =
      3 / 4 := by
  rw [sigma_eq_card_filter _ 1, sigma_eq_card_filter _ 0]
  have h1 : (Finset.univ.filter fun S : Finset (Fin 3) ↦
      ((SimpleGraph.cycleGraph 3).induce (S : Set (Fin 3))).edgeFinset.card = 1).card = 3 := by
    decide
  have h0 : (Finset.univ.filter fun S : Finset (Fin 3) ↦
      ((SimpleGraph.cycleGraph 3).induce (S : Set (Fin 3))).edgeFinset.card = 0).card = 4 := by
    decide
  rw [h1, h0]
  norm_num

/-- Exact ratio $\sigma_1(P_4) / \sigma_0(P_4) = 5/8$. -/
theorem sigma_ratio_pathGraph_four :
    (sigma (SimpleGraph.pathGraph 4) 1 : ℚ) / (sigma (SimpleGraph.pathGraph 4) 0 : ℚ) = 5 / 8 := by
  rw [sigma_eq_card_filter _ 1, sigma_eq_card_filter _ 0]
  have h1 : (Finset.univ.filter fun S : Finset (Fin 4) ↦
      ((SimpleGraph.pathGraph 4).induce (S : Set (Fin 4))).edgeFinset.card = 1).card = 5 := by
    decide
  have h0 : (Finset.univ.filter fun S : Finset (Fin 4) ↦
      ((SimpleGraph.pathGraph 4).induce (S : Set (Fin 4))).edgeFinset.card = 0).card = 8 := by
    decide
  rw [h1, h0]
  norm_num

/-- Exact ratio $\sigma_1(C_4) / \sigma_0(C_4) = 4/7$. -/
theorem sigma_ratio_cycleGraph_four :
    (sigma (SimpleGraph.cycleGraph 4) 1 : ℚ) / (sigma (SimpleGraph.cycleGraph 4) 0 : ℚ) =
      4 / 7 := by
  rw [sigma_eq_card_filter _ 1, sigma_eq_card_filter _ 0]
  have h1 : (Finset.univ.filter fun S : Finset (Fin 4) ↦
      ((SimpleGraph.cycleGraph 4).induce (S : Set (Fin 4))).edgeFinset.card = 1).card = 4 := by
    decide
  have h0 : (Finset.univ.filter fun S : Finset (Fin 4) ↦
      ((SimpleGraph.cycleGraph 4).induce (S : Set (Fin 4))).edgeFinset.card = 0).card = 7 := by
    decide
  rw [h1, h0]
  norm_num

/-- Exact ratio $\sigma_1(P_5) / \sigma_0(P_5) = 10/13$. -/
theorem sigma_ratio_pathGraph_five :
    (sigma (SimpleGraph.pathGraph 5) 1 : ℚ) / (sigma (SimpleGraph.pathGraph 5) 0 : ℚ) =
      10 / 13 := by
  rw [sigma_eq_card_filter _ 1, sigma_eq_card_filter _ 0]
  have h1 : (Finset.univ.filter fun S : Finset (Fin 5) ↦
      ((SimpleGraph.pathGraph 5).induce (S : Set (Fin 5))).edgeFinset.card = 1).card = 10 := by
    decide
  have h0 : (Finset.univ.filter fun S : Finset (Fin 5) ↦
      ((SimpleGraph.pathGraph 5).induce (S : Set (Fin 5))).edgeFinset.card = 0).card = 13 := by
    decide
  rw [h1, h0]
  norm_num

end SmallGraphsAndDisjointUnion

section OneThirdBound

private lemma not_adj_of_mem_supp_compl {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) {u v : V} (hu : u ∈ c.supp) (hv : v ∈ c.suppᶜ) :
    ¬ G.Adj u v := by
  intro hadj
  apply hv
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  rw [← hu]
  exact ConnectedComponent.sound hadj.symm.reachable

private noncomputable def componentSplitIso {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    (G.induce c.supp ⊕g G.induce c.suppᶜ) ≃g G where
  toEquiv :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦
        by classical exact if hv : v ∈ c.supp then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
      left_inv := fun x ↦ by
        classical
        cases x with
        | inl a => simp [a.2]
        | inr b =>
          have hb : b.1 ∉ c.supp := b.2
          simp [hb]
      right_inv := fun v ↦ by
        classical
        by_cases hv : v ∈ c.supp <;> simp [hv] }
  map_rel_iff' := by
    intro a b
    cases a with
    | inl a =>
      cases b with
      | inl b => rfl
      | inr b =>
        simp [not_adj_of_mem_supp_compl G c a.2 b.2]
    | inr a =>
      cases b with
      | inl b =>
        have hnot : ¬ G.Adj a.1 b.1 := fun hadj ↦ not_adj_of_mem_supp_compl G c b.2 a.2 hadj.symm
        simp [hnot]
      | inr b => rfl

private lemma connected_induce_supp {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  classical
  have : Nonempty ↥c.supp := c.nonempty_supp.to_subtype
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hreach : G.Reachable u v := by
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact ConnectedComponent.exact (hu.trans hv.symm)
  obtain ⟨p⟩ := hreach
  refine ⟨p.induce c.supp fun z hz ↦ ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  rw [← hu]
  exact (ConnectedComponent.sound ⟨p.takeUntil z hz⟩).symm

private lemma degree_induce_supp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [DecidablePred (· ∈ c.supp)]
    [DecidableRel (G.induce c.supp).Adj] (x : ↥c.supp) :
    (G.induce c.supp).degree x = G.degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h
    exact Subtype.ext h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwc : w ∈ c.supp := by
      have hx := x.2
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      rw [← hx]
      exact ConnectedComponent.sound hw.symm.reachable
    exact ⟨⟨w, hwc⟩, (SimpleGraph.mem_neighborFinset (G.induce c.supp) x ⟨w, hwc⟩).mpr hw, rfl⟩

private lemma exists_pathGraph_iso_of_connected_deg_one :
    ∀ n : ℕ, (hm : 2 ≤ n) →
      ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Connected → (∀ w, 0 < H.degree w) → (∀ w, H.degree w ≤ 2) →
      ∀ v₀ : W, H.degree v₀ = 1 →
        ∃ φ : SimpleGraph.pathGraph n ≃g H, φ ⟨0, by omega⟩ = v₀ := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm W _ H _ hcard hconn hmin hmax v₀ hv₀
    classical
    obtain ⟨v₁, hadj01, huniq01⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv₀
    have hv01 : v₀ ≠ v₁ := H.ne_of_adj hadj01
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have hW2 : ∀ w : W, w = v₀ ∨ w = v₁ := by
          intro w
          by_contra hne
          push Not at hne
          have hsub : ({v₀, v₁, w} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
          have hc3 : ({v₀, v₁, w} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hv01, hne.1.symm]),
              Finset.card_pair hne.2.symm]
          omega
        let e : Fin 2 ≃ W :=
          { toFun := fun i ↦ if i = 0 then v₀ else v₁
            invFun := fun w ↦ if w = v₀ then 0 else 1
            left_inv := fun i ↦ by fin_cases i <;> simp [hv01.symm]
            right_inv := fun w ↦ by
              rcases hW2 w with rfl | rfl <;> simp [hv01.symm] }
        refine ⟨⟨e, ?_⟩, rfl⟩
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [e, SimpleGraph.pathGraph_adj, hadj01, hadj01.symm]
      | succ r =>
        classical
        let W' := ↥(({v₀} : Set W)ᶜ)
        let H' := H.induce (({v₀} : Set W)ᶜ)
        have hcard' : Fintype.card W' = r + 2 := by
          have hc := card_compl_finset ({v₀} : Finset W)
          simpa [W', hcard] using hc
        have hconn' : H'.Connected := hconn.induce_compl_singleton_of_degree_eq_one hv₀
        let v₁' : W' := ⟨v₁, hv01.symm⟩
        have hdeg_eq : ∀ x : W', x ≠ v₁' → H'.degree x = H.degree x.1 := by
          intro x hxv1
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy ⊢
            exact hy
          · intro y₁ _ y₂ _ h
            exact Subtype.ext h
          · intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            have hw0 : w ≠ v₀ := by
              rintro rfl
              exact hxv1 (Subtype.ext (huniq01 x.1 hw.symm))
            exact ⟨⟨w, hw0⟩, (SimpleGraph.mem_neighborFinset H' x ⟨w, hw0⟩).mpr hw, rfl⟩
        have hdeg_v1 : H'.degree v₁' = 1 := by
          have hv1_pos : 0 < H'.degree v₁' := by
            have hnt : Nontrivial W' := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            obtain ⟨x', hx'⟩ := exists_ne v₁'
            obtain ⟨q⟩ := hconn' v₁' x'
            cases q with
            | nil => exact (hx'.symm rfl).elim
            | @cons _ u' _ hu' _ =>
              exact Finset.card_pos.mpr ⟨u', (SimpleGraph.mem_neighborFinset H' v₁' u').mpr hu'⟩
          have hv1_lt : H'.degree v₁' < H.degree v₁ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree,
              ← Finset.card_image_of_injective (H'.neighborFinset v₁') Subtype.val_injective]
            refine Finset.card_lt_card ⟨?_, ?_⟩
            · intro w hw
              rw [Finset.mem_image] at hw
              rcases hw with ⟨y, hy, rfl⟩
              rw [SimpleGraph.mem_neighborFinset] at hy ⊢
              exact hy
            · rw [Finset.not_subset]
              refine ⟨v₀, (SimpleGraph.mem_neighborFinset H v₁ v₀).mpr hadj01.symm, ?_⟩
              intro hmem
              rw [Finset.mem_image] at hmem
              rcases hmem with ⟨y, _, hy0⟩
              exact y.2 hy0
          have hv1_le2 := hmax v₁
          omega
        have hmin' : ∀ x : W', 0 < H'.degree x := by
          intro x
          by_cases hxv1 : x = v₁'
          · rw [hxv1, hdeg_v1]; omega
          · rw [hdeg_eq x hxv1]; exact hmin x.1
        have hmax' : ∀ x : W', H'.degree x ≤ 2 := by
          intro x
          by_cases hxv1 : x = v₁'
          · rw [hxv1, hdeg_v1]; omega
          · rw [hdeg_eq x hxv1]; exact hmax x.1
        obtain ⟨ψ, hψ0⟩ := ih (by omega) H' hcard' hconn' hmin' hmax' v₁' hdeg_v1
        let e : Fin (r + 3) ≃ W :=
          { toFun := Fin.cases v₀ (fun i ↦ (ψ i).1)
            invFun := fun w ↦ if hw : w = v₀ then 0 else (ψ.symm ⟨w, hw⟩).succ
            left_inv := fun i ↦ by
              refine Fin.cases ?_ ?_ i
              · simp
              · intro j
                have hj0 : (ψ j).1 ≠ v₀ := (ψ j).2
                simp [hj0]
            right_inv := fun w ↦ by
              by_cases hw : w = v₀
              · simp [hw]
              · simp [hw] }
        refine ⟨⟨e, ?_⟩, rfl⟩
        intro a b
        change H.Adj (e a) (e b) ↔ (SimpleGraph.pathGraph (r + 3)).Adj a b
        refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
        · simp [e]
        · intro j
          change H.Adj v₀ (ψ j).1 ↔ (SimpleGraph.pathGraph (r + 3)).Adj 0 j.succ
          rw [SimpleGraph.pathGraph_adj]
          simp only [Fin.val_zero, Fin.val_succ, zero_add]
          constructor
          · intro hadj
            have hv1_eq : ψ j = v₁' := Subtype.ext (huniq01 (ψ j).1 hadj)
            have hj0 : j = 0 := ψ.injective (hv1_eq.trans hψ0.symm)
            subst hj0
            exact Or.inl rfl
          · rintro (hj | h0)
            · have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              subst hj0
              have h0lt : (⟨0, by omega⟩ : Fin (r + 1 + 1)) = 0 := Fin.ext rfl
              rw [← h0lt, hψ0]
              exact hadj01
            · omega
        · intro j
          change H.Adj (ψ j).1 v₀ ↔ (SimpleGraph.pathGraph (r + 3)).Adj j.succ 0
          rw [SimpleGraph.pathGraph_adj]
          simp only [Fin.val_zero, Fin.val_succ, zero_add]
          constructor
          · intro hadj
            have hv1_eq : ψ j = v₁' := Subtype.ext (huniq01 (ψ j).1 hadj.symm)
            have hj0 : j = 0 := ψ.injective (hv1_eq.trans hψ0.symm)
            subst hj0
            exact Or.inr rfl
          · rintro (h0 | hj)
            · omega
            · have hj0 : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              subst hj0
              have h0lt : (⟨0, by omega⟩ : Fin (r + 1 + 1)) = 0 := Fin.ext rfl
              rw [← h0lt, hψ0]
              exact hadj01.symm
        · intro j i
          change H.Adj (ψ i).1 (ψ j).1 ↔ (SimpleGraph.pathGraph (r + 3)).Adj i.succ j.succ
          have h1 : H.Adj (ψ i).1 (ψ j).1 ↔ H'.Adj (ψ i) (ψ j) := Iff.rfl
          rw [h1, ψ.map_rel_iff, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
          simp only [Fin.val_succ]
          omega

private lemma cycleGraph_four_iso_of_deg_two {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : Fintype.card W = 4)
    (hdeg : ∀ w, H.degree w = 2) : Nonempty (H ≃g SimpleGraph.cycleGraph 4) := by
  classical
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hc0 : (H.neighborFinset v₀).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg v₀]
  obtain ⟨v₁, v₃, hv13, hN0⟩ := Finset.card_eq_two.mp hc0
  have hadj01 : H.Adj v₀ v₁ := (SimpleGraph.mem_neighborFinset H v₀ v₁).mp (by simp [hN0])
  have hadj03 : H.Adj v₀ v₃ := (SimpleGraph.mem_neighborFinset H v₀ v₃).mp (by simp [hN0])
  have hv01 : v₀ ≠ v₁ := H.ne_of_adj hadj01
  have hv03 : v₀ ≠ v₃ := H.ne_of_adj hadj03
  let S : Finset W := {v₀, v₁, v₃}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hv13]
    simp [hv01, hv03]
  have hdiff : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hcard, hScard]
    omega
  obtain ⟨v₂, hv₂S⟩ := hdiff
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hv₂S
  obtain ⟨hv20, hv21, hv23⟩ := hv₂S
  have hW4 : ∀ w : W, w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃ := by
    intro w
    by_contra hw
    push Not at hw
    have h5 : ({v₀, v₁, v₂, v₃, w} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
    have hc5 : ({v₀, v₁, v₂, v₃, w} : Finset W).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hv01, Ne.symm hv20, hv03, hw.1.symm]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hv21, hv13, hw.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hv23, hw.2.2.1.symm]),
        Finset.card_pair (Ne.symm hw.2.2.2)]
    omega
  have hnot02 : ¬ H.Adj v₀ v₂ := by
    intro hadj
    have hmem : v₂ ∈ H.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset H v₀ v₂).mpr hadj
    rw [hN0] at hmem
    simp [hv21, hv23] at hmem
  have hN2_sub : H.neighborFinset v₂ ⊆ {v₁, v₃} := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw2 : w ≠ v₂ := (H.ne_of_adj hw).symm
    have hw0 : w ≠ v₀ := fun h ↦ hnot02 (h ▸ hw.symm)
    rcases hW4 w with rfl | rfl | rfl | rfl
    · exact (hw0 rfl).elim
    · simp
    · exact (hw2 rfl).elim
    · simp
  have hN2 : H.neighborFinset v₂ = {v₁, v₃} := by
    refine Finset.eq_of_subset_of_card_le hN2_sub ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg v₂, Finset.card_pair hv13]
  have hadj21 : H.Adj v₂ v₁ := (SimpleGraph.mem_neighborFinset H v₂ v₁).mp (by simp [hN2])
  have hadj23 : H.Adj v₂ v₃ := (SimpleGraph.mem_neighborFinset H v₂ v₃).mp (by simp [hN2])
  have hnot13 : ¬ H.Adj v₁ v₃ := by
    intro hadj
    have hsub3 : ({v₀, v₂, v₃} : Finset W) ⊆ H.neighborFinset v₁ := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hadj01.symm
      · exact hadj21.symm
      · exact hadj
    have hc3 : ({v₀, v₂, v₃} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hv20, hv03]),
        Finset.card_pair hv23]
    have hle2 : ({v₀, v₂, v₃} : Finset W).card ≤ H.degree v₁ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub3
    have hd1 := hdeg v₁
    omega
  let f : Fin 4 → W
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
  have hf_inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hv01, hv03, hv13, hv20, hv21, hv23, hv01.symm, hv03.symm, hv13.symm,
        Ne.symm hv20, Ne.symm hv21, Ne.symm hv23]
  have hf_surj : Function.Surjective f := by
    intro w
    rcases hW4 w with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  let e : Fin 4 ≃ W := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hnot20 : ¬ H.Adj v₂ v₀ := fun h ↦ hnot02 h.symm
  have hnot31 : ¬ H.Adj v₃ v₁ := fun h ↦ hnot13 h.symm
  have hiso : SimpleGraph.cycleGraph 4 ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        change H.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph 4).Adj i j
        fin_cases i <;> fin_cases j <;>
          simp only [f, hadj01, hadj01.symm, hadj03, hadj03.symm, hadj21, hadj21.symm,
            hadj23, hadj23.symm, hnot02, hnot20, hnot13, hnot31, SimpleGraph.irrefl,
            SimpleGraph.cycleGraph_adj] <;>
          first | exact iff_of_true trivial (by decide) | exact iff_of_false id (by decide) }
  exact ⟨hiso.symm⟩

private lemma edgeNeighborFinset_card_mem_three_four {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hmax : ∀ w, H.degree w ≤ 2) (he5 : 5 ≤ H.edgeFinset.card)
    {e : Sym2 W} (he : e ∈ H.edgeFinset) :
    (edgeNeighborFinset H e).card = 3 ∨ (edgeNeighborFinset H e).card = 4 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have huv : u ≠ v := H.ne_of_adj hadj
    have hlo2 : 2 ≤ (edgeNeighborFinset H s(u, v)).card :=
      two_le_card_edgeNeighborFinset H he
    have hhi4 : (edgeNeighborFinset H s(u, v)).card ≤ 4 := by
      rw [edgeNeighborFinset_mk]
      calc (H.neighborFinset v ∪ H.neighborFinset u).card
          ≤ (H.neighborFinset v).card + (H.neighborFinset u).card := Finset.card_union_le _ _
        _ = H.degree v + H.degree u := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
        _ ≤ 4 := by have := hmax v; have := hmax u; omega
    have hne2 : (edgeNeighborFinset H s(u, v)).card ≠ 2 := by
      intro hc2
      have huv_sub : ({u, v} : Finset W) ⊆ edgeNeighborFinset H s(u, v) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwu | hwv
        · rw [hwu]
          exact mem_edgeNeighborFinset_of_mem H he (Sym2.mem_mk_left u v)
        · rw [Finset.mem_singleton.mp hwv]
          exact mem_edgeNeighborFinset_of_mem H he (Sym2.mem_mk_right u v)
      have heq_uv : edgeNeighborFinset H s(u, v) = {u, v} :=
        (Finset.eq_of_subset_of_card_le huv_sub (by rw [hc2, Finset.card_pair huv])).symm
      have hwalk : ∀ {a c : W}, H.Walk a c → a ∈ ({u, v} : Finset W) → c ∈ ({u, v} : Finset W) := by
        intro a c p
        induction p with
        | nil => exact id
        | @cons x y z hxy _ ihp =>
          intro hx
          apply ihp
          have hyN : y ∈ edgeNeighborFinset H s(u, v) := by
            rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
              SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Or.inr hxy
            · exact Or.inl hxy
          rw [heq_uv] at hyN
          exact hyN
      have hcardW : Fintype.card W ≤ 2 := by
        calc Fintype.card W = (Finset.univ : Finset W).card := (Finset.card_univ).symm
          _ ≤ ({u, v} : Finset W).card := by
            refine Finset.card_le_card fun w _ ↦ ?_
            obtain ⟨p⟩ := hconn u w
            exact hwalk p (by simp)
          _ = 2 := Finset.card_pair huv
      have he_le : H.edgeFinset.card ≤ 1 := by
        calc H.edgeFinset.card ≤ (⊤ : SimpleGraph W).edgeFinset.card :=
              Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
          _ = (Fintype.card W).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
          _ ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 hcardW
          _ = 1 := rfl
      omega
    omega

private lemma sum_filter_edge_ratio_ge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ) :
    ((H.edgeFinset.filter (fun e ↦ (edgeNeighborFinset H e).card = k)).card : ℚ) *
      ((1 : ℚ) / ((3 * 2 ^ (k - 2) + 1 : ℕ) : ℚ)) ≤
      ∑ e ∈ H.edgeFinset.filter (fun e ↦ (edgeNeighborFinset H e).card = k),
        (sigma (deleteVerts H (edgeNeighborFinset H e)) 0 : ℚ) / (sigma H 0 : ℚ) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he ↦ ?_
  simp only [Finset.mem_filter] at he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
    have hlo := sigma_zero_edge_ratio_lower_simple H hadj
    rwa [he.2] at hlo

private lemma connected_ge_one_third_and_eq_iff {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W] (hconn : H.Connected)
    (hmin : ∀ w, 0 < H.degree w) (hmax : ∀ w, H.degree w ≤ 2) :
    (1 : ℚ) / 3 ≤ (sigma H 1 : ℚ) / (sigma H 0 : ℚ) ∧
      ((sigma H 1 : ℚ) / (sigma H 0 : ℚ) = 1 / 3 → Nonempty (H ≃g SimpleGraph.pathGraph 2)) := by
  classical
  by_cases he5 : 5 ≤ H.edgeFinset.card
  · let E₃ := H.edgeFinset.filter (fun e ↦ (edgeNeighborFinset H e).card = 3)
    let E₄ := H.edgeFinset.filter (fun e ↦ (edgeNeighborFinset H e).card = 4)
    have hunionE : E₃ ∪ E₄ = H.edgeFinset := by
      ext e
      simp only [E₃, E₄, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
      rcases edgeNeighborFinset_card_mem_three_four H hconn hmax he5 h with h3 | h4
      · exact Or.inl ⟨h, h3⟩
      · exact Or.inr ⟨h, h4⟩
    have hdisjE : Disjoint E₃ E₄ := by
      rw [Finset.disjoint_left]
      intro e h3 h4
      simp only [E₃, E₄, Finset.mem_filter] at h3 h4
      omega
    have hcardE : E₃.card + E₄.card = H.edgeFinset.card := by
      rw [← Finset.card_union_of_disjoint hdisjE, hunionE]
    have hsum_ratio : (sigma H 1 : ℚ) / (sigma H 0 : ℚ) =
        (∑ e ∈ E₃, (sigma (deleteVerts H (edgeNeighborFinset H e)) 0 : ℚ) / (sigma H 0 : ℚ)) +
        (∑ e ∈ E₄, (sigma (deleteVerts H (edgeNeighborFinset H e)) 0 : ℚ) / (sigma H 0 : ℚ)) := by
      rw [sigma_one_eq_sum_edges, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, ← hunionE,
        Finset.sum_union hdisjE]
      simp [div_eq_mul_inv]
    have hE3_ge := sum_filter_edge_ratio_ge H 3
    have hE4_ge := sum_filter_edge_ratio_ge H 4
    norm_num at hE3_ge hE4_ge
    have hcard_q : (5 : ℚ) ≤ (E₃.card : ℚ) + (E₄.card : ℚ) := by
      exact_mod_cast (show 5 ≤ E₃.card + E₄.card by omega)
    have hE3_nonneg : (0 : ℚ) ≤ (E₃.card : ℚ) := Nat.cast_nonneg _
    have hstrict : (1 : ℚ) / 3 < (sigma H 1 : ℚ) / (sigma H 0 : ℚ) := by
      linarith [hsum_ratio, hE3_ge, hE4_ge]
    exact ⟨le_of_lt hstrict, fun h ↦ by linarith⟩
  · push Not at he5
    have hcard_le5 : Fintype.card W ≤ 5 := by
      have hc := hconn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hc
      omega
    have hcard_ge2 : 2 ≤ Fintype.card W := by
      obtain ⟨w₀⟩ := ‹Nonempty W›
      obtain ⟨w₁, hw1⟩ := Finset.card_pos.mp
        (by rw [SimpleGraph.card_neighborFinset_eq_degree H w₀]; exact hmin w₀)
      have hne : w₀ ≠ w₁ := H.ne_of_adj ((SimpleGraph.mem_neighborFinset H w₀ w₁).mp hw1)
      calc 2 = ({w₀, w₁} : Finset W).card := (Finset.card_pair hne).symm
        _ ≤ Fintype.card W := Finset.card_le_univ _
    have hcases :
        Fintype.card W = 2 ∨ Fintype.card W = 3 ∨ Fintype.card W = 4 ∨ Fintype.card W = 5 := by
      omega
    by_cases hdeg1 : ∃ v₀ : W, H.degree v₀ = 1
    · obtain ⟨v₀, hv₀⟩ := hdeg1
      obtain ⟨φ, _⟩ := exists_pathGraph_iso_of_connected_deg_one (Fintype.card W)
        hcard_ge2 H rfl hconn hmin hmax v₀ hv₀
      have hratio : (sigma H 1 : ℚ) / (sigma H 0 : ℚ) =
          (sigma (SimpleGraph.pathGraph (Fintype.card W)) 1 : ℚ) /
            (sigma (SimpleGraph.pathGraph (Fintype.card W)) 0 : ℚ) := by
        rw [sigma_iso φ.symm 1, sigma_iso φ.symm 0]
      rw [hratio]
      rcases hcases with hc | hc | hc | hc
      · rw [hc, sigma_ratio_pathGraph_two]
        exact ⟨le_rfl, fun _ ↦ ⟨(hc ▸ φ).symm⟩⟩
      · rw [hc, sigma_ratio_pathGraph_three]
        exact ⟨by norm_num, fun h ↦ by norm_num at h⟩
      · rw [hc, sigma_ratio_pathGraph_four]
        exact ⟨by norm_num, fun h ↦ by norm_num at h⟩
      · rw [hc, sigma_ratio_pathGraph_five]
        exact ⟨by norm_num, fun h ↦ by norm_num at h⟩
    · push Not at hdeg1
      have hdeg2 : ∀ w : W, H.degree w = 2 := by
        intro w
        have h1 := hmin w
        have h2 := hmax w
        have hne := hdeg1 w
        omega
      have hshake : 2 * H.edgeFinset.card = 2 * Fintype.card W := by
        have hs := H.sum_degrees_eq_twice_card_edges
        simp only [hdeg2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
        omega
      rcases hcases with hc | hc | hc | hc
      · have hlt := H.degree_lt_card_verts (Classical.arbitrary W)
        have hd := hdeg2 (Classical.arbitrary W)
        omega
      · have htop : H = ⊤ := by
          ext u v
          simp only [SimpleGraph.top_adj]
          refine ⟨fun h ↦ H.ne_of_adj h, fun huv ↦ ?_⟩
          by_contra hnot
          have hsub : H.neighborFinset u ⊆ Finset.univ.erase u \ {v} := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton,
              and_true]
            exact ⟨(H.ne_of_adj hw).symm, fun hwv ↦ hnot (hwv ▸ hw)⟩
          have hle1 : H.degree u ≤ 1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree H u]
            calc (H.neighborFinset u).card ≤ (Finset.univ.erase u \ {v}).card :=
                  Finset.card_le_card hsub
              _ ≤ 1 := by
                rw [Finset.card_sdiff_of_subset (by simp [huv.symm]),
                  Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hc]
                simp
          have hd := hdeg2 u
          omega
        let eW : W ≃ Fin 3 := Fintype.equivFinOfCardEq hc
        have hiso : H ≃g SimpleGraph.cycleGraph 3 := by
          rw [htop]
          refine ⟨eW, fun {a b} ↦ ?_⟩
          rw [SimpleGraph.cycleGraph_three_eq_top]
          simp [eW.injective.eq_iff]
        rw [sigma_iso hiso 1, sigma_iso hiso 0, sigma_ratio_cycleGraph_three]
        exact ⟨by norm_num, fun h ↦ by norm_num at h⟩
      · obtain ⟨hiso⟩ := cycleGraph_four_iso_of_deg_two H hc hdeg2
        rw [sigma_iso hiso 1, sigma_iso hiso 0, sigma_ratio_cycleGraph_four]
        exact ⟨by norm_num, fun h ↦ by norm_num at h⟩
      · omega

private lemma component_split_ratio {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) [DecidablePred (· ∈ c.supp)] :
    (sigma G 1 : ℚ) / (sigma G 0 : ℚ) =
      (sigma (G.induce c.supp) 1 : ℚ) / (sigma (G.induce c.supp) 0 : ℚ) +
        (sigma (G.induce c.suppᶜ) 1 : ℚ) / (sigma (G.induce c.suppᶜ) 0 : ℚ) := by
  rw [← sigma_iso (componentSplitIso G c) 1, ← sigma_iso (componentSplitIso G c) 0,
    sigma_one_div_sigma_zero_sum]

/-- For every nonempty finite simple graph $G$ with no isolated vertices and maximum degree at
most $2$, $\sigma_1(G) / \sigma_0(G) \ge 1/3$. -/
theorem sigma_one_div_sigma_zero_ge_one_third {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hmin : ∀ v, 0 < G.degree v) (hmax : ∀ v, G.degree v ≤ 2) :
    (1 : ℚ) / 3 ≤ (sigma G 1 : ℚ) / (sigma G 0 : ℚ) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c : G.ConnectedComponent := G.connectedComponentMk v₀
  have : Nonempty ↥c.supp := c.nonempty_supp.to_subtype
  have hsplit := component_split_ratio G c
  have hH_ge := (connected_ge_one_third_and_eq_iff (G.induce c.supp) (connected_induce_supp G c)
    (fun x ↦ by rw [degree_induce_supp]; exact hmin x.1)
    (fun x ↦ by rw [degree_induce_supp]; exact hmax x.1)).1
  have hR_nonneg : (0 : ℚ) ≤ (sigma (G.induce c.suppᶜ) 1 : ℚ) / (sigma (G.induce c.suppᶜ) 0 : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- A nonempty finite simple graph $G$ with no isolated vertices and maximum degree at most $2$
attains $\sigma_1(G) / \sigma_0(G) = 1/3$ if and only if $G \simeq P_2$. -/
theorem sigma_one_div_sigma_zero_eq_one_third_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V]
    (hmin : ∀ v, 0 < G.degree v) (hmax : ∀ v, G.degree v ≤ 2) :
    (sigma G 1 : ℚ) / (sigma G 0 : ℚ) = 1 / 3 ↔ Nonempty (G ≃g SimpleGraph.pathGraph 2) := by
  classical
  constructor
  · intro heq
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let c : G.ConnectedComponent := G.connectedComponentMk v₀
    have : Nonempty ↥c.supp := c.nonempty_supp.to_subtype
    let H := G.induce c.supp
    let R := G.induce c.suppᶜ
    have hsplit : (sigma G 1 : ℚ) / (sigma G 0 : ℚ) =
        (sigma H 1 : ℚ) / (sigma H 0 : ℚ) + (sigma R 1 : ℚ) / (sigma R 0 : ℚ) :=
      component_split_ratio G c
    obtain ⟨hH_ge, hH_eq⟩ := connected_ge_one_third_and_eq_iff H (connected_induce_supp G c)
      (fun x ↦ by rw [degree_induce_supp]; exact hmin x.1)
      (fun x ↦ by rw [degree_induce_supp]; exact hmax x.1)
    have hR_nonneg : (0 : ℚ) ≤ (sigma R 1 : ℚ) / (sigma R 0 : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hR_zero : (sigma R 1 : ℚ) / (sigma R 0 : ℚ) = 0 := by linarith
    have hR_bot : R = ⊥ := by
      have hR0_pos : (0 : ℚ) < (sigma R 0 : ℚ) := Nat.cast_pos.mpr (sigma_zero_pos R)
      have hR1_zero_q : (sigma R 1 : ℚ) = 0 :=
        (div_eq_zero_iff.mp hR_zero).resolve_right hR0_pos.ne'
      have hR1_zero : sigma R 1 = 0 := Nat.cast_eq_zero.mp hR1_zero_q
      by_contra hR_ne
      have := (sigma_one_pos_iff R).mpr hR_ne
      omega
    have hR_empty : IsEmpty ↥c.suppᶜ := by
      by_contra hneR
      rw [not_isEmpty_iff] at hneR
      obtain ⟨x⟩ := hneR
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by rw [SimpleGraph.card_neighborFinset_eq_degree G x.1]; exact hmin x.1)
      have hadj : G.Adj x.1 y := (SimpleGraph.mem_neighborFinset G x.1 y).mp hy
      have hyc : y ∈ c.suppᶜ := by
        intro hy_in
        rw [ConnectedComponent.mem_supp_iff] at hy_in
        exact x.2 ((ConnectedComponent.mem_supp_iff c x.1).mpr
          ((ConnectedComponent.sound hadj.reachable).trans hy_in))
      have hadjR : R.Adj x ⟨y, hyc⟩ := hadj
      rw [hR_bot] at hadjR
      exact hadjR
    obtain ⟨φH⟩ := hH_eq (by linarith)
    let eH : ↥c.supp ≃ (↥c.supp ⊕ ↥c.suppᶜ) := (Equiv.sumEmpty ↥c.supp ↥c.suppᶜ).symm
    have hisoH : H ≃g (H ⊕g R) := ⟨eH, fun {_ _} ↦ Iff.rfl⟩
    exact ⟨((componentSplitIso G c).symm.trans hisoH.symm).trans φH⟩
  · rintro ⟨φ⟩
    rw [sigma_iso φ 1, sigma_iso φ 0]
    exact sigma_ratio_pathGraph_two

end OneThirdBound

end Papers.arxiv_2510_23670
