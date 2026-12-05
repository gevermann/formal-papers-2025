module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Siddharth
   Gupta, Ravindra Pawar, Tarkeshwar Singh, "Neighborhood Balanced k-Coloring of Graphs",
   arXiv:2509.06003 (v2), https://arxiv.org/abs/2509.06003v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06003.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The $H_{xy}$ Gadget and $k$-Colorability to $k$-NBC Graph Reduction

Formalizes the Section 5 gadget $H_{xy}$ and graph-level reduction $G \mapsto G'$
(`hardness_results_updated.tex:28-129` and figures `GADGET-3NBC.pdf`, `GADGET-4NBC.pdf`,
`3PC-3NBC.pdf`) of Almeida, Gupta, Pawar, and Singh, *Neighborhood Balanced $k$-Coloring of Graphs*
(`arXiv:2509.06003v2`), under standard Lean axioms:

- **Gadget $H_{xy}$**: `PCGadgetInternal`, `PCGadgetVert`, `pcGadgetGraph`,
  `pcGadgetGraph_degree_internal`, `pcGadgetGraph_degree_endpoint`.
- **Reduction graph $G'$**: `PCEdge`, `PCToKNBCVert`, `pcToKNBCGraph`,
  `pcToKNBCGraph_colorable_of_admitsKNBC`, `admitsKNBC_pcToKNBCGraph_of_colorable`,
  `admitsKNBC_pcToKNBCGraph_iff`, and the `3PC-3NBC.pdf` $C_5'$ witness
  `cycle5_colorable_three`, `admitsKNBC_pcToKNBCGraph_cycle5`.
-/

public section

namespace Papers.arxiv_2509_06003

open SimpleGraph

/-! ### Section 1: The Gadget $H_{xy}$ -/

section PCGadget

/-- Internal vertices of the gadget $H_{xy}$ (`hardness_results_updated.tex:32-35`):
`Fin (k - 2)` indexes $a^3_{xy}, \dots, a^k_{xy}$ and `Fin k` indexes $b^1_{xy}, \dots,
  b^k_{xy}$. -/
abbrev PCGadgetInternal (k : ℕ) := Fin (k - 2) ⊕ Fin k

/-- Vertex type of the gadget $H_{xy}$ (`hardness_results_updated.tex:32-35`):
`.inl 0` is $x = a^1_{xy}$, `.inl 1` is $y = a^2_{xy}$, and `.inr w` is internal. -/
abbrev PCGadgetVert (k : ℕ) := Fin 2 ⊕ PCGadgetInternal k

/-- The gadget graph $H_{xy}$ (`hardness_results_updated.tex:36-42`, `GADGET-3NBC.pdf`,
`GADGET-4NBC.pdf`): $A_{xy}$ induces $K_k - xy$, $B_{xy}$ induces $K_k$, and $a^i_{xy}$ is
adjacent to $b^i_{xy}$ for each $1 \le i \le k$. -/
def pcGadgetGraph (k : ℕ) : SimpleGraph (PCGadgetVert k) where
  Adj u v := match u, v with
    | .inl _, .inl _ => False
    | .inl _, .inr (.inl _) => True
    | .inl e, .inr (.inr j) => e.1 = j.1
    | .inr (.inl _), .inl _ => True
    | .inr (.inr j), .inl e => e.1 = j.1
    | .inr (.inl i₁), .inr (.inl i₂) => i₁ ≠ i₂
    | .inr (.inr j₁), .inr (.inr j₂) => j₁ ≠ j₂
    | .inr (.inl i), .inr (.inr j) => j.1 = i.1 + 2
    | .inr (.inr j), .inr (.inl i) => j.1 = i.1 + 2
  symm := ⟨fun u v h ↦ by
    rcases u with e₁ | ⟨i₁ | j₁⟩ <;> rcases v with e₂ | ⟨i₂ | j₂⟩ <;>
      first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by rcases u with e | ⟨i | j⟩ <;> first | exact h | exact h rfl⟩

/-- Definitional unfolding of adjacency in `pcGadgetGraph`. -/
lemma pcGadgetGraph_def (k : ℕ) :
    (pcGadgetGraph k).Adj = fun u v ↦ match u, v with
      | .inl _, .inl _ => False
      | .inl _, .inr (.inl _) => True
      | .inl e, .inr (.inr j) => e.1 = j.1
      | .inr (.inl _), .inl _ => True
      | .inr (.inr j), .inl e => e.1 = j.1
      | .inr (.inl i₁), .inr (.inl i₂) => i₁ ≠ i₂
      | .inr (.inr j₁), .inr (.inr j₂) => j₁ ≠ j₂
      | .inr (.inl i), .inr (.inr j) => j.1 = i.1 + 2
      | .inr (.inr j), .inr (.inl i) => j.1 = i.1 + 2 := by rfl

@[simp, grind =] lemma pcGadgetGraph_adj_inl_inl (k : ℕ) (e₁ e₂ : Fin 2) :
    (pcGadgetGraph k).Adj (.inl e₁) (.inl e₂) ↔ False := Iff.rfl
@[simp, grind =] lemma pcGadgetGraph_adj_inl_inr_inl (k : ℕ) (e : Fin 2) (i : Fin (k - 2)) :
    (pcGadgetGraph k).Adj (.inl e) (.inr (.inl i)) ↔ True := Iff.rfl
@[simp, grind =] lemma pcGadgetGraph_adj_inl_inr_inr (k : ℕ) (e : Fin 2) (j : Fin k) :
    (pcGadgetGraph k).Adj (.inl e) (.inr (.inr j)) ↔ e.1 = j.1 := Iff.rfl
@[simp, grind =] lemma pcGadgetGraph_adj_inr_inl_inl (k : ℕ) (i : Fin (k - 2)) (e : Fin 2) :
    (pcGadgetGraph k).Adj (.inr (.inl i)) (.inl e) ↔ True := Iff.rfl
@[simp, grind =] lemma pcGadgetGraph_adj_inr_inr_inl (k : ℕ) (j : Fin k) (e : Fin 2) :
    (pcGadgetGraph k).Adj (.inr (.inr j)) (.inl e) ↔ e.1 = j.1 := Iff.rfl
@[simp, grind =] lemma pcGadgetGraph_adj_inr_inl_inr_inl (k : ℕ) (i₁ i₂ : Fin (k - 2)) :
    (pcGadgetGraph k).Adj (.inr (.inl i₁)) (.inr (.inl i₂)) ↔ i₁ ≠ i₂ := Iff.rfl
@[simp, grind =] lemma pcGadgetGraph_adj_inr_inr_inr_inr (k : ℕ) (j₁ j₂ : Fin k) :
    (pcGadgetGraph k).Adj (.inr (.inr j₁)) (.inr (.inr j₂)) ↔ j₁ ≠ j₂ := Iff.rfl
@[simp, grind =] lemma pcGadgetGraph_adj_inr_inl_inr_inr (k : ℕ) (i : Fin (k - 2)) (j : Fin k) :
    (pcGadgetGraph k).Adj (.inr (.inl i)) (.inr (.inr j)) ↔ j.1 = i.1 + 2 := Iff.rfl
@[simp, grind =] lemma pcGadgetGraph_adj_inr_inr_inr_inl (k : ℕ) (j : Fin k) (i : Fin (k - 2)) :
    (pcGadgetGraph k).Adj (.inr (.inr j)) (.inr (.inl i)) ↔ j.1 = i.1 + 2 := Iff.rfl

/-- Decidable adjacency relation for `pcGadgetGraph`. -/
instance instDecidableRelPCGadgetGraphAdj (k : ℕ) :
    DecidableRel (pcGadgetGraph k).Adj := fun u v ↦
  match u, v with
  | .inl _, .inl _ => isFalse (by simp)
  | .inl _, .inr (.inl _) => isTrue (by simp)
  | .inl e, .inr (.inr j) => decidable_of_iff (e.1 = j.1) (by simp)
  | .inr (.inl _), .inl _ => isTrue (by simp)
  | .inr (.inr j), .inl e => decidable_of_iff (e.1 = j.1) (by simp)
  | .inr (.inl i₁), .inr (.inl i₂) => decidable_of_iff (i₁ ≠ i₂) (by simp)
  | .inr (.inr j₁), .inr (.inr j₂) => decidable_of_iff (j₁ ≠ j₂) (by simp)
  | .inr (.inl i), .inr (.inr j) => decidable_of_iff (j.1 = i.1 + 2) (by simp)
  | .inr (.inr j), .inr (.inl i) => decidable_of_iff (j.1 = i.1 + 2) (by simp)

/-- Every internal vertex of $H_{xy}$ has degree $k$ for $k \ge 3$
(`hardness_results_updated.tex:42`). -/
theorem pcGadgetGraph_degree_internal {k : ℕ} (hk : 3 ≤ k) (w : PCGadgetInternal k) :
    (pcGadgetGraph k).degree (.inr w) = k := by
  rw [← (pcGadgetGraph k).card_neighborFinset_eq_degree]
  rcases w with i | j
  · let s₁ : Finset (PCGadgetVert k) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let s₂ : Finset (PCGadgetVert k) := (Finset.univ.erase i).map
      ⟨fun i' ↦ .inr (.inl i'), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
    let b₀ : PCGadgetVert k := .inr (.inr ⟨i.1 + 2, by omega⟩)
    have h12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
    have hdisj : Disjoint (s₁.disjUnion s₂ h12) {b₀} := by
      rw [Finset.disjoint_singleton_right]
      intro hb
      rcases Finset.mem_disjUnion.mp hb with h | h <;>
        rcases Finset.mem_map.mp h with ⟨_, _, h'⟩ <;> (dsimp only [b₀] at h'; cases h')
    have hnb : (pcGadgetGraph k).neighborFinset (.inr (.inl i)) =
        (s₁.disjUnion s₂ h12).disjUnion {b₀} hdisj := by
      ext v; rcases v with e | ⟨i' | j'⟩
      · simp [SimpleGraph.mem_neighborFinset, s₁, s₂, b₀]
      · simp only [SimpleGraph.mem_neighborFinset, pcGadgetGraph_adj_inr_inl_inr_inl,
          Finset.mem_disjUnion, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
          Finset.mem_singleton, true_and, and_true, s₁, s₂, b₀]
        refine ⟨fun h ↦ Or.inl (Or.inr ⟨i', h.symm, rfl⟩), ?_⟩
        rintro ((⟨_, h⟩ | ⟨_, ha, h⟩) | h)
        · cases h
        · cases h; exact ha.symm
        · cases h
      · simp only [SimpleGraph.mem_neighborFinset, pcGadgetGraph_adj_inr_inl_inr_inr,
          Finset.mem_disjUnion, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
          Finset.mem_singleton, true_and, and_true, s₁, s₂, b₀]
        refine ⟨fun h ↦ Or.inr (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h)), ?_⟩
        rintro ((⟨_, h⟩ | ⟨_, _, h⟩) | h)
        · cases h
        · cases h
        · exact congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
    rw [hnb, Finset.card_disjUnion, Finset.card_disjUnion, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]; omega
  · let sB : Finset (PCGadgetVert k) := (Finset.univ.erase j).map
      ⟨fun j' ↦ .inr (.inr j'), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
    let mate : PCGadgetVert k :=
      if hj : j.1 < 2 then .inl ⟨j.1, hj⟩ else .inr (.inl ⟨j.1 - 2, by omega⟩)
    have hnb : (pcGadgetGraph k).neighborFinset (.inr (.inr j)) =
        sB.disjUnion {mate} (by
          rw [Finset.disjoint_singleton_right]; intro hm
          rcases Finset.mem_map.mp hm with ⟨_, _, hj'⟩
          dsimp only [mate] at hj'; split_ifs at hj'; cases hj') := by
      ext v; rcases v with e | ⟨i' | j'⟩
      · simp only [SimpleGraph.mem_neighborFinset, pcGadgetGraph_adj_inr_inr_inl,
          Finset.mem_disjUnion, Finset.mem_map, Finset.mem_singleton, sB]
        refine ⟨fun h ↦ Or.inr (by
          dsimp only [mate]; simp only [show j.1 < 2 by omega, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext h)), ?_⟩
        rintro (⟨_, _, h⟩ | hm)
        · cases h
        · dsimp only [mate] at hm; split_ifs at hm; exact congrArg Fin.val (Sum.inl.inj hm)
      · simp only [SimpleGraph.mem_neighborFinset, pcGadgetGraph_adj_inr_inr_inr_inl,
          Finset.mem_disjUnion, Finset.mem_map, Finset.mem_singleton, sB]
        refine ⟨fun h ↦ Or.inr (by
          dsimp only [mate]; simp only [show ¬ (j.1 < 2) by omega, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))), ?_⟩
        rintro (⟨_, _, h⟩ | hm)
        · cases h
        · dsimp only [mate] at hm; split_ifs at hm
          have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj hm)); dsimp at this; omega
      · have hne : (.inr (.inr j') : PCGadgetVert k) ≠ mate := fun h ↦ by
          dsimp only [mate] at h; split_ifs at h; cases h
        simp only [SimpleGraph.mem_neighborFinset, pcGadgetGraph_adj_inr_inr_inr_inr,
          Finset.mem_disjUnion, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
          Finset.mem_singleton, and_true, hne, or_false, sB]
        exact ⟨fun h ↦ ⟨j', h.symm, rfl⟩, fun ⟨_, ha, h⟩ ↦ by cases h; exact ha.symm⟩
    rw [hnb, Finset.card_disjUnion, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]; omega

/-- Both endpoints $x, y$ of $H_{xy}$ have degree $k - 1$ for $k \ge 3$
(`hardness_results_updated.tex:42`). -/
theorem pcGadgetGraph_degree_endpoint {k : ℕ} (hk : 3 ≤ k) (e : Fin 2) :
    (pcGadgetGraph k).degree (.inl e) = k - 1 := by
  rw [← (pcGadgetGraph k).card_neighborFinset_eq_degree]
  let sA : Finset (PCGadgetVert k) := Finset.univ.map
    ⟨fun i ↦ .inr (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let b₀ : PCGadgetVert k := .inr (.inr ⟨e.1, by omega⟩)
  have hdisj : Disjoint sA {b₀} := by
    rw [Finset.disjoint_singleton_right]
    intro hb; rcases Finset.mem_map.mp hb with ⟨_, _, h⟩; dsimp only [b₀] at h; cases h
  have hnb : (pcGadgetGraph k).neighborFinset (.inl e) = sA.disjUnion {b₀} hdisj := by
    ext v; rcases v with e' | ⟨i | j⟩
    · simp [SimpleGraph.mem_neighborFinset, sA, b₀]
    · simp only [SimpleGraph.mem_neighborFinset, pcGadgetGraph_adj_inl_inr_inl,
        Finset.mem_disjUnion, Finset.mem_map, Finset.mem_univ, Finset.mem_singleton, true_and,
        sA, b₀]
      exact ⟨fun _ ↦ Or.inl ⟨i, rfl⟩, fun _ ↦ trivial⟩
    · simp only [SimpleGraph.mem_neighborFinset, pcGadgetGraph_adj_inl_inr_inr,
        Finset.mem_disjUnion, Finset.mem_map, Finset.mem_univ, Finset.mem_singleton, true_and,
        sA, b₀]
      refine ⟨fun h ↦ Or.inr (congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h.symm)), ?_⟩
      rintro (⟨_, h⟩ | h)
      · cases h
      · exact (congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))).symm
  rw [hnb, Finset.card_disjUnion, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton]; omega

end PCGadget

/-! ### Section 2: Reduction Graph $G'$ and Colorability Equivalence -/

section ReductionGraph

/-- Ordered edges `(x, y)` of `G` with `x < y` (`hardness_results_updated.tex:44-50`). -/
@[ext]
structure PCEdge {V : Type*} (G : SimpleGraph V) [LinearOrder V] where
  /-- Ordered pair `(x, y)` of endpoints. -/
  p : V × V
  /-- Ordering constraint `x < y`. -/
  lt : p.1 < p.2
  /-- Adjacency witness `G.Adj x y`. -/
  adj : G.Adj p.1 p.2

/-- Vertex type of the reduction graph $G'$ obtained by attaching one gadget $H_{xy}$ per
ordered edge of $G$ (`hardness_results_updated.tex:44-50`). -/
abbrev PCToKNBCVert {V : Type*} (G : SimpleGraph V) [LinearOrder V] (k : ℕ) :=
  V ⊕ (PCEdge G × PCGadgetInternal k)

/-- The reduction graph $G'$ (`hardness_results_updated.tex:44-50`, `3PC-3NBC.pdf`). -/
def pcToKNBCGraph {V : Type*} (G : SimpleGraph V) [LinearOrder V] (k : ℕ) :
    SimpleGraph (PCToKNBCVert G k) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (e, .inl _) => u = e.p.1 ∨ u = e.p.2
    | .inl u, .inr (e, .inr j) => (j.1 = 0 ∧ u = e.p.1) ∨ (j.1 = 1 ∧ u = e.p.2)
    | .inr (e, .inl _), .inl u => u = e.p.1 ∨ u = e.p.2
    | .inr (e, .inr j), .inl u => (j.1 = 0 ∧ u = e.p.1) ∨ (j.1 = 1 ∧ u = e.p.2)
    | .inr (e₁, w₁), .inr (e₂, w₂) => e₁ = e₂ ∧ (pcGadgetGraph k).Adj (.inr w₁) (.inr w₂)
  symm := ⟨fun x y h ↦ by
    rcases x with u | ⟨e₁, i₁ | j₁⟩ <;> rcases y with v | ⟨e₂, i₂ | j₂⟩ <;>
      first | exact G.adj_symm h | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | ⟨e, i | j⟩
    · exact G.loopless.irrefl u h
    · exact (pcGadgetGraph k).loopless.irrefl (.inr (.inl i)) h.2
    · exact (pcGadgetGraph k).loopless.irrefl (.inr (.inr j)) h.2⟩

/-- Definitional unfolding of adjacency in `pcToKNBCGraph`. -/
lemma pcToKNBCGraph_def {V : Type*} (G : SimpleGraph V) [LinearOrder V] (k : ℕ) :
    (pcToKNBCGraph G k).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr (e, .inl _) => u = e.p.1 ∨ u = e.p.2
      | .inl u, .inr (e, .inr j) => (j.1 = 0 ∧ u = e.p.1) ∨ (j.1 = 1 ∧ u = e.p.2)
      | .inr (e, .inl _), .inl u => u = e.p.1 ∨ u = e.p.2
      | .inr (e, .inr j), .inl u => (j.1 = 0 ∧ u = e.p.1) ∨ (j.1 = 1 ∧ u = e.p.2)
      | .inr (e₁, w₁), .inr (e₂, w₂) =>
          e₁ = e₂ ∧ (pcGadgetGraph k).Adj (.inr w₁) (.inr w₂) := by rfl

@[simp, grind =] lemma pcToKNBCGraph_adj_inl_inl {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (k : ℕ) (u v : V) : (pcToKNBCGraph G k).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl
@[simp, grind =] lemma pcToKNBCGraph_adj_inl_inr_inl {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (k : ℕ) (u : V) (e : PCEdge G) (i : Fin (k - 2)) :
    (pcToKNBCGraph G k).Adj (.inl u) (.inr (e, .inl i)) ↔ u = e.p.1 ∨ u = e.p.2 := Iff.rfl
@[simp, grind =] lemma pcToKNBCGraph_adj_inl_inr_inr {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (k : ℕ) (u : V) (e : PCEdge G) (j : Fin k) :
    (pcToKNBCGraph G k).Adj (.inl u) (.inr (e, .inr j)) ↔
      (j.1 = 0 ∧ u = e.p.1) ∨ (j.1 = 1 ∧ u = e.p.2) := Iff.rfl
@[simp, grind =] lemma pcToKNBCGraph_adj_inr_inl_inl {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (k : ℕ) (e : PCEdge G) (i : Fin (k - 2)) (u : V) :
    (pcToKNBCGraph G k).Adj (.inr (e, .inl i)) (.inl u) ↔ u = e.p.1 ∨ u = e.p.2 := Iff.rfl
@[simp, grind =] lemma pcToKNBCGraph_adj_inr_inr_inl {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (k : ℕ) (e : PCEdge G) (j : Fin k) (u : V) :
    (pcToKNBCGraph G k).Adj (.inr (e, .inr j)) (.inl u) ↔
      (j.1 = 0 ∧ u = e.p.1) ∨ (j.1 = 1 ∧ u = e.p.2) := Iff.rfl
@[simp, grind =] lemma pcToKNBCGraph_adj_inr_inr {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (k : ℕ) (e₁ e₂ : PCEdge G) (w₁ w₂ : PCGadgetInternal k) :
    (pcToKNBCGraph G k).Adj (.inr (e₁, w₁)) (.inr (e₂, w₂)) ↔
      e₁ = e₂ ∧ (pcGadgetGraph k).Adj (.inr w₁) (.inr w₂) := by
  rcases w₁ with i₁ | j₁ <;> rcases w₂ with i₂ | j₂ <;> rfl

/-- Decidable equality for ordered edges `PCEdge G`. -/
instance instDecidableEqPCEdge {V : Type*} (G : SimpleGraph V) [LinearOrder V] :
    DecidableEq (PCEdge G) := fun e₁ e₂ ↦
  decidable_of_iff (e₁.p = e₂.p) PCEdge.ext_iff.symm

/-- Decidable adjacency relation for `pcToKNBCGraph`. -/
instance instDecidableRelPCToKNBCGraphAdj {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : DecidableRel (pcToKNBCGraph G k).Adj := fun x y ↦
  match x, y with
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) (by simp)
  | .inl u, .inr (e, .inl _) => decidable_of_iff (u = e.p.1 ∨ u = e.p.2) (by simp)
  | .inl u, .inr (e, .inr j) =>
      decidable_of_iff ((j.1 = 0 ∧ u = e.p.1) ∨ (j.1 = 1 ∧ u = e.p.2)) (by simp)
  | .inr (e, .inl _), .inl u => decidable_of_iff (u = e.p.1 ∨ u = e.p.2) (by simp)
  | .inr (e, .inr j), .inl u =>
      decidable_of_iff ((j.1 = 0 ∧ u = e.p.1) ∨ (j.1 = 1 ∧ u = e.p.2)) (by simp)
  | .inr (e₁, w₁), .inr (e₂, w₂) =>
      decidable_of_iff (e₁ = e₂ ∧ (pcGadgetGraph k).Adj (.inr w₁) (.inr w₂)) (by simp)

/-- Classical finiteness for `PCEdge G` without requiring decidable graph adjacency. -/
noncomputable instance instFintypePCEdge {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : Fintype (PCEdge G) :=
  let _ := Classical.propDecidable
  Fintype.ofEquiv {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, fun e ↦ ⟨e.p, e.lt, e.adj⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

private def gadgetEmbed {V : Type*} [LinearOrder V] {G : SimpleGraph V} {k : ℕ}
    (e : PCEdge G) : PCGadgetVert k ↪ PCToKNBCVert G k where
  toFun | .inl 0 => .inl e.p.1 | .inl 1 => .inl e.p.2 | .inr w => .inr (e, w)
  inj' a b h := by
    rcases a with ea | wa <;> rcases b with eb | wb
    · fin_cases ea <;> fin_cases eb <;>
        first | rfl | exact False.elim (e.lt.ne (Sum.inl.inj h)) |
          exact False.elim (e.lt.ne (Sum.inl.inj h).symm)
    · fin_cases ea <;> cases h
    · fin_cases eb <;> cases h
    · cases h; rfl

private lemma pcToKNBCGraph_neighborFinset_inr {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (e : PCEdge G) (w : PCGadgetInternal k) :
    (pcToKNBCGraph G k).neighborFinset (.inr (e, w)) =
      ((pcGadgetGraph k).neighborFinset (.inr w)).map (gadgetEmbed e) := by
  ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map]
  rcases y with u | ⟨e', w'⟩
  · constructor
    · intro hadj; rcases w with i | j
      · rcases (pcToKNBCGraph_adj_inr_inl_inl G k e i u).mp hadj with rfl | rfl <;>
          [exact ⟨.inl 0, by simp, rfl⟩; exact ⟨.inl 1, by simp, rfl⟩]
      · rcases (pcToKNBCGraph_adj_inr_inr_inl G k e j u).mp hadj with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
          [exact ⟨.inl 0, by simp [h], rfl⟩; exact ⟨.inl 1, by simp [h], rfl⟩]
    · rintro ⟨x, hx, hxy⟩; rcases x with ex | wx
      · fin_cases ex <;> (cases hxy; rcases w with i | j <;> simp at hx ⊢; simp [hx.symm])
      · cases hxy
  · constructor
    · intro hadj
      rcases (pcToKNBCGraph_adj_inr_inr G k e e' w w').mp hadj with ⟨rfl, hadj'⟩
      exact ⟨.inr w', hadj', rfl⟩
    · rintro ⟨x, hx, hxy⟩; rcases x with ex | wx
      · fin_cases ex <;> cases hxy
      · simp only [gadgetEmbed] at hxy
        cases hxy
        exact (pcToKNBCGraph_adj_inr_inr G k e e w w').mpr ⟨rfl, hx⟩

/-- Backward direction of `\label{the:knbcHardness}` (`hardness_results_updated.tex:110-120`):
if $G'$ admits a $k$-NBC ($k \ge 3$), then $G$ is properly $k$-colorable. -/
theorem pcToKNBCGraph_colorable_of_admitsKNBC {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hAdm : AdmitsKNBC (pcToKNBCGraph G k) k) :
    G.Colorable k := by
  classical
  rw [admitsKNBC_iff] at hAdm
  obtain ⟨c, hc⟩ := hAdm
  refine ⟨SimpleGraph.Coloring.mk (fun u ↦ c (.inl u)) fun {u v} huv heq ↦ ?_⟩
  have hpair : ∀ e : PCEdge G, c (.inl e.p.1) ≠ c (.inl e.p.2) := fun e hce ↦ by
    let v₀ : PCToKNBCVert G k := .inr (e, .inl ⟨0, by omega⟩)
    have hdeg : (pcToKNBCGraph G k).degree v₀ = k := by
      rw [← (pcToKNBCGraph G k).card_neighborFinset_eq_degree, pcToKNBCGraph_neighborFinset_inr,
        Finset.card_map, (pcGadgetGraph k).card_neighborFinset_eq_degree,
        pcGadgetGraph_degree_internal hk]
    have hmul := mul_colorNeighborCount_eq_degree hc v₀ (c (.inl e.p.1))
    rw [hdeg] at hmul
    have hcnt1 : colorNeighborCount (pcToKNBCGraph G k) c (c (.inl e.p.1)) v₀ = 1 := by
      have : 0 < k := by omega
      nlinarith
    have hsub : {.inl e.p.1, .inl e.p.2} ⊆
        ((pcToKNBCGraph G k).neighborFinset v₀).filter fun y ↦ c y = c (.inl e.p.1) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, v₀]
      rcases hy with rfl | rfl <;> [exact ⟨by simp, rfl⟩; exact ⟨by simp, hce.symm⟩]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair fun h ↦ e.lt.ne (Sum.inl.inj h),
      ← colorNeighborCount_eq_card_filter, hcnt1] at hle
    omega
  rcases lt_or_gt_of_ne (G.ne_of_adj huv) with hlt | hlt
  · exact hpair ⟨(u, v), hlt, huv⟩ heq
  · exact hpair ⟨(v, u), hlt, G.adj_symm huv⟩ heq.symm

private noncomputable def edgeColorPerm {V : Type*} {G : SimpleGraph V} [LinearOrder V]
    {k : ℕ} (hk : 3 ≤ k) (col : G.Coloring (Fin k)) (e : PCEdge G) (j : Fin k) : Fin k :=
  let rem : Finset (Fin k) := Finset.univ \ {col e.p.1, col e.p.2}
  have hcard : rem.card = k - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair (col.valid e.adj)]
  if hj0 : j.1 = 0 then col e.p.1
  else if hj1 : j.1 = 1 then col e.p.2
  else rem.orderEmbOfFin hcard ⟨j.1 - 2, by omega⟩

private lemma edgeColorPerm_zero {V : Type*} {G : SimpleGraph V} [LinearOrder V]
    {k : ℕ} (hk : 3 ≤ k) (col : G.Coloring (Fin k)) (e : PCEdge G) :
    edgeColorPerm hk col e ⟨0, by omega⟩ = col e.p.1 := by simp [edgeColorPerm]

private lemma edgeColorPerm_one {V : Type*} {G : SimpleGraph V} [LinearOrder V]
    {k : ℕ} (hk : 3 ≤ k) (col : G.Coloring (Fin k)) (e : PCEdge G) :
    edgeColorPerm hk col e ⟨1, by omega⟩ = col e.p.2 := by simp [edgeColorPerm]

private lemma edgeColorPerm_mem_rem {V : Type*} {G : SimpleGraph V} [LinearOrder V]
    {k : ℕ} (hk : 3 ≤ k) (col : G.Coloring (Fin k)) (e : PCEdge G)
    {j : Fin k} (hj : 2 ≤ j.1) :
    edgeColorPerm hk col e j ∈ (Finset.univ \ {col e.p.1, col e.p.2} : Finset (Fin k)) := by
  dsimp only [edgeColorPerm]
  simp only [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega, ↓reduceDIte]
  exact Finset.orderEmbOfFin_mem _ _ _

private lemma edgeColorPerm_injective {V : Type*} {G : SimpleGraph V} [LinearOrder V]
    {k : ℕ} (hk : 3 ≤ k) (col : G.Coloring (Fin k)) (e : PCEdge G) :
    Function.Injective (edgeColorPerm hk col e) := by
  have hmem_ne : ∀ j : Fin k, 2 ≤ j.1 →
      edgeColorPerm hk col e j ≠ col e.p.1 ∧ edgeColorPerm hk col e j ≠ col e.p.2 := by
    intro j hj
    have hm := edgeColorPerm_mem_rem hk col e hj
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm
    exact ⟨fun h ↦ hm.2 (Or.inl h), fun h ↦ hm.2 (Or.inr h)⟩
  have hk0 : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
  have hk1 : 1 < k := Nat.lt_of_lt_of_le (by decide) hk
  intro j₁ j₂ heq
  by_cases h1 : j₁.1 < 2 <;> by_cases h2 : j₂.1 < 2
  · by_cases ha : j₁.1 = 0 <;> by_cases hb : j₂.1 = 0
    · exact Fin.ext (by omega)
    · rw [show j₁ = ⟨0, hk0⟩ from Fin.ext ha, show j₂ = ⟨1, hk1⟩ from Fin.ext (by dsimp; omega),
        edgeColorPerm_zero, edgeColorPerm_one] at heq; exact False.elim (col.valid e.adj heq)
    · rw [show j₁ = ⟨1, hk1⟩ from Fin.ext (by dsimp; omega), show j₂ = ⟨0, hk0⟩ from Fin.ext hb,
        edgeColorPerm_one, edgeColorPerm_zero] at heq; exact False.elim (col.valid e.adj heq.symm)
    · exact Fin.ext (by omega)
  · exfalso; have hm := hmem_ne j₂ (by omega); by_cases ha : j₁.1 = 0
    · rw [show j₁ = ⟨0, hk0⟩ from Fin.ext ha, edgeColorPerm_zero] at heq; exact hm.1 heq.symm
    · rw [show j₁ = ⟨1, hk1⟩ from Fin.ext (by dsimp; omega), edgeColorPerm_one] at heq
      exact hm.2 heq.symm
  · exfalso; have hm := hmem_ne j₁ (by omega); by_cases hb : j₂.1 = 0
    · rw [show j₂ = ⟨0, hk0⟩ from Fin.ext hb, edgeColorPerm_zero] at heq; exact hm.1 heq
    · rw [show j₂ = ⟨1, hk1⟩ from Fin.ext (by dsimp; omega), edgeColorPerm_one] at heq
      exact hm.2 heq
  · dsimp only [edgeColorPerm] at heq
    simp only [show j₁.1 ≠ 0 by omega, show j₂.1 ≠ 0 by omega, show j₁.1 ≠ 1 by omega,
      show j₂.1 ≠ 1 by omega, ↓reduceDIte] at heq
    have hv := congrArg Fin.val ((Finset.orderEmbOfFin _ _).injective heq)
    dsimp at hv; exact Fin.ext (by omega)

private lemma edgeColorPerm_bijective {V : Type*} {G : SimpleGraph V} [LinearOrder V]
    {k : ℕ} (hk : 3 ≤ k) (col : G.Coloring (Fin k)) (e : PCEdge G) :
    Function.Bijective (edgeColorPerm hk col e) :=
  ⟨edgeColorPerm_injective hk col e,
    Finite.injective_iff_surjective.mp (edgeColorPerm_injective hk col e)⟩

private def mkPCEdge {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (u v : V) (huv : G.Adj u v) : PCEdge G :=
  if hlt : u < v then ⟨(u, v), hlt, huv⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) (G.ne_of_adj huv).symm, G.adj_symm huv⟩

private lemma mkPCEdge_endpoints {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (u v : V) (huv : G.Adj u v) :
    ((mkPCEdge u v huv).p.1 = u ∧ (mkPCEdge u v huv).p.2 = v) ∨
      ((mkPCEdge u v huv).p.1 = v ∧ (mkPCEdge u v huv).p.2 = u) := by
  dsimp only [mkPCEdge]; split_ifs <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]

private lemma mkPCEdge_eq_of_eq {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (u v : V) (huv : G.Adj u v) (e : PCEdge G)
    (h1 : (u = e.p.1 ∧ v = e.p.2) ∨ (u = e.p.2 ∧ v = e.p.1)) :
    mkPCEdge u v huv = e := by
  apply PCEdge.ext
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [mkPCEdge]; split_ifs with hlt
    · rfl
    · exact False.elim (hlt e.lt)
  · dsimp only [mkPCEdge]; split_ifs with hlt
    · exact False.elim ((lt_asymm e.lt) hlt)
    · rfl

private noncomputable def pcInlNeighborChoice {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {k : ℕ} (hk : 3 ≤ k) (col : G.Coloring (Fin k)) (u : V) (r : Fin k)
    (v : V) (huv : G.Adj u v) : PCToKNBCVert G k :=
  let e := mkPCEdge u v huv
  if r = col v then .inl v
  else if r = col u then .inr (e, .inr (if u < v then ⟨0, by omega⟩ else ⟨1, by omega⟩))
  else .inr (e, .inl ⟨(Classical.choose ((edgeColorPerm_bijective hk col e).2 r)).1 - 2, by omega⟩)

/-- Forward direction of `\label{the:knbcHardness}` (`hardness_results_updated.tex:79-106`):
if $G$ is properly $k$-colorable ($k \ge 3$), then $G'$ admits a $k$-NBC. -/
theorem admitsKNBC_pcToKNBCGraph_of_colorable {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hCol : G.Colorable k) :
    AdmitsKNBC (pcToKNBCGraph G k) k := by
  classical
  obtain ⟨col⟩ := hCol
  let c : PCToKNBCVert G k → Fin k := fun
    | .inl u => col u
    | .inr (e, .inl i) => edgeColorPerm hk col e ⟨i.1 + 2, by omega⟩
    | .inr (e, .inr j) => edgeColorPerm hk col e j
  rw [admitsKNBC_iff]
  refine ⟨c, (isKNBC_iff _).mpr fun x r₁ r₂ ↦ ?_⟩
  rcases x with u | ⟨e, w⟩
  · have hcnt : ∀ r : Fin k,
        colorNeighborCount (pcToKNBCGraph G k) c r (.inl u) = G.degree u := fun r ↦ by
      rw [colorNeighborCount_eq_card_filter, ← G.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij
        (fun v hv ↦ pcInlNeighborChoice hk col u r v ((G.mem_neighborFinset u v).mp hv))
        ?_ ?_ ?_
      · intro v hv
        have huv := (G.mem_neighborFinset u v).mp hv
        have he_end := mkPCEdge_endpoints u v huv
        dsimp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, pcInlNeighborChoice]
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        by_cases hrv : r = col v
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hrv)]; exact ⟨by simp [huv], hrv.symm⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hrv)]
          by_cases hru : r = col u
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hru)]
            by_cases hlt : u < v
            · have he1 : (mkPCEdge u v huv).p.1 = u := by simp [mkPCEdge, hlt]
              refine ⟨by simp [hlt, he1], ?_⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
              simp [c, edgeColorPerm_zero, he1, hru]
            · have he2 : (mkPCEdge u v huv).p.2 = u := by simp [mkPCEdge, hlt]
              refine ⟨by simp [hlt, he2], ?_⟩
              rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
              simp [c, edgeColorPerm_one, he2, hru]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hru)]
            let e := mkPCEdge u v huv
            let t := Classical.choose ((edgeColorPerm_bijective hk col e).2 r)
            have ht : edgeColorPerm hk col e t = r :=
              Classical.choose_spec ((edgeColorPerm_bijective hk col e).2 r)
            have hk0 : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
            have hk1 : 1 < k := Nat.lt_of_lt_of_le (by decide) hk
            have ht0 : t.1 ≠ 0 := fun h0 ↦ by
              rw [show t = ⟨0, hk0⟩ from Fin.ext h0, edgeColorPerm_zero] at ht
              rcases he_end with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                [exact hru (ht.symm.trans (congrArg col h1));
                 exact hrv (ht.symm.trans (congrArg col h1))]
            have ht1 : t.1 ≠ 1 := fun h1 ↦ by
              rw [show t = ⟨1, hk1⟩ from Fin.ext h1, edgeColorPerm_one] at ht
              rcases he_end with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
                [exact hrv (ht.symm.trans (congrArg col h2));
                 exact hru (ht.symm.trans (congrArg col h2))]
            refine ⟨he_end.elim (fun ⟨h1, _⟩ ↦ Or.inl h1.symm)
              (fun ⟨_, h2⟩ ↦ Or.inr h2.symm), ?_⟩
            have ht_eq : (⟨t.1 - 2 + 2, by omega⟩ : Fin k) = t := Fin.ext (by dsimp; omega)
            change edgeColorPerm hk col e ⟨t.1 - 2 + 2, by omega⟩ = r
            rw [ht_eq, ht]
      · intro v₁ hv₁ v₂ hv₂ heq
        have huv₁ := (G.mem_neighborFinset u v₁).mp hv₁
        have huv₂ := (G.mem_neighborFinset u v₂).mp hv₂
        dsimp only [pcInlNeighborChoice] at heq
        by_cases h1 : r = col v₁ <;> by_cases h2 : r = col v₂
        · simp only [eq_true h1, eq_true h2, ite_true] at heq; exact Sum.inl.inj heq
        · simp only [eq_true h1, eq_false h2, ite_true, ite_false] at heq; split_ifs at heq
        · simp only [eq_false h1, eq_true h2, ite_true, ite_false] at heq; split_ifs at heq
        · simp only [eq_false h1, eq_false h2, ite_false] at heq
          have he_eq : mkPCEdge u v₁ huv₁ = mkPCEdge u v₂ huv₂ := by
            by_cases h3 : r = col u <;>
              [simp only [eq_true h3, ite_true] at heq;
               simp only [eq_false h3, ite_false] at heq] <;>
              exact (Prod.ext_iff.mp (Sum.inr.inj heq)).1
          have h1 := mkPCEdge_endpoints u v₁ huv₁
          have h2 := mkPCEdge_endpoints u v₂ huv₂
          rw [he_eq] at h1
          have hne2 := G.ne_of_adj huv₂
          rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
          · exact hv1.symm.trans hv2
          · exact False.elim (hne2 (hu1.symm.trans hu2))
          · exact False.elim (hne2 (hv1.symm.trans hv2))
          · exact hu1.symm.trans hu2
      · intro y hy
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        rcases hy with ⟨hadj, hcy⟩
        rcases y with v | ⟨e, w⟩
        · have hv := (G.mem_neighborFinset u v).mpr ((pcToKNBCGraph_adj_inl_inl G k u v).mp hadj)
          exact ⟨v, hv, by simp [pcInlNeighborChoice, c, hcy.symm]⟩
        · rcases w with i | j
          · have hspec : ∃ v : V, G.Adj u v ∧
                ((u = e.p.1 ∧ v = e.p.2) ∨ (u = e.p.2 ∧ v = e.p.1)) := by
              rcases (pcToKNBCGraph_adj_inl_inr_inl G k u e i).mp hadj with rfl | rfl
              · exact ⟨e.p.2, e.adj, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨e.p.1, G.adj_symm e.adj, Or.inr ⟨rfl, rfl⟩⟩
            rcases hspec with ⟨v, huv, hpair⟩
            have he_eq := mkPCEdge_eq_of_eq u v huv e hpair
            have hm := edgeColorPerm_mem_rem hk col e
              (show 2 ≤ (⟨i.1 + 2, by omega⟩ : Fin k).1 by dsimp; omega)
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hm
            have hne_u : r ≠ col u := fun h ↦ by
              dsimp only [c] at hcy
              rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                [exact hm.2 (Or.inl (hcy.trans h)); exact hm.2 (Or.inr (hcy.trans h))]
            have hne_v : r ≠ col v := fun h ↦ by
              dsimp only [c] at hcy
              rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                [exact hm.2 (Or.inr (hcy.trans h)); exact hm.2 (Or.inl (hcy.trans h))]
            refine ⟨v, (G.mem_neighborFinset u v).mpr huv, ?_⟩
            have ht : Classical.choose ((edgeColorPerm_bijective hk col (mkPCEdge u v huv)).2 r) =
                ⟨i.1 + 2, by omega⟩ := by
              apply edgeColorPerm_injective hk col (mkPCEdge u v huv)
              exact (Classical.choose_spec
                ((edgeColorPerm_bijective hk col (mkPCEdge u v huv)).2 r)).trans
                (by rw [he_eq, ← hcy])
            dsimp only [pcInlNeighborChoice]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne_v),
              ite_eq_right_of_eq_false _ _ (eq_false hne_u)]
            refine congrArg Sum.inr (Prod.ext he_eq (congrArg Sum.inl (Fin.ext ?_)))
            dsimp only; rw [ht]; dsimp; omega
          · have hcond : ∃ v : V, G.Adj u v ∧
                ((u = e.p.1 ∧ v = e.p.2 ∧ j.1 = 0 ∧ u < v) ∨
                 (u = e.p.2 ∧ v = e.p.1 ∧ j.1 = 1 ∧ ¬ (u < v))) := by
              rcases (pcToKNBCGraph_adj_inl_inr_inr G k u e j).mp hadj with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
              · exact ⟨e.p.2, e.adj, Or.inl ⟨rfl, rfl, h0, e.lt⟩⟩
              · exact ⟨e.p.1, G.adj_symm e.adj, Or.inr ⟨rfl, rfl, h1, lt_asymm e.lt⟩⟩
            rcases hcond with ⟨v, huv, hcnd⟩
            have he_eq := mkPCEdge_eq_of_eq u v huv e (hcnd.elim
              (fun ⟨h1, h2, _⟩ ↦ Or.inl ⟨h1, h2⟩) (fun ⟨h1, h2, _⟩ ↦ Or.inr ⟨h1, h2⟩))
            have hk0 : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
            have hk1 : 1 < k := Nat.lt_of_lt_of_le (by decide) hk
            have hru : r = col u := by
              dsimp only [c] at hcy
              rcases hcnd with ⟨rfl, _, hj0, _⟩ | ⟨rfl, _, hj1, _⟩
              · rw [show j = ⟨0, hk0⟩ from Fin.ext hj0, edgeColorPerm_zero] at hcy; exact hcy.symm
              · rw [show j = ⟨1, hk1⟩ from Fin.ext hj1, edgeColorPerm_one] at hcy; exact hcy.symm
            have hne_v : r ≠ col v := hru ▸ col.valid huv
            refine ⟨v, (G.mem_neighborFinset u v).mpr huv, ?_⟩
            dsimp only [pcInlNeighborChoice]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne_v),
              ite_eq_left_of_eq_true _ _ (eq_true hru), he_eq]
            refine congrArg Sum.inr (Prod.ext rfl (congrArg Sum.inr ?_))
            rcases hcnd with ⟨_, _, hj0, hlt⟩ | ⟨_, _, hj1, hnlt⟩
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact Fin.ext hj0.symm
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt)]; exact Fin.ext hj1.symm
    rw [hcnt r₁, hcnt r₂]
  · have hcnt : ∀ r : Fin k, colorNeighborCount (pcToKNBCGraph G k) c r (.inr (e, w)) = 1 := by
      intro r
      rw [colorNeighborCount_eq_card_filter, pcToKNBCGraph_neighborFinset_inr, Finset.filter_map,
        Finset.card_map]
      obtain ⟨t, ht⟩ := (edgeColorPerm_bijective hk col e).2 r
      let target : PCGadgetVert k := match w with
        | .inl i =>
          if t.1 = 0 then .inl 0 else if t.1 = 1 then .inl 1
          else .inr (if t.1 = i.1 + 2 then .inr t else .inl ⟨t.1 - 2, by omega⟩)
        | .inr j =>
          if t = j then
            if j.1 = 0 then .inl 0 else if j.1 = 1 then .inl 1
            else .inr (.inl ⟨j.1 - 2, by omega⟩)
          else .inr (.inr t)
      have hce : ∀ z : PCGadgetVert k, c (gadgetEmbed e z) = r ↔
          (match z with
            | .inl 0 => (⟨0, by omega⟩ : Fin k) | .inl 1 => ⟨1, by omega⟩
            | .inr (.inl i) => ⟨i.1 + 2, by omega⟩ | .inr (.inr j) => j) = t := fun z ↦ by
        have hz : c (gadgetEmbed e z) = edgeColorPerm hk col e (match z with
            | .inl 0 => ⟨0, by omega⟩ | .inl 1 => ⟨1, by omega⟩
            | .inr (.inl i) => ⟨i.1 + 2, by omega⟩ | .inr (.inr j) => j) := by
          rcases z with ez | ⟨iz | jz⟩
          · fin_cases ez
            · exact (edgeColorPerm_zero hk col e).symm
            · exact (edgeColorPerm_one hk col e).symm
          · rfl
          · rfl
        rw [hz, ← ht]; exact (edgeColorPerm_injective hk col e).eq_iff
      have htarget : target ∈ (pcGadgetGraph k).neighborFinset (.inr w) := by
        rw [SimpleGraph.mem_neighborFinset]
        rcases w with i | j <;> dsimp only [target] <;> split_ifs <;>
          simp only [pcGadgetGraph_adj_inr_inl_inl, pcGadgetGraph_adj_inr_inl_inr_inl,
            pcGadgetGraph_adj_inr_inl_inr_inr, pcGadgetGraph_adj_inr_inr_inl,
            pcGadgetGraph_adj_inr_inr_inr_inl, pcGadgetGraph_adj_inr_inr_inr_inr,
            Fin.ext_iff, ne_eq] at * <;>
          omega
      have hflt : ((pcGadgetGraph k).neighborFinset (.inr w)).filter
          (fun x ↦ c (gadgetEmbed e x) = r) = {target} := by
        ext x; rw [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hx, hcx⟩ ↦ ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborFinset] at hx; rw [hce x] at hcx
          rcases w with i | j <;> rcases x with ex | ⟨ix | jx⟩ <;> try (fin_cases ex)
          all_goals
            simp only [pcGadgetGraph_adj_inr_inl_inl, pcGadgetGraph_adj_inr_inl_inr_inl,
              pcGadgetGraph_adj_inr_inl_inr_inr, pcGadgetGraph_adj_inr_inr_inl,
              pcGadgetGraph_adj_inr_inr_inr_inl, pcGadgetGraph_adj_inr_inr_inr_inr] at hx
            dsimp only [target]; split_ifs <;>
              simp only [Fin.ext_iff] at * <;>
              first | rfl | (congr 1; congr 1; apply Fin.ext; (try dsimp); omega) |
                exact False.elim (by (try dsimp at *); omega)
        · rintro rfl; refine ⟨htarget, (hce target).mpr (Fin.ext ?_)⟩
          rcases w with i | j <;> dsimp only [target] <;> split_ifs <;>
            simp only [Fin.ext_iff] at * <;> omega
      rw [show (((pcGadgetGraph k).neighborFinset (.inr w)).filter
          ((fun y ↦ c y = r) ∘ ⇑(gadgetEmbed e))) =
          ((pcGadgetGraph k).neighborFinset (.inr w)).filter
            (fun x ↦ c (gadgetEmbed e x) = r) from by ext x; simp,
        hflt, Finset.card_singleton]
    rw [hcnt r₁, hcnt r₂]

/-- Equivalence (`\label{the:knbcHardness}`, `hardness_results_updated.tex:75`):
for every $k \ge 3$ and finite ordered graph $G$, $G'$ admits a $k$-NBC if and only if $G$ is
$k$-colorable. -/
theorem admitsKNBC_pcToKNBCGraph_iff {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) :
    AdmitsKNBC (pcToKNBCGraph G k) k ↔ G.Colorable k :=
  ⟨pcToKNBCGraph_colorable_of_admitsKNBC hk, admitsKNBC_pcToKNBCGraph_of_colorable hk⟩

/-- Figure `3PC-3NBC.pdf` (`hardness_results_updated.tex:51, 124-129`): the 5-cycle $C_5$
admits a proper 3-coloring. -/
theorem cycle5_colorable_three : (SimpleGraph.cycleGraph 5).Colorable 3 := by
  let c : Fin 5 → Fin 3 := fun i ↦
    if i.1 = 0 ∨ i.1 = 3 then 0 else if i.1 = 1 ∨ i.1 = 4 then 1 else 2
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩
  have hdec : ∀ a b : Fin 5, a - b = 1 ∨ b - a = 1 → c a ≠ c b := by decide
  exact hdec u v (SimpleGraph.cycleGraph_adj.mp huv)

/-- Figure `3PC-3NBC.pdf` (`hardness_results_updated.tex:51, 124-129`): the reduction graph
$C_5'$ constructed from $C_5$ admits a 3-NBC. -/
theorem admitsKNBC_pcToKNBCGraph_cycle5 :
    AdmitsKNBC (pcToKNBCGraph (SimpleGraph.cycleGraph 5) 3) 3 :=
  (admitsKNBC_pcToKNBCGraph_iff (SimpleGraph.cycleGraph 5) le_rfl).mpr
    cycle5_colorable_three

end ReductionGraph

end Papers.arxiv_2509_06003
