module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, Erin Meger, "Cops and
   Robbers on Graphs with Path Constraints", arXiv:2509.10941v1,
   https://arxiv.org/abs/2509.10941v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle
public import PaperLib.Combinatorics.SimpleGraph.CopNumber
public import PaperLib.Combinatorics.SimpleGraph.FlowSeparability
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases

/-!
# Definitions and Canonical Bridges for `arXiv:2509.10941`

Core graph definitions, canonical bridges, and open conjectures from Alexander Clow and Erin Meger,
*Cops and Robbers on Graphs with Path Constraints* (`arXiv:2509.10941`):

- Forbidden induced subgraphs on canonical `Mathlib`/`PaperLib` carriers:
  `clawGraph` (`completeBipartiteGraph (Fin 1) (Fin 3)`), `butterflyGraph`
  (`SimpleGraph.bowtieGraph`), and `eGraph` (the 6-vertex tree $S_{1,2,2}$ obtained by subdividing
  two edges of the claw).
- Section 2 definitions: $(k, t, S)$-flails (`IsFlail`), $\frac{1}{3}$-saturation of paths
  (`IsOneThirdSaturating`), and the clique substitution graph (`cliqueSubstitution`).
- Cop-moves-first game bridge (`CopFirstCaptures`) showing equivalence with
  `PaperLib`'s `SimpleGraph.IsWinningCopConfig` and `SimpleGraph.copNumber`.
- Induced path sequence helpers (`IsInducedPathSeq`) and ceiling arithmetic lemmas.
- Conjectures and open problems from Sections 1 and 6 (`SivaramanConjecture`,
  `LinearLowerInPathLengthConjecture`, `PathClawLowerBoundConjecture`,
  `PathFreeLowerBoundProblem`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2509_10941

/-! ### 1. Forbidden Small Graphs: Claw, Butterfly, and `E` -/

section SmallGraphs

/-- The claw graph $K_{1,3}$, represented via Mathlib's `completeBipartiteGraph (Fin 1) (Fin 3)`. -/
abbrev clawGraph : SimpleGraph (Fin 1 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 1) (Fin 3)

/-- The butterfly graph (two triangles sharing a vertex), represented via `PaperLib`'s
`SimpleGraph.bowtieGraph`. -/
abbrev butterflyGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.bowtieGraph

/-- The $\E$ graph on `Fin 6`: obtained by subdividing two edges of the claw $K_{1,3}$.
Vertex `0` is the center of degree `3`, with arms `0 - 1 - 2`, `0 - 3 - 4`, and `0 - 5`. -/
def eGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 5)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 5)) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Definitional expansion of `eGraph.Adj`. -/
theorem eGraph_adj_def (u v : Fin 6) :
    eGraph.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 5)) ∨
       (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 5)) ∨
       (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
       (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) := propext .rfl

@[simp]
theorem eGraph_adj_iff (u v : Fin 6) :
    eGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 5)) ∨
      (v = 0 ∧ (u = 1 ∨ u = 3 ∨ u = 5)) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := .rfl

instance instDecidableRelEGraphAdj : DecidableRel eGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (eGraph_adj_iff u v).symm

/-- A graph is induced-`clawGraph`-free if and only if no vertex has three pairwise nonadjacent
neighbors (`SimpleGraph.IsClawFree`). -/
theorem isClawFree_iff_isInducedSubgraphFree_claw {V : Type*} (G : SimpleGraph V) :
    G.IsClawFree ↔ G.IsInducedSubgraphFree clawGraph := by
  rw [SimpleGraph.isClawFree_iff, SimpleGraph.isInducedSubgraphFree_iff]
  constructor
  · intro hcf
    refine ⟨fun emb ↦ ?_⟩
    let c : V := emb (Sum.inl 0)
    let x₀ : V := emb (Sum.inr 0)
    let x₁ : V := emb (Sum.inr 1)
    let x₂ : V := emb (Sum.inr 2)
    have h01 : x₀ ≠ x₁ := fun h ↦ by have := emb.injective h; simp at this
    have h02 : x₀ ≠ x₂ := fun h ↦ by have := emb.injective h; simp at this
    have h12 : x₁ ≠ x₂ := fun h ↦ by have := emb.injective h; simp at this
    classical
    let t : Finset V := {x₀, x₁, x₂}
    have hsub : (t : Set V) ⊆ G.neighborSet c := by
      intro w hw
      simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact emb.map_rel_iff.mpr (by simp [clawGraph])
      · exact emb.map_rel_iff.mpr (by simp [clawGraph])
      · exact emb.map_rel_iff.mpr (by simp [clawGraph])
    have hind : G.IsNIndepSet 3 t := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab hadj
        simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact hab rfl
        · exact (by simp [clawGraph] : ¬ clawGraph.Adj (Sum.inr 0) (Sum.inr 1))
            (emb.map_rel_iff.mp hadj)
        · exact (by simp [clawGraph] : ¬ clawGraph.Adj (Sum.inr 0) (Sum.inr 2))
            (emb.map_rel_iff.mp hadj)
        · exact (by simp [clawGraph] : ¬ clawGraph.Adj (Sum.inr 1) (Sum.inr 0))
            (emb.map_rel_iff.mp hadj)
        · exact hab rfl
        · exact (by simp [clawGraph] : ¬ clawGraph.Adj (Sum.inr 1) (Sum.inr 2))
            (emb.map_rel_iff.mp hadj)
        · exact (by simp [clawGraph] : ¬ clawGraph.Adj (Sum.inr 2) (Sum.inr 0))
            (emb.map_rel_iff.mp hadj)
        · exact (by simp [clawGraph] : ¬ clawGraph.Adj (Sum.inr 2) (Sum.inr 1))
            (emb.map_rel_iff.mp hadj)
        · exact hab rfl
      · simp [t, h01, h02, h12]
    exact hcf c t hsub hind
  · intro hfree v t ht hnt
    classical
    obtain ⟨x₀, x₁, x₂, h01, h02, h12, hteq⟩ := Finset.card_eq_three.mp hnt.2
    have hx₀ : x₀ ∈ t := by simp [hteq]
    have hx₁ : x₁ ∈ t := by simp [hteq]
    have hx₂ : x₂ ∈ t := by simp [hteq]
    have hvx₀ : G.Adj v x₀ := ht hx₀
    have hvx₁ : G.Adj v x₁ := ht hx₁
    have hvx₂ : G.Adj v x₂ := ht hx₂
    have hna01 : ¬ G.Adj x₀ x₁ := hnt.1 hx₀ hx₁ h01
    have hna02 : ¬ G.Adj x₀ x₂ := hnt.1 hx₀ hx₂ h02
    have hna12 : ¬ G.Adj x₁ x₂ := hnt.1 hx₁ hx₂ h12
    let f : Fin 1 ⊕ Fin 3 → V := fun z ↦
      match z with
      | Sum.inl _ => v
      | Sum.inr ⟨0, _⟩ => x₀
      | Sum.inr ⟨1, _⟩ => x₁
      | Sum.inr ⟨2, _⟩ => x₂
    have hf_inj : Function.Injective f := by
      intro a b hab
      rcases a with a | a <;> rcases b with b | b
      · fin_cases a; fin_cases b; rfl
      · fin_cases a; fin_cases b
        · exact (hvx₀.ne hab).elim
        · exact (hvx₁.ne hab).elim
        · exact (hvx₂.ne hab).elim
      · fin_cases a <;> fin_cases b
        · exact (hvx₀.ne hab.symm).elim
        · exact (hvx₁.ne hab.symm).elim
        · exact (hvx₂.ne hab.symm).elim
      · fin_cases a <;> fin_cases b <;>
          first | rfl | exact (h01 hab).elim | exact (h02 hab).elim | exact (h12 hab).elim |
            exact (h01 hab.symm).elim | exact (h02 hab.symm).elim | exact (h12 hab.symm).elim
    refine hfree.false ⟨⟨f, hf_inj⟩, ?_⟩
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b; simp [f, clawGraph]
    · fin_cases a; fin_cases b <;> simp [f, clawGraph, hvx₀, hvx₁, hvx₂]
    · fin_cases a <;> fin_cases b <;> simp [f, clawGraph, hvx₀.symm, hvx₁.symm, hvx₂.symm]
    · have hna10 : ¬ G.Adj x₁ x₀ := fun h ↦ hna01 h.symm
      have hna20 : ¬ G.Adj x₂ x₀ := fun h ↦ hna02 h.symm
      have hna21 : ¬ G.Adj x₂ x₁ := fun h ↦ hna12 h.symm
      fin_cases a <;> fin_cases b <;>
        simp [f, clawGraph, hna01, hna02, hna12, hna10, hna20, hna21]

/-- Direct criterion for `G.IsInducedSubgraphFree clawGraph`: if a vertex `c` is adjacent to
three pairwise nonadjacent vertices `a, b, d` (all distinct), then `G` is not claw-free. -/
theorem not_isInducedSubgraphFree_claw {V : Type*} {G : SimpleGraph V}
    {c a b d : V} (hca : G.Adj c a) (hcb : G.Adj c b) (hcd : G.Adj c d)
    (hab : ¬ G.Adj a b) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d)
    (hne_ab : a ≠ b) (hne_ad : a ≠ d) (hne_bd : b ≠ d) :
    ¬ G.IsInducedSubgraphFree clawGraph := by
  rw [← isClawFree_iff_isInducedSubgraphFree_claw, SimpleGraph.isClawFree_iff]
  intro hcf
  classical
  let t : Finset V := {a, b, d}
  refine hcf c t ?_ ⟨?_, ?_⟩
  · intro x hx
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx y hy hxy hxy_adj
    simp only [t, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hxy rfl
    · exact hab hxy_adj
    · exact had hxy_adj
    · exact hab hxy_adj.symm
    · exact hxy rfl
    · exact hbd hxy_adj
    · exact had hxy_adj.symm
    · exact hbd hxy_adj.symm
    · exact hxy rfl
  · simp [t, hne_ab, hne_ad, hne_bd]

private theorem not_isInducedSubgraphFree_of_lt {n : ℕ} {V : Type*} {G : SimpleGraph V}
    {H : SimpleGraph (Fin n)} (f : Fin n → V)
    (hne : ∀ i j : Fin n, i.1 < j.1 → f i ≠ f j)
    (hadj : ∀ i j : Fin n, i.1 < j.1 → (G.Adj (f i) (f j) ↔ H.Adj i j)) :
    ¬ G.IsInducedSubgraphFree H := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine fun hfree ↦ hfree.false ⟨⟨f, fun i j hij ↦ ?_⟩, fun {i j} ↦ ?_⟩
  · rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (hne i j hlt hij).elim
    · exact Fin.ext heq
    · exact (hne j i hgt hij.symm).elim
  · rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact hadj i j hlt
    · have hij : i = j := Fin.ext heq; subst hij; simp
    · rw [G.adj_comm, H.adj_comm]; exact hadj j i hgt

/-- Direct criterion for `G.IsInducedSubgraphFree butterflyGraph`: two triangles `{a₁, a₂, c}` and
`{c, b₁, b₂}` with no edges between `{a₁, a₂}` and `{b₁, b₂}` yield an induced butterfly. -/
theorem not_isInducedSubgraphFree_butterfly {V : Type*} {G : SimpleGraph V}
    {a₁ a₂ c b₁ b₂ : V}
    (ha₁₂ : G.Adj a₁ a₂) (ha₁c : G.Adj a₁ c) (ha₂c : G.Adj a₂ c)
    (hb₁₂ : G.Adj b₁ b₂) (hb₁c : G.Adj b₁ c) (hb₂c : G.Adj b₂ c)
    (hna₁₁ : ¬ G.Adj a₁ b₁) (hna₁₂ : ¬ G.Adj a₁ b₂)
    (hna₂₁ : ¬ G.Adj a₂ b₁) (hna₂₂ : ¬ G.Adj a₂ b₂)
    (hne₁₁ : a₁ ≠ b₁) (hne₁₂ : a₁ ≠ b₂) (hne₂₁ : a₂ ≠ b₁) (hne₂₂ : a₂ ≠ b₂) :
    ¬ G.IsInducedSubgraphFree butterflyGraph := by
  refine not_isInducedSubgraphFree_of_lt ![a₁, a₂, c, b₁, b₂] (fun i j hlt ↦ ?_) (fun i j hlt ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp at hlt
    all_goals dsimp
    all_goals first
      | exact ha₁₂.ne | exact ha₁c.ne | exact ha₂c.ne
      | exact hb₁c.ne.symm | exact hb₂c.ne.symm | exact hb₁₂.ne
      | exact hne₁₁ | exact hne₁₂ | exact hne₂₁ | exact hne₂₂
  · fin_cases i <;> fin_cases j <;> simp at hlt
    all_goals dsimp [butterflyGraph]
    · exact iff_of_true ha₁₂ (by decide)
    · exact iff_of_true ha₁c (by decide)
    · exact iff_of_false hna₁₁ (by decide)
    · exact iff_of_false hna₁₂ (by decide)
    · exact iff_of_true ha₂c (by decide)
    · exact iff_of_false hna₂₁ (by decide)
    · exact iff_of_false hna₂₂ (by decide)
    · exact iff_of_true hb₁c.symm (by decide)
    · exact iff_of_true hb₂c.symm (by decide)
    · exact iff_of_true hb₁₂ (by decide)

/-- Direct criterion for `G.IsInducedSubgraphFree eGraph`: a center `c` with arms `c - a₁ - a₂`,
`c - b₁ - b₂`, and `c - d` having no other edges or vertex collisions yields an induced `eGraph`. -/
theorem not_isInducedSubgraphFree_eGraph {V : Type*} {G : SimpleGraph V}
    {c a₁ a₂ b₁ b₂ d : V}
    (hca₁ : G.Adj c a₁) (ha₁₂ : G.Adj a₁ a₂)
    (hcb₁ : G.Adj c b₁) (hb₁₂ : G.Adj b₁ b₂) (hcd : G.Adj c d)
    (hna_ca₂ : ¬ G.Adj c a₂) (hna_cb₂ : ¬ G.Adj c b₂)
    (hna_a₁b₁ : ¬ G.Adj a₁ b₁) (hna_a₁b₂ : ¬ G.Adj a₁ b₂) (hna_a₁d : ¬ G.Adj a₁ d)
    (hna_a₂b₁ : ¬ G.Adj a₂ b₁) (hna_a₂b₂ : ¬ G.Adj a₂ b₂) (hna_a₂d : ¬ G.Adj a₂ d)
    (hna_b₁d : ¬ G.Adj b₁ d) (hna_b₂d : ¬ G.Adj b₂ d)
    (hne_ca₂ : c ≠ a₂) (hne_cb₂ : c ≠ b₂)
    (hne_a₁b₁ : a₁ ≠ b₁) (hne_a₁b₂ : a₁ ≠ b₂) (hne_a₁d : a₁ ≠ d)
    (hne_a₂b₁ : a₂ ≠ b₁) (hne_a₂b₂ : a₂ ≠ b₂) (hne_a₂d : a₂ ≠ d)
    (hne_b₁d : b₁ ≠ d) (hne_b₂d : b₂ ≠ d) :
    ¬ G.IsInducedSubgraphFree eGraph := by
  refine not_isInducedSubgraphFree_of_lt ![c, a₁, a₂, b₁, b₂, d]
    (fun i j hlt ↦ ?_) (fun i j hlt ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp at hlt
    all_goals dsimp
    · exact hca₁.ne
    · exact hne_ca₂
    · exact hcb₁.ne
    · exact hne_cb₂
    · exact hcd.ne
    · exact ha₁₂.ne
    · exact hne_a₁b₁
    · exact hne_a₁b₂
    · exact hne_a₁d
    · exact hne_a₂b₁
    · exact hne_a₂b₂
    · exact hne_a₂d
    · exact hb₁₂.ne
    · exact hne_b₁d
    · exact hne_b₂d
  · fin_cases i <;> fin_cases j <;> simp at hlt
    all_goals dsimp
    · exact iff_of_true hca₁ (by decide)
    · exact iff_of_false hna_ca₂ (by decide)
    · exact iff_of_true hcb₁ (by decide)
    · exact iff_of_false hna_cb₂ (by decide)
    · exact iff_of_true hcd (by decide)
    · exact iff_of_true ha₁₂ (by decide)
    · exact iff_of_false hna_a₁b₁ (by decide)
    · exact iff_of_false hna_a₁b₂ (by decide)
    · exact iff_of_false hna_a₁d (by decide)
    · exact iff_of_false hna_a₂b₁ (by decide)
    · exact iff_of_false hna_a₂b₂ (by decide)
    · exact iff_of_false hna_a₂d (by decide)
    · exact iff_of_true hb₁₂ (by decide)
    · exact iff_of_false hna_b₁d (by decide)
    · exact iff_of_false hna_b₂d (by decide)

/-- Direct criterion for `G.IsInducedSubgraphFree (cycleGraph 4)`: a 4-cycle `a - b - c - d - a`
with non-adjacent diagonals `a, c` and `b, d` yields an induced `C_4`. -/
theorem not_isInducedSubgraphFree_cycleGraph_four {V : Type*} {G : SimpleGraph V}
    {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) (hne_ac : a ≠ c) (hne_bd : b ≠ d) :
    ¬ G.IsInducedSubgraphFree (cycleGraph 4) := by
  refine not_isInducedSubgraphFree_of_lt ![a, b, c, d] (fun i j hlt ↦ ?_) (fun i j hlt ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp at hlt
    all_goals dsimp
    · exact hab.ne
    · exact hne_ac
    · exact hda.ne.symm
    · exact hbc.ne
    · exact hne_bd
    · exact hcd.ne
  · fin_cases i <;> fin_cases j <;> simp at hlt
    all_goals dsimp
    · exact iff_of_true hab (by decide)
    · exact iff_of_false hnac (by decide)
    · exact iff_of_true hda.symm (by decide)
    · exact iff_of_true hbc (by decide)
    · exact iff_of_false hnbd (by decide)
    · exact iff_of_true hcd (by decide)

/-- Direct criterion for `G.IsInducedSubgraphFree (cycleGraph 5)`: a 5-cycle `a - b - c - d - e - a`
with all five chords absent and vertices pairwise distinct yields an induced `C_5`. -/
theorem not_isInducedSubgraphFree_cycleGraph_five {V : Type*} {G : SimpleGraph V}
    {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hnbe : ¬ G.Adj b e) (hnce : ¬ G.Adj c e)
    (hne_ac : a ≠ c) (hne_ad : a ≠ d) (hne_bd : b ≠ d) (hne_be : b ≠ e) (hne_ce : c ≠ e) :
    ¬ G.IsInducedSubgraphFree (cycleGraph 5) := by
  refine not_isInducedSubgraphFree_of_lt ![a, b, c, d, e] (fun i j hlt ↦ ?_) (fun i j hlt ↦ ?_)
  · fin_cases i <;> fin_cases j <;> simp at hlt
    all_goals dsimp
    · exact hab.ne
    · exact hne_ac
    · exact hne_ad
    · exact hea.ne.symm
    · exact hbc.ne
    · exact hne_bd
    · exact hne_be
    · exact hcd.ne
    · exact hne_ce
    · exact hde.ne
  · fin_cases i <;> fin_cases j <;> simp at hlt
    all_goals dsimp
    · exact iff_of_true hab (by decide)
    · exact iff_of_false hnac (by decide)
    · exact iff_of_false hnad (by decide)
    · exact iff_of_true hea.symm (by decide)
    · exact iff_of_true hbc (by decide)
    · exact iff_of_false hnbd (by decide)
    · exact iff_of_false hnbe (by decide)
    · exact iff_of_true hcd (by decide)
    · exact iff_of_false hnce (by decide)
    · exact iff_of_true hde (by decide)

/-- Induced embedding of the claw `clawGraph` into `eGraph` (vertices `0, 1, 3, 5`). -/
def clawEmbeddingEGraph : clawGraph ↪g eGraph :=
  let f : Fin 1 ⊕ Fin 3 → Fin 6 := fun x ↦
    match x with
    | Sum.inl _ => 0
    | Sum.inr ⟨0, _⟩ => 1
    | Sum.inr ⟨1, _⟩ => 3
    | Sum.inr ⟨2, _⟩ => 5
  have hf : Function.Injective f := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b; rfl
    · fin_cases a; fin_cases b <;> simp [f] at hab
    · fin_cases a <;> fin_cases b <;> simp [f] at hab
    · fin_cases a <;> fin_cases b <;> first | rfl | simp [f] at hab
  ⟨⟨f, hf⟩, by
    intro a b
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b; simp [f, clawGraph]
    · fin_cases a; fin_cases b <;> simp [f, clawGraph]
    · fin_cases a <;> fin_cases b <;> simp [f, clawGraph]
    · fin_cases a <;> fin_cases b <;> simp [f, clawGraph]⟩

/-- Every claw-free graph is $\E$-free (since the claw is an induced subgraph of $\E$). -/
theorem isInducedSubgraphFree_eGraph_of_clawFree {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree clawGraph) : G.IsInducedSubgraphFree eGraph :=
  hG.mono_right clawEmbeddingEGraph.isIndContained

end SmallGraphs

/-! ### 2. Induced Path Sequences, Flails, and $\frac{1}{3}$-Saturation -/

section FlailsAndSaturation

/-- A vertex sequence `f : Fin n → V` is an induced path in `G` if it is injective and
`G.Adj (f a) (f b) ↔ (pathGraph n).Adj a b`. -/
def IsInducedPathSeq {V : Type*} (G : SimpleGraph V) (n : ℕ) (f : Fin n → V) : Prop :=
  Function.Injective f ∧ ∀ a b : Fin n, G.Adj (f a) (f b) ↔ (pathGraph n).Adj a b

/-- Definitional expansion of `IsInducedPathSeq`. -/
theorem isInducedPathSeq_def {V : Type*} (G : SimpleGraph V) (n : ℕ) (f : Fin n → V) :
    IsInducedPathSeq G n f =
      (Function.Injective f ∧ ∀ a b : Fin n, G.Adj (f a) (f b) ↔ (pathGraph n).Adj a b) :=
  propext .rfl

@[simp]
theorem isInducedPathSeq_iff {V : Type*} {G : SimpleGraph V} {n : ℕ} {f : Fin n → V} :
    IsInducedPathSeq G n f ↔
      Function.Injective f ∧ ∀ a b : Fin n, G.Adj (f a) (f b) ↔ (pathGraph n).Adj a b := .rfl

/-- An induced path sequence of length `n` yields an induced embedding `pathGraph n ↪g G`. -/
def IsInducedPathSeq.toEmbedding {V : Type*} {G : SimpleGraph V} {n : ℕ} {f : Fin n → V}
    (hf : IsInducedPathSeq G n f) : pathGraph n ↪g G :=
  ⟨⟨f, hf.1⟩, fun {a b} ↦ hf.2 a b⟩

/-- A `P_k`-free graph has no induced path sequence of length `k`. -/
theorem not_isInducedPathSeq_of_free {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hfree : G.IsInducedSubgraphFree (pathGraph k)) {f : Fin k → V} :
    ¬ IsInducedPathSeq G k f :=
  fun hf ↦ ((SimpleGraph.isInducedSubgraphFree_iff G (pathGraph k)).mp hfree).false hf.toEmbedding

/-- A graph `H` is a `$(k, t, S)$-flail` (Section 2 of `arXiv:2509.10941`): it consists of an
induced path $u_1 \dots u_{k+1}$ (`Fin (k + 1)`) and $t$ disjoint vertices $v_1, \dots, v_t$
(`Fin t`) in $N_H(u_{k+1})$ such that $(i, j) \in S \iff u_i \sim v_j$ for $i \in [k], j \in [t]$.
Edges among $\{v_1, \dots, v_t\}$ are unconstrained. -/
def IsFlail {W : Type*} (H : SimpleGraph W) (k t : ℕ) (S : Set (Fin k × Fin t)) : Prop :=
  ∃ (u : Fin (k + 1) ↪ W) (v : Fin t ↪ W),
    Disjoint (Set.range u) (Set.range v) ∧
    Set.range u ∪ Set.range v = Set.univ ∧
    (∀ a b : Fin (k + 1), H.Adj (u a) (u b) ↔ (pathGraph (k + 1)).Adj a b) ∧
    (∀ j : Fin t, H.Adj (u (Fin.last k)) (v j)) ∧
    (∀ (i : Fin k) (j : Fin t), H.Adj (u i.castSucc) (v j) ↔ (i, j) ∈ S)

/-- Definitional expansion of `IsFlail`. -/
theorem isFlail_def {W : Type*} (H : SimpleGraph W) (k t : ℕ) (S : Set (Fin k × Fin t)) :
    IsFlail H k t S =
      (∃ (u : Fin (k + 1) ↪ W) (v : Fin t ↪ W),
        Disjoint (Set.range u) (Set.range v) ∧
        Set.range u ∪ Set.range v = Set.univ ∧
        (∀ a b : Fin (k + 1), H.Adj (u a) (u b) ↔ (pathGraph (k + 1)).Adj a b) ∧
        (∀ j : Fin t, H.Adj (u (Fin.last k)) (v j)) ∧
        (∀ (i : Fin k) (j : Fin t), H.Adj (u i.castSucc) (v j) ↔ (i, j) ∈ S)) :=
  propext .rfl

@[simp]
theorem isFlail_iff {W : Type*} {H : SimpleGraph W} {k t : ℕ} {S : Set (Fin k × Fin t)} :
    IsFlail H k t S ↔
      ∃ (u : Fin (k + 1) ↪ W) (v : Fin t ↪ W),
        Disjoint (Set.range u) (Set.range v) ∧
        Set.range u ∪ Set.range v = Set.univ ∧
        (∀ a b : Fin (k + 1), H.Adj (u a) (u b) ↔ (pathGraph (k + 1)).Adj a b) ∧
        (∀ j : Fin t, H.Adj (u (Fin.last k)) (v j)) ∧
        (∀ (i : Fin k) (j : Fin t), H.Adj (u i.castSucc) (v j) ↔ (i, j) ∈ S) := .rfl

/-- A subset `X : Set (Fin k)` of a `k`-vertex path `$\frac{1}{3}$-saturates` the path if for
every consecutive pair `(i, i + 1)`, either `i ∈ X` or `i + 1 ∈ X`, or both `i - 1 ∈ X` and
`i + 2 ∈ X` (with the second clause impossible at the ends `i = 0` or `i + 2 = k`). -/
def IsOneThirdSaturating {k : ℕ} (X : Set (Fin k)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < k),
    (⟨i, by omega⟩ : Fin k) ∈ X ∨
    (⟨i + 1, hi⟩ : Fin k) ∈ X ∨
    (∃ (h1 : 0 < i) (h2 : i + 2 < k),
      (⟨i - 1, by omega⟩ : Fin k) ∈ X ∧ (⟨i + 2, h2⟩ : Fin k) ∈ X)

/-- Definitional expansion of `IsOneThirdSaturating`. -/
theorem isOneThirdSaturating_def {k : ℕ} (X : Set (Fin k)) :
    IsOneThirdSaturating X =
      ∀ (i : ℕ) (hi : i + 1 < k),
        (⟨i, by omega⟩ : Fin k) ∈ X ∨
        (⟨i + 1, hi⟩ : Fin k) ∈ X ∨
        (∃ (h1 : 0 < i) (h2 : i + 2 < k),
          (⟨i - 1, by omega⟩ : Fin k) ∈ X ∧ (⟨i + 2, h2⟩ : Fin k) ∈ X) :=
  propext .rfl

@[simp]
theorem isOneThirdSaturating_iff {k : ℕ} {X : Set (Fin k)} :
    IsOneThirdSaturating X ↔
      ∀ (i : ℕ) (hi : i + 1 < k),
        (⟨i, by omega⟩ : Fin k) ∈ X ∨
        (⟨i + 1, hi⟩ : Fin k) ∈ X ∨
        (∃ (h1 : 0 < i) (h2 : i + 2 < k),
          (⟨i - 1, by omega⟩ : Fin k) ∈ X ∧ (⟨i + 2, h2⟩ : Fin k) ∈ X) := .rfl

end FlailsAndSaturation

/-! ### 3. Clique Substitution (Section 2) -/

section CliqueSubstitution

/-- The **clique substitution** of `G : SimpleGraph V` (Joret–Kamiński–Theis 2010; Section 2 of
`arXiv:2509.10941`): its vertex type is `G.Dart` (pairs `(u, v)` with `G.Adj u v`), with a blue
edge between distinct darts `(u, v)` and `(u, w)` sharing first coordinate `u`, and a red edge
between each dart `(u, v)` and its reversal `(v, u)`. -/
def cliqueSubstitution {V : Type*} (G : SimpleGraph V) : SimpleGraph G.Dart where
  Adj x y := (x.fst = y.fst ∧ x.snd ≠ y.snd) ∨ y = x.symm
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨h1, h2⟩ | rfl
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr (Dart.symm_symm x).symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, hne⟩ | heq
    · exact hne rfl
    · exact x.adj.ne (congrArg (fun d : G.Dart ↦ d.fst) heq)⟩

/-- Definitional expansion of `(cliqueSubstitution G).Adj`. -/
theorem cliqueSubstitution_adj_def {V : Type*} (G : SimpleGraph V) (x y : G.Dart) :
    (cliqueSubstitution G).Adj x y = ((x.fst = y.fst ∧ x.snd ≠ y.snd) ∨ y = x.symm) :=
  propext .rfl

@[simp]
theorem cliqueSubstitution_adj_iff {V : Type*} {G : SimpleGraph V} {x y : G.Dart} :
    (cliqueSubstitution G).Adj x y ↔ (x.fst = y.fst ∧ x.snd ≠ y.snd) ∨ y = x.symm := .rfl

/-- An edge in `cliqueSubstitution G` is a red edge iff `y = x.symm` (equivalently `x.fst ≠ y.fst`).
-/
theorem cliqueSubstitution_adj_ne_fst_iff {V : Type*} {G : SimpleGraph V} {x y : G.Dart}
    (hadj : (cliqueSubstitution G).Adj x y) : x.fst ≠ y.fst ↔ y = x.symm := by
  rcases hadj with ⟨h1, _⟩ | rfl
  · refine ⟨fun hne ↦ (hne h1).elim, fun heq ↦ ?_⟩
    exact (x.adj.ne (h1.trans (congrArg (fun d : G.Dart ↦ d.fst) heq))).elim
  · exact ⟨fun _ ↦ rfl, fun _ ↦ x.adj.ne⟩

/-- If `G` is connected and has at least two vertices, then `cliqueSubstitution G` is connected. -/
theorem cliqueSubstitution_connected {V : Type*} {G : SimpleGraph V} [Nontrivial V]
    (hconn : G.Connected) : (cliqueSubstitution G).Connected := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hconn.preconnected u v
  have hne_dart : Nonempty G.Dart := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons hadj _ => exact ⟨⟨(u, _), hadj⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected x.fst y.fst
  have hreach_same : ∀ (a b : G.Dart), a.fst = b.fst → (cliqueSubstitution G).Reachable a b := by
    intro a b hab
    by_cases h : a.snd = b.snd
    · have : a = b := Dart.ext a b (Prod.ext hab h)
      subst this; exact .refl _
    · exact Adj.reachable (.inl ⟨hab, h⟩)
  suffices ∀ {u v : V} (q : G.Walk u v) (a : G.Dart), a.fst = u →
      ∀ (b : G.Dart), b.fst = v → (cliqueSubstitution G).Reachable a b from
    this w x rfl y rfl
  intro u v q
  induction q with
  | nil => intro a ha b hb; exact hreach_same a b (ha.trans hb.symm)
  | @cons u m v hum rest ih =>
    intro a ha b hb
    let d₁ : G.Dart := ⟨(u, m), hum⟩
    let d₂ : G.Dart := d₁.symm
    have h1 : (cliqueSubstitution G).Reachable a d₁ := hreach_same a d₁ ha
    have h2 : (cliqueSubstitution G).Reachable d₁ d₂ := Adj.reachable (.inr rfl)
    have h3 : (cliqueSubstitution G).Reachable d₂ b := ih d₂ rfl b hb
    exact (h1.trans h2).trans h3

end CliqueSubstitution

/-! ### 4. Cop-Moves-First Bridge to `SimpleGraph.copNumber` -/

section CopFirstBridge

variable {V ι ι' : Type*}

/-- Cop-moves-first capture predicate on `G`: from cop configuration `c` and robber position `r`,
the cops can make a legal step `c → c'` from which `G.RobberFirstCaptures c' r` holds. -/
def CopFirstCaptures (G : SimpleGraph V) (c : ι → V) (r : V) : Prop :=
  ∃ c' : ι → V, G.IsLegalCopStep c c' ∧ G.RobberFirstCaptures c' r

/-- Definitional expansion of `CopFirstCaptures`. -/
theorem copFirstCaptures_def (G : SimpleGraph V) (c : ι → V) (r : V) :
    CopFirstCaptures G c r =
      (∃ c' : ι → V, G.IsLegalCopStep c c' ∧ G.RobberFirstCaptures c' r) :=
  propext .rfl

@[simp]
theorem copFirstCaptures_iff {G : SimpleGraph V} {c : ι → V} {r : V} :
    CopFirstCaptures G c r ↔
      ∃ c' : ι → V, G.IsLegalCopStep c c' ∧ G.RobberFirstCaptures c' r := .rfl

/-- Immediate capture: if some cop `i` is on or adjacent to `r`, then `CopFirstCaptures G c r`. -/
theorem CopFirstCaptures.of_step_to_robber {G : SimpleGraph V} {c : ι → V} {r : V}
    (i : ι) (hi : G.IsStepOrStay (c i) r) : CopFirstCaptures G c r := by
  classical
  refine ⟨fun j ↦ if j = i then r else c j, ?_, .caught ⟨i, by simp⟩⟩
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hi
  · simp [hj]

/-- One-round step constructor for `CopFirstCaptures`: if the cops can make a legal step `c → c'`
such that for every robber step-or-stay `r → r'`, `CopFirstCaptures G c' r'` holds, then
`CopFirstCaptures G c r`. -/
theorem CopFirstCaptures.of_step {G : SimpleGraph V} {c c' : ι → V} {r : V}
    (hleg : G.IsLegalCopStep c c')
    (hnext : ∀ r' : V, G.IsStepOrStay r r' → CopFirstCaptures G c' r') :
    CopFirstCaptures G c r :=
  ⟨c', hleg, .of_forall_exists hnext⟩

/-- Relabeling cops along an injective map `f : ι' → ι` preserves `CopFirstCaptures`. -/
theorem CopFirstCaptures.comp {G : SimpleGraph V} {f : ι' → ι} (hf : Function.Injective f)
    {c : ι → V} {r : V} (h : CopFirstCaptures G (c ∘ f) r) : CopFirstCaptures G c r := by
  classical
  obtain ⟨d', hd', hcap⟩ := h
  let c' : ι → V := fun j ↦ if hj : ∃ i : ι', f i = j then d' hj.choose else c j
  have hcomp : c' ∘ f = d' := by
    ext i
    have hex : ∃ i' : ι', f i' = f i := ⟨i, rfl⟩
    have hch : hex.choose = i := hf hex.choose_spec
    simp only [Function.comp_apply, c', hex, ↓reduceDIte, hch]
  refine ⟨c', ?_, (hcomp.symm ▸ hcap).comp hf⟩
  intro j
  by_cases hj : ∃ i : ι', f i = j
  · simp only [c', hj, ↓reduceDIte]
    have h1 := hd' hj.choose
    simp only [Function.comp_apply, hj.choose_spec] at h1
    exact h1
  · simp only [c', hj, ↓reduceDIte]
    exact G.isStepOrStay_refl (c j)

/-- Equivalence between `PaperLib`'s `SimpleGraph.IsWinningCopConfig` (robber-moves-first) and
universal cop-moves-first capture `∀ r₀, CopFirstCaptures G c₀ r₀`. -/
theorem isWinningCopConfig_iff_forall_copFirst {G : SimpleGraph V} {c₀ : ι → V} :
    G.IsWinningCopConfig c₀ ↔ ∀ r₀ : V, CopFirstCaptures G c₀ r₀ := by
  constructor
  · intro h r₀
    exact ⟨c₀, G.isLegalCopStep_refl c₀, h r₀⟩
  · intro h r₀
    exact .of_forall_exists fun r' _ ↦ h r'

/-- Convenience bridge: if `k` cops have a cop-moves-first winning strategy from `c₀`, then
`G.IsCopWin k` and `G.copNumber ≤ k`. -/
theorem copNumber_le_of_copFirst {G : SimpleGraph V} {k : ℕ} (c₀ : Fin k → V)
    (h : ∀ r₀ : V, CopFirstCaptures G c₀ r₀) : G.copNumber ≤ k :=
  G.copNumber_le_of_isCopWin ⟨c₀, isWinningCopConfig_iff_forall_copFirst.mpr h⟩

/-- Convenience bridge for arbitrary finite cop index type `ι`: if `Nat.card ι = k` and
`c₀ : ι → V` wins cop-moves-first, then `G.copNumber ≤ k`. -/
theorem copNumber_le_of_copFirst_equiv {G : SimpleGraph V} {k : ℕ} (e : Fin k ≃ ι)
    (c₀ : ι → V) (h : ∀ r₀ : V, CopFirstCaptures G c₀ r₀) : G.copNumber ≤ k :=
  copNumber_le_of_copFirst (c₀ ∘ e) fun r₀ ↦ by
    have h' : CopFirstCaptures G ((c₀ ∘ e) ∘ e.symm) r₀ := by
      have : (c₀ ∘ e) ∘ e.symm = c₀ := by ext i; simp
      rw [this]
      exact h r₀
    exact h'.comp e.symm.injective

end CopFirstBridge

/-! ### 5. Ceiling Formula Helpers -/

section CeilingHelpers

/-- For any `k : ℕ`, `⌈((k : ℚ) - 1) / 3⌉₊ = (k + 1) / 3` when `1 ≤ k`, and `0` when `k = 0`. -/
theorem ceil_sub_one_div_three (k : ℕ) (hk : 1 ≤ k) :
    ⌈((k : ℚ) - 1) / 3⌉₊ = (k + 1) / 3 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h1 : (k : ℚ) - 1 ≤ 3 * (((k + 1) / 3 : ℕ) : ℚ) := by
      have hnat : k - 1 ≤ 3 * ((k + 1) / 3) := by omega
      have hq : ((k - 1 : ℕ) : ℚ) ≤ (3 * ((k + 1) / 3) : ℕ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hk, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hq
      exact hq
    linarith
  · by_contra hlt
    push Not at hlt
    have hle : ⌈((k : ℚ) - 1) / 3⌉₊ + 1 ≤ (k + 1) / 3 := hlt
    have hceil : ((k : ℚ) - 1) / 3 ≤ (⌈((k : ℚ) - 1) / 3⌉₊ : ℚ) := Nat.le_ceil _
    have hnat : 3 * (⌈((k : ℚ) - 1) / 3⌉₊ + 1) ≤ k + 1 := by omega
    have hq : ((3 * (⌈((k : ℚ) - 1) / 3⌉₊ + 1) : ℕ) : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hq
    linarith

/-- For any `k : ℕ`, `⌈((k : ℚ) - 1) / 2⌉₊ = k / 2`. -/
theorem ceil_sub_one_div_two (k : ℕ) :
    ⌈((k : ℚ) - 1) / 2⌉₊ = k / 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, zero_sub, Nat.zero_div, Nat.ceil_eq_zero]
    norm_num
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    apply le_antisymm
    · rw [Nat.ceil_le]
      have hnat : k - 1 ≤ 2 * (k / 2) := by omega
      have hq : ((k - 1 : ℕ) : ℚ) ≤ (2 * (k / 2) : ℕ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hk, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hq
      linarith
    · by_contra hlt
      push Not at hlt
      have hceil : ((k : ℚ) - 1) / 2 ≤ (⌈((k : ℚ) - 1) / 2⌉₊ : ℚ) := Nat.le_ceil _
      have hnat : 2 * (⌈((k : ℚ) - 1) / 2⌉₊ + 1) ≤ k := by omega
      have hq : ((2 * (⌈((k : ℚ) - 1) / 2⌉₊ + 1) : ℕ) : ℚ) ≤ (k : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq
      linarith

/-- For any `p : ℕ`, `⌈(2 * (p : ℚ)) / 3⌉₊ = (2 * p + 2) / 3`. -/
theorem ceil_two_mul_div_three (p : ℕ) :
    ⌈(2 * (p : ℚ)) / 3⌉₊ = (2 * p + 2) / 3 := by
  have h := ceil_sub_one_div_three (2 * p + 1) (by omega)
  have hq : ((2 * p + 1 : ℕ) : ℚ) - 1 = 2 * (p : ℚ) := by push_cast; ring
  rw [hq] at h
  simpa [Nat.add_assoc] using h

end CeilingHelpers

/-! ### 6. Open Conjectures and Problems (Sections 1 and 6) -/

section OpenConjectures

/-- **Conjecture 1.1** (Sivaraman 2019; `\label{Conj: main}`): for all `k ≥ 5`, every connected
`P_k`-free graph `G` satisfies `c(G) ≤ k - 3`. -/
def SivaramanConjecture : Prop :=
  ∀ (k : ℕ), 5 ≤ k → ∀ {V : Type} (G : SimpleGraph V),
    G.Connected → G.IsInducedSubgraphFree (pathGraph k) → G.copNumber ≤ (k - 3 : ℕ)

/-- **Conjecture 6.1** (`\label{Conj: linear lower in path length}`): there exists `ε > 0` such
that for every integer `p ≥ 1`, there is a finite connected graph `G` with longest path order `p`
and `c(G) ≥ ε * p`. -/
def LinearLowerInPathLengthConjecture : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∀ p : ℕ, 1 ≤ p →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.longestPathOrder = p ∧
      ∃ c : ℕ, G.copNumber = c ∧ ε * p ≤ c

/-- **Conjecture 6.2** (`\label{Conj: P_k,claw}`): there exists `ε > 0` such that for every
integer `k ≥ 1`, there is a finite connected `(P_k, claw)`-free graph `G` with `c(G) ≥ ε * k`. -/
def PathClawLowerBoundConjecture : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsInducedSubgraphFree (pathGraph k) ∧
      G.IsInducedSubgraphFree clawGraph ∧
      ∃ c : ℕ, G.copNumber = c ∧ ε * k ≤ c

/-- **Problem 6.3** (`\label{Prob: P_k}`): whether for all `k ≥ 6` there exists a connected
`P_k`-free graph with cop number strictly greater than `⌊(k - 1) / 2⌋`. -/
def PathFreeLowerBoundProblem : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ (V : Type) (G : SimpleGraph V),
      G.Connected ∧ G.IsInducedSubgraphFree (pathGraph k) ∧
      (((k - 1) / 2 : ℕ) : ℕ∞) < G.copNumber

end OpenConjectures

end Papers.arxiv_2509_10941
