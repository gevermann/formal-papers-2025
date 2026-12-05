module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Jun Gao, Hong Liu, "Bipartite Turán problems via graph gluing",
   arXiv:2501.12953, https://arxiv.org/abs/2501.12953 (DOI: https://doi.org/10.1112/blms.70243).
   Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Definitions, Conjectures, and Basic Properties for Bipartite Turán Gluing

Foundational definitions, structural lemmas, Section 1 conjectures, and `K₂` boundary sharpness
from Zichao Dong, Jun Gao, and Hong Liu, *Bipartite Turán problems via graph gluing*
(`arXiv:2501.12953`, `turan_merge_arxiv.tex`).

## Main declarations

- **Single-vertex gluing `H₁^u ⊙ H₂^v`**: `SimpleGraph.vertexGlueIso`, `SimpleGraph.vertexGlue`,
  `SimpleGraph.vertexGlue_def`, `SimpleGraph.vertexGlueLift`,
  `SimpleGraph.vertexGlue_inl_eq_inr_iff`, `SimpleGraph.vertexGlue_adj_inl_inl`,
  `SimpleGraph.vertexGlue_adj_inr_inr`, `SimpleGraph.vertexGlue_adj_inl_inr`,
  `SimpleGraph.vertexGlueInlEmb`, `SimpleGraph.vertexGlueInrEmb`,
  `SimpleGraph.vertexGlue_isContained_left`, `SimpleGraph.vertexGlue_isContained_right`,
  `SimpleGraph.vertexGlue_isBipartiteWith`, `SimpleGraph.vertexGlue_isBipartite`,
  `SimpleGraph.vertexGlueCopy`, `SimpleGraph.vertexGlue_copy_of_disjoint_except`,
  `SimpleGraph.card_vertexGlue`, `SimpleGraph.degree_vertexGlue_inl_of_ne`,
  `SimpleGraph.degree_vertexGlue_inr_of_ne`, `SimpleGraph.degree_vertexGlue_center`,
  `SimpleGraph.vertexGlueCongr`.
- **Bipartite extremal and Zarankiewicz numbers**: `SimpleGraph.bipartiteExtremalNumber`,
  `SimpleGraph.bipartiteExtremalNumber_le_iff`, `SimpleGraph.lt_bipartiteExtremalNumber_iff`,
  `SimpleGraph.card_edgeFinset_le_bipartiteExtremalNumber`,
  `SimpleGraph.exists_copy_of_bipartiteExtremalNumber_lt`,
  `SimpleGraph.bipartiteExtremalNumber_le_extremalNumber`,
  `SimpleGraph.bipartiteExtremalNumber_mono`, `SimpleGraph.bipartiteExtremalNumber_congr`,
  `SimpleGraph.IsPartPreservingCopy`, `SimpleGraph.zarankiewiczGraph`,
  `SimpleGraph.zarankiewiczGraph_le_iff`, `SimpleGraph.lt_zarankiewiczGraph_iff`,
  `SimpleGraph.card_edgeFinset_le_zarankiewiczGraph`,
  `SimpleGraph.exists_partPreservingCopy_of_zarankiewiczGraph_lt`,
  `SimpleGraph.bipartiteExtremalNumber_le_zarankiewiczGraph`,
  `SimpleGraph.zarankiewiczGraph_comm`, `SimpleGraph.zarankiewiczGraph_symm`,
  `SimpleGraph.zarankiewiczGraph_congr`, `SimpleGraph.copy_isPartPreserving_or_swap_of_connected`,
  `SimpleGraph.zarankiewiczGraph_le_bipartiteExtremalNumber_vertexGlue`.
- **Critical `r`-degenerate graphs**: `SimpleGraph.IsCriticalDegenerate`,
  `SimpleGraph.isCriticalDegenerate_def`, `SimpleGraph.isCriticalDegenerate_iff`,
  `SimpleGraph.IsCriticalDegenerate.existsUnique_degree_eq`,
  `SimpleGraph.Iso.isCriticalDegenerate_iff`,
  `SimpleGraph.not_isSubgraphDegenerate_vertexGlue_of_isCriticalDegenerate`.
- **Conjectures and `K₂` sharpness**: `SimpleGraph.GluingExtremalConjecture`,
  `SimpleGraph.GluingSelfExtremalConjecture`, `SimpleGraph.ErdosSimonovitsZarankiewiczConjecture`,
  `SimpleGraph.ErdosSimonovitsDegeneracyConjecture`,
  `SimpleGraph.extremalNumber_completeGraph_fin_two`,
  `SimpleGraph.div_two_le_extremalNumber_vertexGlue_completeGraph_fin_two`,
  `SimpleGraph.not_isTheta_extremalNumber_vertexGlue_completeGraph_fin_two`,
  `SimpleGraph.completeGraph_fin_two_vertexGlue_counterexample`.

## Source correspondence

Section 1 (`\label{sec:intro}`, lines 68–198) of `turan_merge_arxiv.tex` (`arXiv:2501.12953`):
vertex gluing (line 76); `\label{conj: mian}`, `\label{conj: mian2}` (lines 79–93); `ex(n, m, H)`
and `z(n, m, H[L, R])` (lines 97–99); `\label{conj:erdos}` (lines 101–106);
`z(n, n, H) ≤ ex(n, n, H₁^u ⊙ H₂^v)` (line 110); `\label{conj:r=2}`, `\label{conj:r}`
(lines 129–137); critical `r`-degenerate graphs and self-gluing non-degeneracy (lines 141, 188).
For `K₂`, `ex(n, K₂) = 0` while `ex(n, K₂^0 ⊙ K₂^0) ≥ ⌊n / 2⌋` (witnessed by
`not_isTheta_extremalNumber_vertexGlue_completeGraph_fin_two`), so the formal gluing conjectures
include `2 ≤ H.edgeSet.ncard`.
-/

@[expose] public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2501_12953

/-! ### 1. Single-Vertex Gluing `H₁^u ⊙ H₂^v` -/

section VertexGlue

variable {V₁ V₂ V₁' V₂' : Type*}

/-- The canonical isomorphism between single-vertex induced subgraphs `H₁.induce {u}` and
`H₂.induce {v}`. -/
def vertexGlueIso (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    H₁.induce ({u} : Set V₁) ≃g H₂.induce ({v} : Set V₂) where
  toFun _ := ⟨v, rfl⟩
  invFun _ := ⟨u, rfl⟩
  left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm
  right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm
  map_rel_iff' := fun {x₁ x₂} ↦ by
    rcases x₁ with ⟨_, hx₁⟩; rcases x₂ with ⟨_, hx₂⟩
    rw [Set.mem_singleton_iff] at hx₁ hx₂; subst hx₁ hx₂; simp

@[simp, grind =] lemma vertexGlueIso_apply (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (x : ({u} : Set V₁)) : vertexGlueIso H₁ H₂ u v x = ⟨v, rfl⟩ := rfl
@[simp, grind =] lemma vertexGlueIso_symm_apply (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (y : ({v} : Set V₂)) : (vertexGlueIso H₁ H₂ u v).symm y = ⟨u, rfl⟩ := rfl

/-- The simple graph `H₁^u ⊙ H₂^v` obtained by gluing `H₁` and `H₂` by identifying `u` and `v`. -/
def vertexGlue (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    SimpleGraph (GluingVertex (vertexGlueIso H₁ H₂ u v)) :=
  glue (vertexGlueIso H₁ H₂ u v)

/-- Definitional expansion of `SimpleGraph.vertexGlue`. -/
theorem vertexGlue_def (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    vertexGlue H₁ H₂ u v = glue (vertexGlueIso H₁ H₂ u v) := rfl

/-- Universal-property lift of compatible maps `f₁ : V₁ → α`, `f₂ : V₂ → α` with `f₁ u = f₂ v`. -/
def vertexGlueLift {α : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {u : V₁} {v : V₂} (f₁ : V₁ → α) (f₂ : V₂ → α) (huv : f₁ u = f₂ v) :
    GluingVertex (vertexGlueIso H₁ H₂ u v) → α :=
  Quotient.lift (Sum.elim f₁ f₂) (by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · simp only [gluingSetoid_inl_inl] at h; rw [h]
    · obtain ⟨ha, hb, _⟩ := h
      simpa [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] using huv
    · obtain ⟨ha, hb, _⟩ := h
      simpa [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb] using huv.symm
    · simp only [gluingSetoid_inr_inr] at h; rw [h])

section VertexGlueAPI

variable {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} {u : V₁} {v : V₂}

@[simp, grind =] lemma vertexGlueLift_inl {α : Type*} (f₁ : V₁ → α) (f₂ : V₂ → α)
    (huv : f₁ u = f₂ v) (a : V₁) :
    vertexGlueLift (H₁ := H₁) (H₂ := H₂) f₁ f₂ huv
      (gluingInl (vertexGlueIso H₁ H₂ u v) a) = f₁ a := rfl
@[simp, grind =] lemma vertexGlueLift_inr {α : Type*} (f₁ : V₁ → α) (f₂ : V₂ → α)
    (huv : f₁ u = f₂ v) (b : V₂) :
    vertexGlueLift (H₁ := H₁) (H₂ := H₂) f₁ f₂ huv
      (gluingInr (vertexGlueIso H₁ H₂ u v) b) = f₂ b := rfl

/-- In `vertexGlue H₁ H₂ u v`, `gluingInl _ a = gluingInr _ b` iff `a = u ∧ b = v`. -/
theorem vertexGlue_inl_eq_inr_iff {a : V₁} {b : V₂} :
    gluingInl (vertexGlueIso H₁ H₂ u v) a = gluingInr (vertexGlueIso H₁ H₂ u v) b ↔
      a = u ∧ b = v := by
  rw [gluingInl_eq_gluingInr_iff]
  exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb⟩,
    fun ⟨ha, hb⟩ ↦ ⟨ha, hb, by subst ha hb; rfl⟩⟩

theorem vertexGlue_inr_eq_inl_iff {a : V₁} {b : V₂} :
    gluingInr (vertexGlueIso H₁ H₂ u v) b = gluingInl (vertexGlueIso H₁ H₂ u v) a ↔
      a = u ∧ b = v := by
  rw [eq_comm, vertexGlue_inl_eq_inr_iff]

lemma vertexGlue_inl_center_eq_inr_center (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) :
    gluingInl (vertexGlueIso H₁ H₂ u v) u = gluingInr (vertexGlueIso H₁ H₂ u v) v :=
  vertexGlue_inl_eq_inr_iff.mpr ⟨rfl, rfl⟩

@[simp, grind =] theorem vertexGlue_adj_inl_inl (a₁ a₂ : V₁) :
    (vertexGlue H₁ H₂ u v).Adj (gluingInl (vertexGlueIso H₁ H₂ u v) a₁)
      (gluingInl (vertexGlueIso H₁ H₂ u v) a₂) ↔ H₁.Adj a₁ a₂ :=
  glue_adj_inl_inl (vertexGlueIso H₁ H₂ u v) a₁ a₂

@[simp, grind =] theorem vertexGlue_adj_inr_inr (b₁ b₂ : V₂) :
    (vertexGlue H₁ H₂ u v).Adj (gluingInr (vertexGlueIso H₁ H₂ u v) b₁)
      (gluingInr (vertexGlueIso H₁ H₂ u v) b₂) ↔ H₂.Adj b₁ b₂ :=
  glue_adj_inr_inr (vertexGlueIso H₁ H₂ u v) b₁ b₂

@[simp, grind =] theorem vertexGlue_adj_inl_inr (a : V₁) (b : V₂) :
    (vertexGlue H₁ H₂ u v).Adj (gluingInl (vertexGlueIso H₁ H₂ u v) a)
      (gluingInr (vertexGlueIso H₁ H₂ u v) b) ↔
      (a = u ∧ H₂.Adj v b) ∨ (b = v ∧ H₁.Adj a u) := by
  rw [vertexGlue_def, glue_adj_def]
  refine ⟨?_, ?_⟩
  · rintro (⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩)
    · rw [gluingInl_inj] at h₁
      obtain ⟨rfl, rfl⟩ := vertexGlue_inl_eq_inr_iff.mp h₂; subst h₁; exact Or.inr ⟨rfl, hadj⟩
    · rw [gluingInr_inj] at h₂
      obtain ⟨rfl, rfl⟩ := vertexGlue_inr_eq_inl_iff.mp h₁; subst h₂; exact Or.inl ⟨rfl, hadj⟩
  · rintro (⟨ha, hadj⟩ | ⟨hb, hadj⟩)
    · subst ha
      exact Or.inr ⟨v, b, (vertexGlue_inl_center_eq_inr_center H₁ H₂ a v).symm, rfl, hadj⟩
    · subst hb
      exact Or.inl ⟨a, u, rfl, vertexGlue_inl_center_eq_inr_center H₁ H₂ u b, hadj⟩

@[simp, grind =] theorem vertexGlue_adj_inr_inl (b : V₂) (a : V₁) :
    (vertexGlue H₁ H₂ u v).Adj (gluingInr (vertexGlueIso H₁ H₂ u v) b)
      (gluingInl (vertexGlueIso H₁ H₂ u v) a) ↔
      (a = u ∧ H₂.Adj v b) ∨ (b = v ∧ H₁.Adj a u) := by
  rw [adj_comm, vertexGlue_adj_inl_inr]

/-- The canonical induced graph embedding of `H₁` into `vertexGlue H₁ H₂ u v`. -/
def vertexGlueInlEmb (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    H₁ ↪g vertexGlue H₁ H₂ u v := gluingInlEmb (vertexGlueIso H₁ H₂ u v)

/-- The canonical induced graph embedding of `H₂` into `vertexGlue H₁ H₂ u v`. -/
def vertexGlueInrEmb (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    H₂ ↪g vertexGlue H₁ H₂ u v := gluingInrEmb (vertexGlueIso H₁ H₂ u v)

@[simp, grind =] lemma vertexGlueInlEmb_apply (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (a : V₁) :
    vertexGlueInlEmb H₁ H₂ u v a = gluingInl (vertexGlueIso H₁ H₂ u v) a := rfl
@[simp, grind =] lemma vertexGlueInrEmb_apply (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) (b : V₂) :
    vertexGlueInrEmb H₁ H₂ u v b = gluingInr (vertexGlueIso H₁ H₂ u v) b := rfl

/-- `H₁` is contained in `vertexGlue H₁ H₂ u v`. -/
theorem vertexGlue_isContained_left (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : H₁ ⊑ vertexGlue H₁ H₂ u v := ⟨(vertexGlueInlEmb H₁ H₂ u v).toCopy⟩

/-- `H₂` is contained in `vertexGlue H₁ H₂ u v`. -/
theorem vertexGlue_isContained_right (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : H₂ ⊑ vertexGlue H₁ H₂ u v := ⟨(vertexGlueInrEmb H₁ H₂ u v).toCopy⟩

/-- Gluing two bipartite graphs along vertices `u ∈ A₁` and `v ∈ A₂` yields a bipartite graph
with combined bipartition `(inl '' A₁ ∪ inr '' A₂, inl '' B₁ ∪ inr '' B₂)`. -/
theorem vertexGlue_isBipartiteWith {A₁ B₁ : Set V₁} {A₂ B₂ : Set V₂}
    (h₁ : H₁.IsBipartiteWith A₁ B₁) (h₂ : H₂.IsBipartiteWith A₂ B₂)
    (hu : u ∈ A₁) (hv : v ∈ A₂) :
    (vertexGlue H₁ H₂ u v).IsBipartiteWith
      (gluingInl (vertexGlueIso H₁ H₂ u v) '' A₁ ∪ gluingInr (vertexGlueIso H₁ H₂ u v) '' A₂)
      (gluingInl (vertexGlueIso H₁ H₂ u v) '' B₁ ∪ gluingInr (vertexGlueIso H₁ H₂ u v) '' B₂) := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ (⟨a₁, ha₁, rfl⟩ | ⟨a₂, ha₂, rfl⟩) (⟨b₁, hb₁, hEq⟩ | ⟨b₂, hb₂, hEq⟩)
    · rw [gluingInl_inj] at hEq; exact Set.disjoint_left.mp h₁.disjoint ha₁ (hEq ▸ hb₁)
    · obtain ⟨rfl, rfl⟩ := vertexGlue_inl_eq_inr_iff.mp hEq.symm
      exact Set.disjoint_left.mp h₂.disjoint hv hb₂
    · obtain ⟨rfl, rfl⟩ := vertexGlue_inl_eq_inr_iff.mp hEq
      exact Set.disjoint_left.mp h₁.disjoint hu hb₁
    · rw [gluingInr_inj] at hEq; exact Set.disjoint_left.mp h₂.disjoint ha₂ (hEq ▸ hb₂)
  · intro x y hadj; rw [vertexGlue_def, glue_adj_def] at hadj
    rcases hadj with ⟨a₁, a₂, rfl, rfl, hAdj⟩ | ⟨b₁, b₂, rfl, rfl, hAdj⟩
    · rcases h₁.mem_of_adj hAdj with ⟨ha₁, ha₂⟩ | ⟨ha₁, ha₂⟩
      · exact Or.inl ⟨Or.inl ⟨a₁, ha₁, rfl⟩, Or.inl ⟨a₂, ha₂, rfl⟩⟩
      · exact Or.inr ⟨Or.inl ⟨a₁, ha₁, rfl⟩, Or.inl ⟨a₂, ha₂, rfl⟩⟩
    · rcases h₂.mem_of_adj hAdj with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
      · exact Or.inl ⟨Or.inr ⟨b₁, hb₁, rfl⟩, Or.inr ⟨b₂, hb₂, rfl⟩⟩
      · exact Or.inr ⟨Or.inr ⟨b₁, hb₁, rfl⟩, Or.inr ⟨b₂, hb₂, rfl⟩⟩

private lemma exists_isBipartiteWith_mem_left {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) (w : V) : ∃ A B : Set V, G.IsBipartiteWith A B ∧ w ∈ A := by
  obtain ⟨c⟩ := hG
  have hfin2 : ∀ a b d : Fin 2, a ≠ b → a ≠ d → b = d := by decide
  refine ⟨{x | c x = c w}, {x | c x ≠ c w}, ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂ h₁, ?_⟩, rfl⟩
  intro x y hadj
  by_cases hx : c x = c w
  · exact Or.inl ⟨hx, fun hy ↦ c.valid hadj (hx.trans hy.symm)⟩
  · exact Or.inr ⟨hx, hfin2 (c x) (c y) (c w) (c.valid hadj) hx⟩

/-- Gluing any two bipartite graphs at any pair of vertices yields a bipartite graph. -/
theorem vertexGlue_isBipartite (h₁ : H₁.IsBipartite) (h₂ : H₂.IsBipartite) :
    (vertexGlue H₁ H₂ u v).IsBipartite := by
  obtain ⟨A₁, B₁, hB₁, hu⟩ := exists_isBipartiteWith_mem_left h₁ u
  obtain ⟨A₂, B₂, hB₂, hv⟩ := exists_isBipartiteWith_mem_left h₂ v
  exact (vertexGlue_isBipartiteWith hB₁ hB₂ hu hv).isBipartite

/-- Explicit copy of `vertexGlue H₁ H₂ u v` in `G` built from two copies `f₁ : Copy H₁ G`
and `f₂ : Copy H₂ G` meeting precisely at `f₁ u = f₂ v`. -/
def vertexGlueCopy {V : Type*} {G : SimpleGraph V} (f₁ : Copy H₁ G) (f₂ : Copy H₂ G)
    (huv : f₁ u = f₂ v) (hdisj : ∀ x y, f₁ x = f₂ y → x = u ∧ y = v) :
    Copy (vertexGlue H₁ H₂ u v) G where
  toHom :=
    { toFun := vertexGlueLift (H₁ := H₁) (H₂ := H₂) f₁ f₂ huv
      map_rel' := by
        intro x y hadj; rw [vertexGlue_def, glue_adj_def] at hadj
        rcases hadj with ⟨a₁, a₂, rfl, rfl, hAdj⟩ | ⟨b₁, b₂, rfl, rfl, hAdj⟩
        · exact f₁.toHom.map_adj hAdj
        · exact f₂.toHom.map_adj hAdj }
  injective' := fun x y hEq ↦ Quotient.inductionOn₂ x y (fun p q hEq ↦ by
    rcases p with a₁ | b₁ <;> rcases q with a₂ | b₂
    · exact congrArg (gluingInl (vertexGlueIso H₁ H₂ u v)) (f₁.injective hEq)
    · exact vertexGlue_inl_eq_inr_iff.mpr (hdisj a₁ b₂ hEq)
    · exact (vertexGlue_inl_eq_inr_iff.mpr (hdisj a₂ b₁ hEq.symm)).symm
    · exact congrArg (gluingInr (vertexGlueIso H₁ H₂ u v)) (f₂.injective hEq)) hEq

@[simp, grind =] lemma vertexGlueCopy_inl {V : Type*} {G : SimpleGraph V}
    (f₁ : Copy H₁ G) (f₂ : Copy H₂ G) (huv : f₁ u = f₂ v)
    (hdisj : ∀ x y, f₁ x = f₂ y → x = u ∧ y = v) (a : V₁) :
    vertexGlueCopy f₁ f₂ huv hdisj (gluingInl (vertexGlueIso H₁ H₂ u v) a) = f₁ a := rfl
@[simp, grind =] lemma vertexGlueCopy_inr {V : Type*} {G : SimpleGraph V}
    (f₁ : Copy H₁ G) (f₂ : Copy H₂ G) (huv : f₁ u = f₂ v)
    (hdisj : ∀ x y, f₁ x = f₂ y → x = u ∧ y = v) (b : V₂) :
    vertexGlueCopy f₁ f₂ huv hdisj (gluingInr (vertexGlueIso H₁ H₂ u v) b) = f₂ b := rfl

/-- If `f₁ : Copy H₁ G` and `f₂ : Copy H₂ G` agree at `u` and `v` and are otherwise
vertex-disjoint, then `G` contains a copy of `vertexGlue H₁ H₂ u v`. -/
theorem vertexGlue_copy_of_disjoint_except {V : Type*} {G : SimpleGraph V}
    (f₁ : Copy H₁ G) (f₂ : Copy H₂ G) (huv : f₁ u = f₂ v)
    (hdisj : ∀ x y, f₁ x = f₂ y → x = u ∧ y = v) :
    vertexGlue H₁ H₂ u v ⊑ G := ⟨vertexGlueCopy f₁ f₂ huv hdisj⟩

/-- Vertex-count formula `|V(H₁^u ⊙ H₂^v)| = |V₁| + |V₂| - 1`. -/
theorem card_vertexGlue [Fintype V₁] [Fintype V₂]
    [Fintype (GluingVertex (vertexGlueIso H₁ H₂ u v))] :
    Fintype.card (GluingVertex (vertexGlueIso H₁ H₂ u v)) =
      Fintype.card V₁ + Fintype.card V₂ - 1 := by
  have hadd := card_gluingVertex_add (vertexGlueIso H₁ H₂ u v)
  have h1 : Fintype.card ({u} : Set V₁) = 1 := Fintype.card_unique; omega

/-- Every non-glued left vertex `a ≠ u` retains its original degree in `vertexGlue H₁ H₂ u v`. -/
theorem degree_vertexGlue_inl_of_ne {a : V₁} (ha : a ≠ u)
    [Fintype ((vertexGlue H₁ H₂ u v).neighborSet (gluingInl (vertexGlueIso H₁ H₂ u v) a))]
    [Fintype (H₁.neighborSet a)] :
    (vertexGlue H₁ H₂ u v).degree (gluingInl (vertexGlueIso H₁ H₂ u v) a) = H₁.degree a := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine (Fintype.card_congr (Equiv.ofBijective
    (fun x : H₁.neighborSet a ↦
      ⟨gluingInl (vertexGlueIso H₁ H₂ u v) x.1, (vertexGlue_adj_inl_inl a x.1).mpr x.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (gluingInl_injective _ (congrArg Subtype.val h)), ?_⟩)).symm
  rintro ⟨w, hw⟩
  rcases gluingVertex_eq_inl_or_inr (vertexGlueIso H₁ H₂ u v) w with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · exact ⟨⟨a', (vertexGlue_adj_inl_inl a a').mp hw⟩, rfl⟩
  · rw [mem_neighborSet, vertexGlue_adj_inl_inr] at hw
    rcases hw with ⟨hau, _⟩ | ⟨hbv, hadj⟩
    · exact (ha hau).elim
    · exact ⟨⟨u, hadj⟩, Subtype.ext (vertexGlue_inl_eq_inr_iff.mpr ⟨rfl, hbv⟩)⟩

/-- Every non-glued right vertex `b ≠ v` retains its original degree in `vertexGlue H₁ H₂ u v`. -/
theorem degree_vertexGlue_inr_of_ne {b : V₂} (hb : b ≠ v)
    [Fintype ((vertexGlue H₁ H₂ u v).neighborSet (gluingInr (vertexGlueIso H₁ H₂ u v) b))]
    [Fintype (H₂.neighborSet b)] :
    (vertexGlue H₁ H₂ u v).degree (gluingInr (vertexGlueIso H₁ H₂ u v) b) = H₂.degree b := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine (Fintype.card_congr (Equiv.ofBijective
    (fun y : H₂.neighborSet b ↦
      ⟨gluingInr (vertexGlueIso H₁ H₂ u v) y.1, (vertexGlue_adj_inr_inr b y.1).mpr y.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (gluingInr_injective _ (congrArg Subtype.val h)), ?_⟩)).symm
  rintro ⟨w, hw⟩
  rcases gluingVertex_eq_inl_or_inr (vertexGlueIso H₁ H₂ u v) w with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · rw [mem_neighborSet, vertexGlue_adj_inr_inl] at hw
    rcases hw with ⟨hau, hadj⟩ | ⟨hbv, _⟩
    · exact ⟨⟨v, hadj.symm⟩, Subtype.ext (vertexGlue_inr_eq_inl_iff.mpr ⟨hau, rfl⟩)⟩
    · exact (hb hbv).elim
  · exact ⟨⟨b', (vertexGlue_adj_inr_inr b b').mp hw⟩, rfl⟩

/-- The glued center vertex has degree `H₁.degree u + H₂.degree v` in `vertexGlue H₁ H₂ u v`. -/
theorem degree_vertexGlue_center
    [Fintype ((vertexGlue H₁ H₂ u v).neighborSet (gluingInl (vertexGlueIso H₁ H₂ u v) u))]
    [Fintype (H₁.neighborSet u)] [Fintype (H₂.neighborSet v)] :
    (vertexGlue H₁ H₂ u v).degree (gluingInl (vertexGlueIso H₁ H₂ u v) u) =
      H₁.degree u + H₂.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    ← Fintype.card_sum]
  refine (Fintype.card_congr (Equiv.ofBijective
    (fun (z : H₁.neighborSet u ⊕ H₂.neighborSet v) ↦ match z with
      | .inl x => ⟨gluingInl (vertexGlueIso H₁ H₂ u v) x.1, (vertexGlue_adj_inl_inl u x.1).mpr x.2⟩
      | .inr y => ⟨gluingInr (vertexGlueIso H₁ H₂ u v) y.1,
          (vertexGlue_adj_inl_inr u y.1).mpr (Or.inl ⟨rfl, y.2⟩)⟩)
    ⟨?_, ?_⟩)).symm
  · rintro (x₁ | y₁) (x₂ | y₂) h
    · exact congrArg Sum.inl (Subtype.ext (gluingInl_injective _ (congrArg Subtype.val h)))
    · exact (H₁.ne_of_adj x₁.2 (vertexGlue_inl_eq_inr_iff.mp (congrArg Subtype.val h)).1.symm).elim
    · exact (H₁.ne_of_adj x₂.2 (vertexGlue_inr_eq_inl_iff.mp (congrArg Subtype.val h)).1.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (gluingInr_injective _ (congrArg Subtype.val h)))
  · rintro ⟨w, hw⟩
    rcases gluingVertex_eq_inl_or_inr (vertexGlueIso H₁ H₂ u v) w with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · exact ⟨.inl ⟨a', (vertexGlue_adj_inl_inl u a').mp hw⟩, rfl⟩
    · rw [mem_neighborSet, vertexGlue_adj_inl_inr] at hw
      rcases hw with ⟨_, hadj⟩ | ⟨_, hadj⟩
      · exact ⟨.inr ⟨b', hadj⟩, rfl⟩
      · exact (H₁.loopless.irrefl u hadj).elim

end VertexGlueAPI

/-- Isomorphisms `e₁ : H₁ ≃g H₁'`, `e₂ : H₂ ≃g H₂'` carrying `u ↦ u'`, `v ↦ v'` induce
`vertexGlue H₁ H₂ u v ≃g vertexGlue H₁' H₂' u' v'`. -/
def vertexGlueCongr {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {H₁' : SimpleGraph V₁'} {H₂' : SimpleGraph V₂'} {u : V₁} {v : V₂} {u' : V₁'} {v' : V₂'}
    (e₁ : H₁ ≃g H₁') (e₂ : H₂ ≃g H₂') (hu : e₁ u = u') (hv : e₂ v = v') :
    vertexGlue H₁ H₂ u v ≃g vertexGlue H₁' H₂' u' v' where
  toFun := vertexGlueLift (H₁ := H₁) (H₂ := H₂)
    (fun a ↦ gluingInl (vertexGlueIso H₁' H₂' u' v') (e₁ a))
    (fun b ↦ gluingInr (vertexGlueIso H₁' H₂' u' v') (e₂ b))
    (by rw [hu, hv, vertexGlue_inl_center_eq_inr_center])
  invFun := vertexGlueLift (H₁ := H₁') (H₂ := H₂')
    (fun a' ↦ gluingInl (vertexGlueIso H₁ H₂ u v) (e₁.symm a'))
    (fun b' ↦ gluingInr (vertexGlueIso H₁ H₂ u v) (e₂.symm b'))
    (by rw [← hu, ← hv, e₁.symm_apply_apply, e₂.symm_apply_apply,
      vertexGlue_inl_center_eq_inr_center])
  left_inv := fun x ↦ Quotient.inductionOn x fun
    | .inl a => congrArg (gluingInl _) (e₁.symm_apply_apply a)
    | .inr b => congrArg (gluingInr _) (e₂.symm_apply_apply b)
  right_inv := fun y ↦ Quotient.inductionOn y fun
    | .inl a' => congrArg (gluingInl _) (e₁.apply_symm_apply a')
    | .inr b' => congrArg (gluingInr _) (e₂.apply_symm_apply b')
  map_rel_iff' := fun {x y} ↦ Quotient.inductionOn₂ x y fun p q ↦ by
    rcases p with a₁ | b₁ <;> rcases q with a₂ | b₂
    · simp [← gluingInl_def, e₁.map_adj_iff]
    · simp [← gluingInl_def, ← gluingInr_def, ← hu, ← hv, e₁.map_adj_iff, e₂.map_adj_iff]
    · simp [← gluingInl_def, ← gluingInr_def, ← hu, ← hv, e₁.map_adj_iff, e₂.map_adj_iff]
    · simp [← gluingInr_def, e₂.map_adj_iff]

@[simp, grind =] lemma vertexGlueCongr_inl {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {H₁' : SimpleGraph V₁'} {H₂' : SimpleGraph V₂'} {u : V₁} {v : V₂} {u' : V₁'} {v' : V₂'}
    (e₁ : H₁ ≃g H₁') (e₂ : H₂ ≃g H₂') (hu : e₁ u = u') (hv : e₂ v = v') (a : V₁) :
    vertexGlueCongr e₁ e₂ hu hv (gluingInl (vertexGlueIso H₁ H₂ u v) a) =
      gluingInl (vertexGlueIso H₁' H₂' u' v') (e₁ a) := rfl
@[simp, grind =] lemma vertexGlueCongr_inr {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {H₁' : SimpleGraph V₁'} {H₂' : SimpleGraph V₂'} {u : V₁} {v : V₂} {u' : V₁'} {v' : V₂'}
    (e₁ : H₁ ≃g H₁') (e₂ : H₂ ≃g H₂') (hu : e₁ u = u') (hv : e₂ v = v') (b : V₂) :
    vertexGlueCongr e₁ e₂ hu hv (gluingInr (vertexGlueIso H₁ H₂ u v) b) =
      gluingInr (vertexGlueIso H₁' H₂' u' v') (e₂ b) := rfl

end VertexGlue

/-! ### 2. Bipartite Extremal Number `ex(n, m, H)` and Zarankiewicz Number `z(n, m, H[L, R])` -/

section BipartiteExtremalAndZarankiewicz

/-- The bipartite extremal number `ex(n, m, H)`: maximum edges in an `H`-free subgraph of
`completeBipartiteGraph (Fin n) (Fin m)`. -/
noncomputable def bipartiteExtremalNumber (n m : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ := by
  classical
  exact Finset.sup (Finset.univ.filter fun G : SimpleGraph (Fin n ⊕ Fin m) ↦
    G ≤ completeBipartiteGraph (Fin n) (Fin m) ∧ H.Free G) (#·.edgeFinset)

private lemma map_sumCongr_le_completeBipartiteGraph {A B A' B' : Type*}
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B) (eA : A ≃ A') (eB : B ≃ B') :
    G.map (Equiv.sumCongr eA eB).toEmbedding ≤ completeBipartiteGraph A' B' := by
  rintro x y ⟨_, u, v, huv, rfl, rfl⟩; have hcb := hG huv
  rcases u with a | b <;> rcases v with a' | b' <;> simp_all

private lemma map_sumComm_le_completeBipartiteGraph {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B) :
    G.map (Equiv.sumComm A B).toEmbedding ≤ completeBipartiteGraph B A := by
  rintro x y ⟨_, u, v, huv, rfl, rfl⟩; have hcb := hG huv
  rcases u with a | b <;> rcases v with a' | b' <;> simp_all

/-- `bipartiteExtremalNumber n m H ≤ k` iff every `H`-free subgraph of `K_{n, m}` has at most
`k` edges. -/
theorem bipartiteExtremalNumber_le_iff {n m k : ℕ} {W : Type*} {H : SimpleGraph W} :
    bipartiteExtremalNumber n m H ≤ k ↔
      ∀ ⦃G : SimpleGraph (Fin n ⊕ Fin m)⦄ [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph (Fin n) (Fin m) → H.Free G → #G.edgeFinset ≤ k := by
  classical
  simp only [bipartiteExtremalNumber, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun h G _ hG hf ↦ by convert h G ⟨hG, hf⟩, fun h G ⟨hG, hf⟩ ↦ by convert h hG hf⟩

/-- `k < bipartiteExtremalNumber n m H` iff some `H`-free subgraph of `K_{n, m}` has more than
`k` edges. -/
theorem lt_bipartiteExtremalNumber_iff {n m k : ℕ} {W : Type*} {H : SimpleGraph W} :
    k < bipartiteExtremalNumber n m H ↔
      ∃ (G : SimpleGraph (Fin n ⊕ Fin m)) (_ : DecidableRel G.Adj),
        G ≤ completeBipartiteGraph (Fin n) (Fin m) ∧ H.Free G ∧ k < #G.edgeFinset := by
  classical
  simp only [bipartiteExtremalNumber, Finset.lt_sup_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨G, ⟨hG, hf⟩, hlt⟩ ↦ ⟨G, inferInstance, hG, hf, by convert hlt⟩,
    fun ⟨G, _, hG, hf, hlt⟩ ↦ ⟨G, ⟨hG, hf⟩, by convert hlt⟩⟩

/-- Any `H`-free subgraph `G ≤ completeBipartiteGraph A B` has at most
`bipartiteExtremalNumber (Fintype.card A) (Fintype.card B) H` edges. -/
theorem card_edgeFinset_le_bipartiteExtremalNumber {A B W : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {H : SimpleGraph W}
    (hG : G ≤ completeBipartiteGraph A B) (hfree : H.Free G) :
    #G.edgeFinset ≤ bipartiteExtremalNumber (Fintype.card A) (Fintype.card B) H := by
  classical
  let e := Equiv.sumCongr (Fintype.equivFin A) (Fintype.equivFin B)
  rw [Iso.card_edgeFinset_eq (.map e G)]
  exact bipartiteExtremalNumber_le_iff.mp le_rfl
    (map_sumCongr_le_completeBipartiteGraph hG (Fintype.equivFin A) (Fintype.equivFin B))
    ((free_congr .refl (.map e G)).mp hfree)

/-- If `G ≤ completeBipartiteGraph A B` has more than `ex(|A|, |B|, H)` edges, then `H ⊑ G`. -/
theorem exists_copy_of_bipartiteExtremalNumber_lt {A B W : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {H : SimpleGraph W}
    (hG : G ≤ completeBipartiteGraph A B)
    (hlt : bipartiteExtremalNumber (Fintype.card A) (Fintype.card B) H < #G.edgeFinset) :
    H ⊑ G := by
  contrapose hlt; push Not; exact card_edgeFinset_le_bipartiteExtremalNumber hG hlt

/-- `ex(n, m, H) ≤ ex(n + m, H)`. -/
theorem bipartiteExtremalNumber_le_extremalNumber (n m : ℕ) {W : Type*} (H : SimpleGraph W) :
    bipartiteExtremalNumber n m H ≤ extremalNumber (n + m) H := by
  rw [bipartiteExtremalNumber_le_iff]; intro G _ _ hfree
  simpa [Fintype.card_sum] using card_edgeFinset_le_extremalNumber (H := H) hfree

/-- Monotonicity of `bipartiteExtremalNumber` under subgraph containment `H₁ ⊑ H₂`. -/
theorem bipartiteExtremalNumber_mono {n m : ℕ} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h : H₁ ⊑ H₂) :
    bipartiteExtremalNumber n m H₁ ≤ bipartiteExtremalNumber n m H₂ := by
  rw [bipartiteExtremalNumber_le_iff]; intro G _ hG hfree
  simpa using card_edgeFinset_le_bipartiteExtremalNumber hG (fun h₂ ↦ hfree (h.trans h₂))

/-- Isomorphic forbidden graphs have equal bipartite extremal numbers. -/
theorem bipartiteExtremalNumber_congr {n₁ n₂ m₁ m₂ : ℕ} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hn : n₁ = n₂) (hm : m₁ = m₂) (e : H₁ ≃g H₂) :
    bipartiteExtremalNumber n₁ m₁ H₁ = bipartiteExtremalNumber n₂ m₂ H₂ := by
  subst hn hm
  exact le_antisymm
    (bipartiteExtremalNumber_mono ⟨e.toCopy⟩) (bipartiteExtremalNumber_mono ⟨e.symm.toCopy⟩)

/-- `G : SimpleGraph (A ⊕ B)` contains a *part-preserving copy* of `(H, L, R)` if there exists
`f : Copy H G` mapping `L` into `Sum.inl` and `R` into `Sum.inr`. -/
def IsPartPreservingCopy {W : Type*} (H : SimpleGraph W) (L R : Set W)
    {A B : Type*} (G : SimpleGraph (A ⊕ B)) : Prop :=
  ∃ f : Copy H G, (∀ x ∈ L, ∃ a, f x = Sum.inl a) ∧ (∀ y ∈ R, ∃ b, f y = Sum.inr b)

/-- Definitional expansion of `SimpleGraph.IsPartPreservingCopy`. -/
theorem isPartPreservingCopy_def {W A B : Type*} (H : SimpleGraph W) (L R : Set W)
    (G : SimpleGraph (A ⊕ B)) :
    IsPartPreservingCopy H L R G =
      ∃ f : Copy H G, (∀ x ∈ L, ∃ a, f x = Sum.inl a) ∧ (∀ y ∈ R, ∃ b, f y = Sum.inr b) := rfl

@[simp, grind =] theorem isPartPreservingCopy_iff {W A B : Type*} {H : SimpleGraph W}
    {L R : Set W} {G : SimpleGraph (A ⊕ B)} :
    IsPartPreservingCopy H L R G ↔
      ∃ f : Copy H G, (∀ x ∈ L, ∃ a, f x = Sum.inl a) ∧ (∀ y ∈ R, ∃ b, f y = Sum.inr b) := Iff.rfl

/-- Any part-preserving copy of `(H, L, R)` in `G` witnesses `H ⊑ G`. -/
theorem IsPartPreservingCopy.isContained {W A B : Type*} {H : SimpleGraph W} {L R : Set W}
    {G : SimpleGraph (A ⊕ B)} (h : IsPartPreservingCopy H L R G) : H ⊑ G :=
  let ⟨f, _⟩ := h; ⟨f⟩

/-- Part-preserving copies persist in supergraphs on the same bipartition. -/
theorem IsPartPreservingCopy.mono_graph {W A B : Type*} {H : SimpleGraph W} {L R : Set W}
    {G₁ G₂ : SimpleGraph (A ⊕ B)} (h : IsPartPreservingCopy H L R G₁) (hle : G₁ ≤ G₂) :
    IsPartPreservingCopy H L R G₂ :=
  let ⟨f, hL, hR⟩ := h; ⟨(Copy.ofLE G₁ G₂ hle).comp f, hL, hR⟩

private lemma isPartPreservingCopy_map_sumCongr_iff {W A B A' B' : Type*}
    {H : SimpleGraph W} {L R : Set W} {G : SimpleGraph (A ⊕ B)} (eA : A ≃ A') (eB : B ≃ B') :
    IsPartPreservingCopy H L R (G.map (Equiv.sumCongr eA eB).toEmbedding) ↔
      IsPartPreservingCopy H L R G := by
  let e := Equiv.sumCongr eA eB
  refine ⟨fun ⟨f, hL, hR⟩ ↦ ⟨(Iso.map e G).symm.toCopy.comp f,
      fun x hx ↦ let ⟨a', ha'⟩ := hL x hx; ⟨eA.symm a', by change e.symm (f x) = _; rw [ha']; rfl⟩,
      fun y hy ↦ let ⟨b', hb'⟩ := hR y hy; ⟨eB.symm b', by change e.symm (f y) = _; rw [hb']; rfl⟩⟩,
    fun ⟨f, hL, hR⟩ ↦ ⟨(Iso.map e G).toCopy.comp f,
      fun x hx ↦ let ⟨a, ha⟩ := hL x hx; ⟨eA a, by change e (f x) = _; rw [ha]; rfl⟩,
      fun y hy ↦ let ⟨b, hb⟩ := hR y hy; ⟨eB b, by change e (f y) = _; rw [hb]; rfl⟩⟩⟩

private lemma isPartPreservingCopy_map_sumComm_iff {W A B : Type*}
    {H : SimpleGraph W} {L R : Set W} {G : SimpleGraph (A ⊕ B)} :
    IsPartPreservingCopy H R L (G.map (Equiv.sumComm A B).toEmbedding) ↔
      IsPartPreservingCopy H L R G := by
  let e := Equiv.sumComm A B
  refine ⟨fun ⟨f, hR, hL⟩ ↦ ⟨(Iso.map e G).symm.toCopy.comp f,
      fun x hx ↦ let ⟨a, ha⟩ := hL x hx; ⟨a, by change e.symm (f x) = _; rw [ha]; rfl⟩,
      fun y hy ↦ let ⟨b, hb⟩ := hR y hy; ⟨b, by change e.symm (f y) = _; rw [hb]; rfl⟩⟩,
    fun ⟨f, hL, hR⟩ ↦ ⟨(Iso.map e G).toCopy.comp f,
      fun y hy ↦ let ⟨b, hb⟩ := hR y hy; ⟨b, by change e (f y) = _; rw [hb]; rfl⟩,
      fun x hx ↦ let ⟨a, ha⟩ := hL x hx; ⟨a, by change e (f x) = _; rw [ha]; rfl⟩⟩⟩

/-- The asymmetric Zarankiewicz number `z(n, m, H[L, R])`: maximum edges in a subgraph of
`completeBipartiteGraph (Fin n) (Fin m)` containing no part-preserving copy of `(H, L, R)`. -/
noncomputable def zarankiewiczGraph (n m : ℕ) {W : Type*} (H : SimpleGraph W)
    (L R : Set W) : ℕ := by
  classical
  exact Finset.sup (Finset.univ.filter fun G : SimpleGraph (Fin n ⊕ Fin m) ↦
    G ≤ completeBipartiteGraph (Fin n) (Fin m) ∧ ¬ IsPartPreservingCopy H L R G) (#·.edgeFinset)

/-- `zarankiewiczGraph n m H L R ≤ k` iff every subgraph of `K_{n, m}` without a part-preserving
copy of `(H, L, R)` has at most `k` edges. -/
theorem zarankiewiczGraph_le_iff {n m k : ℕ} {W : Type*} {H : SimpleGraph W} {L R : Set W} :
    zarankiewiczGraph n m H L R ≤ k ↔
      ∀ ⦃G : SimpleGraph (Fin n ⊕ Fin m)⦄ [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph (Fin n) (Fin m) →
        ¬ IsPartPreservingCopy H L R G → #G.edgeFinset ≤ k := by
  classical
  simp only [zarankiewiczGraph, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h G _ hG hf ↦ by convert h G ⟨hG, hf⟩, fun h G ⟨hG, hf⟩ ↦ by convert h hG hf⟩

/-- `k < zarankiewiczGraph n m H L R` iff some subgraph of `K_{n, m}` without a part-preserving
copy of `(H, L, R)` has more than `k` edges. -/
theorem lt_zarankiewiczGraph_iff {n m k : ℕ} {W : Type*} {H : SimpleGraph W} {L R : Set W} :
    k < zarankiewiczGraph n m H L R ↔
      ∃ (G : SimpleGraph (Fin n ⊕ Fin m)) (_ : DecidableRel G.Adj),
        G ≤ completeBipartiteGraph (Fin n) (Fin m) ∧
        ¬ IsPartPreservingCopy H L R G ∧ k < #G.edgeFinset := by
  classical
  simp only [zarankiewiczGraph, Finset.lt_sup_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨G, ⟨hG, hf⟩, hlt⟩ ↦ ⟨G, inferInstance, hG, hf, by convert hlt⟩,
    fun ⟨G, _, hG, hf, hlt⟩ ↦ ⟨G, ⟨hG, hf⟩, by convert hlt⟩⟩

/-- Any subgraph `G ≤ completeBipartiteGraph A B` without a part-preserving copy of `(H, L, R)`
has at most `zarankiewiczGraph (Fintype.card A) (Fintype.card B) H L R` edges. -/
theorem card_edgeFinset_le_zarankiewiczGraph {A B W : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {H : SimpleGraph W} {L R : Set W}
    (hG : G ≤ completeBipartiteGraph A B) (hfree : ¬ IsPartPreservingCopy H L R G) :
    #G.edgeFinset ≤ zarankiewiczGraph (Fintype.card A) (Fintype.card B) H L R := by
  classical
  let e := Equiv.sumCongr (Fintype.equivFin A) (Fintype.equivFin B)
  rw [Iso.card_edgeFinset_eq (.map e G)]
  exact zarankiewiczGraph_le_iff.mp le_rfl
    (map_sumCongr_le_completeBipartiteGraph hG (Fintype.equivFin A) (Fintype.equivFin B))
    (fun h ↦ hfree ((isPartPreservingCopy_map_sumCongr_iff _ _).mp h))

/-- If `G ≤ completeBipartiteGraph A B` has more than `z(|A|, |B|, H[L, R])` edges, then `G`
contains a part-preserving copy of `(H, L, R)`. -/
theorem exists_partPreservingCopy_of_zarankiewiczGraph_lt {A B W : Type*} [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} [DecidableRel G.Adj] {H : SimpleGraph W} {L R : Set W}
    (hG : G ≤ completeBipartiteGraph A B)
    (hlt : zarankiewiczGraph (Fintype.card A) (Fintype.card B) H L R < #G.edgeFinset) :
    IsPartPreservingCopy H L R G := by
  contrapose hlt; push Not; exact card_edgeFinset_le_zarankiewiczGraph hG hlt

/-- `ex(n, m, H) ≤ z(n, m, H[L, R])`. -/
theorem bipartiteExtremalNumber_le_zarankiewiczGraph (n m : ℕ) {W : Type*}
    (H : SimpleGraph W) (L R : Set W) :
    bipartiteExtremalNumber n m H ≤ zarankiewiczGraph n m H L R := by
  rw [bipartiteExtremalNumber_le_iff]; intro G _ hG hfree
  simpa using card_edgeFinset_le_zarankiewiczGraph hG (fun h ↦ hfree h.isContained)

/-- Part-swapping symmetry: `z(n, m, H[L, R]) = z(m, n, H[R, L])`. -/
theorem zarankiewiczGraph_comm (n m : ℕ) {W : Type*} (H : SimpleGraph W) (L R : Set W) :
    zarankiewiczGraph n m H L R = zarankiewiczGraph m n H R L := by
  suffices ∀ (a b : ℕ) (S T : Set W),
      zarankiewiczGraph a b H S T ≤ zarankiewiczGraph b a H T S from
    le_antisymm (this n m L R) (this m n R L)
  intro a b S T
  classical
  rw [zarankiewiczGraph_le_iff]; intro G _ hG hfree
  let e := Equiv.sumComm (Fin a) (Fin b)
  rw [Iso.card_edgeFinset_eq (.map e G)]
  simpa using card_edgeFinset_le_zarankiewiczGraph (map_sumComm_le_completeBipartiteGraph hG)
    (fun h ↦ hfree (isPartPreservingCopy_map_sumComm_iff.mp h))

/-- Balanced Zarankiewicz symmetry: `z(n, n, H[L, R]) = z(n, n, H[R, L])`. -/
theorem zarankiewiczGraph_symm (n : ℕ) {W : Type*} (H : SimpleGraph W) (L R : Set W) :
    zarankiewiczGraph n n H L R = zarankiewiczGraph n n H R L :=
  zarankiewiczGraph_comm n n H L R

/-- Isomorphisms preserving the bipartition sets preserve `zarankiewiczGraph`. -/
theorem zarankiewiczGraph_congr {n₁ n₂ m₁ m₂ : ℕ} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {L₁ R₁ : Set W₁} {L₂ R₂ : Set W₂}
    (hn : n₁ = n₂) (hm : m₁ = m₂) (e : H₁ ≃g H₂) (hL : e '' L₁ = L₂) (hR : e '' R₁ = R₂) :
    zarankiewiczGraph n₁ m₁ H₁ L₁ R₁ = zarankiewiczGraph n₂ m₂ H₂ L₂ R₂ := by
  subst hn hm
  have hiff : ∀ G : SimpleGraph (Fin n₁ ⊕ Fin m₁),
      IsPartPreservingCopy H₁ L₁ R₁ G ↔ IsPartPreservingCopy H₂ L₂ R₂ G := fun G ↦ by
    refine ⟨fun ⟨f, hfL, hfR⟩ ↦ ⟨f.comp e.symm.toCopy, ?_, ?_⟩,
      fun ⟨f, hfL, hfR⟩ ↦ ⟨f.comp e.toCopy,
        fun x hx ↦ hfL (e x) (hL ▸ ⟨x, hx, rfl⟩), fun y hy ↦ hfR (e y) (hR ▸ ⟨y, hy, rfl⟩)⟩⟩
    · intro x hx; rw [← hL] at hx; obtain ⟨x₁, hx₁, rfl⟩ := hx; simpa using hfL x₁ hx₁
    · intro y hy; rw [← hR] at hy; obtain ⟨y₁, hy₁, rfl⟩ := hy; simpa using hfR y₁ hy₁
  refine le_antisymm ?_ ?_
  · rw [zarankiewiczGraph_le_iff]; intro G _ hG hfree
    simpa using card_edgeFinset_le_zarankiewiczGraph hG (fun h ↦ hfree ((hiff G).mpr h))
  · rw [zarankiewiczGraph_le_iff]; intro G _ hG hfree
    simpa using card_edgeFinset_le_zarankiewiczGraph hG (fun h ↦ hfree ((hiff G).mp h))

private lemma walk_preserves_part_orientation {W X Y : Type*} {H : SimpleGraph W}
    {A B : Set W} {G : SimpleGraph (X ⊕ Y)}
    (hBip : H.IsBipartiteWith A B) (hG : G ≤ completeBipartiteGraph X Y) (f : Copy H G) :
    ∀ {w₁ w₂ : W}, H.Walk w₁ w₂ →
      ((w₁ ∈ A → ∃ a, f w₁ = Sum.inl a) ∧ (w₁ ∈ B → ∃ b, f w₁ = Sum.inr b)) →
      ((w₂ ∈ A → ∃ a, f w₂ = Sum.inl a) ∧ (w₂ ∈ B → ∃ b, f w₂ = Sum.inr b)) := by
  intro w₁ w₂ p
  induction p with
  | nil => exact id
  | @cons x y _ hxy _ ih =>
    intro hx; apply ih
    have hadjG : (completeBipartiteGraph X Y).Adj (f x) (f y) := hG (f.toHom.map_adj hxy)
    rcases hBip.mem_of_adj hxy with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
    · obtain ⟨a, ha⟩ := hx.1 hxA; rw [ha] at hadjG
      cases hfy : f y with
      | inl _ => rw [hfy] at hadjG; simp at hadjG
      | inr b' =>
        exact ⟨fun hyA' ↦ (Set.disjoint_left.mp hBip.disjoint hyA' hyB).elim, fun _ ↦ ⟨b', rfl⟩⟩
    · obtain ⟨b, hb⟩ := hx.2 hxB; rw [hb] at hadjG
      cases hfy : f y with
      | inl a' =>
        exact ⟨fun _ ↦ ⟨a', rfl⟩, fun hyB' ↦ (Set.disjoint_left.mp hBip.disjoint hyA hyB').elim⟩
      | inr _ => rw [hfy] at hadjG; simp at hadjG

private lemma copy_isPartPreserving_of_mem_left {W X Y : Type*} {H : SimpleGraph W}
    {A B : Set W} {G : SimpleGraph (X ⊕ Y)} (hconn : H.Connected) (hBip : H.IsBipartiteWith A B)
    (hG : G ≤ completeBipartiteGraph X Y) (f : Copy H G) {w₀ : W} (hw₀ : w₀ ∈ A) {a₀ : X}
    (hfw : f w₀ = Sum.inl a₀) :
    (∀ x ∈ A, ∃ a, f x = Sum.inl a) ∧ (∀ y ∈ B, ∃ b, f y = Sum.inr b) := by
  have h0 : (w₀ ∈ A → ∃ a, f w₀ = Sum.inl a) ∧ (w₀ ∈ B → ∃ b, f w₀ = Sum.inr b) :=
    ⟨fun _ ↦ ⟨a₀, hfw⟩, fun hB ↦ (Set.disjoint_left.mp hBip.disjoint hw₀ hB).elim⟩
  have hall : ∀ w, (w ∈ A → ∃ a, f w = Sum.inl a) ∧ (w ∈ B → ∃ b, f w = Sum.inr b) :=
    fun w ↦ let ⟨p⟩ := hconn w₀ w; walk_preserves_part_orientation hBip hG f p h0
  exact ⟨fun x hx ↦ (hall x).1 hx, fun y hy ↦ (hall y).2 hy⟩

/-- Any copy `f : Copy H G` of a connected bipartite graph `(H, A, B)` inside
`G ≤ completeBipartiteGraph X Y` maps `(A, B)` to either `(inl, inr)` or `(inr, inl)`. -/
theorem copy_isPartPreserving_or_swap_of_connected {W X Y : Type*} {H : SimpleGraph W}
    {A B : Set W} {G : SimpleGraph (X ⊕ Y)}
    (hconn : H.Connected) (hBip : H.IsBipartiteWith A B)
    (hG : G ≤ completeBipartiteGraph X Y) (f : Copy H G) :
    ((∀ x ∈ A, ∃ a, f x = Sum.inl a) ∧ (∀ y ∈ B, ∃ b, f y = Sum.inr b)) ∨
    ((∀ x ∈ A, ∃ b, f x = Sum.inr b) ∧ (∀ y ∈ B, ∃ a, f y = Sum.inl a)) := by
  by_cases hA : A.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hA
    cases hfw : f w₀ with
    | inl a₀ => exact Or.inl (copy_isPartPreserving_of_mem_left hconn hBip hG f hw₀ hfw)
    | inr b₀ =>
      let e := Equiv.sumComm X Y
      let f' : Copy H (G.map e.toEmbedding) := (Iso.map e G).toCopy.comp f
      have hall := copy_isPartPreserving_of_mem_left hconn hBip
        (map_sumComm_le_completeBipartiteGraph hG) f' hw₀ (by change e (f w₀) = _; rw [hfw]; rfl)
      exact Or.inr ⟨fun x hx ↦ let ⟨b, hb⟩ := hall.1 x hx
          ⟨b, by simpa [f', e] using congrArg e.symm hb⟩,
        fun y hy ↦ let ⟨a, ha⟩ := hall.2 y hy
          ⟨a, by simpa [f', e] using congrArg e.symm ha⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    by_cases hB : B.Nonempty
    · obtain ⟨w₀, _⟩ := hB
      have hsub : Subsingleton W := ⟨fun x y ↦ by
        by_contra hxy; obtain ⟨p⟩ := hconn x y
        cases p with
        | nil => exact hxy rfl
        | cons hadj _ =>
          rcases hBip.mem_of_adj hadj with ⟨hxA, _⟩ | ⟨_, hyA⟩
          · rw [hA] at hxA; exact hxA
          · rw [hA] at hyA; exact hyA⟩
      cases hfw : f w₀ with
      | inr b₀ =>
        exact Or.inl ⟨fun _ hx ↦ by rw [hA] at hx; exact hx.elim,
          fun y _ ↦ ⟨b₀, Subsingleton.elim y w₀ ▸ hfw⟩⟩
      | inl a₀ =>
        exact Or.inr ⟨fun _ hx ↦ by rw [hA] at hx; exact hx.elim,
          fun y _ ↦ ⟨a₀, Subsingleton.elim y w₀ ▸ hfw⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      exact Or.inl ⟨fun _ hx ↦ by rw [hA] at hx; exact hx.elim,
        fun _ hy ↦ by rw [hB] at hy; exact hy.elim⟩

/-- For connected bipartite `H` with bipartition `(A, B)` and `u ∈ A`, `v ∈ B`,
`z(n, m, H[A, B]) ≤ ex(n, m, H^u ⊙ H^v)`. -/
theorem zarankiewiczGraph_le_bipartiteExtremalNumber_vertexGlue {n m : ℕ} {W : Type*}
    {H : SimpleGraph W} {A B : Set W} {u v : W}
    (hconn : H.Connected) (hBip : H.IsBipartiteWith A B) (hu : u ∈ A) (hv : v ∈ B) :
    zarankiewiczGraph n m H A B ≤ bipartiteExtremalNumber n m (vertexGlue H H u v) := by
  rw [zarankiewiczGraph_le_iff]; intro G _ hG hno
  have hfree : (vertexGlue H H u v).Free G := by
    rintro ⟨f⟩
    let f₁ : Copy H G := f.comp (vertexGlueInlEmb H H u v).toCopy
    let f₂ : Copy H G := f.comp (vertexGlueInrEmb H H u v).toCopy
    have hcenter : f₁ u = f₂ v := by
      change f (gluingInl (vertexGlueIso H H u v) u) = f (gluingInr (vertexGlueIso H H u v) v)
      rw [vertexGlue_inl_center_eq_inr_center]
    rcases copy_isPartPreserving_or_swap_of_connected hconn hBip hG f₁ with h₁ | h₁
    · exact hno ⟨f₁, h₁⟩
    · obtain ⟨b, hb⟩ := h₁.1 u hu
      rcases copy_isPartPreserving_or_swap_of_connected hconn hBip hG f₂ with h₂ | h₂
      · exact hno ⟨f₂, h₂⟩
      · obtain ⟨a, ha⟩ := h₂.2 v hv
        have : (Sum.inr b : Fin n ⊕ Fin m) = Sum.inl a := hb.symm.trans (hcenter.trans ha)
        cases this
  simpa using card_edgeFinset_le_bipartiteExtremalNumber hG hfree

end BipartiteExtremalAndZarankiewicz

/-! ### 3. Critical `r`-Degenerate Graphs -/

section CriticalDegenerate

variable {V W : Type*}

/-- A finite simple graph `G` is *critical `r`-degenerate* if `G` is `r`-subgraph-degenerate and
has a vertex of degree `r` while every other vertex has degree at least `r + 1`. -/
def IsCriticalDegenerate [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop :=
  G.IsSubgraphDegenerate r ∧ ∃ v : V, G.degree v = r ∧ ∀ w : V, w ≠ v → r + 1 ≤ G.degree w

/-- Definitional expansion of `Papers.arxiv_2501_12953.IsCriticalDegenerate`. -/
theorem isCriticalDegenerate_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    IsCriticalDegenerate G r = (G.IsSubgraphDegenerate r ∧
      ∃ v : V, G.degree v = r ∧ ∀ w : V, w ≠ v → r + 1 ≤ G.degree w) := rfl
@[simp, grind =] theorem isCriticalDegenerate_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} :
    IsCriticalDegenerate G r ↔ G.IsSubgraphDegenerate r ∧
      ∃ v : V, G.degree v = r ∧ ∀ w : V, w ≠ v → r + 1 ≤ G.degree w := Iff.rfl

/-- A critical `r`-degenerate graph has a unique vertex of degree `r`. -/
theorem IsCriticalDegenerate.existsUnique_degree_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (h : IsCriticalDegenerate G r) : ∃! v : V, G.degree v = r := by
  obtain ⟨_, v, hv, hrest⟩ := h
  refine ⟨v, hv, fun w hw ↦ ?_⟩; by_contra hne; have := hrest w hne; omega

/-- Graph isomorphisms preserve `Papers.arxiv_2501_12953.IsCriticalDegenerate`. -/
theorem Iso.isCriticalDegenerate_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {r : ℕ} :
    IsCriticalDegenerate G r ↔ IsCriticalDegenerate H r := by
  dsimp only [IsCriticalDegenerate]
  rw [e.isSubgraphDegenerate_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hv, hrest⟩
    refine ⟨e v, by rw [e.degree_eq, hv], fun w hw ↦ ?_⟩
    simpa [e.degree_eq] using hrest (e.symm w) fun h ↦ hw (by rw [← h, e.apply_symm_apply])
  · rintro ⟨v, hv, hrest⟩
    refine ⟨e.symm v, by simpa [e.symm.degree_eq] using hv, fun w hw ↦ ?_⟩
    simpa [e.degree_eq] using hrest (e w) fun h ↦ hw (by rw [← h, e.symm_apply_apply])

/-- For `1 ≤ r`, gluing two copies of a critical `r`-degenerate graph `G` at its unique
degree-`r` vertex yields a graph of minimum degree at least `r + 1`, hence not
`r`-subgraph-degenerate. -/
theorem not_isSubgraphDegenerate_vertexGlue_of_isCriticalDegenerate
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {v : V}
    (hr : 1 ≤ r) (hcrit : IsCriticalDegenerate G r) (hv : G.degree v = r) :
    ¬ (vertexGlue G G v v).IsSubgraphDegenerate r := by
  classical
  have : Fintype (GluingVertex (vertexGlueIso G G v v)) :=
    Fintype.ofEquiv _ (gluingVertexEquivSum (vertexGlueIso G G v v)).symm
  obtain ⟨_, v₀, _, hrest⟩ := hcrit
  have hveq : v = v₀ := by by_contra hne; have := hrest v hne; omega
  subst hveq; intro hdeg
  obtain ⟨x, -, hx⟩ := hdeg Set.univ Set.finite_univ ⟨gluingInl (vertexGlueIso G G v v) v, trivial⟩
  have hxdeg : (vertexGlue G G v v).degree x ≤ r := by
    rw [← ncard_neighborSet]; simpa [neighborSet] using hx
  have hlb : r + 1 ≤ (vertexGlue G G v v).degree x := by
    rcases gluingVertex_eq_inl_or_inr (vertexGlueIso G G v v) x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a = v
      · subst ha; rw [degree_vertexGlue_center, hv]; omega
      · rw [degree_vertexGlue_inl_of_ne ha]; exact hrest a ha
    · by_cases hb : b = v
      · subst hb; rw [← vertexGlue_inl_center_eq_inr_center, degree_vertexGlue_center, hv]; omega
      · rw [degree_vertexGlue_inr_of_ne hb]; exact hrest b hb
  omega

end CriticalDegenerate

/-! ### 4. Conjectures of Section 1 and the `K₂` Sharpness Counterexample -/

section ConjecturesAndSharpness

/-- General bipartite graph-gluing extremal conjecture: for all finite bipartite graphs `H₁, H₂`
with at least two edges each and any `u : W₁`, `v : W₂`,
`ex(n, H₁^u ⊙ H₂^v) = Θ(ex(n, H₁) + ex(n, H₂))`. -/
def GluingExtremalConjecture : Prop :=
  ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
    H₁.IsBipartite → H₂.IsBipartite → 2 ≤ H₁.edgeSet.ncard → 2 ≤ H₂.edgeSet.ncard →
    ∀ (u : W₁) (v : W₂),
      (fun n : ℕ ↦ (extremalNumber n (vertexGlue H₁ H₂ u v) : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ))

/-- Definitional expansion of `SimpleGraph.GluingExtremalConjecture`. -/
theorem gluingExtremalConjecture_def :
    GluingExtremalConjecture ↔
      ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
        H₁.IsBipartite → H₂.IsBipartite → 2 ≤ H₁.edgeSet.ncard → 2 ≤ H₂.edgeSet.ncard →
        ∀ (u : W₁) (v : W₂),
          (fun n : ℕ ↦ (extremalNumber n (vertexGlue H₁ H₂ u v) : ℝ)) =Θ[Filter.atTop]
            (fun n : ℕ ↦ (extremalNumber n H₁ : ℝ) + (extremalNumber n H₂ : ℝ)) := Iff.rfl

/-- Self-gluing extremal conjecture: for every finite bipartite graph `H` with at least two edges
and any `u, v : W`, `ex(n, H^u ⊙ H^v) = Θ(ex(n, H))`. -/
def GluingSelfExtremalConjecture : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
    H.IsBipartite → 2 ≤ H.edgeSet.ncard → ∀ (u v : W),
      (fun n : ℕ ↦ (extremalNumber n (vertexGlue H H u v) : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (extremalNumber n H : ℝ))

/-- Definitional expansion of `SimpleGraph.GluingSelfExtremalConjecture`. -/
theorem gluingSelfExtremalConjecture_def :
    GluingSelfExtremalConjecture ↔
      ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
        H.IsBipartite → 2 ≤ H.edgeSet.ncard → ∀ (u v : W),
          (fun n : ℕ ↦ (extremalNumber n (vertexGlue H H u v) : ℝ)) =Θ[Filter.atTop]
            (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := Iff.rfl

/-- Erdős–Simonovits Zarankiewicz conjecture: for every finite bipartite graph `H` with
bipartition `(A, B)`, `z(n, n, H[A, B]) = Θ(ex(n, n, H))`. -/
def ErdosSimonovitsZarankiewiczConjecture : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (A B : Set W),
    H.IsBipartiteWith A B →
      (fun n : ℕ ↦ (zarankiewiczGraph n n H A B : ℝ)) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (bipartiteExtremalNumber n n H : ℝ))

/-- Definitional expansion of `SimpleGraph.ErdosSimonovitsZarankiewiczConjecture`. -/
theorem erdosSimonovitsZarankiewiczConjecture_def :
    ErdosSimonovitsZarankiewiczConjecture ↔
      ∀ {W : Type} [Fintype W] (H : SimpleGraph W) (A B : Set W),
        H.IsBipartiteWith A B →
          (fun n : ℕ ↦ (zarankiewiczGraph n n H A B : ℝ)) =Θ[Filter.atTop]
            (fun n : ℕ ↦ (bipartiteExtremalNumber n n H : ℝ)) := Iff.rfl

/-- Erdős–Simonovits degeneracy conjecture at parameter `r`: for every finite bipartite graph `H`,
`ex(n, H) = O(n^{2 - 1 / r})` iff `H` is `r`-subgraph-degenerate. -/
def ErdosSimonovitsDegeneracyConjecture (r : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W), H.IsBipartite →
    (((fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (r : ℝ)))) ↔ H.IsSubgraphDegenerate r)

/-- Definitional expansion of `SimpleGraph.ErdosSimonovitsDegeneracyConjecture`. -/
theorem erdosSimonovitsDegeneracyConjecture_def (r : ℕ) :
    ErdosSimonovitsDegeneracyConjecture r ↔
      ∀ {W : Type} [Fintype W] (H : SimpleGraph W), H.IsBipartite →
        (((fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (r : ℝ)))) ↔ H.IsSubgraphDegenerate r) := Iff.rfl

/-- Every `K₂`-free graph has no edges, so `extremalNumber n (completeGraph (Fin 2)) = 0`. -/
theorem extremalNumber_completeGraph_fin_two (n : ℕ) :
    extremalNumber n (completeGraph (Fin 2)) = 0 := by
  rw [← Nat.le_zero, ← Fintype.card_fin n, extremalNumber_le_iff]; intro G _ hfree
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
  induction e with
  | h x y =>
    have hxy : G.Adj x y := mem_edgeFinset.mp he
    refine hfree ⟨⟨⟨fun i ↦ if i = 0 then x else y, ?_⟩, ?_⟩⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | simpa using hxy | simpa using hxy.symm
    · intro i j hEq; fin_cases i <;> fin_cases j
      · rfl
      · change (if (0 : Fin 2) = 0 then x else y) = (if (1 : Fin 2) = 0 then x else y) at hEq
        simp only [↓reduceIte, one_ne_zero] at hEq; exact (hxy.ne hEq).elim
      · change (if (1 : Fin 2) = 0 then x else y) = (if (0 : Fin 2) = 0 then x else y) at hEq
        simp only [one_ne_zero, ↓reduceIte] at hEq; exact (hxy.ne' hEq).elim
      · rfl

/-- Gluing two copies of `K₂` at vertex `0` yields `P₃`, avoided by a matching of `n / 2` edges
on `Fin n`, so `n / 2 ≤ extremalNumber n (vertexGlue K₂ K₂ 0 0)`. -/
theorem div_two_le_extremalNumber_vertexGlue_completeGraph_fin_two (n : ℕ) :
    n / 2 ≤ extremalNumber n
      (vertexGlue (completeGraph (Fin 2)) (completeGraph (Fin 2)) 0 0) := by
  classical
  let H : SimpleGraph (Fin 2) := completeGraph (Fin 2)
  let M : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ i.val / 2 = j.val / 2 ∧ i ≠ j
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  have hfree : (vertexGlue H H 0 0).Free M := by
    rintro ⟨f⟩
    let c := gluingInl (vertexGlueIso H H 0 0) 0
    let x₁ := gluingInl (vertexGlueIso H H 0 0) 1
    let x₂ := gluingInr (vertexGlueIso H H 0 0) 1
    have hm₁ : M.Adj (f c) (f x₁) :=
      f.toHom.map_adj ((vertexGlue_adj_inl_inl 0 1).mpr (by decide))
    have hm₂ : M.Adj (f c) (f x₂) :=
      f.toHom.map_adj ((vertexGlue_adj_inl_inr 0 1).mpr (Or.inl ⟨rfl, by decide⟩))
    have hne : x₁ ≠ x₂ := fun h ↦ absurd (vertexGlue_inl_eq_inr_iff.mp h).1 (by decide)
    have hval₁ : (f c).val ≠ (f x₁).val := Fin.val_ne_of_ne hm₁.2
    have hval₂ : (f c).val ≠ (f x₂).val := Fin.val_ne_of_ne hm₂.2
    have hval₁₂ : (f x₁).val ≠ (f x₂).val := Fin.val_ne_of_ne (fun h ↦ hne (f.injective h))
    have hq₁ := hm₁.1; have hq₂ := hm₂.1; omega
  have hcard : n / 2 ≤ #M.edgeFinset := by
    let emb : Fin (n / 2) → Sym2 (Fin n) :=
      fun k ↦ s(⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩)
    have hmem : ∀ k ∈ (Finset.univ : Finset (Fin (n / 2))), emb k ∈ M.edgeFinset := by
      intro k _; rw [mem_edgeFinset]; refine ⟨by dsimp only; omega, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hinj : Set.InjOn emb (Finset.univ : Finset (Fin (n / 2))) := by
      intro k₁ _ k₂ _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hv := congrArg Fin.val h1; dsimp only at hv; exact Fin.ext (by omega)
      · have hv := congrArg Fin.val h1; dsimp only at hv; omega
    simpa [Fintype.card_fin] using Finset.card_le_card_of_injOn emb hmem hinj
  exact hcard.trans (by simpa using card_edgeFinset_le_extremalNumber hfree)

/-- Sharpness counterexample for `K₂ = completeGraph (Fin 2)`: gluing two copies of `K₂` at `0`
fails `ex(n, K₂^0 ⊙ K₂^0) = Θ(ex(n, K₂))`. -/
theorem not_isTheta_extremalNumber_vertexGlue_completeGraph_fin_two :
    ¬ ((fun n : ℕ ↦ (extremalNumber n
          (vertexGlue (completeGraph (Fin 2)) (completeGraph (Fin 2)) 0 0) : ℝ))
        =Θ[Filter.atTop] (fun n : ℕ ↦ (extremalNumber n (completeGraph (Fin 2)) : ℝ))) := by
  intro hθ
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hθ.isBigO
  rw [Filter.eventually_atTop] at hc; obtain ⟨N, hN⟩ := hc
  let n : ℕ := max N 2
  have hle := hN n (le_max_left N 2)
  rw [extremalNumber_completeGraph_fin_two n] at hle
  simp only [Nat.cast_zero, norm_zero, mul_zero, Real.norm_natCast] at hle
  have hdiv : 1 ≤ n / 2 := by have : 2 ≤ n := le_max_right N 2; omega
  have hpos : (1 : ℝ) ≤
      (extremalNumber n (vertexGlue (completeGraph (Fin 2)) (completeGraph (Fin 2)) 0 0) : ℝ) := by
    exact_mod_cast hdiv.trans (div_two_le_extremalNumber_vertexGlue_completeGraph_fin_two n)
  linarith

/-- Full sharpness witness for `K₂ = completeGraph (Fin 2)`: connected and bipartite with
bipartition `({0}, {1})`, yet gluing two copies at `0` violates `ex(n, H^0 ⊙ H^0) = Θ(ex(n, H))`. -/
theorem completeGraph_fin_two_vertexGlue_counterexample :
    (completeGraph (Fin 2)).Connected ∧
    (completeGraph (Fin 2)).IsBipartiteWith ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) ∧
    (∀ n : ℕ, extremalNumber n (completeGraph (Fin 2)) = 0) ∧
    (∀ n : ℕ, n / 2 ≤ extremalNumber n
      (vertexGlue (completeGraph (Fin 2)) (completeGraph (Fin 2)) 0 0)) ∧
    ¬ ((fun n : ℕ ↦ (extremalNumber n
          (vertexGlue (completeGraph (Fin 2)) (completeGraph (Fin 2)) 0 0) : ℝ))
        =Θ[Filter.atTop] (fun n : ℕ ↦ (extremalNumber n (completeGraph (Fin 2)) : ℝ))) := by
  refine ⟨connected_top, ⟨Set.disjoint_singleton.mpr (by decide), fun x y hxy ↦ ?_⟩,
    extremalNumber_completeGraph_fin_two,
    div_two_le_extremalNumber_vertexGlue_completeGraph_fin_two,
    not_isTheta_extremalNumber_vertexGlue_completeGraph_fin_two⟩
  fin_cases x <;> fin_cases y <;>
    first | exact (hxy rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

end ConjecturesAndSharpness

end Papers.arxiv_2501_12953
