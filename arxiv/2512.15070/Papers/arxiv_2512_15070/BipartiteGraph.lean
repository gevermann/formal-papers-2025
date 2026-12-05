module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander While, Chen Chen, "QUBO
   Formulations for MIP Symmetry Detection", arXiv:2512.15070 (v1),
   https://arxiv.org/abs/2512.15070v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15070.Defs
public import PaperLib.Optimization.IntegerProgramming.SymmetryDetectionGraph
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.Data.Matrix.SupportGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Colored Bipartite Graph Automorphisms and MIP Formulation Symmetry

Formalization of constraint row permutations, the strict separation between semantic MIP symmetry
and syntactic formulation symmetry, the vertex- and edge-colored bipartite graph representation of
a mixed-integer linear program, and the group-theoretic correspondence between colored graph
automorphisms and formulation symmetries. All theorems are proved under standard Lean axioms.

## Main declarations

- **Row-permutation invariance and MIP vs. formulation symmetry separation**:
  `Papers.arxiv_2512_15070.MipProblem.permuteRows`,
  `Papers.arxiv_2512_15070.MipProblem.feasibleSet_permuteRows`,
  `Papers.arxiv_2512_15070.MipProblem.objVal_permuteRows`,
  `Papers.arxiv_2512_15070.MipProblem.feasibleSet_permuteRows_comp_iff`,
  `Papers.arxiv_2512_15070.exists_mipSymmetry_not_formulationSymmetry`.
- **Colored bipartite graph representation**:
  `Papers.arxiv_2512_15070.MipProblem.mipBipartiteAdj`,
  `Papers.arxiv_2512_15070.MipProblem.mipBipartiteGraph`,
  `Papers.arxiv_2512_15070.MipProblem.mipBipartiteGraph_eq_supportGraph`,
  `Papers.arxiv_2512_15070.MipProblem.mipBipartiteGraph_iso_coeff_supportGraph`,
  `Papers.arxiv_2512_15070.MipProblem.isBipartiteWith_mipBipartiteGraph`,
  `Papers.arxiv_2512_15070.MipProblem.mipEdgeWeight`,
  `Papers.arxiv_2512_15070.MipProblem.mipEdgeWeight_symm`,
  `Papers.arxiv_2512_15070.MipProblem.mipBipartiteGraph_adj_iff_mipEdgeWeight_ne_zero`,
  `Papers.arxiv_2512_15070.MipProblem.mipVertexColor`,
  `Papers.arxiv_2512_15070.MipProblem.mipVertexColorObjOnly`,
  `Papers.arxiv_2512_15070.MipProblem.mipColoredGraph`.
- **Colored graph automorphism group and group isomorphisms**:
  `Papers.arxiv_2512_15070.MipProblem.IsColoredGraphAut`,
  `Papers.arxiv_2512_15070.MipProblem.isColoredGraphAut_iff_adj`,
  `Papers.arxiv_2512_15070.MipProblem.isColoredGraphAut_iff_objOnly_of_pure`,
  `Papers.arxiv_2512_15070.MipProblem.coloredGraphAutSubgroup`,
  `Papers.arxiv_2512_15070.MipProblem.coloredGraphAutEquivFormulationSymmetryPair`,
  `Papers.arxiv_2512_15070.MipProblem.coloredGraphAutToVarSymm`,
  `Papers.arxiv_2512_15070.MipProblem.coloredGraphAutToVarSymm_surjective`,
  `Papers.arxiv_2512_15070.MipProblem.coloredGraphAutToVarSymm_injective_iff`,
  `Papers.arxiv_2512_15070.MipProblem.coloredGraphAutEquivFormulationSymmetryOfRowInj`,
  `Papers.arxiv_2512_15070.MipProblem.coloredGraphAutEquivColoredAut`,
  `Papers.arxiv_2512_15070.MipProblem.mipColoredGraph_isSDG`,
  `Papers.arxiv_2512_15070.MipProblem.isFormulationSymmetry_iff_exists_coloredAut`,
  `Papers.arxiv_2512_15070.MipProblem.exists_coloredAut_mipColoredGraph_iff_salvagninSDG`.
- **Counterexample witnesses for vertex domains and duplicate constraints**:
  `Papers.arxiv_2512_15070.exists_objOnlyColoredGraphAut_not_mipSymmetry`,
  `Papers.arxiv_2512_15070.exists_duplicateConstraint_coloredGraphAut_nontrivial_kernel`.

## Source correspondence

Formalizes Section 1.2 (`\label{sec:symmetry}`, lines 88–96) of `00ipco.tex`
(`arXiv:2512.15070v1`) under standard Lean axioms.

## Formalization notes

- Section 1.2 (`00ipco.tex`, lines 95–96) describes coloring variable vertices solely by their
  objective coefficients. On pure-integer ($p = n$) and pure-continuous ($p = 0$) instances this
  coincides with full vertex coloring (`isColoredGraphAut_iff_objOnly_of_pure`), whereas on
  mixed-integer instances ($0 < p < n$), omitting the integrality indicator allows colored
  graph automorphisms that swap integer and continuous variables and fail to preserve
  `feasibleSet` (`exists_objOnlyColoredGraphAut_not_mipSymmetry`); coloring variable vertices by
  `varClassKey` captures both the objective coefficient and the integrality domain.
- Section 1.2 (`00ipco.tex`, lines 88–95) defines the formulation symmetry group on variable
  permutations $\pi \in S_n$ admitting a compatible $\sigma \in S_m$ and identifies it with the
  colored bipartite graph automorphism group. The colored graph automorphism group is canonically
  isomorphic to the pair subgroup `formulationSymmetryPairSubgroup`
  (`coloredGraphAutEquivFormulationSymmetryPair`), projects surjectively onto
  `formulationSymmetrySubgroup` (`coloredGraphAutToVarSymm_surjective`), and is isomorphic to
  `formulationSymmetrySubgroup` via that projection iff constraint rows `(rhs i, coeff i)` are
  pairwise distinct (`coloredGraphAutToVarSymm_injective_iff`,
  `exists_duplicateConstraint_coloredGraphAut_nontrivial_kernel`).
-/

public section

namespace Papers.arxiv_2512_15070

open SimpleGraph
open scoped Matrix

namespace MipProblem

variable {m n : ℕ} (P : MipProblem m n)

/-! ### 1. Row-permutation invariance of the feasible region and objective -/

/-- Permute the linear constraints (rows of `coeff` and entries of `rhs`) of `P` by `σ`. -/
def permuteRows (σ : Equiv.Perm (Fin m)) : MipProblem m n where
  numInt := P.numInt
  numInt_le := P.numInt_le
  obj := P.obj
  coeff := Matrix.of fun i j ↦ P.coeff (σ i) j
  rhs := P.rhs ∘ σ

lemma permuteRows_def (σ : Equiv.Perm (Fin m)) :
    P.permuteRows σ =
      { numInt := P.numInt
        numInt_le := P.numInt_le
        obj := P.obj
        coeff := Matrix.of fun i j ↦ P.coeff (σ i) j
        rhs := P.rhs ∘ σ } := by rfl

@[simp, grind =]
lemma permuteRows_numInt (σ : Equiv.Perm (Fin m)) :
    (P.permuteRows σ).numInt = P.numInt := by rfl

@[simp, grind =]
lemma permuteRows_obj (σ : Equiv.Perm (Fin m)) :
    (P.permuteRows σ).obj = P.obj := by rfl

@[simp, grind =]
lemma permuteRows_coeff_apply (σ : Equiv.Perm (Fin m)) (i : Fin m) (j : Fin n) :
    (P.permuteRows σ).coeff i j = P.coeff (σ i) j := by rfl

@[simp, grind =]
lemma permuteRows_rhs_apply (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (P.permuteRows σ).rhs i = P.rhs (σ i) := by rfl

@[simp]
lemma permuteRows_one : P.permuteRows 1 = P := by
  ext <;> rfl

/-- Permuting the linear constraints of `P` leaves `P.feasibleSet` invariant. -/
@[simp]
theorem feasibleSet_permuteRows (σ : Equiv.Perm (Fin m)) :
    (P.permuteRows σ).feasibleSet = P.feasibleSet := by
  ext x
  simp only [mem_feasibleSet_iff, permuteRows_numInt]
  refine and_congr_left' ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h (σ.symm i)
    simp only [Matrix.mulVec, dotProduct, permuteRows_coeff_apply, permuteRows_rhs_apply,
      Equiv.apply_symm_apply] at hi
    exact hi
  · have hi := h (σ i)
    simpa only [Matrix.mulVec, dotProduct, permuteRows_coeff_apply,
      permuteRows_rhs_apply] using hi

/-- Permuting the linear constraints of `P` leaves the objective function `P.objVal` invariant. -/
theorem objVal_permuteRows (σ : Equiv.Perm (Fin m)) :
    (P.permuteRows σ).objVal = P.objVal := by
  ext x
  simp [objVal_apply]

/-- Composing a variable permutation `π` with any constraint row permutation `σ` preserves
feasibility and objective value on feasible points iff `π` is a MIP symmetry of `P`. -/
theorem feasibleSet_permuteRows_comp_iff
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) :
    ((∀ x : Fin n → ℝ, x ∘ π ∈ (P.permuteRows σ).feasibleSet ↔ x ∈ P.feasibleSet) ∧
      ∀ x : Fin n → ℝ, x ∈ P.feasibleSet →
        (P.permuteRows σ).objVal (x ∘ π) = P.objVal x) ↔ P.IsMipSymmetry π := by
  rw [P.feasibleSet_permuteRows σ, P.objVal_permuteRows σ, P.isMipSymmetry_iff]

/-! ### 2. Colored bipartite graph representation of a MIP -/

/-- Undirected bipartite graph of `P` on vertex set `Fin n ⊕ Fin m`, realized as the bipartite
support graph `P.coeffᵀ.supportGraph` of the transposed constraint matrix. -/
def mipBipartiteGraph : SimpleGraph (Fin n ⊕ Fin m) := P.coeffᵀ.supportGraph

/-- Definitional equality identifying `P.mipBipartiteGraph` with `P.coeffᵀ.supportGraph`. -/
theorem mipBipartiteGraph_eq_supportGraph :
    P.mipBipartiteGraph = P.coeffᵀ.supportGraph := by rfl

/-- Symmetric adjacency relation on `Fin n ⊕ Fin m` linking variable vertex `Sum.inl j` and
constraint vertex `Sum.inr i` whenever `P.coeff i j ≠ 0`. -/
abbrev mipBipartiteAdj := P.mipBipartiteGraph.Adj

lemma mipBipartiteAdj_def (u v : Fin n ⊕ Fin m) :
    P.mipBipartiteAdj u v =
      match u, v with
      | Sum.inl j, Sum.inr i => P.coeff i j ≠ 0
      | Sum.inr i, Sum.inl j => P.coeff i j ≠ 0
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False := by
  rcases u with j₁ | i₁ <;> rcases v with j₂ | i₂
  · exact eq_false (Matrix.supportGraph_not_adj_inl_inl P.coeffᵀ j₁ j₂)
  · exact propext (Matrix.supportGraph_adj_inl_inr P.coeffᵀ j₁ i₂)
  · exact propext (Matrix.supportGraph_adj_inr_inl P.coeffᵀ i₁ j₂)
  · exact eq_false (Matrix.supportGraph_not_adj_inr_inr P.coeffᵀ i₁ i₂)

@[simp, grind =]
lemma mipBipartiteAdj_inl_inr (j : Fin n) (i : Fin m) :
    P.mipBipartiteAdj (Sum.inl j) (Sum.inr i) ↔ P.coeff i j ≠ 0 :=
  Matrix.supportGraph_adj_inl_inr P.coeffᵀ j i

@[simp, grind =]
lemma mipBipartiteAdj_inr_inl (i : Fin m) (j : Fin n) :
    P.mipBipartiteAdj (Sum.inr i) (Sum.inl j) ↔ P.coeff i j ≠ 0 :=
  Matrix.supportGraph_adj_inr_inl P.coeffᵀ i j

@[simp]
lemma not_mipBipartiteAdj_inl_inl (j₁ j₂ : Fin n) :
    ¬ P.mipBipartiteAdj (Sum.inl j₁) (Sum.inl j₂) :=
  Matrix.supportGraph_not_adj_inl_inl P.coeffᵀ j₁ j₂

@[simp]
lemma not_mipBipartiteAdj_inr_inr (i₁ i₂ : Fin m) :
    ¬ P.mipBipartiteAdj (Sum.inr i₁) (Sum.inr i₂) :=
  Matrix.supportGraph_not_adj_inr_inr P.coeffᵀ i₁ i₂

lemma mipBipartiteGraph_adj_eq : P.mipBipartiteGraph.Adj = P.mipBipartiteAdj := by rfl

theorem mipBipartiteGraph_adj_iff (u v : Fin n ⊕ Fin m) :
    P.mipBipartiteGraph.Adj u v ↔ P.mipBipartiteAdj u v := by rfl

lemma mipBipartiteGraph_adj_inl_inr (j : Fin n) (i : Fin m) :
    P.mipBipartiteGraph.Adj (Sum.inl j) (Sum.inr i) ↔ P.coeff i j ≠ 0 :=
  P.mipBipartiteAdj_inl_inr j i

lemma mipBipartiteGraph_adj_inr_inl (i : Fin m) (j : Fin n) :
    P.mipBipartiteGraph.Adj (Sum.inr i) (Sum.inl j) ↔ P.coeff i j ≠ 0 :=
  P.mipBipartiteAdj_inr_inl i j

/-- Graph isomorphism between `P.mipBipartiteGraph` (with variable vertices `Fin n` before
constraint vertices `Fin m`) and `P.coeff.supportGraph` (with row vertices `Fin m` before
column vertices `Fin n`), induced by `Equiv.sumComm (Fin n) (Fin m)`. -/
def mipBipartiteGraph_iso_coeff_supportGraph :
    P.mipBipartiteGraph ≃g P.coeff.supportGraph where
  toEquiv := Equiv.sumComm (Fin n) (Fin m)
  map_rel_iff' {a b} := by
    rcases a with j₁ | i₁ <;> rcases b with j₂ | i₂
    · simp [Matrix.supportGraph_not_adj_inr_inr]
    · simp [Matrix.supportGraph_adj_inr_inl]
    · simp [Matrix.supportGraph_adj_inl_inr]
    · simp [Matrix.supportGraph_not_adj_inl_inl]

@[simp]
lemma mipBipartiteGraph_iso_coeff_supportGraph_apply (v : Fin n ⊕ Fin m) :
    P.mipBipartiteGraph_iso_coeff_supportGraph v = Sum.swap v := by
  rcases v with _ | _ <;> rfl

@[simp]
lemma mipBipartiteGraph_iso_coeff_supportGraph_symm_apply (v : Fin m ⊕ Fin n) :
    P.mipBipartiteGraph_iso_coeff_supportGraph.symm v = Sum.swap v := by
  rcases v with _ | _ <;> rfl

/-- The MIP graph `P.mipBipartiteGraph` is bipartite with variable partition `Set.range Sum.inl`
and constraint partition `Set.range Sum.inr`. -/
theorem isBipartiteWith_mipBipartiteGraph :
    P.mipBipartiteGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)
  mem_of_adj := by
    rintro (j₁ | i₁) (j₂ | i₂) hadj
    · exact False.elim (P.not_mipBipartiteAdj_inl_inl j₁ j₂ hadj)
    · exact Or.inl ⟨⟨j₁, rfl⟩, ⟨i₂, rfl⟩⟩
    · exact Or.inr ⟨⟨i₁, rfl⟩, ⟨j₂, rfl⟩⟩
    · exact False.elim (P.not_mipBipartiteAdj_inr_inr i₁ i₂ hadj)

/-- Edge-weight (edge-color) function on `Fin n ⊕ Fin m`, assigning `P.coeff i j` between variable
vertex `Sum.inl j` and constraint vertex `Sum.inr i` and `0` within each partition. -/
def mipEdgeWeight : (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m) → ℝ
  | Sum.inl j, Sum.inr i => P.coeff i j
  | Sum.inr i, Sum.inl j => P.coeff i j
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

lemma mipEdgeWeight_def (u v : Fin n ⊕ Fin m) :
    P.mipEdgeWeight u v =
      match u, v with
      | Sum.inl j, Sum.inr i => P.coeff i j
      | Sum.inr i, Sum.inl j => P.coeff i j
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inr _, Sum.inr _ => 0 := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> rfl

@[simp, grind =]
lemma mipEdgeWeight_inl_inr (j : Fin n) (i : Fin m) :
    P.mipEdgeWeight (Sum.inl j) (Sum.inr i) = P.coeff i j := by rfl

@[simp, grind =]
lemma mipEdgeWeight_inr_inl (i : Fin m) (j : Fin n) :
    P.mipEdgeWeight (Sum.inr i) (Sum.inl j) = P.coeff i j := by rfl

@[simp, grind =]
lemma mipEdgeWeight_inl_inl (j₁ j₂ : Fin n) :
    P.mipEdgeWeight (Sum.inl j₁) (Sum.inl j₂) = 0 := by rfl

@[simp, grind =]
lemma mipEdgeWeight_inr_inr (i₁ i₂ : Fin m) :
    P.mipEdgeWeight (Sum.inr i₁) (Sum.inr i₂) = 0 := by rfl

/-- Symmetry of the MIP edge-weight function `P.mipEdgeWeight`. -/
theorem mipEdgeWeight_symm (u v : Fin n ⊕ Fin m) :
    P.mipEdgeWeight u v = P.mipEdgeWeight v u := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> rfl

/-- Two vertices of `P.mipBipartiteGraph` are adjacent iff their edge weight is nonzero. -/
theorem mipBipartiteGraph_adj_iff_mipEdgeWeight_ne_zero (u v : Fin n ⊕ Fin m) :
    P.mipBipartiteGraph.Adj u v ↔ P.mipEdgeWeight u v ≠ 0 := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp

/-- Vertex-coloring map of `P.mipBipartiteGraph`, assigning `Sum.inl (P.varClassKey j)` to
variable vertex `Sum.inl j` and `Sum.inr (P.rhs i)` to constraint vertex `Sum.inr i`. -/
def mipVertexColor : (Fin n ⊕ Fin m) → (Bool × ℝ) ⊕ ℝ
  | Sum.inl j => Sum.inl (P.varClassKey j)
  | Sum.inr i => Sum.inr (P.rhs i)

lemma mipVertexColor_def : P.mipVertexColor = Sum.map P.varClassKey P.rhs := by
  ext (j | i) <;> rfl

@[simp, grind =]
lemma mipVertexColor_inl (j : Fin n) :
    P.mipVertexColor (Sum.inl j) = Sum.inl (P.varClassKey j) := by rfl

@[simp, grind =]
lemma mipVertexColor_inr (i : Fin m) :
    P.mipVertexColor (Sum.inr i) = Sum.inr (P.rhs i) := by rfl

/-- Objective-only vertex-coloring map assigning `Sum.inl (P.obj j)` to variable vertex
`Sum.inl j` and `Sum.inr (P.rhs i)` to constraint vertex `Sum.inr i`, omitting variable
integrality domains. -/
def mipVertexColorObjOnly : (Fin n ⊕ Fin m) → ℝ ⊕ ℝ
  | Sum.inl j => Sum.inl (P.obj j)
  | Sum.inr i => Sum.inr (P.rhs i)

lemma mipVertexColorObjOnly_def : P.mipVertexColorObjOnly = Sum.map P.obj P.rhs := by
  ext (j | i) <;> rfl

@[simp, grind =]
lemma mipVertexColorObjOnly_inl (j : Fin n) :
    P.mipVertexColorObjOnly (Sum.inl j) = Sum.inl (P.obj j) := by rfl

@[simp, grind =]
lemma mipVertexColorObjOnly_inr (i : Fin m) :
    P.mipVertexColorObjOnly (Sum.inr i) = Sum.inr (P.rhs i) := by rfl

/-! ### 3. Colored graph automorphism subgroup and formulation symmetry isomorphisms -/

/-- A graph automorphism `e` of `P.mipBipartiteGraph` is a colored graph automorphism if it
preserves both `P.mipVertexColor` on vertices and `P.mipEdgeWeight` on vertex pairs. -/
def IsColoredGraphAut (e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph) : Prop :=
  (∀ v, P.mipVertexColor (e v) = P.mipVertexColor v) ∧
    ∀ u v, P.mipEdgeWeight (e u) (e v) = P.mipEdgeWeight u v

lemma isColoredGraphAut_def (e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph) :
    P.IsColoredGraphAut e =
      ((∀ v, P.mipVertexColor (e v) = P.mipVertexColor v) ∧
        ∀ u v, P.mipEdgeWeight (e u) (e v) = P.mipEdgeWeight u v) := by rfl

@[simp, grind =]
lemma isColoredGraphAut_iff {e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph} :
    P.IsColoredGraphAut e ↔
      (∀ v, P.mipVertexColor (e v) = P.mipVertexColor v) ∧
        ∀ u v, P.mipEdgeWeight (e u) (e v) = P.mipEdgeWeight u v := by rfl

/-- Under vertex-color preservation, preserving `P.mipEdgeWeight` on all vertex pairs is
equivalent to preserving `P.mipEdgeWeight` on adjacent vertices of `P.mipBipartiteGraph`. -/
theorem isColoredGraphAut_iff_adj (e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph) :
    P.IsColoredGraphAut e ↔
      (∀ v, P.mipVertexColor (e v) = P.mipVertexColor v) ∧
        ∀ u v, P.mipBipartiteGraph.Adj u v →
          P.mipEdgeWeight (e u) (e v) = P.mipEdgeWeight u v := by
  rw [P.isColoredGraphAut_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v _ ↦ h u v, fun h u v ↦ ?_⟩
  by_cases hadj : P.mipBipartiteGraph.Adj u v
  · exact h u v hadj
  · have h1 : P.mipEdgeWeight (e u) (e v) = 0 :=
      not_ne_iff.mp ((P.mipBipartiteGraph_adj_iff_mipEdgeWeight_ne_zero (e u) (e v)).not.mp
        (mt e.map_rel_iff.mp hadj))
    have h2 : P.mipEdgeWeight u v = 0 :=
      not_ne_iff.mp ((P.mipBipartiteGraph_adj_iff_mipEdgeWeight_ne_zero u v).not.mp hadj)
    exact h1.trans h2.symm

/-- On pure-continuous (`P.numInt = 0`) and pure-integer (`P.numInt = n`) instances, colored
graph automorphisms coincide with graph automorphisms preserving objective-only vertex colors
and edge weights. -/
theorem isColoredGraphAut_iff_objOnly_of_pure
    (hPure : P.numInt = 0 ∨ P.numInt = n)
    (e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph) :
    P.IsColoredGraphAut e ↔
      (∀ v, P.mipVertexColorObjOnly (e v) = P.mipVertexColorObjOnly v) ∧
        ∀ u v, P.mipEdgeWeight (e u) (e v) = P.mipEdgeWeight u v := by
  rw [P.isColoredGraphAut_iff]
  refine and_congr_left' (forall_congr' fun v ↦ ?_)
  rcases v with j | i
  · rcases e (Sum.inl j) with j' | _
    · simp only [mipVertexColor_inl, mipVertexColorObjOnly_inl, Sum.inl.injEq,
        varClassKey_apply, Prod.mk.injEq, and_iff_right_iff_imp]
      intro _
      rcases hPure with h0 | hn
      · simp [h0]
      · simp [hn, j'.isLt, j.isLt]
    · simp
  · rcases e (Sum.inr i) with _ | _ <;> simp

/-- Subgroup of vertex- and edge-colored graph automorphisms of `P.mipBipartiteGraph`. -/
def coloredGraphAutSubgroup : Subgroup (P.mipBipartiteGraph ≃g P.mipBipartiteGraph) where
  carrier := {e | P.IsColoredGraphAut e}
  one_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' {e₁ e₂} h₁ h₂ :=
    ⟨fun v ↦ (h₁.1 (e₂ v)).trans (h₂.1 v),
      fun u v ↦ (h₁.2 (e₂ u) (e₂ v)).trans (h₂.2 u v)⟩
  inv_mem' {e} h :=
    ⟨fun v ↦ by
      have hv := h.1 (e⁻¹ v)
      rw [RelIso.apply_inv_self] at hv
      exact hv.symm,
     fun u v ↦ by
      have huv := h.2 (e⁻¹ u) (e⁻¹ v)
      rw [RelIso.apply_inv_self, RelIso.apply_inv_self] at huv
      exact huv.symm⟩

@[simp, grind =]
lemma mem_coloredGraphAutSubgroup_iff {e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph} :
    e ∈ P.coloredGraphAutSubgroup ↔ P.IsColoredGraphAut e := by rfl

private def extractVarIndex {P : MipProblem m n} (f : Fin n ⊕ Fin m → Fin n ⊕ Fin m)
    (hf : ∀ v, P.mipVertexColor (f v) = P.mipVertexColor v) (j : Fin n) : Fin n :=
  match h : f (Sum.inl j) with
  | Sum.inl j' => j'
  | Sum.inr _ => by
    have hc := hf (Sum.inl j)
    rw [h] at hc
    exact nomatch hc

private lemma sum_inl_extractVarIndex {P : MipProblem m n} (f : Fin n ⊕ Fin m → Fin n ⊕ Fin m)
    (hf : ∀ v, P.mipVertexColor (f v) = P.mipVertexColor v) (j : Fin n) :
    (Sum.inl (extractVarIndex f hf j) : Fin n ⊕ Fin m) = f (Sum.inl j) := by
  unfold extractVarIndex
  split
  · rename_i j' h
    exact h.symm
  · rename_i i' h
    have hc := hf (Sum.inl j)
    rw [h] at hc
    exact nomatch hc

private def extractConIndex {P : MipProblem m n} (f : Fin n ⊕ Fin m → Fin n ⊕ Fin m)
    (hf : ∀ v, P.mipVertexColor (f v) = P.mipVertexColor v) (i : Fin m) : Fin m :=
  match h : f (Sum.inr i) with
  | Sum.inr i' => i'
  | Sum.inl _ => by
    have hc := hf (Sum.inr i)
    rw [h] at hc
    exact nomatch hc

private lemma sum_inr_extractConIndex {P : MipProblem m n} (f : Fin n ⊕ Fin m → Fin n ⊕ Fin m)
    (hf : ∀ v, P.mipVertexColor (f v) = P.mipVertexColor v) (i : Fin m) :
    (Sum.inr (extractConIndex f hf i) : Fin n ⊕ Fin m) = f (Sum.inr i) := by
  unfold extractConIndex
  split
  · rename_i i' h
    exact h.symm
  · rename_i j' h
    have hc := hf (Sum.inr i)
    rw [h] at hc
    exact nomatch hc

/-- Variable permutation induced by a colored graph automorphism `e` on `Set.range Sum.inl`. -/
def IsColoredGraphAut.varPerm {P : MipProblem m n}
    {e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph} (he : P.IsColoredGraphAut e) :
    Equiv.Perm (Fin n) where
  toFun := extractVarIndex e he.1
  invFun := extractVarIndex (e⁻¹ : P.mipBipartiteGraph ≃g P.mipBipartiteGraph)
    (P.coloredGraphAutSubgroup.inv_mem he).1
  left_inv j := Sum.inl_injective <| by
    rw [sum_inl_extractVarIndex, sum_inl_extractVarIndex, RelIso.inv_apply_self]
  right_inv j := Sum.inl_injective <| by
    rw [sum_inl_extractVarIndex, sum_inl_extractVarIndex, RelIso.apply_inv_self]

@[simp, grind =]
lemma IsColoredGraphAut.sum_inl_varPerm {P : MipProblem m n}
    {e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph} (he : P.IsColoredGraphAut e) (j : Fin n) :
    (Sum.inl (he.varPerm j) : Fin n ⊕ Fin m) = e (Sum.inl j) :=
  sum_inl_extractVarIndex e he.1 j

/-- Constraint permutation induced by a colored graph automorphism `e` on `Set.range Sum.inr`. -/
def IsColoredGraphAut.conPerm {P : MipProblem m n}
    {e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph} (he : P.IsColoredGraphAut e) :
    Equiv.Perm (Fin m) where
  toFun := extractConIndex e he.1
  invFun := extractConIndex (e⁻¹ : P.mipBipartiteGraph ≃g P.mipBipartiteGraph)
    (P.coloredGraphAutSubgroup.inv_mem he).1
  left_inv i := Sum.inr_injective <| by
    rw [sum_inr_extractConIndex, sum_inr_extractConIndex, RelIso.inv_apply_self]
  right_inv i := Sum.inr_injective <| by
    rw [sum_inr_extractConIndex, sum_inr_extractConIndex, RelIso.apply_inv_self]

@[simp, grind =]
lemma IsColoredGraphAut.sum_inr_conPerm {P : MipProblem m n}
    {e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph} (he : P.IsColoredGraphAut e) (i : Fin m) :
    (Sum.inr (he.conPerm i) : Fin n ⊕ Fin m) = e (Sum.inr i) :=
  sum_inr_extractConIndex e he.1 i

/-- Every colored graph automorphism induces a formulation symmetry pair `(varPerm, conPerm)`. -/
theorem IsColoredGraphAut.isFormulationSymmetryPair {P : MipProblem m n}
    {e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph} (he : P.IsColoredGraphAut e) :
    P.IsFormulationSymmetryPair he.varPerm he.conPerm := by
  rw [P.isFormulationSymmetryPair_iff]
  have hVar : ∀ j : Fin n, P.varClassKey (he.varPerm j) = P.varClassKey j := fun j ↦ by
    have hv := he.1 (Sum.inl j)
    rw [← he.sum_inl_varPerm j, mipVertexColor_inl, mipVertexColor_inl] at hv
    exact Sum.inl.inj hv
  refine ⟨fun j ↦ ?_, ?_, ?_, fun i j ↦ ?_⟩
  · have hj := congrArg Prod.fst (hVar j)
    simpa only [varClassKey_apply, decide_eq_decide] using hj
  · ext j
    have hj := congrArg Prod.snd (hVar j)
    simpa only [Function.comp_apply, varClassKey_apply] using hj
  · ext i
    have hi := he.1 (Sum.inr i)
    rw [← he.sum_inr_conPerm i, mipVertexColor_inr, mipVertexColor_inr] at hi
    exact Sum.inr.inj hi
  · have hij := he.2 (Sum.inl j) (Sum.inr i)
    rwa [← he.sum_inl_varPerm j, ← he.sum_inr_conPerm i,
      mipEdgeWeight_inl_inr, mipEdgeWeight_inl_inr] at hij

/-- Graph automorphism of `P.mipBipartiteGraph` induced by a formulation symmetry pair
`(π, σ)`. -/
def IsFormulationSymmetryPair.graphAut {P : MipProblem m n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)} (h : P.IsFormulationSymmetryPair π σ) :
    P.mipBipartiteGraph ≃g P.mipBipartiteGraph where
  toEquiv := Equiv.sumCongr π σ
  map_rel_iff' {u v} := by
    have hMat := (P.isFormulationSymmetryPair_iff.mp h).2.2.2
    rcases u with j₁ | i₁ <;> rcases v with j₂ | i₂
    · simp
    · simp [hMat i₂ j₁]
    · simp [hMat i₁ j₂]
    · simp

@[simp, grind =]
lemma IsFormulationSymmetryPair.graphAut_inl {P : MipProblem m n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)} (h : P.IsFormulationSymmetryPair π σ)
    (j : Fin n) :
    h.graphAut (Sum.inl j) = Sum.inl (π j) := by rfl

@[simp, grind =]
lemma IsFormulationSymmetryPair.graphAut_inr {P : MipProblem m n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)} (h : P.IsFormulationSymmetryPair π σ)
    (i : Fin m) :
    h.graphAut (Sum.inr i) = Sum.inr (σ i) := by rfl

/-- The graph automorphism induced by a formulation symmetry pair preserves vertex colors and edge
weights. -/
theorem IsFormulationSymmetryPair.isColoredGraphAut {P : MipProblem m n}
    {π : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin m)} (h : P.IsFormulationSymmetryPair π σ) :
    P.IsColoredGraphAut h.graphAut := by
  rcases P.isFormulationSymmetryPair_iff.mp h with ⟨hInt, hObj, hRhs, hMat⟩
  refine ⟨?_, ?_⟩
  · rintro (j | i)
    · simp only [IsFormulationSymmetryPair.graphAut_inl, mipVertexColor_inl, varClassKey_apply]
      exact congrArg Sum.inl (Prod.ext (decide_eq_decide.mpr (hInt j)) (congrFun hObj j))
    · simp only [IsFormulationSymmetryPair.graphAut_inr, mipVertexColor_inr]
      exact congrArg Sum.inr (congrFun hRhs i)
  · rintro (j₁ | i₁) (j₂ | i₂)
    · simp
    · simp [hMat i₂ j₁]
    · simp [hMat i₁ j₂]
    · simp

/-- Explicit group isomorphism between the colored bipartite graph automorphism group
`P.coloredGraphAutSubgroup` and the formulation symmetry pair group
`P.formulationSymmetryPairSubgroup`. -/
def coloredGraphAutEquivFormulationSymmetryPair :
    P.coloredGraphAutSubgroup ≃* P.formulationSymmetryPairSubgroup where
  toFun g :=
    let hg := P.mem_coloredGraphAutSubgroup_iff.mp g.2
    ⟨(hg.varPerm, hg.conPerm),
      P.mem_formulationSymmetryPairSubgroup_iff.mpr hg.isFormulationSymmetryPair⟩
  invFun p :=
    let hp := P.mem_formulationSymmetryPairSubgroup_iff.mp p.2
    ⟨hp.graphAut, P.mem_coloredGraphAutSubgroup_iff.mpr hp.isColoredGraphAut⟩
  left_inv g := by
    ext v
    rcases v with j | i
    · exact (P.mem_coloredGraphAutSubgroup_iff.mp g.2).sum_inl_varPerm j
    · exact (P.mem_coloredGraphAutSubgroup_iff.mp g.2).sum_inr_conPerm i
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (Equiv.ext fun j ↦ @Sum.inl_injective (Fin n) (Fin m) _ _ ?_)
      (Equiv.ext fun i ↦ @Sum.inr_injective (Fin n) (Fin m) _ _ ?_)
    · exact (P.mem_formulationSymmetryPairSubgroup_iff.mp p.2).isColoredGraphAut.sum_inl_varPerm j
    · exact (P.mem_formulationSymmetryPairSubgroup_iff.mp p.2).isColoredGraphAut.sum_inr_conPerm i
  map_mul' g₁ g₂ := by
    let h₁ := P.mem_coloredGraphAutSubgroup_iff.mp g₁.2
    let h₂ := P.mem_coloredGraphAutSubgroup_iff.mp g₂.2
    let h₁₂ := P.mem_coloredGraphAutSubgroup_iff.mp (g₁ * g₂).2
    apply Subtype.ext
    refine Prod.ext (Equiv.ext fun j ↦ @Sum.inl_injective (Fin n) (Fin m) _ _ ?_)
      (Equiv.ext fun i ↦ @Sum.inr_injective (Fin n) (Fin m) _ _ ?_)
    · change (Sum.inl (h₁₂.varPerm j) : Fin n ⊕ Fin m) = Sum.inl (h₁.varPerm (h₂.varPerm j))
      rw [h₁₂.sum_inl_varPerm, h₁.sum_inl_varPerm, h₂.sum_inl_varPerm]
      rfl
    · change (Sum.inr (h₁₂.conPerm i) : Fin n ⊕ Fin m) = Sum.inr (h₁.conPerm (h₂.conPerm i))
      rw [h₁₂.sum_inr_conPerm, h₁.sum_inr_conPerm, h₂.sum_inr_conPerm]
      rfl

@[simp]
lemma coloredGraphAutEquivFormulationSymmetryPair_apply_coe (g : P.coloredGraphAutSubgroup) :
    (P.coloredGraphAutEquivFormulationSymmetryPair g :
      Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) =
      ((P.mem_coloredGraphAutSubgroup_iff.mp g.2).varPerm,
        (P.mem_coloredGraphAutSubgroup_iff.mp g.2).conPerm) := by rfl

@[simp]
lemma coloredGraphAutEquivFormulationSymmetryPair_symm_apply_coe
    (p : P.formulationSymmetryPairSubgroup) :
    (P.coloredGraphAutEquivFormulationSymmetryPair.symm p :
      P.mipBipartiteGraph ≃g P.mipBipartiteGraph) =
      (P.mem_formulationSymmetryPairSubgroup_iff.mp p.2).graphAut := by rfl

/-- Group homomorphism projecting each colored bipartite graph automorphism onto its induced
variable formulation symmetry. -/
def coloredGraphAutToVarSymm : P.coloredGraphAutSubgroup →* P.formulationSymmetrySubgroup where
  toFun g :=
    ⟨(P.coloredGraphAutEquivFormulationSymmetryPair g).1.1,
      P.mem_formulationSymmetrySubgroup_iff.mpr <|
        P.isFormulationSymmetry_iff.mpr
          ⟨(P.coloredGraphAutEquivFormulationSymmetryPair g).1.2,
            P.mem_formulationSymmetryPairSubgroup_iff.mp
              (P.coloredGraphAutEquivFormulationSymmetryPair g).2⟩⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    simp

@[simp]
lemma coloredGraphAutToVarSymm_apply_coe (g : P.coloredGraphAutSubgroup) :
    (P.coloredGraphAutToVarSymm g : Equiv.Perm (Fin n)) =
      (P.mem_coloredGraphAutSubgroup_iff.mp g.2).varPerm := by rfl

/-- Every variable formulation symmetry lifts to a colored bipartite graph automorphism. -/
theorem coloredGraphAutToVarSymm_surjective :
    Function.Surjective P.coloredGraphAutToVarSymm := by
  intro q
  obtain ⟨σ, hPair⟩ := P.isFormulationSymmetry_iff.mp
    (P.mem_formulationSymmetrySubgroup_iff.mp q.2)
  let p : P.formulationSymmetryPairSubgroup :=
    ⟨(q.1, σ), P.mem_formulationSymmetryPairSubgroup_iff.mpr hPair⟩
  refine ⟨P.coloredGraphAutEquivFormulationSymmetryPair.symm p, Subtype.ext ?_⟩
  change (P.coloredGraphAutEquivFormulationSymmetryPair
    (P.coloredGraphAutEquivFormulationSymmetryPair.symm p)).1.1 = q.1
  rw [MulEquiv.apply_symm_apply]

/-- The projection `P.coloredGraphAutToVarSymm` is injective iff distinct constraint indices have
distinct `(rhs, coeff)` rows. -/
theorem coloredGraphAutToVarSymm_injective_iff :
    Function.Injective P.coloredGraphAutToVarSymm ↔
      Function.Injective (fun i : Fin m ↦ (P.rhs i, P.coeff i)) := by
  constructor
  · intro hMapInj i₁ i₂ hEq
    by_contra hne
    have hRhs : P.rhs i₁ = P.rhs i₂ := (Prod.mk.inj hEq).1
    have hRow : P.coeff i₁ = P.coeff i₂ := (Prod.mk.inj hEq).2
    let σ : Equiv.Perm (Fin m) := Equiv.swap i₁ i₂
    have hPair : P.IsFormulationSymmetryPair 1 σ := by
      rw [P.isFormulationSymmetryPair_iff]
      refine ⟨fun _ ↦ Iff.rfl, rfl, ?_, fun i j ↦ ?_⟩
      · ext i
        simp only [Function.comp_apply, σ, Equiv.swap_apply_def]
        split_ifs with h₁ h₂
        · exact h₁ ▸ hRhs.symm
        · exact h₂ ▸ hRhs
        · rfl
      · simp only [Equiv.Perm.one_apply, σ, Equiv.swap_apply_def]
        split_ifs with h₁ h₂
        · exact h₁ ▸ (congrFun hRow j).symm
        · exact h₂ ▸ congrFun hRow j
        · rfl
    let p : P.formulationSymmetryPairSubgroup :=
      ⟨(1, σ), P.mem_formulationSymmetryPairSubgroup_iff.mpr hPair⟩
    let g := P.coloredGraphAutEquivFormulationSymmetryPair.symm p
    have hg1 : P.coloredGraphAutToVarSymm g = P.coloredGraphAutToVarSymm 1 := by
      rw [map_one]
      apply Subtype.ext
      change (P.coloredGraphAutEquivFormulationSymmetryPair g).1.1 = 1
      simp [g, p]
    have hp1 : p = 1 := by
      have hge := hMapInj hg1
      have hpe := congrArg P.coloredGraphAutEquivFormulationSymmetryPair hge
      simpa [g] using hpe
    have hσ1 : σ i₁ = i₁ := Equiv.congr_fun (congrArg Prod.snd (congrArg Subtype.val hp1)) i₁
    simp only [σ, Equiv.swap_apply_left] at hσ1
    exact hne hσ1.symm
  · intro hInj g₁ g₂ hEq
    apply P.coloredGraphAutEquivFormulationSymmetryPair.injective
    let p₁ := P.coloredGraphAutEquivFormulationSymmetryPair g₁
    let p₂ := P.coloredGraphAutEquivFormulationSymmetryPair g₂
    have hπ : p₁.1.1 = p₂.1.1 := congrArg Subtype.val hEq
    apply Subtype.ext
    refine Prod.ext hπ (Equiv.ext fun i ↦ hInj ?_)
    have hp₁ := P.isFormulationSymmetryPair_iff.mp
      (P.mem_formulationSymmetryPairSubgroup_iff.mp p₁.2)
    have hp₂ := P.isFormulationSymmetryPair_iff.mp
      (P.mem_formulationSymmetryPairSubgroup_iff.mp p₂.2)
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · exact (congrFun hp₁.2.2.1 i).trans (congrFun hp₂.2.2.1 i).symm
    · let k := p₁.1.1.symm j
      have hk₁ : p₁.1.1 k = j := p₁.1.1.apply_symm_apply j
      have hk₂ : p₂.1.1 k = j := hπ ▸ hk₁
      calc P.coeff (p₁.1.2 i) j
          = P.coeff (p₁.1.2 i) (p₁.1.1 k) := by rw [hk₁]
        _ = P.coeff i k := hp₁.2.2.2 i k
        _ = P.coeff (p₂.1.2 i) (p₂.1.1 k) := (hp₂.2.2.2 i k).symm
        _ = P.coeff (p₂.1.2 i) j := by rw [hk₂]

/-- Group isomorphism between `P.coloredGraphAutSubgroup` and `P.formulationSymmetrySubgroup` when
constraint rows `(P.rhs i, P.coeff i)` are pairwise distinct. -/
noncomputable def coloredGraphAutEquivFormulationSymmetryOfRowInj
    (hInj : Function.Injective (fun i : Fin m ↦ (P.rhs i, P.coeff i))) :
    P.coloredGraphAutSubgroup ≃* P.formulationSymmetrySubgroup :=
  MulEquiv.ofBijective P.coloredGraphAutToVarSymm
    ⟨P.coloredGraphAutToVarSymm_injective_iff.mpr hInj, P.coloredGraphAutToVarSymm_surjective⟩

@[simp]
lemma coloredGraphAutEquivFormulationSymmetryOfRowInj_apply
    (hInj : Function.Injective (fun i : Fin m ↦ (P.rhs i, P.coeff i)))
    (g : P.coloredGraphAutSubgroup) :
    P.coloredGraphAutEquivFormulationSymmetryOfRowInj hInj g = P.coloredGraphAutToVarSymm g := by
  rfl

/-- Canonical `SimpleGraph.ColoredGraph` view of `P.mipBipartiteGraph` with vertex colors
`P.mipVertexColor` and edge colors `P.mipEdgeWeight`. -/
def mipColoredGraph : SimpleGraph.ColoredGraph (Fin n ⊕ Fin m) ((Bool × ℝ) ⊕ ℝ) ℝ where
  graph := P.mipBipartiteGraph
  vertexColor := P.mipVertexColor
  edgeColor := fun ⦃u v⦄ _ ↦ P.mipEdgeWeight u v
  edgeColor_symm := fun ⦃u v⦄ _ ↦ P.mipEdgeWeight_symm v u

lemma mipColoredGraph_def :
    P.mipColoredGraph =
      { graph := P.mipBipartiteGraph
        vertexColor := P.mipVertexColor
        edgeColor := fun ⦃u v⦄ _ ↦ P.mipEdgeWeight u v
        edgeColor_symm := fun ⦃u v⦄ _ ↦ P.mipEdgeWeight_symm v u } := by rfl

@[simp]
lemma mipColoredGraph_graph : P.mipColoredGraph.graph = P.mipBipartiteGraph := by rfl

@[simp, grind =]
lemma mipColoredGraph_vertexColor : P.mipColoredGraph.vertexColor = P.mipVertexColor := by rfl

@[simp, grind =]
lemma mipColoredGraph_edgeColor {u v : Fin n ⊕ Fin m}
    (h : P.mipColoredGraph.graph.Adj u v) :
    P.mipColoredGraph.edgeColor h = P.mipEdgeWeight u v := by rfl

/-- Canonical group isomorphism between `P.coloredGraphAutSubgroup` and
`SimpleGraph.ColoredAut P.mipColoredGraph`. -/
def coloredGraphAutEquivColoredAut :
    P.coloredGraphAutSubgroup ≃* SimpleGraph.ColoredAut P.mipColoredGraph where
  toFun g :=
    have hg := P.mem_coloredGraphAutSubgroup_iff.mp g.2
    { toEquiv := g.1.toEquiv
      map_adj_iff := g.1.map_rel_iff'
      map_vertexColor := hg.1
      map_edgeColor := fun {u v} _ ↦ hg.2 u v }
  invFun φ :=
    ⟨φ.toGraphIso,
      P.mem_coloredGraphAutSubgroup_iff.mpr
        ((P.isColoredGraphAut_iff_adj φ.toGraphIso).mpr
          ⟨φ.map_vertexColor, fun u v hadj ↦ φ.map_edgeColor hadj⟩)⟩
  left_inv g := by
    ext v
    rfl
  right_inv φ := by
    ext v
    rfl
  map_mul' g₁ g₂ := by
    ext v
    rfl

@[simp]
lemma coloredGraphAutEquivColoredAut_apply
    (g : P.coloredGraphAutSubgroup) (v : Fin n ⊕ Fin m) :
    P.coloredGraphAutEquivColoredAut g v = g.1 v := by rfl

@[simp]
lemma coloredGraphAutEquivColoredAut_symm_apply
    (φ : SimpleGraph.ColoredAut P.mipColoredGraph) (v : Fin n ⊕ Fin m) :
    (P.coloredGraphAutEquivColoredAut.symm φ : P.mipBipartiteGraph ≃g P.mipBipartiteGraph) v =
      φ v := by rfl

/-- The colored bipartite graph `P.mipColoredGraph` with variable embedding `Sum.inl` is a
symmetry detection graph (`Optimization.LinearMIP.IsSDG`) for `P.toLinearMIP`. -/
theorem mipColoredGraph_isSDG : P.toLinearMIP.IsSDG P.mipColoredGraph Sum.inl := by
  refine Optimization.LinearMIP.isSDG_iff.mpr ⟨Sum.inl_injective, fun φ ↦ ?_⟩
  let g := P.coloredGraphAutEquivColoredAut.symm φ
  have hg := P.mem_coloredGraphAutSubgroup_iff.mp g.2
  have hForm : P.toLinearMIP.IsFormulationSymmetry hg.varPerm :=
    (P.isFormulationSymmetry_def hg.varPerm).mp
      (P.isFormulationSymmetry_iff.mpr ⟨hg.conPerm, hg.isFormulationSymmetryPair⟩)
  exact ⟨hg.varPerm, fun j ↦ (hg.sum_inl_varPerm j).symm,
    Optimization.LinearMIP.IsFormulationSymmetry.isSymmetry hForm⟩

/-- A variable permutation `π` is a formulation symmetry of `P` iff it is induced on
`Set.range Sum.inl` by a color-preserving automorphism of `P.mipColoredGraph`. -/
theorem isFormulationSymmetry_iff_exists_coloredAut (π : Equiv.Perm (Fin n)) :
    (∃ φ : SimpleGraph.ColoredAut P.mipColoredGraph,
      ∀ j : Fin n, φ (.inl j) = .inl (π j)) ↔ P.IsFormulationSymmetry π := by
  constructor
  · rintro ⟨φ, hφ⟩
    let g := P.coloredGraphAutEquivColoredAut.symm φ
    have hg := P.mem_coloredGraphAutSubgroup_iff.mp g.2
    have hπ : hg.varPerm = π := Equiv.ext fun j ↦ Sum.inl.inj <| by
      rw [hg.sum_inl_varPerm j]
      exact hφ j
    exact P.isFormulationSymmetry_iff.mpr ⟨hg.conPerm, hπ ▸ hg.isFormulationSymmetryPair⟩
  · intro hForm
    obtain ⟨σ, hPair⟩ := P.isFormulationSymmetry_iff.mp hForm
    let g : P.coloredGraphAutSubgroup :=
      ⟨hPair.graphAut, P.mem_coloredGraphAutSubgroup_iff.mpr hPair.isColoredGraphAut⟩
    exact ⟨P.coloredGraphAutEquivColoredAut g,
      fun j ↦ by rw [coloredGraphAutEquivColoredAut_apply, hPair.graphAut_inl j]⟩

/-- A variable permutation `π` is induced by a colored automorphism of `P.mipColoredGraph` iff
it is induced by a colored automorphism of `P.toLinearMIP.salvagninSDG`. -/
theorem exists_coloredAut_mipColoredGraph_iff_salvagninSDG (π : Equiv.Perm (Fin n)) :
    (∃ φ : SimpleGraph.ColoredAut P.mipColoredGraph,
      ∀ j : Fin n, φ (.inl j) = .inl (π j)) ↔
    ∃ ψ : SimpleGraph.ColoredAut P.toLinearMIP.salvagninSDG,
      ∀ j : Fin n, ψ (.inl j) = .inl (π j) :=
  (P.isFormulationSymmetry_iff_exists_coloredAut π).trans
    ((Iff.of_eq (P.isFormulationSymmetry_def π)).trans
      (P.toLinearMIP.salvagninSDG_aut_iff_isFormulationSymmetry π).symm)

end MipProblem

/-! ### 4. Separation and counterexample witnesses -/

private def mipVsFormulationWitness : MipProblem 4 2 where
  numInt := 2
  numInt_le := le_rfl
  obj := ![1, 1]
  coeff := Matrix.of ![![-1, 0], ![0, -1], ![1, 1], ![2, 1]]
  rhs := ![0, 0, 1, 2]

private lemma swap_mem_feasibleSet_mipVsFormulationWitness {x : Fin 2 → ℝ}
    (hx : x ∈ mipVsFormulationWitness.feasibleSet) :
    x ∘ ⇑(Equiv.swap (0 : Fin 2) 1) ∈ mipVsFormulationWitness.feasibleSet := by
  obtain ⟨hlin, hint⟩ := mipVsFormulationWitness.mem_feasibleSet_iff.mp hx
  have h0 : -1 * x 0 + 0 * x 1 ≤ 0 := by
    simpa [mipVsFormulationWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hlin 0
  have h1 : 0 * x 0 + -1 * x 1 ≤ 0 := by
    simpa [mipVsFormulationWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hlin 1
  have h2 : 1 * x 0 + 1 * x 1 ≤ 1 := by
    simpa [mipVsFormulationWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hlin 2
  rw [mipVsFormulationWitness.mem_feasibleSet_iff]
  refine ⟨fun i ↦ ?_, fun j _ ↦ hint (Equiv.swap 0 1 j) (Equiv.swap 0 1 j).2⟩
  fin_cases i <;>
    simp [mipVsFormulationWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    linarith

/-- There exists a feasible pure-integer MIP instance with a semantic MIP symmetry that is not a
formulation symmetry, caused by an asymmetric redundant linear constraint. -/
theorem exists_mipSymmetry_not_formulationSymmetry :
    ∃ (P : MipProblem 4 2) (π : Equiv.Perm (Fin 2)),
      P.feasibleSet.Nonempty ∧ P.IsMipSymmetry π ∧ ¬ P.IsFormulationSymmetry π := by
  let P := mipVsFormulationWitness
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨P, π, ?_, ?_, ?_⟩
  · refine ⟨![0, 0], P.mem_feasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j _ ↦ ⟨0, ?_⟩⟩⟩
    · fin_cases i <;>
        simp [P, mipVsFormulationWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> simp
  · rw [P.isMipSymmetry_iff]
    refine ⟨fun x ↦ ⟨fun hxπ ↦ ?_, swap_mem_feasibleSet_mipVsFormulationWitness⟩, fun x _ ↦ ?_⟩
    · have hback := swap_mem_feasibleSet_mipVsFormulationWitness hxπ
      have hcomp : (x ∘ ⇑π) ∘ ⇑π = x := by
        ext j
        simp [π]
      rwa [hcomp] at hback
    · simp only [MipProblem.objVal_apply, P, mipVsFormulationWitness, dotProduct,
        Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, π]
      have hs0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
      have hs1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
      rw [hs0, hs1]
      ring
  · intro hForm
    obtain ⟨σ, hPair⟩ := P.isFormulationSymmetry_iff.mp hForm
    have hMat := (P.isFormulationSymmetryPair_iff.mp hPair).2.2.2 3 0
    have hπ0 : π 0 = 1 := rfl
    rw [hπ0] at hMat
    have h30 : P.coeff 3 0 = 2 := rfl
    rw [h30] at hMat
    generalize σ 3 = k at hMat
    fin_cases k <;> norm_num [P, mipVsFormulationWitness] at hMat

private def objOnlyCounterexampleMip : MipProblem 1 2 where
  numInt := 1
  numInt_le := by decide
  obj := ![1, 1]
  coeff := Matrix.of ![![1, 1]]
  rhs := ![1]

/-- Coloring variable vertices solely by objective coefficients (`mipVertexColorObjOnly`) permits
graph automorphisms on mixed-integer instances that preserve edge weights yet fail to be MIP or
formulation symmetries because they swap integer and continuous variables. -/
theorem exists_objOnlyColoredGraphAut_not_mipSymmetry :
    ∃ (P : MipProblem 1 2) (e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph),
      P.feasibleSet.Nonempty ∧
      (∀ j : Fin 2, e (Sum.inl j) = Sum.inl (Equiv.swap 0 1 j)) ∧
      (∀ v, P.mipVertexColorObjOnly (e v) = P.mipVertexColorObjOnly v) ∧
      (∀ u v, P.mipEdgeWeight (e u) (e v) = P.mipEdgeWeight u v) ∧
      ¬ P.IsMipSymmetry (Equiv.swap 0 1) ∧
      ¬ P.IsFormulationSymmetry (Equiv.swap 0 1) := by
  let P := objOnlyCounterexampleMip
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e : P.mipBipartiteGraph ≃g P.mipBipartiteGraph :=
    { toEquiv := Equiv.sumCongr π 1
      map_rel_iff' := by
        rintro (j₁ | i₁) (j₂ | i₂)
        · simp
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.Perm.one_apply]
          fin_cases j₁ <;> fin_cases i₂ <;> simp [P, objOnlyCounterexampleMip, π]
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.Perm.one_apply]
          fin_cases i₁; fin_cases j₂ <;> simp [P, objOnlyCounterexampleMip, π]
        · simp }
  have he_inl : ∀ j : Fin 2, e (Sum.inl j) = Sum.inl (π j) := fun _ ↦ rfl
  have he_inr : ∀ i : Fin 1, e (Sum.inr i) = Sum.inr i := fun _ ↦ rfl
  have hxFeas : (![0, (1 / 2 : ℝ)] : Fin 2 → ℝ) ∈ P.feasibleSet := by
    rw [P.mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases i
      norm_num [P, objOnlyCounterexampleMip, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have hj0 : j = 0 := Fin.ext (by simpa [P, objOnlyCounterexampleMip] using hj)
      exact ⟨0, by simp [hj0]⟩
  have hNotMip : ¬ P.IsMipSymmetry π := by
    intro hMip
    have hxSwap : (![0, (1 / 2 : ℝ)] : Fin 2 → ℝ) ∘ ⇑π ∈ P.feasibleSet :=
      ((P.isMipSymmetry_iff.mp hMip).1 ![0, (1 / 2 : ℝ)]).mpr hxFeas
    obtain ⟨_, hint⟩ := P.mem_feasibleSet_iff.mp hxSwap
    obtain ⟨z, hz⟩ := hint 0 (by decide)
    have hz' : (z : ℝ) = 1 / 2 := by simpa [π] using hz
    have h2z : 2 * z = 1 := by exact_mod_cast (by linarith : (2 * (z : ℝ)) = 1)
    omega
  refine ⟨P, e, ⟨![0, 1 / 2], hxFeas⟩, he_inl, ?_, ?_, hNotMip,
    fun hForm ↦ hNotMip hForm.isMipSymmetry⟩
  · rintro (j | i)
    · rw [he_inl]
      fin_cases j <;> simp [P, objOnlyCounterexampleMip, π]
    · rw [he_inr]
  · rintro (j₁ | i₁) (j₂ | i₂)
    · rw [he_inl, he_inl, P.mipEdgeWeight_inl_inl, P.mipEdgeWeight_inl_inl]
    · rw [he_inl, he_inr]
      fin_cases j₁ <;> fin_cases i₂ <;> simp [P, objOnlyCounterexampleMip, π]
    · rw [he_inr, he_inl]
      fin_cases i₁; fin_cases j₂ <;> simp [P, objOnlyCounterexampleMip, π]
    · rw [he_inr, he_inr]

private def duplicateConstraintMip : MipProblem 2 1 where
  numInt := 1
  numInt_le := le_rfl
  obj := ![1]
  coeff := Matrix.of ![![1], ![1]]
  rhs := ![1, 1]

/-- Duplicate linear constraints create nontrivial colored bipartite graph automorphisms in the
kernel of `coloredGraphAutToVarSymm`. -/
theorem exists_duplicateConstraint_coloredGraphAut_nontrivial_kernel :
    ∃ P : MipProblem 2 1,
      P.feasibleSet.Nonempty ∧
      ∃ g : P.coloredGraphAutSubgroup, g ≠ 1 ∧ P.coloredGraphAutToVarSymm g = 1 := by
  let P := duplicateConstraintMip
  have hFeas : (![0] : Fin 1 → ℝ) ∈ P.feasibleSet := by
    rw [P.mem_feasibleSet_iff]
    refine ⟨fun i ↦ ?_, fun j _ ↦ ⟨0, by fin_cases j; simp⟩⟩
    fin_cases i <;>
      norm_num [P, duplicateConstraintMip, Matrix.mulVec, dotProduct]
  have hPair : P.IsFormulationSymmetryPair 1 (Equiv.swap 0 1) := by
    rw [P.isFormulationSymmetryPair_iff]
    refine ⟨fun _ ↦ Iff.rfl, rfl, ?_, fun i j ↦ ?_⟩
    · ext i
      fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
  let p : P.formulationSymmetryPairSubgroup :=
    ⟨(1, Equiv.swap 0 1), P.mem_formulationSymmetryPairSubgroup_iff.mpr hPair⟩
  let g : P.coloredGraphAutSubgroup := P.coloredGraphAutEquivFormulationSymmetryPair.symm p
  refine ⟨P, ⟨![0], hFeas⟩, g, ?_, ?_⟩
  · intro hg1
    have hp1 : p = 1 := by
      have hpe := congrArg P.coloredGraphAutEquivFormulationSymmetryPair hg1
      simpa [g] using hpe
    have hswap : Equiv.swap (0 : Fin 2) 1 0 = 0 :=
      Equiv.congr_fun (congrArg Prod.snd (congrArg Subtype.val hp1)) 0
    exact absurd hswap (by decide)
  · apply Subtype.ext
    change (P.coloredGraphAutEquivFormulationSymmetryPair g).1.1 = 1
    simp [g, p]

end Papers.arxiv_2512_15070
end
