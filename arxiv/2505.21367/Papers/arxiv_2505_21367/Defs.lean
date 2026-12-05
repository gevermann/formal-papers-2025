module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.Subgraph

import Mathlib.Tactic

/-!
# Core Definitions for the Proof of the KAMAK Tree Conjecture

This module defines the paper-specific structures, predicates, and basic APIs for
`arXiv:2505.21367` (*Proof of the KAMAK tree conjecture* by Micha Christoph and Raphael Steiner)
on top of `PaperLib.Combinatorics.Digraph`:

1. **Height functions, grounded forests/trees, max-grounded trees, and $\delta^+$-enforcibility**:
   `IsHeightFunction`, `highInDegSet`, `IsGroundedForest`, `IsGroundedTree`, `IsMaxGroundedTree`,
   `IsDeltaPlusEnforcible`, `ConjectureKAMAKTree`, together with existence and uniqueness (up to
   additive shift) of height functions on oriented forests and trees.
2. **Out-arborescences, depth, balanced out-arborescences, $(k, d)$-brooms, $(k, d)$-broom
   digraphs, and $t$-typing**:
   `IsOutArborescence`, `arborDepth`, `IsBalancedOutArborescence`, `IsBroom`, `IsBroomDigraph`,
   `HasType`, and `IsTyped`.

## Main declarations

- `Papers.arxiv_2505_21367.IsHeightFunction`,
  `Papers.arxiv_2505_21367.isHeightFunction_sub_eq_of_toWCC_eq`,
  `Papers.arxiv_2505_21367.highInDegSet`,
  `Papers.arxiv_2505_21367.IsGroundedForest`, `Papers.arxiv_2505_21367.IsGroundedTree`,
  `Papers.arxiv_2505_21367.IsMaxGroundedTree`, `Papers.arxiv_2505_21367.IsDeltaPlusEnforcible`,
  `Papers.arxiv_2505_21367.ConjectureKAMAKTree`
- `Papers.arxiv_2505_21367.IsOutArborescence`, `Papers.arxiv_2505_21367.arborDepth`,
  `Papers.arxiv_2505_21367.IsBalancedOutArborescence`, `Papers.arxiv_2505_21367.IsBroom`,
  `Papers.arxiv_2505_21367.IsBroomDigraph`,
  `Papers.arxiv_2505_21367.isBroomDigraph_univ_of_outDegree_eq`,
  `Papers.arxiv_2505_21367.IsBroomDigraph.outDegree_eq_of_arrowWalk_le`,
  `Papers.arxiv_2505_21367.HasType`, `Papers.arxiv_2505_21367.IsTyped`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Introduction (L110–L127): $\delta^+$-enforcibility, height function, component-wise uniqueness
    of height functions, grounded forest/tree, and Conjecture `\label{con:kamak}`.
  - Section `\label{sec:aux}` (L139–L166, L218–L221): out-arborescence, balanced out-arborescence,
    $(k, d)$-broom, $(k, d)$-broom digraph, constant-out-degree
    broom digraph construction (L156–L157), Lemma `\label{lem: high degree}` (L159–L166), and
    $t$-type / $t$-typed.
  - Section `\label{sec:proof}` (L255): $G(T)$, $Z(T)$ (`Digraph.rootSet`), and max-grounded trees.

## Formalization Notes

None in the definitions (standing combinatorics conventions `1 ≤ k, d` and finite loopless host
digraphs are made explicit).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2505_21367

section HeightAndGrounded

variable {U V W : Type*}

/-- A mapping `h : V → ℤ` is a **height function** of a digraph `D` if `h v = h u + 1` along
every arc `(u, v)` of `D`. -/
def IsHeightFunction (D : Digraph V) (h : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → h v = h u + 1

/-- Definitional unfolding of `IsHeightFunction`. -/
lemma isHeightFunction_def (D : Digraph V) (h : V → ℤ) :
    IsHeightFunction D h = ∀ ⦃u v : V⦄, D.Adj u v → h v = h u + 1 := rfl

/-- Characterization of `IsHeightFunction`. -/
@[simp, grind =]
theorem isHeightFunction_iff {D : Digraph V} {h : V → ℤ} :
    IsHeightFunction D h ↔ ∀ ⦃u v : V⦄, D.Adj u v → h v = h u + 1 := .rfl

/-- Along an arc `D.Adj u v`, a height function increases by `1`. -/
theorem IsHeightFunction.adj {D : Digraph V} {h : V → ℤ} (hh : IsHeightFunction D h)
    {u v : V} (huv : D.Adj u v) : h v = h u + 1 := hh huv

/-- Shifting a height function by an integer constant preserves `IsHeightFunction`. -/
theorem IsHeightFunction.add_const {D : Digraph V} {h : V → ℤ} (hh : IsHeightFunction D h)
    (c : ℤ) : IsHeightFunction D (fun v ↦ h v + c) := by
  intro u v huv; dsimp only; rw [hh huv]; ring

/-- Pulling back a height function along a digraph homomorphism yields a height function. -/
theorem IsHeightFunction.comp_hom {D : Digraph U} {E : Digraph V} {h : V → ℤ}
    (hh : IsHeightFunction E h) (φ : D.Hom E) : IsHeightFunction D (fun u ↦ h (φ u)) :=
  fun _ _ huv ↦ hh (φ.map_rel huv)

/-- Height functions are inherited by spanning subdigraphs. -/
theorem IsHeightFunction.anti {D₁ D₂ : Digraph V} {h : V → ℤ} (hle : D₁ ≤ D₂)
    (hh : IsHeightFunction D₂ h) : IsHeightFunction D₁ h :=
  fun _ _ huv ↦ hh (hle huv)

/-- Height functions restrict to induced subdigraphs. -/
theorem IsHeightFunction.induce {D : Digraph V} {h : V → ℤ} (hh : IsHeightFunction D h)
    (S : Set V) : IsHeightFunction (D.induce S) (fun v ↦ h v.1) :=
  fun _ _ huv ↦ hh (Digraph.induce_adj.mp huv)

/-- Along a directed walk `w : TauCeti.ArrowWalk D.AdjHom u v`, a height function increases by
`w.length`. -/
theorem IsHeightFunction.arrowWalk {D : Digraph V} {h : V → ℤ} (hh : IsHeightFunction D h)
    {u v : V} (w : TauCeti.ArrowWalk D.AdjHom u v) : h v = h u + w.length := by
  induction w with
  | nil =>
    have h0 : TauCeti.ArrowWalk.length (Q := D.AdjHom) (TauCeti.ArrowWalk.nil u) = 0 := rfl
    change h u = h u + ↑(TauCeti.ArrowWalk.length (Q := D.AdjHom) (TauCeti.ArrowWalk.nil u))
    rw [h0]; simp
  | cons p e ih =>
    have hadj := hh e.down
    have hlen : TauCeti.ArrowWalk.length (Q := D.AdjHom) (TauCeti.ArrowWalk.cons p e) =
        TauCeti.ArrowWalk.length p + 1 := rfl
    change h _ = h u + ↑(TauCeti.ArrowWalk.length (Q := D.AdjHom) (TauCeti.ArrowWalk.cons p e))
    rw [hlen]; push_cast; omega

/-- Within any weakly connected component of a digraph, any two height functions differ by a
uniform additive integer shift. -/
theorem isHeightFunction_sub_eq_of_toWCC_eq {D : Digraph V} {h₁ h₂ : V → ℤ}
    (hh₁ : IsHeightFunction D h₁) (hh₂ : IsHeightFunction D h₂) {u v : V}
    (hwcc : D.toWCC u = D.toWCC v) : h₂ v - h₁ v = h₂ u - h₁ u := by
  obtain ⟨w⟩ := Digraph.toWCC_eq_iff_reachable.mp hwcc
  clear hwcc
  induction w with
  | nil => rfl
  | @cons x y z hxy p ih =>
    have hstep : h₂ y - h₁ y = h₂ x - h₁ x := by
      rcases hxy.2 with hdir | hrev
      · rw [hh₁ hdir, hh₂ hdir]; ring
      · rw [hh₁ hrev, hh₂ hrev]; ring
    linarith [ih]

/-- On an oriented tree, any two height functions differ by a global integer constant. -/
theorem isHeightFunction_eq_add_const_of_isOrientedTree {T : Digraph V} (hT : T.IsOrientedTree)
    {h₁ h₂ : V → ℤ} (hh₁ : IsHeightFunction T h₁) (hh₂ : IsHeightFunction T h₂) (r : V) :
    ∀ v : V, h₂ v - h₁ v = h₂ r - h₁ r := by
  intro v
  obtain ⟨w⟩ := hT.connected_toSimpleGraphInclusive r v
  induction w with
  | nil => rfl
  | @cons x y z hxy p ih =>
    have hstep : h₂ y - h₁ y = h₂ x - h₁ x := by
      rcases hxy.2 with hdir | hrev
      · rw [hh₁ hdir, hh₂ hdir]; ring
      · rw [hh₁ hrev, hh₂ hrev]; ring
    linarith [ih]

private noncomputable def walkHeight (F : Digraph V) :
    ∀ {u v : V}, F.toSimpleGraphInclusive.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p =>
    (by classical exact if F.Adj u v then (1 : ℤ) else -1) + walkHeight F p

private lemma walkHeight_concat_adj {F : Digraph V} {r u v : V}
    (p : F.toSimpleGraphInclusive.Walk r u) (huv : F.toSimpleGraphInclusive.Adj u v) :
    walkHeight F (p.concat huv) =
      walkHeight F p + (by classical exact if F.Adj u v then (1 : ℤ) else -1) := by
  induction p with
  | nil => dsimp [SimpleGraph.Walk.concat]; simp [walkHeight]
  | cons _ q ih => simp [walkHeight, ih, add_assoc]

private lemma walkHeight_copy {F : Digraph V} {u v u' v' : V}
    (p : F.toSimpleGraphInclusive.Walk u v) (hu : u = u') (hv : v = v') :
    walkHeight F (p.copy hu hv) = walkHeight F p := by
  subst hu; subst hv; rfl

/-- Every oriented forest (even on an arbitrary vertex type) admits a height function. -/
theorem exists_isHeightFunction_of_isOrientedForest {F : Digraph V} (hF : F.IsOrientedForest) :
    ∃ h : V → ℤ, IsHeightFunction F h := by
  classical
  let G := F.toSimpleGraphInclusive
  let rep : G.ConnectedComponent → V := fun c ↦ c.exists_rep.choose
  have hrep : ∀ c : G.ConnectedComponent, G.connectedComponentMk (rep c) = c :=
    fun c ↦ c.exists_rep.choose_spec
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v :=
    fun v ↦ SimpleGraph.ConnectedComponent.exact (hrep _)
  let p : ∀ v : V, G.Walk (rep (G.connectedComponentMk v)) v := fun v ↦ (hreach v).some.toPath
  have hp : ∀ v : V, (p v).IsPath := fun v ↦ SimpleGraph.Path.isPath _
  refine ⟨fun v ↦ walkHeight F (p v), fun u v huv ↦ ?_⟩
  have hsg : G.Adj u v := ⟨hF.isLoopless.ne_of_adj huv, .inl huv⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound hsg.reachable
  let r := rep (G.connectedComponentMk v)
  have hru : rep (G.connectedComponentMk u) = r := congrArg rep hcomp
  let pu : G.Walk r u := (p u).copy hru rfl
  have hpu : pu.IsPath := (SimpleGraph.Walk.isPath_copy (p u) hru rfl).mpr (hp u)
  dsimp only
  rw [← walkHeight_copy (F := F) (p u) hru rfl]
  change walkHeight F (p v) = walkHeight F pu + 1
  by_cases hv : v ∈ pu.support
  · have hcat : pu = (p v).concat hsg.symm :=
      hF.isAcyclic_toSimpleGraphInclusive.path_concat (hp v) hpu hsg.symm hv
    have hnvu : ¬ F.Adj v u := hF.isOriented.not_adj_symm huv
    rw [hcat, walkHeight_concat_adj]
    simp [hnvu]
  · have hconcat_isPath : (pu.concat hsg).IsPath := hpu.concat hv hsg
    have heq : p v = pu.concat hsg := Subtype.mk.inj <|
      (hF.isAcyclic_toSimpleGraphInclusive.subsingleton_path r v).elim
        ⟨p v, hp v⟩ ⟨pu.concat hsg, hconcat_isPath⟩
    rw [heq, walkHeight_concat_adj]
    simp [huv]

/-- Every finite oriented tree admits a height function whose maximum over all vertices is `0`. -/
theorem exists_isHeightFunction_max_zero_of_isOrientedTree [Finite V] {T : Digraph V}
    (hT : T.IsOrientedTree) :
    ∃ h : V → ℤ, IsHeightFunction T h ∧ (∀ v : V, h v ≤ 0) ∧ ∃ v : V, h v = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Nonempty V := hT.connected_toSimpleGraphInclusive.nonempty
  obtain ⟨h₀, hh₀⟩ := exists_isHeightFunction_of_isOrientedForest hT.isOrientedForest
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ h₀ Finset.univ_nonempty
  refine ⟨fun v ↦ h₀ v - h₀ v₀, hh₀.add_const (-h₀ v₀), fun v ↦ ?_, v₀, sub_self _⟩
  exact sub_nonpos.mpr (hv₀ v (Finset.mem_univ v))

/-- The set `G(D)` of vertices of `D` with at least two in-neighbors. -/
def highInDegSet (D : Digraph V) : Set V := {v : V | (D.inNeighborSet v).Nontrivial}

/-- Definitional unfolding of `highInDegSet`. -/
lemma highInDegSet_def (D : Digraph V) :
    highInDegSet D = {v : V | (D.inNeighborSet v).Nontrivial} := rfl

/-- Membership characterization for `highInDegSet`. -/
@[simp, grind =]
theorem mem_highInDegSet_iff {D : Digraph V} {v : V} :
    v ∈ highInDegSet D ↔ ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ D.Adj u₁ v ∧ D.Adj u₂ v := by
  simp only [highInDegSet_def, Set.mem_ofPred_eq, Set.Nontrivial, Digraph.mem_inNeighborSet_iff]
  exact ⟨fun ⟨u₁, h₁, u₂, h₂, hne⟩ ↦ ⟨u₁, u₂, hne, h₁, h₂⟩,
    fun ⟨u₁, u₂, hne, h₁, h₂⟩ ↦ ⟨u₁, h₁, u₂, h₂, hne⟩⟩

/-- On finite vertex types, `v ∈ highInDegSet D` iff `2 ≤ D.inDegree v`. -/
theorem mem_highInDegSet_iff_two_le_inDegree [Fintype V] {D : Digraph V} {v : V} :
    v ∈ highInDegSet D ↔ 2 ≤ D.inDegree v := by
  rw [highInDegSet_def, Set.mem_ofPred_eq, Digraph.inDegree_def]
  have hiff := Set.one_lt_ncard_iff (s := D.inNeighborSet v) (Set.toFinite _)
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact Nat.succ_le_of_lt (hiff.mpr ⟨a, b, ha, hb, hab⟩)
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := hiff.mp (by omega)
    exact ⟨a, ha, b, hb, hab⟩

/-- An oriented forest `F` is a **grounded forest** if it admits a height function that is
constant on `highInDegSet F`. -/
def IsGroundedForest (F : Digraph V) : Prop :=
  F.IsOrientedForest ∧
    ∃ h : V → ℤ, IsHeightFunction F h ∧
      ∀ ⦃u v : V⦄, u ∈ highInDegSet F → v ∈ highInDegSet F → h u = h v

/-- Definitional unfolding of `IsGroundedForest`. -/
lemma isGroundedForest_def (F : Digraph V) :
    IsGroundedForest F = (F.IsOrientedForest ∧
      ∃ h : V → ℤ, IsHeightFunction F h ∧
        ∀ ⦃u v : V⦄, u ∈ highInDegSet F → v ∈ highInDegSet F → h u = h v) := rfl

/-- Characterization of `IsGroundedForest`. -/
@[simp, grind =]
theorem isGroundedForest_iff {F : Digraph V} :
    IsGroundedForest F ↔ F.IsOrientedForest ∧
      ∃ h : V → ℤ, IsHeightFunction F h ∧
        ∀ ⦃u v : V⦄, u ∈ highInDegSet F → v ∈ highInDegSet F → h u = h v := .rfl

/-- `IsGroundedForest` is inherited by spanning subdigraphs. -/
theorem IsGroundedForest.anti {F₁ F₂ : Digraph V} (hle : F₁ ≤ F₂) (hF₂ : IsGroundedForest F₂) :
    IsGroundedForest F₁ := by
  obtain ⟨hOr, h, hh, hconst⟩ := hF₂
  refine ⟨hOr.anti hle, h, hh.anti hle, fun u v hu hv ↦ hconst ?_ ?_⟩
  · obtain ⟨a, b, hab, hau, hbu⟩ := mem_highInDegSet_iff.mp hu
    exact mem_highInDegSet_iff.mpr ⟨a, b, hab, hle hau, hle hbu⟩
  · obtain ⟨a, b, hab, hav, hbv⟩ := mem_highInDegSet_iff.mp hv
    exact mem_highInDegSet_iff.mpr ⟨a, b, hab, hle hav, hle hbv⟩

private def toSimpleGraphInclusiveIso {E : Digraph U} {F : Digraph V} (ψ : E.Iso F) :
    E.toSimpleGraphInclusive ≃g F.toSimpleGraphInclusive where
  toEquiv := ψ.toEquiv
  map_rel_iff' := by
    intro a b
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq,
      RelIso.coe_fn_toEquiv, ψ.injective.eq_iff, ψ.map_rel_iff]

private theorem isOriented_of_iso {E : Digraph U} {F : Digraph V} (ψ : E.Iso F)
    (hF : F.IsOriented) : E.IsOriented :=
  fun _ _ hab hba ↦ hF (ψ.map_rel_iff.mpr hab) (ψ.map_rel_iff.mpr hba)

private theorem isOrientedForest_of_iso {E : Digraph U} {F : Digraph V} (ψ : E.Iso F)
    (hF : F.IsOrientedForest) : E.IsOrientedForest :=
  ⟨isOriented_of_iso ψ hF.1, (toSimpleGraphInclusiveIso ψ).isAcyclic_iff.mpr hF.2⟩

private theorem isOrientedTree_of_iso {E : Digraph U} {F : Digraph V} (ψ : E.Iso F)
    (hF : F.IsOrientedTree) : E.IsOrientedTree :=
  ⟨isOriented_of_iso ψ hF.1,
    ⟨(toSimpleGraphInclusiveIso ψ).connected_iff.mpr hF.2.1,
     (toSimpleGraphInclusiveIso ψ).isAcyclic_iff.mpr hF.2.2⟩⟩

private theorem isGroundedForest_of_iso {E : Digraph U} {F : Digraph V} (ψ : E.Iso F)
    (hF : IsGroundedForest F) : IsGroundedForest E := by
  obtain ⟨hOr, h, hh, hconst⟩ := hF
  refine ⟨isOrientedForest_of_iso ψ hOr, fun x ↦ h (ψ x),
    hh.comp_hom ψ.toRelEmbedding.toRelHom, fun u v hu hv ↦ hconst ?_ ?_⟩
  · obtain ⟨a, b, hab, hau, hbu⟩ := mem_highInDegSet_iff.mp hu
    exact mem_highInDegSet_iff.mpr ⟨ψ a, ψ b, ψ.injective.ne hab,
      ψ.map_rel_iff.mpr hau, ψ.map_rel_iff.mpr hbu⟩
  · obtain ⟨a, b, hab, hav, hbv⟩ := mem_highInDegSet_iff.mp hv
    exact mem_highInDegSet_iff.mpr ⟨ψ a, ψ b, ψ.injective.ne hab,
      ψ.map_rel_iff.mpr hav, ψ.map_rel_iff.mpr hbv⟩

/-- `IsGroundedForest` is preserved under digraph isomorphism. -/
theorem isGroundedForest_iff_of_iso {E : Digraph U} {F : Digraph V} (φ : E.Iso F) :
    IsGroundedForest E ↔ IsGroundedForest F :=
  ⟨isGroundedForest_of_iso φ.symm, isGroundedForest_of_iso φ⟩

/-- An oriented tree `T` is a **grounded tree** if it admits a height function that is constant on
`highInDegSet T`. -/
def IsGroundedTree (T : Digraph V) : Prop :=
  T.IsOrientedTree ∧
    ∃ h : V → ℤ, IsHeightFunction T h ∧
      ∀ ⦃u v : V⦄, u ∈ highInDegSet T → v ∈ highInDegSet T → h u = h v

/-- Definitional unfolding of `IsGroundedTree`. -/
lemma isGroundedTree_def (T : Digraph V) :
    IsGroundedTree T = (T.IsOrientedTree ∧
      ∃ h : V → ℤ, IsHeightFunction T h ∧
        ∀ ⦃u v : V⦄, u ∈ highInDegSet T → v ∈ highInDegSet T → h u = h v) := rfl

/-- Characterization of `IsGroundedTree`. -/
@[simp, grind =]
theorem isGroundedTree_iff {T : Digraph V} :
    IsGroundedTree T ↔ T.IsOrientedTree ∧
      ∃ h : V → ℤ, IsHeightFunction T h ∧
        ∀ ⦃u v : V⦄, u ∈ highInDegSet T → v ∈ highInDegSet T → h u = h v := .rfl

/-- Every grounded tree is a grounded forest. -/
theorem IsGroundedTree.isGroundedForest {T : Digraph V} (hT : IsGroundedTree T) :
    IsGroundedForest T :=
  ⟨hT.1.isOrientedForest, hT.2⟩

/-- `IsGroundedTree` is preserved under digraph isomorphism. -/
theorem isGroundedTree_iff_of_iso {S : Digraph U} {T : Digraph V} (φ : S.Iso T) :
    IsGroundedTree S ↔ IsGroundedTree T :=
  ⟨fun hS ↦ ⟨isOrientedTree_of_iso φ.symm hS.1,
    ((isGroundedForest_iff_of_iso φ).mp hS.isGroundedForest).2⟩,
   fun hT ↦ ⟨isOrientedTree_of_iso φ hT.1,
    ((isGroundedForest_iff_of_iso φ).mpr hT.isGroundedForest).2⟩⟩

/-- An oriented tree `T` is **max-grounded** if every vertex in `highInDegSet T` attains the
maximum height among all vertices of `T`. -/
def IsMaxGroundedTree (T : Digraph V) : Prop :=
  T.IsOrientedTree ∧
    ∃ h : V → ℤ, IsHeightFunction T h ∧ ∀ ⦃x y : V⦄, x ∈ highInDegSet T → h y ≤ h x

/-- Definitional unfolding of `IsMaxGroundedTree`. -/
lemma isMaxGroundedTree_def (T : Digraph V) :
    IsMaxGroundedTree T = (T.IsOrientedTree ∧
      ∃ h : V → ℤ, IsHeightFunction T h ∧ ∀ ⦃x y : V⦄, x ∈ highInDegSet T → h y ≤ h x) := rfl

/-- Characterization of `IsMaxGroundedTree`. -/
@[simp, grind =]
theorem isMaxGroundedTree_iff {T : Digraph V} :
    IsMaxGroundedTree T ↔ T.IsOrientedTree ∧
      ∃ h : V → ℤ, IsHeightFunction T h ∧ ∀ ⦃x y : V⦄, x ∈ highInDegSet T → h y ≤ h x := .rfl

/-- Every max-grounded tree is a grounded tree. -/
theorem IsMaxGroundedTree.isGroundedTree {T : Digraph V} (hT : IsMaxGroundedTree T) :
    IsGroundedTree T := by
  obtain ⟨hTr, h, hh, hmax⟩ := hT
  exact ⟨hTr, h, hh, fun u v hu hv ↦ le_antisymm (hmax hv) (hmax hu)⟩

/-- In a max-grounded tree, any height function is maximized on `highInDegSet T`. -/
theorem IsMaxGroundedTree.le_of_isHeightFunction {T : Digraph V} (hT : IsMaxGroundedTree T)
    {h : V → ℤ} (hh : IsHeightFunction T h) {x y : V} (hx : x ∈ highInDegSet T) :
    h y ≤ h x := by
  obtain ⟨hTr, h₀, hh₀, hmax⟩ := hT
  have hdiff := isHeightFunction_eq_add_const_of_isOrientedTree hTr hh₀ hh y x
  linarith [hmax (y := y) hx]

private theorem isMaxGroundedTree_of_iso {S : Digraph U} {T : Digraph V} (ψ : S.Iso T)
    (hT : IsMaxGroundedTree T) : IsMaxGroundedTree S := by
  obtain ⟨hTr, h, hh, hmax⟩ := hT
  refine ⟨isOrientedTree_of_iso ψ hTr, fun x ↦ h (ψ x),
    hh.comp_hom ψ.toRelEmbedding.toRelHom, fun x y hx ↦ hmax ?_⟩
  obtain ⟨a, b, hab, hax, hbx⟩ := mem_highInDegSet_iff.mp hx
  exact mem_highInDegSet_iff.mpr ⟨ψ a, ψ b, ψ.injective.ne hab,
    ψ.map_rel_iff.mpr hax, ψ.map_rel_iff.mpr hbx⟩

/-- `IsMaxGroundedTree` is preserved under digraph isomorphism. -/
theorem isMaxGroundedTree_iff_of_iso {S : Digraph U} {T : Digraph V} (φ : S.Iso T) :
    IsMaxGroundedTree S ↔ IsMaxGroundedTree T :=
  ⟨isMaxGroundedTree_of_iso φ.symm, isMaxGroundedTree_of_iso φ⟩

/-- A digraph `F` is **$\delta^+$-enforcible** if there exists `d ≥ 1` such that every
finite loopless digraph `D` with `d ≤ D.minOutDegree` contains a copy of `F`. -/
def IsDeltaPlusEnforcible (F : Digraph U) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ (n : ℕ) (D : Digraph (Fin n)),
    D.IsLoopless → d ≤ D.minOutDegree → F.ContainsCopy D

/-- Definitional unfolding of `IsDeltaPlusEnforcible`. -/
lemma isDeltaPlusEnforcible_def (F : Digraph U) :
    IsDeltaPlusEnforcible F = (∃ d : ℕ, 0 < d ∧ ∀ (n : ℕ) (D : Digraph (Fin n)),
      D.IsLoopless → d ≤ D.minOutDegree → F.ContainsCopy D) := rfl

/-- Characterization of `IsDeltaPlusEnforcible`. -/
@[simp, grind =]
theorem isDeltaPlusEnforcible_iff {F : Digraph U} :
    IsDeltaPlusEnforcible F ↔ ∃ d : ℕ, 0 < d ∧ ∀ (n : ℕ) (D : Digraph (Fin n)),
      D.IsLoopless → d ≤ D.minOutDegree → F.ContainsCopy D := .rfl

/-- `IsDeltaPlusEnforcible` is preserved under digraph isomorphism. -/
theorem isDeltaPlusEnforcible_iff_of_iso {E : Digraph U} {F : Digraph V} (φ : E.Iso F) :
    IsDeltaPlusEnforcible E ↔ IsDeltaPlusEnforcible F := by
  simp only [isDeltaPlusEnforcible_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ φ.containsCopy_iff_left

/-- A $\delta^+$-enforcible digraph embeds into every finite nonempty loopless digraph `D` (in any
universe) of sufficiently large minimum out-degree. -/
theorem IsDeltaPlusEnforcible.exists_threshold_forall {F : Digraph U}
    (hF : IsDeltaPlusEnforcible F) :
    ∃ d : ℕ, 0 < d ∧ ∀ {W : Type*} [Fintype W] [Nonempty W] (D : Digraph W),
      D.IsLoopless → d ≤ D.minOutDegree → F.ContainsCopy D := by
  obtain ⟨d, hdpos, hd⟩ := hF
  refine ⟨d, hdpos, fun {W} _ _ D hloop hmin ↦ ?_⟩
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let D' : Digraph (Fin (Fintype.card W)) := D.mapEquiv e
  have φ : D.Iso D' := D.isoMapEquiv e
  have hloop' : D'.IsLoopless := φ.isLoopless_iff.mp hloop
  have hmin' : d ≤ D'.minOutDegree := by
    have _ : Nonempty (Fin (Fintype.card W)) := ⟨e (Classical.arbitrary W)⟩
    rw [Digraph.le_minOutDegree_iff]
    intro x
    obtain ⟨w, rfl⟩ := e.surjective x
    have hdeg : D'.outDegree (e w) = D.outDegree w := by
      simpa only [Digraph.isoMapEquiv_apply] using (D.isoMapEquiv e).outDegree_eq w
    rw [hdeg]
    exact hmin.trans (D.minOutDegree_le w)
  exact (φ.containsCopy_iff_right).mpr (hd _ D' hloop' hmin')

/-- Characterization of `IsDeltaPlusEnforcible` over arbitrary finite nonempty host types `W` in
`Type`. -/
theorem isDeltaPlusEnforcible_iff_forall_fintype {F : Digraph U} :
    IsDeltaPlusEnforcible F ↔
      ∃ d : ℕ, ∀ (W : Type) [Fintype W] [Nonempty W] (D : Digraph W),
        D.IsLoopless → d ≤ D.minOutDegree → F.ContainsCopy D := by
  constructor
  · intro hF
    obtain ⟨d, _, hd⟩ := hF.exists_threshold_forall
    exact ⟨d, fun W _ _ D hloop hmin ↦ hd D hloop hmin⟩
  · rintro ⟨d, hd⟩
    refine ⟨max d 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1),
      fun n D hloop hmin ↦ ?_⟩
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hbot : D = ⊥ := by ext x; exact x.elim0
      rw [hbot, Digraph.minOutDegree_bot] at hmin
      omega
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact hd (Fin n) D hloop ((le_max_left d 1).trans hmin)

/-- **KAMAK tree conjecture** (Hons, Klimošová, Kucheriya, Mikšaník, Tkadlec, Tyomkyn 2025,
Conjecture 1.4): every finite grounded forest is $\delta^+$-enforcible. -/
def ConjectureKAMAKTree : Prop :=
  ∀ (U : Type) [Fintype U] (F : Digraph U), IsGroundedForest F → IsDeltaPlusEnforcible F

/-- Definitional unfolding of `ConjectureKAMAKTree`. -/
lemma conjectureKAMAKTree_def :
    ConjectureKAMAKTree =
      (∀ (U : Type) [Fintype U] (F : Digraph U), IsGroundedForest F → IsDeltaPlusEnforcible F) :=
  rfl

/-- Characterization of `ConjectureKAMAKTree`. -/
@[simp, grind =]
theorem conjectureKAMAKTree_iff :
    ConjectureKAMAKTree ↔
      ∀ (U : Type) [Fintype U] (F : Digraph U), IsGroundedForest F → IsDeltaPlusEnforcible F :=
  .rfl

end HeightAndGrounded

section BroomsAndTyped

variable {V : Type*}

/-- An **out-arborescence** rooted at `r` is a rooted tree whose unique root source is `r` and in
which every vertex is reachable from `r` along directed arcs. -/
def IsOutArborescence (T : Digraph V) (r : V) : Prop :=
  T.IsRootedTree ∧ T.IsSource r ∧ ∀ v : V, ReflTransGen T.Adj r v

/-- Definitional unfolding of `IsOutArborescence`. -/
lemma isOutArborescence_def (T : Digraph V) (r : V) :
    IsOutArborescence T r = (T.IsRootedTree ∧ T.IsSource r ∧ ∀ v : V, ReflTransGen T.Adj r v) :=
  rfl

/-- Characterization of `IsOutArborescence`. -/
@[simp, grind =]
theorem isOutArborescence_iff {T : Digraph V} {r : V} :
    IsOutArborescence T r ↔ T.IsRootedTree ∧ T.IsSource r ∧ ∀ v : V, ReflTransGen T.Adj r v :=
  .rfl

/-- On finite vertex types, `IsOutArborescence T r` simplifies to
`T.IsRootedTree ∧ T.IsSource r`. -/
theorem isOutArborescence_iff_finite [Finite V] {T : Digraph V} {r : V} :
    IsOutArborescence T r ↔ T.IsRootedTree ∧ T.IsSource r := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hT, hr⟩ ↦ ⟨hT, hr, fun v ↦ ?_⟩⟩
  have _ : Nonempty V := ⟨r⟩
  obtain ⟨r', ⟨_, hreach⟩, -⟩ := hT.existsUnique_root
  have heq : r = r' := (hr.eq_of_reflTransGen (hreach r)).symm
  rw [heq]; exact hreach v

/-- Every out-arborescence is an out-forest. -/
theorem IsOutArborescence.isOutForest {T : Digraph V} {r : V} (h : IsOutArborescence T r) :
    T.IsOutForest :=
  ⟨h.1.isAcyclic, fun _ _ _ h₁ h₂ ↦ h.1.isRootedForest.eq_of_adj_right h₁ h₂⟩

/-- Every out-arborescence is a rooted tree. -/
theorem IsOutArborescence.isRootedTree {T : Digraph V} {r : V} (h : IsOutArborescence T r) :
    T.IsRootedTree := h.1

/-- The root of an out-arborescence is a source. -/
theorem IsOutArborescence.isSource {T : Digraph V} {r : V} (h : IsOutArborescence T r) :
    T.IsSource r := h.2.1

/-- Every vertex of an out-arborescence is reachable from its root. -/
theorem IsOutArborescence.reflTransGen {T : Digraph V} {r : V} (h : IsOutArborescence T r)
    (v : V) : ReflTransGen T.Adj r v := h.2.2 v

/-- The depth of a vertex `v` relative to root `r` in a digraph `T`, defined as the infimum of
lengths of directed walks from `r` to `v`. -/
noncomputable def arborDepth (T : Digraph V) (r v : V) : ℕ :=
  sInf {n : ℕ | ∃ w : TauCeti.ArrowWalk T.AdjHom r v, w.length = n}

/-- Definitional unfolding of `arborDepth`. -/
lemma arborDepth_def (T : Digraph V) (r v : V) :
    arborDepth T r v = sInf {n : ℕ | ∃ w : TauCeti.ArrowWalk T.AdjHom r v, w.length = n} := rfl

/-- The root has depth `0` from itself whenever `T` is acyclic. -/
theorem arborDepth_self {T : Digraph V} (hT : T.IsAcyclic) (r : V) : arborDepth T r r = 0 := by
  rw [arborDepth_def]
  have hset : {n : ℕ | ∃ w : TauCeti.ArrowWalk T.AdjHom r r, w.length = n} = {0} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hn ↦ ⟨TauCeti.ArrowWalk.nil r, hn.symm⟩⟩
    rintro ⟨w, rfl⟩
    exact Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hT r w
  rw [hset, csInf_singleton]

/-- In an out-arborescence, the depth of `v` equals the length of any directed walk from `r` to
`v`. -/
theorem IsOutArborescence.arborDepth_eq_length {T : Digraph V} {r v : V}
    (h : IsOutArborescence T r) (w : TauCeti.ArrowWalk T.AdjHom r v) :
    arborDepth T r v = w.length := by
  rw [arborDepth_def]
  have hset : {n : ℕ | ∃ w' : TauCeti.ArrowWalk T.AdjHom r v, w'.length = n} = {w.length} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hn ↦ ⟨w, hn.symm⟩⟩
    rintro ⟨w', rfl⟩
    rw [h.isOutForest.eq_of_arrowWalk w' w]
  rw [hset, csInf_singleton]

/-- Along any arc `T.Adj u v` in an out-arborescence, `arborDepth` increases by `1`. -/
theorem IsOutArborescence.arborDepth_of_adj {T : Digraph V} {r u v : V}
    (h : IsOutArborescence T r) (huv : T.Adj u v) :
    arborDepth T r v = arborDepth T r u + 1 := by
  obtain ⟨wu⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (h.reflTransGen u)
  let _ : Quiver V := ⟨T.AdjHom⟩
  let wv : TauCeti.ArrowWalk T.AdjHom r v := wu.cons ⟨huv⟩
  rw [h.arborDepth_eq_length wu, h.arborDepth_eq_length wv]
  rfl

/-- An out-arborescence `T` rooted at `r` is **$(ℓ, d)$-balanced** if every leaf (sink) lies
at depth `ℓ` from `r` and every non-leaf has out-degree `(T.outNeighborSet v).ncard = d`. -/
def IsBalancedOutArborescence (T : Digraph V) (r : V) (ℓ d : ℕ) : Prop :=
  IsOutArborescence T r ∧
    (∀ v : V, T.IsSink v → arborDepth T r v = ℓ) ∧
    (∀ v : V, ¬ T.IsSink v → (T.outNeighborSet v).ncard = d)

/-- Definitional unfolding of `IsBalancedOutArborescence`. -/
lemma isBalancedOutArborescence_def (T : Digraph V) (r : V) (ℓ d : ℕ) :
    IsBalancedOutArborescence T r ℓ d =
      (IsOutArborescence T r ∧
        (∀ v : V, T.IsSink v → arborDepth T r v = ℓ) ∧
        (∀ v : V, ¬ T.IsSink v → (T.outNeighborSet v).ncard = d)) := rfl

/-- Characterization of `IsBalancedOutArborescence`. -/
@[simp, grind =]
theorem isBalancedOutArborescence_iff {T : Digraph V} {r : V} {ℓ d : ℕ} :
    IsBalancedOutArborescence T r ℓ d ↔
      IsOutArborescence T r ∧
        (∀ v : V, T.IsSink v → arborDepth T r v = ℓ) ∧
        (∀ v : V, ¬ T.IsSink v → (T.outNeighborSet v).ncard = d) := .rfl

/-- On finite vertex types, `(T.outNeighborSet v).ncard = T.outDegree v`. -/
theorem isBalancedOutArborescence_iff_outDegree [Fintype V] {T : Digraph V} {r : V} {ℓ d : ℕ} :
    IsBalancedOutArborescence T r ℓ d ↔
      IsOutArborescence T r ∧
        (∀ v : V, T.IsSink v → arborDepth T r v = ℓ) ∧
        (∀ v : V, ¬ T.IsSink v → T.outDegree v = d) := by
  simp only [isBalancedOutArborescence_def, Digraph.outDegree_def]

/-- An out-arborescence `T` rooted at `r` is a **$(k, d)$-broom** (`1 ≤ d`) if either:
- `T` is `(ℓ, d)`-balanced for some `1 ≤ ℓ ≤ k`, or
- `T` is obtained from a `(k + 1, d)`-balanced out-arborescence by subdividing each out-arc of `r`
  a non-negative number of times (meaning `(T.outNeighborSet r).ncard = d`, and each child `c` of
  `r` reaches some `u` via degree-`1` subdivision vertices such that the subtree rooted at `u` is
  `(k, d)`-balanced). -/
def IsBroom (T : Digraph V) (r : V) (k d : ℕ) : Prop :=
  1 ≤ d ∧ IsOutArborescence T r ∧
    ((∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ k ∧ IsBalancedOutArborescence T r ℓ d) ∨
      ((T.outNeighborSet r).ncard = d ∧
        ∀ c : V, T.Adj r c → ∃ u : V, ReflTransGen T.Adj c u ∧
          (∀ w : V, ReflTransGen T.Adj c w → TransGen T.Adj w u →
            (T.outNeighborSet w).ncard = 1) ∧
          IsBalancedOutArborescence
            (T.induce {v : V | ReflTransGen T.Adj u v}) ⟨u, ReflTransGen.refl⟩ k d))

/-- Definitional unfolding of `IsBroom`. -/
lemma isBroom_def (T : Digraph V) (r : V) (k d : ℕ) :
    IsBroom T r k d = (1 ≤ d ∧ IsOutArborescence T r ∧
      ((∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ k ∧ IsBalancedOutArborescence T r ℓ d) ∨
        ((T.outNeighborSet r).ncard = d ∧
          ∀ c : V, T.Adj r c → ∃ u : V, ReflTransGen T.Adj c u ∧
            (∀ w : V, ReflTransGen T.Adj c w → TransGen T.Adj w u →
              (T.outNeighborSet w).ncard = 1) ∧
            IsBalancedOutArborescence
              (T.induce {v : V | ReflTransGen T.Adj u v}) ⟨u, ReflTransGen.refl⟩ k d))) := rfl

/-- Characterization of `IsBroom`. -/
@[simp, grind =]
theorem isBroom_iff {T : Digraph V} {r : V} {k d : ℕ} :
    IsBroom T r k d ↔ 1 ≤ d ∧ IsOutArborescence T r ∧
      ((∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ k ∧ IsBalancedOutArborescence T r ℓ d) ∨
        ((T.outNeighborSet r).ncard = d ∧
          ∀ c : V, T.Adj r c → ∃ u : V, ReflTransGen T.Adj c u ∧
            (∀ w : V, ReflTransGen T.Adj c w → TransGen T.Adj w u →
              (T.outNeighborSet w).ncard = 1) ∧
            IsBalancedOutArborescence
              (T.induce {v : V | ReflTransGen T.Adj u v}) ⟨u, ReflTransGen.refl⟩ k d)) := .rfl

/-- The root of a `(k, d)`-broom has out-degree `(T.outNeighborSet r).ncard = d`. -/
theorem IsBroom.outNeighborSet_ncard_root {T : Digraph V} {r : V} {k d : ℕ}
    (hB : IsBroom T r k d) : (T.outNeighborSet r).ncard = d := by
  obtain ⟨hd, hArb, hcases⟩ := hB
  rcases hcases with ⟨ℓ, hℓ1, _, _, hsink, hdeg⟩ | ⟨hrdeg, _⟩
  · apply hdeg r
    intro hsr
    have h0 := arborDepth_self hArb.1.isAcyclic r
    have h1 := hsink r hsr
    omega
  · exact hrdeg

/-- The root of a `(k, d)`-broom is never a sink. -/
theorem IsBroom.not_isSink_root {T : Digraph V} {r : V} {k d : ℕ}
    (hB : IsBroom T r k d) : ¬ T.IsSink r := by
  intro hsr
  have hdeg := hB.outNeighborSet_ncard_root
  have hemp : T.outNeighborSet r = ∅ := by
    ext x; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hrx ↦ hsr x hrx
  rw [hemp, Set.ncard_empty] at hdeg
  exact absurd hdeg (by have := hB.1; omega)

private lemma reflTransGen_along_degree_one {T : Digraph V}
    {c u : V} (hw : ∀ w : V, ReflTransGen T.Adj c w → TransGen T.Adj w u →
      (T.outNeighborSet w).ncard = 1)
    {x : V} (hcx : ReflTransGen T.Adj c x) (hxu : TransGen T.Adj x u)
    {y : V} (hxy : ReflTransGen T.Adj x y) :
    TransGen T.Adj y u ∨ ReflTransGen T.Adj u y := by
  refine TransGen.head_induction_on hxu ?_ ?_ hcx hxy
  · intro a hau hca hay
    rcases ReflTransGen.cases_head hay with rfl | ⟨x₁, hax₁, hx₁y⟩
    · exact .inl (.single hau)
    · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hw a hca (.single hau))
      have hx₁z : x₁ = z := Set.mem_singleton_iff.mp (hz ▸ hax₁)
      have huz : u = z := Set.mem_singleton_iff.mp (hz ▸ hau)
      rw [← huz.trans hx₁z.symm] at hx₁y
      exact .inr hx₁y
  · intro a b hab hbu ih hca hay
    rcases ReflTransGen.cases_head hay with rfl | ⟨x₁, hax₁, hx₁y⟩
    · exact .inl (hbu.head hab)
    · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hw a hca (hbu.head hab))
      have hx₁z : x₁ = z := Set.mem_singleton_iff.mp (hz ▸ hax₁)
      have hbz : b = z := Set.mem_singleton_iff.mp (hz ▸ hab)
      rw [← hbz.trans hx₁z.symm] at hx₁y
      exact ih (hca.tail hab) hx₁y

/-- In a `(k, d)`-broom `T`, any vertex `v` that reaches a sink `y` along a directed walk of length
between `1` and `k` has `(T.outNeighborSet v).ncard = d`. -/
theorem IsBroom.outNeighborSet_ncard_eq_of_arrowWalk_isSink {T : Digraph V} {r v y : V} {k d : ℕ}
    (hB : IsBroom T r k d) (p : TauCeti.ArrowWalk T.AdjHom v y)
    (hpos : 1 ≤ p.length) (hle : p.length ≤ k) (hy : T.IsSink y) :
    (T.outNeighborSet v).ncard = d := by
  have hnsink : ¬ T.IsSink v := by
    intro hsv
    have hvy : ReflTransGen T.Adj v y := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
    have heq : v = y := (hsv.eq_of_reflTransGen hvy).symm
    subst heq
    have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hB.2.1.1.isAcyclic v p
    omega
  obtain ⟨hd, hArb, hcases⟩ := hB
  rcases hcases with ⟨ℓ, _, _, _, _, hdeg⟩ | ⟨hrdeg, hsub⟩
  · exact hdeg v hnsink
  · by_cases hvr : v = r
    · subst hvr; exact hrdeg
    · have hrv : ReflTransGen T.Adj r v := hArb.reflTransGen v
      rcases Relation.ReflTransGen.cases_head hrv with rfl | ⟨c, hrc, hcv⟩
      · exact (hvr rfl).elim
      · obtain ⟨u, hcu, hw1, hbal⟩ := hsub c hrc
        have huv : ReflTransGen T.Adj u v := by
          rcases eq_or_ne c u with rfl | hcne
          · exact hcv
          · have hctu : TransGen T.Adj c u :=
              (Relation.reflTransGen_iff_eq_or_transGen.mp hcu).resolve_left hcne.symm
            rcases reflTransGen_along_degree_one hw1 .refl hctu hcv with hvtu | huv
            · exfalso
              have hvy : ReflTransGen T.Adj v y :=
                Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
              rcases reflTransGen_along_degree_one hw1 hcv hvtu hvy with hytu | huy
              · obtain ⟨z, hyz, -⟩ := Relation.TransGen.head'_iff.mp hytu
                exact hy z hyz
              · obtain ⟨q₁⟩ :=
                  Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvtu.to_reflTransGen
                have hq₁_pos : 1 ≤ q₁.length := by
                  cases q₁ with
                  | nil => exact (hArb.1.isAcyclic.ne_of_transGen hvtu rfl).elim
                  | cons _ _ => exact Nat.succ_pos _
                have hind_reach :
                    ReflTransGen (T.induce {x | ReflTransGen T.Adj u x}).Adj
                      ⟨u, .refl⟩ ⟨y, huy⟩ := by
                  rw [Digraph.reflTransGen_induce_iff]
                  obtain ⟨qy⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr huy
                  refine ⟨qy, fun w hw_mem ↦ ?_⟩
                  clear p hpos hle hy hvy
                  induction qy with
                  | nil =>
                    simp only [Quiver.Path.vertices_nil, List.mem_singleton] at hw_mem
                    subst hw_mem; exact .refl
                  | @cons a b qy' e ih =>
                    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                      List.mem_append, List.mem_singleton] at hw_mem
                    rcases hw_mem with hmem | rfl
                    · exact ih (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨qy'⟩) hmem
                    · exact (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨qy'⟩).tail e.down
                obtain ⟨q₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hind_reach
                have hy_sink_ind :
                    (T.induce {x | ReflTransGen T.Adj u x}).IsSink ⟨y, huy⟩ :=
                  fun z hz ↦ hy z.1 (Digraph.induce_adj.mp hz)
                have hlen₂ : q₂.length = k := by
                  rw [← hbal.1.arborDepth_eq_length q₂]
                  exact hbal.2.1 ⟨y, huy⟩ hy_sink_ind
                -- Map `q₂` back to `T` and concatenate with `q₁`
                let _ : Quiver V := ⟨T.AdjHom⟩
                let mapInd : ∀ {a b : {x : V | ReflTransGen T.Adj u x}},
                    TauCeti.ArrowWalk (T.induce {x | ReflTransGen T.Adj u x}).AdjHom a b →
                      TauCeti.ArrowWalk T.AdjHom a.1 b.1 := by
                  intro a b w_ind
                  induction w_ind with
                  | nil => exact .nil a.1
                  | cons w' e ih => exact ih.cons ⟨Digraph.induce_adj.mp e.down⟩
                have hmap_len : ∀ {a b : {x : V | ReflTransGen T.Adj u x}}
                    (w_ind : TauCeti.ArrowWalk
                      (T.induce {x | ReflTransGen T.Adj u x}).AdjHom a b),
                    (mapInd w_ind).length = w_ind.length := by
                  intro a b w_ind
                  induction w_ind with
                  | nil => rfl
                  | cons _ _ ih => exact congrArg Nat.succ ih
                let p_comp : TauCeti.ArrowWalk T.AdjHom v y := q₁.comp (mapInd q₂)
                have hp_eq : p = p_comp := hArb.isOutForest.eq_of_arrowWalk p p_comp
                have hplen : p.length = q₁.length + q₂.length := by
                  have hc : p_comp.length = q₁.length + (mapInd q₂).length :=
                    Quiver.Path.length_comp q₁ (mapInd q₂)
                  rw [hp_eq, hc, hmap_len]
                omega
            · exact huv
        have hv_nsink_ind : ¬ (T.induce {x | ReflTransGen T.Adj u x}).IsSink ⟨v, huv⟩ := by
          obtain ⟨z, hvz⟩ : ∃ z, T.Adj v z := by
            rw [Digraph.isSink_iff] at hnsink; push Not at hnsink; exact hnsink
          exact fun hs ↦ hs ⟨z, huv.tail hvz⟩ (Digraph.induce_adj.mpr hvz)
        have hdeg_ind := hbal.2.2 ⟨v, huv⟩ hv_nsink_ind
        have himg : T.outNeighborSet v =
            Subtype.val '' ((T.induce {x | ReflTransGen T.Adj u x}).outNeighborSet ⟨v, huv⟩) := by
          ext z; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image, Subtype.exists,
            Digraph.induce_adj, Set.mem_ofPred_eq]
          exact ⟨fun hvz ↦ ⟨z, huv.tail hvz, hvz, rfl⟩, fun ⟨_, _, hvz, rfl⟩ ↦ hvz⟩
        rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
        exact hdeg_ind

/-- A digraph `D` with nonempty root set `R ⊆ V` is a **$(k, d)$-broom digraph** if it is
an internally vertex-disjoint union of $(k, d)$-brooms `(T_r)_{r ∈ R}` whose leaves lie in `R` and
whose internal vertices lie outside `R`. -/
def IsBroomDigraph (D : Digraph V) (R : Set V) (k d : ℕ) : Prop :=
  R.Nonempty ∧ ∃ T : R → D.Subgraph,
    (∀ u v : V, D.Adj u v ↔ ∃ r : R, (T r).Adj u v) ∧
    (∀ v : V, ∃ r : R, v ∈ (T r).verts) ∧
    (∀ r : R, ∃ hr : r.1 ∈ (T r).verts,
      IsBroom (T r).coe ⟨r.1, hr⟩ k d ∧
      (∀ x : V, ∀ hx : x ∈ (T r).verts, (T r).coe.IsSink ⟨x, hx⟩ → x ∈ R) ∧
      (∀ x : V, ∀ hx : x ∈ (T r).verts, x ≠ r.1 → ¬ (T r).coe.IsSink ⟨x, hx⟩ → x ∉ R)) ∧
    (∀ r₁ r₂ : R, r₁ ≠ r₂ → (T r₁).verts ∩ (T r₂).verts ⊆ R)

/-- Definitional unfolding of `IsBroomDigraph`. -/
lemma isBroomDigraph_def (D : Digraph V) (R : Set V) (k d : ℕ) :
    IsBroomDigraph D R k d =
      (R.Nonempty ∧ ∃ T : R → D.Subgraph,
        (∀ u v : V, D.Adj u v ↔ ∃ r : R, (T r).Adj u v) ∧
        (∀ v : V, ∃ r : R, v ∈ (T r).verts) ∧
        (∀ r : R, ∃ hr : r.1 ∈ (T r).verts,
          IsBroom (T r).coe ⟨r.1, hr⟩ k d ∧
          (∀ x : V, ∀ hx : x ∈ (T r).verts, (T r).coe.IsSink ⟨x, hx⟩ → x ∈ R) ∧
          (∀ x : V, ∀ hx : x ∈ (T r).verts, x ≠ r.1 → ¬ (T r).coe.IsSink ⟨x, hx⟩ → x ∉ R)) ∧
        (∀ r₁ r₂ : R, r₁ ≠ r₂ → (T r₁).verts ∩ (T r₂).verts ⊆ R)) := rfl

/-- Characterization of `IsBroomDigraph`. -/
@[simp, grind =]
theorem isBroomDigraph_iff {D : Digraph V} {R : Set V} {k d : ℕ} :
    IsBroomDigraph D R k d ↔
      R.Nonempty ∧ ∃ T : R → D.Subgraph,
        (∀ u v : V, D.Adj u v ↔ ∃ r : R, (T r).Adj u v) ∧
        (∀ v : V, ∃ r : R, v ∈ (T r).verts) ∧
        (∀ r : R, ∃ hr : r.1 ∈ (T r).verts,
          IsBroom (T r).coe ⟨r.1, hr⟩ k d ∧
          (∀ x : V, ∀ hx : x ∈ (T r).verts, (T r).coe.IsSink ⟨x, hx⟩ → x ∈ R) ∧
          (∀ x : V, ∀ hx : x ∈ (T r).verts, x ≠ r.1 → ¬ (T r).coe.IsSink ⟨x, hx⟩ → x ∉ R)) ∧
        (∀ r₁ r₂ : R, r₁ ≠ r₂ → (T r₁).verts ∩ (T r₂).verts ⊆ R) := .rfl

/-- In a `(k, d)`-broom digraph, `1 ≤ d`. -/
theorem IsBroomDigraph.one_le_degree {D : Digraph V} {R : Set V} {k d : ℕ}
    (hBD : IsBroomDigraph D R k d) : 1 ≤ d := by
  obtain ⟨⟨r₀, hr₀⟩, _, _, _, hbroom, _⟩ := hBD
  obtain ⟨_, hB, _, _⟩ := hbroom ⟨r₀, hr₀⟩
  exact hB.1

/-- Every `(k, d)`-broom digraph is loopless. -/
theorem IsBroomDigraph.isLoopless {D : Digraph V} {R : Set V} {k d : ℕ}
    (hBD : IsBroomDigraph D R k d) : D.IsLoopless := by
  obtain ⟨_, T, hadj, _, hbroom, _⟩ := hBD
  intro v hvv
  obtain ⟨r, hrv⟩ := (hadj v v).mp hvv
  obtain ⟨_, hB, _, _⟩ := hbroom r
  exact hB.2.1.isOutForest.isLoopless ⟨v, T r |>.head_vert hrv⟩ hrv

/-- Every vertex in the root set `R` of a `(k, d)`-broom digraph has
`(D.outNeighborSet r).ncard = d`. -/
theorem IsBroomDigraph.outNeighborSet_ncard_eq_of_mem {D : Digraph V} {R : Set V} {k d : ℕ}
    (hBD : IsBroomDigraph D R k d) {r : V} (hr : r ∈ R) :
    (D.outNeighborSet r).ncard = d := by
  obtain ⟨_, T, hadj, _, hbroom, _⟩ := hBD
  let r₀ : R := ⟨r, hr⟩
  obtain ⟨hr_mem, hB, _, hnonroot⟩ := hbroom r₀
  have hset : D.outNeighborSet r =
      Subtype.val '' ((T r₀).coe.outNeighborSet ⟨r, hr_mem⟩) := by
    ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image, Subtype.exists,
      Digraph.Subgraph.coe_adj]
    constructor
    · intro hry
      obtain ⟨r', hr'y⟩ := (hadj r y).mp hry
      by_cases hrr' : r' = r₀
      · subst hrr'; exact ⟨y, (T r₀).tail_vert hr'y, hr'y, rfl⟩
      · have hr_in : r ∈ (T r').verts := (T r').head_vert hr'y
        have hy_in : y ∈ (T r').verts := (T r').tail_vert hr'y
        have hne_val : r ≠ r'.1 := fun heq ↦ hrr' (Subtype.ext heq.symm)
        have hnsink : ¬ (T r').coe.IsSink ⟨r, hr_in⟩ := fun hs ↦ hs ⟨y, hy_in⟩ hr'y
        exact ((hbroom r').choose_spec.2.2 r hr_in hne_val hnsink hr).elim
    · rintro ⟨_, _, hry, rfl⟩
      exact (T r₀).adj_sub hry
  rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact hB.outNeighborSet_ncard_root

/-- Every vertex outside `R` in a `(k, d)`-broom digraph has at most one in-neighbor in `D`. -/
theorem IsBroomDigraph.inNeighborSet_subsingleton_of_notMem {D : Digraph V} {R : Set V} {k d : ℕ}
    (hBD : IsBroomDigraph D R k d) {v : V} (hv : v ∉ R) :
    (D.inNeighborSet v).Subsingleton := by
  obtain ⟨_, T, hadj, _, hbroom, hdisj⟩ := hBD
  intro u₁ hu₁ u₂ hu₂
  obtain ⟨r₁, hr₁⟩ := (hadj u₁ v).mp hu₁
  obtain ⟨r₂, hr₂⟩ := (hadj u₂ v).mp hu₂
  have hv₁ : v ∈ (T r₁).verts := (T r₁).tail_vert hr₁
  have hv₂ : v ∈ (T r₂).verts := (T r₂).tail_vert hr₂
  have heqr : r₁ = r₂ := by
    by_contra hne
    exact hv (hdisj r₁ r₂ hne ⟨hv₁, hv₂⟩)
  subst heqr
  obtain ⟨_, hB, _, _⟩ := hbroom r₁
  have hsub := hB.2.1.isOutForest.eq_of_adj_right
    (u₁ := ⟨u₁, (T r₁).head_vert hr₁⟩) (u₂ := ⟨u₂, (T r₁).head_vert hr₂⟩)
    (v := ⟨v, hv₁⟩) hr₁ hr₂
  exact congrArg Subtype.val hsub

/-- No vertex of a `(k, d)`-broom digraph is a sink in `D`. -/
theorem IsBroomDigraph.not_isSink {D : Digraph V} {R : Set V} {k d : ℕ}
    (hBD : IsBroomDigraph D R k d) (v : V) : ¬ D.IsSink v := by
  by_cases hv : v ∈ R
  · intro hsv
    have hdeg := hBD.outNeighborSet_ncard_eq_of_mem hv
    have hemp : D.outNeighborSet v = ∅ := by
      ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hvy ↦ hsv y hvy
    rw [hemp, Set.ncard_empty] at hdeg
    have hd := hBD.one_le_degree
    omega
  · obtain ⟨_, T, _, hcov, hbroom, _⟩ := hBD
    obtain ⟨r, hvr⟩ := hcov v
    obtain ⟨_, _, hsink_mem, _⟩ := hbroom r
    have hnsink : ¬ (T r).coe.IsSink ⟨v, hvr⟩ := fun hs ↦ hv (hsink_mem v hvr hs)
    rw [Digraph.isSink_iff] at hnsink; push Not at hnsink
    obtain ⟨⟨y, _⟩, hvy⟩ := hnsink
    exact fun hsv ↦ hsv y ((T r).adj_sub hvy)

/-- In a finite `(k, d)`-broom digraph `(D, R)`, every vertex can reach `R` along directed arcs. -/
theorem IsBroomDigraph.exists_arrowWalk_mem [Finite V] {D : Digraph V} {R : Set V} {k d : ℕ}
    (hBD : IsBroomDigraph D R k d) (v : V) :
    ∃ z ∈ R, Nonempty (TauCeti.ArrowWalk D.AdjHom v z) := by
  by_cases hv : v ∈ R
  · exact ⟨v, hv, ⟨TauCeti.ArrowWalk.nil v⟩⟩
  · obtain ⟨_, T, _, hcov, hbroom, _⟩ := hBD
    obtain ⟨r, hvr⟩ := hcov v
    obtain ⟨_, hB, hsink_mem, _⟩ := hbroom r
    have _ : Finite (T r).verts := Subtype.finite
    obtain ⟨⟨z, hzr⟩, hzsink, hvz⟩ := hB.2.1.isOutForest.exists_isSink_reflTransGen ⟨v, hvr⟩
    obtain ⟨p_coe⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvz
    let _ : Quiver V := ⟨D.AdjHom⟩
    let liftWalk : ∀ {a b : (T r).verts},
        TauCeti.ArrowWalk (T r).coe.AdjHom a b → TauCeti.ArrowWalk D.AdjHom a.1 b.1 := by
      intro a b w
      induction w with
      | nil => exact .nil a.1
      | cons w' e ih => exact ih.cons ⟨(T r).adj_sub e.down⟩
    exact ⟨z, hsink_mem z hzr hzsink, ⟨liftWalk p_coe⟩⟩

private lemma lift_or_first_hit_in_broom {D : Digraph V} {R : Set V}
    {T : R → D.Subgraph} (hadj : ∀ u v : V, D.Adj u v ↔ ∃ r : R, (T r).Adj u v)
    (hdisj : ∀ r₁ r₂ : R, r₁ ≠ r₂ → (T r₁).verts ∩ (T r₂).verts ⊆ R)
    {r : R} {v : V} (hv_mem : v ∈ (T r).verts) (hv : v ∉ R)
    {y : V} (w : TauCeti.ArrowWalk D.AdjHom v y) :
    (∃ (z' : V) (hz'_mem : z' ∈ (T r).verts)
      (p : TauCeti.ArrowWalk (T r).coe.AdjHom ⟨v, hv_mem⟩ ⟨z', hz'_mem⟩),
      z' ∈ R ∧ 1 ≤ p.length ∧ p.length ≤ w.length) ∨
    (y ∉ R ∧ ∃ (hy_mem : y ∈ (T r).verts)
      (p : TauCeti.ArrowWalk (T r).coe.AdjHom ⟨v, hv_mem⟩ ⟨y, hy_mem⟩),
      p.length = w.length) := by
  induction w with
  | nil =>
    exact .inr ⟨hv, hv_mem, TauCeti.ArrowWalk.nil (Q := (T r).coe.AdjHom) ⟨v, hv_mem⟩, rfl⟩
  | @cons u t w' e ih =>
    have hlen_step :
        TauCeti.ArrowWalk.length (Q := D.AdjHom) (TauCeti.ArrowWalk.cons w' e) =
          TauCeti.ArrowWalk.length w' + 1 := rfl
    rcases ih with ⟨z', hz'_mem, p, hz'R, h1, hle⟩ | ⟨hu_notR, hu_mem, p, hplen⟩
    · refine .inl ⟨z', hz'_mem, p, hz'R, h1, ?_⟩
      change TauCeti.ArrowWalk.length p ≤
        TauCeti.ArrowWalk.length (Q := D.AdjHom) (TauCeti.ArrowWalk.cons w' e)
      omega
    · obtain ⟨r', hr'ut⟩ := (hadj u t).mp e.down
      have heqr : r' = r := by
        by_contra hne
        exact hu_notR (hdisj r' r hne ⟨(T r').head_vert hr'ut, hu_mem⟩)
      subst heqr
      have ht_mem : t ∈ (T r').verts := (T r').tail_vert hr'ut
      let p' : TauCeti.ArrowWalk (T r').coe.AdjHom ⟨v, hv_mem⟩ ⟨t, ht_mem⟩ :=
        TauCeti.ArrowWalk.cons p ⟨hr'ut⟩
      have hp'_len : TauCeti.ArrowWalk.length p' = TauCeti.ArrowWalk.length p + 1 := rfl
      by_cases htR : t ∈ R
      · refine .inl ⟨t, ht_mem, p', htR, by omega, ?_⟩
        change TauCeti.ArrowWalk.length p' ≤
          TauCeti.ArrowWalk.length (Q := D.AdjHom) (TauCeti.ArrowWalk.cons w' e)
        omega
      · refine .inr ⟨htR, ht_mem, p', ?_⟩
        change TauCeti.ArrowWalk.length p' =
          TauCeti.ArrowWalk.length (Q := D.AdjHom) (TauCeti.ArrowWalk.cons w' e)
        omega

/-- **Lemma 2.3** (`\label{lem: high degree}`, `main.tex` L159–L166): In a `(k, d)`-broom digraph
`D` with root set `R`, any vertex `v` from which there is a directed walk of length at most `k` to
`R` satisfies `(D.outNeighborSet v).ncard = d`. -/
theorem IsBroomDigraph.outNeighborSet_ncard_eq_of_arrowWalk_le {D : Digraph V} {R : Set V}
    {k d : ℕ} (hBD : IsBroomDigraph D R k d) {v z : V} (hz : z ∈ R)
    (w : TauCeti.ArrowWalk D.AdjHom v z) (hw : w.length ≤ k) :
    (D.outNeighborSet v).ncard = d := by
  by_cases hv : v ∈ R
  · exact hBD.outNeighborSet_ncard_eq_of_mem hv
  · obtain ⟨_, T, hadj, hcov, hbroom, hdisj⟩ := hBD
    obtain ⟨r, hv_mem⟩ := hcov v
    obtain ⟨hr_mem, hB, _, _⟩ := hbroom r
    rcases lift_or_first_hit_in_broom hadj hdisj hv_mem hv w with
      ⟨z', hz'_mem, p, hz'R, h1, hle⟩ | ⟨hz_notR, _⟩
    · have hz'_ne_r : z' ≠ r.1 := by
        intro heq
        subst heq
        cases p with
        | nil => simp at h1
        | cons _ e => exact hB.2.1.isSource _ e.down
      have hz'_sink : (T r).coe.IsSink ⟨z', hz'_mem⟩ := by
        by_contra hnsink
        exact (hbroom r).choose_spec.2.2 z' hz'_mem hz'_ne_r hnsink hz'R
      have hdeg_coe :=
        hB.outNeighborSet_ncard_eq_of_arrowWalk_isSink p h1 (hle.trans hw) hz'_sink
      have hset : D.outNeighborSet v =
          Subtype.val '' ((T r).coe.outNeighborSet ⟨v, hv_mem⟩) := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image, Subtype.exists,
          Digraph.Subgraph.coe_adj]
        constructor
        · intro hvy
          obtain ⟨r', hr'vy⟩ := (hadj v y).mp hvy
          have heqr : r' = r := by
            by_contra hne
            exact hv (hdisj r' r hne ⟨(T r').head_vert hr'vy, hv_mem⟩)
          subst heqr
          exact ⟨y, (T r').tail_vert hr'vy, hr'vy, rfl⟩
        · rintro ⟨_, _, hvy, rfl⟩
          exact (T r).adj_sub hvy
      rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hdeg_coe
    · exact (hz_notR hz).elim

/-- Finite-degree form of **Lemma 2.3** (`\label{lem: high degree}`, `main.tex` L159–L166): in a
finite `(k, d)`-broom digraph `(D, R)`, any vertex `v` with a directed walk of length at most `k`
to `R` has `D.outDegree v = d`. -/
theorem IsBroomDigraph.outDegree_eq_of_arrowWalk_le [Fintype V] {D : Digraph V} {R : Set V}
    {k d : ℕ} (hBD : IsBroomDigraph D R k d) {v z : V} (hz : z ∈ R)
    (w : TauCeti.ArrowWalk D.AdjHom v z) (hw : w.length ≤ k) :
    D.outDegree v = d := by
  rw [Digraph.outDegree_def]
  exact hBD.outNeighborSet_ncard_eq_of_arrowWalk_le hz w hw

private lemma isAcyclic_of_star_center {W : Type*} {G : SimpleGraph W} (r₀ : W)
    (hstar : ∀ a b : W, G.Adj a b → a = r₀ ∨ b = r₀) : G.IsAcyclic := by
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ v _ huv c₁ =>
    cases c₁ with
    | nil => simp at hlen
    | @cons _ w _ hvw c₂ =>
      cases c₂ with
      | nil => simp at hlen
      | @cons _ x _ hwx c₃ =>
        have hnodup : (v :: w :: x :: c₃.support.tail).Nodup := by
          simpa [SimpleGraph.Walk.support_cons] using hc.support_nodup
        have hvw_ne : v ≠ w := G.ne_of_adj hvw
        have hwx_ne : w ≠ x := G.ne_of_adj hwx
        have hvx_ne : v ≠ x := by
          simp only [List.nodup_cons, List.mem_cons] at hnodup
          exact fun h ↦ hnodup.1 (.inr (.inl h))
        have huw_ne : u ≠ w := by
          have hmem : u ∈ x :: c₃.support.tail := by
            have hlast : u ∈ c₃.support := SimpleGraph.Walk.end_mem_support c₃
            cases c₃ with
            | nil => simp
            | cons _ _ =>
              rw [SimpleGraph.Walk.support_cons] at hlast
              exact hlast
          have hnodup_w : w ∉ x :: c₃.support.tail := (List.nodup_cons.mp
            (List.nodup_cons.mp hnodup).2).1
          exact fun h ↦ hnodup_w (h ▸ hmem)
        rcases eq_or_ne v r₀ with rfl | hvr₀
        · rcases hstar w x hwx with rfl | rfl
          · exact hvw_ne rfl
          · exact hvx_ne rfl
        · have hur₀ : u = r₀ := (hstar u v huv).resolve_right hvr₀
          have hwr₀ : w = r₀ := (hstar v w hvw).resolve_left hvr₀
          exact huw_ne (hur₀.trans hwr₀.symm)

/-- Remark after Definition 2.2 (`main.tex` L156–L157): every nonempty loopless digraph `D` in
which every vertex has `(D.outNeighborSet v).ncard = d` (`1 ≤ d`) is a `(k, d)`-broom digraph with
root set `Set.univ` for any `k : ℕ`. -/
theorem isBroomDigraph_univ_of_outNeighborSet_ncard_eq [Nonempty V] {D : Digraph V}
    (hloop : D.IsLoopless) {k d : ℕ} (hd : 1 ≤ d)
    (hout : ∀ v : V, (D.outNeighborSet v).ncard = d) :
    IsBroomDigraph D Set.univ k d := by
  let T : ↥(Set.univ : Set V) → D.Subgraph := fun r ↦
    { verts := {r.1} ∪ D.outNeighborSet r.1
      Adj := fun x y ↦ x = r.1 ∧ D.Adj r.1 y
      adj_sub := fun ⟨hx, hxy⟩ ↦ hx ▸ hxy
      head_vert := fun ⟨hx, _⟩ ↦ .inl hx
      tail_vert := fun ⟨_, hxy⟩ ↦ .inr hxy }
  refine ⟨Set.univ_nonempty, T, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact ⟨fun huv ↦ ⟨⟨u, trivial⟩, rfl, huv⟩, fun ⟨_, hx, hxy⟩ ↦ hx ▸ hxy⟩
  · intro v
    exact ⟨⟨v, trivial⟩, .inl rfl⟩
  · intro r
    refine ⟨.inl rfl, ?_, fun _ _ _ ↦ trivial, ?_⟩
    · have hArb : IsOutArborescence (T r).coe ⟨r.1, .inl rfl⟩ := by
        let r₀ : (T r).verts := ⟨r.1, .inl rfl⟩
        have _ : Nonempty (T r).verts := ⟨r₀⟩
        have hOr : (T r).coe.IsOriented := by
          intro a b ⟨_, hab⟩ ⟨hb, _⟩
          exact hloop r.1 (hb ▸ hab)
        have hstar : ∀ a b : (T r).verts,
            (T r).coe.toSimpleGraphInclusive.Adj a b → a = r₀ ∨ b = r₀ := by
          intro a b ⟨_, hrel⟩
          rcases hrel with ⟨ha, _⟩ | ⟨hb, _⟩
          · exact .inl (Subtype.ext ha)
          · exact .inr (Subtype.ext hb)
        have hconn : (T r).coe.toSimpleGraphInclusive.Connected := by
          refine ⟨fun a b ↦ ?_⟩
          have hra : (T r).coe.toSimpleGraphInclusive.Reachable r₀ a := by
            rcases a.2 with ha | ha
            · have heq : a = r₀ := Subtype.ext ha
              subst heq; rfl
            · have hne : r₀ ≠ a := fun heq ↦ hloop r.1 (congrArg Subtype.val heq ▸ ha)
              exact SimpleGraph.Adj.reachable ⟨hne, .inl ⟨rfl, ha⟩⟩
          have hrb : (T r).coe.toSimpleGraphInclusive.Reachable r₀ b := by
            rcases b.2 with hb | hb
            · have heq : b = r₀ := Subtype.ext hb
              subst heq; rfl
            · have hne : r₀ ≠ b := fun heq ↦ hloop r.1 (congrArg Subtype.val heq ▸ hb)
              exact SimpleGraph.Adj.reachable ⟨hne, .inl ⟨rfl, hb⟩⟩
          exact hra.symm.trans hrb
        have hTree : (T r).coe.toSimpleGraphInclusive.IsTree :=
          ⟨hconn, isAcyclic_of_star_center r₀ hstar⟩
        have hSub : ∀ v : (T r).verts, ((T r).coe.inNeighborSet v).Subsingleton := by
          intro v a ⟨ha, _⟩ b ⟨hb, _⟩
          exact Subtype.ext (ha.trans hb.symm)
        have hSrc : (T r).coe.IsSource r₀ := fun a ⟨ha, har⟩ ↦ hloop r.1 (ha ▸ har)
        have hReach : ∀ v : (T r).verts, ReflTransGen (T r).coe.Adj r₀ v := by
          intro v
          rcases v.2 with hv | hv
          · have heq : v = r₀ := Subtype.ext hv
            subst heq; exact .refl
          · exact .single ⟨rfl, hv⟩
        exact ⟨⟨⟨hOr, hTree⟩, hSub⟩, hSrc, hReach⟩
      have hBal1 : IsBalancedOutArborescence (T r).coe ⟨r.1, .inl rfl⟩ 1 d := by
        let r₀ : (T r).verts := ⟨r.1, .inl rfl⟩
        have hrdeg : ((T r).coe.outNeighborSet r₀).ncard = d := by
          have hset : D.outNeighborSet r.1 = Subtype.val '' ((T r).coe.outNeighborSet r₀) := by
            ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image, Subtype.exists,
              Digraph.Subgraph.coe_adj, T]
            exact ⟨fun hry ↦ ⟨y, .inr hry, ⟨rfl, hry⟩, rfl⟩, fun ⟨_, _, ⟨_, hry⟩, rfl⟩ ↦ hry⟩
          rw [← hout r.1, hset, Set.ncard_image_of_injective _ Subtype.val_injective]
        refine ⟨hArb, ?_, ?_⟩
        · intro v hsv
          rcases v.2 with hv | hv
          · exfalso
            have heq : v = r₀ := Subtype.ext hv
            subst heq
            have hemp : (T r).coe.outNeighborSet r₀ = ∅ := by
              ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
              exact fun hy ↦ hsv y hy
            rw [hemp, Set.ncard_empty] at hrdeg; omega
          · let _ : Quiver (T r).verts := ⟨(T r).coe.AdjHom⟩
            let w : TauCeti.ArrowWalk (T r).coe.AdjHom r₀ v :=
              (TauCeti.ArrowWalk.nil r₀).cons ⟨⟨rfl, hv⟩⟩
            exact hArb.arborDepth_eq_length w
        · intro v hnsv
          rcases v.2 with hv | hv
          · have heq : v = r₀ := Subtype.ext hv
            subst heq; exact hrdeg
          · exfalso
            apply hnsv
            intro y ⟨hvy, _⟩
            exact hloop r.1 (hvy ▸ hv)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine ⟨hd, hArb, .inr ⟨hBal1.2.2 ⟨r.1, .inl rfl⟩ ?_, ?_⟩⟩
        · intro hsr
          have h0 := arborDepth_self hArb.1.isAcyclic ⟨r.1, .inl rfl⟩
          have h1 := hBal1.2.1 _ hsr
          omega
        · intro c ⟨_, hrc⟩
          refine ⟨c, .refl, ?_, ?_⟩
          · intro w hcw hwu
            exfalso
            obtain ⟨z, ⟨hwz, _⟩, -⟩ := Relation.TransGen.head'_iff.mp hwu
            have hc_sink : (T r).coe.IsSink c := fun y ⟨hcy, _⟩ ↦ hloop r.1 (hcy ▸ hrc)
            have hceqw : c = w := (hc_sink.eq_of_reflTransGen hcw).symm
            subst hceqw
            exact hloop r.1 (hwz ▸ hrc)
          · have hc_sink : (T r).coe.IsSink c := fun y ⟨hcy, _⟩ ↦ hloop r.1 (hcy ▸ hrc)
            let S : Set (T r).verts := {v | ReflTransGen (T r).coe.Adj c v}
            have _ : Nonempty S := ⟨⟨c, .refl⟩⟩
            have hS_sub : ∀ x : S, x = ⟨c, .refl⟩ :=
              fun x ↦ Subtype.ext (hc_sink.eq_of_reflTransGen x.2)
            have hArb_c : IsOutArborescence ((T r).coe.induce S) ⟨c, .refl⟩ := by
              have hOr_c : ((T r).coe.induce S).IsOriented :=
                hArb.1.isRootedForest.isOriented.induce S
              have hConn_c : ((T r).coe.induce S).toSimpleGraphInclusive.Connected :=
                ⟨fun a b ↦ by rw [hS_sub a, hS_sub b]⟩
              have hAcyc_c : ((T r).coe.induce S).toSimpleGraphInclusive.IsAcyclic := by
                intro a w hw
                have h3 := hw.three_le_length
                cases w with
                | nil => simp at h3
                | @cons _ b _ hab _ => exact hab.1 (by rw [hS_sub a, hS_sub b])
              have hSub_c : ∀ x : S, (((T r).coe.induce S).inNeighborSet x).Subsingleton :=
                fun _ a _ b _ ↦ (hS_sub a).trans (hS_sub b).symm
              have hSrc_c : ((T r).coe.induce S).IsSource ⟨c, .refl⟩ := fun x hx ↦ by
                rw [hS_sub x] at hx
                exact hArb.1.isAcyclic.isLoopless c (Digraph.induce_adj.mp hx)
              exact ⟨⟨⟨hOr_c, hConn_c, hAcyc_c⟩, hSub_c⟩, hSrc_c,
                fun x ↦ hS_sub x ▸ .refl⟩
            refine ⟨hArb_c, fun x _ ↦ ?_, fun x hns ↦ ?_⟩
            · rw [hS_sub x]; exact arborDepth_self hArb_c.1.isAcyclic _
            · exfalso; apply hns; intro y hy
              rw [hS_sub x, hS_sub y] at hy
              exact hArb_c.1.isAcyclic.isLoopless _ hy
      · exact ⟨hd, hArb, .inl ⟨1, le_rfl, hk, hBal1⟩⟩
    · intro x hx hne hnsink _
      exact hnsink fun y ⟨hxy, _⟩ ↦ hne hxy
  · intro _ _ _ _ _
    exact trivial

/-- Finite-degree form of the remark after Definition 2.2 (`main.tex` L156–L157): every nonempty
finite loopless digraph `D` of constant out-degree `d ≥ 1` is a `(k, d)`-broom digraph with root
set `Set.univ` for any `k : ℕ`. -/
theorem isBroomDigraph_univ_of_outDegree_eq [Fintype V] [Nonempty V] {D : Digraph V}
    (hloop : D.IsLoopless) {k d : ℕ} (hd : 1 ≤ d)
    (hout : ∀ v : V, D.outDegree v = d) :
    IsBroomDigraph D Set.univ k d :=
  isBroomDigraph_univ_of_outNeighborSet_ncard_eq hloop hd fun v ↦ by
    rw [← Digraph.outDegree_def, hout v]

/-- A vertex `v` in `D` **has $t$-type `a`** (with respect to root set `R`) if for each
`i ∈ {1, ..., t}`, every vertex reached from `v` via a directed walk in `D` of length `i` lies in
`R` if and only if `a ⟨i - 1, _⟩ = true`. -/
def HasType (D : Digraph V) (R : Set V) (t : ℕ) (v : V) (a : Fin t → Bool) : Prop :=
  ∀ (i : Fin t) (u : V) (w : TauCeti.ArrowWalk D.AdjHom v u),
    w.length = i.1 + 1 → (u ∈ R ↔ a i = true)

/-- Definitional unfolding of `HasType`. -/
lemma hasType_def (D : Digraph V) (R : Set V) (t : ℕ) (v : V) (a : Fin t → Bool) :
    HasType D R t v a =
      (∀ (i : Fin t) (u : V) (w : TauCeti.ArrowWalk D.AdjHom v u),
        w.length = i.1 + 1 → (u ∈ R ↔ a i = true)) := rfl

/-- Characterization of `HasType`. -/
@[simp, grind =]
theorem hasType_iff {D : Digraph V} {R : Set V} {t : ℕ} {v : V} {a : Fin t → Bool} :
    HasType D R t v a ↔
      ∀ (i : Fin t) (u : V) (w : TauCeti.ArrowWalk D.AdjHom v u),
        w.length = i.1 + 1 → (u ∈ R ↔ a i = true) := .rfl

/-- `HasType` is inherited by spanning subdigraphs (with the same root set `R`). -/
theorem HasType.anti {D₁ D₂ : Digraph V} {R : Set V} {t : ℕ} {v : V} {a : Fin t → Bool}
    (hle : D₁ ≤ D₂) (ht : HasType D₂ R t v a) : HasType D₁ R t v a := by
  intro i u w hw
  let _ : Quiver V := ⟨D₂.AdjHom⟩
  let mapW : ∀ {x y : V}, TauCeti.ArrowWalk D₁.AdjHom x y → TauCeti.ArrowWalk D₂.AdjHom x y := by
    intro x y p
    induction p with
    | nil => exact .nil x
    | cons p' e ih => exact ih.cons ⟨hle e.down⟩
  have hlen : ∀ {x y : V} (p : TauCeti.ArrowWalk D₁.AdjHom x y), (mapW p).length = p.length := by
    intro x y p
    induction p with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  exact ht i u (mapW w) ((hlen w).trans hw)

/-- `HasType` restricts to arbitrary subdigraphs `H : D.Subgraph`. -/
theorem HasType.of_subgraph {D : Digraph V} {R : Set V} {t : ℕ} {v : V} {a : Fin t → Bool}
    (H : D.Subgraph) (hv : v ∈ H.verts) (ht : HasType D R t v a) :
    HasType H.coe {x : H.verts | x.1 ∈ R} t ⟨v, hv⟩ a := by
  intro i u w hw
  let _ : Quiver V := ⟨D.AdjHom⟩
  let mapW : ∀ {x y : H.verts},
      TauCeti.ArrowWalk H.coe.AdjHom x y → TauCeti.ArrowWalk D.AdjHom x.1 y.1 := by
    intro x y p
    induction p with
    | nil => exact .nil x.1
    | cons p' e ih => exact ih.cons ⟨H.adj_sub e.down⟩
  have hlen : ∀ {x y : H.verts} (p : TauCeti.ArrowWalk H.coe.AdjHom x y),
      (mapW p).length = p.length := by
    intro x y p
    induction p with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  exact ht i u.1 (mapW w) ((hlen w).trans hw)

/-- A digraph `D` is **$t$-typed** (with respect to `R`) if every vertex `v` has some $t$-type
`a : Fin t → Bool`. -/
def IsTyped (D : Digraph V) (R : Set V) (t : ℕ) : Prop :=
  ∀ v : V, ∃ a : Fin t → Bool, HasType D R t v a

/-- Definitional unfolding of `IsTyped`. -/
lemma isTyped_def (D : Digraph V) (R : Set V) (t : ℕ) :
    IsTyped D R t = (∀ v : V, ∃ a : Fin t → Bool, HasType D R t v a) := rfl

/-- Characterization of `IsTyped`. -/
@[grind =]
theorem isTyped_iff {D : Digraph V} {R : Set V} {t : ℕ} :
    IsTyped D R t ↔ ∀ v : V, ∃ a : Fin t → Bool, HasType D R t v a := .rfl

/-- Every digraph is vacuously `0`-typed. -/
@[simp]
theorem isTyped_zero (D : Digraph V) (R : Set V) : IsTyped D R 0 :=
  fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0⟩

end BroomsAndTyped

end Papers.arxiv_2505_21367
