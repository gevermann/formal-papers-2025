module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tawfiq Hamed, Mohammad Saleh, "On Cellular
   Automata", arXiv:2502.19372v1, https://arxiv.org/abs/2502.19372. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Generalized
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Preliminaries: Groups, Cayley and Circulant Graphs, Coverings, and Prodiscrete Spaces

This module formalizes the group-theoretic, graph-theoretic, and topological preliminaries from
Sections 2 and 3 of Tawfiq Hamed and Mohammad Saleh, *"On Cellular Automata"*
(`arXiv:2502.19372v1`).

## Main declarations

* `Papers.arxiv_2502_19372.actionPermHom`, `Papers.arxiv_2502_19372.actionPermHom_def`,
  `Papers.arxiv_2502_19372.actionPermHom_apply`,
  `Papers.arxiv_2502_19372.mulActionOfPermHom`,
  `Papers.arxiv_2502_19372.mulActionOfPermHom_smul`: equivalence between left group actions
  `MulAction G X` and group homomorphisms `G →* Equiv.Perm X`.
* `Papers.arxiv_2502_19372.cayleyGraph`, `Papers.arxiv_2502_19372.cayleyGraph_def`,
  `Papers.arxiv_2502_19372.cayleyGraph_adj`,
  `Papers.arxiv_2502_19372.cayleyGraph_adj_iff_of_inv`,
  `Papers.arxiv_2502_19372.connected_cayleyGraph_of_closure_eq_top`: undirected Cayley graphs on
  a group `G` and connectedness under generating connection sets `Subgroup.closure S = ⊤`.
* `Papers.arxiv_2502_19372.circulantGraph`, `Papers.arxiv_2502_19372.circulantGraph_def`,
  `Papers.arxiv_2502_19372.circulantGraph_adj`,
  `Papers.arxiv_2502_19372.circulantGraphIsoMathlibCirculant`,
  `Papers.arxiv_2502_19372.circulantGraphIsoMathlibCirculant_apply`,
  `Papers.arxiv_2502_19372.circulantGraphIsoMathlibCirculant_symm_apply`: undirected circulant
  graphs on cyclic groups and explicit isomorphism with `SimpleGraph.circulantGraph`.
* `Papers.arxiv_2502_19372.cyclic_quotient`,
  `Papers.arxiv_2502_19372.cyclicMulEquivZMod`,
  `Papers.arxiv_2502_19372.exists_mulEquiv_zmod_of_isCyclic`: cyclicity of quotient groups and
  classification of cyclic groups via `Multiplicative (ZMod n)`.
* `Papers.arxiv_2502_19372.IsGraphIso`, `Papers.arxiv_2502_19372.isGraphIso_def`,
  `Papers.arxiv_2502_19372.isGraphIso_iff`, `Papers.arxiv_2502_19372.IsCoveringMap`,
  `Papers.arxiv_2502_19372.isCoveringMap_def`, `Papers.arxiv_2502_19372.isCoveringMap_iff`,
  `Papers.arxiv_2502_19372.IsNFoldCoveringMap`,
  `Papers.arxiv_2502_19372.isNFoldCoveringMap_def`,
  `Papers.arxiv_2502_19372.isNFoldCoveringMap_iff`,
  `Papers.arxiv_2502_19372.isNFoldCoveringMap_iff_finset_card`,
  `Papers.arxiv_2502_19372.isNFoldCoveringMap_pos`,
  `Papers.arxiv_2502_19372.neighborMap`, `Papers.arxiv_2502_19372.neighborMap_coe`,
  `Papers.arxiv_2502_19372.IsGraphCovering`, `Papers.arxiv_2502_19372.isGraphCovering_def`,
  `Papers.arxiv_2502_19372.isGraphCovering_iff`,
  `Papers.arxiv_2502_19372.graphIsoOfBijectiveCovering`,
  `Papers.arxiv_2502_19372.graphIsoOfBijectiveCovering_apply`: graph isomorphisms, covering
  maps, `n`-fold coverings, Angluin–Gardiner local-bijection graph coverings, and promotion of
  bijective graph coverings to `SimpleGraph.Iso`.
* `Papers.arxiv_2502_19372.continuous_of_uniformContinuous`,
  `Papers.arxiv_2502_19372.continuous_leftShift_apply`,
  `Papers.arxiv_2502_19372.continuous_leftShift`,
  `Papers.arxiv_2502_19372.t2Space_config`,
  `Papers.arxiv_2502_19372.totallyDisconnectedSpace_config`,
  `Papers.arxiv_2502_19372.compactSpace_config`: continuity of uniformly continuous maps,
  continuity of the `G`-shift on `G → A`, and Hausdorff, totally disconnected, and compact
  properties of configuration spaces.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.19372v1`), Sections 2 and 3:

* Section 2 (Group actions): `actionPermHom`, `actionPermHom_def`, `actionPermHom_apply`,
  `mulActionOfPermHom`, and `mulActionOfPermHom_smul`.
* Section 2 (Cayley and circulant graphs): `cayleyGraph`, `cayleyGraph_def`, `cayleyGraph_adj`,
  `cayleyGraph_adj_iff_of_inv`, `connected_cayleyGraph_of_closure_eq_top`, `circulantGraph`,
  `circulantGraph_def`, `circulantGraph_adj`, `circulantGraphIsoMathlibCirculant`,
  `circulantGraphIsoMathlibCirculant_apply`, and `circulantGraphIsoMathlibCirculant_symm_apply`.
* Section 2, Proposition 2 (`main.tex:123`): `cyclic_quotient`.
* Section 2, Theorem 3 (`main.tex:127`): `cyclicMulEquivZMod` and
  `exists_mulEquiv_zmod_of_isCyclic`.
* Section 2, Definition 5 (`main.tex:135`): `IsGraphIso`, `isGraphIso_def`, and `isGraphIso_iff`.
* Section 2, Definition 6 (`main.tex:139`): `IsCoveringMap`, `isCoveringMap_def`,
  `isCoveringMap_iff`, `IsNFoldCoveringMap`, `isNFoldCoveringMap_def`, `isNFoldCoveringMap_iff`,
  `isNFoldCoveringMap_iff_finset_card`, and `isNFoldCoveringMap_pos`.
* Section 2, Proposition 7 (`main.tex:147`): `continuous_of_uniformContinuous`.
* Section 2, Definition 8 (`main.tex:151`): `neighborMap`, `neighborMap_coe`, `IsGraphCovering`,
  `isGraphCovering_def`, `isGraphCovering_iff`, `graphIsoOfBijectiveCovering`, and
  `graphIsoOfBijectiveCovering_apply`.
* Section 3, Proposition 10 (`main.tex:192`): `continuous_leftShift_apply` and
  `continuous_leftShift`.
* Section 3, Proposition 11 (`main.tex:199`): `t2Space_config`,
  `totallyDisconnectedSpace_config`, and `compactSpace_config`.

## Formalization Notes

`IsNFoldCoveringMap` enforces finiteness of every fiber (`Finite {x : V₁ // ψ x = y}`) alongside
`Nat.card {x : V₁ // ψ x = y} = n` so that infinite fibers cannot collapse to a `0`-fold covering
map via `Nat.card` junk value `0`.
-/

public section

namespace Papers.arxiv_2502_19372

open scoped Pointwise

/-! ### Group actions and permutation representations -/

section GroupActions

/-- Group homomorphism `G →* Equiv.Perm X` associated with a left group action `[MulAction G X]`.
-/
@[expose]
def actionPermHom {G X : Type*} [Group G] [MulAction G X] : G →* Equiv.Perm X :=
  MulAction.toPermHom G X

/-- Definitional expansion of `actionPermHom`. -/
theorem actionPermHom_def {G X : Type*} [Group G] [MulAction G X] :
    (actionPermHom : G →* Equiv.Perm X) = MulAction.toPermHom G X := rfl

/-- Pointwise evaluation of `actionPermHom`. -/
@[simp, grind =]
theorem actionPermHom_apply {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    actionPermHom g x = g • x := rfl

/-- Left group action of `G` on `X` induced by a group homomorphism `φ : G →* Equiv.Perm X`. -/
@[expose, instance_reducible]
def mulActionOfPermHom {G X : Type*} [Group G] (φ : G →* Equiv.Perm X) : MulAction G X :=
  MulAction.compHom X φ

/-- Scalar multiplication under `mulActionOfPermHom` evaluates via `φ`. -/
theorem mulActionOfPermHom_smul {G X : Type*} [Group G] (φ : G →* Equiv.Perm X)
    (g : G) (x : X) :
    let _ : MulAction G X := mulActionOfPermHom φ
    g • x = φ g x := rfl

end GroupActions

/-! ### Undirected Cayley graphs and circulant graphs -/

section CayleyAndCirculantGraphs

/-- Undirected Cayley graph on a group `G` with connection set `S : Set G`. -/
@[expose]
def cayleyGraph {G : Type*} [Group G] (S : Set G) : SimpleGraph G :=
  SimpleGraph.mulCayley S

/-- Definitional expansion of `cayleyGraph`. -/
theorem cayleyGraph_def {G : Type*} [Group G] (S : Set G) :
    cayleyGraph S = SimpleGraph.mulCayley S := rfl

/-- Adjacency characterization for `cayleyGraph`. -/
@[simp, grind =]
theorem cayleyGraph_adj {G : Type*} [Group G] (S : Set G) (u v : G) :
    (cayleyGraph S).Adj u v ↔ u ≠ v ∧ (u⁻¹ * v ∈ S ∨ v⁻¹ * u ∈ S) :=
  SimpleGraph.mulCayley_adj S u v

/-- When `1 ∉ S` and `S⁻¹ = S`, two vertices `u` and `v` are adjacent in `cayleyGraph S` if and
only if `v = u * s` for some `s ∈ S`. -/
theorem cayleyGraph_adj_iff_of_inv {G : Type*} [Group G] {S : Set G}
    (h1 : (1 : G) ∉ S) (hinv : S⁻¹ = S) (u v : G) :
    (cayleyGraph S).Adj u v ↔ ∃ s ∈ S, v = u * s := by
  rw [cayleyGraph_adj]
  constructor
  · rintro ⟨_, huv | hvu⟩
    · exact ⟨u⁻¹ * v, huv, (mul_inv_cancel_left u v).symm⟩
    · have hmem : (v⁻¹ * u)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hvu
      rw [hinv, mul_inv_rev, inv_inv] at hmem
      exact ⟨u⁻¹ * v, hmem, (mul_inv_cancel_left u v).symm⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun h ↦ h1 ?_, Or.inl ?_⟩
    · have h' : s = 1 := by simpa using congrArg (u⁻¹ * ·) h.symm
      exact h' ▸ hs
    · simp [hs]

/-- If `S` generates `G` (`Subgroup.closure S = ⊤`), then `cayleyGraph S` is connected. -/
theorem connected_cayleyGraph_of_closure_eq_top {G : Type*} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) : (cayleyGraph S).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun w ↦ ?_⟩
  have hw : w ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top w
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases eq_or_ne x 1 with rfl | hx1
    · exact SimpleGraph.Reachable.rfl
    · exact ((cayleyGraph_adj S 1 x).mpr ⟨hx1.symm, Or.inl (by simpa using hx)⟩).reachable
  | one => exact SimpleGraph.Reachable.rfl
  | mul x y _ _ ihx ihy =>
    let φ : cayleyGraph S →g cayleyGraph S :=
      { toFun := (x * ·)
        map_rel' := fun hadj ↦ SimpleGraph.mulCayley_adj_mul_iff_right.mpr hadj }
    have hxy : (cayleyGraph S).Reachable x (x * y) := by
      have hmap := ihy.map φ
      change (cayleyGraph S).Reachable (x * 1) (x * y) at hmap
      rwa [mul_one] at hmap
    exact ihx.trans hxy
  | inv x _ ihx =>
    let φ : cayleyGraph S →g cayleyGraph S :=
      { toFun := (x⁻¹ * ·)
        map_rel' := fun hadj ↦ SimpleGraph.mulCayley_adj_mul_iff_right.mpr hadj }
    have hx1 : (cayleyGraph S).Reachable x⁻¹ 1 := by
      have hmap := ihx.map φ
      change (cayleyGraph S).Reachable (x⁻¹ * 1) (x⁻¹ * x) at hmap
      rwa [mul_one, inv_mul_cancel] at hmap
    exact hx1.symm

/-- Undirected circulant graph on a cyclic group `G` with connection set `S : Set G`. -/
@[expose, nolint unusedArguments]
def circulantGraph {G : Type*} [Group G] [IsCyclic G] (S : Set G) : SimpleGraph G :=
  cayleyGraph S

/-- Definitional expansion of `circulantGraph`. -/
theorem circulantGraph_def {G : Type*} [Group G] [IsCyclic G] (S : Set G) :
    circulantGraph S = cayleyGraph S := rfl

/-- Adjacency characterization for `circulantGraph`. -/
@[simp, grind =]
theorem circulantGraph_adj {G : Type*} [Group G] [IsCyclic G] (S : Set G) (u v : G) :
    (circulantGraph S).Adj u v ↔ u ≠ v ∧ (u⁻¹ * v ∈ S ∨ v⁻¹ * u ∈ S) :=
  cayleyGraph_adj S u v

/-- Explicit graph isomorphism between `circulantGraph (Multiplicative.ofAdd '' S)` on
`Multiplicative G` and Mathlib's additive `SimpleGraph.circulantGraph S` on `G`. -/
@[expose]
def circulantGraphIsoMathlibCirculant {G : Type*} [AddGroup G]
    [IsCyclic (Multiplicative G)] (S : Set G) :
    circulantGraph (Multiplicative.ofAdd '' S) ≃g SimpleGraph.circulantGraph S where
  toEquiv := Multiplicative.toAdd
  map_rel_iff' := by
    intro u v
    have hcomm : ∀ a b : Multiplicative G, a * b = b * a :=
      (IsCyclic.isMulCommutative (α := Multiplicative G)).is_comm.comm
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective v
    simp only [circulantGraph_adj, SimpleGraph.circulantGraph_adj, toAdd_ofAdd,
      Multiplicative.ofAdd.injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    have h1 : (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b =
        Multiplicative.ofAdd (b - a) := by
      rw [hcomm, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
    have h2 : (Multiplicative.ofAdd b)⁻¹ * Multiplicative.ofAdd a =
        Multiplicative.ofAdd (a - b) := by
      rw [hcomm, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg]
    rw [h1, h2, Set.mem_image, Set.mem_image]
    simp only [Multiplicative.ofAdd.injective.eq_iff, exists_eq_right]
    exact or_comm

/-- Forward evaluation of `circulantGraphIsoMathlibCirculant`. -/
@[simp, grind =]
theorem circulantGraphIsoMathlibCirculant_apply {G : Type*} [AddGroup G]
    [IsCyclic (Multiplicative G)] (S : Set G) (u : Multiplicative G) :
    circulantGraphIsoMathlibCirculant S u = Multiplicative.toAdd u := rfl

/-- Inverse evaluation of `circulantGraphIsoMathlibCirculant`. -/
@[simp, grind =]
theorem circulantGraphIsoMathlibCirculant_symm_apply {G : Type*} [AddGroup G]
    [IsCyclic (Multiplicative G)] (S : Set G) (a : G) :
    (circulantGraphIsoMathlibCirculant S).symm a = Multiplicative.ofAdd a := rfl

end CayleyAndCirculantGraphs

/-! ### Cyclic group quotients and classification -/

section CyclicGroups

/-- Every quotient group `G ⧸ N` of a cyclic group `G` by a normal subgroup `N` is cyclic. -/
theorem cyclic_quotient {G : Type*} [Group G] [IsCyclic G] (N : Subgroup G) [N.Normal] :
    IsCyclic (G ⧸ N) :=
  isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Multiplicative group isomorphism from a cyclic group `G` of cardinality `n` to
`Multiplicative (ZMod n)`. -/
noncomputable def cyclicMulEquivZMod {G : Type*} [Group G] [IsCyclic G]
    (n : ℕ) (hn : Nat.card G = n) : G ≃* Multiplicative (ZMod n) := by
  subst hn
  exact (zmodCyclicMulEquiv ‹IsCyclic G›).symm

/-- Every cyclic group `G` is isomorphic to `Multiplicative (ZMod n)` for some `n : ℕ`. -/
theorem exists_mulEquiv_zmod_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    ∃ n : ℕ, Nonempty (G ≃* Multiplicative (ZMod n)) :=
  ⟨Nat.card G, ⟨cyclicMulEquivZMod (Nat.card G) rfl⟩⟩

end CyclicGroups

/-! ### Graph homomorphisms, isomorphisms, and covering maps -/

section GraphCoverings

/-- A graph homomorphism `ψ : Γ₁ →g Γ₂` is a bijective graph homomorphism when its underlying
vertex map is bijective. -/
@[expose]
def IsGraphIso {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) : Prop :=
  Function.Bijective ψ

/-- Definitional expansion of `IsGraphIso`. -/
theorem isGraphIso_def {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) :
    IsGraphIso ψ = Function.Bijective ψ := rfl

/-- Logical characterization of `IsGraphIso`. -/
@[simp, grind =]
theorem isGraphIso_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) :
    IsGraphIso ψ ↔ Function.Bijective ψ := Iff.rfl

/-- A graph homomorphism `ψ : Γ₁ →g Γ₂` is a covering map when its vertex map is surjective. -/
@[expose]
def IsCoveringMap {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) : Prop :=
  Function.Surjective ψ

/-- Definitional expansion of `IsCoveringMap`. -/
theorem isCoveringMap_def {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) :
    IsCoveringMap ψ = Function.Surjective ψ := rfl

/-- Logical characterization of `IsCoveringMap`. -/
@[simp, grind =]
theorem isCoveringMap_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) :
    IsCoveringMap ψ ↔ Function.Surjective ψ := Iff.rfl

/-- A graph homomorphism `ψ : Γ₁ →g Γ₂` is an `n`-fold covering map if it is a covering map
whose fibers are all finite of cardinality `n`. -/
@[expose]
def IsNFoldCoveringMap {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (n : ℕ) (ψ : Γ₁ →g Γ₂) : Prop :=
  IsCoveringMap ψ ∧
    ∀ y : V₂, Finite {x : V₁ // ψ x = y} ∧ Nat.card {x : V₁ // ψ x = y} = n

/-- Definitional expansion of `IsNFoldCoveringMap`. -/
theorem isNFoldCoveringMap_def {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (n : ℕ) (ψ : Γ₁ →g Γ₂) :
    IsNFoldCoveringMap n ψ =
      (IsCoveringMap ψ ∧
        ∀ y : V₂, Finite {x : V₁ // ψ x = y} ∧ Nat.card {x : V₁ // ψ x = y} = n) := rfl

/-- Logical characterization of `IsNFoldCoveringMap`. -/
@[simp, grind =]
theorem isNFoldCoveringMap_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (n : ℕ) (ψ : Γ₁ →g Γ₂) :
    IsNFoldCoveringMap n ψ ↔
      IsCoveringMap ψ ∧
        ∀ y : V₂, Finite {x : V₁ // ψ x = y} ∧ Nat.card {x : V₁ // ψ x = y} = n := Iff.rfl

/-- Finite-vertex fiber-cardinality characterization of `IsNFoldCoveringMap`. -/
theorem isNFoldCoveringMap_iff_finset_card {V₁ V₂ : Type*}
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂} [Fintype V₁] [DecidableEq V₂]
    (n : ℕ) (ψ : Γ₁ →g Γ₂) :
    IsNFoldCoveringMap n ψ ↔
      IsCoveringMap ψ ∧ ∀ y : V₂, (Finset.univ.filter fun x : V₁ ↦ ψ x = y).card = n := by
  simp only [isNFoldCoveringMap_iff, Subtype.finite, true_and, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- An `n`-fold covering map onto a nonempty graph must satisfy `0 < n` (in particular, it cannot
be `0`-fold). -/
theorem isNFoldCoveringMap_pos {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    [Nonempty V₂] {n : ℕ} {ψ : Γ₁ →g Γ₂} (hψ : IsNFoldCoveringMap n ψ) :
    0 < n := by
  obtain ⟨y⟩ := ‹Nonempty V₂›
  obtain ⟨hsurj, hfib⟩ := hψ
  obtain ⟨x, hx⟩ := hsurj y
  obtain ⟨hfin, hcard⟩ := hfib y
  have : Finite {x : V₁ // ψ x = y} := hfin
  have : Nonempty {x : V₁ // ψ x = y} := ⟨⟨x, hx⟩⟩
  exact hcard ▸ Nat.card_pos

/-- Induced map on neighbor sets `Γ₁.neighborSet v → Γ₂.neighborSet (ψ v)` for a graph
homomorphism `ψ : Γ₁ →g Γ₂`. -/
@[expose]
def neighborMap {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) (v : V₁) : Γ₁.neighborSet v → Γ₂.neighborSet (ψ v) :=
  fun u ↦ ⟨ψ u.1, ψ.map_rel u.2⟩

/-- Underlying vertex evaluation of `neighborMap`. -/
@[simp, grind =]
theorem neighborMap_coe {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) (v : V₁) (u : Γ₁.neighborSet v) :
    (neighborMap ψ v u : V₂) = ψ u := rfl

/-- A graph homomorphism `ψ : Γ₁ →g Γ₂` is an Angluin–Gardiner graph covering if it is a
covering map inducing a bijection on the neighbor set of every vertex `v : V₁`. -/
@[expose]
def IsGraphCovering {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) : Prop :=
  IsCoveringMap ψ ∧ ∀ v : V₁, Function.Bijective (neighborMap ψ v)

/-- Definitional expansion of `IsGraphCovering`. -/
theorem isGraphCovering_def {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) :
    IsGraphCovering ψ =
      (IsCoveringMap ψ ∧ ∀ v : V₁, Function.Bijective (neighborMap ψ v)) := rfl

/-- Logical characterization of `IsGraphCovering`. -/
@[simp, grind =]
theorem isGraphCovering_iff {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) :
    IsGraphCovering ψ ↔
      IsCoveringMap ψ ∧ ∀ v : V₁, Function.Bijective (neighborMap ψ v) := Iff.rfl

/-- Any bijective Angluin–Gardiner graph covering `ψ : Γ₁ →g Γ₂` promotes to a genuine graph
isomorphism `Γ₁ ≃g Γ₂`. -/
@[expose]
noncomputable def graphIsoOfBijectiveCovering {V₁ V₂ : Type*}
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) (hbij : Function.Bijective ψ) (hcov : IsGraphCovering ψ) :
    Γ₁ ≃g Γ₂ where
  toEquiv := Equiv.ofBijective ψ hbij
  map_rel_iff' := by
    intro a b
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ ψ.map_rel hadj⟩
    obtain ⟨u, hu⟩ := (hcov.2 a).surjective ⟨ψ b, hadj⟩
    have hub : u.1 = b := hbij.injective (Subtype.ext_iff.mp hu)
    exact hub ▸ u.2

/-- Pointwise evaluation of `graphIsoOfBijectiveCovering`. -/
@[simp, grind =]
theorem graphIsoOfBijectiveCovering_apply {V₁ V₂ : Type*}
    {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (ψ : Γ₁ →g Γ₂) (hbij : Function.Bijective ψ) (hcov : IsGraphCovering ψ) (v : V₁) :
    graphIsoOfBijectiveCovering ψ hbij hcov v = ψ v := rfl

end GraphCoverings

/-! ### Uniform continuity and prodiscrete configuration spaces -/

section ProdiscreteTopology

/-- Every uniformly continuous map between uniform spaces is continuous. -/
theorem continuous_of_uniformContinuous {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {f : X → Y} (hf : UniformContinuous f) : Continuous f :=
  hf.continuous

/-- For each `g : G`, the left shift `Dynamics.shiftAction g` is continuous on `G → A`. -/
@[fun_prop]
theorem continuous_leftShift_apply {G A : Type*} [Group G] [TopologicalSpace A] (g : G) :
    Continuous (Dynamics.shiftAction (A := A) g) :=
  Dynamics.continuous_shiftAction_apply g

/-- When `G` has the discrete topology, the left shift action `G × (G → A) → (G → A)` is jointly
continuous. -/
theorem continuous_leftShift {G A : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace A] :
    Continuous (fun p : G × (G → A) ↦ Dynamics.shiftAction p.1 p.2) :=
  Dynamics.continuous_shiftAction

/-- For a discrete alphabet `A`, the configuration space `G → A` is Hausdorff. -/
theorem t2Space_config {G A : Type*} [TopologicalSpace A] [DiscreteTopology A] :
    T2Space (G → A) :=
  inferInstance

/-- For a discrete alphabet `A`, the configuration space `G → A` is totally disconnected. -/
theorem totallyDisconnectedSpace_config {G A : Type*} [TopologicalSpace A] [DiscreteTopology A] :
    TotallyDisconnectedSpace (G → A) :=
  inferInstance

/-- For a finite alphabet `A`, the configuration space `G → A` is compact. -/
theorem compactSpace_config {G A : Type*} [TopologicalSpace A] [Finite A] :
    CompactSpace (G → A) :=
  inferInstance

end ProdiscreteTopology

end Papers.arxiv_2502_19372
