module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.FinCases

/-!
# Weighted Graphs, Flag Simplicial Complexes, and Line-Complexes

Formalizes the combinatorial definitions of Section 3 (`sec:prelim-comb`) and the clique extension
bijection (`lem:bijection-Fk`) of Ennaceur and Jadlaoui (`arXiv:2510.15546`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `WeightedGraph`, `WeightedGraph.toSimpleGraph`, `WeightedGraph.IsLocallyFinite`,
  `WeightedGraph.normalizedDegree`, `WeightedGraph.unit`.
* `OrderedClique`, `OrientedSimplex`, `UnorientedSimplex`, `orderedCliqueFiberEquiv`,
  `commonNeighbors`, `OrderedClique.insertAt`, `cliqueExtensionEquiv`.
* `WeightedFlagComplex`, `WeightedFlagComplex.weightOnClique`,
  `WeightedFlagComplex.weightOnUnoriented`, `WeightedFlagComplex.faceDegree`,
  `WeightedFlagComplex.HasFiniteUpDegrees`, `WeightedFlagComplex.unit`.
* `lineComplex`, `lineComplex_adj_iff_exists_unique_common_face`, `lineComplexOneIsoLineGraph`.

## Source correspondence

* `def:weighted-graph` — `WeightedGraph`, `WeightedGraph.toSimpleGraph`,
  `WeightedGraph.IsLocallyFinite`, `WeightedGraph.normalizedDegree`.
* `def:Fk-clique` — `OrderedClique`, `OrientedSimplex`, `UnorientedSimplex`,
  `orderedCliqueFiberEquiv`.
* `def:weights`, `def:simplicial-complex`, `eq:pointwise-updeg` — `WeightedFlagComplex`,
  `WeightedFlagComplex.faceDegree`, `WeightedFlagComplex.HasFiniteUpDegrees`.
* `def:line-complex` — `lineComplex`, `lineComplex_adj_iff_exists_unique_common_face`,
  `lineComplexOneIsoLineGraph`.
* `lem:bijection-Fk` — `cliqueExtensionEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

/-! ### 1. Weighted graphs -/

section WeightedGraph

variable {V : Type*}

/-- Non-oriented weighted graph on `V` with positive vertex weight `m₀` and symmetric non-negative
loopless edge weight `m₁` (`def:weighted-graph`). -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- Positive vertex weight `m₀ : V → (0, ∞)`. -/
  m₀ : V → ℝ
  /-- Symmetric non-negative edge weight `m₁ : V × V → [0, ∞)`. -/
  m₁ : V → V → ℝ
  /-- Strict positivity of vertex weights. -/
  m₀_pos : ∀ x, 0 < m₀ x
  /-- Non-negativity of edge weights. -/
  m₁_nonneg : ∀ x y, 0 ≤ m₁ x y
  /-- Symmetry of edge weights. -/
  m₁_symm : ∀ x y, m₁ x y = m₁ y x
  /-- Absence of self-loops (`m₁(x, x) = 0`). -/
  m₁_diag : ∀ x, m₁ x x = 0

namespace WeightedGraph

attribute [simp] m₁_diag

theorem m₀_nonneg (G : WeightedGraph V) (x : V) : 0 ≤ G.m₀ x := (G.m₀_pos x).le
theorem m₀_ne_zero (G : WeightedGraph V) (x : V) : G.m₀ x ≠ 0 := (G.m₀_pos x).ne'

/-- Underlying undirected simple graph of `G`, with `x ~ y` iff `0 < m₁ x y`. -/
def toSimpleGraph (G : WeightedGraph V) : SimpleGraph V where
  Adj x y := 0 < G.m₁ x y
  symm := ⟨fun x y h ↦ by rwa [G.m₁_symm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

@[simp] theorem toSimpleGraph_adj {G : WeightedGraph V} {x y : V} :
    G.toSimpleGraph.Adj x y ↔ 0 < G.m₁ x y := Iff.rfl

theorem m₁_eq_zero_iff_not_adj {G : WeightedGraph V} {x y : V} :
    G.m₁ x y = 0 ↔ ¬ G.toSimpleGraph.Adj x y :=
  ⟨fun h hpos ↦ (toSimpleGraph_adj.mp hpos).ne' h,
   fun h ↦ le_antisymm (le_of_not_gt h) (G.m₁_nonneg x y)⟩

/-- A weighted graph is locally finite if every vertex has finitely many neighbors. -/
def IsLocallyFinite (G : WeightedGraph V) : Prop := ∀ x, (G.toSimpleGraph.neighborSet x).Finite
theorem isLocallyFinite_def (G : WeightedGraph V) :
    G.IsLocallyFinite ↔ ∀ x, (G.toSimpleGraph.neighborSet x).Finite := Iff.rfl

/-- Normalized degree `d_V(x) = m₀(x)⁻¹ * ∑' y, m₁(x, y)` of a vertex `x`. -/
noncomputable def normalizedDegree (G : WeightedGraph V) (x : V) : ℝ :=
  (G.m₀ x)⁻¹ * ∑' y : V, G.m₁ x y
theorem normalizedDegree_def (G : WeightedGraph V) (x : V) :
    G.normalizedDegree x = (G.m₀ x)⁻¹ * ∑' y : V, G.m₁ x y := rfl
theorem normalizedDegree_nonneg (G : WeightedGraph V) (x : V) : 0 ≤ G.normalizedDegree x :=
  mul_nonneg (inv_nonneg.mpr (G.m₀_nonneg x)) (tsum_nonneg (G.m₁_nonneg x))

/-- Unweighted (`{0, 1}`-valued) weighted graph canonically attached to a `SimpleGraph V`. -/
noncomputable def unit (G : SimpleGraph V) : WeightedGraph V where
  m₀ _ := 1
  m₁ x y := by classical exact if G.Adj x y then 1 else 0
  m₀_pos _ := zero_lt_one
  m₁_nonneg _ _ := by split_ifs <;> norm_num
  m₁_symm x y := by
    by_cases h : G.Adj x y
    · have h' := h.symm; simp [h, h']
    · have h' : ¬ G.Adj y x := fun hyx ↦ h hyx.symm; simp [h, h']
  m₁_diag _ := by simp

@[simp] theorem unit_m₀ (G : SimpleGraph V) (x : V) : (WeightedGraph.unit G).m₀ x = 1 := rfl
theorem unit_m₁_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    (WeightedGraph.unit G).m₁ x y = 1 := by
  classical change (if G.Adj x y then (1 : ℝ) else 0) = 1; simp [h]
theorem unit_m₁_of_not_adj {G : SimpleGraph V} {x y : V} (h : ¬ G.Adj x y) :
    (WeightedGraph.unit G).m₁ x y = 0 := by
  classical change (if G.Adj x y then (1 : ℝ) else 0) = 0; simp [h]

@[simp] theorem unit_toSimpleGraph (G : SimpleGraph V) :
    (WeightedGraph.unit G).toSimpleGraph = G := by
  ext x y; rw [toSimpleGraph_adj]
  by_cases h : G.Adj x y <;> [simp [unit_m₁_of_adj h, h]; simp [unit_m₁_of_not_adj h, h]]

end WeightedGraph
end WeightedGraph

/-! ### 2. Ordered cliques, oriented simplices, and unoriented simplices -/

section CliquesAndSimplices

variable {V : Type*}

/-- Ordered `k`-clique (`\mathcal{F}_k`) in `G`: a `(k + 1)`-tuple of pairwise adjacent vertices
(`def:Fk-clique`). -/
def OrderedClique (G : SimpleGraph V) (k : ℕ) : Type _ :=
  { x : Fin (k + 1) → V // ∀ i j, i ≠ j → G.Adj (x i) (x j) }

/-- Unoriented `k`-simplices of `G`: finite subsets of cardinality `k + 1` forming a clique. -/
def UnorientedSimplex (G : SimpleGraph V) (k : ℕ) : Type _ :=
  { s : Finset V // s.card = k + 1 ∧ G.IsClique (s : Set V) }

namespace OrderedClique

variable {G : SimpleGraph V} {k : ℕ}

@[ext] theorem ext {x y : OrderedClique G k} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)
theorem adj (x : OrderedClique G k) {i j : Fin (k + 1)} (hij : i ≠ j) : G.Adj (x.1 i) (x.1 j) :=
  x.2 i j hij

/-- Every ordered clique is injective because `G` is loopless. -/
theorem injective (x : OrderedClique G k) : Function.Injective x.1 := by
  intro i j hij; by_contra hne
  have hadj := x.adj hne; rw [hij] at hadj; exact G.loopless.irrefl _ hadj

@[simp] theorem apply_eq_iff (x : OrderedClique G k) {i j : Fin (k + 1)} : x.1 i = x.1 j ↔ i = j :=
  x.injective.eq_iff

/-- Action of `π : Equiv.Perm (Fin (k + 1))` on `OrderedClique G k` by precomposition. -/
def permute (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))) : OrderedClique G k :=
  ⟨x.1 ∘ π, fun i j hij ↦ x.2 (π i) (π j) (π.injective.ne hij)⟩

theorem permute_val (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))) :
    (x.permute π).1 = x.1 ∘ π := rfl
@[simp] theorem permute_apply (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1)))
    (i : Fin (k + 1)) : (x.permute π).1 i = x.1 (π i) := rfl
@[simp] theorem permute_one (x : OrderedClique G k) : x.permute 1 = x := by ext i; simp
theorem permute_mul (x : OrderedClique G k) (π σ : Equiv.Perm (Fin (k + 1))) :
    x.permute (π * σ) = (x.permute π).permute σ := by ext i; simp
@[simp] theorem permute_permute (x : OrderedClique G k) (π σ : Equiv.Perm (Fin (k + 1))) :
    (x.permute π).permute σ = x.permute (π * σ) := (x.permute_mul π σ).symm
theorem permute_symm (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))) :
    (x.permute π).permute π.symm = x := by
  rw [permute_permute]; change x.permute (π * π⁻¹) = x; simp
theorem permute_injective (x : OrderedClique G k) : Function.Injective x.permute :=
  fun _ _ h ↦ Equiv.ext fun i ↦ x.injective (congr_fun (congr_arg Subtype.val h) i)
@[simp] theorem permute_eq_iff (x : OrderedClique G k) {π₁ π₂ : Equiv.Perm (Fin (k + 1))} :
    x.permute π₁ = x.permute π₂ ↔ π₁ = π₂ := x.permute_injective.eq_iff

/-- Underlying unoriented `k`-simplex of an ordered `k`-clique. -/
noncomputable def toUnoriented (x : OrderedClique G k) : UnorientedSimplex G k := by
  classical
  refine ⟨Finset.univ.image x.1, ?_, fun u hu v hv huv ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ x.injective, Finset.card_fin]
  · rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    exact x.adj fun hij ↦ huv (congr_arg x.1 hij)

@[simp] theorem mem_toUnoriented_iff (x : OrderedClique G k) {v : V} :
    v ∈ x.toUnoriented.1 ↔ ∃ i, x.1 i = v := by classical simp [toUnoriented]
theorem apply_mem_toUnoriented (x : OrderedClique G k) (i : Fin (k + 1)) :
    x.1 i ∈ x.toUnoriented.1 := x.mem_toUnoriented_iff.mpr ⟨i, rfl⟩
@[simp] theorem toUnoriented_permute (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))) :
    (x.permute π).toUnoriented = x.toUnoriented := by
  apply Subtype.ext; ext v; simp only [mem_toUnoriented_iff, permute_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩

/-- Every unoriented `k`-simplex admits an ordered representative. -/
theorem toUnoriented_surjective (G : SimpleGraph V) (k : ℕ) :
    Function.Surjective (OrderedClique.toUnoriented (G := G) (k := k)) := by
  intro s
  let e : Fin (k + 1) ≃ s.1 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, s.2.1])
  let x : OrderedClique G k := ⟨fun i ↦ (e i).1, fun i j hij ↦
    s.2.2 (e i).2 (e j).2 fun hval ↦ hij (e.injective (Subtype.ext hval))⟩
  refine ⟨x, Subtype.ext ?_⟩; ext v; rw [x.mem_toUnoriented_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp [x]⟩⟩

/-- Canonical bijection between `Fin (k + 1)` and the vertices of `x.toUnoriented`. -/
noncomputable def equivFinset (x : OrderedClique G k) : Fin (k + 1) ≃ x.toUnoriented.1 :=
  Equiv.ofBijective (fun i ↦ ⟨x.1 i, x.apply_mem_toUnoriented i⟩)
    ⟨fun _ _ h ↦ x.injective (Subtype.mk.inj h), fun ⟨_, hv⟩ ↦ by
      rcases x.mem_toUnoriented_iff.mp hv with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩

end OrderedClique

/-- Even-permutation equivalence relation on `OrderedClique G k` (`def:Fk-clique`). -/
def evenPermRel (G : SimpleGraph V) (k : ℕ) (x y : OrderedClique G k) : Prop :=
  ∃ π : Equiv.Perm (Fin (k + 1)), Equiv.Perm.sign π = 1 ∧ y = x.permute π

/-- Setoid on `OrderedClique G k` for `evenPermRel`. -/
def evenPermSetoid (G : SimpleGraph V) (k : ℕ) : Setoid (OrderedClique G k) where
  r := evenPermRel G k
  iseqv := ⟨fun x ↦ ⟨1, by simp, by simp⟩,
    fun {x _} ⟨π, hπ, hy⟩ ↦ ⟨π⁻¹, by simp [hπ], by subst hy; exact (x.permute_symm π).symm⟩,
    fun {_ _ _} ⟨π₁, h₁, hy⟩ ⟨π₂, h₂, hz⟩ ↦ ⟨π₁ * π₂, by simp [h₁, h₂], by subst hy hz; simp⟩⟩

/-- Oriented `k`-simplices `T_k = \mathcal{F}_k / \approx` of `G` (`def:Fk-clique`). -/
def OrientedSimplex (G : SimpleGraph V) (k : ℕ) : Type _ := Quotient (evenPermSetoid G k)

section SimplexMaps

variable {G : SimpleGraph V} {k : ℕ}

/-- Oriented simplex class `[x_0, ..., x_k]` of an ordered `k`-clique `x`. -/
def OrderedClique.toOriented (x : OrderedClique G k) : OrientedSimplex G k :=
  Quotient.mk (evenPermSetoid G k) x

/-- Underlying unoriented `k`-simplex `|σ|` of an oriented `k`-simplex `σ`. -/
noncomputable def OrientedSimplex.toUnoriented (σ : OrientedSimplex G k) :
    UnorientedSimplex G k :=
  Quotient.lift OrderedClique.toUnoriented
    (fun x _ h ↦ by rcases h with ⟨π, _, hy⟩; subst hy; exact (x.toUnoriented_permute π).symm) σ

@[simp] theorem OrientedSimplex.toUnoriented_toOriented (x : OrderedClique G k) :
    x.toOriented.toUnoriented = x.toUnoriented := rfl

/-- Fiber equivalence showing that every unoriented `k`-simplex has `(k + 1)!` ordered
representatives, indexed by `Equiv.Perm (Fin (k + 1))`. -/
noncomputable def orderedCliqueFiberEquiv (x : OrderedClique G k) :
    Equiv.Perm (Fin (k + 1)) ≃ { y : OrderedClique G k // y.toUnoriented = x.toUnoriented } where
  toFun π := ⟨x.permute π, x.toUnoriented_permute π⟩
  invFun := fun ⟨y, hy⟩ ↦
    (y.equivFinset.trans ⟨fun v ↦ ⟨v.1, (congr_arg Subtype.val hy) ▸ v.2⟩,
      fun v ↦ ⟨v.1, (congr_arg Subtype.val hy).symm ▸ v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
      x.equivFinset.symm
  left_inv π := Equiv.ext fun i ↦ x.injective <| by
    dsimp only [Equiv.trans_apply]
    change (x.equivFinset (x.equivFinset.symm _)).1 = x.1 (π i); rw [Equiv.apply_symm_apply]; rfl
  right_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| OrderedClique.ext fun i ↦ by
    dsimp only [Equiv.trans_apply]
    change (x.equivFinset (x.equivFinset.symm _)).1 = y.1 i; rw [Equiv.apply_symm_apply]; rfl

@[simp] theorem orderedCliqueFiberEquiv_apply_coe (x : OrderedClique G k)
    (π : Equiv.Perm (Fin (k + 1))) : (orderedCliqueFiberEquiv x π).1 = x.permute π := rfl

theorem OrderedClique.toUnoriented_eq_iff_exists_perm {x y : OrderedClique G k} :
    y.toUnoriented = x.toUnoriented ↔ ∃ π : Equiv.Perm (Fin (k + 1)), y = x.permute π :=
  ⟨fun h ↦ ⟨(orderedCliqueFiberEquiv x).symm ⟨y, h⟩,
    (congr_arg Subtype.val ((orderedCliqueFiberEquiv x).apply_symm_apply ⟨y, h⟩)).symm⟩,
   fun ⟨π, hπ⟩ ↦ by subst hπ; exact x.toUnoriented_permute π⟩

/-- The `i`-th face `[x_0, ..., \widehat{x_i}, ..., x_{k+1}]` of an ordered `(k + 1)`-clique. -/
def OrderedClique.face (x : OrderedClique G (k + 1)) (i : Fin (k + 2)) : OrderedClique G k :=
  ⟨x.1 ∘ i.succAbove, fun a b hab ↦
    x.2 (i.succAbove a) (i.succAbove b) (Fin.succAbove_right_injective.ne hab)⟩

@[simp] theorem OrderedClique.face_apply (x : OrderedClique G (k + 1)) (i : Fin (k + 2))
    (a : Fin (k + 1)) : (x.face i).1 a = x.1 (i.succAbove a) := rfl

end SimplexMaps

/-- Common neighbor set `F_x = ⋂_j N_G(x_j)` of an ordered `k`-clique (`def:weights`). -/
def commonNeighbors (G : SimpleGraph V) {k : ℕ} (x : OrderedClique G k) : Set V :=
  { z : V | ∀ j : Fin (k + 1), G.Adj (x.1 j) z }
@[simp] theorem mem_commonNeighbors_iff {G : SimpleGraph V} {k : ℕ} {x : OrderedClique G k}
    {z : V} : z ∈ commonNeighbors G x ↔ ∀ j : Fin (k + 1), G.Adj (x.1 j) z := Iff.rfl
theorem commonNeighbors_eq_iInter (G : SimpleGraph V) {k : ℕ} (x : OrderedClique G k) :
    commonNeighbors G x = ⋂ j : Fin (k + 1), G.neighborSet (x.1 j) := by
  ext z; simp [SimpleGraph.mem_neighborSet]
@[simp] theorem commonNeighbors_permute (G : SimpleGraph V) {k : ℕ}
    (x : OrderedClique G k) (π : Equiv.Perm (Fin (k + 1))) :
    commonNeighbors G (x.permute π) = commonNeighbors G x := by
  ext z; simp only [mem_commonNeighbors_iff, OrderedClique.permute_apply]
  exact ⟨fun h j ↦ by simpa using h (π.symm j), fun h j ↦ h (π j)⟩

section InsertAt

variable {G : SimpleGraph V} {k : ℕ}

/-- Insert a common neighbor `z ∈ commonNeighbors G x` at position `j` of an ordered `k`-clique
(`lem:bijection-Fk`). -/
def OrderedClique.insertAt (x : OrderedClique G k) (j : Fin (k + 2)) (z : V)
    (hz : z ∈ commonNeighbors G x) : OrderedClique G (k + 1) :=
  ⟨j.insertNth (α := fun _ ↦ V) z x.1, by
    intro p q
    refine j.succAboveCases ?_ (fun a ↦ ?_) p <;> refine j.succAboveCases ?_ (fun b ↦ ?_) q
    · exact fun hne ↦ (hne rfl).elim
    · intro _; simpa using (hz b).symm
    · intro _; simpa using hz a
    · intro hne; simpa using x.adj fun hab ↦ hne (congr_arg j.succAbove hab)⟩

@[simp] theorem OrderedClique.insertAt_apply_same (x : OrderedClique G k) (j : Fin (k + 2))
    (z : V) (hz : z ∈ commonNeighbors G x) :
    (x.insertAt j z hz).1 j = z := Fin.insertNth_apply_same (α := fun _ ↦ V) j z x.1
@[simp] theorem OrderedClique.insertAt_apply_succAbove (x : OrderedClique G k) (j : Fin (k + 2))
    (z : V) (hz : z ∈ commonNeighbors G x) (a : Fin (k + 1)) :
    (x.insertAt j z hz).1 (j.succAbove a) = x.1 a :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ V) j z x.1 a
@[simp] theorem OrderedClique.face_insertAt_self (x : OrderedClique G k) (j : Fin (k + 2))
    (z : V) (hz : z ∈ commonNeighbors G x) : (x.insertAt j z hz).face j = x := by ext a; simp
theorem OrderedClique.apply_mem_commonNeighbors_face (y : OrderedClique G (k + 1))
    (j : Fin (k + 2)) : y.1 j ∈ commonNeighbors G (y.face j) :=
  fun a ↦ y.adj (Fin.succAbove_ne j a)
@[simp] theorem OrderedClique.insertAt_face_self (y : OrderedClique G (k + 1)) (j : Fin (k + 2)) :
    (y.face j).insertAt j (y.1 j) (y.apply_mem_commonNeighbors_face j) = y := by
  ext p; refine j.succAboveCases ?_ ?_ p <;> simp

theorem OrderedClique.insertAt_eq_insertAt_zero_permute_cycleRange (x : OrderedClique G k)
    (j : Fin (k + 2)) (z : V) (hz : z ∈ commonNeighbors G x) :
    x.insertAt j z hz = (x.insertAt 0 z hz).permute j.cycleRange := by
  ext p; refine j.succAboveCases (by simp) (fun a ↦ ?_) p
  rw [OrderedClique.insertAt_apply_succAbove, OrderedClique.permute_apply,
    Fin.cycleRange_succAbove, ← Fin.succAbove_zero]
  exact (x.insertAt_apply_succAbove 0 z hz a).symm

/-- Inserting `z` at position `j` differs from inserting `z` at position `0` by a permutation of
sign `(-1) ^ j`. -/
theorem OrderedClique.insertAt_eq_permute_insertAt_zero (x : OrderedClique G k) (j : Fin (k + 2))
    (z : V) (hz : z ∈ commonNeighbors G x) :
    ∃ π : Equiv.Perm (Fin (k + 2)),
      Equiv.Perm.sign π = (-1 : ℤˣ) ^ (j : ℕ) ∧
        x.insertAt j z hz = (x.insertAt 0 z hz).permute π :=
  ⟨j.cycleRange, Fin.sign_cycleRange j, x.insertAt_eq_insertAt_zero_permute_cycleRange j z hz⟩

end InsertAt

/-- Bijection between `(x, z)` with `x ∈ \mathcal{F}_k`, `z ∈ F_x` and `\mathcal{F}_{k+1}` via
insertion at position `j` (`lem:bijection-Fk`). -/
def cliqueExtensionEquiv (G : SimpleGraph V) (k : ℕ) (j : Fin (k + 2)) :
    (Σ x : OrderedClique G k, { z : V // z ∈ commonNeighbors G x }) ≃
      OrderedClique G (k + 1) where
  toFun p := p.1.insertAt j p.2.1 p.2.2
  invFun y := ⟨y.face j, ⟨y.1 j, y.apply_mem_commonNeighbors_face j⟩⟩
  left_inv := fun ⟨x, z, hz⟩ ↦ by
    have hmk : ∀ (u : OrderedClique G k) (w : V) (hw : w ∈ commonNeighbors G u),
        u = x → w = z →
          (⟨u, ⟨w, hw⟩⟩ : Σ u, { w // w ∈ commonNeighbors G u }) = ⟨x, ⟨z, hz⟩⟩ := by
      rintro _ _ _ rfl rfl; rfl
    exact hmk _ _ _ (x.face_insertAt_self j z hz) (x.insertAt_apply_same j z hz)
  right_inv y := y.insertAt_face_self j

@[simp] theorem cliqueExtensionEquiv_apply {G : SimpleGraph V} {k : ℕ} (j : Fin (k + 2))
    (p : Σ x : OrderedClique G k, { z : V // z ∈ commonNeighbors G x }) :
    cliqueExtensionEquiv G k j p = p.1.insertAt j p.2.1 p.2.2 := rfl
@[simp] theorem cliqueExtensionEquiv_symm_fst {G : SimpleGraph V} {k : ℕ} (j : Fin (k + 2))
    (y : OrderedClique G (k + 1)) : ((cliqueExtensionEquiv G k j).symm y).1 = y.face j := rfl
@[simp] theorem cliqueExtensionEquiv_symm_snd_coe {G : SimpleGraph V} {k : ℕ} (j : Fin (k + 2))
    (y : OrderedClique G (k + 1)) : ((cliqueExtensionEquiv G k j).symm y).2.1 = y.1 j := rfl

end CliquesAndSimplices

/-! ### 3. Weighted oriented `n`-simplicial (flag) complexes -/

section WeightedFlagComplex

variable {V : Type*} {n : ℕ}

/-- Weighted oriented `n`-simplicial (flag) complex `\mathcal{S}_n = (V, (m_k)_{0 ≤ k ≤ n})`
associated with `graph` (`def:weights`, `def:simplicial-complex`). -/
@[ext]
structure WeightedFlagComplex (V : Type*) (n : ℕ) where
  /-- Underlying `1`-skeleton weighted graph `(V, m₀, m₁)`. -/
  graph : WeightedGraph V
  /-- Dimension bound `1 ≤ n`. -/
  hn : 1 ≤ n
  /-- Symmetric non-negative tuple weights `m_k : V^{k+1} → [0, ∞)`. -/
  weight : (k : ℕ) → (Fin (k + 1) → V) → ℝ
  /-- Compatibility of `m₀` with vertex weights. -/
  weight_zero : ∀ x : Fin 1 → V, weight 0 x = graph.m₀ (x 0)
  /-- Compatibility of `m₁` with edge weights. -/
  weight_one : ∀ x : Fin 2 → V, weight 1 x = graph.m₁ (x 0) (x 1)
  /-- Non-negativity of all tuple weights. -/
  weight_nonneg : ∀ (k : ℕ) (x : Fin (k + 1) → V), 0 ≤ weight k x
  /-- Full permutation symmetry of `m_k`. -/
  weight_symm :
    ∀ (k : ℕ) (x : Fin (k + 1) → V) (π : Equiv.Perm (Fin (k + 1))), weight k (x ∘ π) = weight k x
  /-- Flag positivity condition: for `k ≤ n`, `m_k(x) > 0` iff `x` is an ordered `k`-clique. -/
  weight_pos_iff :
    ∀ {k : ℕ}, k ≤ n → ∀ x : Fin (k + 1) → V,
      0 < weight k x ↔ ∀ i j, i ≠ j → graph.toSimpleGraph.Adj (x i) (x j)

namespace WeightedFlagComplex

section Methods

variable (S : WeightedFlagComplex V n) {k : ℕ}

/-- Weight `m_k(x)` restricted to an ordered `k`-clique `x`. -/
def weightOnClique (x : OrderedClique S.graph.toSimpleGraph k) : ℝ := S.weight k x.1
theorem weightOnClique_def (x : OrderedClique S.graph.toSimpleGraph k) :
    S.weightOnClique x = S.weight k x.1 := rfl
theorem weightOnClique_nonneg (x : OrderedClique S.graph.toSimpleGraph k) :
    0 ≤ S.weightOnClique x := S.weight_nonneg k x.1
theorem weightOnClique_pos (hk : k ≤ n) (x : OrderedClique S.graph.toSimpleGraph k) :
    0 < S.weightOnClique x := (S.weight_pos_iff hk x.1).mpr x.2
theorem weightOnClique_ne_zero (hk : k ≤ n) (x : OrderedClique S.graph.toSimpleGraph k) :
    S.weightOnClique x ≠ 0 := (S.weightOnClique_pos hk x).ne'
@[simp] theorem weightOnClique_permute (x : OrderedClique S.graph.toSimpleGraph k)
    (π : Equiv.Perm (Fin (k + 1))) :
    S.weightOnClique (x.permute π) = S.weightOnClique x := S.weight_symm k x.1 π
theorem weightOnClique_insertAt_eq (x : OrderedClique S.graph.toSimpleGraph k) (j : Fin (k + 2))
    (z : V) (hz : z ∈ commonNeighbors S.graph.toSimpleGraph x) :
    S.weightOnClique (x.insertAt j z hz) = S.weightOnClique (x.insertAt 0 z hz) := by
  rw [x.insertAt_eq_insertAt_zero_permute_cycleRange, S.weightOnClique_permute]

/-- Weight `m_k(|σ|)` descended to unoriented `k`-simplices (`def:weights`). -/
noncomputable def weightOnUnoriented (s : UnorientedSimplex S.graph.toSimpleGraph k) : ℝ :=
  S.weightOnClique (OrderedClique.toUnoriented_surjective S.graph.toSimpleGraph k s).choose

@[simp] theorem weightOnUnoriented_toUnoriented_eq (x : OrderedClique S.graph.toSimpleGraph k) :
    S.weightOnUnoriented x.toUnoriented = S.weightOnClique x := by
  let G := S.graph.toSimpleGraph
  have hx := (OrderedClique.toUnoriented_surjective G k x.toUnoriented).choose_spec
  rcases OrderedClique.toUnoriented_eq_iff_exists_perm.mp hx with ⟨π, hπ⟩
  change S.weightOnClique (OrderedClique.toUnoriented_surjective G k x.toUnoriented).choose = _
  rw [hπ, S.weightOnClique_permute]

theorem weightOnUnoriented_pos (hk : k ≤ n) (s : UnorientedSimplex S.graph.toSimpleGraph k) :
    0 < S.weightOnUnoriented s := by
  rcases OrderedClique.toUnoriented_surjective S.graph.toSimpleGraph k s with ⟨x, rfl⟩
  simpa using S.weightOnClique_pos hk x

/-- Face degree `d_k(x) = m_k(x)⁻¹ * ∑' z ∈ F_x, m_{k+1}(z, x)` (`def:weights`). -/
noncomputable def faceDegree (x : OrderedClique S.graph.toSimpleGraph k) : ℝ :=
  (S.weightOnClique x)⁻¹ *
    ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
      S.weightOnClique (x.insertAt 0 z.1 z.2)
theorem faceDegree_def (x : OrderedClique S.graph.toSimpleGraph k) :
    S.faceDegree x = (S.weightOnClique x)⁻¹ *
      ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
        S.weightOnClique (x.insertAt 0 z.1 z.2) := rfl

end Methods

/-- Pointwise finiteness of up-degrees (`eq:pointwise-updeg`): for every `k < n` and every
ordered `k`-clique `x`, the coface weight series over `commonNeighbors` is summable. -/
def HasFiniteUpDegrees (S : WeightedFlagComplex V n) : Prop :=
  ∀ ⦃k : ℕ⦄, k < n → ∀ x : OrderedClique S.graph.toSimpleGraph k,
    Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
      S.weightOnClique (x.insertAt 0 z.1 z.2)
theorem hasFiniteUpDegrees_def (S : WeightedFlagComplex V n) :
    S.HasFiniteUpDegrees ↔ ∀ ⦃k : ℕ⦄, k < n → ∀ x : OrderedClique S.graph.toSimpleGraph k,
      Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
        S.weightOnClique (x.insertAt 0 z.1 z.2) := Iff.rfl

/-- Simple (`{0, 1}`-weighted) `n`-simplicial flag complex canonically induced by `G`. -/
noncomputable def unit (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : WeightedFlagComplex V n where
  graph := WeightedGraph.unit G
  hn := hn
  weight k x := by classical exact if k ≤ n ∧ ∀ i j, i ≠ j → G.Adj (x i) (x j) then 1 else 0
  weight_zero x := by
    rw [WeightedGraph.unit_m₀]; split_ifs with h
    · rfl
    · exact (h ⟨Nat.zero_le n, fun i j hij ↦
        (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩).elim
  weight_one x := by
    by_cases h : G.Adj (x 0) (x 1)
    · have hall : 1 ≤ n ∧ ∀ i j : Fin 2, i ≠ j → G.Adj (x i) (x j) := ⟨hn, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          [exact (hij rfl).elim; exact h; exact h.symm; exact (hij rfl).elim]⟩
      rw [WeightedGraph.unit_m₁_of_adj h]; split_ifs with h_if
      · rfl
      · exact (h_if hall).elim
    · have hnot : ¬(1 ≤ n ∧ ∀ i j : Fin 2, i ≠ j → G.Adj (x i) (x j)) :=
        fun h₁ ↦ h (h₁.2 0 1 (by decide))
      rw [WeightedGraph.unit_m₁_of_not_adj h]; split_ifs with h_if
      · exact (hnot h_if).elim
      · rfl
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_symm k x π := by
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (h₂ ⟨h₁.1, fun i j hij ↦ by
        simpa using h₁.2 (π.symm i) (π.symm j) (π.symm.injective.ne hij)⟩).elim
    · exact (h₁ ⟨h₂.1, fun i j hij ↦ h₂.2 (π i) (π j) (π.injective.ne hij)⟩).elim
    · rfl
  weight_pos_iff {k} hk x := by
    rw [WeightedGraph.unit_toSimpleGraph]; split_ifs with h
    · exact ⟨fun _ ↦ h.2, fun _ ↦ zero_lt_one⟩
    · exact ⟨fun hpos ↦ (lt_irrefl (0 : ℝ) hpos).elim, fun hadj ↦ (h ⟨hk, hadj⟩).elim⟩

@[simp] theorem unit_graph (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) :
    (WeightedFlagComplex.unit G n hn).graph = WeightedGraph.unit G := rfl

@[simp] theorem unit_weightOnClique {G : SimpleGraph V} {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (x : OrderedClique (WeightedFlagComplex.unit G n hn).graph.toSimpleGraph k) :
    (WeightedFlagComplex.unit G n hn).weightOnClique x = 1 := by
  have hadj : ∀ i j, i ≠ j → G.Adj (x.1 i) (x.1 j) := fun i j hij ↦ by
    have h : (WeightedGraph.unit G).toSimpleGraph.Adj (x.1 i) (x.1 j) := x.adj hij
    rwa [WeightedGraph.unit_toSimpleGraph] at h
  dsimp only [weightOnClique, unit]; split_ifs with h
  · rfl
  · exact (h ⟨hk, hadj⟩).elim

end WeightedFlagComplex

/-- Local finiteness of the `1`-skeleton implies pointwise finiteness of all up-degrees. -/
theorem WeightedGraph.IsLocallyFinite.hasFiniteUpDegrees {S : WeightedFlagComplex V n}
    (h : S.graph.IsLocallyFinite) : S.HasFiniteUpDegrees := by
  intro k _ x
  have hfin : (commonNeighbors S.graph.toSimpleGraph x).Finite :=
    (h (x.1 0)).subset fun z hz ↦ hz 0
  have : Finite { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } := hfin.to_subtype
  let _ := Fintype.ofFinite { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x }
  exact ⟨_, hasSum_fintype _⟩

end WeightedFlagComplex

/-! ### 4. Line-complex at top degree -/

section LineComplex

variable {V : Type*}

/-- Line-complex of `G` at top degree `n` (`def:line-complex`): vertices are unoriented
`n`-simplices, and two distinct `n`-simplices are adjacent iff they share `n` vertices. -/
def lineComplex (G : SimpleGraph V) (n : ℕ) : SimpleGraph (UnorientedSimplex G n) where
  Adj s₁ s₂ := by classical exact s₁ ≠ s₂ ∧ (s₁.1 ∩ s₂.1).card = n
  symm := ⟨fun s₁ s₂ ↦ by
    classical rintro ⟨hne, hcard⟩; exact ⟨hne.symm, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨by intro s hs; exact hs.1 rfl⟩

theorem lineComplex_adj_iff [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {s₁ s₂ : UnorientedSimplex G n} :
    (lineComplex G n).Adj s₁ s₂ ↔ s₁ ≠ s₂ ∧ (s₁.1 ∩ s₂.1).card = n :=
  Subsingleton.elim (Classical.decEq V) ‹DecidableEq V› ▸ Iff.rfl

/-- Distinct unoriented `n`-simplices share at most `n` vertices (`def:line-complex`). -/
theorem card_inter_le_of_ne [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {s₁ s₂ : UnorientedSimplex G n} (hne : s₁ ≠ s₂) : (s₁.1 ∩ s₂.1).card ≤ n := by
  by_contra hlt; push Not at hlt
  have hs₁ := s₁.2.1; have hs₂ := s₂.2.1
  have heq₁ : s₁.1 ∩ s₂.1 = s₁.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact hne <| Subtype.ext <|
    Finset.eq_of_subset_of_card_le (heq₁ ▸ Finset.inter_subset_right) (by omega)

/-- For `1 ≤ n`, two `n`-simplices are adjacent in `lineComplex G n` iff they are distinct and
share a unique `(n - 1)`-face (`def:line-complex`). -/
theorem lineComplex_adj_iff_exists_unique_common_face {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n)
    {s₁ s₂ : UnorientedSimplex G n} :
    (lineComplex G n).Adj s₁ s₂ ↔
      s₁ ≠ s₂ ∧ ∃! t : UnorientedSimplex G (n - 1), t.1 ⊆ s₁.1 ∧ t.1 ⊆ s₂.1 := by
  classical
  rw [lineComplex_adj_iff]
  refine ⟨fun ⟨hne, hcard⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, t, ⟨ht₁, ht₂⟩, _⟩ ↦ ⟨hne, ?_⟩⟩
  · refine ⟨⟨s₁.1 ∩ s₂.1, by omega, s₁.2.2.subset (by exact_mod_cast Finset.inter_subset_left)⟩,
      ⟨Finset.inter_subset_left, Finset.inter_subset_right⟩, fun t ⟨ht₁, ht₂⟩ ↦ Subtype.ext ?_⟩
    exact Finset.eq_of_subset_of_card_le (Finset.subset_inter ht₁ ht₂)
      (by have := t.2.1; change (s₁.1 ∩ s₂.1).card ≤ t.1.card; omega)
  · have := Finset.card_le_card (Finset.subset_inter ht₁ ht₂)
    have := t.2.1; have := card_inter_le_of_ne hne; omega

/-- At degree `n = 1`, `lineComplex G 1` is canonically isomorphic to `G.lineGraph`
(`def:line-complex`). -/
noncomputable def lineComplexOneIsoLineGraph (G : SimpleGraph V) :
    lineComplex G 1 ≃g G.lineGraph := by
  classical
  let edgeToSimplex : G.edgeSet → UnorientedSimplex G 1 := fun e ↦
    ⟨e.1.toFinset, Sym2.card_toFinset_of_not_isDiag e.1 (G.not_isDiag_of_mem_edgeSet e.2), by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
      have htf : (s(a, b) : Sym2 V).toFinset = {a, b} := by ext v; simp [Sym2.mem_toFinset]
      rw [htf]; push_cast; exact SimpleGraph.isClique_pair.mpr fun _ ↦ G.mem_edgeSet.mp he⟩
  have hbij : Function.Bijective edgeToSimplex := by
    refine ⟨fun e₁ e₂ h ↦ Subtype.ext ?_, fun s ↦ ?_⟩
    · have htf : e₁.1.toFinset = e₂.1.toFinset := congr_arg Subtype.val h
      rcases e₁ with ⟨z₁, hz₁⟩; rcases e₂ with ⟨z₂, _⟩
      induction z₁ using Sym2.ind with | _ a b =>
      induction z₂ using Sym2.ind with | _ c d =>
      have hab : a ≠ b := (G.mem_edgeSet.mp hz₁).ne
      have hmem : ∀ v, v ∈ (s(a, b) : Sym2 V) ↔ v ∈ (s(c, d) : Sym2 V) := fun v ↦ by
        simpa only [Sym2.mem_toFinset] using Finset.ext_iff.mp htf v
      have hac : a = c ∨ a = d := by simpa using (hmem a).mp (Sym2.mem_mk_left a b)
      have hbc : b = c ∨ b = d := by simpa using (hmem b).mp (Sym2.mem_mk_right a b)
      rcases hac with rfl | rfl <;> rcases hbc with rfl | rfl <;>
        [exact (hab rfl).elim; rfl; exact Sym2.eq_swap; exact (hab rfl).elim]
    · rcases Finset.card_eq_two.mp s.2.1 with ⟨a, b, hab, hs⟩
      refine ⟨⟨s(a, b), G.mem_edgeSet.mpr (s.2.2 (by rw [hs]; simp) (by rw [hs]; simp) hab)⟩,
        Subtype.ext ?_⟩
      ext v; simp [edgeToSimplex, hs, Sym2.mem_toFinset]
  let equiv := (Equiv.ofBijective edgeToSimplex hbij).symm
  refine ⟨equiv, fun {s₁ s₂} ↦ ?_⟩
  obtain ⟨e₁, rfl⟩ := equiv.symm.surjective s₁; obtain ⟨e₂, rfl⟩ := equiv.symm.surjective s₂
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    lineComplex_adj_iff, SimpleGraph.lineGraph_adj_iff_exists]
  have hne_iff : equiv.symm e₁ ≠ equiv.symm e₂ ↔ e₁ ≠ e₂ := equiv.symm.injective.ne_iff
  refine ⟨fun ⟨hne, v, hv₁, hv₂⟩ ↦ ?_, fun ⟨hne, hcard⟩ ↦ ⟨hne_iff.mp hne, ?_⟩⟩
  · refine ⟨hne_iff.mpr hne, le_antisymm (card_inter_le_of_ne (hne_iff.mpr hne))
      (Finset.card_pos.mpr
        ⟨v, Finset.mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hv₁, Sym2.mem_toFinset.mpr hv₂⟩⟩)⟩
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (hcard.symm ▸ zero_lt_one)
    rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
    exact ⟨v, Sym2.mem_toFinset.mp hv₁, Sym2.mem_toFinset.mp hv₂⟩

end LineComplex


end Papers.arxiv_2510_15546
