module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijun Wang, "Borel Kernels in Borel
   Directed Graphs", arXiv:2509.01948, https://arxiv.org/abs/2509.01948. Original paper
   copyright (c) 2025-2026 Ruijun Wang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelDigraph
public import Mathlib.GroupTheory.FreeGroup.Basic

import PaperLib.SetTheory.Descriptive.CantorEngelking
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.Perfect
import TauCeti.Topology.MetricSpace.Polish.Pi
import TauCeti.Topology.Perfect

/-!
# Marked Groups, Directed Schreier Graphs, and Bernoulli Shifts

This module formalizes marked groups, directed Schreier graphs of group actions, the free part of a
group action, and the right-multiplication Bernoulli shift $\Gamma \curvearrowright A^\Gamma$ on
general (not necessarily abelian) groups $\Gamma$, together with its Cantor-space, Polish, Baire
category, and Borel directed graph properties:
1. Marked groups (`Papers.arxiv_2509_01948.MarkedGroup`,
   `Papers.arxiv_2509_01948.MarkedGroup.IsLoopFree`), concrete non-abelian
   (`Papers.arxiv_2509_01948.MarkedGroup.freeGroupFin`) and abelian
   (`Papers.arxiv_2509_01948.MarkedGroup.multiplicativeInt`) instances, and directed Schreier
   graphs (`Papers.arxiv_2509_01948.directedSchreierDigraph`) with general out-degree and
   in-degree bounds.
2. The free part $F(\Gamma, X)$ (`Papers.arxiv_2509_01948.mulFreePart`), shift invariance
   under conjugation, restricted action (`Papers.arxiv_2509_01948.mulFreeShift`,
   `Papers.arxiv_2509_01948.instMulActionMulFreePart`), freeness, and exact regularity of
   `Papers.arxiv_2509_01948.freeDirectedSchreierDigraph`.
3. The multiplicative Bernoulli shift $(g \cdot x)(h) = x(hg)$
   (`Papers.arxiv_2509_01948.bernoulliShift`), `Papers.arxiv_2509_01948.bernoulliFreePart`,
   `Papers.arxiv_2509_01948.bernoulliFreeSchreierDigraph`, Cantor homeomorphism of $A^\Gamma$,
   $G_\delta$ / Polish / Standard Borel structure, Baire comeagerness, density, nonemptiness,
   uncountability, closed/Borel edge set, and $\mathbb{F}_n$ specialization.

## Main declarations

- `Papers.arxiv_2509_01948.MarkedGroup`, `Papers.arxiv_2509_01948.MarkedGroup.IsLoopFree`,
  `Papers.arxiv_2509_01948.MarkedGroup.countable`,
  `Papers.arxiv_2509_01948.MarkedGroup.freeGroupFin`,
  `Papers.arxiv_2509_01948.MarkedGroup.isLoopFree_freeGroupFin`,
  `Papers.arxiv_2509_01948.encard_range_freeGroupOf_fin`,
  `Papers.arxiv_2509_01948.MarkedGroup.multiplicativeInt`,
  `Papers.arxiv_2509_01948.MarkedGroup.isLoopFree_multiplicativeInt`.
- `Papers.arxiv_2509_01948.directedSchreierDigraph`,
  `Papers.arxiv_2509_01948.adj_directedSchreierDigraph_iff`,
  `Papers.arxiv_2509_01948.encard_outNeighbors_directedSchreierDigraph_le`,
  `Papers.arxiv_2509_01948.encard_inNeighbors_directedSchreierDigraph_le`.
- `Papers.arxiv_2509_01948.mulFreePart`, `Papers.arxiv_2509_01948.smul_mem_mulFreePart`,
  `Papers.arxiv_2509_01948.mulFreeShift`, `Papers.arxiv_2509_01948.instMulActionMulFreePart`,
  `Papers.arxiv_2509_01948.smul_mulFreePart_eq_iff`,
  `Papers.arxiv_2509_01948.smul_eq_smul_mulFreePart_iff`,
  `Papers.arxiv_2509_01948.freeDirectedSchreierDigraph`,
  `Papers.arxiv_2509_01948.isIrrefl_freeDirectedSchreierDigraph`,
  `Papers.arxiv_2509_01948.encard_outNeighbors_freeDirectedSchreierDigraph`,
  `Papers.arxiv_2509_01948.encard_inNeighbors_freeDirectedSchreierDigraph`.
- `Papers.arxiv_2509_01948.bernoulliShift`, `Papers.arxiv_2509_01948.bernoulliFreePart`,
  `Papers.arxiv_2509_01948.bernoulliFreeShift`,
  `Papers.arxiv_2509_01948.instMulActionBernoulliFreePart`,
  `Papers.arxiv_2509_01948.bernoulliFreeSchreierDigraph`,
  `Papers.arxiv_2509_01948.continuous_bernoulliShift`,
  `Papers.arxiv_2509_01948.continuous_bernoulliShift_prod`,
  `Papers.arxiv_2509_01948.nonempty_homeomorph_cantorSpace_pi_of_card_ge_two`,
  `Papers.arxiv_2509_01948.nonempty_homeomorph_cantorSpace_bool`.
- `Papers.arxiv_2509_01948.isOpen_bernoulliShift_ne`,
  `Papers.arxiv_2509_01948.isGδ_bernoulliFreePart`,
  `Papers.arxiv_2509_01948.polishSpace_bernoulliFreePart`,
  `Papers.arxiv_2509_01948.standardBorelSpace_bernoulliFreePart`,
  `Papers.arxiv_2509_01948.dense_bernoulliShift_ne`,
  `Papers.arxiv_2509_01948.dense_bernoulliFreePart`,
  `Papers.arxiv_2509_01948.nonempty_bernoulliFreePart`,
  `Papers.arxiv_2509_01948.not_countable_bernoulliFreePart`,
  `Papers.arxiv_2509_01948.isClosed_bernoulliFreeSchreierDigraph_edgeSet`,
  `Papers.arxiv_2509_01948.isBorel_bernoulliFreeSchreierDigraph`.
- `Papers.arxiv_2509_01948.countable_freeGroup`,
  `Papers.arxiv_2509_01948.infinite_freeGroup_fin`,
  `Papers.arxiv_2509_01948.nonempty_bernoulliFreePart_freeGroup_bool`,
  `Papers.arxiv_2509_01948.not_countable_bernoulliFreePart_freeGroup_bool`,
  `Papers.arxiv_2509_01948.encard_outNeighbors_bernoulliFreeSchreierDigraph_freeGroupFin`,
  `Papers.arxiv_2509_01948.encard_inNeighbors_bernoulliFreeSchreierDigraph_freeGroupFin`.

## Source correspondence

- Ruijun Wang, *Borel Kernels in Borel Directed Graphs*, `arXiv:2509.01948`:
  - Section 2 (`\label{sec:2}`, marked groups and $\vec{D}(\Gamma, S, X)$): `MarkedGroup`,
    `MarkedGroup.IsLoopFree`, `MarkedGroup.freeGroupFin`, `MarkedGroup.multiplicativeInt`,
    `directedSchreierDigraph`, `encard_outNeighbors_directedSchreierDigraph_le`,
    `encard_inNeighbors_directedSchreierDigraph_le`.
  - Section 2 (`\label{sec:2}`, free part $F(\Gamma, X)$ and $\vec{F}(\Gamma, S, X)$):
    `mulFreePart`, `smul_mem_mulFreePart`, `mulFreeShift`, `instMulActionMulFreePart`,
    `smul_mulFreePart_eq_iff`, `smul_eq_smul_mulFreePart_iff`, `freeDirectedSchreierDigraph`,
    `isIrrefl_freeDirectedSchreierDigraph`, `encard_outNeighbors_freeDirectedSchreierDigraph`,
    `encard_inNeighbors_freeDirectedSchreierDigraph`.
  - Section 2 (`\label{sec:2}`, Bernoulli shift $\Gamma \curvearrowright A^\Gamma$ and
    $F(\Gamma, A^\Gamma)$): `bernoulliShift`, `bernoulliFreePart`, `bernoulliFreeSchreierDigraph`,
    `continuous_bernoulliShift`, `continuous_bernoulliShift_prod`,
    `nonempty_homeomorph_cantorSpace_pi_of_card_ge_two`, `nonempty_homeomorph_cantorSpace_bool`,
    `isOpen_bernoulliShift_ne`, `isGδ_bernoulliFreePart`, `polishSpace_bernoulliFreePart`,
    `standardBorelSpace_bernoulliFreePart`, `dense_bernoulliShift_ne`, `dense_bernoulliFreePart`,
    `nonempty_bernoulliFreePart`, `not_countable_bernoulliFreePart`,
    `isClosed_bernoulliFreeSchreierDigraph_edgeSet`, `isBorel_bernoulliFreeSchreierDigraph`.
  - Section 1 and Section 5 (`\label{sec:5}`, $\vec{F}(2^{\mathbb{F}_n})$):
    `infinite_freeGroup_fin`, `nonempty_bernoulliFreePart_freeGroup_bool`,
    `not_countable_bernoulliFreePart_freeGroup_bool`,
    `isIrrefl_bernoulliFreeSchreierDigraph_freeGroupFin`,
    `isBorel_bernoulliFreeSchreierDigraph_freeGroupFin`,
    `encard_outNeighbors_bernoulliFreeSchreierDigraph_freeGroupFin`,
    `encard_inNeighbors_bernoulliFreeSchreierDigraph_freeGroupFin`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2509_01948

open Descriptive

public section

open Function Set Topology

section MarkedGroupAndSchreier

/-- A marked group `(Γ, S)` consisting of a group `Γ` equipped with a finite generating set
`generators : Set Γ`. Symmetry of `generators` is not assumed. -/
@[ext]
structure MarkedGroup (Γ : Type*) [Group Γ] where
  /-- The chosen finite generating subset `S ⊆ Γ`. -/
  generators : Set Γ
  /-- Finiteness of the generating set `S`. -/
  finite_generators : generators.Finite
  /-- The subgroup generated by `S` equals the whole group `Γ`. -/
  closure_eq_top : Subgroup.closure generators = ⊤

namespace MarkedGroup

/-- A marked group `M` is loop-free if the group identity `1` does not belong to `M.generators`. -/
@[expose]
def IsLoopFree {Γ : Type*} [Group Γ] (M : MarkedGroup Γ) : Prop := (1 : Γ) ∉ M.generators
lemma isLoopFree_def {Γ : Type*} [Group Γ] (M : MarkedGroup Γ) :
    M.IsLoopFree = ((1 : Γ) ∉ M.generators) := rfl
@[simp, grind =] lemma isLoopFree_iff {Γ : Type*} [Group Γ] {M : MarkedGroup Γ} :
    M.IsLoopFree ↔ (1 : Γ) ∉ M.generators := Iff.rfl

/-- Every group admitting a `MarkedGroup` structure is countable, since it is finitely generated. -/
theorem countable {Γ : Type*} [Group Γ] (M : MarkedGroup Γ) : Countable Γ := by
  classical
  have : Countable M.generators := M.finite_generators.countable
  have : Countable (FreeGroup M.generators) := FreeGroup.toWord_injective.countable
  have hsurj : Surjective (FreeGroup.lift (Subtype.val : M.generators → Γ)) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, Subtype.range_coe,
      M.closure_eq_top]
  exact hsurj.countable

/-- Standard marked group on `FreeGroup (Fin n)` with generating set `Set.range FreeGroup.of`. -/
@[expose]
def freeGroupFin (n : ℕ) : MarkedGroup (FreeGroup (Fin n)) where
  generators := range FreeGroup.of
  finite_generators := finite_range FreeGroup.of
  closure_eq_top := FreeGroup.closure_range_of (Fin n)

lemma freeGroupFin_def (n : ℕ) :
    freeGroupFin n =
      ⟨range FreeGroup.of, finite_range FreeGroup.of, FreeGroup.closure_range_of (Fin n)⟩ := rfl
@[simp, grind =] lemma generators_freeGroupFin (n : ℕ) :
    (freeGroupFin n).generators = range (FreeGroup.of : Fin n → FreeGroup (Fin n)) := rfl
/-- The standard marked free group `MarkedGroup.freeGroupFin n` is loop-free. -/
theorem isLoopFree_freeGroupFin (n : ℕ) : (freeGroupFin n).IsLoopFree := by
  rintro ⟨i, hi⟩; exact FreeGroup.of_ne_one i hi

/-- Standard marked group on `Multiplicative ℤ` generated by `Multiplicative.ofAdd 1`. -/
@[expose]
def multiplicativeInt : MarkedGroup (Multiplicative ℤ) where
  generators := {Multiplicative.ofAdd (1 : ℤ)}
  finite_generators := finite_singleton _
  closure_eq_top := by
    rw [eq_top_iff]; intro x _; rw [← Subgroup.zpowers_eq_closure, Subgroup.mem_zpowers_iff]
    exact ⟨Multiplicative.toAdd x, Multiplicative.toAdd.injective (by simp)⟩
lemma multiplicativeInt_def :
    multiplicativeInt =
      ⟨{Multiplicative.ofAdd (1 : ℤ)}, finite_singleton _, multiplicativeInt.closure_eq_top⟩ := rfl
@[simp, grind =] lemma generators_multiplicativeInt :
    multiplicativeInt.generators = {Multiplicative.ofAdd (1 : ℤ)} := rfl
/-- The generator set of `MarkedGroup.multiplicativeInt` has extended cardinality `1`. -/
@[grind =] lemma encard_generators_multiplicativeInt :
    multiplicativeInt.generators.encard = 1 := encard_singleton _
/-- The marked group `MarkedGroup.multiplicativeInt` is loop-free. -/
theorem isLoopFree_multiplicativeInt : multiplicativeInt.IsLoopFree := by
  rw [isLoopFree_iff, generators_multiplicativeInt, mem_singleton_iff]
  intro h; have h0 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h; omega

/-- Marked group on `Multiplicative ℤ` with `{1, Multiplicative.ofAdd 1}` as generating set,
serving as a concrete negative witness for `MarkedGroup.IsLoopFree`. -/
@[expose]
def multiplicativeIntWithOne : MarkedGroup (Multiplicative ℤ) where
  generators := {1, Multiplicative.ofAdd (1 : ℤ)}
  finite_generators := (finite_singleton _).insert 1
  closure_eq_top := eq_top_iff.mpr (multiplicativeInt.closure_eq_top ▸
    Subgroup.closure_mono (subset_insert 1 _))
lemma multiplicativeIntWithOne_def :
    multiplicativeIntWithOne =
      ⟨{1, Multiplicative.ofAdd (1 : ℤ)}, (finite_singleton _).insert 1,
        multiplicativeIntWithOne.closure_eq_top⟩ := rfl
/-- Negative witness: `MarkedGroup.multiplicativeIntWithOne` is not loop-free. -/
theorem not_isLoopFree_multiplicativeIntWithOne : ¬ multiplicativeIntWithOne.IsLoopFree :=
  fun h ↦ h (mem_insert 1 _)
end MarkedGroup

/-- The generator range `Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n))` has extended
cardinality `n`. -/
theorem encard_range_freeGroupOf_fin (n : ℕ) :
    (range (FreeGroup.of : Fin n → FreeGroup (Fin n))).encard = n := by
  rw [FreeGroup.of_injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- For rank `2 ≤ n`, `FreeGroup (Fin n)` is non-abelian: its first two generators do not
commute. -/
theorem exists_mul_ne_freeGroup_fin {n : ℕ} (hn : 2 ≤ n) :
    ∃ x y : FreeGroup (Fin n), x * y ≠ y * x := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let σ : Fin n → Equiv.Perm (Fin 3) := fun i ↦
    if i = i₀ then Equiv.swap 0 1 else Equiv.swap 1 2
  let φ : FreeGroup (Fin n) →* Equiv.Perm (Fin 3) := FreeGroup.lift σ
  refine ⟨FreeGroup.of i₀, FreeGroup.of i₁, fun hcomm ↦ ?_⟩
  have hperm := congrArg (fun g ↦ φ g 0) hcomm
  have hi₁₀ : i₁ ≠ i₀ := by simp [i₀, i₁]
  simp only [φ, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.coe_mul, comp_apply, σ, ↓reduceIte,
    hi₁₀] at hperm
  exact (by decide : (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap 1 2) 0) ≠
    (Equiv.swap 1 2) ((Equiv.swap 0 1) 0)) hperm

/-- The directed Schreier graph $\vec{D}(\Gamma, S, X)$ of a group action
$\Gamma \curvearrowright X$ with respect to `S : Set Γ`, having directed edges `(x, y)` whenever
`y = s • x` for some `s ∈ S`. -/
@[expose]
def directedSchreierDigraph (Γ : Type*) [Group Γ] (S : Set Γ) (X : Type*) [MulAction Γ X] :
    RelDigraph X := ⟨{p : X × X | ∃ s ∈ S, p.2 = s • p.1}⟩
lemma directedSchreierDigraph_def (Γ : Type*) [Group Γ] (S : Set Γ) (X : Type*) [MulAction Γ X] :
    directedSchreierDigraph Γ S X = ⟨{p : X × X | ∃ s ∈ S, p.2 = s • p.1}⟩ := rfl
@[simp, grind =] lemma edgeSet_directedSchreierDigraph (Γ : Type*) [Group Γ] (S : Set Γ)
    (X : Type*) [MulAction Γ X] :
    (directedSchreierDigraph Γ S X).edgeSet = {p : X × X | ∃ s ∈ S, p.2 = s • p.1} := rfl
@[simp, grind =] lemma adj_directedSchreierDigraph_iff {Γ : Type*} [Group Γ] {S : Set Γ}
    {X : Type*} [MulAction Γ X] {x y : X} :
    (directedSchreierDigraph Γ S X).Adj x y ↔ ∃ s ∈ S, y = s • x := Iff.rfl

private lemma outNeighbors_directedSchreierDigraph_eq (Γ : Type*) [Group Γ] (S : Set Γ)
    (X : Type*) [MulAction Γ X] (x : X) :
    {y : X | (directedSchreierDigraph Γ S X).Adj x y} = (fun s : Γ ↦ s • x) '' S := by
  ext y; simp [eq_comm]
private lemma inNeighbors_directedSchreierDigraph_eq (Γ : Type*) [Group Γ] (S : Set Γ)
    (X : Type*) [MulAction Γ X] (x : X) :
    {y : X | (directedSchreierDigraph Γ S X).Adj y x} = (fun s : Γ ↦ s⁻¹ • x) '' S := by
  ext y; simp only [mem_ofPred_eq, adj_directedSchreierDigraph_iff, mem_image]
  exact ⟨fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, by rw [hx, inv_smul_smul]⟩,
    fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by rw [← hy, smul_inv_smul]⟩⟩

/-- In any directed Schreier graph $\vec{D}(\Gamma, S, X)$, every vertex `x` has out-degree bounded
above by `S.encard`. -/
theorem encard_outNeighbors_directedSchreierDigraph_le (Γ : Type*) [Group Γ] (S : Set Γ)
    (X : Type*) [MulAction Γ X] (x : X) :
    {y : X | (directedSchreierDigraph Γ S X).Adj x y}.encard ≤ S.encard := by
  rw [outNeighbors_directedSchreierDigraph_eq]; exact encard_image_le _ S
/-- In any directed Schreier graph $\vec{D}(\Gamma, S, X)$, every vertex `x` has in-degree bounded
above by `S.encard`. -/
theorem encard_inNeighbors_directedSchreierDigraph_le (Γ : Type*) [Group Γ] (S : Set Γ)
    (X : Type*) [MulAction Γ X] (x : X) :
    {y : X | (directedSchreierDigraph Γ S X).Adj y x}.encard ≤ S.encard := by
  rw [inNeighbors_directedSchreierDigraph_eq]; exact encard_image_le _ S
end MarkedGroupAndSchreier

section MulFreePart

/-- The free part $F(\Gamma, X) = \{x \in X \mid \forall g \ne 1,\, g \cdot x \ne x\}$ of a left
group action $\Gamma \curvearrowright X$. -/
@[expose]
def mulFreePart (Γ X : Type*) [Group Γ] [MulAction Γ X] : Set X :=
  {x : X | ∀ g : Γ, g ≠ 1 → g • x ≠ x}

section ActionLemmas
variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

lemma mulFreePart_def : mulFreePart Γ X = {x : X | ∀ g : Γ, g ≠ 1 → g • x ≠ x} := rfl
@[simp, grind =] lemma mem_mulFreePart_iff {x : X} :
    x ∈ mulFreePart Γ X ↔ ∀ g : Γ, g ≠ 1 → g • x ≠ x := Iff.rfl

/-- Any group element fixing a point of `mulFreePart Γ X` must equal `1`. -/
lemma eq_one_of_smul_eq {x : X} (hx : x ∈ mulFreePart Γ X) {g : Γ} (hg : g • x = x) : g = 1 := by
  by_contra hne; exact hx g hne hg

/-- The free part `mulFreePart Γ X` is invariant under the action of `Γ` (even when `Γ` is
non-abelian, via conjugation of stabilizers). -/
theorem smul_mem_mulFreePart (g : Γ) {x : X} (hx : x ∈ mulFreePart Γ X) :
    g • x ∈ mulFreePart Γ X := by
  intro h hh heq
  have hconj : (g⁻¹ * h * g) • x = x := by rw [mul_smul, mul_smul, heq, inv_smul_smul]
  have h1 : g⁻¹ * h * g = 1 := eq_one_of_smul_eq hx hconj
  have hgh : h * g = g := by rw [mul_assoc] at h1; exact (inv_mul_eq_one.mp h1).symm
  exact hh (mul_right_cancel (hgh.trans (one_mul g).symm))

/-- Group translation preserves membership in `mulFreePart`. -/
@[grind =] lemma smul_mem_mulFreePart_iff (g : Γ) {x : X} :
    g • x ∈ mulFreePart Γ X ↔ x ∈ mulFreePart Γ X :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using smul_mem_mulFreePart g⁻¹ h, smul_mem_mulFreePart g⟩

/-- The action of `Γ` restricted to the invariant subset `mulFreePart Γ X`. -/
@[expose]
def mulFreeShift (g : Γ) (x : mulFreePart Γ X) : mulFreePart Γ X :=
  ⟨g • x.1, smul_mem_mulFreePart g x.2⟩

lemma mulFreeShift_def (g : Γ) (x : mulFreePart Γ X) :
    mulFreeShift g x = ⟨g • x.1, smul_mem_mulFreePart g x.2⟩ := rfl
@[simp, grind =] lemma val_mulFreeShift (g : Γ) (x : mulFreePart Γ X) :
    (mulFreeShift g x).1 = g • x.1 := rfl
@[simp, grind =] lemma mulFreeShift_one (x : mulFreePart Γ X) : mulFreeShift (1 : Γ) x = x := by
  ext; exact one_smul Γ x.1
lemma mulFreeShift_mul (g₁ g₂ : Γ) (x : mulFreePart Γ X) :
    mulFreeShift (g₁ * g₂) x = mulFreeShift g₁ (mulFreeShift g₂ x) := by
  ext; exact mul_smul g₁ g₂ x.1

/-- Canonical restricted `MulAction` of `Γ` on `mulFreePart Γ X`. -/
instance instMulActionMulFreePart : MulAction Γ (mulFreePart Γ X) where
  smul := mulFreeShift
  one_smul := mulFreeShift_one
  mul_smul := mulFreeShift_mul

lemma smul_mulFreePart_eq_mulFreeShift (g : Γ) (x : mulFreePart Γ X) :
    g • x = mulFreeShift g x := rfl
@[simp, grind =] lemma val_smul_mulFreePart (g : Γ) (x : mulFreePart Γ X) :
    (g • x : mulFreePart Γ X).1 = g • x.1 := rfl

/-- Freeness of the induced action on `mulFreePart Γ X`: `g • x = x` iff `g = 1`. -/
@[simp] theorem smul_mulFreePart_eq_iff {g : Γ} {x : mulFreePart Γ X} :
    (g • x : mulFreePart Γ X) = x ↔ g = 1 :=
  ⟨fun h ↦ eq_one_of_smul_eq x.2 (congrArg Subtype.val h), fun h ↦ h ▸ one_smul Γ x⟩

/-- Two group elements act identically on `x : mulFreePart Γ X` if and only if they are equal. -/
@[simp] theorem smul_eq_smul_mulFreePart_iff {g₁ g₂ : Γ} {x : mulFreePart Γ X} :
    (g₁ • x : mulFreePart Γ X) = g₂ • x ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : (g₂⁻¹ * g₁) • x = x := by rw [mul_smul, h, inv_smul_smul]
  exact (inv_mul_eq_one.mp (smul_mulFreePart_eq_iff.mp h1)).symm

end ActionLemmas

/-- The directed Schreier graph $\vec{F}(\Gamma, S, X)$ on `mulFreePart Γ X`. -/
@[expose]
def freeDirectedSchreierDigraph (Γ : Type*) [Group Γ] (S : Set Γ) (X : Type*) [MulAction Γ X] :
    RelDigraph (mulFreePart Γ X) := directedSchreierDigraph Γ S (mulFreePart Γ X)
lemma freeDirectedSchreierDigraph_def (Γ : Type*) [Group Γ] (S : Set Γ) (X : Type*)
    [MulAction Γ X] :
    freeDirectedSchreierDigraph Γ S X = directedSchreierDigraph Γ S (mulFreePart Γ X) := rfl
@[simp, grind =] lemma adj_freeDirectedSchreierDigraph_iff {Γ : Type*} [Group Γ] {S : Set Γ}
    {X : Type*} [MulAction Γ X] {x y : mulFreePart Γ X} :
    (freeDirectedSchreierDigraph Γ S X).Adj x y ↔ ∃ s ∈ S, y = s • x := Iff.rfl
/-- `freeDirectedSchreierDigraph Γ S X` equals the subdigraph of
`directedSchreierDigraph Γ S X` induced on `mulFreePart Γ X`. -/
theorem freeDirectedSchreierDigraph_eq_induce (Γ : Type*) [Group Γ] (S : Set Γ) (X : Type*)
    [MulAction Γ X] :
    freeDirectedSchreierDigraph Γ S X =
      (directedSchreierDigraph Γ S X).induce (mulFreePart Γ X) := by
  refine RelDigraph.ext_adj fun x y ↦ ?_; simp [Subtype.ext_iff]
/-- Whenever `1 ∉ S`, the free directed Schreier graph $\vec{F}(\Gamma, S, X)$ is irreflexive. -/
theorem isIrrefl_freeDirectedSchreierDigraph {Γ : Type*} [Group Γ] {S : Set Γ} (hS : (1 : Γ) ∉ S)
    (X : Type*) [MulAction Γ X] : (freeDirectedSchreierDigraph Γ S X).IsIrrefl := by
  rintro x ⟨s, hs, hsx⟩; exact hS (smul_mulFreePart_eq_iff.mp hsx.symm ▸ hs)
/-- On `mulFreePart Γ X`, every vertex has exact out-degree `S.encard` in
$\vec{F}(\Gamma, S, X)$. -/
theorem encard_outNeighbors_freeDirectedSchreierDigraph (Γ : Type*) [Group Γ] (S : Set Γ)
    (X : Type*) [MulAction Γ X] (x : mulFreePart Γ X) :
    {y : mulFreePart Γ X | (freeDirectedSchreierDigraph Γ S X).Adj x y}.encard = S.encard := by
  rw [freeDirectedSchreierDigraph_def, outNeighbors_directedSchreierDigraph_eq]
  exact Injective.encard_image (fun _ _ h ↦ smul_eq_smul_mulFreePart_iff.mp h) S
/-- On `mulFreePart Γ X`, every vertex has exact in-degree `S.encard` in
$\vec{F}(\Gamma, S, X)$. -/
theorem encard_inNeighbors_freeDirectedSchreierDigraph (Γ : Type*) [Group Γ] (S : Set Γ)
    (X : Type*) [MulAction Γ X] (x : mulFreePart Γ X) :
    {y : mulFreePart Γ X | (freeDirectedSchreierDigraph Γ S X).Adj y x}.encard = S.encard := by
  rw [freeDirectedSchreierDigraph_def, inNeighbors_directedSchreierDigraph_eq]
  exact Injective.encard_image (fun _ _ h ↦ inv_injective (smul_eq_smul_mulFreePart_iff.mp h)) S
end MulFreePart

section BernoulliShiftCore

/-- The multiplicative Bernoulli shift $(g \cdot x)(h) = x(h g)$ on configurations `x : Γ → A`. -/
@[expose]
def bernoulliShift {Γ A : Type*} [Mul Γ] (g : Γ) (x : Γ → A) : Γ → A := fun h ↦ x (h * g)
lemma bernoulliShift_def {Γ A : Type*} [Mul Γ] (g : Γ) (x : Γ → A) :
    bernoulliShift g x = fun h ↦ x (h * g) := rfl
@[simp, grind =] lemma bernoulliShift_apply {Γ A : Type*} [Mul Γ] (g : Γ) (x : Γ → A) (h : Γ) :
    bernoulliShift g x h = x (h * g) := rfl
@[simp, grind =] lemma bernoulliShift_one {Γ A : Type*} [MulOneClass Γ] (x : Γ → A) :
    bernoulliShift (1 : Γ) x = x := by ext h; simp

/-- Left-action associativity law for `bernoulliShift`. -/
lemma bernoulliShift_mul {Γ A : Type*} [Semigroup Γ] (g₁ g₂ : Γ) (x : Γ → A) :
    bernoulliShift (g₁ * g₂) x = bernoulliShift g₁ (bernoulliShift g₂ x) := by
  ext h; exact congrArg x (mul_assoc h g₁ g₂).symm

@[simp, grind =] lemma bernoulliShift_inv_mul {Γ A : Type*} [Group Γ] (g : Γ) (x : Γ → A) :
    bernoulliShift g⁻¹ (bernoulliShift g x) = x := by
  rw [← bernoulliShift_mul, inv_mul_cancel, bernoulliShift_one]
@[simp, grind =] lemma bernoulliShift_mul_inv {Γ A : Type*} [Group Γ] (g : Γ) (x : Γ → A) :
    bernoulliShift g (bernoulliShift g⁻¹ x) = x := by
  rw [← bernoulliShift_mul, mul_inv_cancel, bernoulliShift_one]

namespace BernoulliShift

/-- Left `MulAction` of a monoid `Γ` on `Γ → A` via `bernoulliShift`, activated via
`open scoped Papers.arxiv_2509_01948.BernoulliShift` to avoid clashing with Mathlib's pointwise
codomain `Pi.mulAction`. -/
scoped instance instMulActionBernoulliShift (Γ A : Type*) [Monoid Γ] : MulAction Γ (Γ → A) where
  smul := bernoulliShift
  one_smul := bernoulliShift_one
  mul_smul := bernoulliShift_mul

end BernoulliShift

/-- The free part $F(\Gamma, A^\Gamma) = \{x \in A^\Gamma \mid \forall g \ne 1,\, g \cdot x \ne x\}$
of the multiplicative Bernoulli shift $\Gamma \curvearrowright A^\Gamma$. -/
@[expose]
def bernoulliFreePart (Γ A : Type*) [Group Γ] : Set (Γ → A) :=
  {x : Γ → A | ∀ g : Γ, g ≠ 1 → bernoulliShift g x ≠ x}

lemma bernoulliFreePart_def (Γ A : Type*) [Group Γ] :
    bernoulliFreePart Γ A = {x : Γ → A | ∀ g : Γ, g ≠ 1 → bernoulliShift g x ≠ x} := rfl
@[simp, grind =] lemma mem_bernoulliFreePart_iff {Γ A : Type*} [Group Γ] {x : Γ → A} :
    x ∈ bernoulliFreePart Γ A ↔ ∀ g : Γ, g ≠ 1 → bernoulliShift g x ≠ x := Iff.rfl

section BernoulliShiftBridge
open scoped Papers.arxiv_2509_01948.BernoulliShift

/-- Under `open scoped Papers.arxiv_2509_01948.BernoulliShift`, `bernoulliFreePart Γ A` is
definitionally `mulFreePart Γ (Γ → A)`. -/
lemma bernoulliFreePart_eq_mulFreePart (Γ A : Type*) [Group Γ] :
    bernoulliFreePart Γ A = mulFreePart Γ (Γ → A) := rfl

lemma eq_one_of_bernoulliShift_eq {Γ A : Type*} [Group Γ] {x : Γ → A}
    (hx : x ∈ bernoulliFreePart Γ A) {g : Γ} (hg : bernoulliShift g x = x) : g = 1 :=
  eq_one_of_smul_eq (X := Γ → A) hx hg

/-- Invariance of `bernoulliFreePart Γ A` under `bernoulliShift`. -/
theorem bernoulliShift_mem_bernoulliFreePart {Γ A : Type*} [Group Γ] (g : Γ) {x : Γ → A}
    (hx : x ∈ bernoulliFreePart Γ A) : bernoulliShift g x ∈ bernoulliFreePart Γ A :=
  smul_mem_mulFreePart (X := Γ → A) g hx

/-- Shifting by `g : Γ` preserves membership in `bernoulliFreePart`. -/
@[grind =] lemma bernoulliShift_mem_bernoulliFreePart_iff {Γ A : Type*} [Group Γ] (g : Γ)
    {x : Γ → A} : bernoulliShift g x ∈ bernoulliFreePart Γ A ↔ x ∈ bernoulliFreePart Γ A :=
  smul_mem_mulFreePart_iff (X := Γ → A) g

end BernoulliShiftBridge

section BernoulliFreeAction
variable {Γ A : Type*} [Group Γ]

/-- The multiplicative Bernoulli shift restricted to `bernoulliFreePart Γ A`. -/
@[expose]
def bernoulliFreeShift (g : Γ) (x : bernoulliFreePart Γ A) : bernoulliFreePart Γ A :=
  ⟨bernoulliShift g x.1, bernoulliShift_mem_bernoulliFreePart g x.2⟩

lemma bernoulliFreeShift_def (g : Γ) (x : bernoulliFreePart Γ A) :
    bernoulliFreeShift g x =
      ⟨bernoulliShift g x.1, bernoulliShift_mem_bernoulliFreePart g x.2⟩ := rfl
@[simp, grind =] lemma val_bernoulliFreeShift (g : Γ) (x : bernoulliFreePart Γ A) :
    (bernoulliFreeShift g x).1 = bernoulliShift g x.1 := rfl
@[simp, grind =] lemma bernoulliFreeShift_one (x : bernoulliFreePart Γ A) :
    bernoulliFreeShift (1 : Γ) x = x := by ext h; simp
lemma bernoulliFreeShift_mul (g₁ g₂ : Γ) (x : bernoulliFreePart Γ A) :
    bernoulliFreeShift (g₁ * g₂) x = bernoulliFreeShift g₁ (bernoulliFreeShift g₂ x) := by
  ext h; exact congrArg x.1 (mul_assoc h g₁ g₂).symm

/-- Canonical `MulAction` of `Γ` on `bernoulliFreePart Γ A` via `bernoulliFreeShift`. -/
instance instMulActionBernoulliFreePart : MulAction Γ (bernoulliFreePart Γ A) where
  smul := bernoulliFreeShift
  one_smul := bernoulliFreeShift_one
  mul_smul := bernoulliFreeShift_mul

lemma smul_bernoulliFreePart_eq_bernoulliFreeShift (g : Γ) (x : bernoulliFreePart Γ A) :
    g • x = bernoulliFreeShift g x := rfl
@[simp, grind =] lemma val_smul_bernoulliFreePart (g : Γ) (x : bernoulliFreePart Γ A) :
    (g • x : bernoulliFreePart Γ A).1 = bernoulliShift g x.1 := rfl

/-- Freeness of the Bernoulli shift on `bernoulliFreePart Γ A`: `g • x = x ↔ g = 1`. -/
@[simp] theorem smul_bernoulliFreePart_eq_iff {g : Γ} {x : bernoulliFreePart Γ A} :
    (g • x : bernoulliFreePart Γ A) = x ↔ g = 1 :=
  ⟨fun h ↦ eq_one_of_bernoulliShift_eq x.2 (congrArg Subtype.val h), fun h ↦ h ▸ one_smul Γ x⟩

/-- Two group elements have equal shifts on `x ∈ bernoulliFreePart Γ A` iff they are equal. -/
@[simp] theorem smul_eq_smul_bernoulliFreePart_iff {g₁ g₂ : Γ} {x : bernoulliFreePart Γ A} :
    (g₁ • x : bernoulliFreePart Γ A) = g₂ • x ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : (g₂⁻¹ * g₁) • x = x := by rw [mul_smul, h, inv_smul_smul]
  exact (inv_mul_eq_one.mp (smul_bernoulliFreePart_eq_iff.mp h1)).symm

end BernoulliFreeAction

/-- The directed Schreier graph $\vec{F}(\Gamma, S, A^\Gamma)$ on the free part of the
multiplicative Bernoulli shift. -/
@[expose]
def bernoulliFreeSchreierDigraph (Γ A : Type*) [Group Γ] (S : Set Γ) :
    RelDigraph (bernoulliFreePart Γ A) := directedSchreierDigraph Γ S (bernoulliFreePart Γ A)

lemma bernoulliFreeSchreierDigraph_def (Γ A : Type*) [Group Γ] (S : Set Γ) :
    bernoulliFreeSchreierDigraph Γ A S = directedSchreierDigraph Γ S (bernoulliFreePart Γ A) := rfl
@[simp, grind =] lemma adj_bernoulliFreeSchreierDigraph_iff {Γ A : Type*} [Group Γ] {S : Set Γ}
    {x y : bernoulliFreePart Γ A} :
    (bernoulliFreeSchreierDigraph Γ A S).Adj x y ↔ ∃ s ∈ S, y = s • x := Iff.rfl

section BernoulliDigraphBridge
open scoped Papers.arxiv_2509_01948.BernoulliShift

/-- Under `open scoped Papers.arxiv_2509_01948.BernoulliShift`,
`bernoulliFreeSchreierDigraph Γ A S` coincides definitionally with
`freeDirectedSchreierDigraph Γ S (Γ → A)`. -/
lemma bernoulliFreeSchreierDigraph_eq_freeDirectedSchreierDigraph (Γ A : Type*) [Group Γ]
    (S : Set Γ) :
    bernoulliFreeSchreierDigraph Γ A S = freeDirectedSchreierDigraph Γ S (Γ → A) := rfl

/-- Whenever `1 ∉ S`, the Bernoulli free Schreier digraph $\vec{F}(\Gamma, S, A^\Gamma)$ is
irreflexive. -/
theorem isIrrefl_bernoulliFreeSchreierDigraph {Γ : Type*} [Group Γ] (A : Type*) {S : Set Γ}
    (hS : (1 : Γ) ∉ S) : (bernoulliFreeSchreierDigraph Γ A S).IsIrrefl :=
  isIrrefl_freeDirectedSchreierDigraph hS (Γ → A)

/-- Every vertex of $\vec{F}(\Gamma, S, A^\Gamma)$ has exact out-degree `S.encard`. -/
theorem encard_outNeighbors_bernoulliFreeSchreierDigraph (Γ A : Type*) [Group Γ] (S : Set Γ)
    (x : bernoulliFreePart Γ A) :
    {y : bernoulliFreePart Γ A | (bernoulliFreeSchreierDigraph Γ A S).Adj x y}.encard =
      S.encard :=
  encard_outNeighbors_freeDirectedSchreierDigraph Γ S (Γ → A) x

/-- Every vertex of $\vec{F}(\Gamma, S, A^\Gamma)$ has exact in-degree `S.encard`. -/
theorem encard_inNeighbors_bernoulliFreeSchreierDigraph (Γ A : Type*) [Group Γ] (S : Set Γ)
    (x : bernoulliFreePart Γ A) :
    {y : bernoulliFreePart Γ A | (bernoulliFreeSchreierDigraph Γ A S).Adj y x}.encard =
      S.encard :=
  encard_inNeighbors_freeDirectedSchreierDigraph Γ S (Γ → A) x

end BernoulliDigraphBridge

/-- Non-tautology witness: when `Γ` is a nontrivial group, no constant configuration belongs to
`bernoulliFreePart Γ A`. -/
theorem const_notMem_bernoulliFreePart {Γ A : Type*} [Group Γ] [Nontrivial Γ] (a : A) :
    (fun _ : Γ ↦ a) ∉ bernoulliFreePart Γ A := by
  intro h; obtain ⟨g, hg⟩ := exists_ne (1 : Γ); exact h g hg rfl

end BernoulliShiftCore

section BernoulliTopologyAndBorel

section Continuity
variable {Γ A : Type*} [Group Γ] [TopologicalSpace A]

/-- Each shift `bernoulliShift g` is continuous on `Γ → A`. -/
@[fun_prop] theorem continuous_bernoulliShift (g : Γ) : Continuous (bernoulliShift (A := A) g) :=
  continuous_pi fun h ↦ continuous_apply (h * g)
/-- When `Γ` carries the discrete topology, `Γ × (Γ → A) → (Γ → A)` is jointly continuous. -/
theorem continuous_bernoulliShift_prod [TopologicalSpace Γ] [DiscreteTopology Γ] :
    Continuous fun p : Γ × (Γ → A) ↦ bernoulliShift p.1 p.2 :=
  continuous_prod_of_discrete_left.mpr fun g ↦ continuous_bernoulliShift g
/-- Each restricted shift `bernoulliFreeShift g` is continuous. -/
@[fun_prop] theorem continuous_bernoulliFreeShift (g : Γ) :
    Continuous (bernoulliFreeShift (A := A) g) :=
  ((continuous_bernoulliShift g).comp continuous_subtype_val).subtype_mk _

/-- Restricted Bernoulli shift bundled as a self-homeomorphism of `bernoulliFreePart Γ A`. -/
@[expose]
def homeomorphBernoulliFreeShift (g : Γ) : bernoulliFreePart Γ A ≃ₜ bernoulliFreePart Γ A where
  toFun := bernoulliFreeShift g
  invFun := bernoulliFreeShift g⁻¹
  left_inv x := Subtype.ext (bernoulliShift_inv_mul g x.1)
  right_inv x := Subtype.ext (bernoulliShift_mul_inv g x.1)
  continuous_toFun := continuous_bernoulliFreeShift g
  continuous_invFun := continuous_bernoulliFreeShift g⁻¹
@[simp, grind =] lemma homeomorphBernoulliFreeShift_apply (g : Γ) (x : bernoulliFreePart Γ A) :
    homeomorphBernoulliFreeShift g x = g • x := rfl
@[simp, grind =] lemma homeomorphBernoulliFreeShift_symm_apply (g : Γ) (x : bernoulliFreePart Γ A) :
    (homeomorphBernoulliFreeShift g).symm x = g⁻¹ • x := rfl
end Continuity

/-- For any countable `Γ` and finite discrete alphabet `A`, `Γ → A` is compact and Polish. -/
theorem compactSpace_and_polishSpace_pi_of_finite_discrete (Γ A : Type*) [Countable Γ] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] : CompactSpace (Γ → A) ∧ PolishSpace (Γ → A) :=
  ⟨inferInstance, inferInstance⟩
/-- **Cantor homeomorphism for Bernoulli spaces**: for any countably infinite type `Γ` and finite
discrete alphabet `A` with `2 ≤ Fintype.card A`, `Γ → A` is homeomorphic to Cantor space
`ℕ → Bool`. -/
theorem nonempty_homeomorph_cantorSpace_pi_of_card_ge_two {Γ A : Type*} [Countable Γ] [Infinite Γ]
    [Fintype A] [TopologicalSpace A] [DiscreteTopology A] (hA : 2 ≤ Fintype.card A) :
    Nonempty ((Γ → A) ≃ₜ (ℕ → Bool)) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hA
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (Γ → A)
  have hC : IsCantorSet (univ : Set (Γ → A)) :=
    ⟨univ_nonempty, isCompact_univ, PerfectSpace.univ_perfect (Γ → A),
      isTotallyDisconnected_of_totallyDisconnectedSpace univ⟩
  obtain ⟨e⟩ := hC.nonempty_homeomorph_cantorSpace
  exact ⟨(Homeomorph.Set.univ (Γ → A)).symm.trans e⟩
/-- For any countably infinite type `Γ`, `Γ → Bool` is homeomorphic to Cantor space `ℕ → Bool`. -/
theorem nonempty_homeomorph_cantorSpace_bool {Γ : Type*} [Countable Γ] [Infinite Γ] :
    Nonempty ((Γ → Bool) ≃ₜ (ℕ → Bool)) :=
  nonempty_homeomorph_cantorSpace_pi_of_card_ge_two (by decide)

/-- For any group `Γ`, `g : Γ`, and Hausdorff alphabet `A`, `{x : Γ → A | bernoulliShift g x ≠ x}`
is open in `Γ → A`. -/
theorem isOpen_bernoulliShift_ne {Γ A : Type*} [Group Γ] [TopologicalSpace A] [T2Space A] (g : Γ) :
    IsOpen {x : Γ → A | bernoulliShift g x ≠ x} :=
  isOpen_ne_fun (continuous_bernoulliShift g) continuous_id
/-- For any countable group `Γ` and Hausdorff alphabet `A`, `bernoulliFreePart Γ A` is a $G_\delta$
subset of `Γ → A`. -/
theorem isGδ_bernoulliFreePart {Γ A : Type*} [Group Γ] [Countable Γ] [TopologicalSpace A]
    [T2Space A] : IsGδ (bernoulliFreePart Γ A) := by
  have heq : bernoulliFreePart Γ A =
      ⋂ g ∈ ({g : Γ | g ≠ 1} : Set Γ), {x : Γ → A | bernoulliShift g x ≠ x} := by
    ext x; simp [bernoulliFreePart_def]
  rw [heq]
  exact IsGδ.biInter_of_isOpen (to_countable _) fun g _ ↦ isOpen_bernoulliShift_ne g
/-- For any countable group `Γ` and Polish alphabet `A`, `bernoulliFreePart Γ A` is a Polish
space. -/
theorem polishSpace_bernoulliFreePart {Γ A : Type*} [Group Γ] [Countable Γ] [TopologicalSpace A]
    [PolishSpace A] : PolishSpace (bernoulliFreePart Γ A) :=
  (isGδ_bernoulliFreePart (Γ := Γ) (A := A)).polishSpace
/-- `PolishSpace` instance on `bernoulliFreePart Γ A` for countable `Γ` and Polish `A`. -/
@[expose]
instance instPolishSpaceBernoulliFreePart {Γ A : Type*} [Group Γ] [Countable Γ]
    [TopologicalSpace A] [PolishSpace A] : PolishSpace (bernoulliFreePart Γ A) :=
  polishSpace_bernoulliFreePart
/-- For any countable group `Γ` and Polish Borel alphabet `A`, `bernoulliFreePart Γ A` is a
standard Borel space. -/
theorem standardBorelSpace_bernoulliFreePart {Γ A : Type*} [Group Γ] [Countable Γ]
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A] :
    StandardBorelSpace (bernoulliFreePart Γ A) := inferInstance
/-- `StandardBorelSpace` instance on `bernoulliFreePart Γ A` for countable `Γ` and Polish Borel
`A`. -/
@[expose]
instance instStandardBorelSpaceBernoulliFreePart {Γ A : Type*} [Group Γ] [Countable Γ]
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A] :
    StandardBorelSpace (bernoulliFreePart Γ A) := standardBorel_of_polish

/-- For any infinite group `Γ`, nontrivial topological alphabet `A`, and `g ≠ 1` in `Γ`, the set
`{x : Γ → A | bernoulliShift g x ≠ x}` is dense in `Γ → A`. -/
theorem dense_bernoulliShift_ne {Γ A : Type*} [Group Γ] [Infinite Γ] [TopologicalSpace A]
    [Nontrivial A] {g : Γ} (hg : g ≠ 1) : Dense {x : Γ → A | bernoulliShift g x ≠ x} := by
  classical
  rw [dense_iff_inter_open]
  rintro U hU ⟨x₀, hx₀⟩
  have hnhds : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨F, V, hV, hFV⟩ := hnhds
  let B : Finset Γ := F ∪ F.image (· * g⁻¹)
  obtain ⟨h, hhB⟩ := Infinite.exists_notMem_finset B
  have hhF : h ∉ F := fun hhF ↦ hhB (Finset.mem_union_left _ hhF)
  have hhgF : h * g ∉ F := fun hmem ↦
    hhB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h * g, hmem, mul_inv_cancel_right h g⟩))
  have hh_ne : h ≠ h * g := fun heq ↦ hg (mul_left_cancel ((mul_one h).trans heq).symm)
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne A
  let y : Γ → A := Function.update (Function.update x₀ h a₁) (h * g) a₂
  refine ⟨y, hFV fun i hi ↦ ?_, fun heq ↦ ?_⟩
  · have hi_hg : i ≠ h * g := fun e ↦ hhgF (e ▸ hi)
    have hi_h : i ≠ h := fun e ↦ hhF (e ▸ hi)
    rw [show y i = x₀ i by simp [y, Function.update_of_ne hi_hg, Function.update_of_ne hi_h]]
    exact mem_of_mem_nhds (hV i)
  · have hval := congrFun heq h
    simp only [bernoulliShift_apply, y, Function.update_self, Function.update_of_ne hh_ne] at hval
    exact ha hval.symm

section BaireConsequences
variable {Γ A : Type*} [Group Γ] [Countable Γ] [Infinite Γ] [TopologicalSpace A] [PolishSpace A]
  [Nontrivial A]

/-- For any countably infinite group `Γ` and nontrivial Polish alphabet `A`, `bernoulliFreePart Γ A`
is dense in `Γ → A`. -/
theorem dense_bernoulliFreePart : Dense (bernoulliFreePart Γ A) := by
  have heq : bernoulliFreePart Γ A =
      ⋂ g ∈ ({g : Γ | g ≠ 1} : Set Γ), {x : Γ → A | bernoulliShift g x ≠ x} := by
    ext x; simp [bernoulliFreePart_def]
  rw [heq]
  exact dense_biInter_of_isOpen (fun g _ ↦ isOpen_bernoulliShift_ne g) (to_countable _)
    fun g hg ↦ dense_bernoulliShift_ne hg

/-- For any countably infinite group `Γ` and nontrivial Polish alphabet `A`, `bernoulliFreePart Γ A`
is comeagre (belongs to `residual (Γ → A)`). -/
theorem mem_residual_bernoulliFreePart : bernoulliFreePart Γ A ∈ residual (Γ → A) :=
  residual_of_dense_Gδ isGδ_bernoulliFreePart dense_bernoulliFreePart
/-- For any countably infinite group `Γ` and nontrivial Polish alphabet `A`, `bernoulliFreePart Γ A`
is nonempty. -/
theorem nonempty_bernoulliFreePart : (bernoulliFreePart Γ A).Nonempty :=
  dense_bernoulliFreePart.nonempty
/-- For any countably infinite group `Γ` and nontrivial Polish alphabet `A`, `bernoulliFreePart Γ A`
is uncountable. -/
theorem not_countable_bernoulliFreePart : ¬ Countable (bernoulliFreePart Γ A) := by
  rw [Set.countable_coe_iff]
  exact TauCeti.not_countable_of_mem_residual mem_residual_bernoulliFreePart
end BaireConsequences

/-- For any group `Γ`, Hausdorff alphabet `A`, and finite subset `S ⊆ Γ`, the directed edge set of
`bernoulliFreeSchreierDigraph Γ A S` is closed in
`bernoulliFreePart Γ A × bernoulliFreePart Γ A`. -/
theorem isClosed_bernoulliFreeSchreierDigraph_edgeSet {Γ A : Type*} [Group Γ] [TopologicalSpace A]
    [T2Space A] {S : Set Γ} (hS : S.Finite) :
    IsClosed (bernoulliFreeSchreierDigraph Γ A S).edgeSet := by
  have heq : (bernoulliFreeSchreierDigraph Γ A S).edgeSet =
      ⋃ s ∈ S, {p : bernoulliFreePart Γ A × bernoulliFreePart Γ A |
        p.2 = bernoulliFreeShift s p.1} := by
    ext ⟨x, y⟩
    simp [bernoulliFreeSchreierDigraph_def, smul_bernoulliFreePart_eq_bernoulliFreeShift]
  rw [heq]
  exact hS.isClosed_biUnion fun s _ ↦
    isClosed_eq continuous_snd ((continuous_bernoulliFreeShift s).comp continuous_fst)
/-- For any countable group `Γ`, second-countable Hausdorff alphabet `A` with measurable opens, and
finite subset `S ⊆ Γ`, `bernoulliFreeSchreierDigraph Γ A S` is a Borel directed graph. -/
theorem isBorel_bernoulliFreeSchreierDigraph {Γ A : Type*} [Group Γ] [Countable Γ]
    [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {S : Set Γ} (hS : S.Finite) :
    (bernoulliFreeSchreierDigraph Γ A S).IsBorel :=
  (isClosed_bernoulliFreeSchreierDigraph_edgeSet hS).measurableSet
end BernoulliTopologyAndBorel

section FreeGroupSpecialization

/-- Every free group `FreeGroup α` over a countable generator type `α` is countable. -/
theorem countable_freeGroup (α : Type*) [Countable α] : Countable (FreeGroup α) := by
  classical
  exact FreeGroup.toWord_injective.countable

/-- For `1 ≤ n`, the free group `FreeGroup (Fin n)` of rank `n` is infinite. -/
theorem infinite_freeGroup_fin {n : ℕ} (hn : 1 ≤ n) : Infinite (FreeGroup (Fin n)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let φ : FreeGroup (Fin n) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  refine Infinite.of_injective (fun k : ℕ ↦ FreeGroup.of i₀ ^ k) fun k₁ k₂ hk ↦ ?_
  have hval := congrArg (fun g ↦ Multiplicative.toAdd (φ g)) hk
  simpa [φ] using hval

/-- For `1 ≤ n`, `bernoulliFreePart (FreeGroup (Fin n)) Bool` is nonempty. -/
theorem nonempty_bernoulliFreePart_freeGroup_bool {n : ℕ} (hn : 1 ≤ n) :
    (bernoulliFreePart (FreeGroup (Fin n)) Bool).Nonempty := by
  have : Countable (FreeGroup (Fin n)) := countable_freeGroup _
  have : Infinite (FreeGroup (Fin n)) := infinite_freeGroup_fin hn
  exact nonempty_bernoulliFreePart
/-- For `1 ≤ n`, `bernoulliFreePart (FreeGroup (Fin n)) Bool` is uncountable. -/
theorem not_countable_bernoulliFreePart_freeGroup_bool {n : ℕ} (hn : 1 ≤ n) :
    ¬ Countable (bernoulliFreePart (FreeGroup (Fin n)) Bool) := by
  have : Countable (FreeGroup (Fin n)) := countable_freeGroup _
  have : Infinite (FreeGroup (Fin n)) := infinite_freeGroup_fin hn
  exact not_countable_bernoulliFreePart
/-- The directed Schreier graph $\vec{F}(2^{\mathbb{F}_n})$ with respect to the standard free
generators is irreflexive. -/
theorem isIrrefl_bernoulliFreeSchreierDigraph_freeGroupFin (n : ℕ) :
    (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool
      (MarkedGroup.freeGroupFin n).generators).IsIrrefl :=
  isIrrefl_bernoulliFreeSchreierDigraph Bool (MarkedGroup.isLoopFree_freeGroupFin n)
/-- The directed Schreier graph $\vec{F}(2^{\mathbb{F}_n})$ with respect to the standard free
generators is a Borel directed graph. -/
theorem isBorel_bernoulliFreeSchreierDigraph_freeGroupFin (n : ℕ) :
    (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool
      (MarkedGroup.freeGroupFin n).generators).IsBorel := by
  have : Countable (FreeGroup (Fin n)) := countable_freeGroup _
  exact isBorel_bernoulliFreeSchreierDigraph (MarkedGroup.freeGroupFin n).finite_generators
/-- Every vertex of $\vec{F}(2^{\mathbb{F}_n})$ has exact out-degree `n`. -/
theorem encard_outNeighbors_bernoulliFreeSchreierDigraph_freeGroupFin (n : ℕ)
    (x : bernoulliFreePart (FreeGroup (Fin n)) Bool) :
    {y : bernoulliFreePart (FreeGroup (Fin n)) Bool |
      (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool
        (MarkedGroup.freeGroupFin n).generators).Adj x y}.encard = n := by
  rw [encard_outNeighbors_bernoulliFreeSchreierDigraph, MarkedGroup.generators_freeGroupFin,
    encard_range_freeGroupOf_fin]
/-- Every vertex of $\vec{F}(2^{\mathbb{F}_n})$ has exact in-degree `n`. -/
theorem encard_inNeighbors_bernoulliFreeSchreierDigraph_freeGroupFin (n : ℕ)
    (x : bernoulliFreePart (FreeGroup (Fin n)) Bool) :
    {y : bernoulliFreePart (FreeGroup (Fin n)) Bool |
      (bernoulliFreeSchreierDigraph (FreeGroup (Fin n)) Bool
        (MarkedGroup.freeGroupFin n).generators).Adj y x}.encard = n := by
  rw [encard_inNeighbors_bernoulliFreeSchreierDigraph, MarkedGroup.generators_freeGroupFin,
    encard_range_freeGroupOf_fin]
end FreeGroupSpecialization

end

end Papers.arxiv_2509_01948
