module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weixi Chen, Mee Seong Im, Mikhail Khovanov,
   Catherine Lillja, Nicolas Rugo, "Pairs of eventually constant maps and nilpotent pairs",
   arXiv:2512.03367 (v1), https://arxiv.org/abs/2512.03367v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.LabeledTree.Cayley
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Eventually Constant Pairs of Maps of Sets

This module formalizes Section 2 of `arXiv:2512.03367v1` under standard Lean axioms:
graph-theoretic tree/bipartite characterizations, eventually constant maps and pairs, Cayley's
formula and spanning trees of `completeBipartiteGraph X Y` via Kirchhoff's Matrix-Tree Theorem,
the functional bipartite digraph and pointed spanning-tree bijections, the exact count
`m ^ (n - 1) * n ^ (m - 1) * (m + n - 1)`, and the uniform probability `(m + n - 1) / (m * n)`.

## Main declarations

- `IsEventuallyConstant`, `IsEventuallyConstantPair`, `isEventuallyConstantPair_iff_swap`,
  `IsEventuallyConstantPair.existsUnique_final_pair`, `card_mul_dvd_natCard_eventuallyConstantPairs`
- `natCard_unrootedTrees`, `natCard_spanningTree_completeBipartiteGraph`
- `pairDigraph`, `IsFunctionalBipartiteDigraph`, `pairEquivFunctionalBipartiteDigraph`,
  `HasUniqueTwoCycleNoOtherCycles`, `isEventuallyConstantPair_iff_uniqueTwoCycle`,
  `eventuallyConstantPairEquivUniqueTwoCycleDigraph`, `pointedSpanningTreeToDigraph`,
  `eventuallyConstantPairEquivPointedSpanningTree`
- `natCard_eventuallyConstantPairs`, `prob_eventuallyConstantPair`,
  `prob_eventuallyConstantPair_cast`

## Source correspondence

`main.tex` (`arXiv:2512.03367v1`), Section 2
(`\label{section_eventually_constant_graphs}`, lines 340–423): Subsection 2.1
(`isTree_iff_unique_simple_path`, `spanningTree_iff_maximal_isAcyclic`,
`isBipartite_iff_even_cycles`); Subsection 2.2 (`IsEventuallyConstant`, `IsEventuallyConstantPair`,
`isEventuallyConstantPair_iff_swap`, `IsEventuallyConstantPair.existsUnique_final_pair`,
`card_mul_dvd_natCard_eventuallyConstantPairs`, Lemma 2.1 `natCard_unrootedTrees`, Lemma 2.2
`natCard_spanningTree_completeBipartiteGraph`, Theorem 2.3 `natCard_eventuallyConstantPairs`,
Lemma 2.4 `eventuallyConstantPairEquivPointedSpanningTree`, Corollary 2.5
`prob_eventuallyConstantPair`).

## Formalization Notes

None. (For Cayley's formula `m ^ (m - 2)`, `m ^ (n - 1) * n ^ (m - 1)`, and the uniform
probability `(m + n - 1) / (m * n)`, nonemptiness of the vertex sets is made explicit in Lean
because `0 ^ 0 = 1` and `/ 0 = 0` in `ℕ`/`ℚ`; `natCard_eventuallyConstantPairs` holds
unconditionally for all finite sets `X` and `Y`.)
-/

@[expose] public section

open Function Set
open scoped BigOperators Matrix Sym2

namespace Papers.arxiv_2512_03367

/-! ### 1. Background on Graph Theory -/

section GraphBackground
/-- A simple graph on a vertex type `V` is a tree iff `V` is nonempty and every pair of vertices is
joined by a unique simple path. -/
theorem isTree_iff_unique_simple_path {V : Type*} (G : SimpleGraph V) :
    G.IsTree ↔ Nonempty V ∧ ∀ u v : V, ∃! p : G.Walk u v, p.IsPath :=
  SimpleGraph.isTree_iff_existsUnique_path
/-- Inside a connected simple graph `G`, `T ≤ G` is a spanning tree iff `T` is maximal among
acyclic subgraphs of `G`. -/
theorem spanningTree_iff_maximal_isAcyclic {V : Type*} {G T : SimpleGraph V} (hG : G.Connected)
    (hTG : T ≤ G) :
    T.IsTree ↔ Maximal (fun H : SimpleGraph V ↦ H ≤ G ∧ H.IsAcyclic) T :=
  (hG.maximal_le_isAcyclic_iff_isTree hTG).symm
/-- A simple graph is bipartite (`2`-colorable) iff every cycle in it has even length. -/
theorem isBipartite_iff_even_cycles {V : Type*} (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → Even p.length :=
  SimpleGraph.isBipartite_iff_forall_isCycle_even
end GraphBackground

/-! ### 2. Eventually Constant Maps and Pairs -/

section EventuallyConstantDefs

variable {X Y : Type*}

/-- A self-map `f : X → X` is *eventually constant* if some iterate `f^[k]` has image size `1`. -/
def IsEventuallyConstant (f : X → X) : Prop := ∃ k : ℕ, (Set.range f^[k]).ncard = 1
theorem isEventuallyConstant_def (f : X → X) :
    IsEventuallyConstant f = ∃ k : ℕ, (Set.range f^[k]).ncard = 1 := rfl
@[simp, grind =] theorem isEventuallyConstant_iff (f : X → X) :
    IsEventuallyConstant f ↔ ∃ k : ℕ, (Set.range f^[k]).ncard = 1 := Iff.rfl

/-- Any eventually constant map on `X` witnesses `Nonempty X`. -/
theorem IsEventuallyConstant.nonempty {f : X → X} (hf : IsEventuallyConstant f) : Nonempty X := by
  obtain ⟨k, hk⟩ := hf; obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp hk
  obtain ⟨x, _⟩ := (hx₀ ▸ Set.mem_singleton x₀ : x₀ ∈ Set.range f^[k]); exact ⟨x⟩

/-- `f` is eventually constant iff `f^[k] x = x₀` for all `x` for some `x₀` and `k`. -/
theorem isEventuallyConstant_iff_exists_const (f : X → X) :
    IsEventuallyConstant f ↔ ∃ x₀ : X, ∃ k : ℕ, ∀ x : X, f^[k] x = x₀ := by
  constructor
  · rintro ⟨k, hk⟩; obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp hk
    refine ⟨x₀, k, fun x ↦ ?_⟩
    have hx : f^[k] x ∈ Set.range f^[k] := Set.mem_range_self x
    rwa [hx₀, Set.mem_singleton_iff] at hx
  · rintro ⟨x₀, k, hk⟩; refine ⟨k, ?_⟩
    have hrange : Set.range f^[k] = {x₀} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ hx.symm.trans (hk x), fun hy ↦ ⟨x₀, (hk x₀).trans hy.symm⟩⟩
    rw [hrange, Set.ncard_singleton]

/-- An eventually constant map on `X` has a unique fixed point to which iterates collapse. -/
theorem IsEventuallyConstant.existsUnique_fixedPoint {f : X → X}
    (hf : IsEventuallyConstant f) :
    ∃! x₀ : X, f x₀ = x₀ ∧ ∃ k : ℕ, ∀ x : X, f^[k] x = x₀ := by
  obtain ⟨x₀, k, hk⟩ := (isEventuallyConstant_iff_exists_const f).mp hf
  have hfix : f x₀ = x₀ := by
    calc f x₀ = f (f^[k] x₀) := by rw [hk x₀]
      _ = f^[k + 1] x₀ := (Function.iterate_succ_apply' f k x₀).symm
      _ = f^[k] (f x₀) := Function.iterate_succ_apply f k x₀
      _ = x₀ := hk (f x₀)
  refine ⟨x₀, ⟨hfix, k, hk⟩, fun x₁ ⟨hfix₁, _, _⟩ ↦ ?_⟩
  exact (Function.iterate_fixed hfix₁ k).symm.trans (hk x₁)

/-- `(f, g)` is an *eventually constant pair* if `g ∘ f : X → X` is eventually constant. -/
def IsEventuallyConstantPair (f : X → Y) (g : Y → X) : Prop := IsEventuallyConstant (g ∘ f)
theorem isEventuallyConstantPair_def (f : X → Y) (g : Y → X) :
    IsEventuallyConstantPair f g = IsEventuallyConstant (g ∘ f) := rfl
@[simp, grind =] theorem isEventuallyConstantPair_iff (f : X → Y) (g : Y → X) :
    IsEventuallyConstantPair f g ↔ IsEventuallyConstant (g ∘ f) := Iff.rfl

private lemma semiconj_comp_iterate (f : X → Y) (g : Y → X) (k : ℕ) (x : X) :
    f ((g ∘ f)^[k] x) = (f ∘ g)^[k] (f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, Function.comp_apply, ih]

/-- Any eventually constant pair `(f, g)` witnesses `Nonempty X ∧ Nonempty Y`. -/
theorem IsEventuallyConstantPair.nonempty {f : X → Y} {g : Y → X}
    (h : IsEventuallyConstantPair f g) : Nonempty X ∧ Nonempty Y := by
  obtain ⟨x⟩ := IsEventuallyConstant.nonempty h; exact ⟨⟨x⟩, ⟨f x⟩⟩

/-- `(f, g)` is an eventually constant pair iff `f ∘ g` is eventually constant. -/
theorem isEventuallyConstantPair_iff_swap (f : X → Y) (g : Y → X) :
    IsEventuallyConstantPair f g ↔ IsEventuallyConstant (f ∘ g) := by
  rw [isEventuallyConstantPair_iff, isEventuallyConstant_iff_exists_const,
    isEventuallyConstant_iff_exists_const]
  constructor
  · rintro ⟨x₀, k, hk⟩; refine ⟨f x₀, k + 1, fun y ↦ ?_⟩
    rw [Function.iterate_succ_apply, Function.comp_apply, ← semiconj_comp_iterate f g k (g y),
      hk (g y)]
  · rintro ⟨y₀, k, hk⟩; refine ⟨g y₀, k + 1, fun x ↦ ?_⟩
    rw [Function.iterate_succ_apply, Function.comp_apply, ← semiconj_comp_iterate g f k (f x),
      hk (f x)]

/-- Symmetry of `IsEventuallyConstantPair` under swapping `(f, g)` and `(g, f)`. -/
theorem isEventuallyConstantPair_comm (f : X → Y) (g : Y → X) :
    IsEventuallyConstantPair f g ↔ IsEventuallyConstantPair g f :=
  isEventuallyConstantPair_iff_swap f g

/-- Unique absorbing final 2-cycle pair `(x₀, y₀) : X × Y` of an eventually constant pair. -/
theorem IsEventuallyConstantPair.existsUnique_final_pair
    {f : X → Y} {g : Y → X} (h : IsEventuallyConstantPair f g) :
    ∃! p : X × Y, f p.1 = p.2 ∧ g p.2 = p.1 ∧
      ∃ k : ℕ, (∀ x : X, (g ∘ f)^[k] x = p.1) ∧ (∀ y : Y, (f ∘ g)^[k] y = p.2) := by
  obtain ⟨x₀, ⟨hfix, k, hk⟩, huniq⟩ := IsEventuallyConstant.existsUnique_fixedPoint h
  have hkx : ∀ x : X, (g ∘ f)^[k + 1] x = x₀ := fun x ↦ by
    rw [Function.iterate_succ_apply', hk x, hfix]
  have hky : ∀ y : Y, (f ∘ g)^[k + 1] y = f x₀ := fun y ↦ by
    rw [Function.iterate_succ_apply, Function.comp_apply, ← semiconj_comp_iterate f g k (g y),
      hk (g y)]
  refine ⟨(x₀, f x₀), ⟨rfl, hfix, k + 1, hkx, hky⟩, ?_⟩
  rintro ⟨x₁, y₁⟩ ⟨hfx₁, hgy₁, m, hmx, _⟩
  have hx₁ : x₁ = x₀ := huniq x₁ ⟨by simp [Function.comp_apply, hfx₁, hgy₁], m, hmx⟩
  subst hx₁; exact Prod.ext rfl hfx₁.symm

/-- Equivariance of `IsEventuallyConstantPair` under permutations of `X` and `Y`. -/
theorem isEventuallyConstantPair_conj {f : X → Y} {g : Y → X} (σ : Equiv.Perm X)
    (τ : Equiv.Perm Y) :
    IsEventuallyConstantPair (τ ∘ f ∘ σ.symm) (σ ∘ g ∘ τ.symm) ↔
      IsEventuallyConstantPair f g := by
  have hcomp : (σ ∘ g ∘ τ.symm) ∘ (τ ∘ f ∘ σ.symm) = σ ∘ (g ∘ f) ∘ σ.symm := by
    ext x; simp [Function.comp_apply]
  have hiter : ∀ k : ℕ, (σ ∘ (g ∘ f) ∘ σ.symm)^[k] = σ ∘ (g ∘ f)^[k] ∘ σ.symm := by
    intro k; induction k with
    | zero => ext x; simp
    | succ k ih =>
      ext x
      simp only [Function.iterate_succ_apply', ih, Function.comp_apply, Equiv.symm_apply_apply]
  rw [isEventuallyConstantPair_iff, isEventuallyConstantPair_iff, hcomp,
    isEventuallyConstant_iff, isEventuallyConstant_iff]
  refine exists_congr fun k ↦ ?_; rw [hiter k]
  have hrange : Set.range (σ ∘ (g ∘ f)^[k] ∘ σ.symm) = σ '' Set.range (g ∘ f)^[k] := by
    ext z; simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨(g ∘ f)^[k] (σ.symm x), ⟨σ.symm x, rfl⟩, hx⟩, ?_⟩
    rintro ⟨w, ⟨u, rfl⟩, hw⟩; exact ⟨σ u, by simp [hw]⟩
  rw [hrange, Set.ncard_image_of_injective _ σ.injective]

/-- The unique final pair `(x₀, y₀)` of an eventually constant pair `(f, g)`. -/
noncomputable def finalPair {f : X → Y} {g : Y → X}
    (h : IsEventuallyConstantPair f g) : X × Y :=
  h.existsUnique_final_pair.choose

theorem finalPair_spec {f : X → Y} {g : Y → X}
    (h : IsEventuallyConstantPair f g) :
    f (finalPair h).1 = (finalPair h).2 ∧ g (finalPair h).2 = (finalPair h).1 ∧
      ∃ k : ℕ, (∀ x : X, (g ∘ f)^[k] x = (finalPair h).1) ∧
        (∀ y : Y, (f ∘ g)^[k] y = (finalPair h).2) :=
  h.existsUnique_final_pair.choose_spec.1

theorem finalPair_eq_iff {f : X → Y} {g : Y → X}
    (h : IsEventuallyConstantPair f g) (p : X × Y) :
    finalPair h = p ↔ f p.1 = p.2 ∧ g p.2 = p.1 := by
  constructor
  · rintro rfl; exact ⟨(finalPair_spec h).1, (finalPair_spec h).2.1⟩
  · rintro ⟨hfp, hgp⟩; obtain ⟨_, _, k, hkx, _⟩ := finalPair_spec h
    have hfix_x : ∀ m : ℕ, (g ∘ f)^[m] p.1 = p.1 :=
      Function.iterate_fixed (by simp [Function.comp_apply, hfp, hgp])
    have hx : p.1 = (finalPair h).1 := (hfix_x k).symm.trans (hkx p.1)
    exact (Prod.ext hx (hfp.symm.trans (hx ▸ (finalPair_spec h).1))).symm

/-- Predicate asserting that `(f, g)` is an eventually constant pair with final 2-cycle pair `p`. -/
def HasFinalPair (fg : (X → Y) × (Y → X)) (p : X × Y) : Prop :=
  IsEventuallyConstantPair fg.1 fg.2 ∧ fg.1 p.1 = p.2 ∧ fg.2 p.2 = p.1

theorem hasFinalPair_iff (fg : (X → Y) × (Y → X)) (p : X × Y) :
    HasFinalPair fg p ↔ ∃ h : IsEventuallyConstantPair fg.1 fg.2, finalPair h = p := by
  refine ⟨fun ⟨h, hf, hg⟩ ↦ ⟨h, (finalPair_eq_iff h p).mpr ⟨hf, hg⟩⟩, ?_⟩
  rintro ⟨h, hp⟩; exact ⟨h, (finalPair_eq_iff h p).mp hp⟩

/-- All fibers of `finalPair` over `X × Y` are canonically in bijection via `Equiv.swap`. -/
noncomputable def eventuallyConstantPairFiberEquiv (p q : X × Y) :
    {fg : (X → Y) × (Y → X) // HasFinalPair fg p} ≃
    {fg : (X → Y) × (Y → X) // HasFinalPair fg q} := by
  classical
  let σ : Equiv.Perm X := Equiv.swap p.1 q.1; let τ : Equiv.Perm Y := Equiv.swap p.2 q.2
  refine
    { toFun := fun ⟨⟨f, g⟩, h, hfp, hgp⟩ ↦
        ⟨(τ ∘ f ∘ σ.symm, σ ∘ g ∘ τ.symm), (isEventuallyConstantPair_conj σ τ).mpr h,
          by dsimp [σ, τ]; rw [Equiv.swap_apply_right, show f p.1 = p.2 from hfp,
            Equiv.swap_apply_left],
          by dsimp [σ, τ]; rw [Equiv.swap_apply_right, show g p.2 = p.1 from hgp,
            Equiv.swap_apply_left]⟩
      invFun := fun ⟨⟨f, g⟩, h, hfq, hgq⟩ ↦
        ⟨(τ.symm ∘ f ∘ σ, σ.symm ∘ g ∘ τ),
          by simpa using (isEventuallyConstantPair_conj σ.symm τ.symm).mpr h,
          by dsimp [σ, τ]; rw [Equiv.swap_apply_left, show f q.1 = q.2 from hfq,
            Equiv.swap_apply_right],
          by dsimp [σ, τ]; rw [Equiv.swap_apply_left, show g q.2 = q.1 from hgq,
            Equiv.swap_apply_right]⟩
      left_inv := by rintro ⟨⟨f, g⟩, _⟩; exact Subtype.ext (by ext x <;> simp)
      right_inv := by rintro ⟨⟨f, g⟩, _⟩; exact Subtype.ext (by ext x <;> simp) }

/-- The count of eventually constant pairs is divisible by `Nat.card X * Nat.card Y`. -/
theorem card_mul_dvd_natCard_eventuallyConstantPairs [Finite X] [Finite Y] :
    Nat.card X * Nat.card Y ∣
      Nat.card {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  by_cases hne : Nonempty X ∧ Nonempty Y
  · obtain ⟨⟨x₀⟩, ⟨y₀⟩⟩ := hne
    let P := {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2}
    let proj : P → X × Y := fun fg ↦ finalPair fg.2
    have hfib : ∀ p : X × Y,
        {fg : P // proj fg = p} ≃ {fg : (X → Y) × (Y → X) // HasFinalPair fg p} := fun p ↦
      { toFun := fun ⟨⟨fg, h⟩, hp⟩ ↦ ⟨fg, (hasFinalPair_iff fg p).mpr ⟨h, hp⟩⟩
        invFun := fun ⟨fg, hp⟩ ↦ let h := (hasFinalPair_iff fg p).mp hp; ⟨⟨fg, h.1⟩, h.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcard_eq : ∀ p : X × Y,
        Nat.card {fg : P // proj fg = p} = Nat.card {fg : P // proj fg = (x₀, y₀)} := fun p ↦ by
      rw [Nat.card_congr (hfib p), Nat.card_congr (hfib (x₀, y₀))]
      exact Nat.card_congr (eventuallyConstantPairFiberEquiv p (x₀, y₀))
    have htot :
        Nat.card P = (Nat.card X * Nat.card Y) * Nat.card {fg : P // proj fg = (x₀, y₀)} := by
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
      simp_rw [hcard_eq]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        Nat.card_prod]
    exact ⟨Nat.card {fg : P // proj fg = (x₀, y₀)}, htot⟩
  · have _ : IsEmpty {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2} :=
      ⟨fun ⟨_, h⟩ ↦ hne h.nonempty⟩
    rw [Nat.card_of_isEmpty (α := {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2})]
    exact dvd_zero _

end EventuallyConstantDefs

/-! ### 3. Cayley's Formula and Spanning Trees of Complete Bipartite Graphs -/

section CompleteBipartiteSpanningTrees

/-- **Cayley's formula**: `m ^ (m - 2)` unrooted labeled trees on finite nonempty `X`. -/
theorem natCard_unrootedTrees (X : Type*) [Finite X] [Nonempty X] :
    Nat.card {T : SimpleGraph X // T.IsTree} = (Nat.card X) ^ (Nat.card X - 2) :=
  SimpleGraph.natCard_isTree X

private lemma det_scalar_sub_allOnes {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (a c : ℚ) (ha : a ≠ 0) :
    (a • (1 : Matrix ι ι ℚ) - Matrix.of (fun _ _ : ι ↦ c)).det =
      a ^ (Fintype.card ι - 1) * (a - (Fintype.card ι : ℚ) * c) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hEq : a • (1 : Matrix ι ι ℚ) - Matrix.of (fun _ _ : ι ↦ c) =
      a • ((1 : Matrix ι ι ℚ) +
        Matrix.replicateCol Unit (fun _ : ι ↦ -(c / a)) *
          Matrix.replicateRow Unit (fun _ : ι ↦ (1 : ℚ))) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, smul_eq_mul]
    split_ifs <;> field_simp [ha] <;> ring
  rw [hEq, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : (fun _ : ι ↦ (1 : ℚ)) ⬝ᵥ (fun _ : ι ↦ -(c / a)) =
      -((Fintype.card ι : ℚ) * (c / a)) := by
    simp [dotProduct, Finset.sum_const, nsmul_eq_mul]
  rw [hdot]
  have hexp : Fintype.card ι = (Fintype.card ι - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  conv_lhs => rw [hexp]
  rw [pow_succ]; field_simp [ha]; rw [← hexp]; ring

/-- The number of spanning trees in `completeBipartiteGraph X Y` on finite nonempty `X` and `Y`
is `m ^ (n - 1) * n ^ (m - 1)`. -/
theorem natCard_spanningTree_completeBipartiteGraph (X Y : Type*) [Finite X] [Nonempty X]
    [Finite Y] [Nonempty Y] :
    Nat.card (completeBipartiteGraph X Y).SpanningTree =
      (Nat.card X) ^ (Nat.card Y - 1) * (Nat.card Y) ^ (Nat.card X - 1) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let eSum : (X ⊕ Y) ≃ Fin (Fintype.card (X ⊕ Y)) := Fintype.equivFin (X ⊕ Y)
  let _ : LinearOrder (X ⊕ Y) := LinearOrder.lift' eSum eSum.injective
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let G := completeBipartiteGraph X Y; let r₀ : X ⊕ Y := Sum.inl x₀
  let w : (X ⊕ Y) → (X ⊕ Y) → ℚ := fun _ _ ↦ 1
  let L : Matrix (X ⊕ Y) (X ⊕ Y) ℚ := SimpleGraph.weightedLapMatrix G w
  have hadj : L.adjugate r₀ r₀ = (Nat.card G.SpanningTree : ℚ) := by
    rw [SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree G (fun _ _ ↦ rfl) r₀ r₀]
    have h1 : ∀ F : G.SpanningTree,
        (∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight w e) = 1 := fun F ↦
      Finset.prod_eq_one fun e _ ↦ by simp [SimpleGraph.sym2Weight_def, w]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
  let X' := {x : X // x ≠ x₀}
  have hcardX' : Fintype.card X' = Fintype.card X - 1 := by
    rw [Fintype.card_subtype_compl]
    have : Fintype.card {x : X // x = x₀} = 1 := Fintype.card_unique; omega
  let emb : (X' ⊕ Y) ↪ (X ⊕ Y) :=
    { toFun := Sum.elim (fun x ↦ Sum.inl x.1) Sum.inr
      inj' := by
        rintro (x₁ | y₁) (x₂ | y₂) h
        · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
        · exact (Sum.inl_ne_inr h).elim
        · exact (Sum.inr_ne_inl h).elim
        · exact congrArg Sum.inr (Sum.inr.inj h) }
  let equivCompl : (X' ⊕ Y) ≃ {v : X ⊕ Y // v ≠ r₀} :=
    { toFun := fun z ↦ ⟨emb z, by
        rcases z with x | y; · exact fun h ↦ x.2 (Sum.inl.inj h)
        · exact Sum.inr_ne_inl⟩
      invFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | Sum.inl x, hv => Sum.inl ⟨x, fun hx ↦ hv (congrArg Sum.inl hx)⟩
        | Sum.inr y, _ => Sum.inr y
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by cases v <;> rfl }
  have hbij : Function.Bijective (fun i : Fin (Fintype.card (X ⊕ Y) - 1) ↦
      (⟨SimpleGraph.eraseOrderEmb r₀ i, SimpleGraph.eraseOrderEmb_ne r₀ i⟩ :
        {v : X ⊕ Y // v ≠ r₀})) := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · injection hij with hij'; exact (SimpleGraph.eraseOrderEmb r₀).injective hij'
    · have himg := congrArg (fun s : Finset (X ⊕ Y) ↦ (s : Set (X ⊕ Y)))
        (SimpleGraph.image_eraseOrderEmb r₀)
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_erase] at himg
      have hv' : v ∈ Set.range (SimpleGraph.eraseOrderEmb r₀) := by
        rw [himg]; exact Set.mem_sdiff_singleton.mpr ⟨Set.mem_univ v, hv⟩
      obtain ⟨i, hi⟩ := hv'; exact ⟨i, Subtype.ext hi⟩
  let φ : Fin (Fintype.card (X ⊕ Y) - 1) ≃ (X' ⊕ Y) :=
    (Equiv.ofBijective _ hbij).trans equivCompl.symm
  have hadj_det : L.adjugate r₀ r₀ = (L.submatrix emb emb).det := by
    have hminor := SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate L r₀ r₀
    rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hminor
    have hsub_eq : L.submatrix (SimpleGraph.eraseOrderEmb r₀) (SimpleGraph.eraseOrderEmb r₀) =
        (L.submatrix emb emb).submatrix φ φ := by
      ext i j
      have hi : emb (φ i) = SimpleGraph.eraseOrderEmb r₀ i :=
        congrArg Subtype.val (equivCompl.apply_symm_apply _)
      have hj : emb (φ j) = SimpleGraph.eraseOrderEmb r₀ j :=
        congrArg Subtype.val (equivCompl.apply_symm_apply _)
      simp [hi, hj]
    rw [hsub_eq, Matrix.det_submatrix_equiv_self] at hminor
    convert hminor.symm
  let m : ℕ := Fintype.card X; let n : ℕ := Fintype.card Y
  have hm_pos : 0 < m := Fintype.card_pos; have hn_pos : 0 < n := Fintype.card_pos
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let A : Matrix X' X' ℚ := (n : ℚ) • 1; let B : Matrix X' Y ℚ := Matrix.of fun _ _ ↦ -1
  let C : Matrix Y X' ℚ := Matrix.of fun _ _ ↦ -1; let D : Matrix Y Y ℚ := (m : ℚ) • 1
  have hblocks : L.submatrix emb emb = Matrix.fromBlocks A B C D := by
    ext i j; rcases i with x₁ | y₁ <;> rcases j with x₂ | y₂
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      change G.weightedLapMatrix w (.inl x₁.1) (.inl x₂.1) = A x₁ x₂
      by_cases hx : x₁ = x₂
      · subst hx; rw [SimpleGraph.weightedLapMatrix_apply_same, Fintype.sum_sum_type]
        simp [w, A, G, n]
      · have hne : (Sum.inl x₁.1 : X ⊕ Y) ≠ Sum.inl x₂.1 := fun h ↦ hx (Subtype.ext (Sum.inl.inj h))
        rw [SimpleGraph.weightedLapMatrix_apply_of_not_adj G w hne (by simp [G])]
        simp [A, Matrix.one_apply_ne hx]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply]
      change G.weightedLapMatrix w (.inl x₁.1) (.inr y₂) = -1
      exact SimpleGraph.weightedLapMatrix_apply_of_adj G w (by simp [G])
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, C, Matrix.of_apply]
      change G.weightedLapMatrix w (.inr y₁) (.inl x₂.1) = -1
      exact SimpleGraph.weightedLapMatrix_apply_of_adj G w (by simp [G])
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      change G.weightedLapMatrix w (.inr y₁) (.inr y₂) = D y₁ y₂
      by_cases hy : y₁ = y₂
      · subst hy; rw [SimpleGraph.weightedLapMatrix_apply_same, Fintype.sum_sum_type]
        simp [w, D, G, m]
      · have hne : (Sum.inr y₁ : X ⊕ Y) ≠ Sum.inr y₂ := fun h ↦ hy (Sum.inr.inj h)
        rw [SimpleGraph.weightedLapMatrix_apply_of_not_adj G w hne (by simp [G])]
        simp [D, Matrix.one_apply_ne hy]
  let invD : Invertible D :=
    { invOf := (m : ℚ)⁻¹ • 1
      invOf_mul_self := by
        ext i j; simp [D, Matrix.mul_apply, Matrix.one_apply, inv_mul_cancel₀ hm_q]
      mul_invOf_self := by
        ext i j; simp [D, Matrix.mul_apply, Matrix.one_apply, mul_inv_cancel₀ hm_q] }
  have hschur_eq : A - B * ⅟D * C =
      (n : ℚ) • (1 : Matrix X' X' ℚ) - Matrix.of (fun _ _ : X' ↦ (n : ℚ) / (m : ℚ)) := by
    ext i j
    have hprod : (B * ⅟D * C) i j = (n : ℚ) / (m : ℚ) := by
      change (B * ((m : ℚ)⁻¹ • (1 : Matrix Y Y ℚ)) * C) i j = (n : ℚ) / (m : ℚ)
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
      simp [B, C, n, div_eq_mul_inv, mul_comm]
    simp only [Matrix.sub_apply, hprod, A, Matrix.of_apply]
  have hdet_calc : (Matrix.fromBlocks A B C D).det =
      ((m ^ (n - 1) * n ^ (m - 1) : ℕ) : ℚ) := by
    have hdetD : D.det = (m : ℚ) ^ n := by simp [D, n]
    rw [Matrix.det_fromBlocks₂₂, hschur_eq, hdetD]
    by_cases hm1 : m = 1
    · have _ : IsEmpty X' := Fintype.card_eq_zero_iff.mp (by omega); simp [hm1]
    · have hm2 : 2 ≤ m := by omega
      have _ : Nonempty X' := Fintype.card_pos_iff.mp (by omega)
      rw [det_scalar_sub_allOnes (n : ℚ) ((n : ℚ) / (m : ℚ)) hn_q, hcardX']
      have hexp_n : (n : ℚ) ^ (m - 1 - 1) * ((n : ℚ) - ((m - 1 : ℕ) : ℚ) * ((n : ℚ) / (m : ℚ))) =
          (n : ℚ) ^ (m - 1) / (m : ℚ) := by
        have hm1_cast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by rw [Nat.cast_sub hm_pos]; simp
        have hstep : (n : ℚ) - ((m : ℚ) - 1) * ((n : ℚ) / (m : ℚ)) = (n : ℚ) / (m : ℚ) := by
          field_simp [hm_q]; ring
        rw [hm1_cast, hstep, mul_div_assoc', ← pow_succ, show m - 1 - 1 + 1 = m - 1 by omega]
      rw [hexp_n]
      have hmpow : (m : ℚ) ^ n = (m : ℚ) ^ (n - 1) * (m : ℚ) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hmpow, mul_assoc, mul_div_cancel₀ _ hm_q]; push_cast; ring
  have hfinal_q : (Nat.card G.SpanningTree : ℚ) = ((m ^ (n - 1) * n ^ (m - 1) : ℕ) : ℚ) := by
    rw [← hadj, hadj_det, hblocks, hdet_calc]
  simpa [G, m, n, Nat.card_eq_fintype_card] using Nat.cast_injective (R := ℚ) hfinal_q

end CompleteBipartiteSpanningTrees

/-! ### 4. Oriented Bipartite Graphs, Pointed Spanning Trees, and Main Enumeration -/

section Enumeration

variable {X Y : Type*}

/-- The oriented bipartite graph `G(f, g) : Digraph (X ⊕ Y)` associated to `(f, g)`. -/
def pairDigraph (f : X → Y) (g : Y → X) : Digraph (X ⊕ Y) where
  Adj
    | .inl x, .inr y => y = f x
    | .inr y, .inl x => x = g y
    | _, _ => False

theorem pairDigraph_def (f : X → Y) (g : Y → X) (u v : X ⊕ Y) :
    (pairDigraph f g).Adj u v ↔
      match u, v with
      | .inl x, .inr y => y = f x
      | .inr y, .inl x => x = g y
      | _, _ => False := Iff.rfl

@[simp, grind =] theorem pairDigraph_adj_inl_inr (f : X → Y) (g : Y → X) (x : X) (y : Y) :
    (pairDigraph f g).Adj (Sum.inl x) (Sum.inr y) ↔ y = f x := Iff.rfl
@[simp, grind =] theorem pairDigraph_adj_inr_inl (f : X → Y) (g : Y → X) (y : Y) (x : X) :
    (pairDigraph f g).Adj (Sum.inr y) (Sum.inl x) ↔ x = g y := Iff.rfl
@[simp] theorem not_pairDigraph_adj_inl_inl (f : X → Y) (g : Y → X) (x₁ x₂ : X) :
    ¬(pairDigraph f g).Adj (Sum.inl x₁) (Sum.inl x₂) := id
@[simp] theorem not_pairDigraph_adj_inr_inr (f : X → Y) (g : Y → X) (y₁ y₂ : Y) :
    ¬(pairDigraph f g).Adj (Sum.inr y₁) (Sum.inr y₂) := id

/-- `pairDigraph f g` is a spanning subdigraph of `Digraph.completeBipartiteGraph X Y`. -/
theorem pairDigraph_le_completeBipartiteGraph (f : X → Y) (g : Y → X) :
    pairDigraph f g ≤ Digraph.completeBipartiteGraph X Y := by
  rintro (x | y) (x' | y') h <;> simp at h ⊢

/-- `pairDigraph f g` is loopless. -/
theorem isLoopless_pairDigraph (f : X → Y) (g : Y → X) : (pairDigraph f g).IsLoopless := by
  rintro (x | y) h <;> exact h

/-- `D : Digraph (X ⊕ Y)` is a *functional bipartite digraph* if all arcs cross between `X` and `Y`
and every vertex has a unique outgoing arc. -/
def IsFunctionalBipartiteDigraph (D : Digraph (X ⊕ Y)) : Prop :=
  D ≤ Digraph.completeBipartiteGraph X Y ∧ ∀ u : X ⊕ Y, ∃! v : X ⊕ Y, D.Adj u v

theorem isFunctionalBipartiteDigraph_def (D : Digraph (X ⊕ Y)) :
    IsFunctionalBipartiteDigraph D =
      (D ≤ Digraph.completeBipartiteGraph X Y ∧ ∀ u : X ⊕ Y, ∃! v : X ⊕ Y, D.Adj u v) := rfl

@[simp, grind =] theorem isFunctionalBipartiteDigraph_iff {D : Digraph (X ⊕ Y)} :
    IsFunctionalBipartiteDigraph D ↔
      D ≤ Digraph.completeBipartiteGraph X Y ∧ ∀ u : X ⊕ Y, ∃! v : X ⊕ Y, D.Adj u v := Iff.rfl

/-- Every `pairDigraph f g` is a functional bipartite digraph. -/
theorem isFunctionalBipartiteDigraph_pairDigraph (f : X → Y) (g : Y → X) :
    IsFunctionalBipartiteDigraph (pairDigraph f g) := by
  refine ⟨pairDigraph_le_completeBipartiteGraph f g, fun u ↦ ?_⟩
  rcases u with x | y
  · refine ⟨.inr (f x), rfl, fun v h ↦ ?_⟩
    rcases v with _ | _ <;> [exact h.elim; exact congrArg _ h]
  · refine ⟨.inl (g y), rfl, fun v h ↦ ?_⟩
    rcases v with _ | _ <;> [exact congrArg _ h; exact h.elim]

/-- Every left vertex in a functional bipartite digraph has a unique right out-neighbor. -/
theorem existsUnique_adj_inl_of_functional {D : Digraph (X ⊕ Y)}
    (hD : IsFunctionalBipartiteDigraph D) (x : X) : ∃! y : Y, D.Adj (.inl x) (.inr y) := by
  obtain ⟨v, hv, huniq⟩ := hD.2 (.inl x); have hK := hD.1 hv
  rcases v with x' | y; · simp at hK
  · exact ⟨y, hv, fun y' hy' ↦ Sum.inr.inj (huniq (.inr y') hy')⟩
/-- Every right vertex in a functional bipartite digraph has a unique left out-neighbor. -/
theorem existsUnique_adj_inr_of_functional {D : Digraph (X ⊕ Y)}
    (hD : IsFunctionalBipartiteDigraph D) (y : Y) : ∃! x : X, D.Adj (.inr y) (.inl x) := by
  obtain ⟨u, hu, huniq⟩ := hD.2 (.inr y); have hK := hD.1 hu
  rcases u with x | y'; · exact ⟨x, hu, fun x' hx' ↦ Sum.inl.inj (huniq (.inl x') hx')⟩
  · simp at hK

/-- Canonical bijection between pairs `(f, g)` and functional bipartite digraphs on `(X, Y)`. -/
noncomputable def pairEquivFunctionalBipartiteDigraph :
    ((X → Y) × (Y → X)) ≃ {D : Digraph (X ⊕ Y) // IsFunctionalBipartiteDigraph D} where
  toFun fg := ⟨pairDigraph fg.1 fg.2, isFunctionalBipartiteDigraph_pairDigraph fg.1 fg.2⟩
  invFun D := (fun x ↦ (existsUnique_adj_inl_of_functional D.2 x).choose,
    fun y ↦ (existsUnique_adj_inr_of_functional D.2 y).choose)
  left_inv := by
    rintro ⟨f, g⟩; ext x
    · exact ((existsUnique_adj_inl_of_functional
        (isFunctionalBipartiteDigraph_pairDigraph f g) x).choose_spec.1 : _ = f x)
    · exact ((existsUnique_adj_inr_of_functional
        (isFunctionalBipartiteDigraph_pairDigraph f g) x).choose_spec.1 : _ = g x)
  right_inv := by
    rintro ⟨D, hD⟩; ext u v; rcases u with x | y <;> rcases v with x' | y'
    · exact ⟨False.elim, fun h ↦ by have := hD.1 h; simp at this⟩
    · have hw := (existsUnique_adj_inl_of_functional hD x).choose_spec
      exact ⟨fun hy ↦ hy ▸ hw.1, fun hadj ↦ hw.2 y' hadj⟩
    · have hw := (existsUnique_adj_inr_of_functional hD y).choose_spec
      exact ⟨fun hx ↦ hx ▸ hw.1, fun hadj ↦ hw.2 x' hadj⟩
    · exact ⟨False.elim, fun h ↦ by have := hD.1 h; simp at this⟩

@[simp] theorem pairEquivFunctionalBipartiteDigraph_apply (fg : (X → Y) × (Y → X)) :
    (pairEquivFunctionalBipartiteDigraph fg).1 = pairDigraph fg.1 fg.2 := rfl

/-- Every directed cycle in a bipartite digraph `D ≤ Digraph.completeBipartiteGraph X Y` has even
length. -/
theorem even_length_isDirectedCycle_of_le_completeBipartite {D : Digraph (X ⊕ Y)}
    (hD : D ≤ Digraph.completeBipartiteGraph X Y) {C : List (X ⊕ Y)} (hC : D.IsDirectedCycle C) :
    Even C.length := by
  have hstep : ∀ u v : X ⊕ Y, D.Adj u v → u.isLeft = !v.isLeft := fun u v huv ↦ by
    have h := hD huv; cases u <;> cases v <;> simp at h ⊢
  have hparity : ∀ i : ℕ, (hi : i < C.length) →
      (C[i]'hi).isLeft = if Even i then (C[0]'(hC.isDirectedPath.length_pos)).isLeft
        else !(C[0]'(hC.isDirectedPath.length_pos)).isLeft := by
    intro i; induction i with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have hs := hstep _ _ (List.isChain_iff_getElem.mp hC.isChain k (by omega))
      rw [ih (by omega)] at hs
      have hev : Even (k + 1) ↔ ¬Even k := by simp [Nat.even_add_one]
      by_cases hek : Even k <;> simp only [hev, hek, not_true_eq_false, not_false_eq_true,
        ↓reduceIte] at hs ⊢ <;>
        cases hb : (C[0]'(hC.isDirectedPath.length_pos)).isLeft <;>
          cases hbk : (C[k + 1]'hk).isLeft <;> simp_all
  have hlen_pos : 0 < C.length := hC.isDirectedPath.length_pos
  have hlast_adj : D.Adj (C[C.length - 1]'(by omega)) (C[0]'hlen_pos) := by
    have h := hC.adj_getLast_head; rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero] at h
  have hlast_side := hstep _ _ hlast_adj
  rw [hparity (C.length - 1) (by omega)] at hlast_side
  by_contra hnot_even
  have hev_pred : Even (C.length - 1) := by
    rw [Nat.not_even_iff_odd] at hnot_even; obtain ⟨m, hm⟩ := hnot_even; exact ⟨m, by omega⟩
  simp only [hev_pred, ↓reduceIte] at hlast_side
  cases hb : (C[0]'hlen_pos).isLeft <;> simp [hb] at hlast_side

/-- `D : Digraph (X ⊕ Y)` has a *unique directed 2-cycle and no other directed cycles* if there is a
unique pair `(x₀, y₀)` with `inl x₀ ↔ inr y₀` and every directed cycle is `[inl x₀, inr y₀]` or
`[inr y₀, inl x₀]`. -/
def HasUniqueTwoCycleNoOtherCycles (D : Digraph (X ⊕ Y)) : Prop :=
  ∃! p : X × Y, D.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ D.Adj (Sum.inr p.2) (Sum.inl p.1) ∧
    ∀ C : List (X ⊕ Y), D.IsDirectedCycle C →
      C = [Sum.inl p.1, Sum.inr p.2] ∨ C = [Sum.inr p.2, Sum.inl p.1]

theorem hasUniqueTwoCycleNoOtherCycles_def (D : Digraph (X ⊕ Y)) :
    HasUniqueTwoCycleNoOtherCycles D =
      ∃! p : X × Y, D.Adj (Sum.inl p.1) (Sum.inr p.2) ∧ D.Adj (Sum.inr p.2) (Sum.inl p.1) ∧
        ∀ C : List (X ⊕ Y), D.IsDirectedCycle C →
          C = [Sum.inl p.1, Sum.inr p.2] ∨ C = [Sum.inr p.2, Sum.inl p.1] := rfl

private def nextVert (f : X → Y) (g : Y → X) : X ⊕ Y → X ⊕ Y
  | .inl x => .inr (f x)
  | .inr y => .inl (g y)

private lemma pairDigraph_adj_iff_nextVert (f : X → Y) (g : Y → X) (u v : X ⊕ Y) :
    (pairDigraph f g).Adj u v ↔ v = nextVert f g u := by
  cases u <;> cases v <;> simp [nextVert, eq_comm]

private lemma nextVert_iterate_two (f : X → Y) (g : Y → X) :
    ∀ (k : ℕ) (u : X ⊕ Y), (nextVert f g)^[2 * k] u =
      match u with
      | .inl x => .inl ((g ∘ f)^[k] x)
      | .inr y => .inr ((f ∘ g)^[k] y) := by
  intro k; induction k with
  | zero => intro u; cases u <;> rfl
  | succ k ih =>
    intro u; rw [Nat.mul_succ, Function.iterate_add_apply, ih]
    cases u <;> simp [nextVert, Function.iterate_succ_apply]

private lemma isDirectedCycle_getElem_nextVert {f : X → Y} {g : Y → X} {C : List (X ⊕ Y)}
    (hC : (pairDigraph f g).IsDirectedCycle C) :
    ∀ m : ℕ, (nextVert f g)^[m] (C[0]'(hC.isDirectedPath.length_pos)) =
      C[m % C.length]'(Nat.mod_lt _ hC.isDirectedPath.length_pos) := by
  have hlen_pos : 0 < C.length := hC.isDirectedPath.length_pos
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hr : m % C.length < C.length := Nat.mod_lt m hlen_pos
    have hdiv := Nat.div_add_mod m C.length
    by_cases hlast : m % C.length + 1 < C.length
    · have hadj := List.isChain_iff_getElem.mp hC.isChain (m % C.length) (by omega)
      rw [pairDigraph_adj_iff_nextVert] at hadj
      have hmod : (m + 1) % C.length = m % C.length + 1 := by
        rw [show m + 1 = C.length * (m / C.length) + (m % C.length + 1) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hlast]
      rw [← hadj]; simp [hmod]
    · have hreq : m % C.length = C.length - 1 := by omega
      have hadj : (pairDigraph f g).Adj (C[C.length - 1]'(by omega)) (C[0]'hlen_pos) := by
        have h := hC.adj_getLast_head; rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero] at h
      rw [pairDigraph_adj_iff_nextVert] at hadj
      have hmod : (m + 1) % C.length = 0 := by
        have hm1 : m + 1 = C.length * (m / C.length + 1) := by
          calc m + 1 = C.length * (m / C.length) + m % C.length + 1 := by rw [hdiv]
            _ = C.length * (m / C.length + 1) := by
              rw [hreq, Nat.mul_add, mul_one, add_assoc, Nat.sub_add_cancel hlen_pos]
        rw [hm1, Nat.mul_mod_right]
      have h_eq : C[m % C.length]'hr = C[C.length - 1]'(by omega) := by simp only [hreq]
      rw [h_eq, ← hadj]; simp [hmod]

private lemma exists_isDirectedCycle_of_periodic {V : Type*} (next : V → V) (D : Digraph V)
    (hadj : ∀ u v, D.Adj u v ↔ v = next u) (u₀ : V) {p : ℕ} (hp : 0 < p)
    (hper : next^[p] u₀ = u₀) :
    ∃ C : List V, D.IsDirectedCycle C ∧ u₀ ∈ C := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ next^[d] u₀ = u₀ := ⟨p, hp, hper⟩
  let d := Nat.find hex
  have hd_pos : 0 < d := (Nat.find_spec hex).1
  have hd_per : next^[d] u₀ = u₀ := (Nat.find_spec hex).2
  let C : List V := (List.range d).map (fun i ↦ next^[i] u₀)
  have hlen : C.length = d := by simp [C]
  have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnd : C.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij; rw [List.mem_range] at hi hj; by_contra hne_ij
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hne_ij) (by omega)
    have happly := congrArg (next^[d - j]) hij
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show d - j + j = d by omega, hd_per] at happly
    exact Nat.find_min hex (by omega : d - j + i < d) ⟨by omega, happly⟩
  have hchain : C.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [C, List.getElem_map, List.getElem_range, hadj, Function.iterate_succ_apply']
  have hclose : D.Adj (C.getLast hne) (C.head hne) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [C, List.getElem_map, List.getElem_range, hlen, hadj, Function.iterate_zero_apply]
    rw [← Function.iterate_succ_apply' next (d - 1) u₀, show (d - 1).succ = d by omega, hd_per]
  exact ⟨C, ⟨hne, hnd, hchain, hclose⟩, List.mem_map.mpr ⟨0, List.mem_range.mpr hd_pos, rfl⟩⟩

/-- `(f, g)` is an eventually constant pair iff `pairDigraph f g` has a unique directed 2-cycle and
no other directed cycles. -/
theorem isEventuallyConstantPair_iff_uniqueTwoCycle [Finite X] [Finite Y] (f : X → Y) (g : Y → X) :
    IsEventuallyConstantPair f g ↔ HasUniqueTwoCycleNoOtherCycles (pairDigraph f g) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  constructor
  · intro h
    obtain ⟨⟨x₀, y₀⟩, ⟨hfx₀, hgy₀, k, hkx, hky⟩, _⟩ := h.existsUnique_final_pair
    have hall : ∀ C : List (X ⊕ Y), (pairDigraph f g).IsDirectedCycle C →
        C = [Sum.inl x₀, Sum.inr y₀] ∨ C = [Sum.inr y₀, Sum.inl x₀] := by
      intro C hC
      obtain ⟨t, ht⟩ := even_length_isDirectedCycle_of_le_completeBipartite
        (pairDigraph_le_completeBipartiteGraph f g) hC
      have ht_pos : 0 < t := by have := hC.isDirectedPath.length_pos; omega
      have hmem_pair : ∀ u ∈ C, u = Sum.inl x₀ ∨ u = Sum.inr y₀ := by
        intro u hu; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
        let C' := C.rotate idx
        have hC' : (pairDigraph f g).IsDirectedCycle C' := hC.rotate idx
        have h0 : C'[0]'(by simpa [C'] using hC.isDirectedPath.length_pos) = C[idx]'hidx := by
          simp [C', List.getElem_rotate, Nat.mod_eq_of_lt hidx]
        have hper := isDirectedCycle_getElem_nextVert hC' (C'.length * (k + 1))
        simp only [Nat.mul_mod_right, h0] at hper
        have h2 : C'.length * (k + 1) = 2 * (t * (k + 1)) := by rw [List.length_rotate, ht]; ring
        rw [h2, nextVert_iterate_two] at hper
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by nlinarith : k ≤ t * (k + 1))
        rcases hval : C[idx]'hidx with x | y
        · rw [hval] at hper; left; apply congrArg Sum.inl
          have hx : (g ∘ f)^[t * (k + 1)] x = x₀ := by
            rw [hd, add_comm, Function.iterate_add_apply, hkx x]
            exact Function.iterate_fixed (by simp [Function.comp_apply, hfx₀, hgy₀]) d
          exact (Sum.inl.inj hper).symm.trans hx
        · rw [hval] at hper; right; apply congrArg Sum.inr
          have hy : (f ∘ g)^[t * (k + 1)] y = y₀ := by
            rw [hd, add_comm, Function.iterate_add_apply, hky y]
            exact Function.iterate_fixed (by simp [Function.comp_apply, hfx₀, hgy₀]) d
          exact (Sum.inr.inj hper).symm.trans hy
      have hlen_le : C.length ≤ 2 := by
        have hsub : C.toFinset ⊆ ({Sum.inl x₀, Sum.inr y₀} : Finset (X ⊕ Y)) := fun u hu ↦ by
          rcases hmem_pair u (List.mem_toFinset.mp hu) with rfl | rfl <;> simp
        calc C.length = C.toFinset.card := (List.toFinset_card_of_nodup hC.nodup).symm
          _ ≤ ({Sum.inl x₀, Sum.inr y₀} : Finset (X ⊕ Y)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      have hlen2 : C.length = 2 := by
        have := hC.two_le_length_of_isLoopless (isLoopless_pairDigraph f g); omega
      rcases C with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at hlen2
      rcases hmem_pair u (by simp) with rfl | rfl <;> rcases hmem_pair v (by simp) with rfl | rfl
      · exact absurd (by simp) (List.nodup_cons.mp hC.nodup).1
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (by simp) (List.nodup_cons.mp hC.nodup).1
    refine ⟨(x₀, y₀), ⟨hfx₀.symm, hgy₀.symm, hall⟩, ?_⟩
    rintro ⟨x₁, y₁⟩ ⟨hfx₁, hgy₁, _⟩
    have hC₁ : (pairDigraph f g).IsDirectedCycle [Sum.inl x₁, Sum.inr y₁] :=
      ⟨by simp, by simp, by simp [hfx₁], by simp [hgy₁]⟩
    rcases hall _ hC₁ with heq | heq
    · injection heq with h1 h2; injection h2 with h2' _
      exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2')
    · injection heq with h1 _; exact (Sum.inl_ne_inr h1).elim
  · rintro ⟨⟨x₀, y₀⟩, ⟨hy₀, hx₀, hall⟩, _⟩
    rw [isEventuallyConstantPair_iff, isEventuallyConstant_iff_exists_const]
    have hfx₀ : f x₀ = y₀ := hy₀.symm; have hgy₀ : g y₀ = x₀ := hx₀.symm
    let N : ℕ := Fintype.card X; refine ⟨x₀, N, fun x ↦ ?_⟩
    have hnot_inj : ¬Function.Injective (fun i : Fin (N + 1) ↦ (g ∘ f)^[i.val] x) := fun hinj ↦ by
      have hle := Fintype.card_le_of_injective _ hinj; simp [N] at hle
    simp only [Function.Injective, not_forall] at hnot_inj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij_eq.symm (Ne.symm hij_ne) (by
        have : i.val ≠ j.val := Fin.val_ne_of_ne hij_ne; omega)
    let z : X := (g ∘ f)^[i.val] x
    have hz_per : (g ∘ f)^[j.val - i.val] z = z := by
      dsimp only [z]; rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega]
      exact hij_eq.symm
    have hnext_per : (nextVert f g)^[2 * (j.val - i.val)] (Sum.inl z) = Sum.inl z := by
      rw [nextVert_iterate_two]; dsimp only; rw [hz_per]
    obtain ⟨C, hC, hzC⟩ := exists_isDirectedCycle_of_periodic (nextVert f g) (pairDigraph f g)
      (pairDigraph_adj_iff_nextVert f g) (Sum.inl z) (by omega) hnext_per
    have hz_eq : z = x₀ := by
      rcases hall C hC with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
          Sum.inl_ne_inr, false_or, or_false] at hzC <;> exact hzC
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp i.isLt : i.val ≤ N)
    rw [hd, add_comm, Function.iterate_add_apply, show (g ∘ f)^[i.val] x = z from rfl, hz_eq]
    exact Function.iterate_fixed (by simp [Function.comp_apply, hfx₀, hgy₀]) d

/-- Bijection between eventually constant pairs and functional bipartite digraphs with a unique
directed 2-cycle and no other cycles. -/
noncomputable def eventuallyConstantPairEquivUniqueTwoCycleDigraph [Finite X] [Finite Y] :
    {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2} ≃
      {D : Digraph (X ⊕ Y) //
        IsFunctionalBipartiteDigraph D ∧ HasUniqueTwoCycleNoOtherCycles D} where
  toFun fg :=
    let D := pairEquivFunctionalBipartiteDigraph fg.1
    ⟨D.1, D.2, (isEventuallyConstantPair_iff_uniqueTwoCycle fg.1.1 fg.1.2).mp fg.2⟩
  invFun D :=
    let fg := pairEquivFunctionalBipartiteDigraph.symm ⟨D.1, D.2.1⟩
    ⟨fg, (isEventuallyConstantPair_iff_uniqueTwoCycle fg.1 fg.2).mpr (by
      have hD : pairDigraph fg.1 fg.2 = D.1 :=
        congrArg Subtype.val (pairEquivFunctionalBipartiteDigraph.apply_symm_apply ⟨D.1, D.2.1⟩)
      rw [hD]; exact D.2.2)⟩
  left_inv := fun ⟨fg, _⟩ ↦ Subtype.ext (pairEquivFunctionalBipartiteDigraph.symm_apply_apply fg)
  right_inv := fun ⟨D, hF, _⟩ ↦ by
    apply Subtype.ext
    change (pairEquivFunctionalBipartiteDigraph
      (pairEquivFunctionalBipartiteDigraph.symm ⟨D, hF⟩)).1 = D
    exact congrArg Subtype.val (pairEquivFunctionalBipartiteDigraph.apply_symm_apply ⟨D, hF⟩)

/-! #### Pointed Spanning-Tree Construction and Bijection -/

/-- Endpoint pair `(x₀, y₀) : X × Y` of an edge `e` in a subgraph of
`completeBipartiteGraph X Y`. -/
noncomputable def bipartiteEdgeEndpoints {T : (completeBipartiteGraph X Y).SpanningTree}
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) : X × Y := by
  have heK : e.1 ∈ (completeBipartiteGraph X Y).edgeSet := SimpleGraph.edgeSet_mono T.le e.2
  rw [SimpleGraph.edgeSet_completeBipartiteGraph] at heK; exact heK.choose

private lemma sym2_bipartiteEdgeEndpoints {T : (completeBipartiteGraph X Y).SpanningTree}
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) :
    s(Sum.inl (bipartiteEdgeEndpoints e).1, Sum.inr (bipartiteEdgeEndpoints e).2) = e.1 := by
  have heK : e.1 ∈ (completeBipartiteGraph X Y).edgeSet := SimpleGraph.edgeSet_mono T.le e.2
  rw [SimpleGraph.edgeSet_completeBipartiteGraph] at heK; exact heK.choose_spec

private lemma adj_bipartiteEdgeEndpoints {T : (completeBipartiteGraph X Y).SpanningTree}
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) :
    T.toSimpleGraph.Adj (Sum.inl (bipartiteEdgeEndpoints e).1)
      (Sum.inr (bipartiteEdgeEndpoints e).2) := by
  rw [← SimpleGraph.mem_edgeSet, sym2_bipartiteEdgeEndpoints]; exact e.2

private lemma existsUnique_adj_step_toward (T : (completeBipartiteGraph X Y).SpanningTree)
    {u v : X ⊕ Y} (huv : u ≠ v) :
    ∃! w : X ⊕ Y, T.toSimpleGraph.Adj u w ∧
      T.toSimpleGraph.dist u v = T.toSimpleGraph.dist w v + 1 := by
  obtain ⟨p, hp, hlen⟩ := (T.isTree.connected u v).exists_path_of_dist
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj q =>
    have hdist_wv : T.toSimpleGraph.dist w v = q.length := by
      obtain ⟨r, hr, hrlen⟩ := (T.isTree.connected w v).exists_path_of_dist
      rw [← hrlen, (T.isTree.existsUnique_path w v).unique hr hp.of_cons]
    refine ⟨w, ⟨hadj, by rw [← hlen, SimpleGraph.Walk.length_cons, hdist_wv]⟩, ?_⟩
    rintro w' ⟨hadj', _⟩
    obtain ⟨r', hr', _⟩ := (T.isTree.connected w' v).exists_path_of_dist
    have hu_not_mem : u ∉ r'.support := fun hmem ↦ by
      classical
      have hle := SimpleGraph.dist_le (r'.dropUntil u hmem)
      have hsum := congrArg SimpleGraph.Walk.length (r'.take_spec hmem)
      rw [SimpleGraph.Walk.length_append] at hsum; omega
    have hp' : (SimpleGraph.Walk.cons hadj' r').IsPath := hr'.cons hu_not_mem
    have hsnd := congrArg (·.getVert 1) ((T.isTree.existsUnique_path u v).unique hp' hp)
    simpa using hsnd

/-- Every `x ≠ x₀` in `X` has a unique neighbor in `Y` one step closer to `inl x₀` in `T`. -/
theorem existsUnique_adj_step_toward_inl (T : (completeBipartiteGraph X Y).SpanningTree)
    {x x₀ : X} (hx : x ≠ x₀) :
    ∃! y : Y, T.toSimpleGraph.Adj (.inl x) (.inr y) ∧
      T.toSimpleGraph.dist (.inl x) (.inl x₀) = T.toSimpleGraph.dist (.inr y) (.inl x₀) + 1 := by
  obtain ⟨w, hw, huniq⟩ := existsUnique_adj_step_toward T (Sum.inl_injective.ne hx)
  have hK := T.le hw.1; rcases w with x' | y
  · simp at hK
  · exact ⟨y, hw, fun y' hy' ↦ Sum.inr.inj (huniq (Sum.inr y') hy')⟩
/-- Every `y ≠ y₀` in `Y` has a unique neighbor in `X` one step closer to `inr y₀` in `T`. -/
theorem existsUnique_adj_step_toward_inr (T : (completeBipartiteGraph X Y).SpanningTree)
    {y y₀ : Y} (hy : y ≠ y₀) :
    ∃! x : X, T.toSimpleGraph.Adj (.inr y) (.inl x) ∧
      T.toSimpleGraph.dist (.inr y) (.inr y₀) = T.toSimpleGraph.dist (.inl x) (.inr y₀) + 1 := by
  obtain ⟨w, hw, huniq⟩ := existsUnique_adj_step_toward T (Sum.inr_injective.ne hy)
  have hK := T.le hw.1; rcases w with x | y'
  · exact ⟨x, hw, fun x' hx' ↦ Sum.inl.inj (huniq (Sum.inl x') hx')⟩
  · simp at hK

/-- Oriented bipartite graph `G(T, e)` obtained by deleting `e = s(inl x₀, inr y₀)`, orienting
remaining edges toward `inl x₀` or `inr y₀`, and adding the 2-cycle `inl x₀ ↔ inr y₀`. -/
def pointedSpanningTreeToDigraph (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) : Digraph (X ⊕ Y) where
  Adj u v :=
    let p := bipartiteEdgeEndpoints e
    match u with
    | .inl x =>
      (x = p.1 ∧ v = .inr p.2) ∨
        (x ≠ p.1 ∧ T.toSimpleGraph.Adj (.inl x) v ∧
          T.toSimpleGraph.dist (.inl x) (.inl p.1) = T.toSimpleGraph.dist v (.inl p.1) + 1)
    | .inr y =>
      (y = p.2 ∧ v = .inl p.1) ∨
        (y ≠ p.2 ∧ T.toSimpleGraph.Adj (.inr y) v ∧
          T.toSimpleGraph.dist (.inr y) (.inr p.2) = T.toSimpleGraph.dist v (.inr p.2) + 1)

/-- Map a pointed spanning tree `(T, e)` to its pair of maps `(f, g) : (X → Y) × (Y → X)`. -/
noncomputable def pointedSpanningTreeToPair
    (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) : (X → Y) × (Y → X) :=
  let _ := Classical.propDecidable
  let p := bipartiteEdgeEndpoints e
  (fun x ↦ if hx : x = p.1 then p.2 else (existsUnique_adj_step_toward_inl T hx).choose,
   fun y ↦ if hy : y = p.2 then p.1 else (existsUnique_adj_step_toward_inr T hy).choose)

private lemma pointedSpanningTreeToPair_fst_endpoint
    (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) :
    (pointedSpanningTreeToPair T e).1 (bipartiteEdgeEndpoints e).1 =
      (bipartiteEdgeEndpoints e).2 := by
  dsimp only [pointedSpanningTreeToPair]; split_ifs with h
  · rfl
  · exact (h rfl).elim

private lemma pointedSpanningTreeToPair_snd_endpoint
    (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) :
    (pointedSpanningTreeToPair T e).2 (bipartiteEdgeEndpoints e).2 =
      (bipartiteEdgeEndpoints e).1 := by
  dsimp only [pointedSpanningTreeToPair]; split_ifs with h
  · rfl
  · exact (h rfl).elim

private lemma pairDigraph_pointedSpanningTreeToPair
    (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) :
    pairDigraph (pointedSpanningTreeToPair T e).1 (pointedSpanningTreeToPair T e).2 =
      pointedSpanningTreeToDigraph T e := by
  let p := bipartiteEdgeEndpoints e
  ext u v; rcases u with x | y
  · dsimp only [pointedSpanningTreeToDigraph]
    by_cases hx : x = p.1
    · subst hx; rcases v with x' | y'
      · simp [p]
      · simp only [pairDigraph_adj_inl_inr, pointedSpanningTreeToPair_fst_endpoint, p, ne_eq,
          not_true_eq_false, false_and, or_false, true_and, Sum.inr.injEq, eq_comm]
    · have hw_spec := (existsUnique_adj_step_toward_inl T hx).choose_spec
      rcases v with x' | y'
      · simp only [not_pairDigraph_adj_inl_inl, false_iff, not_or, not_and]
        exact ⟨fun _ h2 ↦ (Sum.inl_ne_inr h2).elim,
          fun _ hadj _ ↦ by have := T.le hadj; simp at this⟩
      · simp only [pairDigraph_adj_inl_inr]; dsimp only [pointedSpanningTreeToPair]
        split_ifs with hx'
        · exact (hx hx').elim
        · refine ⟨fun hy ↦ Or.inr ⟨hx, hy ▸ hw_spec.1⟩, ?_⟩
          rintro (⟨hx'', _⟩ | ⟨_, hadj, hdist⟩)
          · exact (hx hx'').elim
          · exact hw_spec.2 y' ⟨hadj, hdist⟩
  · dsimp only [pointedSpanningTreeToDigraph]
    by_cases hy : y = p.2
    · subst hy; rcases v with x' | y'
      · simp only [pairDigraph_adj_inr_inl, pointedSpanningTreeToPair_snd_endpoint, p, ne_eq,
          not_true_eq_false, false_and, or_false, true_and, Sum.inl.injEq, eq_comm]
      · simp [p]
    · have hw_spec := (existsUnique_adj_step_toward_inr T hy).choose_spec
      rcases v with x' | y'
      · simp only [pairDigraph_adj_inr_inl]; dsimp only [pointedSpanningTreeToPair]
        split_ifs with hy'
        · exact (hy hy').elim
        · refine ⟨fun hx ↦ Or.inr ⟨hy, hx ▸ hw_spec.1⟩, ?_⟩
          rintro (⟨hy'', _⟩ | ⟨_, hadj, hdist⟩)
          · exact (hy hy'').elim
          · exact hw_spec.2 x' ⟨hadj, hdist⟩
      · simp only [not_pairDigraph_adj_inr_inr, false_iff, not_or, not_and]
        exact ⟨fun _ h2 ↦ (Sum.inr_ne_inl h2).elim,
          fun _ hadj _ ↦ by have := T.le hadj; simp at this⟩

private lemma dist_opposite_impossible (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) {a b : X ⊕ Y}
    (hadj : T.toSimpleGraph.Adj a b) (hb_ne : b ≠ .inr (bipartiteEdgeEndpoints e).2)
    (hdx : T.toSimpleGraph.dist b (.inl (bipartiteEdgeEndpoints e).1) =
      T.toSimpleGraph.dist a (.inl (bipartiteEdgeEndpoints e).1) + 1)
    (hdy : T.toSimpleGraph.dist a (.inr (bipartiteEdgeEndpoints e).2) =
      T.toSimpleGraph.dist b (.inr (bipartiteEdgeEndpoints e).2) + 1) : False := by
  classical
  set p := bipartiteEdgeEndpoints e
  obtain ⟨px, hpx, _⟩ := (T.isTree.connected a (.inl p.1)).exists_path_of_dist
  obtain ⟨py, hpy, _⟩ := (T.isTree.connected b (.inr p.2)).exists_path_of_dist
  have hb_not_px : b ∉ px.support := fun hmem ↦ by
    have hle := SimpleGraph.dist_le (px.dropUntil b hmem)
    have hsum := congrArg SimpleGraph.Walk.length (px.take_spec hmem)
    rw [SimpleGraph.Walk.length_append] at hsum; omega
  have ha_not_py : a ∉ py.support := fun hmem ↦ by
    have hle := SimpleGraph.dist_le (py.dropUntil a hmem)
    have hsum := congrArg SimpleGraph.Walk.length (py.take_spec hmem)
    rw [SimpleGraph.Walk.length_append] at hsum; omega
  have hw1 : (SimpleGraph.Walk.cons hadj py).IsPath := hpy.cons ha_not_py
  by_cases hp2_mem : Sum.inr p.2 ∈ px.support
  · have heq_p := (T.isTree.existsUnique_path a (.inr p.2)).unique hw1 (hpx.takeUntil hp2_mem)
    exact hb_not_px (SimpleGraph.Walk.support_takeUntil_subset_support px hp2_mem
      (by rw [← heq_p]; simp))
  · have heq_p := (T.isTree.existsUnique_path a (.inr p.2)).unique hw1
      (hpx.concat hp2_mem (adj_bipartiteEdgeEndpoints e))
    cases px with
    | nil =>
      rw [SimpleGraph.Walk.concat_nil] at heq_p
      have hb_eq : b = Sum.inr p.2 := by simpa using congrArg (·.getVert 1) heq_p
      exact hb_ne hb_eq
    | @cons _ z _ _ _ =>
      rw [SimpleGraph.Walk.concat_cons] at heq_p
      have hb_eq : b = z := by simpa using congrArg (·.getVert 1) heq_p
      exact hb_not_px (by simp [hb_eq])

private lemma min_dist_strict_decrease (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) {u v : X ⊕ Y}
    (hadj : (pointedSpanningTreeToDigraph T e).Adj u v)
    (hu : u ≠ .inl (bipartiteEdgeEndpoints e).1 ∧ u ≠ .inr (bipartiteEdgeEndpoints e).2) :
    let p := bipartiteEdgeEndpoints e
    min (T.toSimpleGraph.dist v (.inl p.1)) (T.toSimpleGraph.dist v (.inr p.2)) <
      min (T.toSimpleGraph.dist u (.inl p.1)) (T.toSimpleGraph.dist u (.inr p.2)) := by
  dsimp only; set p := bipartiteEdgeEndpoints e
  have hpos_x : 0 < T.toSimpleGraph.dist u (.inl p.1) := T.isTree.connected.pos_dist_of_ne hu.1
  have hpos_y : 0 < T.toSimpleGraph.dist u (.inr p.2) := T.isTree.connected.pos_dist_of_ne hu.2
  rcases u with x | y
  · have hx : x ≠ p.1 := fun h ↦ hu.1 (congrArg Sum.inl h)
    have hstep : T.toSimpleGraph.Adj (.inl x) v ∧
        T.toSimpleGraph.dist (.inl x) (.inl p.1) = T.toSimpleGraph.dist v (.inl p.1) + 1 :=
      hadj.elim (fun h ↦ (hx h.1).elim) (fun h ↦ h.2)
    by_cases hv : v = .inr p.2
    · rw [hv, SimpleGraph.dist_self]; omega
    · rcases T.isTree.dist_eq_dist_add_one_of_adj (.inr p.2) hstep.1 with hdy | hdy
      · simp_rw [SimpleGraph.dist_comm (u := Sum.inr p.2)] at hdy; omega
      · simp_rw [SimpleGraph.dist_comm (u := Sum.inr p.2)] at hdy
        exfalso; exact dist_opposite_impossible T e hstep.1.symm Sum.inl_ne_inr hstep.2 hdy
  · have hy : y ≠ p.2 := fun h ↦ hu.2 (congrArg Sum.inr h)
    have hstep : T.toSimpleGraph.Adj (.inr y) v ∧
        T.toSimpleGraph.dist (.inr y) (.inr p.2) = T.toSimpleGraph.dist v (.inr p.2) + 1 :=
      hadj.elim (fun h ↦ (hy h.1).elim) (fun h ↦ h.2)
    by_cases hv : v = .inl p.1
    · rw [hv, SimpleGraph.dist_self]; omega
    · rcases T.isTree.dist_eq_dist_add_one_of_adj (.inl p.1) hstep.1 with hdx | hdx
      · simp_rw [SimpleGraph.dist_comm (u := Sum.inl p.1)] at hdx; omega
      · simp_rw [SimpleGraph.dist_comm (u := Sum.inl p.1)] at hdx
        have hv_ne : v ≠ .inr p.2 := by
          have hK := T.le hstep.1
          rcases v with x' | y'
          · exact Sum.inl_ne_inr
          · simp at hK
        exfalso; exact dist_opposite_impossible T e hstep.1 hv_ne hdx hstep.2

/-- For every pointed spanning tree `(T, e)`, `pointedSpanningTreeToPair T e` is an eventually
constant pair. -/
theorem isEventuallyConstantPair_pointedSpanningTreeToPair [Finite X] [Finite Y]
    (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) :
    IsEventuallyConstantPair (pointedSpanningTreeToPair T e).1
      (pointedSpanningTreeToPair T e).2 := by
  let fg := pointedSpanningTreeToPair T e; let p := bipartiteEdgeEndpoints e
  have hD := pairDigraph_pointedSpanningTreeToPair T e
  have hstep_adj : ∀ u, (pointedSpanningTreeToDigraph T e).Adj u (nextVert fg.1 fg.2 u) :=
    fun u ↦ by rw [← hD, pairDigraph_adj_iff_nextVert]
  have hfx₀ : fg.1 p.1 = p.2 := pointedSpanningTreeToPair_fst_endpoint T e
  have hgy₀ : fg.2 p.2 = p.1 := pointedSpanningTreeToPair_snd_endpoint T e
  let μ : X ⊕ Y → ℕ := fun u ↦
    min (T.toSimpleGraph.dist u (.inl p.1)) (T.toSimpleGraph.dist u (.inr p.2))
  have habsorb : ∀ d : ℕ, ∀ u : X ⊕ Y, μ u ≤ d →
      (nextVert fg.1 fg.2)^[d] u = .inl p.1 ∨ (nextVert fg.1 fg.2)^[d] u = .inr p.2 := by
    intro d; induction d with
    | zero =>
      intro u hu
      rcases Nat.min_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu) with hx0 | hy0
      · exact Or.inl ((T.isTree.connected.dist_eq_zero_iff).mp hx0)
      · exact Or.inr ((T.isTree.connected.dist_eq_zero_iff).mp hy0)
    | succ d ih =>
      intro u hu
      by_cases hhit : u = .inl p.1 ∨ u = .inr p.2
      · rcases hhit with rfl | rfl
        · rw [Function.iterate_succ_apply, show nextVert fg.1 fg.2 (.inl p.1) = .inr p.2 by
            simp [nextVert, hfx₀]]
          exact ih _ (by simp [μ])
        · rw [Function.iterate_succ_apply, show nextVert fg.1 fg.2 (.inr p.2) = .inl p.1 by
            simp [nextVert, hgy₀]]
          exact ih _ (by simp [μ])
      · push Not at hhit
        have hlt := min_dist_strict_decrease T e (hstep_adj u) hhit
        change μ (nextVert fg.1 fg.2 u) < μ u at hlt
        rw [Function.iterate_succ_apply]; exact ih (nextVert fg.1 fg.2 u) (by omega)
  let _ : Fintype (X ⊕ Y) := Fintype.ofFinite (X ⊕ Y)
  let K : ℕ := Finset.univ.sup μ
  rw [isEventuallyConstantPair_iff, isEventuallyConstant_iff_exists_const]
  refine ⟨p.1, K, fun x ↦ ?_⟩
  have hle2K : μ (Sum.inl x) ≤ 2 * K :=
    le_trans (Finset.le_sup (f := μ) (Finset.mem_univ (Sum.inl x))) (by omega)
  have h2K := habsorb (2 * K) (Sum.inl x) hle2K
  rw [nextVert_iterate_two] at h2K
  rcases h2K with h1 | h2
  · exact Sum.inl.inj h1
  · exact (Sum.inl_ne_inr h2).elim

/-- The underlying simple graph of `pairDigraph f g`, forgetting orientations and collapsing the
2-cycle `x₀ ↔ y₀` into a single unoriented edge. -/
def pairUnderlyingGraph (f : X → Y) (g : Y → X) : SimpleGraph (X ⊕ Y) :=
  (pairDigraph f g).toSimpleGraphInclusive

@[simp] theorem pairUnderlyingGraph_adj_inl_inr (f : X → Y) (g : Y → X) (x : X) (y : Y) :
    (pairUnderlyingGraph f g).Adj (Sum.inl x) (Sum.inr y) ↔ y = f x ∨ x = g y := by
  simp [pairUnderlyingGraph, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
@[simp] theorem pairUnderlyingGraph_adj_inr_inl (f : X → Y) (g : Y → X) (y : Y) (x : X) :
    (pairUnderlyingGraph f g).Adj (Sum.inr y) (Sum.inl x) ↔ x = g y ∨ y = f x := by
  simp [pairUnderlyingGraph, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
@[simp] theorem not_pairUnderlyingGraph_adj_inl_inl (f : X → Y) (g : Y → X) (x₁ x₂ : X) :
    ¬(pairUnderlyingGraph f g).Adj (Sum.inl x₁) (Sum.inl x₂) := by
  simp [pairUnderlyingGraph, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
@[simp] theorem not_pairUnderlyingGraph_adj_inr_inr (f : X → Y) (g : Y → X) (y₁ y₂ : Y) :
    ¬(pairUnderlyingGraph f g).Adj (Sum.inr y₁) (Sum.inr y₂) := by
  simp [pairUnderlyingGraph, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- The underlying unoriented graph of `(f, g)` is a subgraph of `completeBipartiteGraph X Y`. -/
theorem pairUnderlyingGraph_le_completeBipartiteGraph (f : X → Y) (g : Y → X) :
    pairUnderlyingGraph f g ≤ completeBipartiteGraph X Y := by
  rintro (x | y) (x' | y') h <;> simp at h ⊢

/-- For an eventually constant pair `(f, g)` between finite sets `X` and `Y`, `pairUnderlyingGraph
f g` is a spanning tree of `completeBipartiteGraph X Y`. -/
theorem IsEventuallyConstantPair.isTree_pairUnderlyingGraph [Finite X] [Finite Y]
    {f : X → Y} {g : Y → X} (h : IsEventuallyConstantPair f g) :
    (pairUnderlyingGraph f g).IsTree := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let H := pairUnderlyingGraph f g
  obtain ⟨hfx₀, hgy₀, k, hkx, hky⟩ := finalPair_spec h
  set x₀ := (finalPair h).1; set y₀ := (finalPair h).2
  have hstep_reach : ∀ u : X ⊕ Y, H.Reachable u (nextVert f g u) := by
    rintro (x | y) <;> exact SimpleGraph.Adj.reachable (by simp [H, nextVert])
  have hiter_reach : ∀ (m : ℕ) (u : X ⊕ Y), H.Reachable u ((nextVert f g)^[m] u) := by
    intro m u; induction m with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep_reach _)
  have hconn : H.Connected := by
    have : Nonempty (X ⊕ Y) := ⟨.inl x₀⟩
    have hadj₀ : H.Adj (.inl x₀) (.inr y₀) := by simp [H, hfx₀]
    refine ⟨fun u v ↦ ?_⟩
    have hto₀ : ∀ w : X ⊕ Y, H.Reachable w (.inl x₀) := by
      rintro (x | y)
      · simpa [nextVert_iterate_two, hkx x] using hiter_reach (2 * k) (.inl x)
      · exact (by simpa [nextVert_iterate_two, hky y] using
          hiter_reach (2 * k) (.inr y) : H.Reachable (.inr y) (.inr y₀)).trans hadj₀.symm.reachable
    exact (hto₀ u).trans (hto₀ v).symm
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
  let φ : (X ⊕ Y) → Sym2 (X ⊕ Y) := fun u ↦ s(u, nextVert f g u)
  have himg : Finset.univ.image φ = H.edgeFinset := by
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ by rcases u with x | y <;> simp [φ, H, nextVert], ?_⟩
    induction e using Sym2.ind with | _ u v =>
      intro he; rw [SimpleGraph.mem_edgeSet] at he
      rcases u with x | y <;> rcases v with x' | y'
      · simp [H] at he
      · rcases (pairUnderlyingGraph_adj_inl_inr f g x y').mp he with rfl | rfl
        · exact ⟨.inl x, rfl⟩
        · exact ⟨.inr y', Sym2.eq_swap⟩
      · rcases (pairUnderlyingGraph_adj_inr_inl f g y x').mp he with rfl | rfl
        · exact ⟨.inr y, rfl⟩
        · exact ⟨.inl x', Sym2.eq_swap⟩
      · simp [H] at he
  have herase_img : (Finset.univ.erase (Sum.inr y₀)).image φ = Finset.univ.image φ := by
    apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
    intro e he; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    by_cases hu : u = Sum.inr y₀
    · subst hu; refine Finset.mem_image.mpr ⟨Sum.inl x₀, by simp, ?_⟩
      simp [φ, nextVert, hfx₀, hgy₀, Sym2.eq_swap]
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩, rfl⟩
  have hinj_erase :
      Set.InjOn φ ((Finset.univ.erase (Sum.inr y₀) : Finset (X ⊕ Y)) : Set (X ⊕ Y)) := by
    intro u₁ hu₁ u₂ hu₂ heq; rw [Finset.mem_coe, Finset.mem_erase] at hu₁ hu₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · rcases u₁ with x₁ | y₁ <;> rcases u₂ with x₂ | y₂
      · simp [nextVert] at h1
      · simp only [nextVert, Sum.inl.injEq, Sum.inr.injEq] at h1 h2
        have hy₂ : y₂ = y₀ :=
          (congrArg Prod.snd ((finalPair_eq_iff h (x₁, y₂)).mpr ⟨h2, h1.symm⟩)).symm
        exact (hu₂.1 (congrArg Sum.inr hy₂)).elim
      · simp only [nextVert, Sum.inr.injEq, Sum.inl.injEq] at h1 h2
        have hy₁ : y₁ = y₀ :=
          (congrArg Prod.snd ((finalPair_eq_iff h (x₂, y₁)).mpr ⟨h1.symm, h2⟩)).symm
        exact (hu₁.1 (congrArg Sum.inr hy₁)).elim
      · simp [nextVert] at h1
  have hcard_edges : H.edgeFinset.card = Fintype.card (X ⊕ Y) - 1 := by
    rw [← himg, ← herase_img, Finset.card_image_of_injOn hinj_erase,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hcard_edges,
    Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card (X ⊕ Y) := Fintype.card_pos_iff.mpr ⟨.inl x₀⟩
  omega

/-- Associate to an eventually constant pair `(f, g)` its pointed spanning tree `(T, e)` in
`completeBipartiteGraph X Y`. -/
noncomputable def eventuallyConstantPairToTree [Finite X] [Finite Y]
    (fg : {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2}) :
    Σ T : (completeBipartiteGraph X Y).SpanningTree,
      {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet} :=
  ⟨{ toSimpleGraph := pairUnderlyingGraph fg.1.1 fg.1.2
     le := pairUnderlyingGraph_le_completeBipartiteGraph fg.1.1 fg.1.2
     isTree := fg.2.isTree_pairUnderlyingGraph },
   ⟨s(Sum.inl (finalPair fg.2).1, Sum.inr (finalPair fg.2).2), by
     rw [SimpleGraph.mem_edgeSet, pairUnderlyingGraph_adj_inl_inr]
     exact Or.inl (finalPair_spec fg.2).1.symm⟩⟩

private lemma adj_mem_pointedSpanningTreeToDigraph
    (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) {x : X} {y : Y}
    (hadj : T.toSimpleGraph.Adj (.inl x) (.inr y)) :
    (pointedSpanningTreeToDigraph T e).Adj (.inl x) (.inr y) ∨
      (pointedSpanningTreeToDigraph T e).Adj (.inr y) (.inl x) := by
  set p := bipartiteEdgeEndpoints e
  by_cases he : x = p.1 ∧ y = p.2
  · rcases he with ⟨rfl, rfl⟩; exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  · rcases T.isTree.dist_eq_dist_add_one_of_adj (.inl p.1) hadj with hd | hd
    · simp_rw [SimpleGraph.dist_comm (u := Sum.inl p.1)] at hd
      have hx : x ≠ p.1 := by rintro rfl; simp at hd
      exact Or.inl (Or.inr ⟨hx, hadj, hd⟩)
    · simp_rw [SimpleGraph.dist_comm (u := Sum.inl p.1)] at hd
      have hy : y ≠ p.2 := by
        rintro rfl
        have hd1 : T.toSimpleGraph.dist (.inr p.2) (.inl p.1) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (adj_bipartiteEdgeEndpoints e).symm
        rw [hd1] at hd
        have hx0 : T.toSimpleGraph.dist (.inl x) (.inl p.1) = 0 := by omega
        exact he ⟨Sum.inl.inj ((T.isTree.connected.dist_eq_zero_iff).mp hx0), rfl⟩
      rcases T.isTree.dist_eq_dist_add_one_of_adj (.inr p.2) hadj.symm with hdy | hdy
      · simp_rw [SimpleGraph.dist_comm (u := Sum.inr p.2)] at hdy
        exact Or.inr (Or.inr ⟨hy, hadj.symm, hdy⟩)
      · simp_rw [SimpleGraph.dist_comm (u := Sum.inr p.2)] at hdy
        exfalso; exact dist_opposite_impossible T e hadj (Sum.inr_injective.ne hy) hd hdy

private lemma pairUnderlyingGraph_pointedSpanningTreeToPair
    (T : (completeBipartiteGraph X Y).SpanningTree)
    (e : {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet}) :
    pairUnderlyingGraph (pointedSpanningTreeToPair T e).1 (pointedSpanningTreeToPair T e).2 =
      T.toSimpleGraph := by
  let fg := pointedSpanningTreeToPair T e
  have hD := pairDigraph_pointedSpanningTreeToPair T e
  ext u v
  change (pairDigraph fg.1 fg.2).toSimpleGraphInclusive.Adj u v ↔ T.toSimpleGraph.Adj u v
  rw [hD]; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hadj | hadj⟩
    · rcases u with x | y <;> rcases hadj with ⟨rfl, rfl⟩ | ⟨_, hT, _⟩
      exacts [adj_bipartiteEdgeEndpoints e, hT, (adj_bipartiteEdgeEndpoints e).symm, hT]
    · rcases v with x | y <;> rcases hadj with ⟨rfl, rfl⟩ | ⟨_, hT, _⟩
      exacts [(adj_bipartiteEdgeEndpoints e).symm, hT.symm, adj_bipartiteEdgeEndpoints e, hT.symm]
  · intro hadj; refine ⟨hadj.ne, ?_⟩
    have hK := T.le hadj
    rcases u with x | y <;> rcases v with x' | y'
    · simp at hK
    · exact adj_mem_pointedSpanningTreeToDigraph T e hadj
    · exact (adj_mem_pointedSpanningTreeToDigraph T e hadj.symm).symm
    · simp at hK

private lemma dist_decrease_in_pairUnderlyingGraph [Finite X] [Finite Y]
    {f : X → Y} {g : Y → X} (h : IsEventuallyConstantPair f g) :
    let H := pairUnderlyingGraph f g
    let p := finalPair h
    (∀ x : X, x ≠ p.1 → H.dist (.inl x) (.inl p.1) = H.dist (.inr (f x)) (.inl p.1) + 1) ∧
      (∀ y : Y, y ≠ p.2 → H.dist (.inr y) (.inr p.2) = H.dist (.inl (g y)) (.inr p.2) + 1) := by
  let H := pairUnderlyingGraph f g; let p := finalPair h
  have hTree : H.IsTree := h.isTree_pairUnderlyingGraph
  obtain ⟨hfx₀, hgy₀, k, hkx, hky⟩ := finalPair_spec h
  have hno_2cycle : ∀ u : X ⊕ Y, u ≠ .inl p.1 → u ≠ .inr p.2 →
      nextVert f g (nextVert f g u) ≠ u := by
    rintro (x | y) hne1 hne2 h2
    · simp only [nextVert, Sum.inl.injEq] at h2
      exact hne1
        (congrArg Sum.inl (congrArg Prod.fst ((finalPair_eq_iff h (x, f x)).mpr ⟨rfl, h2⟩)).symm)
    · simp only [nextVert, Sum.inr.injEq] at h2
      exact hne2
        (congrArg Sum.inr (congrArg Prod.snd ((finalPair_eq_iff h (g y, y)).mpr ⟨h2, rfl⟩)).symm)
  have hex_path : ∀ target : X ⊕ Y, target = .inl p.1 ∨ target = .inr p.2 →
      ∀ m : ℕ, ∀ u : X ⊕ Y,
      ((nextVert f g)^[m] u = .inl p.1 ∨ (nextVert f g)^[m] u = .inr p.2) → u ≠ target →
      ∃ q : H.Walk (nextVert f g u) target,
        (SimpleGraph.Walk.cons (by cases u <;> simp [H, nextVert] : H.Adj u (nextVert f g u))
          q).IsPath := by
    intro target htarget m
    have hother : ∀ u : X ⊕ Y, (u = .inl p.1 ∨ u = .inr p.2) → u ≠ target →
        nextVert f g u = target := fun u hu hne ↦ by
      rcases htarget with rfl | rfl <;> rcases hu with rfl | rfl
      · exact (hne rfl).elim
      · simp [nextVert, p, hgy₀]
      · simp [nextVert, p, hfx₀]
      · exact (hne rfl).elim
    induction m with
    | zero =>
      intro u hm hne; have heq := hother u hm hne
      refine ⟨SimpleGraph.Walk.nil.copy rfl heq, ?_⟩
      rw [hTree.isAcyclic.isPath_iff_isChain]; cases heq; simp
    | succ m ih =>
      intro u hm hne
      by_cases hu_pair : u = .inl p.1 ∨ u = .inr p.2
      · have heq := hother u hu_pair hne
        refine ⟨SimpleGraph.Walk.nil.copy rfl heq, ?_⟩
        rw [hTree.isAcyclic.isPath_iff_isChain]; cases heq; simp
      · push Not at hu_pair; let v := nextVert f g u
        by_cases hv : v = target
        · refine ⟨SimpleGraph.Walk.nil.copy rfl hv, ?_⟩
          rw [hTree.isAcyclic.isPath_iff_isChain]; simp
        · rw [Function.iterate_succ_apply] at hm; obtain ⟨q, hq_path⟩ := ih v hm hv
          have hadj_uv : H.Adj u v := by cases u <;> simp [H, v, nextVert]
          have hadj_vw : H.Adj v (nextVert f g v) := by cases v <;> simp [H, nextVert]
          refine ⟨SimpleGraph.Walk.cons hadj_vw q, ?_⟩
          rw [hTree.isAcyclic.isPath_iff_isChain] at hq_path ⊢
          simp only [SimpleGraph.Walk.edges_cons, List.isChain_cons_cons]
          refine ⟨fun heq_edge ↦ ?_, hq_path⟩
          rcases Sym2.eq_iff.mp heq_edge with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hadj_uv.ne h1
          · exact hno_2cycle u hu_pair.1 hu_pair.2 h1.symm
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hm : (nextVert f g)^[2 * k] (Sum.inl x) = .inl p.1 ∨
        (nextVert f g)^[2 * k] (Sum.inl x) = .inr p.2 := by
      rw [nextVert_iterate_two]; dsimp only; rw [hkx x]; exact Or.inl rfl
    obtain ⟨q, hq⟩ := hex_path (.inl p.1) (Or.inl rfl) (2 * k) (.inl x) hm (Sum.inl_injective.ne hx)
    obtain ⟨r1, hr1, hr1_len⟩ := (hTree.connected (.inl x) (.inl p.1)).exists_path_of_dist
    obtain ⟨r2, hr2, hr2_len⟩ := (hTree.connected (.inr (f x)) (.inl p.1)).exists_path_of_dist
    rw [← hr1_len, ← hr2_len, (hTree.existsUnique_path _ _).unique hr1 hq,
      (hTree.existsUnique_path _ _).unique hr2 hq.of_cons, SimpleGraph.Walk.length_cons]; rfl
  · have hm : (nextVert f g)^[2 * k] (Sum.inr y) = .inl p.1 ∨
        (nextVert f g)^[2 * k] (Sum.inr y) = .inr p.2 := by
      rw [nextVert_iterate_two]; dsimp only; rw [hky y]; exact Or.inr rfl
    obtain ⟨q, hq⟩ := hex_path (.inr p.2) (Or.inr rfl) (2 * k) (.inr y) hm (Sum.inr_injective.ne hy)
    obtain ⟨r1, hr1, hr1_len⟩ := (hTree.connected (.inr y) (.inr p.2)).exists_path_of_dist
    obtain ⟨r2, hr2, hr2_len⟩ := (hTree.connected (.inl (g y)) (.inr p.2)).exists_path_of_dist
    rw [← hr1_len, ← hr2_len, (hTree.existsUnique_path _ _).unique hr1 hq,
      (hTree.existsUnique_path _ _).unique hr2 hq.of_cons, SimpleGraph.Walk.length_cons]; rfl

private lemma sigma_spanningTree_ext {V : Type*} {G : SimpleGraph V}
    {T₁ T₂ : G.SpanningTree} (hT : T₁.toSimpleGraph = T₂.toSimpleGraph)
    {e₁ : {e : Sym2 V // e ∈ T₁.toSimpleGraph.edgeSet}}
    {e₂ : {e : Sym2 V // e ∈ T₂.toSimpleGraph.edgeSet}} (he : e₁.1 = e₂.1) :
    (⟨T₁, e₁⟩ : Σ T : G.SpanningTree, {e : Sym2 V // e ∈ T.toSimpleGraph.edgeSet}) = ⟨T₂, e₂⟩ := by
  have hTT : T₁ = T₂ := SimpleGraph.SpanningTree.ext hT
  rcases e₁ with ⟨e₁, _⟩; rcases e₂ with ⟨e₂, _⟩; subst hTT; subst he; rfl

/-- Explicit bijection between eventually constant pairs `(f, g)` between finite sets `X` and `Y`
and pointed spanning trees `(T, e)` in `completeBipartiteGraph X Y`. -/
noncomputable def eventuallyConstantPairEquivPointedSpanningTree [Finite X] [Finite Y] :
    {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2} ≃
      Σ T : (completeBipartiteGraph X Y).SpanningTree,
        {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet} where
  toFun := eventuallyConstantPairToTree
  invFun Te := ⟨pointedSpanningTreeToPair Te.1 Te.2,
    isEventuallyConstantPair_pointedSpanningTreeToPair Te.1 Te.2⟩
  left_inv := by
    rintro ⟨⟨f, g⟩, h⟩
    let Te := eventuallyConstantPairToTree ⟨(f, g), h⟩
    have hp_eq : bipartiteEdgeEndpoints Te.2 = finalPair h := by
      have hsym := sym2_bipartiteEdgeEndpoints Te.2
      change s(Sum.inl (bipartiteEdgeEndpoints Te.2).1, Sum.inr (bipartiteEdgeEndpoints Te.2).2) =
        s(Sum.inl (finalPair h).1, Sum.inr (finalPair h).2) at hsym
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact (Sum.inl_ne_inr h1).elim
    have hdist := dist_decrease_in_pairUnderlyingGraph h
    have hfx₀ : f (finalPair h).1 = (finalPair h).2 := (finalPair_spec h).1
    have hgy₀ : g (finalPair h).2 = (finalPair h).1 := (finalPair_spec h).2.1
    apply Subtype.ext; apply pairEquivFunctionalBipartiteDigraph.injective; apply Subtype.ext
    change pairDigraph (pointedSpanningTreeToPair Te.1 Te.2).1
        (pointedSpanningTreeToPair Te.1 Te.2).2 = pairDigraph f g
    rw [pairDigraph_pointedSpanningTreeToPair]; ext u v
    rcases u with x | y
    · dsimp only [pointedSpanningTreeToDigraph]; rw [hp_eq]
      by_cases hx : x = (finalPair h).1
      · subst hx; rcases v with x' | y'
        · simp
        · simp only [Sum.inr.injEq, ne_eq, not_true_eq_false, false_and, or_false, true_and,
            pairDigraph_adj_inl_inr, hfx₀]
      · have hstep_f : Te.1.toSimpleGraph.Adj (.inl x) (.inr (f x)) ∧
            Te.1.toSimpleGraph.dist (.inl x) (.inl (finalPair h).1) =
              Te.1.toSimpleGraph.dist (.inr (f x)) (.inl (finalPair h).1) + 1 :=
          ⟨by simp [Te, eventuallyConstantPairToTree], hdist.1 x hx⟩
        rcases v with x' | y'
        · simp only [hx, false_and, not_pairDigraph_adj_inl_inl, iff_false, not_or, not_and]
          exact ⟨False.elim, fun _ hadj _ ↦ not_pairUnderlyingGraph_adj_inl_inl f g x x' hadj⟩
        · simp only [hx, false_and, false_or, pairDigraph_adj_inl_inr]
          refine ⟨fun ⟨_, hadj, hd⟩ ↦ ?_, fun hy ↦ ⟨hx, hy ▸ hstep_f⟩⟩
          exact Sum.inr.inj ((existsUnique_adj_step_toward Te.1
            (Sum.inl_injective.ne hx)).unique ⟨hadj, hd⟩ hstep_f)
    · dsimp only [pointedSpanningTreeToDigraph]; rw [hp_eq]
      by_cases hy : y = (finalPair h).2
      · subst hy; rcases v with x' | y'
        · simp only [Sum.inl.injEq, ne_eq, not_true_eq_false, false_and, or_false, true_and,
            pairDigraph_adj_inr_inl, hgy₀]
        · simp
      · have hstep_g : Te.1.toSimpleGraph.Adj (.inr y) (.inl (g y)) ∧
            Te.1.toSimpleGraph.dist (.inr y) (.inr (finalPair h).2) =
              Te.1.toSimpleGraph.dist (.inl (g y)) (.inr (finalPair h).2) + 1 :=
          ⟨by simp [Te, eventuallyConstantPairToTree], hdist.2 y hy⟩
        rcases v with x' | y'
        · simp only [hy, false_and, false_or, pairDigraph_adj_inr_inl]
          refine ⟨fun ⟨_, hadj, hd⟩ ↦ ?_, fun hx ↦ ⟨hy, hx ▸ hstep_g⟩⟩
          exact Sum.inl.inj ((existsUnique_adj_step_toward Te.1
            (Sum.inr_injective.ne hy)).unique ⟨hadj, hd⟩ hstep_g)
        · simp only [hy, false_and, not_pairDigraph_adj_inr_inr, iff_false, not_or, not_and]
          exact ⟨False.elim, fun _ hadj _ ↦ not_pairUnderlyingGraph_adj_inr_inr f g y y' hadj⟩
  right_inv := by
    rintro ⟨T, e⟩
    let fg := pointedSpanningTreeToPair T e
    let hfg := isEventuallyConstantPair_pointedSpanningTreeToPair T e
    have hT_eq : pairUnderlyingGraph fg.1 fg.2 = T.toSimpleGraph :=
      pairUnderlyingGraph_pointedSpanningTreeToPair T e
    have hp_eq : finalPair hfg = bipartiteEdgeEndpoints e := by
      rw [finalPair_eq_iff]
      exact ⟨pointedSpanningTreeToPair_fst_endpoint T e, pointedSpanningTreeToPair_snd_endpoint T e⟩
    refine sigma_spanningTree_ext hT_eq ?_
    change s(Sum.inl (finalPair hfg).1, Sum.inr (finalPair hfg).2) = e.1
    rw [hp_eq, sym2_bipartiteEdgeEndpoints]

/-- For finite sets `X` and `Y` of cardinalities `m = Nat.card X` and `n = Nat.card Y`, the number
of eventually constant pairs `(f, g)` equals `m ^ (n - 1) * n ^ (m - 1) * (m + n - 1)`. -/
theorem natCard_eventuallyConstantPairs (X Y : Type*) [Finite X] [Finite Y] :
    Nat.card {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2} =
      (Nat.card X) ^ (Nat.card Y - 1) * (Nat.card Y) ^ (Nat.card X - 1) *
        (Nat.card X + Nat.card Y - 1) := by
  classical
  by_cases hne : Nonempty X ∧ Nonempty Y
  · obtain ⟨hx_ne, hy_ne⟩ := hne
    let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
    have hm_pos : 0 < Nat.card X := Nat.card_pos
    rw [Nat.card_congr (eventuallyConstantPairEquivPointedSpanningTree (X := X) (Y := Y)),
      Nat.card_sigma]
    have hedge_card : ∀ T : (completeBipartiteGraph X Y).SpanningTree,
        Nat.card {e : Sym2 (X ⊕ Y) // e ∈ T.toSimpleGraph.edgeSet} =
          Nat.card X + Nat.card Y - 1 := fun T ↦ by
      have h1 := T.isTree.ncard_edgeSet_add_one
      rw [Nat.card_sum] at h1; rw [Nat.card_coe_set_eq]; omega
    simp_rw [hedge_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, natCard_spanningTree_completeBipartiteGraph]
  · have _ : IsEmpty {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2} :=
      ⟨fun ⟨_, h⟩ ↦ hne h.nonempty⟩
    have hzero : ∀ a b : ℕ, a = 0 → a ^ (b - 1) * b ^ (a - 1) * (a + b - 1) = 0 := by
      rintro _ (_ | _ | b) rfl <;> simp
    rw [Nat.card_of_isEmpty]; rw [not_and_or] at hne
    rcases hne with hX | hY
    · have _ : IsEmpty X := not_nonempty_iff.mp hX
      exact (hzero _ _ (Nat.card_of_isEmpty (α := X))).symm
    · have _ : IsEmpty Y := not_nonempty_iff.mp hY
      rw [mul_comm (Nat.card X ^ _), add_comm (Nat.card X)]
      exact (hzero _ _ (Nat.card_of_isEmpty (α := Y))).symm

/-- The uniform probability that a pair `(f, g)` between finite nonempty sets `X` and `Y` is
eventually constant is `(m + n - 1 : ℕ) / (m * n)`. -/
theorem prob_eventuallyConstantPair (X Y : Type*) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] :
    (Nat.card {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2} : ℚ) /
        (Nat.card ((X → Y) × (Y → X)) : ℚ) =
      ((Nat.card X + Nat.card Y - 1 : ℕ) : ℚ) / ((Nat.card X * Nat.card Y : ℕ) : ℚ) := by
  have hm_pos : 0 < Nat.card X := Nat.card_pos; have hn_pos : 0 < Nat.card Y := Nat.card_pos
  have hm_q : (Nat.card X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hn_q : (Nat.card Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [natCard_eventuallyConstantPairs, Nat.card_prod, Nat.card_fun, Nat.card_fun]
  have hden1 : (Nat.card X : ℚ) ^ Nat.card Y =
      (Nat.card X : ℚ) ^ (Nat.card Y - 1) * (Nat.card X : ℚ) := by
    conv_lhs => rw [show Nat.card Y = (Nat.card Y - 1) + 1 by omega, pow_succ]
  have hden2 : (Nat.card Y : ℚ) ^ Nat.card X =
      (Nat.card Y : ℚ) ^ (Nat.card X - 1) * (Nat.card Y : ℚ) := by
    conv_lhs => rw [show Nat.card X = (Nat.card X - 1) + 1 by omega, pow_succ]
  push_cast; rw [hden1, hden2]
  have hden : ((Nat.card X : ℚ) ^ (Nat.card Y - 1) * (Nat.card Y : ℚ) ^ (Nat.card X - 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hm_q) (pow_ne_zero _ hn_q)
  field_simp [hden, hm_q, hn_q]

/-- Cast form of `prob_eventuallyConstantPair`: `(m + n - 1) / (m * n)` over `ℚ`. -/
theorem prob_eventuallyConstantPair_cast (X Y : Type*) [Finite X] [Nonempty X]
    [Finite Y] [Nonempty Y] :
    (Nat.card {fg : (X → Y) × (Y → X) // IsEventuallyConstantPair fg.1 fg.2} : ℚ) /
        (Nat.card ((X → Y) × (Y → X)) : ℚ) =
      ((Nat.card X : ℚ) + (Nat.card Y : ℚ) - 1) / ((Nat.card X : ℚ) * (Nat.card Y : ℚ)) := by
  rw [prob_eventuallyConstantPair]
  have h1 : 1 ≤ Nat.card X + Nat.card Y := by have hm : 0 < Nat.card X := Nat.card_pos; omega
  rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one, Nat.cast_mul]

end Enumeration

/-! ### 5. Concrete Intended-Domain Benchmarks and Witnesses -/

section Witnesses

/-- `completeBipartiteGraph (Fin 2) (Fin 3)` has `2^2 * 3^1 = 12` spanning trees. -/
theorem natCard_spanningTree_completeBipartiteGraph_fin_two_three :
    Nat.card (completeBipartiteGraph (Fin 2) (Fin 3)).SpanningTree = 12 := by
  rw [natCard_spanningTree_completeBipartiteGraph]; simp

/-- There are `2^2 * 3^1 * (2 + 3 - 1) = 48` eventually constant pairs for `(Fin 2, Fin 3)`. -/
theorem natCard_eventuallyConstantPairs_fin_two_three :
    Nat.card {fg : (Fin 2 → Fin 3) × (Fin 3 → Fin 2) //
      IsEventuallyConstantPair fg.1 fg.2} = 48 := by
  rw [natCard_eventuallyConstantPairs]; simp

/-- The probability that a pair for `(Fin 2, Fin 3)` is eventually constant is `2 / 3`. -/
theorem prob_eventuallyConstantPair_fin_two_three :
    (Nat.card {fg : (Fin 2 → Fin 3) × (Fin 3 → Fin 2) //
        IsEventuallyConstantPair fg.1 fg.2} : ℚ) /
      (Nat.card ((Fin 2 → Fin 3) × (Fin 3 → Fin 2)) : ℚ) = 2 / 3 := by
  rw [prob_eventuallyConstantPair_cast]; simp; norm_num

/-- Explicit positive and negative witnesses on `(Fin 2, Fin 3)`. -/
theorem exists_eventuallyConstantPair_and_not_fin_two_three :
    (∃ fg : (Fin 2 → Fin 3) × (Fin 3 → Fin 2), IsEventuallyConstantPair fg.1 fg.2) ∧
      (∃ fg : (Fin 2 → Fin 3) × (Fin 3 → Fin 2), ¬IsEventuallyConstantPair fg.1 fg.2) := by
  refine ⟨⟨(fun _ ↦ 0, fun _ ↦ 0), ?_⟩, ⟨(Fin.castSucc, fun y ↦ if y = 0 then 0 else 1), ?_⟩⟩
  · rw [isEventuallyConstantPair_iff, isEventuallyConstant_iff_exists_const]
    exact ⟨0, 1, fun _ ↦ rfl⟩
  · rw [isEventuallyConstantPair_iff, isEventuallyConstant_iff_exists_const]
    rintro ⟨_, _, hk⟩
    have hid : ((fun y : Fin 3 ↦ if y = 0 then (0 : Fin 2) else 1) ∘ Fin.castSucc) = id :=
      funext fun x ↦ by fin_cases x <;> rfl
    have h0 := hk 0; have h1 := hk 1; dsimp only at h0 h1
    rw [hid, Function.iterate_id] at h0 h1; exact Fin.zero_ne_one (h0.trans h1.symm)

end Witnesses

end Papers.arxiv_2512_03367
