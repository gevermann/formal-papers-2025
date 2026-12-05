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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.Gluing

/-!
# Prism Graphs, Edge-Glued Double Prisms, and Critical 2-Degenerate Graphs

This module formalizes the graph constructions from Section 3 of Dong–Gao–Liu (`arXiv:2501.12953`):
the prism graph `C^{\square}_m = C_m \square K_2`, the edge-glued double prism
`C^{\Join}_{2\ell}`, and the deleted double prism `C^{\Join-}_{2\ell}`.

## Main declarations

- `SimpleGraph.prismGraph`, `SimpleGraph.prismGraph_def`, `SimpleGraph.prismGraph_adj`,
  `SimpleGraph.card_prismGraph`, `SimpleGraph.prismGraph_isBipartiteWith_of_even`,
  `SimpleGraph.prismGraph_isBipartite_of_even`, `SimpleGraph.degree_prismGraph`.
- `SimpleGraph.prismEdgeSet`, `SimpleGraph.prismEdgeGlueIso`, `SimpleGraph.DoublePrismVertex`,
  `SimpleGraph.doublePrismInl`, `SimpleGraph.doublePrismInr`, `SimpleGraph.doublePrismLift`,
  `SimpleGraph.doublePrismGraph`, `SimpleGraph.doublePrismGraph_card`,
  `SimpleGraph.doublePrismGraph_card_seven`, `SimpleGraph.doublePrismGraph_isBipartite`,
  `SimpleGraph.doublePrismCopyOfCopies`, `SimpleGraph.doublePrismGraph_isContained_of_copies`,
  `SimpleGraph.doublePrismGraph_isContained_of_copy_pathProdK2`.
- `SimpleGraph.doublePrismDeletedEdges`, `SimpleGraph.doublePrismMinusGraph`,
  `SimpleGraph.doublePrismMinusGraph_le`, `SimpleGraph.doublePrismMinusGraph_isContained`,
  `SimpleGraph.extremalNumber_doublePrismMinusGraph_le`,
  `SimpleGraph.doublePrismMinusGraph_isBipartite`,
  `SimpleGraph.doublePrismMinusGraph_degree_zero_zero`,
  `SimpleGraph.doublePrismMinusGraph_degree_zero_one`,
  `SimpleGraph.doublePrismMinusGraph_degree_one_zero`,
  `SimpleGraph.doublePrismMinusGraph_degree_inl_of_ne`,
  `SimpleGraph.doublePrismMinusGraph_degree_inr_of_ne_zero`,
  `SimpleGraph.doublePrismMinusGraph_unique_degree_two`,
  `SimpleGraph.doublePrismMinusGraph_three_le_degree_of_ne`,
  `SimpleGraph.doublePrismMinusGraph_isSubgraphDegenerate_two`,
  `SimpleGraph.doublePrismMinusGraph_degeneracy_eq_two`,
  `SimpleGraph.doublePrismGraph_not_iso_of_ne`,
  `SimpleGraph.doublePrismMinusGraph_not_iso_of_ne`.

## Source correspondence

Corresponds to Section 3 (`\label{sec:example}`, Figure 2, and the Case 1 construction in the
proof of `\label{thm: 2-de}`) of `arXiv:2501.12953`.
-/

@[expose] public section

open SimpleGraph
open scoped SimpleGraph

namespace Papers.arxiv_2501_12953

private lemma cycleGraph_adj_iff_val {m : ℕ} (hm : 2 ≤ m) {u v : Fin m} :
    (cycleGraph m).Adj u v ↔
      (u.val + 1 = v.val ∨ (u.val + 1 = m ∧ v.val = 0)) ∨
      (v.val + 1 = u.val ∨ (v.val + 1 = m ∧ u.val = 0)) := by
  rw [cycleGraph_adj']
  have hsub : ∀ a b : Fin m, (a - b).val = 1 ↔
      b.val + 1 = a.val ∨ (b.val + 1 = m ∧ a.val = 0) := fun a b ↦ by
    by_cases hle : b ≤ a
    · rw [Fin.sub_val_of_le hle]; omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)]; omega
  rw [hsub u v, hsub v u]; exact or_comm

private lemma fin_two_ne_iff {a b : Fin 2} : a ≠ b ↔ a.val + b.val = 1 := by omega

private lemma fin_two_sub_val (j : Fin 2) : (1 - j).val = 1 - j.val := by
  have hj := j.isLt
  by_cases h : j.val = 0
  · obtain rfl : j = 0 := Fin.ext h; simp
  · obtain rfl : j = 1 := Fin.ext (by omega); simp

private lemma fin_two_eq_one_sub {a b : Fin 2} (h : a ≠ b) : b = 1 - a := by
  have := fin_two_ne_iff.mp h; have := fin_two_sub_val a; exact Fin.ext (by omega)

/-! ### 1. Prism Graphs `C^{\square}_m = C_m \square K_2` -/

section PrismGraph

/-- The prism graph `C^{\square}_m := C_m \square K_2` on `Fin m × Fin 2`. -/
def prismGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) := cycleGraph m □ completeGraph (Fin 2)

lemma prismGraph_def (m : ℕ) : prismGraph m = cycleGraph m □ completeGraph (Fin 2) := rfl

@[simp, grind =]
lemma prismGraph_adj {m : ℕ} {p q : Fin m × Fin 2} :
    (prismGraph m).Adj p q ↔
      ((cycleGraph m).Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1) := by
  simp [prismGraph, boxProd_adj]

/-- Decidability of adjacency in `SimpleGraph.prismGraph`. -/
instance instDecidableRelPrismGraphAdj (m : ℕ) : DecidableRel (prismGraph m).Adj :=
  fun _ _ ↦ decidable_of_iff _ prismGraph_adj.symm

/-- The prism graph `prismGraph m` has `2 * m` vertices. -/
theorem card_prismGraph (m : ℕ) : Fintype.card (Fin m × Fin 2) = 2 * m := by
  simp [Fintype.card_prod, mul_comm]

/-- Canonical parity bipartition of an even prism graph `prismGraph (2 * ℓ)`. -/
theorem prismGraph_isBipartiteWith_of_even (ℓ : ℕ) :
    (prismGraph (2 * ℓ)).IsBipartiteWith
      {p : Fin (2 * ℓ) × Fin 2 | (p.1.val + p.2.val) % 2 = 0}
      {p : Fin (2 * ℓ) × Fin 2 | (p.1.val + p.2.val) % 2 = 1} where
  disjoint := Set.disjoint_left.mpr fun _ h0 h1 ↦ by
    change (_ % 2 = 0) at h0; change (_ % 2 = 1) at h1; omega
  mem_of_adj p q hpq := by
    rw [prismGraph_adj] at hpq
    change ((p.1.val + p.2.val) % 2 = 0 ∧ (q.1.val + q.2.val) % 2 = 1) ∨
      ((p.1.val + p.2.val) % 2 = 1 ∧ (q.1.val + q.2.val) % 2 = 0)
    rcases hpq with ⟨hcyc, h2⟩ | ⟨h2, h1⟩
    · have hm : 2 ≤ 2 * ℓ := by by_contra hlt; exact absurd p.1.isLt (by omega)
      rw [cycleGraph_adj_iff_val hm] at hcyc
      have h2v : p.2.val = q.2.val := congrArg Fin.val h2; omega
    · have h1v : p.1.val = q.1.val := congrArg Fin.val h1
      have h2v : p.2.val + q.2.val = 1 := fin_two_ne_iff.mp h2; omega

/-- Every even prism graph `prismGraph (2 * ℓ)` is bipartite. -/
theorem prismGraph_isBipartite_of_even (ℓ : ℕ) : (prismGraph (2 * ℓ)).IsBipartite :=
  (prismGraph_isBipartiteWith_of_even ℓ).isBipartite

/-- Every prism graph `prismGraph m` with `3 ≤ m` is `3`-regular. -/
theorem degree_prismGraph {m : ℕ} (hm : 3 ≤ m) (p : Fin m × Fin 2) :
    (prismGraph m).degree p = 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← ncard_neighborSet, prismGraph_def, ncard_neighborSet, degree_boxProd,
    cycleGraph_degree_three_le]
  have hk2 : (completeGraph (Fin 2)).degree p.2 = 1 := by
    rw [degree, neighborFinset_top, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [hk2]

private lemma prismGraph_adj_cases_of_ne_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {i : Fin (2 * ℓ)} (hi0 : i.val ≠ 0) {j : Fin 2} {q : Fin (2 * ℓ) × Fin 2}
    (h : (prismGraph (2 * ℓ)).Adj (i, j) q) :
    q = (⟨(i.val + 1) % (2 * ℓ), Nat.mod_lt _ (by omega)⟩, j) ∨
    q = (⟨i.val - 1, by omega⟩, j) ∨ q = (i, 1 - j) := by
  obtain ⟨qi, qj⟩ := q; simp only [prismGraph_adj] at h
  rcases h with ⟨hcyc, hj⟩ | ⟨hne, hi⟩
  · rw [cycleGraph_adj_iff_val (by omega)] at hcyc
    rcases hcyc with (h1 | ⟨h1, h2⟩) | (h1 | ⟨_, h2⟩)
    · left; exact Prod.ext (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega))
        hj.symm
    · left; exact Prod.ext (Fin.ext (by dsimp only; rw [h1, Nat.mod_self, h2])) hj.symm
    · right; left; exact Prod.ext (Fin.ext (by dsimp only; omega)) hj.symm
    · omega
  · right; right; exact Prod.ext hi.symm (fin_two_eq_one_sub hne)

end PrismGraph

/-! ### 2. Edge-Glued Double Prism `C^{\Join}_{2\ell}` -/

section DoublePrism

/-- The `K₂`-type edge subset `{(0, 0), (0, 1)}` of `Fin m × Fin 2` (empty when `m = 0`). -/
def prismEdgeSet (m : ℕ) : Set (Fin m × Fin 2) := {p | p.1.val = 0}

lemma prismEdgeSet_def (m : ℕ) : prismEdgeSet m = {p : Fin m × Fin 2 | p.1.val = 0} := rfl
@[simp, grind =] lemma mem_prismEdgeSet {m : ℕ} {p : Fin m × Fin 2} :
    p ∈ prismEdgeSet m ↔ p.1.val = 0 := Iff.rfl

/-- Decidability of membership in `SimpleGraph.prismEdgeSet`. -/
instance instDecidablePredMemPrismEdgeSet (m : ℕ) : DecidablePred (· ∈ prismEdgeSet m) :=
  fun p ↦ inferInstanceAs (Decidable (p.1.val = 0))

/-- The identity isomorphism on the induced `K₂`-edge subgraph used to glue two prism graphs. -/
def prismEdgeGlueIso (m : ℕ) :
    (prismGraph m).induce (prismEdgeSet m) ≃g (prismGraph m).induce (prismEdgeSet m) := Iso.refl

lemma prismEdgeGlueIso_def (m : ℕ) : prismEdgeGlueIso m = Iso.refl := rfl
@[simp, grind =] lemma prismEdgeGlueIso_apply (m : ℕ) (x : prismEdgeSet m) :
    prismEdgeGlueIso m x = x := rfl
@[simp, grind =] lemma prismEdgeGlueIso_symm_apply (m : ℕ) (x : prismEdgeSet m) :
    (prismEdgeGlueIso m).symm x = x := rfl

/-- Decidability of the gluing equivalence relation for `SimpleGraph.prismEdgeGlueIso`. -/
instance instDecidableRelGluingSetoidPrism (m : ℕ) :
    DecidableRel (gluingSetoid (prismEdgeGlueIso m)).r
  | .inl a₁, .inl a₂ => inferInstanceAs (Decidable (a₁ = a₂))
  | .inr b₁, .inr b₂ => inferInstanceAs (Decidable (b₁ = b₂))
  | .inl a, .inr b => decidable_of_iff (a.1.val = 0 ∧ a = b) (by
      simp only [gluingSetoid_inl_inr, mem_prismEdgeSet, prismEdgeGlueIso_apply, Subtype.mk.injEq]
      exact ⟨fun ⟨ha, hab⟩ ↦ ⟨ha, hab ▸ ha, hab⟩, fun ⟨ha, _, hab⟩ ↦ ⟨ha, hab⟩⟩)
  | .inr b, .inl a => decidable_of_iff (a.1.val = 0 ∧ a = b) (by
      simp only [gluingSetoid_inr_inl, mem_prismEdgeSet, prismEdgeGlueIso_apply, Subtype.mk.injEq]
      exact ⟨fun ⟨ha, hab⟩ ↦ ⟨ha, hab ▸ ha, hab⟩, fun ⟨ha, _, hab⟩ ↦ ⟨ha, hab⟩⟩)

/-- The vertex type of the edge-glued double prism `C^{\Join}_{2\ell}`. -/
abbrev DoublePrismVertex (ℓ : ℕ) : Type := GluingVertex (prismEdgeGlueIso (2 * ℓ))

/-- Canonical inclusion of the first prism copy into `DoublePrismVertex ℓ`. -/
def doublePrismInl (ℓ : ℕ) (p : Fin (2 * ℓ) × Fin 2) : DoublePrismVertex ℓ :=
  gluingInl (prismEdgeGlueIso (2 * ℓ)) p

/-- Canonical inclusion of the second prism copy into `DoublePrismVertex ℓ`. -/
def doublePrismInr (ℓ : ℕ) (p : Fin (2 * ℓ) × Fin 2) : DoublePrismVertex ℓ :=
  gluingInr (prismEdgeGlueIso (2 * ℓ)) p

lemma doublePrismInl_def (ℓ : ℕ) (p : Fin (2 * ℓ) × Fin 2) :
    doublePrismInl ℓ p = gluingInl (prismEdgeGlueIso (2 * ℓ)) p := rfl
lemma doublePrismInr_def (ℓ : ℕ) (p : Fin (2 * ℓ) × Fin 2) :
    doublePrismInr ℓ p = gluingInr (prismEdgeGlueIso (2 * ℓ)) p := rfl

/-- `SimpleGraph.doublePrismInl` is injective. -/
theorem doublePrismInl_injective (ℓ : ℕ) : Function.Injective (doublePrismInl ℓ) :=
  gluingInl_injective _

/-- `SimpleGraph.doublePrismInr` is injective. -/
theorem doublePrismInr_injective (ℓ : ℕ) : Function.Injective (doublePrismInr ℓ) :=
  gluingInr_injective _

@[simp, grind =] lemma doublePrismInl_inj {ℓ : ℕ} {p q : Fin (2 * ℓ) × Fin 2} :
    doublePrismInl ℓ p = doublePrismInl ℓ q ↔ p = q := (doublePrismInl_injective ℓ).eq_iff
@[simp, grind =] lemma doublePrismInr_inj {ℓ : ℕ} {p q : Fin (2 * ℓ) × Fin 2} :
    doublePrismInr ℓ p = doublePrismInr ℓ q ↔ p = q := (doublePrismInr_injective ℓ).eq_iff

@[simp, grind =] lemma doublePrismInl_eq_doublePrismInr_iff {ℓ : ℕ} {p q : Fin (2 * ℓ) × Fin 2} :
    doublePrismInl ℓ p = doublePrismInr ℓ q ↔ p.1.val = 0 ∧ p = q := by
  change gluingInl _ p = gluingInr _ q ↔ _; rw [gluingInl_eq_gluingInr_iff]
  simp only [mem_prismEdgeSet, prismEdgeGlueIso_apply, Subtype.mk.injEq]
  exact ⟨fun ⟨hp, _, hpq⟩ ↦ ⟨hp, hpq⟩, fun ⟨hp, hpq⟩ ↦ ⟨hp, hpq ▸ hp, hpq⟩⟩

@[simp, grind =] lemma doublePrismInr_eq_doublePrismInl_iff {ℓ : ℕ} {q p : Fin (2 * ℓ) × Fin 2} :
    doublePrismInr ℓ q = doublePrismInl ℓ p ↔ p.1.val = 0 ∧ p = q := by
  rw [eq_comm, doublePrismInl_eq_doublePrismInr_iff]

lemma doublePrismInl_eq_doublePrismInr_of_val_zero {ℓ : ℕ} {p : Fin (2 * ℓ) × Fin 2}
    (hp : p.1.val = 0) : doublePrismInl ℓ p = doublePrismInr ℓ p :=
  doublePrismInl_eq_doublePrismInr_iff.mpr ⟨hp, rfl⟩

private lemma doublePrismVertex_cases {ℓ : ℕ} (v : DoublePrismVertex ℓ) :
    (∃ p, doublePrismInl ℓ p = v) ∨ (∃ q, q.1.val ≠ 0 ∧ doublePrismInr ℓ q = v) := by
  rcases gluingVertex_eq_inl_or_inr (prismEdgeGlueIso (2 * ℓ)) v with ⟨p, hp⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨p, hp⟩
  · by_cases hq0 : q.1.val = 0
    · exact Or.inl ⟨q, (doublePrismInl_eq_doublePrismInr_of_val_zero hq0).trans hq⟩
    · exact Or.inr ⟨q, hq0, hq⟩

/-- Lift a pair of maps on `Fin (2 * ℓ) × Fin 2` agreeing on `p.1.val = 0` to
`DoublePrismVertex ℓ`. -/
def doublePrismLift {α : Type*} {ℓ : ℕ} (f₁ f₂ : Fin (2 * ℓ) × Fin 2 → α)
    (hagree : ∀ p : Fin (2 * ℓ) × Fin 2, p.1.val = 0 → f₁ p = f₂ p) :
    DoublePrismVertex ℓ → α :=
  Quotient.lift (Sum.elim f₁ f₂) (by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · change (gluingSetoid _).r _ _ at h; rw [gluingSetoid_inl_inl] at h; subst h; rfl
    · change (gluingSetoid _).r _ _ at h; rw [gluingSetoid_inl_inr] at h
      obtain ⟨ha, _, hEq⟩ := h; obtain rfl : a₁ = b₂ := congrArg Subtype.val hEq; exact hagree a₁ ha
    · change (gluingSetoid _).r _ _ at h; rw [gluingSetoid_inr_inl] at h
      obtain ⟨ha, _, hEq⟩ := h; obtain rfl : a₂ = b₁ := congrArg Subtype.val hEq
      exact (hagree a₂ ha).symm
    · change (gluingSetoid _).r _ _ at h; rw [gluingSetoid_inr_inr] at h; subst h; rfl)

@[simp, grind =] lemma doublePrismLift_inl {α : Type*} {ℓ : ℕ} (f₁ f₂ : Fin (2 * ℓ) × Fin 2 → α)
    (hagree : ∀ p : Fin (2 * ℓ) × Fin 2, p.1.val = 0 → f₁ p = f₂ p) (p : Fin (2 * ℓ) × Fin 2) :
    doublePrismLift f₁ f₂ hagree (doublePrismInl ℓ p) = f₁ p := rfl
@[simp, grind =] lemma doublePrismLift_inr {α : Type*} {ℓ : ℕ} (f₁ f₂ : Fin (2 * ℓ) × Fin 2 → α)
    (hagree : ∀ p : Fin (2 * ℓ) × Fin 2, p.1.val = 0 → f₁ p = f₂ p) (p : Fin (2 * ℓ) × Fin 2) :
    doublePrismLift f₁ f₂ hagree (doublePrismInr ℓ p) = f₂ p := rfl

/-- The edge-glued double prism `C^{\Join}_{2\ell}`, obtained by gluing two copies of
`prismGraph (2 * ℓ)` along the single `K₂`-type edge `{(0, 0), (0, 1)}`. -/
def doublePrismGraph (ℓ : ℕ) : SimpleGraph (DoublePrismVertex ℓ) :=
  glue (prismEdgeGlueIso (2 * ℓ))

lemma doublePrismGraph_def (ℓ : ℕ) : doublePrismGraph ℓ = glue (prismEdgeGlueIso (2 * ℓ)) := rfl
@[simp, grind =] lemma doublePrismGraph_adj_inl_inl {ℓ : ℕ} {p q : Fin (2 * ℓ) × Fin 2} :
    (doublePrismGraph ℓ).Adj (doublePrismInl ℓ p) (doublePrismInl ℓ q) ↔
      (prismGraph (2 * ℓ)).Adj p q := glue_adj_inl_inl _ p q
@[simp, grind =] lemma doublePrismGraph_adj_inr_inr {ℓ : ℕ} {p q : Fin (2 * ℓ) × Fin 2} :
    (doublePrismGraph ℓ).Adj (doublePrismInr ℓ p) (doublePrismInr ℓ q) ↔
      (prismGraph (2 * ℓ)).Adj p q := glue_adj_inr_inr _ p q

@[simp, grind =] lemma doublePrismGraph_adj_inl_inr {ℓ : ℕ} {p q : Fin (2 * ℓ) × Fin 2} :
    (doublePrismGraph ℓ).Adj (doublePrismInl ℓ p) (doublePrismInr ℓ q) ↔
      (p.1.val = 0 ∨ q.1.val = 0) ∧ (prismGraph (2 * ℓ)).Adj p q := by
  refine ⟨?_, ?_⟩
  · rintro (⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩)
    · obtain rfl : a₁ = p := doublePrismInl_inj.mp h₁
      obtain ⟨ha₂, rfl⟩ := doublePrismInl_eq_doublePrismInr_iff.mp h₂; exact ⟨Or.inr ha₂, hadj⟩
    · obtain rfl : b₂ = q := doublePrismInr_inj.mp h₂
      obtain ⟨hp, rfl⟩ := doublePrismInr_eq_doublePrismInl_iff.mp h₁; exact ⟨Or.inl hp, hadj⟩
  · rintro ⟨hp | hq, hadj⟩
    · rw [doublePrismInl_eq_doublePrismInr_of_val_zero hp]
      exact doublePrismGraph_adj_inr_inr.mpr hadj
    · rw [← doublePrismInl_eq_doublePrismInr_of_val_zero hq]
      exact doublePrismGraph_adj_inl_inl.mpr hadj

@[simp, grind =] lemma doublePrismGraph_adj_inr_inl {ℓ : ℕ} {q p : Fin (2 * ℓ) × Fin 2} :
    (doublePrismGraph ℓ).Adj (doublePrismInr ℓ q) (doublePrismInl ℓ p) ↔
      (p.1.val = 0 ∨ q.1.val = 0) ∧ (prismGraph (2 * ℓ)).Adj p q := by
  rw [adj_comm, doublePrismGraph_adj_inl_inr]

/-- Decidability of adjacency in `SimpleGraph.doublePrismGraph`. -/
instance instDecidableRelDoublePrismGraphAdj (ℓ : ℕ) :
    DecidableRel (doublePrismGraph ℓ).Adj := fun u v ↦
  Quotient.recOnSubsingleton₂ u v fun x y ↦ match x, y with
    | .inl p, .inl q =>
        decidable_of_iff _ (doublePrismGraph_adj_inl_inl (ℓ := ℓ) (p := p) (q := q)).symm
    | .inr p, .inr q =>
        decidable_of_iff _ (doublePrismGraph_adj_inr_inr (ℓ := ℓ) (p := p) (q := q)).symm
    | .inl p, .inr q =>
        decidable_of_iff _ (doublePrismGraph_adj_inl_inr (ℓ := ℓ) (p := p) (q := q)).symm
    | .inr q, .inl p =>
        decidable_of_iff _ (doublePrismGraph_adj_inr_inl (ℓ := ℓ) (q := q) (p := p)).symm

/-- For every `1 ≤ ℓ`, the edge-glued double prism `C^{\Join}_{2\ell}` has `8 * ℓ - 2` vertices. -/
theorem doublePrismGraph_card {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Fintype.card (DoublePrismVertex ℓ) = 8 * ℓ - 2 := by
  have hadd := card_gluingVertex_add (prismEdgeGlueIso (2 * ℓ))
  have hS : Fintype.card (prismEdgeSet (2 * ℓ)) = 2 := by
    have heq : prismEdgeSet (2 * ℓ) ≃ Fin 2 :=
      { toFun := fun p ↦ p.1.2, invFun := fun j ↦ ⟨(⟨0, by omega⟩, j), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hi⟩ ↦ Subtype.ext (Prod.ext (Fin.ext hi.symm) rfl)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  have hV : Fintype.card (Fin (2 * ℓ) × Fin 2) = 4 * ℓ := by rw [card_prismGraph]; omega
  change Fintype.card (DoublePrismVertex ℓ) + _ = _ at hadd
  rw [hS, hV] at hadd; omega

/-- The smallest member `C^{\Join}_{14}` (`ℓ = 7`) of the family has `54` vertices. -/
theorem doublePrismGraph_card_seven : Fintype.card (DoublePrismVertex 7) = 54 := by
  rw [doublePrismGraph_card (by omega)]

/-- The edge-glued double prism `doublePrismGraph ℓ` is bipartite for every `ℓ : ℕ`. -/
theorem doublePrismGraph_isBipartite (ℓ : ℕ) : (doublePrismGraph ℓ).IsBipartite := by
  let col : DoublePrismVertex ℓ → Fin 2 :=
    doublePrismLift
      (fun p ↦ ⟨(p.1.val + p.2.val) % 2, Nat.mod_lt _ (by decide)⟩)
      (fun p ↦ ⟨(p.1.val + p.2.val) % 2, Nat.mod_lt _ (by decide)⟩) (fun _ _ ↦ rfl)
  refine ⟨Coloring.mk col ?_⟩
  have hprism : ∀ p q : Fin (2 * ℓ) × Fin 2, (prismGraph (2 * ℓ)).Adj p q →
      (p.1.val + p.2.val) % 2 ≠ (q.1.val + q.2.val) % 2 := fun p q hpq ↦ by
    rcases (prismGraph_isBipartiteWith_of_even ℓ).mem_of_adj hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · change (_ % 2 = 0) at hp; change (_ % 2 = 1) at hq; omega
    · change (_ % 2 = 1) at hp; change (_ % 2 = 0) at hq; omega
  rintro u v (⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩) heq
  · exact hprism a₁ a₂ hadj (congrArg Fin.val heq)
  · exact hprism b₁ b₂ hadj (congrArg Fin.val heq)

/-- Gluing two copies of `prismGraph (2 * ℓ)` in `G` that agree on the glued `K₂`-edge
`{(0, 0), (0, 1)}` and are disjoint elsewhere yields a copy of `doublePrismGraph ℓ` in `G`. -/
def doublePrismCopyOfCopies {V : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    (f₁ f₂ : Copy (prismGraph (2 * ℓ)) G)
    (hagree : ∀ p : Fin (2 * ℓ) × Fin 2, p.1.val = 0 → f₁ p = f₂ p)
    (hdisj : ∀ p q : Fin (2 * ℓ) × Fin 2, f₁ p = f₂ q →
      p.1.val = 0 ∧ q.1.val = 0 ∧ p.2 = q.2) :
    Copy (doublePrismGraph ℓ) G where
  toHom :=
    { toFun := doublePrismLift f₁ f₂ hagree
      map_rel' := by
        rintro u v (⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩)
        · exact f₁.toHom.map_adj hadj
        · exact f₂.toHom.map_adj hadj }
  injective' := fun u v heq ↦ Quotient.inductionOn₂ u v (fun x y h ↦ by
    rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
    · exact congrArg (doublePrismInl ℓ) (f₁.injective h)
    · obtain ⟨ha, hb, h2⟩ := hdisj a₁ b₂ h
      exact doublePrismInl_eq_doublePrismInr_iff.mpr ⟨ha, Prod.ext (Fin.ext (ha.trans hb.symm)) h2⟩
    · obtain ⟨ha, hb, h2⟩ := hdisj a₂ b₁ h.symm
      exact doublePrismInr_eq_doublePrismInl_iff.mpr ⟨ha, Prod.ext (Fin.ext (ha.trans hb.symm)) h2⟩
    · exact congrArg (doublePrismInr ℓ) (f₂.injective h)) heq

/-- Gluing copy criterion for `doublePrismGraph ℓ`: if `G` contains two copies of
`prismGraph (2 * ℓ)` agreeing on `{(0, 0), (0, 1)}` and disjoint elsewhere, then
`doublePrismGraph ℓ ⊑ G`. -/
theorem doublePrismGraph_isContained_of_copies {V : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    (f₁ f₂ : Copy (prismGraph (2 * ℓ)) G)
    (hagree : ∀ p : Fin (2 * ℓ) × Fin 2, p.1.val = 0 → f₁ p = f₂ p)
    (hdisj : ∀ p q : Fin (2 * ℓ) × Fin 2, f₁ p = f₂ q →
      p.1.val = 0 ∧ q.1.val = 0 ∧ p.2 = q.2) :
    doublePrismGraph ℓ ⊑ G := ⟨doublePrismCopyOfCopies f₁ f₂ hagree hdisj⟩

private lemma copy_pathProdK2_mem_parts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {X Y : Set V} (hdisj : Disjoint X Y)
    (f : Copy (pathGraph k □ completeGraph (Fin 2)) (G.between X Y))
    (hk : 1 ≤ k) (h00 : f (⟨0, hk⟩, 0) ∈ X) :
    ∀ p : Fin k × Fin 2,
      ((p.1.val + p.2.val) % 2 = 0 → f p ∈ X) ∧ ((p.1.val + p.2.val) % 2 = 1 → f p ∈ Y) := by
  have hbip := between_isBipartiteWith (G := G) hdisj
  have hcol0 : ∀ (n : ℕ) (hn : n < k),
      (n % 2 = 0 → f (⟨n, hn⟩, 0) ∈ X) ∧ (n % 2 = 1 → f (⟨n, hn⟩, 0) ∈ Y) := fun n ↦ by
    induction n with
    | zero => intro _; exact ⟨fun _ ↦ h00, fun h ↦ absurd h (by decide)⟩
    | succ n ih =>
      intro hn
      have hadj : (G.between X Y).Adj (f (⟨n, Nat.lt_of_succ_lt hn⟩, 0)) (f (⟨n + 1, hn⟩, 0)) :=
        f.toHom.map_adj (boxProd_adj_left.mpr (pathGraph_adj.mpr (Or.inl rfl)))
      exact ⟨fun _ ↦ hbip.mem_of_mem_adj' ((ih _).2 (by omega)) hadj.symm,
        fun _ ↦ hbip.mem_of_mem_adj ((ih _).1 (by omega)) hadj⟩
  intro ⟨i, j⟩
  have h01 : (G.between X Y).Adj (f (i, 0)) (f (i, 1)) :=
    f.toHom.map_adj (boxProd_adj_right.mpr (show (0 : Fin 2) ≠ 1 by decide))
  by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj; simpa using hcol0 i.val i.isLt
  · obtain rfl : j = 1 := Fin.ext (by omega)
    exact ⟨fun h ↦ hbip.mem_of_mem_adj' ((hcol0 i.val i.isLt).2 (by simp at h; omega)) h01.symm,
      fun h ↦ hbip.mem_of_mem_adj ((hcol0 i.val i.isLt).1 (by simp at h; omega)) h01⟩

private lemma copy_pathProdK2_ne_xy {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {x y : V} {X Y : Set V} (hdisj : Disjoint X Y)
    (hX : ∀ w ∈ X, G.Adj x w) (hY : ∀ w ∈ Y, G.Adj y w) (hyX : y ∉ X) (hxY : x ∉ Y)
    (f : Copy (pathGraph k □ completeGraph (Fin 2)) (G.between X Y))
    (hk : 1 ≤ k) (h00 : f (⟨0, hk⟩, 0) ∈ X) (p : Fin k × Fin 2) :
    f p ≠ x ∧ f p ≠ y := by
  have hmem := copy_pathProdK2_mem_parts hdisj f hk h00 p
  rcases Nat.mod_two_eq_zero_or_one (p.1.val + p.2.val) with h0 | h1
  · have hx := hmem.1 h0; exact ⟨fun h ↦ (hX x (h ▸ hx)).ne rfl, fun h ↦ hyX (h ▸ hx)⟩
  · have hy := hmem.2 h1; exact ⟨fun h ↦ hxY (h ▸ hy), fun h ↦ (hY y (h ▸ hy)).ne rfl⟩

private lemma shiftedPathProd_eq_cases {V : Type*} {G : SimpleGraph V} {ℓ k : ℕ}
    {x y : V} (hxy : G.Adj x y) {X Y : Set V}
    (f : Copy (pathGraph k □ completeGraph (Fin 2)) (G.between X Y))
    (hf_ne : ∀ p, f p ≠ x ∧ f p ≠ y) {s₁ s₂ : ℕ} (hs₁ : s₁ + (2 * ℓ - 1) ≤ k)
    (hs₂ : s₂ + (2 * ℓ - 1) ≤ k) {p q : Fin (2 * ℓ) × Fin 2}
    (heq : (if p.1.val = 0 then (if p.2.val = 0 then x else y)
            else f (⟨s₁ + (p.1.val - 1), by omega⟩, p.2)) =
           (if q.1.val = 0 then (if q.2.val = 0 then x else y)
            else f (⟨s₂ + (q.1.val - 1), by omega⟩, q.2))) :
    (p.1.val = 0 ∧ q.1.val = 0 ∧ p.2 = q.2) ∨
    (p.1.val ≠ 0 ∧ q.1.val ≠ 0 ∧ s₁ + (p.1.val - 1) = s₂ + (q.1.val - 1) ∧ p.2 = q.2) := by
  by_cases hp0 : p.1.val = 0 <;> by_cases hq0 : q.1.val = 0 <;>
    simp only [hp0, hq0, ↓reduceIte] at heq
  · refine Or.inl ⟨hp0, hq0, Fin.ext ?_⟩
    by_cases hj1 : p.2.val = 0 <;> by_cases hj2 : q.2.val = 0 <;>
      simp only [hj1, hj2, ↓reduceIte] at heq
    · omega
    · exact absurd heq hxy.ne
    · exact absurd heq.symm hxy.ne
    · omega
  · split_ifs at heq
    · exact absurd heq.symm (hf_ne _).1
    · exact absurd heq.symm (hf_ne _).2
  · split_ifs at heq
    · exact absurd heq (hf_ne _).1
    · exact absurd heq (hf_ne _).2
  · have hfq := f.injective heq
    have h1 := congrArg (fun r : Fin k × Fin 2 ↦ r.1.val) hfq; dsimp only at h1
    exact Or.inr ⟨hp0, hq0, h1, (Prod.mk.inj hfq).2⟩

private def prismCopyOfPathProdShift {V : Type*} {G : SimpleGraph V} {ℓ k : ℕ}
    (hℓ : 2 ≤ ℓ) {x y : V} (hxy : G.Adj x y) {X Y : Set V}
    (hdisj : Disjoint X Y) (hX : ∀ w ∈ X, G.Adj x w) (hY : ∀ w ∈ Y, G.Adj y w)
    (hyX : y ∉ X) (hxY : x ∉ Y)
    (f : Copy (pathGraph k □ completeGraph (Fin 2)) (G.between X Y))
    (hk : 1 ≤ k) (h00 : f (⟨0, hk⟩, 0) ∈ X)
    (s : ℕ) (hs_even : s % 2 = 0) (hs_bound : s + (2 * ℓ - 1) ≤ k) :
    Copy (prismGraph (2 * ℓ)) G := by
  have hmem := copy_pathProdK2_mem_parts hdisj f hk h00
  have hf_ne := copy_pathProdK2_ne_xy hdisj hX hY hyX hxY f hk h00
  let g : Fin (2 * ℓ) × Fin 2 → V := fun p ↦
    if p.1.val = 0 then (if p.2.val = 0 then x else y)
    else f (⟨s + (p.1.val - 1), by omega⟩, p.2)
  refine ⟨⟨g, ?_⟩, fun p q h ↦ ?_⟩
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq; simp only [prismGraph_adj] at hpq
    rcases hpq with ⟨hcyc, rfl⟩ | ⟨hne, rfl⟩
    · rw [cycleGraph_adj_iff_val (by omega)] at hcyc
      have hend : ∀ (r : ℕ) (hr : r < k), r % 2 = 0 →
          G.Adj (if j₁.val = 0 then x else y) (f (⟨r, hr⟩, j₁)) := fun r hr hrev ↦ by
        by_cases hj : j₁.val = 0
        · obtain rfl : j₁ = 0 := Fin.ext hj
          simpa using hX _ ((hmem (⟨r, hr⟩, 0)).1 (by simp; omega))
        · obtain rfl : j₁ = 1 := Fin.ext (by omega)
          simpa using hY _ ((hmem (⟨r, hr⟩, 1)).2 (by simp; omega))
      by_cases hp0 : i₁.val = 0
      · have hq0 : i₂.val ≠ 0 := by omega
        simp only [g, hp0, hq0, ↓reduceIte]; exact hend (s + (i₂.val - 1)) (by omega) (by omega)
      · by_cases hq0 : i₂.val = 0
        · simp only [g, hp0, hq0, ↓reduceIte]
          exact (hend (s + (i₁.val - 1)) (by omega) (by omega)).symm
        · simp only [g, hp0, hq0, ↓reduceIte]
          have hpath : (pathGraph k).Adj ⟨s + (i₁.val - 1), by omega⟩
              ⟨s + (i₂.val - 1), by omega⟩ := by rw [pathGraph_adj]; dsimp only; omega
          exact (f.toHom.map_adj (boxProd_adj_left.mpr hpath)).1
    · by_cases hp0 : i₁.val = 0
      · simp only [g, hp0, ↓reduceIte]
        have hnv : j₁.val ≠ j₂.val := fun hv ↦ hne (Fin.ext hv)
        by_cases hj1 : j₁.val = 0
        · have hj2 : j₂.val ≠ 0 := by omega
          simp [hj1, hj2, hxy]
        · have hj2 : j₂.val = 0 := by omega
          simp [hj1, hj2, hxy.symm]
      · simp only [g, hp0, ↓reduceIte]
        exact (f.toHom.map_adj (boxProd_adj_right.mpr hne)).1
  · rcases shiftedPathProd_eq_cases hxy f hf_ne hs_bound hs_bound h with
      ⟨hp0, hq0, h2⟩ | ⟨hp0, hq0, h1, h2⟩
    · exact Prod.ext (Fin.ext (hp0.trans hq0.symm)) h2
    · exact Prod.ext (Fin.ext (by omega)) h2

/-- Building `C^{\Join}_{2\ell}` from a copy of `P_{4\ell} \square K_2` inside `G.between X Y`
together with an edge `x ~ y` where `X ⊆ N(x) \ {y}` and `Y ⊆ N(y) \ {x}` are disjoint. -/
theorem doublePrismGraph_isContained_of_copy_pathProdK2 {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x y : V} (hxy : G.Adj x y) {X Y : Set V}
    (hdisj : Disjoint X Y) (hX : ∀ w ∈ X, G.Adj x w) (hY : ∀ w ∈ Y, G.Adj y w)
    (hyX : y ∉ X) (hxY : x ∉ Y)
    (hcopy : pathGraph (4 * ℓ + 1) □ completeGraph (Fin 2) ⊑ G.between X Y) :
    doublePrismGraph ℓ ⊑ G := by
  obtain ⟨f₀⟩ := hcopy
  let flipIso :
      pathGraph (4 * ℓ + 1) □ completeGraph (Fin 2) ≃g
      pathGraph (4 * ℓ + 1) □ completeGraph (Fin 2) :=
    { toFun := fun p ↦ (p.1, 1 - p.2), invFun := fun p ↦ (p.1, 1 - p.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by simp)
      map_rel_iff' := fun {p q} ↦ by
        change (pathGraph (4 * ℓ + 1) □ completeGraph (Fin 2)).Adj (p.1, 1 - p.2) (q.1, 1 - q.2) ↔ _
        simp only [boxProd_adj, top_adj, ne_eq]
        have hsub : 1 - p.2 = 1 - q.2 ↔ p.2 = q.2 := by
          simp only [Fin.ext_iff, fin_two_sub_val]; omega
        rw [hsub] }
  have hk : 1 ≤ 4 * ℓ + 1 := by omega
  have h0adj : (G.between X Y).Adj (f₀ (⟨0, hk⟩, 0)) (f₀ (⟨0, hk⟩, 1)) :=
    f₀.toHom.map_adj (boxProd_adj_right.mpr (show (0 : Fin 2) ≠ 1 by decide))
  have ⟨f, h00⟩ : ∃ f : Copy (pathGraph (4 * ℓ + 1) □ completeGraph (Fin 2)) (G.between X Y),
      f (⟨0, hk⟩, 0) ∈ X := by
    rcases (between_isBipartiteWith hdisj).mem_of_adj h0adj with ⟨h0, _⟩ | ⟨_, h1⟩
    · exact ⟨f₀, h0⟩
    · exact ⟨f₀.comp flipIso.toCopy, by simpa [flipIso] using h1⟩
  let f₁ := prismCopyOfPathProdShift hℓ hxy hdisj hX hY hyX hxY f hk h00 0 (by omega) (by omega)
  let f₂ := prismCopyOfPathProdShift hℓ hxy hdisj hX hY hyX hxY f hk h00
    (2 * ℓ) (by omega) (by omega)
  have hf_ne := copy_pathProdK2_ne_xy hdisj hX hY hyX hxY f hk h00
  refine doublePrismGraph_isContained_of_copies f₁ f₂ (fun p hp ↦ by
    change (if p.1.val = 0 then _ else _) = (if p.1.val = 0 then _ else _); simp [hp]) ?_
  intro p q heq
  rcases shiftedPathProd_eq_cases hxy f hf_ne (s₁ := 0) (s₂ := 2 * ℓ) (by omega) (by omega) heq with
    h0 | ⟨_, _, h1, _⟩
  · exact h0
  · omega

end DoublePrism

/-! ### 3. Deleted Double Prism `C^{\Join-}_{2\ell}` and Critical `2`-Degeneracy -/

section DoublePrismMinus

/-- The two edges removed from `doublePrismGraph ℓ` to form `doublePrismMinusGraph ℓ`:
the glued `K₂`-edge `{(0, 0), (0, 1)}` and the first-copy cycle edge `{(0, 0), (1, 0)}`
(empty when `ℓ = 0`). -/
def doublePrismDeletedEdges (ℓ : ℕ) : Set (Sym2 (DoublePrismVertex ℓ)) :=
  if h : 1 ≤ ℓ then
    {s(doublePrismInl ℓ (⟨0, by omega⟩, 0), doublePrismInl ℓ (⟨0, by omega⟩, 1)),
     s(doublePrismInl ℓ (⟨0, by omega⟩, 0), doublePrismInl ℓ (⟨1, by omega⟩, 0))}
  else ∅

lemma doublePrismDeletedEdges_def (ℓ : ℕ) :
    doublePrismDeletedEdges ℓ =
      if h : 1 ≤ ℓ then
        {s(doublePrismInl ℓ (⟨0, by omega⟩, 0), doublePrismInl ℓ (⟨0, by omega⟩, 1)),
         s(doublePrismInl ℓ (⟨0, by omega⟩, 0), doublePrismInl ℓ (⟨1, by omega⟩, 0))}
      else ∅ := rfl

lemma doublePrismDeletedEdges_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    doublePrismDeletedEdges ℓ =
      {s(doublePrismInl ℓ (⟨0, by omega⟩, 0), doublePrismInl ℓ (⟨0, by omega⟩, 1)),
       s(doublePrismInl ℓ (⟨0, by omega⟩, 0), doublePrismInl ℓ (⟨1, by omega⟩, 0))} :=
  dite_eq_left hℓ

/-- Decidability of membership in `SimpleGraph.doublePrismDeletedEdges`. -/
instance instDecidablePredMemDoublePrismDeletedEdges (ℓ : ℕ) :
    DecidablePred (· ∈ doublePrismDeletedEdges ℓ) := fun _ ↦ by
  by_cases h : 1 ≤ ℓ
  · rw [doublePrismDeletedEdges_of_one_le h]; infer_instance
  · have : doublePrismDeletedEdges ℓ = ∅ := dite_eq_right h; rw [this]; infer_instance

/-- The deleted double prism `C^{\Join-}_{2\ell}`, obtained from `doublePrismGraph ℓ` by deleting
the glued `K₂`-edge and one cycle edge incident to `(0, 0)`. -/
def doublePrismMinusGraph (ℓ : ℕ) : SimpleGraph (DoublePrismVertex ℓ) :=
  (doublePrismGraph ℓ).deleteEdges (doublePrismDeletedEdges ℓ)

lemma doublePrismMinusGraph_def (ℓ : ℕ) :
    doublePrismMinusGraph ℓ = (doublePrismGraph ℓ).deleteEdges (doublePrismDeletedEdges ℓ) := rfl

@[simp, grind =] lemma doublePrismMinusGraph_adj {ℓ : ℕ} {u v : DoublePrismVertex ℓ} :
    (doublePrismMinusGraph ℓ).Adj u v ↔
      (doublePrismGraph ℓ).Adj u v ∧ s(u, v) ∉ doublePrismDeletedEdges ℓ := deleteEdges_adj

/-- Decidability of adjacency in `SimpleGraph.doublePrismMinusGraph`. -/
instance instDecidableRelDoublePrismMinusGraphAdj (ℓ : ℕ) :
    DecidableRel (doublePrismMinusGraph ℓ).Adj :=
  inferInstanceAs (DecidableRel ((doublePrismGraph ℓ).deleteEdges (doublePrismDeletedEdges ℓ)).Adj)

/-- `doublePrismMinusGraph ℓ` is a spanning subgraph of `doublePrismGraph ℓ`. -/
theorem doublePrismMinusGraph_le (ℓ : ℕ) : doublePrismMinusGraph ℓ ≤ doublePrismGraph ℓ :=
  deleteEdges_le _

/-- `doublePrismMinusGraph ℓ` is contained in `doublePrismGraph ℓ`. -/
theorem doublePrismMinusGraph_isContained (ℓ : ℕ) :
    doublePrismMinusGraph ℓ ⊑ doublePrismGraph ℓ := IsContained.of_le (doublePrismMinusGraph_le ℓ)

/-- Extremal number monotonicity: `ex(n, C^{\Join-}_{2\ell}) ≤ ex(n, C^{\Join}_{2\ell})`. -/
theorem extremalNumber_doublePrismMinusGraph_le (n ℓ : ℕ) :
    extremalNumber n (doublePrismMinusGraph ℓ) ≤ extremalNumber n (doublePrismGraph ℓ) :=
  (doublePrismMinusGraph_isContained ℓ).extremalNumber_le

/-- The deleted double prism `doublePrismMinusGraph ℓ` is bipartite for every `ℓ : ℕ`. -/
theorem doublePrismMinusGraph_isBipartite (ℓ : ℕ) : (doublePrismMinusGraph ℓ).IsBipartite := by
  obtain ⟨c⟩ := doublePrismGraph_isBipartite ℓ
  exact ⟨Coloring.mk c fun h ↦ c.valid (doublePrismMinusGraph_le ℓ h)⟩

/-! #### Exact vertex degrees of `doublePrismMinusGraph ℓ` (`2 ≤ ℓ`) -/

private lemma doublePrismGraph_adj_zero_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : Fin 2)
    (w : DoublePrismVertex ℓ) :
    (doublePrismGraph ℓ).Adj (doublePrismInl ℓ (⟨0, by omega⟩, j)) w ↔
      w = doublePrismInl ℓ (⟨0, by omega⟩, 1 - j) ∨ w = doublePrismInl ℓ (⟨1, by omega⟩, j) ∨
      w = doublePrismInl ℓ (⟨2 * ℓ - 1, by omega⟩, j) ∨ w = doublePrismInr ℓ (⟨1, by omega⟩, j) ∨
      w = doublePrismInr ℓ (⟨2 * ℓ - 1, by omega⟩, j) := by
  rcases doublePrismVertex_cases w with ⟨⟨i, k⟩, rfl⟩ | ⟨⟨i, k⟩, hi0, rfl⟩
  · rw [doublePrismGraph_adj_inl_inl, prismGraph_adj]; dsimp only
    rw [cycleGraph_adj_iff_val (by omega)]
    simp only [doublePrismInl_inj, doublePrismInl_eq_doublePrismInr_iff, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro (⟨(h | ⟨h, _⟩) | (h | ⟨h, _⟩), rfl⟩ | ⟨hne, hi⟩)
      · exact Or.inr (Or.inl ⟨Fin.ext (by dsimp only; omega), rfl⟩)
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp only; omega), rfl⟩))
      · exact Or.inl ⟨hi.symm, fin_two_eq_one_sub hne⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h0, rfl, _⟩ | ⟨h0, rfl, _⟩)
      · refine Or.inr ⟨fun h ↦ ?_, rfl⟩
        have := congrArg Fin.val h; rw [fin_two_sub_val] at this; omega
      · exact Or.inl ⟨Or.inl (Or.inl rfl), rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inr ⟨by dsimp only; omega, trivial⟩), rfl⟩
      · simp at h0
      · dsimp only at h0; omega
  · rw [doublePrismGraph_adj_inl_inr, prismGraph_adj]; dsimp only at hi0 ⊢
    rw [cycleGraph_adj_iff_val (by omega)]
    simp only [doublePrismInr_eq_doublePrismInl_iff, doublePrismInr_inj, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨(h | ⟨h, _⟩) | (h | ⟨h, _⟩), rfl⟩ | ⟨_, hi⟩⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp only; omega), rfl⟩)))
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext (by dsimp only; omega), rfl⟩)))
      · exact absurd (congrArg Fin.val hi.symm) hi0
    · rintro (⟨_, rfl, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd rfl hi0
      · omega
      · omega
      · exact ⟨Or.inl trivial, Or.inl ⟨Or.inl (Or.inl rfl), rfl⟩⟩
      · exact ⟨Or.inl trivial, Or.inl ⟨Or.inr (Or.inr ⟨by dsimp only; omega, trivial⟩), rfl⟩⟩

private lemma neighborFinset_doublePrismMinus_zero_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).neighborFinset (doublePrismInl ℓ (⟨0, by omega⟩, 0)) =
      {doublePrismInl ℓ (⟨2 * ℓ - 1, by omega⟩, 0),
       doublePrismInr ℓ (⟨1, by omega⟩, 0), doublePrismInr ℓ (⟨2 * ℓ - 1, by omega⟩, 0)} := by
  ext w
  simp only [mem_neighborFinset, doublePrismMinusGraph_adj, doublePrismGraph_adj_zero_iff hℓ 0 w,
    doublePrismDeletedEdges_of_one_le (by omega : 1 ≤ ℓ), Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, Finset.mem_insert, Finset.mem_singleton, sub_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨h | h | h | h | h, hne1, hne2⟩
    · exact absurd (by rw [h]) hne1
    · exact absurd (by rw [h]) hne2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Fin.ext_iff], by simp [Fin.ext_iff]; omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩

private lemma neighborFinset_doublePrismMinus_zero_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).neighborFinset (doublePrismInl ℓ (⟨0, by omega⟩, 1)) =
      {doublePrismInl ℓ (⟨1, by omega⟩, 1), doublePrismInl ℓ (⟨2 * ℓ - 1, by omega⟩, 1),
       doublePrismInr ℓ (⟨1, by omega⟩, 1), doublePrismInr ℓ (⟨2 * ℓ - 1, by omega⟩, 1)} := by
  ext w
  simp only [mem_neighborFinset, doublePrismMinusGraph_adj, doublePrismGraph_adj_zero_iff hℓ 1 w,
    doublePrismDeletedEdges_of_one_le (by omega : 1 ≤ ℓ), Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, Finset.mem_insert, Finset.mem_singleton, sub_self]
  refine ⟨?_, ?_⟩
  · rintro ⟨h | h | h | h | h, hne1, _⟩
    · exact absurd (by rw [h, Sym2.eq_swap]) hne1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩

private lemma doublePrismGraph_neighborFinset_inl_of_ne_zero {ℓ : ℕ}
    {p : Fin (2 * ℓ) × Fin 2} (hp0 : p.1.val ≠ 0) :
    (doublePrismGraph ℓ).neighborFinset (doublePrismInl ℓ p) =
      ((prismGraph (2 * ℓ)).neighborFinset p).image (doublePrismInl ℓ) := by
  ext w; simp only [mem_neighborFinset, Finset.mem_image]
  refine ⟨fun hadj ↦ ?_, fun ⟨q, hpr, h⟩ ↦ h ▸ doublePrismGraph_adj_inl_inl.mpr hpr⟩
  rcases doublePrismVertex_cases w with ⟨q, rfl⟩ | ⟨q, hq0, rfl⟩
  · exact ⟨q, doublePrismGraph_adj_inl_inl.mp hadj, rfl⟩
  · obtain ⟨h0 | h0, _⟩ := doublePrismGraph_adj_inl_inr.mp hadj
    · exact absurd h0 hp0
    · exact absurd h0 hq0

private lemma doublePrismGraph_neighborFinset_inr_of_ne_zero {ℓ : ℕ}
    {p : Fin (2 * ℓ) × Fin 2} (hp0 : p.1.val ≠ 0) :
    (doublePrismGraph ℓ).neighborFinset (doublePrismInr ℓ p) =
      ((prismGraph (2 * ℓ)).neighborFinset p).image (doublePrismInr ℓ) := by
  ext w; simp only [mem_neighborFinset, Finset.mem_image]
  refine ⟨fun hadj ↦ ?_, fun ⟨q, hpr, h⟩ ↦ h ▸ doublePrismGraph_adj_inr_inr.mpr hpr⟩
  rcases doublePrismVertex_cases w with ⟨q, rfl⟩ | ⟨q, _, rfl⟩
  · obtain ⟨hq0 | h0, hpr⟩ := doublePrismGraph_adj_inr_inl.mp hadj
    · exact ⟨q, hpr.symm, (doublePrismInl_eq_doublePrismInr_of_val_zero hq0).symm⟩
    · exact absurd h0 hp0
  · exact ⟨q, doublePrismGraph_adj_inr_inr.mp hadj, rfl⟩

private lemma neighborFinset_doublePrismMinus_one_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).neighborFinset (doublePrismInl ℓ (⟨1, by omega⟩, 0)) =
      {doublePrismInl ℓ (⟨2, by omega⟩, 0), doublePrismInl ℓ (⟨1, by omega⟩, 1)} := by
  ext w
  rw [mem_neighborFinset, doublePrismMinusGraph_adj, ← mem_neighborFinset,
    doublePrismGraph_neighborFinset_inl_of_ne_zero (by simp), Finset.mem_image,
    doublePrismDeletedEdges_of_one_le (by omega : 1 ≤ ℓ)]
  simp only [mem_neighborFinset, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨q, hpr, rfl⟩, _, hne2⟩
    rcases prismGraph_adj_cases_of_ne_zero hℓ (by simp) hpr with rfl | rfl | rfl
    · left; congr 1
      exact Prod.ext (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 2 * ℓ)])) rfl
    · exfalso; exact hne2 (by simp)
    · right; rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨(⟨2, by omega⟩, 0), ?_, rfl⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
      rw [prismGraph_adj]; left; refine ⟨?_, rfl⟩
      dsimp only; rw [cycleGraph_adj_iff_val (by omega)]; left; left; rfl
    · refine ⟨⟨(⟨1, by omega⟩, 1), ?_, rfl⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
      rw [prismGraph_adj]; right; exact ⟨show (0 : Fin 2) ≠ 1 by decide, rfl⟩

/-- In `doublePrismMinusGraph ℓ` (`2 ≤ ℓ`), the glued vertex `(0, 0)` has degree `3`. -/
theorem doublePrismMinusGraph_degree_zero_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).degree (doublePrismInl ℓ (⟨0, by omega⟩, 0)) = 3 := by
  rw [degree, neighborFinset_doublePrismMinus_zero_zero hℓ,
    Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff] <;> omega

/-- In `doublePrismMinusGraph ℓ` (`2 ≤ ℓ`), the glued vertex `(0, 1)` has degree `4`. -/
theorem doublePrismMinusGraph_degree_zero_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).degree (doublePrismInl ℓ (⟨0, by omega⟩, 1)) = 4 := by
  rw [degree, neighborFinset_doublePrismMinus_zero_one hℓ,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] <;>
    simp [Fin.ext_iff] <;> omega

/-- In `doublePrismMinusGraph ℓ` (`2 ≤ ℓ`), the vertex `inl (1, 0)` has degree `2`. -/
theorem doublePrismMinusGraph_degree_one_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).degree (doublePrismInl ℓ (⟨1, by omega⟩, 0)) = 2 := by
  rw [degree, neighborFinset_doublePrismMinus_one_zero hℓ, Finset.card_pair]; simp [Fin.ext_iff]

/-- Every non-glued vertex in the first copy other than `(1, 0)` has degree `3` in
`doublePrismMinusGraph ℓ` (`2 ≤ ℓ`). -/
theorem doublePrismMinusGraph_degree_inl_of_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {p : Fin (2 * ℓ) × Fin 2} (hp0 : p.1.val ≠ 0) (hp1 : p ≠ (⟨1, by omega⟩, 0)) :
    (doublePrismMinusGraph ℓ).degree (doublePrismInl ℓ p) = 3 := by
  have hnf : (doublePrismMinusGraph ℓ).neighborFinset (doublePrismInl ℓ p) =
      (doublePrismGraph ℓ).neighborFinset (doublePrismInl ℓ p) := by
    ext w
    simp only [mem_neighborFinset, doublePrismMinusGraph_adj,
      doublePrismDeletedEdges_of_one_le (by omega : 1 ≤ ℓ), Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, and_iff_left_iff_imp]
    intro _
    refine ⟨?_, ?_⟩ <;> simp only [Sym2.eq_iff, doublePrismInl_inj, not_or, not_and]
    · exact ⟨fun h _ ↦ hp0 (by rw [h]), fun h _ ↦ hp0 (by rw [h])⟩
    · exact ⟨fun h _ ↦ hp0 (by rw [h]), fun h _ ↦ hp1 h⟩
  rw [degree, hnf, doublePrismGraph_neighborFinset_inl_of_ne_zero hp0,
    Finset.card_image_of_injective _ (doublePrismInl_injective ℓ), ← degree,
    degree_prismGraph (by omega)]

/-- Every non-glued vertex in the second copy has degree `3` in `doublePrismMinusGraph ℓ`
(`2 ≤ ℓ`). -/
theorem doublePrismMinusGraph_degree_inr_of_ne_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {p : Fin (2 * ℓ) × Fin 2} (hp0 : p.1.val ≠ 0) :
    (doublePrismMinusGraph ℓ).degree (doublePrismInr ℓ p) = 3 := by
  have hnf : (doublePrismMinusGraph ℓ).neighborFinset (doublePrismInr ℓ p) =
      (doublePrismGraph ℓ).neighborFinset (doublePrismInr ℓ p) := by
    ext w
    simp only [mem_neighborFinset, doublePrismMinusGraph_adj,
      doublePrismDeletedEdges_of_one_le (by omega : 1 ≤ ℓ), Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, and_iff_left_iff_imp]
    intro _
    refine ⟨?_, ?_⟩
    · simp only [Sym2.eq_iff, doublePrismInr_eq_doublePrismInl_iff, not_or, not_and]
      exact ⟨fun h _ ↦ hp0 (by rw [← h.2]), fun h _ ↦ hp0 (by rw [← h.2])⟩
    · simp only [Sym2.eq_iff, doublePrismInr_eq_doublePrismInl_iff, not_or, not_and]
      exact ⟨fun h _ ↦ hp0 (by rw [← h.2]), fun h _ ↦ absurd h.1 (by decide)⟩
  rw [degree, hnf, doublePrismGraph_neighborFinset_inr_of_ne_zero hp0,
    Finset.card_image_of_injective _ (doublePrismInr_injective ℓ), ← degree,
    degree_prismGraph (by omega)]

/-- Every vertex of `doublePrismMinusGraph ℓ` (`2 ≤ ℓ`) other than `inl (1, 0)` has degree at
least `3`. -/
theorem doublePrismMinusGraph_three_le_degree_of_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {v : DoublePrismVertex ℓ} (hv : v ≠ doublePrismInl ℓ (⟨1, by omega⟩, 0)) :
    3 ≤ (doublePrismMinusGraph ℓ).degree v := by
  have hpos : 0 < 2 * ℓ := by omega
  rcases doublePrismVertex_cases v with ⟨⟨i, j⟩, rfl⟩ | ⟨p, hp0, rfl⟩
  · by_cases hi : i.val = 0
    · obtain rfl : i = ⟨0, hpos⟩ := Fin.ext hi
      by_cases hj : j.val = 0
      · obtain rfl : j = 0 := Fin.ext hj; rw [doublePrismMinusGraph_degree_zero_zero hℓ]
      · obtain rfl : j = 1 := Fin.ext (by omega)
        rw [doublePrismMinusGraph_degree_zero_one hℓ]; omega
    · rw [doublePrismMinusGraph_degree_inl_of_ne hℓ hi (fun h ↦ hv (congrArg _ h))]
  · rw [doublePrismMinusGraph_degree_inr_of_ne_zero hℓ hp0]

/-- In `doublePrismMinusGraph ℓ` (`2 ≤ ℓ`), `inl (1, 0)` is the unique vertex of degree `2`. -/
theorem doublePrismMinusGraph_unique_degree_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (v : DoublePrismVertex ℓ) :
    (doublePrismMinusGraph ℓ).degree v = 2 ↔ v = doublePrismInl ℓ (⟨1, by omega⟩, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ doublePrismMinusGraph_degree_one_zero hℓ⟩
  by_contra hne; have := doublePrismMinusGraph_three_le_degree_of_ne hℓ hne; omega

/-! #### Explicit peeling ordering and `2`-degeneracy (Figure 2) -/

private def doublePrismPeelRank (ℓ : ℕ) : DoublePrismVertex ℓ → ℕ :=
  doublePrismLift
    (fun p ↦ if p.2.val = 0 then (if p.1.val = 0 then 2 * ℓ else p.1.val)
      else (if p.1.val = 0 then 6 * ℓ - 1 else 8 * ℓ - 1 - p.1.val))
    (fun p ↦ if p.2.val = 0 then (if p.1.val = 0 then 2 * ℓ else 2 * ℓ + p.1.val)
      else (if p.1.val = 0 then 6 * ℓ - 1 else 6 * ℓ - 1 - p.1.val))
    (fun p hp ↦ by simp [hp])

private lemma doublePrismPeelRank_injective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Injective (doublePrismPeelRank ℓ) := by
  intro u v h
  rcases doublePrismVertex_cases u with ⟨⟨i₁, j₁⟩, rfl⟩ | ⟨⟨i₁, j₁⟩, hi₁, rfl⟩ <;>
  rcases doublePrismVertex_cases v with ⟨⟨i₂, j₂⟩, rfl⟩ | ⟨⟨i₂, j₂⟩, hi₂, rfl⟩ <;>
  dsimp only [doublePrismPeelRank, doublePrismLift_inl, doublePrismLift_inr] at *
  · rw [doublePrismInl_inj, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
    split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · rw [doublePrismInr_inj, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
    split_ifs at h <;> omega

private lemma ncard_le_two_of_subset_pair {α : Type*} {s : Set α} {a b : α}
    (h : s ⊆ ({a, b} : Set α)) : s.ncard ≤ 2 := by
  calc s.ncard ≤ ({a, b} : Set α).ncard := Set.ncard_le_ncard h (Set.toFinite _)
    _ ≤ ({b} : Set α).ncard + 1 := Set.ncard_insert_le a {b}
    _ = 2 := by rw [Set.ncard_singleton]

private lemma doublePrismPeelRank_later_neighbors_nonGlued {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (ι : Fin (2 * ℓ) × Fin 2 → DoublePrismVertex ℓ) {i : Fin (2 * ℓ)} (j : Fin 2)
    (hadj : ∀ {w}, (doublePrismMinusGraph ℓ).Adj (ι (i, j)) w →
      w = ι (⟨(i.val + 1) % (2 * ℓ), Nat.mod_lt _ (by omega)⟩, j) ∨
      w = ι (⟨i.val - 1, by omega⟩, j) ∨ w = ι (i, 1 - j))
    (hprev0 : j.val = 0 →
      ¬(doublePrismPeelRank ℓ (ι (i, j)) < doublePrismPeelRank ℓ (ι (⟨i.val - 1, by omega⟩, j)) ∧
        (doublePrismMinusGraph ℓ).Adj (ι (i, j)) (ι (⟨i.val - 1, by omega⟩, j))))
    (hflip1 : j.val ≠ 0 →
      ¬(doublePrismPeelRank ℓ (ι (i, j)) < doublePrismPeelRank ℓ (ι (i, 1 - j)))) :
    ({w : DoublePrismVertex ℓ | doublePrismPeelRank ℓ (ι (i, j)) < doublePrismPeelRank ℓ w ∧
      (doublePrismMinusGraph ℓ).Adj (ι (i, j)) w} : Set (DoublePrismVertex ℓ)).ncard ≤ 2 := by
  let nextI : Fin (2 * ℓ) := ⟨(i.val + 1) % (2 * ℓ), Nat.mod_lt _ (by omega)⟩
  let prevI : Fin (2 * ℓ) := ⟨i.val - 1, by omega⟩
  by_cases hj : j.val = 0
  · refine ncard_le_two_of_subset_pair (a := ι (nextI, j)) (b := ι (i, 1 - j))
      fun w ⟨hlt, hw⟩ ↦ ?_
    rcases hadj hw with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact absurd ⟨hlt, hw⟩ (hprev0 hj)
    · exact Set.mem_insert_of_mem _ rfl
  · refine ncard_le_two_of_subset_pair (a := ι (nextI, j)) (b := ι (prevI, j))
      fun w ⟨hlt, hw⟩ ↦ ?_
    rcases hadj hw with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
    · exact absurd hlt (hflip1 hj)

private lemma doublePrismPeelRank_later_neighbors_le_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (v : DoublePrismVertex ℓ) :
    ({w : DoublePrismVertex ℓ | doublePrismPeelRank ℓ v < doublePrismPeelRank ℓ w ∧
      (doublePrismMinusGraph ℓ).Adj v w} : Set (DoublePrismVertex ℓ)).ncard ≤ 2 := by
  have hpos : 0 < 2 * ℓ := by omega
  rcases doublePrismVertex_cases v with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, hi0, rfl⟩
  · by_cases hi0 : i.val = 0
    · obtain rfl : i = ⟨0, hpos⟩ := Fin.ext hi0
      by_cases hj : j.val = 0
      · obtain rfl : j = 0 := Fin.ext hj
        refine ncard_le_two_of_subset_pair (a := doublePrismInr ℓ (⟨1, by omega⟩, 0))
          (b := doublePrismInr ℓ (⟨2 * ℓ - 1, by omega⟩, 0)) fun w ⟨hlt, hadj⟩ ↦ ?_
        have hw := (mem_neighborFinset _ _ _).mpr hadj
        rw [neighborFinset_doublePrismMinus_zero_zero hℓ] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · dsimp only [doublePrismPeelRank, doublePrismLift_inl] at hlt; split_ifs at hlt <;> omega
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
      · obtain rfl : j = 1 := Fin.ext (by omega)
        refine ncard_le_two_of_subset_pair (a := doublePrismInl ℓ (⟨1, by omega⟩, 1))
          (b := doublePrismInl ℓ (⟨2 * ℓ - 1, by omega⟩, 1)) fun w ⟨hlt, hadj⟩ ↦ ?_
        have hw := (mem_neighborFinset _ _ _).mpr hadj
        rw [neighborFinset_doublePrismMinus_zero_one hℓ] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
        · dsimp only [doublePrismPeelRank, doublePrismLift_inl, doublePrismLift_inr] at hlt
          split_ifs at hlt <;> omega
        · dsimp only [doublePrismPeelRank, doublePrismLift_inl, doublePrismLift_inr] at hlt
          split_ifs at hlt <;> omega
    · refine doublePrismPeelRank_later_neighbors_nonGlued hℓ (doublePrismInl ℓ) j ?_ ?_ ?_
      · intro w hw
        have hw' := (mem_neighborFinset _ _ _).mpr hw.1
        rw [doublePrismGraph_neighborFinset_inl_of_ne_zero hi0, Finset.mem_image] at hw'
        obtain ⟨q, hq, rfl⟩ := hw'
        rcases prismGraph_adj_cases_of_ne_zero hℓ hi0 ((mem_neighborFinset _ _ _).mp hq) with
          rfl | rfl | rfl <;> simp
      · intro hj ⟨hlt, h⟩
        obtain rfl : j = 0 := Fin.ext hj
        by_cases hi1 : i.val = 1
        · have hnd := (doublePrismMinusGraph_adj.mp h).2
          rw [doublePrismDeletedEdges_of_one_le (by omega : 1 ≤ ℓ)] at hnd
          apply hnd; right; rw [Set.mem_singleton_iff, Sym2.eq_iff]; right
          exact ⟨congrArg (doublePrismInl ℓ) (Prod.ext (Fin.ext hi1) rfl),
            congrArg (doublePrismInl ℓ) (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)⟩
        · dsimp only [doublePrismPeelRank, doublePrismLift_inl] at hlt; split_ifs at hlt <;> omega
      · intro hj hlt; obtain rfl : j = 1 := Fin.ext (by omega)
        dsimp only [doublePrismPeelRank, doublePrismLift_inl] at hlt
        simp only [sub_self] at hlt; split_ifs at hlt <;> omega
  · refine doublePrismPeelRank_later_neighbors_nonGlued hℓ (doublePrismInr ℓ) j ?_ ?_ ?_
    · intro w hw
      have hw' := (mem_neighborFinset _ _ _).mpr hw.1
      rw [doublePrismGraph_neighborFinset_inr_of_ne_zero hi0, Finset.mem_image] at hw'
      obtain ⟨q, hq, rfl⟩ := hw'
      rcases prismGraph_adj_cases_of_ne_zero hℓ hi0 ((mem_neighborFinset _ _ _).mp hq) with
        rfl | rfl | rfl <;> simp
    · intro hj ⟨hlt, _⟩; obtain rfl : j = 0 := Fin.ext hj
      dsimp only [doublePrismPeelRank, doublePrismLift_inr] at hlt; split_ifs at hlt <;> omega
    · intro hj hlt; obtain rfl : j = 1 := Fin.ext (by omega)
      dsimp only [doublePrismPeelRank, doublePrismLift_inr] at hlt
      simp only [sub_self] at hlt; split_ifs at hlt <;> omega

/-- For every `2 ≤ ℓ`, the deleted double prism `C^{\Join-}_{2\ell}` is `2`-subgraph-degenerate
(realized by the explicit blue peeling ordering of Figure 2). -/
theorem doublePrismMinusGraph_isSubgraphDegenerate_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).IsSubgraphDegenerate 2 := by
  intro S hSfin hSne; classical
  obtain ⟨v, hvT, hvmin⟩ :=
    hSfin.toFinset.exists_min_image (doublePrismPeelRank ℓ) (hSfin.toFinset_nonempty.mpr hSne)
  refine ⟨v, hSfin.mem_toFinset.mp hvT, ?_⟩
  have hsub : {w ∈ S | (doublePrismMinusGraph ℓ).Adj v w} ⊆
      {w | doublePrismPeelRank ℓ v < doublePrismPeelRank ℓ w ∧
        (doublePrismMinusGraph ℓ).Adj v w} := fun w ⟨hwS, hadj⟩ ↦
    ⟨lt_of_le_of_ne (hvmin w (hSfin.mem_toFinset.mpr hwS))
      (fun h ↦ hadj.ne (doublePrismPeelRank_injective hℓ h)), hadj⟩
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (doublePrismPeelRank_later_neighbors_le_two hℓ v)

/-- For every `2 ≤ ℓ`, the deleted double prism `C^{\Join-}_{2\ell}` has exact degeneracy `2`. -/
theorem doublePrismMinusGraph_degeneracy_eq_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (doublePrismMinusGraph ℓ).degeneracy = 2 := by
  refine le_antisymm (doublePrismMinusGraph_isSubgraphDegenerate_two hℓ).degeneracy_le ?_
  have : Nonempty (DoublePrismVertex ℓ) := ⟨doublePrismInl ℓ (⟨0, by omega⟩, 0)⟩
  have hmin : 2 ≤ (doublePrismMinusGraph ℓ).minDegree :=
    le_minDegree_of_forall_le_degree _ _ fun v ↦ by
      by_cases hv : v = doublePrismInl ℓ (⟨1, by omega⟩, 0)
      · rw [hv, doublePrismMinusGraph_degree_one_zero hℓ]
      · exact (by omega : 2 ≤ 3).trans (doublePrismMinusGraph_three_le_degree_of_ne hℓ hv)
  exact hmin.trans (minDegree_le_degeneracy _)

/-- For distinct `ℓ₁, ℓ₂ ≥ 1`, the edge-glued double prisms `C^{\Join}_{2\ell_1}` and
`C^{\Join}_{2\ell_2}` are non-isomorphic. -/
theorem doublePrismGraph_not_iso_of_ne {ℓ₁ ℓ₂ : ℕ} (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    IsEmpty (doublePrismGraph ℓ₁ ≃g doublePrismGraph ℓ₂) :=
  ⟨fun e ↦ hne (by
    have hcard := Fintype.card_congr e.toEquiv
    rw [doublePrismGraph_card h₁, doublePrismGraph_card h₂] at hcard; omega)⟩

/-- For distinct `ℓ₁, ℓ₂ ≥ 1`, the deleted double prisms `C^{\Join-}_{2\ell_1}` and
`C^{\Join-}_{2\ell_2}` are non-isomorphic, giving an infinite family of critical `2`-degenerate
bipartite graphs. -/
theorem doublePrismMinusGraph_not_iso_of_ne {ℓ₁ ℓ₂ : ℕ} (h₁ : 1 ≤ ℓ₁) (h₂ : 1 ≤ ℓ₂)
    (hne : ℓ₁ ≠ ℓ₂) : IsEmpty (doublePrismMinusGraph ℓ₁ ≃g doublePrismMinusGraph ℓ₂) :=
  ⟨fun e ↦ hne (by
    have hcard := Fintype.card_congr e.toEquiv
    rw [doublePrismGraph_card h₁, doublePrismGraph_card h₂] at hcard; omega)⟩

end DoublePrismMinus

end Papers.arxiv_2501_12953
