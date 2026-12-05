module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.KTree
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for `arXiv:2512.07120`

This module defines the graph families and bichromatic triangle coloring objects of Section 2 of
*Chromatic Feature Vectors for 2-Trees: Exact Formulas for Partition Enumeration with Network
Applications* (`arXiv:2512.07120`, `main.tex:70–115`).

## Main definitions

* **Graph families** (Definition 1, `main.tex:74–78`): `thetaGraph` ($\Theta_n$ on
  `Bool ⊕ Fin (n - 2)`), `fanGraph` ($\Phi_n$ on `Option (Fin (n - 1))`).
* **Bichromatic triangle constraints and feature vectors** (Definitions 2–3, `main.tex:82–98`,
  `main.tex:114`): `IsBichromaticTriple`, `IsBichromaticTriangleColoring`,
  `IsBichromaticTrianglePartition`, `bichromaticPartitionCount` ($r_k(G)$),
  `chromaticFeatureVector` ($\mathcal{F}(G)$), `bichromaticColoringCount`,
  `bichromaticColoringPolynomial` ($P_G(X)$).

## Main results

* `isTwoTree_thetaGraph`, `isTwoTree_fanGraph`: both $\Theta_n$ and $\Phi_n$ ($n \ge 3$) are
  $2$-trees (`SimpleGraph.IsTwoTree`).
* `eval_bichromaticColoringPolynomial`: falling-factorial relation
  $P_G(k) = \sum_{j=1}^{n} r_j(G) k^{(j)}$ equals the number of bichromatic $k$-colorings.
* `iso_bichromaticPartitionCount_eq`: graph isomorphism invariance of $r_k(G)$.
-/

public section

open Finset SimpleGraph Polynomial

namespace Papers.arxiv_2512_07120

/-! ### 1. Graph Families: Theta Graphs $\Theta_n$ and Fan Graphs $\Phi_n$ -/

section GraphFamilies

/-- The theta graph $\Theta_n$ (`main.tex:75`, also called the triangle book graph $B_{n-2}$),
modeled on `Bool ⊕ Fin (n - 2)` with central vertices `Sum.inl false` ($a$) and `Sum.inl true`
($b$) joined to each other and to every intermediate vertex `Sum.inr i` ($c_{i+1}$). -/
def thetaGraph (n : ℕ) : SimpleGraph (Bool ⊕ Fin (n - 2)) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => x ≠ y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u <;> simp_all⟩

/-- Adjacency characterization for `thetaGraph`. -/
@[simp]
theorem thetaGraph_adj {n : ℕ} {u v : Bool ⊕ Fin (n - 2)} :
    (thetaGraph n).Adj u v ↔
      match u, v with
      | .inl x, .inl y => x ≠ y
      | .inl _, .inr _ => True
      | .inr _, .inl _ => True
      | .inr _, .inr _ => False := Iff.rfl

/-- Computable decidable adjacency for `thetaGraph`. -/
instance instDecidableRelThetaGraphAdj (n : ℕ) : DecidableRel (thetaGraph n).Adj
  | .inl x, .inl y => decidable_of_iff' (x ≠ y) thetaGraph_adj
  | .inl _, .inr _ => decidable_of_iff' True thetaGraph_adj
  | .inr _, .inl _ => decidable_of_iff' True thetaGraph_adj
  | .inr _, .inr _ => decidable_of_iff' False thetaGraph_adj

/-- For `2 ≤ n`, the theta graph $\Theta_n$ has `n` vertices. -/
theorem card_thetaGraph_verts {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Bool ⊕ Fin (n - 2)) = n := by
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Every theta graph $\Theta_n$ with `3 ≤ n` is a `2`-tree (`SimpleGraph.IsTwoTree`). -/
theorem isTwoTree_thetaGraph {n : ℕ} (hn : 3 ≤ n) : (thetaGraph n).IsTwoTree := by
  suffices ∀ m : ℕ, 1 ≤ m → (thetaGraph (m + 2)).IsTwoTree by
    have h := this (n - 2) (by omega)
    rwa [show n - 2 + 2 = n by omega] at h
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [SimpleGraph.isTwoTree_iff]
    have htop : thetaGraph 3 = ⊤ := by
      ext u v
      cases u with
      | inl x =>
        cases v with
        | inl y => simp [thetaGraph_adj]
        | inr j => simp [thetaGraph_adj]
      | inr i =>
        cases v with
        | inl y => simp [thetaGraph_adj]
        | inr j =>
          have hij : i = j := Fin.ext (by omega)
          subst hij
          simp
    rw [htop]
    exact SimpleGraph.isKTree_top_of_card (by
      rw [Nat.card_eq_fintype_card, card_thetaGraph_verts (by omega)])
  | succ k hk ih =>
    rw [SimpleGraph.isTwoTree_iff, SimpleGraph.isKTree_iff]
    have hcard : Nat.card (Bool ⊕ Fin (k + 1 + 2 - 2)) = k + 3 := by
      rw [Nat.card_eq_fintype_card, card_thetaGraph_verts (by omega)]
    refine Or.inr ⟨by omega, .inr ⟨k, by omega⟩, {.inl false, .inl true}, ?_,
      Finset.card_pair (by simp), ?_, ?_⟩
    · intro u
      cases u with
      | inl b => cases b <;> simp [thetaGraph_adj]
      | inr i => simp [thetaGraph_adj]
    · intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · simp [thetaGraph_adj]
      · simp [thetaGraph_adj]
      · exact (hne rfl).elim
    · let lastV : Bool ⊕ Fin (k + 1 + 2 - 2) := .inr ⟨k, by omega⟩
      let e : thetaGraph (k + 2) ≃g
          (thetaGraph (k + 1 + 2)).induce {x : Bool ⊕ Fin (k + 1 + 2 - 2) | x ≠ lastV} :=
        { toFun := fun u ↦
            match u with
            | .inl b => ⟨.inl b, by simp [lastV]⟩
            | .inr i => ⟨.inr ⟨i.1, by omega⟩, by
                intro h
                simp only [lastV, Sum.inr.injEq, Fin.ext_iff] at h
                omega⟩
          invFun := fun ⟨u, hu⟩ ↦
            match u with
            | .inl b => .inl b
            | .inr i => .inr ⟨i.1, by
                have hne : i.1 ≠ k := by
                  intro hik
                  apply hu
                  simp only [lastV, Sum.inr.injEq]
                  exact Fin.ext hik
                omega⟩
          left_inv := fun u ↦ by
            cases u with
            | inl b => rfl
            | inr i => rfl
          right_inv := fun ⟨u, hu⟩ ↦ by
            cases u with
            | inl b => rfl
            | inr i => rfl
          map_rel_iff' := by
            intro u v
            cases u <;> cases v <;> simp [thetaGraph_adj] }
      exact (SimpleGraph.isTwoTree_iff _).mp ((e.isTwoTree_iff).mp ih)

/-- The fan graph $\Phi_n$ (`main.tex:77`) on `n` vertices, modeled on `Option (Fin (n - 1))`
with apex `none` adjacent to every path vertex `some i` and path edges given by
`SimpleGraph.pathGraph (n - 1)`. -/
def fanGraph (n : ℕ) : SimpleGraph (Option (Fin (n - 1))) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (SimpleGraph.pathGraph (n - 1)).Adj i j
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some i => exact (SimpleGraph.pathGraph (n - 1)).loopless.irrefl i h⟩

/-- Adjacency characterization for `fanGraph`. -/
@[simp]
theorem fanGraph_adj {n : ℕ} {u v : Option (Fin (n - 1))} :
    (fanGraph n).Adj u v ↔
      match u, v with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some i, some j => (SimpleGraph.pathGraph (n - 1)).Adj i j := Iff.rfl

/-- Computable decidable adjacency for `fanGraph`. -/
instance instDecidableRelFanGraphAdj (n : ℕ) : DecidableRel (fanGraph n).Adj
  | none, none => decidable_of_iff' False fanGraph_adj
  | none, some _ => decidable_of_iff' True fanGraph_adj
  | some _, none => decidable_of_iff' True fanGraph_adj
  | some i, some j => decidable_of_iff' ((SimpleGraph.pathGraph (n - 1)).Adj i j) fanGraph_adj

/-- For `1 ≤ n`, the fan graph $\Phi_n$ has `n` vertices. -/
theorem card_fanGraph_verts {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Option (Fin (n - 1))) = n := by
  simp only [Fintype.card_option, Fintype.card_fin]
  omega

/-- Every fan graph $\Phi_n$ with `3 ≤ n` is a `2`-tree (`SimpleGraph.IsTwoTree`). -/
theorem isTwoTree_fanGraph {n : ℕ} (hn : 3 ≤ n) : (fanGraph n).IsTwoTree := by
  suffices ∀ m : ℕ, 2 ≤ m → (fanGraph (m + 1)).IsTwoTree by
    have h := this (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at h
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [SimpleGraph.isTwoTree_iff]
    have htop : fanGraph 3 = ⊤ := by
      ext u v
      cases u with
      | none =>
        cases v with
        | none => simp
        | some j => simp
      | some i =>
        cases v with
        | none => simp
        | some j =>
          simp only [fanGraph_adj, pathGraph_adj, top_adj, ne_eq, Option.some.injEq]
          fin_cases i <;> fin_cases j <;> decide
    rw [htop]
    exact SimpleGraph.isKTree_top_of_card (by
      rw [Nat.card_eq_fintype_card, card_fanGraph_verts (by omega)])
  | succ k hk ih =>
    rw [SimpleGraph.isTwoTree_iff, SimpleGraph.isKTree_iff]
    have hcard : Nat.card (Option (Fin (k + 1 + 1 - 1))) = k + 2 := by
      rw [Nat.card_eq_fintype_card, card_fanGraph_verts (by omega)]
    let lastV : Option (Fin (k + 1 + 1 - 1)) := some ⟨k, by omega⟩
    let prevV : Option (Fin (k + 1 + 1 - 1)) := some ⟨k - 1, by omega⟩
    refine Or.inr ⟨by omega, lastV, {none, prevV}, ?_, ?_, ?_, ?_⟩
    · intro u
      cases u with
      | none => simp [lastV, fanGraph_adj]
      | some i =>
        simp only [lastV, prevV, fanGraph_adj, pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Option.some.injEq, Fin.ext_iff, reduceCtorEq, false_or]
        omega
    · rw [Finset.card_pair]
      simp [prevV]
    · intro x hx y hy hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · simp [prevV]
      · simp [prevV]
      · exact (hne rfl).elim
    · let e : fanGraph (k + 1) ≃g
          (fanGraph (k + 1 + 1)).induce {x : Option (Fin (k + 1 + 1 - 1)) | x ≠ lastV} :=
        { toFun := fun u ↦
            match u with
            | none => ⟨none, by simp [lastV]⟩
            | some i => ⟨some ⟨i.1, by omega⟩, by
                intro h
                simp only [lastV, Option.some.injEq, Fin.ext_iff] at h
                omega⟩
          invFun := fun ⟨u, hu⟩ ↦
            match u with
            | none => none
            | some i => some ⟨i.1, by
                have hne : i.1 ≠ k := by
                  intro hik
                  apply hu
                  simp only [lastV, Option.some.injEq]
                  exact Fin.ext hik
                omega⟩
          left_inv := fun u ↦ by cases u <;> rfl
          right_inv := fun ⟨u, hu⟩ ↦ by cases u <;> rfl
          map_rel_iff' := by
            intro u v
            cases u with
            | none => cases v <;> simp [fanGraph_adj]
            | some i =>
              cases v with
              | none => simp [fanGraph_adj]
              | some j => simp [fanGraph_adj, pathGraph_adj] }
      exact (SimpleGraph.isTwoTree_iff _).mp ((e.isTwoTree_iff).mp ih)

end GraphFamilies

/-! ### 2. Bichromatic Triangle Colorings, Feature Vectors, and Coloring Polynomials -/

section BichromaticConstraint

/-- Predicate asserting that three values take exactly two distinct values
(`|{a, b, c}| = 2`, forbidding both monochromatic and rainbow triples). -/
def IsBichromaticTriple {α : Type*} (a b c : α) : Prop :=
  (a = b ∧ a ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ b ≠ a)

/-- Characterization of `IsBichromaticTriple`. -/
theorem isBichromaticTriple_iff {α : Type*} {a b c : α} :
    IsBichromaticTriple a b c ↔
      (a = b ∧ a ≠ c) ∨ (a = c ∧ a ≠ b) ∨ (b = c ∧ b ≠ a) := Iff.rfl

/-- Symmetry of `IsBichromaticTriple` under swapping the first two arguments. -/
theorem isBichromaticTriple_symm12 {α : Type*} {a b c : α}
    (h : IsBichromaticTriple a b c) : IsBichromaticTriple b a c := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h1 ▸ h2⟩
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- Symmetry of `IsBichromaticTriple` under swapping the last two arguments. -/
theorem isBichromaticTriple_symm23 {α : Type*} {a b c : α}
    (h : IsBichromaticTriple a b c) : IsBichromaticTriple a c b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inr ⟨h1.symm, h1 ▸ h2⟩)

/-- Under `[DecidableEq α]`, `IsBichromaticTriple a b c` holds iff `{a, b, c}.card = 2`. -/
theorem isBichromaticTriple_iff_card_eq_two {α : Type*} [DecidableEq α] (a b c : α) :
    IsBichromaticTriple a b c ↔ ({a, b, c} : Finset α).card = 2 := by
  unfold IsBichromaticTriple
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  · subst hab; subst hac; simp
  · exact (hbc (hab.symm.trans hac)).elim
  · exact (hac (hab.trans hbc)).elim
  · subst hab; simp [hac]
  · exact (hab (hac.trans hbc.symm)).elim
  · subst hac; simp [hab, Finset.card_pair hbc]
  · subst hbc; simp [hab, Ne.symm hab]
  · have h3 : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    simp [hab, hac, hbc, h3]

/-- A vertex coloring `c : V → α` satisfies the **bichromatic triangle constraint**
(`main.tex:114`) on `G` if every triangle `(u, v, w)` of `G` uses exactly two colors. -/
def IsBichromaticTriangleColoring {V α : Type*} (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → G.Adj v w → IsBichromaticTriple (c u) (c v) (c w)

/-- Characterization of `IsBichromaticTriangleColoring`. -/
theorem isBichromaticTriangleColoring_iff {V α : Type*} {G : SimpleGraph V} {c : V → α} :
    IsBichromaticTriangleColoring G c ↔
      ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → G.Adj v w →
        IsBichromaticTriple (c u) (c v) (c w) := Iff.rfl

/-- Composition with an injective color map preserves `IsBichromaticTriangleColoring`. -/
theorem isBichromaticTriangleColoring_comp_injective {V α β : Type*} {G : SimpleGraph V}
    {c : V → α} {f : α → β} (hf : Function.Injective f) :
    IsBichromaticTriangleColoring G (f ∘ c) ↔ IsBichromaticTriangleColoring G c := by
  constructor <;> intro h u v w huv huw hvw
  · have htri := h huv huw hvw
    rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hf h1, fun heq ↦ h2 (congrArg f heq)⟩
    · exact Or.inr (Or.inl ⟨hf h1, fun heq ↦ h2 (congrArg f heq)⟩)
    · exact Or.inr (Or.inr ⟨hf h1, fun heq ↦ h2 (congrArg f heq)⟩)
  · have htri := h huv huw hvw
    rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg f h1, fun heq ↦ h2 (hf heq)⟩
    · exact Or.inr (Or.inl ⟨congrArg f h1, fun heq ↦ h2 (hf heq)⟩)
    · exact Or.inr (Or.inr ⟨congrArg f h1, fun heq ↦ h2 (hf heq)⟩)

/-- A finite vertex partition `P : Finpartition (Finset.univ : Finset V)` satisfies the
**bichromatic triangle constraint** (`main.tex:83`) if its part-assignment function
`v ↦ P.part v` is a bichromatic triangle coloring. -/
def IsBichromaticTrianglePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  IsBichromaticTriangleColoring G (fun v ↦ P.part v)

/-- Characterization of `IsBichromaticTrianglePartition`. -/
theorem isBichromaticTrianglePartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finpartition (Finset.univ : Finset V)} :
    IsBichromaticTrianglePartition G P ↔
      ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj u w → G.Adj v w →
        IsBichromaticTriple (P.part u) (P.part v) (P.part w) := Iff.rfl

/-- The `k`-th chromatic feature component $r_k(G)$ (`main.tex:83`): the number of distinct
vertex partitions of `G` into `k` non-empty parts satisfying the bichromatic triangle
constraint. -/
noncomputable def bichromaticPartitionCount {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) : ℕ :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  Nat.card {P : Finpartition (Finset.univ : Finset V) //
    IsBichromaticTrianglePartition G P ∧ P.parts.card = k}

/-- Evaluation of `bichromaticPartitionCount` with explicit `[Fintype V] [DecidableEq V]`. -/
theorem bichromaticPartitionCount_eq_card {V : Type*} [instF : Fintype V] [instD : DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    bichromaticPartitionCount G k =
      Nat.card {P : Finpartition (Finset.univ : Finset V) //
        IsBichromaticTrianglePartition G P ∧ P.parts.card = k} := by
  unfold bichromaticPartitionCount
  dsimp only
  have h1 :
      (let _ : Fintype V := Fintype.ofFinite V
       let _ : DecidableEq V := Classical.decEq V
       Nat.card {P : Finpartition (Finset.univ : Finset V) //
         IsBichromaticTrianglePartition G P ∧ P.parts.card = k}) =
      (let _ : Fintype V := instF
       let _ : DecidableEq V := Classical.decEq V
       Nat.card {P : Finpartition (Finset.univ : Finset V) //
         IsBichromaticTrianglePartition G P ∧ P.parts.card = k}) :=
    congrArg
      (fun ft : Fintype V ↦
        let _ : Fintype V := ft
        let _ : DecidableEq V := Classical.decEq V
        Nat.card {P : Finpartition (Finset.univ : Finset V) //
          IsBichromaticTrianglePartition G P ∧ P.parts.card = k})
      (Subsingleton.elim (Fintype.ofFinite V) instF)
  rw [h1]
  exact congrArg
    (fun dec : DecidableEq V ↦
      let _ : DecidableEq V := dec
      Nat.card {P : Finpartition (Finset.univ : Finset V) //
        IsBichromaticTrianglePartition G P ∧ P.parts.card = k})
    (Subsingleton.elim (Classical.decEq V) instD)

/-- `Finset.filter` cardinality bridge for `bichromaticPartitionCount`. -/
theorem bichromaticPartitionCount_eq_filter_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ)
    [DecidablePred fun P : Finpartition (Finset.univ : Finset V) ↦
      IsBichromaticTrianglePartition G P ∧ P.parts.card = k] :
    bichromaticPartitionCount G k =
      #{P : Finpartition (Finset.univ : Finset V) |
        IsBichromaticTrianglePartition G P ∧ P.parts.card = k} := by
  rw [bichromaticPartitionCount_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The **chromatic feature vector** $\mathcal{F}(G) = [r_1(G), r_2(G), \ldots, r_n(G)]$
(`main.tex:85`), indexed by `i : Fin (Nat.card V)` corresponding to `k = i.1 + 1`. -/
noncomputable def chromaticFeatureVector {V : Type*} [Finite V] (G : SimpleGraph V) :
    Fin (Nat.card V) → ℕ :=
  fun i ↦ bichromaticPartitionCount G (i.1 + 1)

/-- The `i`-th entry of `chromaticFeatureVector G` equals $r_{i + 1}(G)$. -/
theorem chromaticFeatureVector_entry {V : Type*} [Finite V] (G : SimpleGraph V)
    (i : Fin (Nat.card V)) :
    chromaticFeatureVector G i = bichromaticPartitionCount G (i.1 + 1) := by rfl

/-- The number of bichromatic triangle `k`-colorings `c : V → Fin k` of `G` (`main.tex:93`). -/
noncomputable def bichromaticColoringCount {V : Type*}
    (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Nat.card {c : V → Fin k // IsBichromaticTriangleColoring G c}

/-- The **bichromatic triangle coloring polynomial** (`main.tex:95`):
$P_G(X) = \sum_{j=1}^{n} r_j(G) \cdot X^{(j)} \in \mathbb{Z}[X]$. -/
noncomputable def bichromaticColoringPolynomial {V : Type*} [Finite V] (G : SimpleGraph V) :
    Polynomial ℤ :=
  ∑ j ∈ Finset.Icc 1 (Nat.card V),
    (bichromaticPartitionCount G j : ℤ) • descPochhammer ℤ j

/-- If `G` contains a triangle, then `r_1(G) = 0`. -/
theorem bichromaticPartitionCount_one_eq_zero_of_triangle {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    bichromaticPartitionCount G 1 = 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [bichromaticPartitionCount_eq_card, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, hP, hcard⟩ ↦ ?_⟩
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
  have hu : P.part u = s := Finset.mem_singleton.mp (hs ▸ P.part_mem.mpr (Finset.mem_univ u))
  have hv : P.part v = s := Finset.mem_singleton.mp (hs ▸ P.part_mem.mpr (Finset.mem_univ v))
  have hw : P.part w = s := Finset.mem_singleton.mp (hs ▸ P.part_mem.mpr (Finset.mem_univ w))
  have htri := hP huv huw hvw
  dsimp only at htri
  rw [hu, hv, hw] at htri
  rcases htri with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h rfl

/-- If `G` contains a triangle, then `r_k(G) = 0` for all `k ≥ Nat.card V` (a discrete
partition forces every triangle to be rainbow, and no partition has more than `|V|` parts). -/
theorem bichromaticPartitionCount_eq_zero_of_ge_card_of_triangle {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    {k : ℕ} (hk : Nat.card V ≤ k) :
    bichromaticPartitionCount G k = 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [bichromaticPartitionCount_eq_card, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨P, hP, hcard⟩ ↦ ?_⟩
  have hle : P.parts.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using P.card_parts_le_card
  rw [Nat.card_eq_fintype_card] at hk
  have heq : P.parts.card = Fintype.card V := by omega
  have hall_one : ∀ s ∈ P.parts, s.card = 1 := by
    have hsum : ∑ s ∈ P.parts, (s.card - 1) = 0 := by
      have h1 : ∀ s ∈ P.parts, 1 ≤ s.card := fun s hs ↦ (P.nonempty_of_mem_parts hs).card_pos
      have hadd : (∑ s ∈ P.parts, (s.card - 1)) + ∑ _ ∈ P.parts, 1 = ∑ s ∈ P.parts, s.card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (h1 s hs)
      rw [Finset.sum_const, smul_eq_mul, mul_one, P.sum_card_parts, Finset.card_univ, heq] at hadd
      omega
    intro s hs
    have h0 : s.card - 1 = 0 := Finset.sum_eq_zero_iff.mp hsum s hs
    have hpos : 0 < s.card := (P.nonempty_of_mem_parts hs).card_pos
    omega
  have part_inj : ∀ x y : V, P.part x = P.part y → x = y := by
    intro x y hxy
    have h1 := hall_one (P.part x) (P.part_mem.mpr (Finset.mem_univ x))
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    have hx : x ∈ ({z} : Finset V) := hz ▸ P.mem_part (Finset.mem_univ x)
    have hy : y ∈ ({z} : Finset V) := hz ▸ (hxy ▸ P.mem_part (Finset.mem_univ y))
    rw [Finset.mem_singleton] at hx hy
    exact hx.trans hy.symm
  have htri := hP huv huw hvw
  rcases htri with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact huv.ne (part_inj u v h)
  · exact huw.ne (part_inj u w h)
  · exact hvw.ne (part_inj v w h)

/-- Transport a `Finpartition` of `Finset.univ : Finset V` along a bijection `e : V ≃ W`. -/
def mapFinpartitionEquiv {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) :
    Finpartition (Finset.univ : Finset V) ≃ Finpartition (Finset.univ : Finset W) where
  toFun P :=
    { parts := P.parts.image (fun s ↦ s.map e.toEmbedding)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro a ha b hb hne
        simp only [Finset.mem_coe, Finset.mem_image] at ha hb
        obtain ⟨sa, hsa, rfl⟩ := ha
        obtain ⟨sb, hsb, rfl⟩ := hb
        have hsne : sa ≠ sb := fun h ↦ hne (by subst h; rfl)
        change Disjoint (sa.map e.toEmbedding) (sb.map e.toEmbedding)
        rw [Finset.disjoint_left]
        intro w hwa hwb
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hwa hwb
        obtain ⟨x, hxa, rfl⟩ := hwa
        obtain ⟨y, hyb, hxy⟩ := hwb
        have hxeq : y = x := e.injective hxy
        subst hxeq
        exact Finset.disjoint_left.mp (P.disjoint hsa hsb hsne) hxa hyb
      sup_parts := by
        ext w
        simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
        refine ⟨(P.part (e.symm w)).map e.toEmbedding,
          ⟨P.part (e.symm w), P.part_mem.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
        simp [P.mem_part (Finset.mem_univ (e.symm w))]
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
        intro s hs h0
        obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hs
        have hmem : e x ∈ s.map e.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact Finset.notMem_empty (e x) (h0 ▸ hmem) }
  invFun Q :=
    { parts := Q.parts.image (fun t ↦ t.map e.symm.toEmbedding)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro a ha b hb hne
        simp only [Finset.mem_coe, Finset.mem_image] at ha hb
        obtain ⟨ta, hta, rfl⟩ := ha
        obtain ⟨tb, htb, rfl⟩ := hb
        have htne : ta ≠ tb := fun h ↦ hne (by subst h; rfl)
        change Disjoint (ta.map e.symm.toEmbedding) (tb.map e.symm.toEmbedding)
        rw [Finset.disjoint_left]
        intro v hva hvb
        simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hva hvb
        obtain ⟨x, hxa, rfl⟩ := hva
        obtain ⟨y, hyb, hxy⟩ := hvb
        have hxeq : y = x := e.symm.injective hxy
        subst hxeq
        exact Finset.disjoint_left.mp (Q.disjoint hta htb htne) hxa hyb
      sup_parts := by
        ext v
        simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
        refine ⟨(Q.part (e v)).map e.symm.toEmbedding,
          ⟨Q.part (e v), Q.part_mem.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
        simp [Q.mem_part (Finset.mem_univ (e v))]
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
        intro t ht h0
        obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts ht
        have hmem : e.symm y ∈ t.map e.symm.toEmbedding := Finset.mem_map.mpr ⟨y, hy, rfl⟩
        exact Finset.notMem_empty (e.symm y) (h0 ▸ hmem) }
  left_inv P := by
    ext s
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
      convert hs' using 1
      ext x
      simp
    · intro hs
      refine ⟨s.map e.toEmbedding, ⟨s, hs, rfl⟩, ?_⟩
      ext x
      simp
  right_inv Q := by
    ext t
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨t', ht', rfl⟩, rfl⟩
      convert ht' using 1
      ext y
      simp
    · intro ht
      refine ⟨t.map e.symm.toEmbedding, ⟨t, ht, rfl⟩, ?_⟩
      ext y
      simp

private lemma mapFinpartitionEquiv_part {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (P : Finpartition (Finset.univ : Finset V))
    (v : V) : (mapFinpartitionEquiv e P).part (e v) = (P.part v).map e.toEmbedding := by
  refine (mapFinpartitionEquiv e P).part_eq_of_mem ?_ ?_
  · exact Finset.mem_image.mpr ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v), rfl⟩
  · exact Finset.mem_map.mpr ⟨v, P.mem_part (Finset.mem_univ v), rfl⟩

private lemma mapFinpartitionEquiv_card_parts {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (P : Finpartition (Finset.univ : Finset V)) :
    (mapFinpartitionEquiv e P).parts.card = P.parts.card := by
  change (P.parts.image (fun s ↦ s.map e.toEmbedding)).card = P.parts.card
  refine Finset.card_image_of_injective _ fun s₁ s₂ h ↦ ?_
  ext x
  have hx := Finset.ext_iff.mp h (e x)
  simpa using hx

/-- Graph isomorphism invariance of `bichromaticPartitionCount`. -/
theorem iso_bichromaticPartitionCount_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    bichromaticPartitionCount G k = bichromaticPartitionCount H k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  rw [bichromaticPartitionCount_eq_card, bichromaticPartitionCount_eq_card]
  have hpart_iff : ∀ (P : Finpartition (Finset.univ : Finset V)),
      IsBichromaticTrianglePartition H (mapFinpartitionEquiv e.toEquiv P) ↔
        IsBichromaticTrianglePartition G P := by
    intro P
    have hmap_inj : Function.Injective (fun s : Finset V ↦ s.map e.toEquiv.toEmbedding) := by
      intro s₁ s₂ h
      ext x
      have hx := Finset.ext_iff.mp h (e.toEquiv x)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
      constructor
      · intro hx1
        obtain ⟨y, hy, hyx⟩ := hx.mp ⟨x, hx1, rfl⟩
        exact e.toEquiv.injective hyx ▸ hy
      · intro hx2
        obtain ⟨y, hy, hyx⟩ := hx.mpr ⟨x, hx2, rfl⟩
        exact e.toEquiv.injective hyx ▸ hy
    constructor <;> intro h u v w huv huw hvw
    · have htri := h (e.map_adj_iff.mpr huv) (e.map_adj_iff.mpr huw) (e.map_adj_iff.mpr hvw)
      change IsBichromaticTriple ((mapFinpartitionEquiv e.toEquiv P).part (e.toEquiv u))
        ((mapFinpartitionEquiv e.toEquiv P).part (e.toEquiv v))
        ((mapFinpartitionEquiv e.toEquiv P).part (e.toEquiv w)) at htri
      rw [mapFinpartitionEquiv_part, mapFinpartitionEquiv_part, mapFinpartitionEquiv_part] at htri
      rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hmap_inj h1, fun heq ↦ h2 (congrArg _ heq)⟩
      · exact Or.inr (Or.inl ⟨hmap_inj h1, fun heq ↦ h2 (congrArg _ heq)⟩)
      · exact Or.inr (Or.inr ⟨hmap_inj h1, fun heq ↦ h2 (congrArg _ heq)⟩)
    · have htri := h (e.symm.map_adj_iff.mpr huv) (e.symm.map_adj_iff.mpr huw)
        (e.symm.map_adj_iff.mpr hvw)
      have hu : (mapFinpartitionEquiv e.toEquiv P).part u =
          (P.part (e.symm u)).map e.toEquiv.toEmbedding := by
        simpa using mapFinpartitionEquiv_part e.toEquiv P (e.symm u)
      have hv : (mapFinpartitionEquiv e.toEquiv P).part v =
          (P.part (e.symm v)).map e.toEquiv.toEmbedding := by
        simpa using mapFinpartitionEquiv_part e.toEquiv P (e.symm v)
      have hw : (mapFinpartitionEquiv e.toEquiv P).part w =
          (P.part (e.symm w)).map e.toEquiv.toEmbedding := by
        simpa using mapFinpartitionEquiv_part e.toEquiv P (e.symm w)
      dsimp only at htri ⊢
      rw [hu, hv, hw]
      rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg _ h1, fun heq ↦ h2 (hmap_inj heq)⟩
      · exact Or.inr (Or.inl ⟨congrArg _ h1, fun heq ↦ h2 (hmap_inj heq)⟩)
      · exact Or.inr (Or.inr ⟨congrArg _ h1, fun heq ↦ h2 (hmap_inj heq)⟩)
  refine Nat.card_congr
    { toFun := fun ⟨P, hP, hc⟩ ↦
        ⟨mapFinpartitionEquiv e.toEquiv P, (hpart_iff P).mpr hP,
          (mapFinpartitionEquiv_card_parts e.toEquiv P).trans hc⟩
      invFun := fun ⟨Q, hQ, hc⟩ ↦
        ⟨(mapFinpartitionEquiv e.toEquiv).symm Q,
          (hpart_iff _).mp (by simpa using hQ), by
            have h := mapFinpartitionEquiv_card_parts e.toEquiv
              ((mapFinpartitionEquiv e.toEquiv).symm Q)
            rw [(mapFinpartitionEquiv e.toEquiv).apply_symm_apply] at h
            exact h.symm.trans hc⟩
      left_inv := fun ⟨P, _, _⟩ ↦ Subtype.ext ((mapFinpartitionEquiv e.toEquiv).symm_apply_apply P)
      right_inv := fun ⟨Q, _, _⟩ ↦
        Subtype.ext ((mapFinpartitionEquiv e.toEquiv).apply_symm_apply Q) }

/-- Graph isomorphism invariance of the chromatic feature vector as a list `[r_1, ..., r_n]`. -/
theorem iso_chromaticFeatureVector_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    List.ofFn (chromaticFeatureVector G) = List.ofFn (chromaticFeatureVector H) := by
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, Nat.card_congr e.toEquiv])
    fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn, List.getElem_ofFn, chromaticFeatureVector_entry,
    chromaticFeatureVector_entry]
  exact iso_bichromaticPartitionCount_eq e (i + 1)

private lemma finpartition_univ_eq_of_part_eq {V : Type*} [Fintype V] [DecidableEq V]
    {Q₁ Q₂ : Finpartition (Finset.univ : Finset V)} (h : ∀ a : V, Q₁.part a = Q₂.part a) :
    Q₁ = Q₂ := by
  ext s
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Q₁.nonempty_of_mem_parts hs
    rw [← Q₁.part_eq_of_mem hs ha, h a]
    exact Q₂.part_mem.mpr (Finset.mem_univ a)
  · obtain ⟨a, ha⟩ := Q₂.nonempty_of_mem_parts hs
    rw [← Q₂.part_eq_of_mem hs ha, ← h a]
    exact Q₁.part_mem.mpr (Finset.mem_univ a)

private noncomputable def bichromaticColoringEquivSigma {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    {c : V → α // IsBichromaticTriangleColoring G c} ≃
      Σ P : {P : Finpartition (Finset.univ : Finset V) // IsBichromaticTrianglePartition G P},
        (P.1.parts ↪ α) := by
  classical
  have hpartColor_eq : ∀ (c : V → α) (S : (Finpartition.ofSetoid (Setoid.ker c)).parts)
      {x : V}, x ∈ S.1 →
        c ((Finpartition.ofSetoid (Setoid.ker c)).nonempty_of_mem_parts S.2).choose = c x := by
    intro c S x hx
    let P := Finpartition.ofSetoid (Setoid.ker c)
    have hx₀ : (P.nonempty_of_mem_parts S.2).choose ∈ S.1 :=
      (P.nonempty_of_mem_parts S.2).choose_spec
    have hx_mem : x ∈ P.part (P.nonempty_of_mem_parts S.2).choose := by
      rw [P.part_eq_of_mem S.2 hx₀]; exact hx
    exact Finpartition.mem_part_ofSetoid_iff_rel.mp hx_mem
  have hKerEq : ∀ (c : V → α) (u v : V),
      (Finpartition.ofSetoid (Setoid.ker c)).part u =
        (Finpartition.ofSetoid (Setoid.ker c)).part v ↔ c u = c v := by
    intro c u v
    rw [← (Finpartition.ofSetoid (Setoid.ker c)).mem_part_iff_part_eq_part
        (Finset.mem_univ u) (Finset.mem_univ v),
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact eq_comm
  have hBichromKer : ∀ (c : V → α), IsBichromaticTriangleColoring G c →
      IsBichromaticTrianglePartition G (Finpartition.ofSetoid (Setoid.ker c)) := by
    intro c hc u v w huv huw hvw
    have htri := hc huv huw hvw
    rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hKerEq c u v).mpr h1, fun h ↦ h2 ((hKerEq c u w).mp h)⟩
    · exact Or.inr (Or.inl ⟨(hKerEq c u w).mpr h1, fun h ↦ h2 ((hKerEq c u v).mp h)⟩)
    · exact Or.inr (Or.inr ⟨(hKerEq c v w).mpr h1, fun h ↦ h2 ((hKerEq c v u).mp h)⟩)
  let partColor : ∀ c : V → α, (Finpartition.ofSetoid (Setoid.ker c)).parts ↪ α :=
    fun c ↦
      ⟨fun S ↦ c ((Finpartition.ofSetoid (Setoid.ker c)).nonempty_of_mem_parts S.2).choose, by
        rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
        let P := Finpartition.ofSetoid (Setoid.ker c)
        have hx₁ := (P.nonempty_of_mem_parts hS₁).choose_spec
        have hx₂ := (P.nonempty_of_mem_parts hS₂).choose_spec
        have hx₂_in : (P.nonempty_of_mem_parts hS₂).choose ∈ P.part
            (P.nonempty_of_mem_parts hS₁).choose :=
          Finpartition.mem_part_ofSetoid_iff_rel.mpr heq
        rw [P.part_eq_of_mem hS₁ hx₁] at hx₂_in
        exact Subtype.ext (P.eq_of_mem_parts hS₁ hS₂ hx₂_in hx₂)⟩
  let mkColoring :
      (Σ P : {P : Finpartition (Finset.univ : Finset V) // IsBichromaticTrianglePartition G P},
        (P.1.parts ↪ α)) → {c : V → α // IsBichromaticTriangleColoring G c} :=
    fun ⟨P, f⟩ ↦
      ⟨fun v ↦ f ⟨P.1.part v, P.1.part_mem.mpr (Finset.mem_univ v)⟩, fun {u v w} huv huw hvw ↦ by
        have htri := P.2 huv huw hvw
        rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by simp [h1], fun h ↦ h2 (congrArg Subtype.val (f.injective h))⟩
        · exact Or.inr (Or.inl ⟨by simp [h1], fun h ↦ h2 (congrArg Subtype.val (f.injective h))⟩)
        · exact Or.inr (Or.inr ⟨by simp [h1], fun h ↦ h2 (congrArg Subtype.val (f.injective h))⟩)⟩
  have hsigma_eq : ∀ (c : {c : V → α // IsBichromaticTriangleColoring G c})
      (Q : {P : Finpartition (Finset.univ : Finset V) // IsBichromaticTrianglePartition G P})
      (hQ : (⟨Finpartition.ofSetoid (Setoid.ker c.1), hBichromKer c.1 c.2⟩ :
        {P : Finpartition (Finset.univ : Finset V) // IsBichromaticTrianglePartition G P}) = Q)
      (g : Q.1.parts ↪ α),
      (∀ (S : Q.1.parts) {x : V}, x ∈ S.1 → g S = c.1 x) →
        (⟨⟨Finpartition.ofSetoid (Setoid.ker c.1), hBichromKer c.1 c.2⟩, partColor c.1⟩ :
          Σ P : {P : Finpartition (Finset.univ : Finset V) // IsBichromaticTrianglePartition G P},
            (P.1.parts ↪ α)) = ⟨Q, g⟩ := by
    rintro c _ rfl g hg
    congr 1
    ext S
    obtain ⟨x, hx⟩ := (Finpartition.ofSetoid (Setoid.ker c.1)).nonempty_of_mem_parts S.2
    exact (hpartColor_eq c.1 S hx).trans (hg S hx).symm
  refine
    { toFun := fun c ↦ ⟨⟨Finpartition.ofSetoid (Setoid.ker c.1), hBichromKer c.1 c.2⟩,
        partColor c.1⟩
      invFun := mkColoring
      left_inv := fun c ↦ Subtype.ext <| funext fun v ↦
        hpartColor_eq c.1
          ⟨(Finpartition.ofSetoid (Setoid.ker c.1)).part v,
            (Finpartition.ofSetoid (Setoid.ker c.1)).part_mem.mpr (Finset.mem_univ v)⟩
          ((Finpartition.ofSetoid (Setoid.ker c.1)).mem_part (Finset.mem_univ v))
      right_inv := fun ⟨P, f⟩ ↦ by
        let C := mkColoring ⟨P, f⟩
        have hP_eq : Finpartition.ofSetoid (Setoid.ker C.1) = P.1 := by
          refine finpartition_univ_eq_of_part_eq fun a ↦ ?_
          ext b
          rw [Finpartition.mem_part_ofSetoid_iff_rel]
          change f ⟨P.1.part a, _⟩ = f ⟨P.1.part b, _⟩ ↔ b ∈ P.1.part a
          rw [f.injective.eq_iff, Subtype.ext_iff, eq_comm,
            ← P.1.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ a)]
        refine hsigma_eq C P (Subtype.ext hP_eq) f fun S {x} hx ↦ ?_
        change f S = f ⟨P.1.part x, _⟩
        congr 1
        exact Subtype.ext (P.1.part_eq_of_mem S.2 hx).symm }

/-- **Definition 3 falling-factorial identity** (`main.tex:94–97`): for every finite nonempty
graph `G` and every `k : ℕ`, evaluating the bichromatic triangle coloring polynomial $P_G(X)$
at `k` counts the bichromatic `k`-colorings of `G`:
$P_G(k) = \sum_{j=1}^{n} r_j(G) \cdot k^{(j)}$. -/
theorem eval_bichromaticColoringPolynomial {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (bichromaticColoringPolynomial G).eval (k : ℤ) = (bichromaticColoringCount G k : ℤ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  unfold bichromaticColoringPolynomial bichromaticColoringCount
  rw [Polynomial.eval_finsetSum]
  have heqv := bichromaticColoringEquivSigma (α := Fin k) G
  rw [Nat.card_congr heqv]
  have hcard_sig :
      Nat.card (Σ P : {P : Finpartition (Finset.univ : Finset V) //
          IsBichromaticTrianglePartition G P}, (P.1.parts ↪ Fin k)) =
      ∑ P : {P : Finpartition (Finset.univ : Finset V) //
          IsBichromaticTrianglePartition G P}, Fintype.card (P.1.parts ↪ Fin k) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [hcard_sig]
  let S : Finset (Finpartition (Finset.univ : Finset V)) :=
    Finset.univ.filter (fun P ↦ IsBichromaticTrianglePartition G P)
  have hsum_sigma :
      ∑ P : {P : Finpartition (Finset.univ : Finset V) // IsBichromaticTrianglePartition G P},
        Fintype.card (P.1.parts ↪ Fin k) =
      ∑ P ∈ S, k.descFactorial P.parts.card := by
    rw [← Finset.sum_subtype S (fun _ ↦ by simp [S])
      (fun P ↦ Fintype.card (P.parts ↪ Fin k))]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  have hmaps : ∀ P ∈ S, P.parts.card ∈ Finset.Icc 1 (Nat.card V) := by
    intro P _
    rw [Finset.mem_Icc, Nat.card_eq_fintype_card]
    refine ⟨?_, by simpa [Finset.card_univ] using P.card_parts_le_card⟩
    have hne : (Finset.univ : Finset V) ≠ ⊥ := by
      simp [Finset.bot_eq_empty, Finset.univ_eq_empty_iff, not_isEmpty_of_nonempty]
    exact (P.parts_nonempty hne).card_pos
  rw [hsum_sigma, ← Finset.sum_fiberwise_of_maps_to hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial]
  have hconst : ∑ P ∈ S with P.parts.card = j, k.descFactorial P.parts.card =
      (S.filter (fun P ↦ P.parts.card = j)).card * k.descFactorial j := by
    calc
      ∑ P ∈ S with P.parts.card = j, k.descFactorial P.parts.card
        = ∑ _P ∈ S with _P.parts.card = j, k.descFactorial j :=
            Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
      _ = (S.filter (fun P ↦ P.parts.card = j)).card * k.descFactorial j := by
            rw [Finset.sum_const, smul_eq_mul]
  rw [hconst, Nat.cast_mul, bichromaticPartitionCount_eq_filter_card]
  congr 1
  congr 1
  congr 1
  ext P
  simp [S]

/-- Explicit falling-factorial sum formula (`main.tex:95`): for every finite nonempty graph `G`
and every `k : ℕ`, the number of bichromatic `k`-colorings equals
$\sum_{j=1}^{n} r_j(G) \cdot k^{(j)}$. -/
theorem bichromaticColoringCount_eq_sum_descFactorial {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    bichromaticColoringCount G k =
      ∑ j ∈ Finset.Icc 1 (Nat.card V), bichromaticPartitionCount G j * k.descFactorial j := by
  have hev := eval_bichromaticColoringPolynomial G k
  unfold bichromaticColoringPolynomial at hev
  rw [Polynomial.eval_finsetSum] at hev
  have hsum :
      ∑ j ∈ Finset.Icc 1 (Nat.card V),
          ((bichromaticPartitionCount G j : ℤ) • descPochhammer ℤ j).eval (k : ℤ) =
        ((∑ j ∈ Finset.Icc 1 (Nat.card V),
          bichromaticPartitionCount G j * k.descFactorial j : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial]
  exact Nat.cast_injective (R := ℤ) (hev.symm.trans hsum)

end BichromaticConstraint

end Papers.arxiv_2512_07120
