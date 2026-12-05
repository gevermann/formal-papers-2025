module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Divisibility Relation Graphs: Core Definitions and Shared Types

Core shared carriers, graph structures, poset models, and spectral predicates for
*On divisibility relation graphs* (`arXiv:2507.06873v1`), built on `Order.comparabilityGraph`
from `PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation`.
-/

public section

namespace Papers.arxiv_2507_06873

/-- Scoped decidability of adjacency in `Order.comparabilityGraph P` from decidability of `<`. -/
scoped instance instDecidableRelComparabilityGraphAdj (P : Type*) [PartialOrder P]
    [DecidableLT P] : DecidableRel (Order.comparabilityGraph P).Adj :=
  fun a b ↦ decidable_of_iff' (a < b ∨ b < a) Order.comparabilityGraph_adj

/-- Scoped decidable strict inequality on product preorders from decidable `≤`. -/
scoped instance (priority := 100) instDecidableLTProdOfDecidableLE {α β : Type*} [Preorder α]
    [Preorder β] [DecidableLE (α × β)] : DecidableLT (α × β) :=
  decidableLTOfDecidableLE

/-- Scoped decidable strict inequality on `Pi` preorders from decidable `≤`. -/
scoped instance (priority := 100) instDecidableLTPiOfDecidableLE {ι : Type*} {α : ι → Type*}
    [∀ i, Preorder (α i)] [DecidableLE (∀ i, α i)] : DecidableLT (∀ i, α i) :=
  decidableLTOfDecidableLE

/-- Two elements are adjacent in `Order.comparabilityGraph P` iff they are distinct and
comparable under `≤`. -/
theorem comparabilityGraph_adj_iff_le {P : Type*} [PartialOrder P] {a b : P} :
    (Order.comparabilityGraph P).Adj a b ↔ a ≠ b ∧ (a ≤ b ∨ b ≤ a) := by
  simp only [Order.comparabilityGraph_adj, lt_iff_le_and_ne]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, Or.inl h1⟩
    · exact ⟨h2.symm, Or.inr h1⟩
  · rintro ⟨hne, hle | hle⟩
    · exact Or.inl ⟨hle, hne⟩
    · exact Or.inr ⟨hle, hne.symm⟩

/-- An order isomorphism between partially ordered sets induces a graph isomorphism between their
comparability graphs. -/
@[expose] def comparabilityGraphIsoOfOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : Order.comparabilityGraph P ≃g Order.comparabilityGraph Q where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    rw [Order.comparabilityGraph_adj, Order.comparabilityGraph_adj]
    change e a < e b ∨ e b < e a ↔ a < b ∨ b < a
    rw [e.lt_iff_lt, e.lt_iff_lt]

@[simp, grind =]
theorem comparabilityGraphIsoOfOrderIso_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (x : P) : comparabilityGraphIsoOfOrderIso e x = e x := rfl
@[simp, grind =]
theorem comparabilityGraphIsoOfOrderIso_symm_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (y : Q) : (comparabilityGraphIsoOfOrderIso e).symm y = e.symm y := rfl

/-- The divisibility relation graph $D_n$ on `n.divisors`, in which distinct divisors `a ≠ b` are
adjacent iff `a ∣ b` or `b ∣ a`. -/
@[expose] def divisibilityGraph (n : ℕ) : SimpleGraph n.divisors where
  Adj a b := (a : ℕ) ≠ (b : ℕ) ∧ ((a : ℕ) ∣ (b : ℕ) ∨ (b : ℕ) ∣ (a : ℕ))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit definition of `divisibilityGraph`. -/
theorem divisibilityGraph_def (n : ℕ) :
    divisibilityGraph n =
      { Adj := fun a b ↦ (a : ℕ) ≠ (b : ℕ) ∧ ((a : ℕ) ∣ (b : ℕ) ∨ (b : ℕ) ∣ (a : ℕ))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem divisibilityGraph_adj {n : ℕ} {a b : n.divisors} :
    (divisibilityGraph n).Adj a b ↔
      (a : ℕ) ≠ (b : ℕ) ∧ ((a : ℕ) ∣ (b : ℕ) ∨ (b : ℕ) ∣ (a : ℕ)) := Iff.rfl

/-- Characterization of adjacency in `divisibilityGraph n` using subtype inequality `a ≠ b`. -/
theorem divisibilityGraph_adj_iff_ne {n : ℕ} {a b : n.divisors} :
    (divisibilityGraph n).Adj a b ↔ a ≠ b ∧ ((a : ℕ) ∣ (b : ℕ) ∨ (b : ℕ) ∣ (a : ℕ)) := by
  rw [divisibilityGraph_adj, Subtype.coe_ne_coe]

/-- Scoped decidability of adjacency in `divisibilityGraph n`. -/
scoped instance instDecidableRelDivisibilityGraphAdj (n : ℕ) :
    DecidableRel (divisibilityGraph n).Adj :=
  fun a b ↦ decidable_of_iff' ((a : ℕ) ≠ (b : ℕ) ∧ ((a : ℕ) ∣ (b : ℕ) ∨ (b : ℕ) ∣ (a : ℕ)))
    divisibilityGraph_adj

/-- When `m ∣ n` and `0 < n`, inclusion of divisors yields an induced subgraph embedding
`divisibilityGraph m ↪g divisibilityGraph n`. -/
@[expose] def divisibilityGraphEmbeddingOfDvd {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n) :
    divisibilityGraph m ↪g divisibilityGraph n where
  toEmbedding :=
    { toFun := fun d ↦ ⟨d.1, Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors d.2).trans hmn, hn.ne'⟩⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h) }
  map_rel_iff' := @fun _ _ ↦ Iff.rfl

@[simp, grind =]
theorem coe_divisibilityGraphEmbeddingOfDvd_apply {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    (d : m.divisors) : ((divisibilityGraphEmbeddingOfDvd hn hmn d : n.divisors) : ℕ) = (d : ℕ) :=
  rfl

/-- The set of divisors `n.divisors` equipped with the divisibility partial order. -/
@[ext]
structure DivisorPoset (n : ℕ) where
  /-- The underlying divisor in `n.divisors`. -/
  val : n.divisors
  deriving DecidableEq

/-- Finite type instance on `DivisorPoset n` transferred from `n.divisors`. -/
instance instFintypeDivisorPoset (n : ℕ) : Fintype (DivisorPoset n) :=
  Fintype.ofEquiv n.divisors
    { toFun := DivisorPoset.mk, invFun := DivisorPoset.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Divisibility partial order on `DivisorPoset n`: `a ≤ b` iff `(a.val : ℕ) ∣ (b.val : ℕ)`. -/
instance instPartialOrderDivisorPoset (n : ℕ) : PartialOrder (DivisorPoset n) where
  le a b := (a.val : ℕ) ∣ (b.val : ℕ)
  le_refl a := Nat.dvd_refl (a.val : ℕ)
  le_trans _ _ _ hab hbc := Nat.dvd_trans hab hbc
  le_antisymm a b hab hba := DivisorPoset.ext (Subtype.ext (Nat.dvd_antisymm hab hba))

@[simp, grind =]
theorem DivisorPoset.le_iff {n : ℕ} {a b : DivisorPoset n} :
    a ≤ b ↔ (a.val : ℕ) ∣ (b.val : ℕ) := Iff.rfl
@[simp, grind =]
theorem DivisorPoset.lt_iff {n : ℕ} {a b : DivisorPoset n} :
    a < b ↔ (a.val : ℕ) ∣ (b.val : ℕ) ∧ (a.val : ℕ) ≠ (b.val : ℕ) := by
  rw [lt_iff_le_and_ne, DivisorPoset.le_iff, ne_eq, DivisorPoset.ext_iff, Subtype.ext_iff]

/-- Decidable `≤` on `DivisorPoset n`. -/
instance instDecidableLEDivisorPoset (n : ℕ) : DecidableLE (DivisorPoset n) :=
  fun a b ↦ decidable_of_iff' ((a.val : ℕ) ∣ (b.val : ℕ)) DivisorPoset.le_iff
/-- Decidable `<` on `DivisorPoset n`. -/
instance instDecidableLTDivisorPoset (n : ℕ) : DecidableLT (DivisorPoset n) :=
  fun _ _ ↦ decidable_of_iff' _ DivisorPoset.lt_iff

/-- Canonical graph isomorphism between `divisibilityGraph n` and the comparability graph of
`DivisorPoset n`. -/
@[expose] def divisibilityGraphIsoComparability (n : ℕ) :
    divisibilityGraph n ≃g Order.comparabilityGraph (DivisorPoset n) where
  toEquiv :=
    { toFun := DivisorPoset.mk, invFun := DivisorPoset.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro a b
    rw [comparabilityGraph_adj_iff_le, divisibilityGraph_adj]
    simp only [Equiv.coe_fn_mk, DivisorPoset.le_iff, ne_eq, DivisorPoset.ext_iff, Subtype.ext_iff]

@[simp, grind =]
theorem divisibilityGraphIsoComparability_apply (n : ℕ) (d : n.divisors) :
    divisibilityGraphIsoComparability n d = ⟨d⟩ := rfl
@[simp, grind =]
theorem divisibilityGraphIsoComparability_symm_apply (n : ℕ) (d : DivisorPoset n) :
    (divisibilityGraphIsoComparability n).symm d = d.val := rfl

/-- The coordinatewise integer exponent box
$S = \{\alpha \in \mathbb{Z}^d \mid \forall i,\, 0 \le \alpha_i \le a_i\}$. -/
@[expose] def exponentBox {d : ℕ} (a : Fin d → ℕ) : Set (Fin d → ℤ) :=
  {α | ∀ i, 0 ≤ α i ∧ α i ≤ (a i : ℤ)}

/-- Explicit definition of `exponentBox`. -/
theorem exponentBox_def {d : ℕ} (a : Fin d → ℕ) :
    exponentBox a = {α | ∀ i, 0 ≤ α i ∧ α i ≤ (a i : ℤ)} := rfl
@[simp, grind =]
theorem mem_exponentBox {d : ℕ} {a : Fin d → ℕ} {α : Fin d → ℤ} :
    α ∈ exponentBox a ↔ ∀ i, 0 ≤ α i ∧ α i ≤ (a i : ℤ) := Iff.rfl

/-- Scoped decidable `≤` on `exponentBox a`. -/
scoped instance instDecidableLEExponentBox {d : ℕ} (a : Fin d → ℕ) :
    DecidableLE (exponentBox a) :=
  fun x y ↦ inferInstanceAs (Decidable (∀ i : Fin d, x.1 i ≤ y.1 i))
/-- Scoped decidable `<` on `exponentBox a`. -/
scoped instance instDecidableLTExponentBox {d : ℕ} (a : Fin d → ℕ) :
    DecidableLT (exponentBox a) :=
  fun x y ↦ decidable_of_iff' (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge

/-- The set of proper nontrivial divisors `D_n \ {1, n}` inside `n.divisors`. -/
@[expose] def properDivisorsSet (n : ℕ) : Set n.divisors :=
  {d : n.divisors | (d : ℕ) ≠ 1 ∧ (d : ℕ) ≠ n}

/-- Explicit definition of `properDivisorsSet`. -/
theorem properDivisorsSet_def (n : ℕ) :
    properDivisorsSet n = {d : n.divisors | (d : ℕ) ≠ 1 ∧ (d : ℕ) ≠ n} := rfl
@[simp, grind =]
theorem mem_properDivisorsSet {n : ℕ} {d : n.divisors} :
    d ∈ properDivisorsSet n ↔ (d : ℕ) ≠ 1 ∧ (d : ℕ) ≠ n := Iff.rfl

/-- The induced subgraph of `divisibilityGraph n` on `properDivisorsSet n`. -/
@[expose] def properDivisorsGraph (n : ℕ) : SimpleGraph (properDivisorsSet n) :=
  (divisibilityGraph n).induce (properDivisorsSet n)

/-- Explicit definition of `properDivisorsGraph`. -/
theorem properDivisorsGraph_def (n : ℕ) :
    properDivisorsGraph n = (divisibilityGraph n).induce (properDivisorsSet n) := rfl
@[simp, grind =]
theorem properDivisorsGraph_adj {n : ℕ} {u v : properDivisorsSet n} :
    (properDivisorsGraph n).Adj u v ↔
      (u.1 : ℕ) ≠ (v.1 : ℕ) ∧ ((u.1 : ℕ) ∣ (v.1 : ℕ) ∨ (v.1 : ℕ) ∣ (u.1 : ℕ)) := Iff.rfl

/-- Characteristic polynomial $\det(X I - A_{D_P}) \in R[X]$ of `Order.comparabilityGraph P`. -/
noncomputable def comparabilityCharpoly (R : Type*) [CommRing R] (P : Type*) [PartialOrder P]
    [Fintype P] : Polynomial R :=
  let _ := Classical.decEq P
  let _ := Classical.decRel (Order.comparabilityGraph P).Adj
  ((Order.comparabilityGraph P).adjMatrix R).charpoly

/-- Agreement of `comparabilityCharpoly` with
`((Order.comparabilityGraph P).adjMatrix R).charpoly`. -/
theorem comparabilityCharpoly_eq_adjMatrix_charpoly (R : Type*) [CommRing R] (P : Type*)
    [PartialOrder P] [Fintype P] [DecidableEq P]
    [DecidableRel (Order.comparabilityGraph P).Adj] :
    comparabilityCharpoly R P = ((Order.comparabilityGraph P).adjMatrix R).charpoly := by
  dsimp only [comparabilityCharpoly]
  convert rfl

/-- Characteristic polynomial $\det(X I - A_{D_n}) \in R[X]$ of `divisibilityGraph n`. -/
@[expose] noncomputable def divisibilityCharpoly (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  ((divisibilityGraph n).adjMatrix R).charpoly

/-- Explicit characterization of `divisibilityCharpoly`. -/
theorem divisibilityCharpoly_eq (R : Type*) [CommRing R] (n : ℕ) :
    divisibilityCharpoly R n = ((divisibilityGraph n).adjMatrix R).charpoly := rfl

/-- `μ : ℝ` is an eigenvalue of `G` if it is an eigenvalue of `(G.adjMatrix ℝ).toLin'`. -/
def HasGraphEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℝ)) μ

/-- Agreement of `HasGraphEigenvalue` with `Module.End.HasEigenvalue (G.adjMatrix ℝ).toLin'`. -/
theorem hasGraphEigenvalue_iff_hasEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    HasGraphEigenvalue G μ ↔ Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℝ)) μ := by
  dsimp only [HasGraphEigenvalue]
  convert Iff.rfl

end Papers.arxiv_2507_06873

end
