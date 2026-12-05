module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Semiring of Functional Digraphs

Formalization of the semiring $\mathbb{F}$ of unlabelled functional digraphs and its subsemiring
$\mathbb{S}$ of cyclic functional digraphs from Section 1 of
`2026-01-07_div_R1.tex`.

## Main declarations

- `FinEndo`: concrete finite endomorphisms `(n, f : Fin n → Fin n)`.
- `FuncDigraph`: the commutative semiring $\mathbb{F}$ of isomorphism classes of finite
  endomorphisms under disjoint union (`+`) and direct product (`*`).
- `FuncDigraph.ofEndo`: canonical constructor from any finite endomorphism `f : V → V`.
- `FuncDigraph.ofEndo_eq_iff`, `FuncDigraph.ofEndo_add`, `FuncDigraph.ofEndo_mul`: isomorphism,
  disjoint-union, and direct-product characterizations of `FuncDigraph.ofEndo`.
- `FuncDigraph.size`: vertex-count semiring homomorphism `FuncDigraph →+* ℕ`.
- `FuncDigraph.natCast_injective`: injectivity of `ℕ → FuncDigraph`.
- `FuncDigraph.IsCyclic`, `FuncDigraph.cycleSubsemiring`: cyclic functional digraphs (bijective
  transition maps) and their subsemiring $\mathbb{S} \subseteq \mathbb{F}$.
- `FuncDigraph.fig1Comp1`, `FuncDigraph.fig1Comp2`, `FuncDigraph.fig1Endo`,
  `FuncDigraph.fig1_cyclic_transient_spec`: Figure 1 15-vertex
  functional digraph with 5 cyclic vertices and 10 transient vertices.
- `FuncDigraph.fig2Left`, `FuncDigraph.fig2Right`, `FuncDigraph.fig2Product`,
  `FuncDigraph.ofEndo_fig2_mul`: Figure 2 direct-product isomorphism.

## Source correspondence

- Section 1 (`lines 110-250`):
  `FuncDigraph` ($\mathbb{F}$), `FuncDigraph.ofEndo_add`, `FuncDigraph.ofEndo_mul`,
  `FuncDigraph.natCast_injective`, `FuncDigraph.IsCyclic`, `FuncDigraph.cycleSubsemiring`
  ($\mathbb{S}$), `FuncDigraph.fig1_cyclic_transient_spec`, and `FuncDigraph.ofEndo_fig2_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

/-- A concrete finite endomorphism on `Fin n`, representing a labelled functional digraph. -/
abbrev FinEndo : Type := Σ n : ℕ, Fin n → Fin n

namespace FinEndo

/-- Conjugacy equivalence of finite endomorphisms. -/
def equivRel (x y : FinEndo) : Prop :=
  ∃ e : Fin x.1 ≃ Fin y.1, ∀ i, e (x.2 i) = y.2 (e i)

private lemma equivRel_refl (x : FinEndo) : equivRel x x :=
  ⟨Equiv.refl _, fun _ ↦ rfl⟩

private lemma equivRel_symm {x y : FinEndo} (h : equivRel x y) : equivRel y x := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun j ↦ ?_⟩
  apply e.injective
  rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]

private lemma equivRel_trans {x y z : FinEndo} (hxy : equivRel x y) (hyz : equivRel y z) :
    equivRel x z := by
  obtain ⟨e₁, h₁⟩ := hxy
  obtain ⟨e₂, h₂⟩ := hyz
  exact ⟨e₁.trans e₂, fun i ↦ by simp [h₁, h₂]⟩

/-- Setoid of isomorphism classes of finite endomorphisms. -/
def instSetoid : Setoid FinEndo where
  r := equivRel
  iseqv := by exact ⟨equivRel_refl, equivRel_symm, equivRel_trans⟩

end FinEndo

/-- The semiring $\mathbb{F}$ of unlabelled functional digraphs, constructed as isomorphism classes
of finite endomorphisms. -/
def FuncDigraph : Type := Quotient FinEndo.instSetoid

namespace FuncDigraph

/-- The unlabelled functional digraph represented by a finite endomorphism `f : V → V`. -/
noncomputable def ofEndo {V : Type*} [Fintype V] (f : V → V) : FuncDigraph :=
  let e := Fintype.equivFin V
  Quotient.mk FinEndo.instSetoid ⟨Fintype.card V, fun i ↦ e (f (e.symm i))⟩

/-- Two finite endomorphisms determine the same functional digraph if and only if they are
conjugate via a bijection between their vertex types. -/
@[simp]
theorem ofEndo_eq_iff {V W : Type*} [Fintype V] [Fintype W] (f : V → V) (g : W → W) :
    ofEndo f = ofEndo g ↔ ∃ e : V ≃ W, ∀ x, e (f x) = g (e x) := by
  let eV := Fintype.equivFin V
  let eW := Fintype.equivFin W
  change Quotient.mk FinEndo.instSetoid ⟨Fintype.card V, fun i ↦ eV (f (eV.symm i))⟩ =
      Quotient.mk FinEndo.instSetoid ⟨Fintype.card W, fun i ↦ eW (g (eW.symm i))⟩ ↔ _
  rw [Quotient.eq_iff_equiv]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨eV.trans (φ.trans eW.symm), fun x ↦ ?_⟩
    have hx := hφ (eV x)
    simp only [Equiv.symm_apply_apply] at hx
    simp [hx]
  · rintro ⟨e, he⟩
    refine ⟨eV.symm.trans (e.trans eW), fun i ↦ ?_⟩
    simp [he]

private lemma ofEndo_mk (x : FinEndo) :
    ofEndo x.2 = Quotient.mk FinEndo.instSetoid x := by
  let e := Fintype.equivFin (Fin x.1)
  change Quotient.mk FinEndo.instSetoid ⟨Fintype.card (Fin x.1), fun i ↦ e (x.2 (e.symm i))⟩ =
    Quotient.mk FinEndo.instSetoid x
  rw [Quotient.eq_iff_equiv]
  exact ⟨e.symm, fun i ↦ by simp⟩

/-- Every functional digraph arises from a concrete endomorphism on `Fin n`. -/
theorem exists_ofEndo (A : FuncDigraph) :
    ∃ (n : ℕ) (f : Fin n → Fin n), A = ofEndo f := by
  induction A using Quotient.inductionOn with
  | h x => exact ⟨x.1, x.2, (ofEndo_mk x).symm⟩

/-- The empty functional digraph `0 : FuncDigraph`. -/
noncomputable instance : Zero FuncDigraph :=
  ⟨ofEndo (Fin.elim0 : Fin 0 → Fin 0)⟩

/-- The single-loop functional digraph `1 : FuncDigraph`. -/
noncomputable instance : One FuncDigraph :=
  ⟨ofEndo (id : Fin 1 → Fin 1)⟩

private lemma zero_def : (0 : FuncDigraph) = ofEndo (Fin.elim0 : Fin 0 → Fin 0) := rfl

private lemma one_def : (1 : FuncDigraph) = ofEndo (id : Fin 1 → Fin 1) := rfl

/-- Disjoint-union addition on `FuncDigraph`. -/
noncomputable instance : Add FuncDigraph where
  add := Quotient.lift₂ (fun x y ↦ ofEndo (Sum.map x.2 y.2)) fun _ _ _ _ h₁ h₂ ↦ by
    obtain ⟨e₁, he₁⟩ := h₁
    obtain ⟨e₂, he₂⟩ := h₂
    rw [ofEndo_eq_iff]
    refine ⟨e₁.sumCongr e₂, fun x ↦ ?_⟩
    cases x <;> simp [he₁, he₂]

/-- Direct-product multiplication on `FuncDigraph`. -/
noncomputable instance : Mul FuncDigraph where
  mul := Quotient.lift₂ (fun x y ↦ ofEndo (Prod.map x.2 y.2)) fun _ _ _ _ h₁ h₂ ↦ by
    obtain ⟨e₁, he₁⟩ := h₁
    obtain ⟨e₂, he₂⟩ := h₂
    rw [ofEndo_eq_iff]
    refine ⟨e₁.prodCongr e₂, fun x ↦ ?_⟩
    exact Prod.ext (he₁ x.1) (he₂ x.2)

/-- Disjoint union of finite endomorphisms corresponds to addition in `FuncDigraph`. -/
theorem ofEndo_add {V W : Type*} [Fintype V] [Fintype W] (f : V → V) (g : W → W) :
    ofEndo (Sum.map f g) = ofEndo f + ofEndo g := by
  let eV := Fintype.equivFin V
  let eW := Fintype.equivFin W
  change ofEndo (Sum.map f g) =
    Quotient.lift₂ (fun x y ↦ ofEndo (Sum.map x.2 y.2)) _
      (Quotient.mk FinEndo.instSetoid ⟨Fintype.card V, fun i ↦ eV (f (eV.symm i))⟩)
      (Quotient.mk FinEndo.instSetoid ⟨Fintype.card W, fun i ↦ eW (g (eW.symm i))⟩)
  rw [Quotient.lift₂_mk, ofEndo_eq_iff]
  refine ⟨eV.sumCongr eW, fun x ↦ ?_⟩
  cases x <;> simp

/-- Direct product of finite endomorphisms corresponds to multiplication in `FuncDigraph`. -/
theorem ofEndo_mul {V W : Type*} [Fintype V] [Fintype W] (f : V → V) (g : W → W) :
    ofEndo (Prod.map f g) = ofEndo f * ofEndo g := by
  let eV := Fintype.equivFin V
  let eW := Fintype.equivFin W
  change ofEndo (Prod.map f g) =
    Quotient.lift₂ (fun x y ↦ ofEndo (Prod.map x.2 y.2)) _
      (Quotient.mk FinEndo.instSetoid ⟨Fintype.card V, fun i ↦ eV (f (eV.symm i))⟩)
      (Quotient.mk FinEndo.instSetoid ⟨Fintype.card W, fun i ↦ eW (g (eW.symm i))⟩)
  rw [Quotient.lift₂_mk, ofEndo_eq_iff]
  refine ⟨eV.prodCongr eW, fun x ↦ ?_⟩
  exact Prod.ext (by simp) (by simp)

/-- Any endomorphism on an empty finite type represents `0 : FuncDigraph`. -/
@[simp]
theorem ofEndo_empty {V : Type*} [Fintype V] [IsEmpty V] (f : V → V) :
    ofEndo f = 0 := by
  rw [zero_def, ofEndo_eq_iff]
  exact ⟨Equiv.equivOfIsEmpty V (Fin 0), fun x ↦ isEmptyElim x⟩

/-- Any endomorphism on a `Unique` finite type represents `1 : FuncDigraph`. -/
@[simp]
theorem ofEndo_unique {V : Type*} [Fintype V] [Unique V] (f : V → V) :
    ofEndo f = 1 := by
  rw [one_def, ofEndo_eq_iff]
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ default, fun x ↦ Subsingleton.elim _ _,
    fun x ↦ Subsingleton.elim _ _⟩, fun x ↦ ?_⟩
  exact Subsingleton.elim _ _

/-- Commutative semiring structure on `FuncDigraph` induced by disjoint union and direct product. -/
noncomputable instance : CommSemiring FuncDigraph where
  add_assoc A B C := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    obtain ⟨c, h, rfl⟩ := exists_ofEndo C
    simp only [← ofEndo_add, ofEndo_eq_iff]
    refine ⟨Equiv.sumAssoc (Fin a) (Fin b) (Fin c), fun x ↦ ?_⟩
    rcases x with (x | x) | x <;> rfl
  zero_add A := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    rw [zero_def, ← ofEndo_add, ofEndo_eq_iff]
    refine ⟨Equiv.emptySum (Fin 0) (Fin a), fun x ↦ ?_⟩
    rcases x with x | x
    · exact x.elim0
    · rfl
  add_zero A := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    rw [zero_def, ← ofEndo_add, ofEndo_eq_iff]
    refine ⟨Equiv.sumEmpty (Fin a) (Fin 0), fun x ↦ ?_⟩
    rcases x with x | x
    · rfl
    · exact x.elim0
  nsmul := nsmulRec
  add_comm A B := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    simp only [← ofEndo_add, ofEndo_eq_iff]
    refine ⟨Equiv.sumComm (Fin a) (Fin b), fun x ↦ ?_⟩
    cases x <;> rfl
  mul_assoc A B C := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    obtain ⟨c, h, rfl⟩ := exists_ofEndo C
    simp only [← ofEndo_mul, ofEndo_eq_iff]
    exact ⟨Equiv.prodAssoc (Fin a) (Fin b) (Fin c), fun _ ↦ rfl⟩
  zero_mul A := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    nth_rw 1 [zero_def]
    rw [← ofEndo_mul, ofEndo_empty]
  mul_zero A := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    nth_rw 1 [zero_def]
    rw [← ofEndo_mul, ofEndo_empty]
  one_mul A := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    rw [one_def, ← ofEndo_mul, ofEndo_eq_iff]
    exact ⟨Equiv.uniqueProd (Fin a) (Fin 1), fun _ ↦ rfl⟩
  mul_one A := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    rw [one_def, ← ofEndo_mul, ofEndo_eq_iff]
    exact ⟨Equiv.prodUnique (Fin a) (Fin 1), fun _ ↦ rfl⟩
  npow := npowRec
  mul_comm A B := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    simp only [← ofEndo_mul, ofEndo_eq_iff]
    exact ⟨Equiv.prodComm (Fin a) (Fin b), fun _ ↦ rfl⟩
  left_distrib A B C := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    obtain ⟨c, h, rfl⟩ := exists_ofEndo C
    simp only [← ofEndo_add, ← ofEndo_mul, ofEndo_eq_iff]
    refine ⟨Equiv.prodSumDistrib (Fin a) (Fin b) (Fin c), fun x ↦ ?_⟩
    rcases x with ⟨x, y | y⟩ <;> rfl
  right_distrib A B C := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    obtain ⟨c, h, rfl⟩ := exists_ofEndo C
    simp only [← ofEndo_add, ← ofEndo_mul, ofEndo_eq_iff]
    refine ⟨Equiv.sumProdDistrib (Fin a) (Fin b) (Fin c), fun x ↦ ?_⟩
    rcases x with ⟨x | x, y⟩ <;> rfl

/-- The number of vertices of a functional digraph, as a semiring homomorphism into `ℕ`. -/
noncomputable def size : FuncDigraph →+* ℕ where
  toFun A := Quotient.liftOn A (fun x ↦ x.1) fun x y ⟨e, _⟩ ↦ by
    simpa using Fintype.card_congr e
  map_zero' := rfl
  map_one' := rfl
  map_add' A B := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    rw [← ofEndo_add]
    change Fintype.card (Fin a ⊕ Fin b) = Fintype.card (Fin a) + Fintype.card (Fin b)
    simp
  map_mul' A B := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    rw [← ofEndo_mul]
    change Fintype.card (Fin a × Fin b) = Fintype.card (Fin a) * Fintype.card (Fin b)
    simp

/-- The size of `ofEndo f` is the cardinality of its vertex type. -/
@[simp]
theorem size_ofEndo {V : Type*} [Fintype V] (f : V → V) :
    (ofEndo f).size = Fintype.card V :=
  rfl

/-- The canonical embedding `ℕ → FuncDigraph` is injective. -/
theorem natCast_injective : Function.Injective (Nat.cast : ℕ → FuncDigraph) := by
  have hsize : ∀ k : ℕ, (k : FuncDigraph).size = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [ih]
  intro m n h
  rw [← hsize m, ← hsize n, h]

/-- A functional digraph is cyclic (a sum of cycles) if its transition map is bijective. -/
def IsCyclic (A : FuncDigraph) : Prop :=
  Quotient.liftOn A (fun x ↦ Function.Bijective x.2) fun x y ⟨e, he⟩ ↦ by
    apply propext
    have hcomp : y.2 = e ∘ x.2 ∘ e.symm := by
      ext j
      simp [he]
    rw [hcomp]
    exact ⟨fun h ↦ e.bijective.comp (h.comp e.symm.bijective), fun h ↦ by
      have h' : x.2 = e.symm ∘ (e ∘ x.2 ∘ e.symm) ∘ e := by
        ext i
        simp
      rw [h']
      exact e.symm.bijective.comp (h.comp e.bijective)⟩

/-- `ofEndo f` is cyclic if and only if `f` is bijective. -/
@[simp]
theorem isCyclic_ofEndo {V : Type*} [Fintype V] (f : V → V) :
    (ofEndo f).IsCyclic ↔ Function.Bijective f := by
  let e := Fintype.equivFin V
  change Function.Bijective (e ∘ f ∘ e.symm) ↔ Function.Bijective f
  constructor
  · intro h
    have hf : f = e.symm ∘ (e ∘ f ∘ e.symm) ∘ e := by
      ext v
      simp
    rw [hf]
    exact e.symm.bijective.comp (h.comp e.bijective)
  · intro h
    exact e.bijective.comp (h.comp e.symm.bijective)

/-- The subsemiring $\mathbb{S} \subseteq \mathbb{F}$ of cyclic functional digraphs. -/
noncomputable def cycleSubsemiring : Subsemiring FuncDigraph where
  carrier := {A | A.IsCyclic}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, zero_def, isCyclic_ofEndo]
    exact ⟨fun x ↦ x.elim0, fun x ↦ x.elim0⟩
  one_mem' := by
    rw [Set.mem_ofPred_eq, one_def, isCyclic_ofEndo]
    exact Function.bijective_id
  add_mem' {A B} hA hB := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    rw [Set.mem_ofPred_eq, isCyclic_ofEndo] at hA hB
    rw [Set.mem_ofPred_eq, ← ofEndo_add, isCyclic_ofEndo]
    exact hA.sumMap hB
  mul_mem' {A B} hA hB := by
    obtain ⟨a, f, rfl⟩ := exists_ofEndo A
    obtain ⟨b, g, rfl⟩ := exists_ofEndo B
    rw [Set.mem_ofPred_eq, isCyclic_ofEndo] at hA hB
    rw [Set.mem_ofPred_eq, ← ofEndo_mul, isCyclic_ofEndo]
    exact hA.prodMap hB

/-- Membership in `cycleSubsemiring` is equivalent to `IsCyclic`. -/
@[simp]
theorem mem_cycleSubsemiring {A : FuncDigraph} :
    A ∈ cycleSubsemiring ↔ A.IsCyclic :=
  Iff.rfl

/-! ### Section 1: Figure Witnesses -/

/-- First connected component (vertices `1..8`, indexed `0..7`) of Figure 1: a `2`-cycle `{0, 1}`
with six transient vertices feeding into it. -/
def fig1Comp1 : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 0 | 7 => 0

/-- Second connected component (vertices `9..15`, indexed `0..6`) of Figure 1: a `3`-cycle
`{0, 1, 2}` with four transient vertices feeding into it. -/
def fig1Comp2 : Fin 7 → Fin 7
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 0

/-- Full 15-vertex functional digraph of Figure 1. -/
def fig1Endo : Fin 15 → Fin 15
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 2 | 6 => 0 | 7 => 0
  | 8 => 9 | 9 => 10 | 10 => 8 | 11 => 9 | 12 => 11 | 13 => 11 | 14 => 8

/-- Figure 1 witness (`\label{fig:cyclic_transient}`, `lines 110-168`): `fig1Endo` is the disjoint
sum of its `8`-vertex and `7`-vertex components, has `15` vertices in total, is non-cyclic, and
partitions into `5` cyclic vertices (`fig1Endo^[6] v = v`, forming a `2`-cycle and a `3`-cycle) and
`10` transient vertices. -/
theorem fig1_cyclic_transient_spec :
    ofEndo fig1Endo = ofEndo fig1Comp1 + ofEndo fig1Comp2 ∧
      (ofEndo fig1Endo).size = 15 ∧
      ¬ (ofEndo fig1Endo).IsCyclic ∧
      (Finset.univ.filter (fun v : Fin 15 ↦ (fig1Endo^[6]) v = v)).card = 5 ∧
      (Finset.univ.filter (fun v : Fin 15 ↦ (fig1Endo^[6]) v ≠ v)).card = 10 := by
  have hsum : ofEndo fig1Endo = ofEndo fig1Comp1 + ofEndo fig1Comp2 := by
    rw [← ofEndo_add, ofEndo_eq_iff]
    exact ⟨(finSumFinEquiv (m := 8) (n := 7)).symm, by decide⟩
  refine ⟨hsum, by simp, ?_, by decide, by decide⟩
  rw [isCyclic_ofEndo]
  intro hbij
  have hinj : fig1Endo 0 = fig1Endo 2 := rfl
  exact absurd (hbij.1 hinj) (by decide)

/-- Left factor (`3` vertices `a, b, c`) of Figure 2. -/
def fig2Left : Fin 3 → Fin 3
  | 0 => 1 | 1 => 0 | 2 => 0

/-- Right factor (`5` vertices `1, 2, 3, 4, 5`) of Figure 2. -/
def fig2Right : Fin 5 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 3

/-- Drawn `15`-vertex product functional digraph of Figure 2, ordered as
`(a1, b2, a3, b1, a2, b3, b4, c3, c4, a5, c2, b5, a4, c5, c1)`. -/
def fig2Product : Fin 15 → Fin 15
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 0
  | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 6 | 10 => 2
  | 11 => 12 | 12 => 3 | 13 => 12 | 14 => 4

private def fig2EquivTo : Fin 3 × Fin 5 → Fin 15
  | (0, 0) => 0 | (0, 1) => 4 | (0, 2) => 2 | (0, 3) => 12 | (0, 4) => 9
  | (1, 0) => 3 | (1, 1) => 1 | (1, 2) => 5 | (1, 3) => 6 | (1, 4) => 11
  | (2, 0) => 14 | (2, 1) => 10 | (2, 2) => 7 | (2, 3) => 8 | (2, 4) => 13

private def fig2EquivInv : Fin 15 → Fin 3 × Fin 5
  | 0 => (0, 0) | 1 => (1, 1) | 2 => (0, 2) | 3 => (1, 0) | 4 => (0, 1)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (2, 2) | 8 => (2, 3) | 9 => (0, 4)
  | 10 => (2, 1) | 11 => (1, 4) | 12 => (0, 3) | 13 => (2, 4) | 14 => (2, 0)

/-- Figure 2 witness (`\label{fig:product}`, `lines 174-250`): the product of `ofEndo fig2Left` and
`ofEndo fig2Right` in `FuncDigraph` equals `ofEndo fig2Product` on `15` vertices (`6` cyclic and
`9` transient). -/
theorem ofEndo_fig2_mul :
    ofEndo fig2Left * ofEndo fig2Right = ofEndo fig2Product ∧
      (ofEndo fig2Product).size = 15 ∧
      (Finset.univ.filter (fun v : Fin 15 ↦ (fig2Product^[6]) v = v)).card = 6 := by
  refine ⟨?_, by simp, by decide⟩
  rw [← ofEndo_mul, ofEndo_eq_iff]
  refine ⟨⟨fig2EquivTo, fig2EquivInv, by decide, by decide⟩, ?_⟩
  decide

end FuncDigraph

end Papers.arxiv_2504_11943
