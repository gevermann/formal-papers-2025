module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaromir Viswanathan, Olivier Adjoua, César
   Feniou, Siwar Badreddine, Jean-Philip Piquemal, "An Optimized Construction of Lie Algebra
   Generator Pools for Variational Quantum Eigensolvers in Chemistry", arXiv:2511.22593,
   https://arxiv.org/abs/2511.22593, DOI: https://doi.org/10.1038/s42005-026-02879-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Lie-Algebraic Preliminaries for Generator Pools

This module formalizes the Lie-algebraic preliminaries of Viswanathan–Adjoua–Feniou–Badreddine–
Piquemal (`arXiv:2511.22593`, `main.tex` §2.2–§2.3):

- **Definition 1** (`main.tex:218-226`): the adjoint endomorphism `adjointMap` (`LieAlgebra.ad`).
- **Definition 2** (`main.tex:228-235`): the bracket-closure `bracketClosure`
  of nested adjoint sequences, together with the Jacobi-identity equivalence
  `lieClosure_eq_lieSpan` showing that its linear span equals `LieSubalgebra.lieSpan`.
- **Definition 3** (`main.tex:238-246`) and **Remark 4**
  (`main.tex:247-253`): completeness (`IsCompletePool`) of a generator set for a Lie subalgebra.
- **Definition 5** (`main.tex:255-257`): minimal complete pools (`IsMinimalCompletePoolIn`) within
  a specified pool alphabet `S` (in the paper, the set of skew-Hermitian Pauli strings).
- **Definition 16** (`main.tex:380-387`) and **Proposition 17**
  (`main.tex:389`): bracket-independence (`IsBracketIndependent`), Lie-independence
  (`IsLieIndependent`), and the proof that every minimal complete pool is Lie-independent and hence
  bracket-independent.
-/

public section

namespace Papers.arxiv_2511_22593

attribute [local instance 100] LieRing.ofAssociativeRing

section AdjointAndClosure

/-- **Definition 1** (`main.tex:218-226`): the adjoint endomorphism `ad_α(β) = [α, β]` on a Lie
algebra `L` over `R`, directly referencing Mathlib's `LieAlgebra.ad`. -/
abbrev adjointMap (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    L →ₗ⁅R⁆ Module.End R L :=
  LieAlgebra.ad R L

section
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem adjointMap_apply (α β : L) : adjointMap R L α β = ⁅α, β⁆ :=
  LieAlgebra.ad_apply R L α β

/-- For an associative `R`-algebra `A` (such as a matrix algebra), `adjointMap R A α β` is the
associative commutator `α * β - β * α` (`main.tex:223`). -/
theorem adjointMap_associative_apply {A : Type*} [Ring A] [Algebra R A] (α β : A) :
    adjointMap R A α β = α * β - β * α := by
  rw [adjointMap_apply, Ring.lie_def]

/-- Repeated application of adjoint maps along a list `[a_n, ..., a_1]` to a base element `a_0`:
`ad_{a_n} ∘ ⋯ ∘ ad_{a_1} (a_0)`. -/
def nestedAdjoint (l : List L) (a₀ : L) : L :=
  l.foldr (fun a acc ↦ ⁅a, acc⁆) a₀

@[simp]
theorem nestedAdjoint_nil (a₀ : L) : nestedAdjoint ([] : List L) a₀ = a₀ := by rfl

@[simp]
theorem nestedAdjoint_cons (a : L) (l : List L) (a₀ : L) :
    nestedAdjoint (a :: l) a₀ = ⁅a, nestedAdjoint l a₀⁆ := by rfl

/-- **Definition 2** (`main.tex:228-235`): the **bracket-closure**
`⟨A⟩_{[·,·]}` of a subset `A ⊆ L`, consisting of all nested adjoint sequences
`ad_{α_n} ∘ ⋯ ∘ ad_{α_1} (α_0)` with `α_0, ..., α_n ∈ A` (at length `0`, `A` itself). -/
def bracketClosure (A : Set L) : Set L :=
  { x : L | ∃ (l : List L) (a₀ : L), (∀ a ∈ l, a ∈ A) ∧ a₀ ∈ A ∧ nestedAdjoint l a₀ = x }

theorem subset_bracketClosure (A : Set L) : A ⊆ bracketClosure A :=
  fun a ha ↦ ⟨[], a, fun _ h ↦ absurd h (List.not_mem_nil), ha, rfl⟩

theorem lie_mem_bracketClosure {A : Set L} {a x : L} (ha : a ∈ A) (hx : x ∈ bracketClosure A) :
    ⁅a, x⁆ ∈ bracketClosure A := by
  rcases hx with ⟨l, a₀, hl, ha₀, rfl⟩
  exact ⟨a :: l, a₀, fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ha
    · exact hl b hb', ha₀, rfl⟩

theorem bracketClosure_mono {A B : Set L} (hAB : A ⊆ B) :
    bracketClosure A ⊆ bracketClosure B := by
  rintro x ⟨l, a₀, hl, ha₀, rfl⟩
  exact ⟨l, a₀, fun a ha ↦ hAB (hl a ha), hAB ha₀, rfl⟩

end

/-- **Definition 3** (`main.tex:238-246`): the **Lie-closure**
`⟨A⟩_Lie := span_R(⟨A⟩_{[·,·]})` of a subset `A ⊆ L`. -/
def lieClosure (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (A : Set L) :
    Submodule R L :=
  Submodule.span R (bracketClosure A)

section
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem subset_lieClosure (A : Set L) : A ⊆ (lieClosure R A : Set L) :=
  (subset_bracketClosure A).trans Submodule.subset_span

theorem bracketClosure_subset_lieClosure (A : Set L) :
    bracketClosure A ⊆ (lieClosure R A : Set L) :=
  Submodule.subset_span

theorem lieClosure_mono {A B : Set L} (hAB : A ⊆ B) : lieClosure R A ≤ lieClosure R B :=
  Submodule.span_mono (bracketClosure_mono hAB)

private theorem bracketClosure_subset_lieSpan (A : Set L) :
    bracketClosure A ⊆ (LieSubalgebra.lieSpan R L A : Set L) := by
  rintro x ⟨l, a₀, hl, ha₀, rfl⟩
  induction l with
  | nil => exact LieSubalgebra.subset_lieSpan ha₀
  | cons a l ih =>
    have ha : a ∈ LieSubalgebra.lieSpan R L A :=
      LieSubalgebra.subset_lieSpan (hl a List.mem_cons_self)
    have hrest : nestedAdjoint l a₀ ∈ LieSubalgebra.lieSpan R L A :=
      ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    exact (LieSubalgebra.lieSpan R L A).lie_mem ha hrest

private theorem lie_mem_lieClosure_of_mem_left {A : Set L} {a : L} (ha : a ∈ A)
    {y : L} (hy : y ∈ lieClosure R A) : ⁅a, y⁆ ∈ lieClosure R A := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · intro x hx
    exact Submodule.subset_span (lie_mem_bracketClosure ha hx)
  · simp
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [lie_add]
    exact (lieClosure R A).add_mem hx₁ hx₂
  · intro c x _ hx
    rw [lie_smul]
    exact (lieClosure R A).smul_mem c hx

private theorem lie_nestedAdjoint_mem_lieClosure {A : Set L} :
    ∀ (l : List L) (a₀ : L), (∀ a ∈ l, a ∈ A) → a₀ ∈ A →
      ∀ y ∈ lieClosure R A, ⁅nestedAdjoint l a₀, y⁆ ∈ lieClosure R A
  | [], a₀, _, ha₀, y, hy => lie_mem_lieClosure_of_mem_left ha₀ hy
  | a :: l, a₀, hl, ha₀, y, hy => by
    have ha : a ∈ A := hl a List.mem_cons_self
    have hl' : ∀ b ∈ l, b ∈ A := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    have h1 : ⁅a, ⁅nestedAdjoint l a₀, y⁆⁆ ∈ lieClosure R A :=
      lie_mem_lieClosure_of_mem_left ha (lie_nestedAdjoint_mem_lieClosure l a₀ hl' ha₀ y hy)
    have h2 : ⁅nestedAdjoint l a₀, ⁅a, y⁆⁆ ∈ lieClosure R A :=
      lie_nestedAdjoint_mem_lieClosure l a₀ hl' ha₀ ⁅a, y⁆ (lie_mem_lieClosure_of_mem_left ha hy)
    -- Jacobi identity: `⁅⁅a, x⁆, y⁆ = ⁅a, ⁅x, y⁆⁆ - ⁅x, ⁅a, y⁆⁆`.
    rw [nestedAdjoint_cons, lie_lie]
    exact (lieClosure R A).sub_mem h1 h2

private theorem lie_mem_lieClosure {A : Set L} {x y : L}
    (hx : x ∈ lieClosure R A) (hy : y ∈ lieClosure R A) : ⁅x, y⁆ ∈ lieClosure R A := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro z ⟨l, a₀, hl, ha₀, rfl⟩
    exact lie_nestedAdjoint_mem_lieClosure l a₀ hl ha₀ y hy
  · simp
  · intro x₁ x₂ _ _ hx₁ hx₂
    rw [add_lie]
    exact (lieClosure R A).add_mem hx₁ hx₂
  · intro c x' _ hx'
    rw [smul_lie]
    exact (lieClosure R A).smul_mem c hx'

/-- The Lie-closure `span_R(⟨A⟩_{[·,·]})` coincides as an `R`-submodule with Mathlib's
`LieSubalgebra.lieSpan R L A`. -/
theorem lieClosure_eq_lieSpan (A : Set L) :
    lieClosure R A = (LieSubalgebra.lieSpan R L A : Submodule R L) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (bracketClosure_subset_lieSpan A)
  · let K : LieSubalgebra R L :=
      { lieClosure R A with
        lie_mem' := fun hx hy ↦ lie_mem_lieClosure hx hy }
    have hle : LieSubalgebra.lieSpan R L A ≤ K :=
      LieSubalgebra.lieSpan_le.mpr (subset_lieClosure A)
    exact hle

end

/-- **Definition 3** (`main.tex:238-246`): a subset `A ⊆ L` is a
**complete pool** for a Lie subalgebra `g` over `R` if `⟨A⟩_Lie = g`. -/
def IsCompletePool (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (g : LieSubalgebra R L) (A : Set L) : Prop :=
  lieClosure R A = (g : Submodule R L)

section
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem IsCompletePool.subset {g : LieSubalgebra R L} {A : Set L}
    (h : IsCompletePool R g A) : A ⊆ (g : Set L) := by
  intro a ha
  have : a ∈ lieClosure R A := subset_lieClosure A ha
  rwa [h] at this

theorem IsCompletePool.lieClosure_eq {g : LieSubalgebra R L} {A : Set L}
    (h : IsCompletePool R g A) : lieClosure R A = (g : Submodule R L) := h

theorem isCompletePool_iff_lieSpan_eq {g : LieSubalgebra R L} {A : Set L} :
    IsCompletePool R g A ↔ LieSubalgebra.lieSpan R L A = g := by
  rw [IsCompletePool, lieClosure_eq_lieSpan]
  exact ⟨fun h ↦ by ext x; exact SetLike.ext_iff.mp h x,
    fun h ↦ congrArg LieSubalgebra.toSubmodule h⟩

/-- **Remark 4** (`main.tex:247-253`): for a subset `A ⊆ g` of a Lie subalgebra `g`, completeness
(`⟨A⟩_Lie = g`) is equivalent to `g ⊆ ⟨A⟩_Lie`. -/
theorem isCompletePool_iff_le_of_subset {g : LieSubalgebra R L} {A : Set L}
    (hAg : A ⊆ (g : Set L)) :
    IsCompletePool R g A ↔ (g : Submodule R L) ≤ lieClosure R A := by
  rw [IsCompletePool]
  constructor
  · intro h; exact h.symm.le
  · intro h
    apply le_antisymm _ h
    rw [lieClosure_eq_lieSpan]
    exact LieSubalgebra.lieSpan_le.mpr hAg

theorem IsCompletePool.of_subset_of_lieClosure_eq {g : LieSubalgebra R L} {A B : Set L}
    (hA : IsCompletePool R g A) (hEq : lieClosure R A = lieClosure R B) :
    IsCompletePool R g B :=
  hEq.symm.trans hA

end

/-- **Definition 5** (`main.tex:255-257`): a finite subset `A` drawn from an ambient generator
alphabet `S` (in the paper, the set of skew-Hermitian Pauli strings `i P_N^*`) is a
**Minimal Complete Pool (MCP)** for `g` within `S` if `A ⊆ S`, `A` is complete for `g`, and every
complete pool `B ⊆ S` for `g` has `A.card ≤ B.card`. -/
def IsMinimalCompletePoolIn (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (g : LieSubalgebra R L) (S : Set L) (A : Finset L) : Prop :=
  (A : Set L) ⊆ S ∧ IsCompletePool R g (A : Set L) ∧
    ∀ B : Finset L, (B : Set L) ⊆ S → IsCompletePool R g (B : Set L) → A.card ≤ B.card

section
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem IsMinimalCompletePoolIn.subset_alphabet {g : LieSubalgebra R L} {S : Set L} {A : Finset L}
    (h : IsMinimalCompletePoolIn R g S A) : (A : Set L) ⊆ S := h.1

theorem IsMinimalCompletePoolIn.isCompletePool {g : LieSubalgebra R L} {S : Set L} {A : Finset L}
    (h : IsMinimalCompletePoolIn R g S A) : IsCompletePool R g (A : Set L) := h.2.1

theorem IsMinimalCompletePoolIn.card_le {g : LieSubalgebra R L} {S : Set L} {A B : Finset L}
    (hA : IsMinimalCompletePoolIn R g S A) (hBS : (B : Set L) ⊆ S)
    (hBc : IsCompletePool R g (B : Set L)) : A.card ≤ B.card := hA.2.2 B hBS hBc

theorem IsMinimalCompletePoolIn.mk {g : LieSubalgebra R L} {S : Set L} {A : Finset L}
    (hAS : (A : Set L) ⊆ S) (hcomp : IsCompletePool R g (A : Set L))
    (hmin : ∀ B : Finset L, (B : Set L) ⊆ S → IsCompletePool R g (B : Set L) → A.card ≤ B.card) :
    IsMinimalCompletePoolIn R g S A :=
  ⟨hAS, hcomp, hmin⟩

theorem IsMinimalCompletePoolIn.card_eq {g : LieSubalgebra R L} {S : Set L} {A B : Finset L}
    (hA : IsMinimalCompletePoolIn R g S A) (hB : IsMinimalCompletePoolIn R g S B) :
    A.card = B.card :=
  le_antisymm (hA.2.2 B hB.1 hB.2.1) (hB.2.2 A hA.1 hA.2.1)

/-- **Definition 16** (`main.tex:380-387`): a set `A ⊆ L` is
**bracket-independent** if no element `a ∈ A` belongs to the bracket-closure `⟨A \ {a}⟩_{[·,·]}`.
-/
def IsBracketIndependent (A : Set L) : Prop :=
  ∀ a ∈ A, a ∉ bracketClosure (A \ {a})

end

/-- Stronger notion: **Lie-independence**, meaning no element `a ∈ A` lies in the Lie-closure
`⟨A \ {a}⟩_Lie = span_R(⟨A \ {a}⟩_{[·,·]})`. -/
def IsLieIndependent (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (A : Set L) : Prop :=
  ∀ a ∈ A, a ∉ lieClosure R (A \ {a})

section
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem isLieIndependent_iff {A : Set L} :
    IsLieIndependent R A ↔ ∀ a ∈ A, a ∉ lieClosure R (A \ {a}) := Iff.rfl

theorem isBracketIndependent_iff {A : Set L} :
    IsBracketIndependent A ↔ ∀ a ∈ A, a ∉ bracketClosure (A \ {a}) := Iff.rfl

theorem IsLieIndependent.isBracketIndependent {A : Set L} (h : IsLieIndependent R A) :
    IsBracketIndependent A :=
  fun a ha hmem ↦ h a ha (bracketClosure_subset_lieClosure _ hmem)

/-- Every minimal complete pool `A` is Lie-independent: removing any element `a ∈ ⟨A \ {a}⟩_Lie`
would leave a strictly smaller complete pool. -/
theorem IsMinimalCompletePoolIn.isLieIndependent {g : LieSubalgebra R L} {S : Set L}
    {A : Finset L} (hA : IsMinimalCompletePoolIn R g S A) :
    IsLieIndependent R (A : Set L) := by
  classical
  intro a ha hmem
  let B : Finset L := A.erase a
  have hBset : (B : Set L) = (A : Set L) \ {a} := Finset.coe_erase a A
  have hBS : (B : Set L) ⊆ S := by
    rw [hBset]
    exact Set.sdiff_subset.trans hA.1
  have hBcomp : IsCompletePool R g (B : Set L) := by
    rw [isCompletePool_iff_lieSpan_eq]
    apply le_antisymm
    · rw [LieSubalgebra.lieSpan_le]
      exact (Finset.coe_subset.mpr (Finset.erase_subset a A)).trans hA.2.1.subset
    · rw [← isCompletePool_iff_lieSpan_eq.mp hA.2.1, LieSubalgebra.lieSpan_le]
      intro x hx
      by_cases hxa : x = a
      · subst hxa
        change x ∈ (LieSubalgebra.lieSpan R L (B : Set L) : Submodule R L)
        rw [← lieClosure_eq_lieSpan, hBset]
        exact hmem
      · exact LieSubalgebra.subset_lieSpan (by rw [hBset]; exact ⟨hx, hxa⟩)
  have hle : A.card ≤ B.card := hA.2.2 B hBS hBcomp
  have hlt : B.card < A.card := Finset.card_erase_lt_of_mem ha
  omega

/-- **Proposition 17** (`main.tex:389`): every Minimal Complete Pool is necessarily
bracket-independent. -/
theorem IsMinimalCompletePoolIn.isBracketIndependent {g : LieSubalgebra R L} {S : Set L}
    {A : Finset L} (hA : IsMinimalCompletePoolIn R g S A) :
    IsBracketIndependent (A : Set L) :=
  hA.isLieIndependent.isBracketIndependent

end

end AdjointAndClosure

end Papers.arxiv_2511_22593
