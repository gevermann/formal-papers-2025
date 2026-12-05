module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Majid
   Alizadeh, Alireza Mahmoudian, "A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic
   Topological Logic", arXiv:2502.09456 (v1), https://arxiv.org/abs/2502.09456v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Topology.Sets.Opens

/-!
# Abstract Implications, $\nabla$-Algebras, and Dynamic Topological Systems

This module formalizes the algebraic and topological semantics from Section 1 of
Amirhossein Akbar Tabatabai, Majid Alizadeh, and Alireza Mahmoudian, *"A Cut-free Sequent
Calculus for Basic Intuitionistic Dynamic Topological Logic"*, arXiv:2502.09456v1, under standard
Lean axioms.

We define abstract implications on meet-semilattices with top, $\nabla$-algebras on bounded
lattices, normal and Heyting $\nabla$-algebras, the induced modal operator $\Box a := \top \to a$
and its Galois connection $\nabla \dashv \Box$, the reduction $a \to b = \Box(a \Rightarrow b)$
over Heyting algebras, and the canonical normal Heyting $\nabla$-algebras arising from dynamic
locales (frame endomorphisms) and dynamic topological systems (continuous self-maps via open-set
preimages).

## Main declarations

- `Papers.arxiv_2502_09456.IsAbstractImplication`: abstract implication on a meet-semilattice
  with top, preserving order from $A^{\mathrm{op}} \times A$ to $A$ and satisfying $a \to a = \top$
  and $(a \to b) \sqcap (b \to c) \le a \to c$.
- `Papers.arxiv_2502_09456.NablaAlgebra`: a bounded lattice equipped with operations
  $\nabla : A \to A$ and $\to : A \to A \to A$ linked by the adjunction
  $\nabla c \sqcap a \le b \iff c \le a \to b$.
- `Papers.arxiv_2502_09456.NablaAlgebra.box`: the universal future modality
  $\Box a := \top \to a$, right adjoint to $\nabla$ (`galoisConnection_nabla_box`).
- `Papers.arxiv_2502_09456.NablaAlgebra.isAbstractImplication_imp`: in every $\nabla$-algebra,
  the dynamic implication $\to$ is an abstract implication.
- `Papers.arxiv_2502_09456.NablaAlgebra.IsNormal`: normality condition stating that $\nabla$
  preserves all finite meets ($\nabla \top = \top$ and $\nabla(a \sqcap b) = \nabla a \sqcap
  \nabla b$, extending to `Finset.inf`, `List.foldr`, and `Multiset.inf`).
- `Papers.arxiv_2502_09456.NablaAlgebra.imp_eq_box_himp` and
  `Papers.arxiv_2502_09456.NablaAlgebra.ofHeytingGalois`: equivalence between Heyting
  $\nabla$-algebras and Heyting algebras equipped with a Galois connection $\nabla \dashv \Box$.
- `Papers.arxiv_2502_09456.NablaAlgebra.trivial`,
  `Papers.arxiv_2502_09456.NablaAlgebra.ofHeytingAlgebra`,
  `Papers.arxiv_2502_09456.NablaAlgebra.ofFrameHom`, and
  `Papers.arxiv_2502_09456.NablaAlgebra.ofContinuousMap`: canonical $\nabla$-algebra
  instantiations from bounded lattices, Heyting algebras, dynamic locales, and dynamic
  topological systems, together with the concrete non-trivial dynamical benchmark
  `Papers.arxiv_2502_09456.NablaAlgebra.boolNotNablaAlgebra`.

## Source correspondence

- `main.tex`, Section 1:
  - Definition 1 (`\label{dfn: Implication}`, lines 102–107): `IsAbstractImplication`.
  - Definition 2 (`\label{dfn:n-alg}`, lines 111–117): `NablaAlgebra`, `NablaAlgebra.nabla_mono`,
    `NablaAlgebra.nabla_bot`, `NablaAlgebra.nabla_sup`, `NablaAlgebra.IsNormal`.
  - Inline remarks on Heyting and trivial $\nabla$-algebras (lines 118–122):
    `NablaAlgebra.box`, `NablaAlgebra.galoisConnection_nabla_box`,
    `NablaAlgebra.imp_eq_box_himp`, `NablaAlgebra.ofHeytingGalois`,
    `NablaAlgebra.heytingEquivGalois`, `NablaAlgebra.isAbstractImplication_imp`,
    `NablaAlgebra.trivial`, `NablaAlgebra.ofHeytingAlgebra`.
  - Dynamic locales and dynamic topological systems (lines 126–132):
    `NablaAlgebra.ofFrameHom`, `NablaAlgebra.isNormal_ofFrameHom`,
    `NablaAlgebra.ofContinuousMap`, `NablaAlgebra.isNormal_ofContinuousMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09456

open OrderDual

universe u

/-! ### Abstract Implications -/

section AbstractImplication

variable {A : Type u} [SemilatticeInf A] [OrderTop A]

/-- An operation $\to : A \to A \to A$ on a meet-semilattice with top is an abstract implication
if it is antitone in its first argument and monotone in its second argument, satisfies reflexivity
$a \to a = \top$, and satisfies internal transitivity $(a \to b) \sqcap (b \to c) \le a \to c$. -/
def IsAbstractImplication (imp : A → A → A) : Prop :=
  (∀ ⦃a₁ a₂ b₁ b₂ : A⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → imp a₂ b₁ ≤ imp a₁ b₂) ∧
    (∀ a : A, imp a a = ⊤) ∧
    ∀ a b c : A, imp a b ⊓ imp b c ≤ imp a c

/-- Definitional unfolding of `IsAbstractImplication`. -/
theorem isAbstractImplication_def (imp : A → A → A) :
    IsAbstractImplication imp =
      ((∀ ⦃a₁ a₂ b₁ b₂ : A⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → imp a₂ b₁ ≤ imp a₁ b₂) ∧
        (∀ a : A, imp a a = ⊤) ∧
        ∀ a b c : A, imp a b ⊓ imp b c ≤ imp a c) :=
  rfl

@[simp, grind =]
theorem isAbstractImplication_iff {imp : A → A → A} :
    IsAbstractImplication imp ↔
      (∀ ⦃a₁ a₂ b₁ b₂ : A⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → imp a₂ b₁ ≤ imp a₁ b₂) ∧
        (∀ a : A, imp a a = ⊤) ∧
        ∀ a b c : A, imp a b ⊓ imp b c ≤ imp a c :=
  Iff.rfl

namespace IsAbstractImplication

variable {imp : A → A → A}

/-- Joint order-preservation of an abstract implication in curried form: contravariant in the
antecedent and covariant in the consequent. -/
theorem imp_mono (h : IsAbstractImplication imp) ⦃a₁ a₂ b₁ b₂ : A⦄ (ha : a₁ ≤ a₂)
    (hb : b₁ ≤ b₂) : imp a₂ b₁ ≤ imp a₁ b₂ :=
  h.1 ha hb

/-- An abstract implication defines a monotone map $(A, \le)^{\mathrm{op}} \times (A, \le) \to
(A, \le)$. -/
theorem mono (h : IsAbstractImplication imp) :
    Monotone (fun p : Aᵒᵈ × A ↦ imp (ofDual p.1) p.2) :=
  fun _ _ hp ↦ h.1 hp.1 hp.2

/-- An abstract implication is antitone in its left (antecedent) argument. -/
theorem antitone_left (h : IsAbstractImplication imp) (b : A) :
    Antitone (fun a ↦ imp a b) :=
  fun _ _ ha ↦ h.1 ha le_rfl

/-- An abstract implication is monotone in its right (consequent) argument. -/
theorem monotone_right (h : IsAbstractImplication imp) (a : A) :
    Monotone (fun b ↦ imp a b) :=
  fun _ _ hb ↦ h.1 le_rfl hb

/-- Reflexivity $a \to a = \top$ of an abstract implication. -/
theorem imp_self (h : IsAbstractImplication imp) (a : A) : imp a a = ⊤ :=
  h.2.1 a

/-- Internal transitivity $(a \to b) \sqcap (b \to c) \le a \to c$ of an abstract implication. -/
theorem imp_inf_imp_le (h : IsAbstractImplication imp) (a b c : A) :
    imp a b ⊓ imp b c ≤ imp a c :=
  h.2.2 a b c

/-- Every ordered pair $a \le b$ evaluates to $\top$ under an abstract implication. -/
theorem imp_eq_top_of_le (h : IsAbstractImplication imp) {a b : A} (hab : a ≤ b) :
    imp a b = ⊤ :=
  top_le_iff.mp (h.imp_self a ▸ h.monotone_right a hab)

/-- Implication into $\top$ is identically $\top$. -/
theorem imp_top (h : IsAbstractImplication imp) (a : A) : imp a ⊤ = ⊤ :=
  h.imp_eq_top_of_le le_top

/-- In particular, $\top \to \top = \top$. -/
theorem top_imp_top (h : IsAbstractImplication imp) : imp ⊤ ⊤ = ⊤ :=
  h.imp_self ⊤

/-- Any element is bounded above by $a \to \top$. -/
theorem le_imp_top (h : IsAbstractImplication imp) (a b : A) : b ≤ imp a ⊤ := by
  rw [h.imp_top]
  exact le_top

end IsAbstractImplication

end AbstractImplication

/-! ### $\nabla$-Algebras and Normality -/

/-- A $\nabla$-algebra on a bounded lattice $A$ consists of a unary modal operator
$\nabla : A \to A$ and a binary implication $\to : A \to A \to A$ satisfying the adjunction
$\nabla c \sqcap a \le b \iff c \le a \to b$ for all $a, b, c \in A$. -/
@[ext]
structure NablaAlgebra (A : Type u) [Lattice A] [BoundedOrder A] where
  /-- The unary modal/past operator $\nabla : A \to A$. -/
  nabla : A → A
  /-- The binary dynamic implication $\to : A \to A \to A$. -/
  imp : A → A → A
  /-- Adjunction law $\nabla c \sqcap a \le b \iff c \le a \to b$. -/
  nabla_inf_le_iff : ∀ a b c : A, nabla c ⊓ a ≤ b ↔ c ≤ imp a b

namespace NablaAlgebra

section BoundedLattice

variable {A : Type u} [Lattice A] [BoundedOrder A]

/-- Two $\nabla$-algebras with the same unary operator $\nabla$ coincide, because $\to$ is
uniquely determined by the adjunction $\nabla c \sqcap a \le b \iff c \le a \to b$. -/
theorem ext_nabla {N₁ N₂ : NablaAlgebra A} (h : ∀ a, N₁.nabla a = N₂.nabla a) : N₁ = N₂ := by
  ext a b
  · exact h a
  · exact eq_of_forall_le_iff fun c ↦ by
      rw [← N₁.nabla_inf_le_iff, ← N₂.nabla_inf_le_iff, h]

/-- The universal future modality $\Box a := \top \to a$ associated to a $\nabla$-algebra. -/
def box (N : NablaAlgebra A) (a : A) : A :=
  N.imp ⊤ a

/-- Function-level unfolding of `NablaAlgebra.box`. -/
theorem box_def (N : NablaAlgebra A) : N.box = N.imp ⊤ :=
  rfl

/-- Pointwise unfolding of `NablaAlgebra.box`. -/
@[grind =]
theorem box_apply (N : NablaAlgebra A) (a : A) : N.box a = N.imp ⊤ a :=
  rfl

/-- Adjunction between the past modality $\nabla$ and the future modality $\Box$. -/
theorem nabla_le_iff_le_box (N : NablaAlgebra A) {c b : A} :
    N.nabla c ≤ b ↔ c ≤ N.box b := by
  simpa only [inf_top_eq, box_apply] using N.nabla_inf_le_iff ⊤ b c

/-- In any $\nabla$-algebra, $\nabla$ is left adjoint to $\Box$ (`GaloisConnection N.nabla N.box`).
-/
theorem galoisConnection_nabla_box (N : NablaAlgebra A) : GaloisConnection N.nabla N.box :=
  fun _ _ ↦ N.nabla_le_iff_le_box

/-- Two $\nabla$-algebras with the same implication $\to$ coincide, because $\nabla$ is uniquely
determined as the left adjoint of $\Box a = \top \to a$. -/
theorem ext_imp {N₁ N₂ : NablaAlgebra A} (h : ∀ a b, N₁.imp a b = N₂.imp a b) : N₁ = N₂ := by
  ext a b
  · exact eq_of_forall_ge_iff fun c ↦ by
      rw [N₁.nabla_le_iff_le_box, N₂.nabla_le_iff_le_box, box_apply, box_apply, h]
  · exact h a b

/-- In any $\nabla$-algebra, $\nabla$ is monotone. -/
theorem nabla_mono (N : NablaAlgebra A) : Monotone N.nabla :=
  N.galoisConnection_nabla_box.monotone_l

/-- In any $\nabla$-algebra, $\nabla$ preserves the bottom element $\bot$. -/
@[simp, grind =]
theorem nabla_bot (N : NablaAlgebra A) : N.nabla ⊥ = ⊥ :=
  N.galoisConnection_nabla_box.l_bot

/-- In any $\nabla$-algebra, $\nabla$ preserves binary joins. -/
@[simp, grind =]
theorem nabla_sup (N : NablaAlgebra A) (a b : A) : N.nabla (a ⊔ b) = N.nabla a ⊔ N.nabla b :=
  N.galoisConnection_nabla_box.l_sup

/-- In any $\nabla$-algebra, $\nabla$ preserves finite indexed joins `Finset.sup`. -/
theorem nabla_finset_sup {ι : Type*} (N : NablaAlgebra A) (s : Finset ι) (g : ι → A) :
    N.nabla (s.sup g) = s.sup (fun i ↦ N.nabla (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [ih]

/-- In any $\nabla$-algebra, $\nabla$ preserves finite multiset joins `Multiset.sup`. -/
theorem nabla_multiset_sup (N : NablaAlgebra A) (s : Multiset A) :
    N.nabla s.sup = (s.map N.nabla).sup := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Counit of the dynamic implication adjunction: $\nabla(a \to b) \sqcap a \le b$. -/
theorem nabla_imp_inf_le (N : NablaAlgebra A) (a b : A) : N.nabla (N.imp a b) ⊓ a ≤ b :=
  (N.nabla_inf_le_iff a b (N.imp a b)).mpr le_rfl

/-- Symmetric form of the counit: $a \sqcap \nabla(a \to b) \le b$. -/
theorem inf_nabla_imp_le (N : NablaAlgebra A) (a b : A) : a ⊓ N.nabla (N.imp a b) ≤ b :=
  inf_comm a _ ▸ N.nabla_imp_inf_le a b

/-- Counit of the $\nabla \dashv \Box$ Galois connection: $\nabla(\Box a) \le a$. -/
theorem nabla_box_le (N : NablaAlgebra A) (a : A) : N.nabla (N.box a) ≤ a :=
  N.galoisConnection_nabla_box.l_u_le a

/-- Unit of the $\nabla \dashv \Box$ Galois connection: $a \le \Box(\nabla a)$. -/
theorem le_box_nabla (N : NablaAlgebra A) (a : A) : a ≤ N.box (N.nabla a) :=
  N.galoisConnection_nabla_box.le_u_l a

/-- In any $\nabla$-algebra, $\Box$ is monotone. -/
theorem box_mono (N : NablaAlgebra A) : Monotone N.box :=
  N.galoisConnection_nabla_box.monotone_u

/-- In any $\nabla$-algebra, $\Box$ preserves the top element $\top$. -/
@[simp, grind =]
theorem box_top (N : NablaAlgebra A) : N.box ⊤ = ⊤ :=
  N.galoisConnection_nabla_box.u_top

/-- In any $\nabla$-algebra, $\Box$ preserves binary meets. -/
@[simp, grind =]
theorem box_inf (N : NablaAlgebra A) (a b : A) : N.box (a ⊓ b) = N.box a ⊓ N.box b :=
  N.galoisConnection_nabla_box.u_inf

/-- Reflexivity $a \to a = \top$ in any $\nabla$-algebra. -/
@[simp, grind =]
theorem imp_self (N : NablaAlgebra A) (a : A) : N.imp a a = ⊤ :=
  top_le_iff.mp ((N.nabla_inf_le_iff a a ⊤).mp inf_le_right)

/-- Implication into $\top$ equals $\top$ in any $\nabla$-algebra. -/
@[simp, grind =]
theorem imp_top (N : NablaAlgebra A) (a : A) : N.imp a ⊤ = ⊤ :=
  top_le_iff.mp ((N.nabla_inf_le_iff a ⊤ ⊤).mp le_top)

/-- Dynamic implication preserves binary meets in its right argument. -/
theorem imp_inf_right (N : NablaAlgebra A) (a b c : A) :
    N.imp a (b ⊓ c) = N.imp a b ⊓ N.imp a c :=
  eq_of_forall_le_iff fun d ↦ by
    rw [le_inf_iff, ← N.nabla_inf_le_iff, ← N.nabla_inf_le_iff, ← N.nabla_inf_le_iff, le_inf_iff]

/-- Dynamic implication converts binary joins in its left argument into binary meets when the
underlying lattice is distributive. -/
theorem sup_imp_left {D : Type u} [DistribLattice D] [BoundedOrder D] (N : NablaAlgebra D)
    (a b c : D) : N.imp (a ⊔ b) c = N.imp a c ⊓ N.imp b c :=
  eq_of_forall_le_iff fun d ↦ by
    rw [le_inf_iff, ← N.nabla_inf_le_iff, ← N.nabla_inf_le_iff, ← N.nabla_inf_le_iff,
      inf_sup_left, sup_le_iff]

/-- In every $\nabla$-algebra, the operation $\to$ is an abstract implication. -/
theorem isAbstractImplication_imp (N : NablaAlgebra A) : IsAbstractImplication N.imp := by
  refine ⟨fun a₁ a₂ b₁ b₂ ha hb ↦ ?_, N.imp_self, fun a b c ↦ ?_⟩
  · rw [← N.nabla_inf_le_iff]
    exact ((inf_le_inf_left _ ha).trans (N.nabla_imp_inf_le a₂ b₁)).trans hb
  · rw [← N.nabla_inf_le_iff]
    have h₁ : N.nabla (N.imp a b ⊓ N.imp b c) ⊓ a ≤ b :=
      (inf_le_inf_right a (N.nabla_mono inf_le_left)).trans (N.nabla_imp_inf_le a b)
    have h₂ : N.nabla (N.imp a b ⊓ N.imp b c) ⊓ a ≤ N.nabla (N.imp b c) :=
      inf_le_left.trans (N.nabla_mono inf_le_right)
    exact (le_inf h₂ h₁).trans (N.nabla_imp_inf_le b c)

/-- Iterated $\nabla^n$ is monotone for every $n \in \mathbb{N}$. -/
theorem nabla_iterate_mono (N : NablaAlgebra A) (n : ℕ) : Monotone (N.nabla^[n]) :=
  N.nabla_mono.iterate n

/-- Iterated $\nabla^n$ preserves $\bot$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem nabla_iterate_bot (N : NablaAlgebra A) (n : ℕ) : (N.nabla^[n]) ⊥ = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, N.nabla_bot]

/-- Iterated $\nabla^n$ preserves binary joins for every $n \in \mathbb{N}$. -/
theorem nabla_iterate_sup (N : NablaAlgebra A) (n : ℕ) (a b : A) :
    (N.nabla^[n]) (a ⊔ b) = (N.nabla^[n]) a ⊔ (N.nabla^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, N.nabla_sup]

/-! #### Normal $\nabla$-Algebras -/

/-- A $\nabla$-algebra is normal if $\nabla$ preserves all finite meets, equivalently both the
empty meet $\top$ and binary meets $a \sqcap b$. -/
def IsNormal (N : NablaAlgebra A) : Prop :=
  N.nabla ⊤ = ⊤ ∧ ∀ a b : A, N.nabla (a ⊓ b) = N.nabla a ⊓ N.nabla b

/-- Definitional unfolding of `NablaAlgebra.IsNormal`. -/
theorem isNormal_def (N : NablaAlgebra A) :
    N.IsNormal = (N.nabla ⊤ = ⊤ ∧ ∀ a b : A, N.nabla (a ⊓ b) = N.nabla a ⊓ N.nabla b) :=
  rfl

@[simp, grind =]
theorem isNormal_iff {N : NablaAlgebra A} :
    N.IsNormal ↔ N.nabla ⊤ = ⊤ ∧ ∀ a b : A, N.nabla (a ⊓ b) = N.nabla a ⊓ N.nabla b :=
  Iff.rfl

namespace IsNormal

variable {N : NablaAlgebra A}

/-- In a normal $\nabla$-algebra, $\nabla \top = \top$. -/
theorem nabla_top (hN : N.IsNormal) : N.nabla ⊤ = ⊤ :=
  hN.1

/-- In a normal $\nabla$-algebra, $\nabla$ distributes over binary meets. -/
theorem nabla_inf (hN : N.IsNormal) (a b : A) : N.nabla (a ⊓ b) = N.nabla a ⊓ N.nabla b :=
  hN.2 a b

/-- Bundled `BoundedLatticeHom` view of $\nabla$ on a normal $\nabla$-algebra. -/
def toBoundedLatticeHom (hN : N.IsNormal) : BoundedLatticeHom A A where
  toFun := N.nabla
  map_sup' := by exact N.nabla_sup
  map_inf' := by exact hN.nabla_inf
  map_top' := by exact hN.nabla_top
  map_bot' := by exact N.nabla_bot

@[simp, grind =]
theorem coe_toBoundedLatticeHom (hN : N.IsNormal) : ⇑hN.toBoundedLatticeHom = N.nabla :=
  rfl

/-- In a normal $\nabla$-algebra, $\nabla$ preserves `Finset.inf`. -/
theorem nabla_finset_inf {ι : Type*} (hN : N.IsNormal) (s : Finset ι) (g : ι → A) :
    N.nabla (s.inf g) = s.inf (fun i ↦ N.nabla (g i)) :=
  map_finset_inf hN.toBoundedLatticeHom s g

/-- In a normal $\nabla$-algebra, $\nabla$ preserves finite list meets `List.foldr (· ⊓ ·) ⊤`. -/
theorem nabla_foldr_inf (hN : N.IsNormal) (l : List A) :
    N.nabla (l.foldr (· ⊓ ·) ⊤) = (l.map N.nabla).foldr (· ⊓ ·) ⊤ := by
  induction l with
  | nil => exact hN.nabla_top
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, hN.nabla_inf, ih]

/-- In a normal $\nabla$-algebra, $\nabla$ preserves finite multiset meets `Multiset.inf`. -/
theorem nabla_multiset_inf (hN : N.IsNormal) (s : Multiset A) :
    N.nabla s.inf = (s.map N.nabla).inf := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.inf_zero, Multiset.map_zero, hN.nabla_top]
  | cons a s ih => simp only [Multiset.inf_cons, Multiset.map_cons, hN.nabla_inf, ih]

/-- In a normal $\nabla$-algebra, iterated $\nabla^n$ preserves $\top$ for every $n \in \mathbb{N}$.
-/
theorem nabla_iterate_top (hN : N.IsNormal) (n : ℕ) : (N.nabla^[n]) ⊤ = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hN.nabla_top]

/-- In a normal $\nabla$-algebra, iterated $\nabla^n$ preserves binary meets for every
$n \in \mathbb{N}$. -/
theorem nabla_iterate_inf (hN : N.IsNormal) (n : ℕ) (a b : A) :
    (N.nabla^[n]) (a ⊓ b) = (N.nabla^[n]) a ⊓ (N.nabla^[n]) b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, hN.nabla_inf]

/-- In a normal $\nabla$-algebra, iterated $\nabla^n$ preserves finite multiset meets for every
$n \in \mathbb{N}$. -/
theorem nabla_iterate_multiset_inf (hN : N.IsNormal) (n : ℕ) (s : Multiset A) :
    (N.nabla^[n]) s.inf = (s.map (N.nabla^[n])).inf := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.inf_zero, Multiset.map_zero, hN.nabla_iterate_top]
  | cons a s ih => simp only [Multiset.inf_cons, Multiset.map_cons, hN.nabla_iterate_inf, ih]

end IsNormal

end BoundedLattice

/-! ### Heyting $\nabla$-Algebras -/

section Heyting

variable {A : Type u} [HeytingAlgebra A]

/-- In any Heyting $\nabla$-algebra, the dynamic implication reduces to the future modality $\Box$
applied to the Heyting implication: $a \to b = \Box(a \Rightarrow b)$. -/
theorem imp_eq_box_himp (N : NablaAlgebra A) (a b : A) : N.imp a b = N.box (a ⇨ b) :=
  eq_of_forall_le_iff fun c ↦ by
    rw [← N.nabla_inf_le_iff, ← le_himp_iff, N.nabla_le_iff_le_box]

/-- Construct a Heyting $\nabla$-algebra from a Galois connection $\nabla \dashv \Box$ on a
Heyting algebra $A$ by setting $a \to b := \Box(a \Rightarrow b)$. -/
def ofHeytingGalois (nabla box : A → A) (hgc : GaloisConnection nabla box) : NablaAlgebra A where
  nabla := nabla
  imp a b := box (a ⇨ b)
  nabla_inf_le_iff a b c := by rw [← le_himp_iff, hgc]

@[simp, grind =]
theorem ofHeytingGalois_nabla (nabla box : A → A) (hgc : GaloisConnection nabla box) :
    (ofHeytingGalois nabla box hgc).nabla = nabla :=
  rfl

@[simp, grind =]
theorem ofHeytingGalois_imp (nabla box : A → A) (hgc : GaloisConnection nabla box) (a b : A) :
    (ofHeytingGalois nabla box hgc).imp a b = box (a ⇨ b) :=
  rfl

@[simp, grind =]
theorem ofHeytingGalois_box (nabla box : A → A) (hgc : GaloisConnection nabla box) (a : A) :
    (ofHeytingGalois nabla box hgc).box a = box a := by
  rw [box_apply, ofHeytingGalois_imp, top_himp]

/-- Reconstructing a Heyting $\nabla$-algebra from its induced adjunction $\nabla \dashv \Box$
yields the original $\nabla$-algebra. -/
@[simp]
theorem ofHeytingGalois_self (N : NablaAlgebra A) :
    ofHeytingGalois N.nabla N.box N.galoisConnection_nabla_box = N :=
  ext_nabla fun _ ↦ rfl

variable (A) in
/-- Bidirectional equivalence between Heyting $\nabla$-algebras on $A$ and Galois connections
$\nabla \dashv \Box$ on $A$. -/
def heytingEquivGalois :
    NablaAlgebra A ≃ { p : (A → A) × (A → A) // GaloisConnection p.1 p.2 } where
  toFun N := ⟨(N.nabla, N.box), N.galoisConnection_nabla_box⟩
  invFun p := ofHeytingGalois p.1.1 p.1.2 p.2
  left_inv N := by exact ofHeytingGalois_self N
  right_inv p := by
    rcases p with ⟨⟨nabla, box⟩, hgc⟩
    exact Subtype.ext (Prod.ext rfl (funext (ofHeytingGalois_box nabla box hgc)))

end Heyting

/-! ### Canonical Instantiations and Dynamic Topological Systems -/

section Examples

/-- Every bounded lattice $A$ carries a trivial $\nabla$-algebra structure with $\nabla a = \bot$
and $a \to b = \top$. -/
def trivial (A : Type u) [Lattice A] [BoundedOrder A] : NablaAlgebra A where
  nabla _ := ⊥
  imp _ _ := ⊤
  nabla_inf_le_iff _ _ _ := by simp

@[simp, grind =]
theorem trivial_nabla {A : Type u} [Lattice A] [BoundedOrder A] (a : A) :
    (trivial A).nabla a = ⊥ :=
  rfl

@[simp, grind =]
theorem trivial_imp {A : Type u} [Lattice A] [BoundedOrder A] (a b : A) :
    (trivial A).imp a b = ⊤ :=
  rfl

@[simp, grind =]
theorem trivial_box {A : Type u} [Lattice A] [BoundedOrder A] (a : A) :
    (trivial A).box a = ⊤ :=
  rfl

/-- On any nontrivial bounded lattice, the trivial $\nabla$-algebra ($\nabla a = \bot$) is not
normal, witnessing that normality is a genuine condition on $\nabla$-algebras. -/
theorem not_isNormal_trivial {A : Type u} [Lattice A] [BoundedOrder A] [Nontrivial A] :
    ¬ (trivial A).IsNormal := by
  intro h
  exact bot_ne_top h.nabla_top

/-- Every Heyting algebra $A$ carries a canonical normal $\nabla$-algebra structure with
$\nabla a = a$ and $a \to b = a \Rightarrow b$. -/
def ofHeytingAlgebra (A : Type u) [HeytingAlgebra A] : NablaAlgebra A where
  nabla a := a
  imp a b := a ⇨ b
  nabla_inf_le_iff _ _ _ := by exact le_himp_iff.symm

@[simp, grind =]
theorem ofHeytingAlgebra_nabla {A : Type u} [HeytingAlgebra A] (a : A) :
    (ofHeytingAlgebra A).nabla a = a :=
  rfl

@[simp, grind =]
theorem ofHeytingAlgebra_imp {A : Type u} [HeytingAlgebra A] (a b : A) :
    (ofHeytingAlgebra A).imp a b = a ⇨ b :=
  rfl

@[simp, grind =]
theorem ofHeytingAlgebra_box {A : Type u} [HeytingAlgebra A] (a : A) :
    (ofHeytingAlgebra A).box a = a :=
  top_himp

/-- The canonical $\nabla$-algebra on any Heyting algebra is normal. -/
theorem isNormal_ofHeytingAlgebra (A : Type u) [HeytingAlgebra A] :
    (ofHeytingAlgebra A).IsNormal :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Consequently, Heyting implication on any Heyting algebra is an abstract implication. -/
theorem isAbstractImplication_himp (A : Type u) [HeytingAlgebra A] :
    IsAbstractImplication ((· ⇨ ·) : A → A → A) :=
  (ofHeytingAlgebra A).isAbstractImplication_imp

/-- Right adjoint $f_* : L \to L$ to a frame endomorphism $f^* : L \to L$, given by
$f_*(b) = \bigsqcup \{c \in L \mid f^*(c) \le b\}$. -/
def framePushforward {L : Type u} [Order.Frame L] (fStar : FrameHom L L) (b : L) : L :=
  sSup {c : L | fStar c ≤ b}

/-- Every frame endomorphism $f^* : L \to L$ is left adjoint to `framePushforward fStar`. -/
theorem galoisConnection_frameHom {L : Type u} [Order.Frame L] (fStar : FrameHom L L) :
    GaloisConnection fStar (framePushforward fStar) := by
  intro c b
  refine ⟨fun h ↦ le_sSup h, fun h ↦ ?_⟩
  calc
    fStar c ≤ fStar (sSup {x : L | fStar x ≤ b}) := OrderHomClass.mono fStar h
    _ = sSup (fStar '' {x : L | fStar x ≤ b}) := map_sSup fStar _
    _ ≤ b := sSup_le <| by rintro _ ⟨x, hx, rfl⟩; exact hx

/-- Dynamic locale $\nabla$-algebra induced by a localic map (frame endomorphism) $f^* : L \to L$,
with $\nabla = f^*$, $\Box b = \bigsqcup \{c \in L \mid f^*(c) \le b\}$, and
$a \to b = \Box(a \Rightarrow b)$. -/
def ofFrameHom {L : Type u} [Order.Frame L] (fStar : FrameHom L L) : NablaAlgebra L :=
  ofHeytingGalois fStar (framePushforward fStar) (galoisConnection_frameHom fStar)

@[simp, grind =]
theorem ofFrameHom_nabla {L : Type u} [Order.Frame L] (fStar : FrameHom L L) (a : L) :
    (ofFrameHom fStar).nabla a = fStar a :=
  rfl

@[simp, grind =]
theorem ofFrameHom_box {L : Type u} [Order.Frame L] (fStar : FrameHom L L) (b : L) :
    (ofFrameHom fStar).box b = sSup {c : L | fStar c ≤ b} :=
  ofHeytingGalois_box _ _ _ b

@[simp, grind =]
theorem ofFrameHom_imp {L : Type u} [Order.Frame L] (fStar : FrameHom L L) (a b : L) :
    (ofFrameHom fStar).imp a b = sSup {c : L | fStar c ≤ a ⇨ b} :=
  rfl

/-- Every dynamic locale `(L, fStar)` induces a normal Heyting $\nabla$-algebra. -/
theorem isNormal_ofFrameHom {L : Type u} [Order.Frame L] (fStar : FrameHom L L) :
    (ofFrameHom fStar).IsNormal :=
  ⟨map_top fStar, map_inf fStar⟩

/-- Dynamic topological system $\nabla$-algebra on the frame `TopologicalSpace.Opens X` of open
subsets of a topological space $X$ equipped with a continuous map $f : X \to X$, where
$\nabla U = f^{-1}(U)$. -/
def ofContinuousMap {X : Type u} [TopologicalSpace X] (f : X → X) (hf : Continuous f) :
    NablaAlgebra (TopologicalSpace.Opens X) :=
  ofFrameHom (TopologicalSpace.Opens.comap ⟨f, hf⟩)

@[simp, grind =]
theorem ofContinuousMap_nabla {X : Type u} [TopologicalSpace X] (f : X → X) (hf : Continuous f)
    (U : TopologicalSpace.Opens X) :
    (ofContinuousMap f hf).nabla U = TopologicalSpace.Opens.comap ⟨f, hf⟩ U :=
  rfl

@[simp, grind =]
theorem coe_ofContinuousMap_nabla {X : Type u} [TopologicalSpace X] (f : X → X)
    (hf : Continuous f) (U : TopologicalSpace.Opens X) :
    ((ofContinuousMap f hf).nabla U : Set X) = f ⁻¹' U :=
  rfl

/-- Every dynamic topological system $(X, f)$ induces a normal Heyting $\nabla$-algebra on
`TopologicalSpace.Opens X`. -/
theorem isNormal_ofContinuousMap {X : Type u} [TopologicalSpace X] (f : X → X)
    (hf : Continuous f) : (ofContinuousMap f hf).IsNormal :=
  isNormal_ofFrameHom (TopologicalSpace.Opens.comap ⟨f, hf⟩)

/-! #### Non-Degenerate Dynamical Benchmark Witness -/

/-- Concrete normal Heyting $\nabla$-algebra induced by the continuous involution `Bool.not` on
`Bool` with its discrete topology. -/
def boolNotNablaAlgebra : NablaAlgebra (TopologicalSpace.Opens Bool) :=
  ofContinuousMap Bool.not continuous_of_discreteTopology

/-- The open singleton $\{ \mathrm{true} \}$ in `Bool`. -/
def trueOpen : TopologicalSpace.Opens Bool where
  carrier := {true}
  is_open' := by exact isOpen_discrete _

/-- The open singleton $\{ \mathrm{false} \}$ in `Bool`. -/
def falseOpen : TopologicalSpace.Opens Bool where
  carrier := {false}
  is_open' := by exact isOpen_discrete _

/-- Under `Bool.not`, the preimage $\nabla\{\mathrm{true}\}$ is $\{\mathrm{false}\}$. -/
@[simp]
theorem boolNotNablaAlgebra_nabla_trueOpen :
    boolNotNablaAlgebra.nabla trueOpen = falseOpen := by
  ext b
  cases b <;> simp [boolNotNablaAlgebra, trueOpen, falseOpen]

/-- Non-degeneracy of the dynamical benchmark `boolNotNablaAlgebra`: it is a normal Heyting
$\nabla$-algebra arising from a genuine continuous dynamical system whose $\nabla$ operator is
neither the identity nor constant $\bot$, and satisfies both $U \not\le \nabla U$ and
$\nabla U \not\le U$ on $U = \{\mathrm{true}\}$. -/
theorem boolNotNablaAlgebra_nontrivial_dynamics :
    boolNotNablaAlgebra.IsNormal ∧
      boolNotNablaAlgebra.nabla ⊤ = ⊤ ∧
      (⊤ : TopologicalSpace.Opens Bool) ≠ ⊥ ∧
      boolNotNablaAlgebra.nabla ≠ id ∧
      boolNotNablaAlgebra.nabla ≠ Function.const _ ⊥ ∧
      (∃ U, boolNotNablaAlgebra.nabla U ≠ U) ∧
      (∃ U, ¬ U ≤ boolNotNablaAlgebra.nabla U) ∧
      ∃ U, ¬ boolNotNablaAlgebra.nabla U ≤ U := by
  have htop_ne_bot : (⊤ : TopologicalSpace.Opens Bool) ≠ ⊥ := by
    intro h
    have hmem : true ∈ (⊤ : TopologicalSpace.Opens Bool) := _root_.trivial
    rw [h] at hmem
    exact hmem
  have htrue_ne : boolNotNablaAlgebra.nabla trueOpen ≠ trueOpen := by
    intro h
    have hmem : true ∈ trueOpen := rfl
    rw [← h, boolNotNablaAlgebra_nabla_trueOpen] at hmem
    exact Bool.noConfusion hmem
  refine ⟨isNormal_ofContinuousMap _ _, (isNormal_ofContinuousMap _ _).nabla_top, htop_ne_bot,
    fun h ↦ htrue_ne (congrFun h trueOpen),
    fun h ↦ htop_ne_bot ((isNormal_ofContinuousMap _ _).nabla_top.symm.trans (congrFun h ⊤)),
    ⟨trueOpen, htrue_ne⟩, ⟨trueOpen, ?_⟩, ⟨trueOpen, ?_⟩⟩
  · intro h
    have hmem : true ∈ boolNotNablaAlgebra.nabla trueOpen := h (rfl : true ∈ trueOpen)
    rw [boolNotNablaAlgebra_nabla_trueOpen] at hmem
    exact Bool.noConfusion hmem
  · intro h
    have hmem : false ∈ boolNotNablaAlgebra.nabla trueOpen := by
      rw [boolNotNablaAlgebra_nabla_trueOpen]
      rfl
    exact Bool.noConfusion (h hmem)

end Examples

end NablaAlgebra

end Papers.arxiv_2502_09456
