module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Chtioui, M. Elhamdadi, S. Mabrouk, and
   A. Makhlouf, "Rota-Baxter type operators on trusses and derived structures", arXiv:2504.19293,
   https://arxiv.org/abs/2504.19293. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Truss.Heap
public import PaperLib.Algebra.NonAssociative.Truss.Absorber
public import Papers.arxiv_2504_19293.RotaBaxter

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# NS-Rings and NS-Trusses (Section 4.1)

Formalization of Section 4.1 of Chtioui, Elhamdadi, Mabrouk, and Makhlouf (`arXiv:2504.19293`):
NS-rings, their subadjacent non-unital rings and dendriform-ring specializations when the middle
product vanishes, general 4-term NS-trusses and split 5-axiom NS-trusses, subadjacent trusses of
NS-trusses, and the ring--truss correspondence between NS-rings and absorptive NS-trusses.

## Main declarations

- **NS-rings**: `IsNSRingOps`, `NSRing`, `NSRing.isNSRingOps`, `NSRing.subadjacentNonUnitalRing`,
  `NSRing.toDendriformRing_of_ns_zero`.
- **General 4-term NS-trusses**: `IsNSTrussOps`, `NSTruss`, `NSTruss.isNSTrussOps`,
  `NSTruss.subadjacentMul`, `NSTruss.isTrussMul_subadjacent`, `NSTruss.subadjacentTruss`.
- **Split 5-axiom NS-trusses**: `IsSplitNSTrussOps`, `SplitNSTruss`,
  `SplitNSTruss.isSplitNSTrussOps`, `SplitNSTruss.toNSTruss`, `SplitNSTruss.subadjacentTruss`.
- **NS-ring / NS-truss correspondence**: `NSRing.toNSTruss`, `NSTruss.toNSRing`.
- **Non-degenerate witnesses**: `exists_nontrivial_nsRing_and_nsTruss`,
  `exists_nontrivial_nsRing_ns_zero_dendriform`.

## Source correspondence

`main.tex` (Section 4.1, lines 985--1046):
- Definition of NS-ring & Remark `\label{NSRingToRing}` (lines 991--1004): `IsNSRingOps`,
  `NSRing`, `NSRing.subadjacentNonUnitalRing`, `NSRing.toDendriformRing_of_ns_zero`.
- Definition of NS-truss `\label{NS1}`--`\label{NS5}` (lines 1007--1017): `IsSplitNSTrussOps`,
  `SplitNSTruss`, `IsNSTrussOps`, `NSTruss`.
- Theorem `\label{NSTrusToNSRing}` (lines 1022--1046): `NSTruss.subadjacentTruss`,
  `SplitNSTruss.subadjacentTruss`.

## Formalization Notes

- **Typographical slips in Definition 4.1 (`main.tex` line 1000)**:
  line 1000 writes `x \bullet y = x \succ y + x \prec z + x \ns y` (with `z` for `y`), and writes
  "such a dendriform ring by `(A, \prec, \ns, \prec)`".
- **Split vs. 4-term middle axiom in Definition 4.3 (`main.tex` lines 1007--1017)**:
  Definition 4.3 splits the single 4-term NS-ring middle identity into two separate equations
  `(x \ns y) \prec z = x \succ (y \ns z)` and
  `[x \succ y, x \ns y, x \prec y] \ns z = x \ns [y \succ z, y \ns z, y \prec z]`,
  and leaves bi-distributivity of `\succ`, `\ns`, `\prec` implicit (needed in line 1035). Both
  the general 4-term `NSTruss` (matching Definition 4.1 and Nijenhuis operators in Section 4.3)
  and the stronger `SplitNSTruss` (matching Definition 4.3 and Reynolds operators in Section 4.2)
  are formalized, with canonical embedding `SplitNSTruss.toNSTruss`.
-/

@[expose] public section

open PaperLib
open scoped AbelianHeap

namespace Papers.arxiv_2504_19293

section NSRings

/-- Three biadditive operations `succ` (`≻`), `prec` (`≺`), and `ns` (`⊻`) on an abelian group
`A` form **NS-ring operations** (`IsNSRingOps succ prec ns`) if, setting
`x • y = x ≻ y + x ≺ y + x ⊻ y`, they satisfy the four NS-ring identities. -/
def IsNSRingOps {A : Type*} [AddCommGroup A] (succ prec ns : A → A → A) : Prop :=
  (∀ x y z : A, succ (x + y) z = succ x z + succ y z) ∧
  (∀ x y z : A, succ x (y + z) = succ x y + succ x z) ∧
  (∀ x y z : A, prec (x + y) z = prec x z + prec y z) ∧
  (∀ x y z : A, prec x (y + z) = prec x y + prec x z) ∧
  (∀ x y z : A, ns (x + y) z = ns x z + ns y z) ∧
  (∀ x y z : A, ns x (y + z) = ns x y + ns x z) ∧
  (∀ x y z : A, prec (prec x y) z = prec x (succ y z + prec y z + ns y z)) ∧
  (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
  (∀ x y z : A, succ (succ x y + prec x y + ns x y) z = succ x (succ y z)) ∧
  (∀ x y z : A, prec (ns x y) z + ns (succ x y + prec x y + ns x y) z =
    succ x (ns y z) + ns x (succ y z + prec y z + ns y z))

/-- An **NS-ring** (`NSRing A`) on an abelian group `A`. -/
@[ext] structure NSRing (A : Type*) [AddCommGroup A] where
  /-- Right product `x ≻ y`. -/ succ : A → A → A
  /-- Left product `x ≺ y`. -/ prec : A → A → A
  /-- Middle NS product `x ⊻ y`. -/ ns : A → A → A
  add_succ : ∀ x y z : A, succ (x + y) z = succ x z + succ y z
  succ_add : ∀ x y z : A, succ x (y + z) = succ x y + succ x z
  add_prec : ∀ x y z : A, prec (x + y) z = prec x z + prec y z
  prec_add : ∀ x y z : A, prec x (y + z) = prec x y + prec x z
  add_ns : ∀ x y z : A, ns (x + y) z = ns x z + ns y z
  ns_add : ∀ x y z : A, ns x (y + z) = ns x y + ns x z
  prec_prec_total : ∀ x y z : A, prec (prec x y) z = prec x (succ y z + prec y z + ns y z)
  prec_succ_eq : ∀ x y z : A, prec (succ x y) z = succ x (prec y z)
  succ_total_succ : ∀ x y z : A, succ (succ x y + prec x y + ns x y) z = succ x (succ y z)
  ns_middle : ∀ x y z : A,
    prec (ns x y) z + ns (succ x y + prec x y + ns x y) z =
      succ x (ns y z) + ns x (succ y z + prec y z + ns y z)

namespace NSRing
variable {A : Type*} [AddCommGroup A]

private theorem add_idem_zero {M : Type*} [AddCommGroup M] {x : M} (h : x + x = x) : x = 0 :=
  calc x = x + x - x := (add_sub_cancel_right x x).symm
    _ = x - x := by rw [h]
    _ = 0 := sub_self x

@[simp, grind =] theorem zero_succ (N : NSRing A) (x : A) : N.succ 0 x = 0 :=
  add_idem_zero (by rw [← N.add_succ, zero_add])
@[simp, grind =] theorem succ_zero (N : NSRing A) (x : A) : N.succ x 0 = 0 :=
  add_idem_zero (by rw [← N.succ_add, zero_add])
@[simp, grind =] theorem zero_prec (N : NSRing A) (x : A) : N.prec 0 x = 0 :=
  add_idem_zero (by rw [← N.add_prec, zero_add])
@[simp, grind =] theorem prec_zero (N : NSRing A) (x : A) : N.prec x 0 = 0 :=
  add_idem_zero (by rw [← N.prec_add, zero_add])
@[simp, grind =] theorem zero_ns (N : NSRing A) (x : A) : N.ns 0 x = 0 :=
  add_idem_zero (by rw [← N.add_ns, zero_add])
@[simp, grind =] theorem ns_zero (N : NSRing A) (x : A) : N.ns x 0 = 0 :=
  add_idem_zero (by rw [← N.ns_add, zero_add])

/-- Subadjacent non-unital ring `(A, +, x ≻ y + x ≺ y + x ⊻ y)` of an NS-ring. -/
@[instance_reducible] def subadjacentNonUnitalRing (N : NSRing A) : NonUnitalRing A where
  mul x y := N.succ x y + N.prec x y + N.ns x y
  left_distrib a b c := by
    change N.succ a (b + c) + N.prec a (b + c) + N.ns a (b + c) =
      (N.succ a b + N.prec a b + N.ns a b) + (N.succ a c + N.prec a c + N.ns a c)
    rw [N.succ_add, N.prec_add, N.ns_add]; abel
  right_distrib a b c := by
    change N.succ (a + b) c + N.prec (a + b) c + N.ns (a + b) c =
      (N.succ a c + N.prec a c + N.ns a c) + (N.succ b c + N.prec b c + N.ns b c)
    rw [N.add_succ, N.add_prec, N.add_ns]; abel
  zero_mul a := by change N.succ 0 a + N.prec 0 a + N.ns 0 a = 0; simp
  mul_zero a := by change N.succ a 0 + N.prec a 0 + N.ns a 0 = 0; simp
  mul_assoc a b c := by
    change N.succ (N.succ a b + N.prec a b + N.ns a b) c +
        N.prec (N.succ a b + N.prec a b + N.ns a b) c +
        N.ns (N.succ a b + N.prec a b + N.ns a b) c =
      N.succ a (N.succ b c + N.prec b c + N.ns b c) +
        N.prec a (N.succ b c + N.prec b c + N.ns b c) +
        N.ns a (N.succ b c + N.prec b c + N.ns b c)
    rw [N.succ_total_succ, N.add_prec, N.add_prec, N.prec_succ_eq, N.prec_prec_total,
      N.succ_add, N.succ_add]
    have hm := N.ns_middle a b c
    calc N.succ a (N.succ b c) +
            ((N.succ a (N.prec b c) + N.prec a (N.succ b c + N.prec b c + N.ns b c)) +
              N.prec (N.ns a b) c) +
            N.ns (N.succ a b + N.prec a b + N.ns a b) c
        = N.succ a (N.succ b c) + N.succ a (N.prec b c) +
            N.prec a (N.succ b c + N.prec b c + N.ns b c) +
            (N.prec (N.ns a b) c + N.ns (N.succ a b + N.prec a b + N.ns a b) c) := by abel
      _ = N.succ a (N.succ b c) + N.succ a (N.prec b c) +
            N.prec a (N.succ b c + N.prec b c + N.ns b c) +
            (N.succ a (N.ns b c) + N.ns a (N.succ b c + N.prec b c + N.ns b c)) := by rw [hm]
      _ = N.succ a (N.succ b c) + N.succ a (N.prec b c) + N.succ a (N.ns b c) +
            N.prec a (N.succ b c + N.prec b c + N.ns b c) +
            N.ns a (N.succ b c + N.prec b c + N.ns b c) := by abel

/-- Every `NSRing` satisfies `IsNSRingOps`. -/
theorem isNSRingOps (N : NSRing A) : IsNSRingOps N.succ N.prec N.ns :=
  ⟨N.add_succ, N.succ_add, N.add_prec, N.prec_add, N.add_ns, N.ns_add,
    N.prec_prec_total, N.prec_succ_eq, N.succ_total_succ, N.ns_middle⟩

/-- When `ns = 0`, an `NSRing A` restricts to a `_root_.DendriformRing A` extending its given
additive group. -/
@[instance_reducible] def toDendriformRing_of_ns_zero (N : NSRing A)
    (hns : ∀ x y : A, N.ns x y = 0) : _root_.DendriformRing A where
  toAddCommGroup := inferInstance
  prec := N.prec
  succ := N.succ
  add_prec := N.add_prec
  prec_add := N.prec_add
  add_succ := N.add_succ
  succ_add := N.succ_add
  prec_prec x y z := by
    have h := N.prec_prec_total x y z
    simp only [hns, add_zero] at h
    rwa [add_comm (N.succ y z) (N.prec y z)] at h
  succ_prec := N.prec_succ_eq
  add_succ_eq_succ_succ x y z := by
    have h := N.succ_total_succ x y z
    simp only [hns, add_zero] at h
    rwa [add_comm (N.succ x y) (N.prec x y)] at h

end NSRing
end NSRings

section NSTrusses

/-- Three bi-distributive operations `succ` (`≻`), `ns` (`⊻`), and `prec` (`≺`) on an abelian
heap `T` form **(general 4-term) NS-truss operations** (`IsNSTrussOps succ ns prec`) if, setting
`x ⋄ y = ⦃x ≻ y, x ⊻ y, x ≺ y⦄`, they satisfy the four NS-truss identities. -/
def IsNSTrussOps {T : Type*} [AbelianHeap T] (succ ns prec : T → T → T) : Prop :=
  (∀ a b c d : T, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄) ∧
  (∀ a b c d : T, succ a ⦃b, c, d⦄ = ⦃succ a b, succ a c, succ a d⦄) ∧
  (∀ a b c d : T, ns ⦃a, b, c⦄ d = ⦃ns a d, ns b d, ns c d⦄) ∧
  (∀ a b c d : T, ns a ⦃b, c, d⦄ = ⦃ns a b, ns a c, ns a d⦄) ∧
  (∀ a b c d : T, prec ⦃a, b, c⦄ d = ⦃prec a d, prec b d, prec c d⦄) ∧
  (∀ a b c d : T, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄) ∧
  (∀ x y z : T, prec (prec x y) z = prec x ⦃succ y z, ns y z, prec y z⦄) ∧
  (∀ x y z : T, prec (succ x y) z = succ x (prec y z)) ∧
  (∀ x y z : T, succ ⦃succ x y, ns x y, prec x y⦄ z = succ x (succ y z)) ∧
  (∀ x y z : T,
    ⦃prec (ns x y) z, ns x ⦃succ y z, ns y z, prec y z⦄, ns ⦃succ x y, ns x y, prec x y⦄ z⦄ =
      succ x (ns y z))

/-- A **(general 4-term) NS-truss** (`NSTruss T`) on an abelian heap `T`. -/
@[ext] structure NSTruss (T : Type*) [AbelianHeap T] where
  /-- Right product `x ≻ y`. -/ succ : T → T → T
  /-- Middle NS product `x ⊻ y`. -/ ns : T → T → T
  /-- Left product `x ≺ y`. -/ prec : T → T → T
  bracket_succ : ∀ a b c d : T, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄
  succ_bracket : ∀ a b c d : T, succ a ⦃b, c, d⦄ = ⦃succ a b, succ a c, succ a d⦄
  bracket_ns : ∀ a b c d : T, ns ⦃a, b, c⦄ d = ⦃ns a d, ns b d, ns c d⦄
  ns_bracket : ∀ a b c d : T, ns a ⦃b, c, d⦄ = ⦃ns a b, ns a c, ns a d⦄
  bracket_prec : ∀ a b c d : T, prec ⦃a, b, c⦄ d = ⦃prec a d, prec b d, prec c d⦄
  prec_bracket : ∀ a b c d : T, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄
  prec_prec_total : ∀ x y z : T, prec (prec x y) z = prec x ⦃succ y z, ns y z, prec y z⦄
  prec_succ_eq : ∀ x y z : T, prec (succ x y) z = succ x (prec y z)
  succ_total_succ : ∀ x y z : T, succ ⦃succ x y, ns x y, prec x y⦄ z = succ x (succ y z)
  ns_middle : ∀ x y z : T,
    ⦃prec (ns x y) z, ns x ⦃succ y z, ns y z, prec y z⦄, ns ⦃succ x y, ns x y, prec x y⦄ z⦄ =
      succ x (ns y z)

namespace NSTruss
variable {T : Type*} [AbelianHeap T]
attribute [local simp, local grind =] bracket_succ succ_bracket bracket_ns ns_bracket
  bracket_prec prec_bracket

private theorem heap_ns_assoc_exact (a₁ a₂ a₃ b₁ b₂ b₃ c₁ : T)
    (hmid : ⦃b₃, b₂, b₁⦄ = a₂) :
    ⦃a₁, b₁, ⦃a₃, b₃, c₁⦄⦄ = ⦃⦃a₁, a₂, a₃⦄, b₂, c₁⦄ := by
  rw [← hmid]
  have h1 : ⦃a₁, b₁, ⦃a₃, b₃, c₁⦄⦄ = ⦃a₁, ⦃b₁, a₃, b₃⦄, c₁⦄ := by
    rw [AbelianHeap.bracket_middle, AbelianHeap.bracket_assoc]
  have h2 : ⦃⦃a₁, ⦃b₃, b₂, b₁⦄, a₃⦄, b₂, c₁⦄ =
      ⦃a₁, ⦃⦃b₃, b₂, b₁⦄, a₃, b₂⦄, c₁⦄ := by
    rw [← AbelianHeap.bracket_middle, AbelianHeap.bracket_assoc]
  have h3 : ⦃⦃b₃, b₂, b₁⦄, a₃, b₂⦄ = ⦃b₁, a₃, b₃⦄ := by
    calc ⦃⦃b₃, b₂, b₁⦄, a₃, b₂⦄
        = ⦃b₂, a₃, ⦃b₃, b₂, b₁⦄⦄ := AbelianHeap.bracket_comm _ _ _
      _ = ⦃b₂, a₃, ⦃b₁, b₂, b₃⦄⦄ := by rw [AbelianHeap.bracket_comm b₃ b₂ b₁]
      _ = ⦃⦃b₂, a₃, b₁⦄, b₂, b₃⦄ := by rw [← AbelianHeap.bracket_assoc]
      _ = ⦃⦃b₁, a₃, b₂⦄, b₂, b₃⦄ := by rw [AbelianHeap.bracket_comm b₂ a₃ b₁]
      _ = ⦃b₁, a₃, ⦃b₂, b₂, b₃⦄⦄ := AbelianHeap.bracket_assoc _ _ _ _ _
      _ = ⦃b₁, a₃, b₃⦄ := by rw [AbelianHeap.malcev_left]
  rw [h1, h2, h3]

/-- Subadjacent multiplication `x ⋄ y = ⦃x ≻ y, x ⊻ y, x ≺ y⦄` of an NS-truss. -/
def subadjacentMul (N : NSTruss T) (x y : T) : T :=
  ⦃N.succ x y, N.ns x y, N.prec x y⦄
@[simp, grind =] theorem subadjacentMul_apply (N : NSTruss T) (x y : T) :
    N.subadjacentMul x y = ⦃N.succ x y, N.ns x y, N.prec x y⦄ := rfl

/-- The subadjacent multiplication of an NS-truss satisfies `IsTrussMul`. -/
theorem isTrussMul_subadjacent (N : NSTruss T) : IsTrussMul N.subadjacentMul := by
  refine ⟨fun x y z ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · dsimp only [subadjacentMul]
    rw [N.succ_total_succ, N.bracket_prec, N.prec_succ_eq, N.prec_prec_total, N.succ_bracket]
    exact heap_ns_assoc_exact _ _ _ _ _ _ _ (N.ns_middle x y z)
  · dsimp only [subadjacentMul]
    rw [N.succ_bracket, N.ns_bracket, N.prec_bracket]
    exact AbelianHeap.interchange _ _ _ _ _ _ _ _ _
  · dsimp only [subadjacentMul]
    rw [N.bracket_succ, N.bracket_ns, N.bracket_prec]
    exact AbelianHeap.interchange _ _ _ _ _ _ _ _ _

/-- Every `NSTruss` satisfies `IsNSTrussOps`. -/
theorem isNSTrussOps (N : NSTruss T) : IsNSTrussOps N.succ N.ns N.prec :=
  ⟨N.bracket_succ, N.succ_bracket, N.bracket_ns, N.ns_bracket, N.bracket_prec, N.prec_bracket,
    N.prec_prec_total, N.prec_succ_eq, N.succ_total_succ, N.ns_middle⟩

/-- The subadjacent truss `(T, ⦃-,-,-⦄, ⋄)` of an NS-truss `N`. -/
@[instance_reducible] def subadjacentTruss (N : NSTruss T) : Truss T :=
  Truss.ofMul N.subadjacentMul N.isTrussMul_subadjacent

end NSTruss

/-- Three bi-distributive operations `succ` (`≻`), `ns` (`⊻`), and `prec` (`≺`) on an abelian
heap `T` form **split NS-truss operations** (`IsSplitNSTrussOps succ ns prec`, Definition 4.3)
if they satisfy the five split NS-truss identities. -/
def IsSplitNSTrussOps {T : Type*} [AbelianHeap T] (succ ns prec : T → T → T) : Prop :=
  (∀ a b c d : T, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄) ∧
  (∀ a b c d : T, succ a ⦃b, c, d⦄ = ⦃succ a b, succ a c, succ a d⦄) ∧
  (∀ a b c d : T, ns ⦃a, b, c⦄ d = ⦃ns a d, ns b d, ns c d⦄) ∧
  (∀ a b c d : T, ns a ⦃b, c, d⦄ = ⦃ns a b, ns a c, ns a d⦄) ∧
  (∀ a b c d : T, prec ⦃a, b, c⦄ d = ⦃prec a d, prec b d, prec c d⦄) ∧
  (∀ a b c d : T, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄) ∧
  (∀ x y z : T, prec (prec x y) z = prec x ⦃succ y z, ns y z, prec y z⦄) ∧
  (∀ x y z : T, prec (succ x y) z = succ x (prec y z)) ∧
  (∀ x y z : T, succ ⦃succ x y, ns x y, prec x y⦄ z = succ x (succ y z)) ∧
  (∀ x y z : T, prec (ns x y) z = succ x (ns y z)) ∧
  (∀ x y z : T, ns ⦃succ x y, ns x y, prec x y⦄ z = ns x ⦃succ y z, ns y z, prec y z⦄)

/-- A **split NS-truss** (`SplitNSTruss T`) on an abelian heap `T`. -/
@[ext] structure SplitNSTruss (T : Type*) [AbelianHeap T] where
  /-- Right product `x ≻ y`. -/ succ : T → T → T
  /-- Middle NS product `x ⊻ y`. -/ ns : T → T → T
  /-- Left product `x ≺ y`. -/ prec : T → T → T
  bracket_succ : ∀ a b c d : T, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄
  succ_bracket : ∀ a b c d : T, succ a ⦃b, c, d⦄ = ⦃succ a b, succ a c, succ a d⦄
  bracket_ns : ∀ a b c d : T, ns ⦃a, b, c⦄ d = ⦃ns a d, ns b d, ns c d⦄
  ns_bracket : ∀ a b c d : T, ns a ⦃b, c, d⦄ = ⦃ns a b, ns a c, ns a d⦄
  bracket_prec : ∀ a b c d : T, prec ⦃a, b, c⦄ d = ⦃prec a d, prec b d, prec c d⦄
  prec_bracket : ∀ a b c d : T, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄
  prec_prec_total : ∀ x y z : T, prec (prec x y) z = prec x ⦃succ y z, ns y z, prec y z⦄
  prec_succ_eq : ∀ x y z : T, prec (succ x y) z = succ x (prec y z)
  succ_total_succ : ∀ x y z : T, succ ⦃succ x y, ns x y, prec x y⦄ z = succ x (succ y z)
  prec_ns_eq : ∀ x y z : T, prec (ns x y) z = succ x (ns y z)
  ns_total_eq : ∀ x y z : T,
    ns ⦃succ x y, ns x y, prec x y⦄ z = ns x ⦃succ y z, ns y z, prec y z⦄

namespace SplitNSTruss
variable {T : Type*} [AbelianHeap T]

/-- Every `SplitNSTruss` satisfies `IsSplitNSTrussOps`. -/
theorem isSplitNSTrussOps (S : SplitNSTruss T) : IsSplitNSTrussOps S.succ S.ns S.prec :=
  ⟨S.bracket_succ, S.succ_bracket, S.bracket_ns, S.ns_bracket, S.bracket_prec, S.prec_bracket,
    S.prec_prec_total, S.prec_succ_eq, S.succ_total_succ, S.prec_ns_eq, S.ns_total_eq⟩

/-- Every split NS-truss canonically defines a general 4-term `NSTruss T`. -/
def toNSTruss (S : SplitNSTruss T) : NSTruss T where
  succ := S.succ; ns := S.ns; prec := S.prec
  bracket_succ := S.bracket_succ; succ_bracket := S.succ_bracket
  bracket_ns := S.bracket_ns; ns_bracket := S.ns_bracket
  bracket_prec := S.bracket_prec; prec_bracket := S.prec_bracket
  prec_prec_total := S.prec_prec_total; prec_succ_eq := S.prec_succ_eq
  succ_total_succ := S.succ_total_succ
  ns_middle x y z := by rw [S.prec_ns_eq, S.ns_total_eq, AbelianHeap.malcev_right]

/-- The subadjacent truss of a `SplitNSTruss T`. -/
@[instance_reducible] def subadjacentTruss (S : SplitNSTruss T) : Truss T :=
  S.toNSTruss.subadjacentTruss

end SplitNSTruss

theorem biadd_bracket {A : Type*} [AddCommGroup A] (op : A → A → A)
    (haddL : ∀ x y z : A, op (x + y) z = op x z + op y z)
    (haddR : ∀ x y z : A, op x (y + z) = op x y + op x z) :
    (∀ a b c d : A, op (a - b + c) d = op a d - op b d + op c d) ∧
    (∀ a b c d : A, op a (b - c + d) = op a b - op a c + op a d) := by
  have hsubL : ∀ x y z : A, op (x - y) z = op x z - op y z := fun x y z ↦ by
    rw [eq_sub_iff_add_eq, ← haddL, sub_add_cancel]
  have hsubR : ∀ x y z : A, op x (y - z) = op x y - op x z := fun x y z ↦ by
    rw [eq_sub_iff_add_eq, ← haddR, sub_add_cancel]
  exact ⟨fun a b c d ↦ by rw [haddL, hsubL], fun a b c d ↦ by rw [haddR, hsubR]⟩

/-- Convert an `NSRing A` into an `NSTruss (AdditiveHeap A)` via `ns_truss(x, y) = -(ns_ring(x, y))`
(so that `⦃x ≻ y, x ⊻_truss y, x ≺ y⦄ = x ≻ y + x ≺ y + x ⊻_ring y`). -/
def NSRing.toNSTruss {A : Type*} [AddCommGroup A] (N : NSRing A) : NSTruss (AdditiveHeap A) where
  succ x y := .ofAdd (N.succ x.val y.val)
  ns x y := .ofAdd (-(N.ns x.val y.val))
  prec x y := .ofAdd (N.prec x.val y.val)
  bracket_succ _ _ _ _ :=
    AdditiveHeap.ext ((biadd_bracket N.succ N.add_succ N.succ_add).1 _ _ _ _)
  succ_bracket _ _ _ _ :=
    AdditiveHeap.ext ((biadd_bracket N.succ N.add_succ N.succ_add).2 _ _ _ _)
  bracket_ns _ _ _ _ := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, (biadd_bracket N.ns N.add_ns N.ns_add).1]; abel)
  ns_bracket _ _ _ _ := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, (biadd_bracket N.ns N.add_ns N.ns_add).2]; abel)
  bracket_prec _ _ _ _ :=
    AdditiveHeap.ext ((biadd_bracket N.prec N.add_prec N.prec_add).1 _ _ _ _)
  prec_bracket _ _ _ _ :=
    AdditiveHeap.ext ((biadd_bracket N.prec N.add_prec N.prec_add).2 _ _ _ _)
  prec_prec_total x y z := AdditiveHeap.ext (by
    have h := N.prec_prec_total x.val y.val z.val
    simpa only [AdditiveHeap.val_bracket, sub_neg_eq_add, add_comm, add_left_comm, add_assoc]
      using h)
  prec_succ_eq x y z := AdditiveHeap.ext (N.prec_succ_eq x.val y.val z.val)
  succ_total_succ x y z := AdditiveHeap.ext (by
    have h := N.succ_total_succ x.val y.val z.val
    simpa only [AdditiveHeap.val_bracket, sub_neg_eq_add, add_comm, add_left_comm, add_assoc]
      using h)
  ns_middle x y z := AdditiveHeap.ext (by
    have h := N.ns_middle x.val y.val z.val
    simp only [AdditiveHeap.val_bracket, sub_neg_eq_add]
    have h1 : N.prec (N.ns x.val y.val) z.val = -N.prec (-N.ns x.val y.val) z.val := by
      have hsub := (biadd_bracket N.prec N.add_prec N.prec_add).1 0 (N.ns x.val y.val) 0 z.val
      simp only [N.zero_prec, zero_sub, add_zero] at hsub
      rw [hsub, neg_neg]
    have h2 : N.ns x.val (N.succ y.val z.val + N.prec y.val z.val + N.ns y.val z.val) =
        N.ns x.val (N.succ y.val z.val + N.ns y.val z.val + N.prec y.val z.val) := by
      congr 1; abel
    have h3 : N.ns (N.succ x.val y.val + N.prec x.val y.val + N.ns x.val y.val) z.val =
        N.ns (N.succ x.val y.val + N.ns x.val y.val + N.prec x.val y.val) z.val := by
      congr 1; abel
    have hsucc : N.succ x.val (-N.ns y.val z.val) = -N.succ x.val (N.ns y.val z.val) := by
      have hsub := (biadd_bracket N.succ N.add_succ N.succ_add).2 x.val 0 (N.ns y.val z.val) 0
      simpa only [N.succ_zero, zero_sub, add_zero] using hsub
    rw [h1, h2, h3] at h
    rw [hsucc]
    calc N.prec (-N.ns x.val y.val) z.val +
            N.ns x.val (N.succ y.val z.val + N.ns y.val z.val + N.prec y.val z.val) +
            (-N.ns (N.succ x.val y.val + N.ns x.val y.val + N.prec x.val y.val) z.val)
        = -(-N.prec (-N.ns x.val y.val) z.val +
              N.ns (N.succ x.val y.val + N.ns x.val y.val + N.prec x.val y.val) z.val) +
            N.ns x.val (N.succ y.val z.val + N.ns y.val z.val + N.prec y.val z.val) := by abel
      _ = -(N.succ x.val (N.ns y.val z.val) +
              N.ns x.val (N.succ y.val z.val + N.ns y.val z.val + N.prec y.val z.val)) +
            N.ns x.val (N.succ y.val z.val + N.ns y.val z.val + N.prec y.val z.val) := by rw [h]
      _ = -N.succ x.val (N.ns y.val z.val) := by abel)

/-- Convert an `NSTruss T` with an element `e ∈ T` absorbing `succ`, `ns`, and `prec` into an
`NSRing (AbelianHeap.Retract e)` via `ns_ring(x, y) = ⦃e, x ⊻_truss y, e⦄`. -/
def NSTruss.toNSRing {T : Type*} [AbelianHeap T] (N : NSTruss T) (e : T)
    (he : ∀ x : T, N.succ x e = e ∧ N.succ e x = e ∧ N.ns x e = e ∧ N.ns e x = e ∧
      N.prec x e = e ∧ N.prec e x = e) :
    NSRing (AbelianHeap.Retract e) where
  succ x y :=
    AbelianHeap.toRetract e (N.succ (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e y))
  prec x y :=
    AbelianHeap.toRetract e (N.prec (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e y))
  ns x y :=
    AbelianHeap.toRetract e ⦃e, N.ns (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e y), e⦄
  add_succ x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    exact (N.bracket_succ _ _ _ _).trans (by rw [(he _).2.1]))
  succ_add x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    exact (N.succ_bracket _ _ _ _).trans (by rw [(he _).1]))
  add_prec x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    exact (N.bracket_prec _ _ _ _).trans (by rw [(he _).2.2.2.2.2]))
  prec_add x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    exact (N.prec_bracket _ _ _ _).trans (by rw [(he _).2.2.2.2.1]))
  add_ns x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    have hns : N.ns ⦃AbelianHeap.ofRetract e x, e, AbelianHeap.ofRetract e y⦄
          (AbelianHeap.ofRetract e z) =
        ⦃N.ns (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e z), e,
          N.ns (AbelianHeap.ofRetract e y) (AbelianHeap.ofRetract e z)⦄ :=
      (N.bracket_ns _ _ _ _).trans (by rw [(he _).2.2.2.1])
    rw [hns]
    have he3 : ⦃e, e, e⦄ = e := AbelianHeap.bracket_self e
    have hi := AbelianHeap.interchange e
      (N.ns (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e z)) e e e e e
      (N.ns (AbelianHeap.ofRetract e y) (AbelianHeap.ofRetract e z)) e
    simp only [he3] at hi
    exact hi.symm)
  ns_add x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    have hns : N.ns (AbelianHeap.ofRetract e x)
          ⦃AbelianHeap.ofRetract e y, e, AbelianHeap.ofRetract e z⦄ =
        ⦃N.ns (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e y), e,
          N.ns (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e z)⦄ :=
      (N.ns_bracket _ _ _ _).trans (by rw [(he _).2.2.1])
    rw [hns]
    have he3 : ⦃e, e, e⦄ = e := AbelianHeap.bracket_self e
    have hi := AbelianHeap.interchange e
      (N.ns (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e y)) e e e e e
      (N.ns (AbelianHeap.ofRetract e x) (AbelianHeap.ofRetract e z)) e
    simp only [he3] at hi
    exact hi.symm)
  prec_prec_total x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    set xv := AbelianHeap.ofRetract e x
    set yv := AbelianHeap.ofRetract e y
    set zv := AbelianHeap.ofRetract e z
    have hsum : ⦃⦃N.succ yv zv, e, N.prec yv zv⦄, e, ⦃e, N.ns yv zv, e⦄⦄ =
        ⦃N.succ yv zv, N.ns yv zv, N.prec yv zv⦄ := by
      calc ⦃⦃N.succ yv zv, e, N.prec yv zv⦄, e, ⦃e, N.ns yv zv, e⦄⦄
          = ⦃N.succ yv zv, e, ⦃N.prec yv zv, e, ⦃e, N.ns yv zv, e⦄⦄⦄ :=
              AbelianHeap.bracket_assoc _ _ _ _ _
        _ = ⦃N.succ yv zv, e, ⦃⦃N.prec yv zv, e, e⦄, N.ns yv zv, e⦄⦄ :=
              congrArg (fun u : T ↦ ⦃N.succ yv zv, e, u⦄)
                (AbelianHeap.bracket_assoc (N.prec yv zv) e e (N.ns yv zv) e).symm
        _ = ⦃N.succ yv zv, e, ⦃N.prec yv zv, N.ns yv zv, e⦄⦄ := by
              rw [AbelianHeap.malcev_right]
        _ = ⦃N.succ yv zv, e, ⦃e, N.ns yv zv, N.prec yv zv⦄⦄ := by
              rw [AbelianHeap.bracket_comm (N.prec yv zv) (N.ns yv zv) e]
        _ = ⦃⦃N.succ yv zv, e, e⦄, N.ns yv zv, N.prec yv zv⦄ := by
              rw [← AbelianHeap.bracket_assoc]
        _ = ⦃N.succ yv zv, N.ns yv zv, N.prec yv zv⦄ := by
              rw [AbelianHeap.malcev_right]
    rw [hsum]; exact N.prec_prec_total xv yv zv)
  prec_succ_eq x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract]
    exact N.prec_succ_eq (AbelianHeap.ofRetract e x)
      (AbelianHeap.ofRetract e y) (AbelianHeap.ofRetract e z))
  succ_total_succ x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    set xv := AbelianHeap.ofRetract e x
    set yv := AbelianHeap.ofRetract e y
    set zv := AbelianHeap.ofRetract e z
    have hsum : ⦃⦃N.succ xv yv, e, N.prec xv yv⦄, e, ⦃e, N.ns xv yv, e⦄⦄ =
        ⦃N.succ xv yv, N.ns xv yv, N.prec xv yv⦄ := by
      calc ⦃⦃N.succ xv yv, e, N.prec xv yv⦄, e, ⦃e, N.ns xv yv, e⦄⦄
          = ⦃N.succ xv yv, e, ⦃N.prec xv yv, e, ⦃e, N.ns xv yv, e⦄⦄⦄ :=
              AbelianHeap.bracket_assoc _ _ _ _ _
        _ = ⦃N.succ xv yv, e, ⦃⦃N.prec xv yv, e, e⦄, N.ns xv yv, e⦄⦄ :=
              congrArg (fun u : T ↦ ⦃N.succ xv yv, e, u⦄)
                (AbelianHeap.bracket_assoc (N.prec xv yv) e e (N.ns xv yv) e).symm
        _ = ⦃N.succ xv yv, e, ⦃N.prec xv yv, N.ns xv yv, e⦄⦄ := by
              rw [AbelianHeap.malcev_right]
        _ = ⦃N.succ xv yv, e, ⦃e, N.ns xv yv, N.prec xv yv⦄⦄ := by
              rw [AbelianHeap.bracket_comm (N.prec xv yv) (N.ns xv yv) e]
        _ = ⦃⦃N.succ xv yv, e, e⦄, N.ns xv yv, N.prec xv yv⦄ := by
              rw [← AbelianHeap.bracket_assoc]
        _ = ⦃N.succ xv yv, N.ns xv yv, N.prec xv yv⦄ := by
              rw [AbelianHeap.malcev_right]
    rw [hsum]; exact N.succ_total_succ xv yv zv)
  ns_middle x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract]
    set xv := AbelianHeap.ofRetract e x
    set yv := AbelianHeap.ofRetract e y
    set zv := AbelianHeap.ofRetract e z
    have hsum : ∀ u v : T,
        ⦃⦃N.succ u v, e, N.prec u v⦄, e, ⦃e, N.ns u v, e⦄⦄ = ⦃N.succ u v, N.ns u v, N.prec u v⦄ :=
      fun u v ↦ by
        calc ⦃⦃N.succ u v, e, N.prec u v⦄, e, ⦃e, N.ns u v, e⦄⦄
            = ⦃N.succ u v, e, ⦃N.prec u v, e, ⦃e, N.ns u v, e⦄⦄⦄ :=
                AbelianHeap.bracket_assoc _ _ _ _ _
          _ = ⦃N.succ u v, e, ⦃⦃N.prec u v, e, e⦄, N.ns u v, e⦄⦄ :=
                congrArg (fun w : T ↦ ⦃N.succ u v, e, w⦄)
                  (AbelianHeap.bracket_assoc (N.prec u v) e e (N.ns u v) e).symm
          _ = ⦃N.succ u v, e, ⦃N.prec u v, N.ns u v, e⦄⦄ := by rw [AbelianHeap.malcev_right]
          _ = ⦃N.succ u v, e, ⦃e, N.ns u v, N.prec u v⦄⦄ := by
                rw [AbelianHeap.bracket_comm (N.prec u v) (N.ns u v) e]
          _ = ⦃⦃N.succ u v, e, e⦄, N.ns u v, N.prec u v⦄ := by rw [← AbelianHeap.bracket_assoc]
          _ = ⦃N.succ u v, N.ns u v, N.prec u v⦄ := by rw [AbelianHeap.malcev_right]
    rw [hsum xv yv, hsum yv zv]
    have hprec_neg : N.prec ⦃e, N.ns xv yv, e⦄ zv =
        ⦃e, N.prec (N.ns xv yv) zv, e⦄ := by
      rw [N.bracket_prec, (he zv).2.2.2.2.2]
    rw [hprec_neg]
    have hm := N.ns_middle xv yv zv
    have hsucc_neg : N.succ xv ⦃e, N.ns yv zv, e⦄ =
        ⦃e, N.succ xv (N.ns yv zv), e⦄ := by
      rw [N.succ_bracket, (he xv).1]
    rw [hsucc_neg, ← hm]
    set P := N.prec (N.ns xv yv) zv
    set Q := N.ns xv ⦃N.succ yv zv, N.ns yv zv, N.prec yv zv⦄
    set R := N.ns ⦃N.succ xv yv, N.ns xv yv, N.prec xv yv⦄ zv
    have hret : (-AbelianHeap.toRetract e P) + (-AbelianHeap.toRetract e R) =
        (-AbelianHeap.toRetract e ⦃P, Q, R⦄) + (-AbelianHeap.toRetract e Q) := by
      rw [AbelianHeap.toRetract_heapOp]; abel
    have hret' := congrArg (AbelianHeap.ofRetract e) hret
    simpa only [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_neg,
      AbelianHeap.ofRetract_toRetract] using hret')

end NSTrusses

section NonDegenerateWitnesses

private def intProdNSRing : NSRing (ℤ × ℤ) where
  succ x y := (x.1 * y.1, x.2 * y.2)
  prec x y := (x.1 * y.1, 0)
  ns x y := (-(x.1 * y.1), 0)
  add_succ _ _ _ := Prod.ext (by dsimp; ring) (by dsimp; ring)
  succ_add _ _ _ := Prod.ext (by dsimp; ring) (by dsimp; ring)
  add_prec _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  prec_add _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  add_ns _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  ns_add _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  prec_prec_total _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  prec_succ_eq _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  succ_total_succ _ _ _ := Prod.ext (by dsimp; ring) (by dsimp; ring)
  ns_middle _ _ _ := Prod.ext (by dsimp; ring) (by simp)

private def intProdSplitNSTruss : SplitNSTruss (AdditiveHeap (ℤ × ℤ)) where
  succ x y := .ofAdd (x.val.1 * y.val.1, x.val.2 * y.val.2)
  ns x y := .ofAdd (x.val.1 * y.val.1, 0)
  prec x y := .ofAdd (x.val.1 * y.val.1, 0)
  bracket_succ _ _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp; ring))
  succ_bracket _ _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp; ring))
  bracket_ns _ _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp))
  ns_bracket _ _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp))
  bracket_prec _ _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp))
  prec_bracket _ _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp))
  prec_prec_total _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp))
  prec_succ_eq _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp))
  succ_total_succ _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp; ring))
  prec_ns_eq _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp))
  ns_total_eq _ _ _ := AdditiveHeap.ext (Prod.ext (by simp; ring) (by simp))

private def intProdZeroNSRing : NSRing (ℤ × ℤ) where
  succ x y := (x.1 * y.1, 0)
  prec x y := (0, x.2 * y.2)
  ns _ _ := (0, 0)
  add_succ _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  succ_add _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  add_prec _ _ _ := Prod.ext (by simp) (by dsimp; ring)
  prec_add _ _ _ := Prod.ext (by simp) (by dsimp; ring)
  add_ns _ _ _ := Prod.ext (by simp) (by simp)
  ns_add _ _ _ := Prod.ext (by simp) (by simp)
  prec_prec_total _ _ _ := Prod.ext (by simp) (by dsimp; ring)
  prec_succ_eq _ _ _ := Prod.ext (by simp) (by simp)
  succ_total_succ _ _ _ := Prod.ext (by dsimp; ring) (by simp)
  ns_middle _ _ _ := Prod.ext (by simp) (by simp)

/-- Concrete non-degenerate joint witness for `NSRing`, `IsNSRingOps`, `SplitNSTruss`,
`IsSplitNSTrussOps`, absorptive `NSTruss`, `IsNSTrussOps`, and `NSTruss.toNSRing`: on `ℤ × ℤ` and
`AdditiveHeap (ℤ × ℤ)`, all three operations `succ`, `prec`, and `ns` are nonzero (and `succ`,
`prec`, `ns` are pairwise distinct on `ℤ × ℤ`), and the distinguished element `0` absorbs all three
truss operations so `NSTruss.toNSRing` produces a non-degenerate NS-ring on the retract. -/
theorem exists_nontrivial_nsRing_and_nsTruss :
    ∃ (N : NSRing (ℤ × ℤ)) (S : SplitNSTruss (AdditiveHeap (ℤ × ℤ)))
      (e : AdditiveHeap (ℤ × ℤ))
      (he : ∀ x : AdditiveHeap (ℤ × ℤ),
        S.toNSTruss.succ x e = e ∧ S.toNSTruss.succ e x = e ∧
        S.toNSTruss.ns x e = e ∧ S.toNSTruss.ns e x = e ∧
        S.toNSTruss.prec x e = e ∧ S.toNSTruss.prec e x = e),
      IsNSRingOps N.succ N.prec N.ns ∧
      IsSplitNSTrussOps S.succ S.ns S.prec ∧
      IsNSTrussOps S.toNSTruss.succ S.toNSTruss.ns S.toNSTruss.prec ∧
      (∃ x y : ℤ × ℤ, N.succ x y ≠ 0 ∧ N.prec x y ≠ 0 ∧ N.ns x y ≠ 0 ∧
        N.succ x y ≠ N.prec x y ∧ N.prec x y ≠ N.ns x y) ∧
      (∃ x y : AdditiveHeap (ℤ × ℤ),
        S.succ x y ≠ e ∧ S.ns x y ≠ e ∧ S.prec x y ≠ e) ∧
      let NR := S.toNSTruss.toNSRing e he
      ∃ x y : AbelianHeap.Retract e,
        NR.succ x y ≠ 0 ∧ NR.prec x y ≠ 0 ∧ NR.ns x y ≠ 0 := by
  have he : ∀ x : AdditiveHeap (ℤ × ℤ),
      intProdSplitNSTruss.toNSTruss.succ x (.ofAdd (0, 0)) = .ofAdd (0, 0) ∧
      intProdSplitNSTruss.toNSTruss.succ (.ofAdd (0, 0)) x = .ofAdd (0, 0) ∧
      intProdSplitNSTruss.toNSTruss.ns x (.ofAdd (0, 0)) = .ofAdd (0, 0) ∧
      intProdSplitNSTruss.toNSTruss.ns (.ofAdd (0, 0)) x = .ofAdd (0, 0) ∧
      intProdSplitNSTruss.toNSTruss.prec x (.ofAdd (0, 0)) = .ofAdd (0, 0) ∧
      intProdSplitNSTruss.toNSTruss.prec (.ofAdd (0, 0)) x = .ofAdd (0, 0) := by
    intro x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact AdditiveHeap.ext (Prod.ext (by simp [intProdSplitNSTruss, SplitNSTruss.toNSTruss])
        (by simp [intProdSplitNSTruss, SplitNSTruss.toNSTruss]))
  refine ⟨intProdNSRing, intProdSplitNSTruss, .ofAdd (0, 0), he,
    intProdNSRing.isNSRingOps, intProdSplitNSTruss.isSplitNSTrussOps,
    intProdSplitNSTruss.toNSTruss.isNSTrussOps, ?_, ?_, ?_⟩
  · refine ⟨(1, 1), (1, 1), ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · refine ⟨.ofAdd (1, 1), .ofAdd (1, 1), ?_, ?_, ?_⟩ <;>
      · intro h
        have hv := congrArg AdditiveHeap.val h
        revert hv; decide
  · refine ⟨AbelianHeap.toRetract (.ofAdd (0, 0)) (.ofAdd (1, 1)),
      AbelianHeap.toRetract (.ofAdd (0, 0)) (.ofAdd (1, 1)), ?_, ?_, ?_⟩
    · intro h
      have hv := congrArg (fun u ↦ (AbelianHeap.ofRetract (.ofAdd (0, 0)) u).val) h
      simp only [NSTruss.toNSRing, SplitNSTruss.toNSTruss, intProdSplitNSTruss,
        AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_zero] at hv
      revert hv; decide
    · intro h
      have hv := congrArg (fun u ↦ (AbelianHeap.ofRetract (.ofAdd (0, 0)) u).val) h
      simp only [NSTruss.toNSRing, SplitNSTruss.toNSTruss, intProdSplitNSTruss,
        AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_zero] at hv
      revert hv; decide
    · intro h
      have hv := congrArg (fun u ↦ (AbelianHeap.ofRetract (.ofAdd (0, 0)) u).val) h
      simp only [NSTruss.toNSRing, SplitNSTruss.toNSTruss, intProdSplitNSTruss,
        AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_zero,
        AdditiveHeap.val_bracket] at hv
      revert hv; decide

/-- Concrete non-degenerate witness for `NSRing.toDendriformRing_of_ns_zero`: on `ℤ × ℤ`, there
exists an `NSRing` with identically zero middle operation `ns = 0` whose induced
`_root_.DendriformRing` has nonzero and distinct `prec` and `succ` operations. -/
theorem exists_nontrivial_nsRing_ns_zero_dendriform :
    ∃ (N : NSRing (ℤ × ℤ)) (hns : ∀ x y : ℤ × ℤ, N.ns x y = 0),
      IsNSRingOps N.succ N.prec N.ns ∧
      let D := N.toDendriformRing_of_ns_zero hns
      ∃ x y : ℤ × ℤ, D.prec x y ≠ 0 ∧ D.succ x y ≠ 0 ∧ D.prec x y ≠ D.succ x y := by
  refine ⟨intProdZeroNSRing, fun _ _ ↦ rfl, intProdZeroNSRing.isNSRingOps, ?_⟩
  refine ⟨(1, 1), (1, 1), ?_, ?_, ?_⟩ <;> decide

end NonDegenerateWitnesses

end Papers.arxiv_2504_19293
