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
public import PaperLib.Algebra.NonAssociative.Truss.Product
public import Papers.arxiv_2504_19293.Examples
public import Papers.arxiv_2504_19293.RotaBaxter

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Weighted Rota--Baxter Operators and Tridendriform Trusses (Section 3.2)

Formalization of Section 3.2 of Chtioui, Elhamdadi, Mabrouk, and Makhlouf (`arXiv:2504.19293`):
weighted Rota--Baxter operators of central weight $a$ and weight $1$, the nontrivial weight-$1$
Rota--Baxter operator on $\mathbb{Z}_2$, graph characterization via $T \bowtie_a T$,
tridendriform trusses, their subadjacent trusses, the tridendriform truss induced by a weighted
Rota--Baxter operator (together with its explicit Cayley tables on $\mathbb{Z}_2$), and the
correspondence between tridendriform rings and absorptive tridendriform trusses.

## Main declarations

- **Weighted Rota--Baxter operators**: `IsWeightedRotaBaxterOp`, `isWeightedRotaBaxterOp_def`,
  `isWeightedRotaBaxterOp_iff`, `IsRotaBaxterOp.isWeightedRotaBaxterOp`, `WeightedRotaBaxterOp`,
  `IsWeightedRotaBaxterOp.toWeightedRotaBaxterOp`, `IsWeightOneRotaBaxterOp`,
  `isWeightOneRotaBaxterOp_iff`, `isWeightedRotaBaxterOp_one_iff`.
- **$\mathbb{Z}_2$ weight-$1$ example**: `zmod2FlipMap`, `isWeightOneRotaBaxterOp_zmod2FlipMap`,
  `zmod2Truss3_one_central`, `isWeightedRotaBaxterOp_zmod2FlipMap`.
- **Graph characterization**: `isWeightedRotaBaxterOp_iff_graph_subtruss`.
- **Tridendriform trusses**: `IsTridendriformTrussOps`, `TridendriformTruss`,
  `TridendriformTruss.ofIsTridendriformTrussOps`, `TridendriformTruss.isTridendriformTrussOps`,
  `TridendriformTruss.subadjacentMul`, `TridendriformTruss.isTrussMul_subadjacent`,
  `TridendriformTruss.subadjacentTruss`, `IsWeightedRotaBaxterOp.toTridendriformTruss`,
  `IsWeightedRotaBaxterOp.subadjacentTrussHom`, `zmod2Truss3_tridendriform_tables`.
- **Tridendriform rings & correspondences**: `IsTridendriformRingOps`, `TridendriformRing`,
  `TridendriformRing.ofIsTridendriformRingOps`, `TridendriformRing.isTridendriformRingOps`,
  `TridendriformRing.toTridendriformTruss`, `TridendriformTruss.toTridendriformRing`.
- **Non-degenerate witnesses**: `exists_nontrivial_weightedRotaBaxterOp_and_tridendriform`.

## Source correspondence

`main.tex` (Section 3.2, lines 823--977):
- Weighted & weight-$1$ Rota--Baxter operators (lines 827--844): `IsWeightedRotaBaxterOp`,
  `WeightedRotaBaxterOp`, `IsWeightOneRotaBaxterOp`, `isWeightedRotaBaxterOp_one_iff`.
- Example `\label{RB on Z2}` (lines 845--850): `zmod2FlipMap`,
  `isWeightOneRotaBaxterOp_zmod2FlipMap`.
- Graph characterization (lines 853--864): `isWeightedRotaBaxterOp_iff_graph_subtruss`.
- Tridendriform trusses & subadjacent truss (lines 865--905): `IsTridendriformTrussOps`,
  `TridendriformTruss`, `TridendriformTruss.isTridendriformTrussOps`,
  `TridendriformTruss.subadjacentTruss`.
- Theorem `\label{truss to tritruss}` & $\mathbb{Z}_2$ tables (lines 907--962):
  `IsWeightedRotaBaxterOp.toTridendriformTruss`, `IsWeightedRotaBaxterOp.subadjacentTrussHom`,
  `zmod2Truss3_tridendriform_tables`.
- Tridendriform rings & Corollaries (lines 963--976): `IsTridendriformRingOps`,
  `TridendriformRing`, `TridendriformRing.isTridendriformRingOps`,
  `TridendriformRing.toTridendriformTruss`, `TridendriformTruss.toTridendriformRing`.

## Formalization Notes

None (in `main.tex` line 963, "quardruple" is a typographical spelling of "quadruple", and line
973 leaves implicit that the absorber $a$ absorbs the three tridendriform operations when passing
to a tridendriform ring).
-/

@[expose] public section

open PaperLib
open scoped AbelianHeap

namespace Papers.arxiv_2504_19293

section WeightedRotaBaxter
variable {T : Type*} [Truss T]

/-- A map `R : T → T` on a truss `T` is a **weighted Rota--Baxter operator of central weight `a`**
(`IsWeightedRotaBaxterOp a ha R`) if it is a heap homomorphism satisfying
`R x * R y = R ⦃R x * y, a * x * y, x * R y⦄` for all `x, y ∈ T`. -/
def IsWeightedRotaBaxterOp (a : T) (_ : ∀ x : T, a * x = x * a) (R : T → T) : Prop :=
  IsHeapHom R ∧ ∀ x y : T, R x * R y = R ⦃R x * y, a * x * y, x * R y⦄
/-- Definitional unfolding of `IsWeightedRotaBaxterOp`. -/
theorem isWeightedRotaBaxterOp_def (a : T) (ha : ∀ x : T, a * x = x * a) (R : T → T) :
    IsWeightedRotaBaxterOp a ha R =
      (IsHeapHom R ∧ ∀ x y : T, R x * R y = R ⦃R x * y, a * x * y, x * R y⦄) := rfl
@[simp, grind =] theorem isWeightedRotaBaxterOp_iff (a : T) (ha : ∀ x : T, a * x = x * a)
    (R : T → T) :
    IsWeightedRotaBaxterOp a ha R ↔
      IsHeapHom R ∧ ∀ x y : T, R x * R y = R ⦃R x * y, a * x * y, x * R y⦄ := Iff.rfl

namespace IsWeightedRotaBaxterOp
variable {a : T} {ha : ∀ x : T, a * x = x * a} {R : T → T}
/-- Every weighted Rota--Baxter operator is a heap homomorphism. -/
theorem isHeapHom (h : IsWeightedRotaBaxterOp a ha R) : IsHeapHom R := h.1
/-- Preservation of the ternary heap bracket. -/
theorem map_bracket (h : IsWeightedRotaBaxterOp a ha R) (x y z : T) :
    R ⦃x, y, z⦄ = ⦃R x, R y, R z⦄ := h.1 x y z
/-- Weighted Rota--Baxter identity `R x * R y = R ⦃R x * y, a * x * y, x * R y⦄`. -/
theorem mul_eq (h : IsWeightedRotaBaxterOp a ha R) (x y : T) :
    R x * R y = R ⦃R x * y, a * x * y, x * R y⦄ := h.2 x y
end IsWeightedRotaBaxterOp

/-- Every weight-`e` Rota--Baxter operator at a two-sided absorber `e` is a weighted Rota--Baxter
operator of central weight `e`. -/
theorem IsRotaBaxterOp.isWeightedRotaBaxterOp {e : T} {he : Truss.IsAbsorber e} {R : T → T}
    (h : IsRotaBaxterOp e he R) : IsWeightedRotaBaxterOp e he.mul_comm R :=
  ⟨h.isHeapHom, fun x y ↦ by rw [he.1 x, he.1 y]; exact h.mul_eq x y⟩

end WeightedRotaBaxter

/-- Bundled **weighted Rota--Baxter operator** of central weight `a` on a truss `T`. -/
structure WeightedRotaBaxterOp (T : Type*) [Truss T] (a : T) (ha : ∀ x : T, a * x = x * a)
    extends HeapHom T T where
  /-- Weighted Rota--Baxter identity. -/
  map_rb' : ∀ x y : T, toFun x * toFun y = toFun ⦃toFun x * y, a * x * y, x * toFun y⦄
/-- Underlying `HeapHom` of a `WeightedRotaBaxterOp`. -/ add_decl_doc WeightedRotaBaxterOp.toHeapHom

section WeightedRotaBaxterOps
variable {T : Type*} [Truss T]

namespace WeightedRotaBaxterOp
variable {a : T} {ha : ∀ x : T, a * x = x * a}
instance instFunLike : FunLike (WeightedRotaBaxterOp T a ha) T T where
  coe R := R.toFun
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr; exact DFunLike.coe_injective h
@[ext] theorem ext {R₁ R₂ : WeightedRotaBaxterOp T a ha} (h : ∀ x : T, R₁ x = R₂ x) : R₁ = R₂ :=
  DFunLike.ext R₁ R₂ h
@[simp, grind =] theorem coe_toHeapHom (R : WeightedRotaBaxterOp T a ha) : ⇑R.toHeapHom = R := rfl
@[simp, grind =] theorem map_bracket (R : WeightedRotaBaxterOp T a ha) (x y z : T) :
    R ⦃x, y, z⦄ = ⦃R x, R y, R z⦄ := R.map_bracket' x y z
theorem mul_eq (R : WeightedRotaBaxterOp T a ha) (x y : T) :
    R x * R y = R ⦃R x * y, a * x * y, x * R y⦄ := R.map_rb' x y
theorem isWeightedRotaBaxterOp (R : WeightedRotaBaxterOp T a ha) :
    IsWeightedRotaBaxterOp a ha R := ⟨R.map_bracket', R.map_rb'⟩
end WeightedRotaBaxterOp

/-- Bundle `IsWeightedRotaBaxterOp` into `WeightedRotaBaxterOp`. -/
def IsWeightedRotaBaxterOp.toWeightedRotaBaxterOp {a : T} {ha : ∀ x : T, a * x = x * a}
    {R : T → T} (h : IsWeightedRotaBaxterOp a ha R) : WeightedRotaBaxterOp T a ha :=
  ⟨h.isHeapHom.toHeapHom, h.mul_eq⟩
@[simp, grind =] theorem IsWeightedRotaBaxterOp.toWeightedRotaBaxterOp_apply {a : T}
    {ha : ∀ x : T, a * x = x * a} {R : T → T} (h : IsWeightedRotaBaxterOp a ha R) (x : T) :
    h.toWeightedRotaBaxterOp x = R x := rfl

/-- A heap homomorphism `R : T → T` on an arbitrary (not necessarily unital) truss `T` is a
**Rota--Baxter operator of weight `1`** (`IsWeightOneRotaBaxterOp R`) if
`R x * R y = R ⦃R x * y, x * y, x * R y⦄` for all `x, y ∈ T`. -/
def IsWeightOneRotaBaxterOp (R : T → T) : Prop :=
  IsHeapHom R ∧ ∀ x y : T, R x * R y = R ⦃R x * y, x * y, x * R y⦄
@[simp, grind =] theorem isWeightOneRotaBaxterOp_iff (R : T → T) :
    IsWeightOneRotaBaxterOp R ↔
      IsHeapHom R ∧ ∀ x y : T, R x * R y = R ⦃R x * y, x * y, x * R y⦄ := Iff.rfl

/-- In a truss with a two-sided multiplicative identity `1`, `IsWeightedRotaBaxterOp 1` coincides
with `IsWeightOneRotaBaxterOp`. -/
theorem isWeightedRotaBaxterOp_one_iff {U : Type*} [Truss U] [One U]
    (honeL : ∀ x : U, (1 : U) * x = x) (honeR : ∀ x : U, x * (1 : U) = x) (R : U → U) :
    IsWeightedRotaBaxterOp (1 : U) (fun x ↦ (honeL x).trans (honeR x).symm) R ↔
      IsWeightOneRotaBaxterOp R := by
  simp [IsWeightedRotaBaxterOp, IsWeightOneRotaBaxterOp, honeL]

/-- Graph characterization: `R : T → T` is a weighted Rota--Baxter operator of central weight `a`
if and only if its graph is a subtruss of `Truss.TwistedProd T a ha`. -/
theorem isWeightedRotaBaxterOp_iff_graph_subtruss {a : T} (ha : ∀ x : T, a * x = x * a)
    (R : T → T) :
    IsWeightedRotaBaxterOp a ha R ↔
      ∃ S : Subtruss (Truss.TwistedProd T a ha),
        (S : Set (Truss.TwistedProd T a ha)) = {p | p.toProd.1 = R p.toProd.2} :=
  (Truss.exists_subtruss_graph_twistedProd_iff a ha R).symm

end WeightedRotaBaxterOps

section ZMod2WeightOneExample

/-- The involutive flip map `R(0) = 1, R(1) = 0` (`x ↦ x + 1`) on `ZMod2Truss3`. -/
def zmod2FlipMap (x : ZMod2Truss3) : ZMod2Truss3 := AdditiveHeapTruss.of (x.val + 1)
@[simp, grind =] theorem zmod2FlipMap_val (x : ZMod2Truss3) :
    (zmod2FlipMap x).val = x.val + 1 := rfl

/-- On `ZMod2Truss3` (table (3) on $\mathbb{Z}_2$), `zmod2FlipMap` is a Rota--Baxter operator of
weight `1`. -/
theorem isWeightOneRotaBaxterOp_zmod2FlipMap : IsWeightOneRotaBaxterOp zmod2FlipMap := by
  refine ⟨fun a b c ↦ AdditiveHeapTruss.ext ?_, fun x y ↦ ?_⟩
  · simp only [zmod2FlipMap_val, AdditiveHeapTruss.val_bracket]; ring
  · rcases x with ⟨vx⟩; rcases y with ⟨vy⟩
    have hvx : vx = 0 ∨ vx = 1 := by revert vx; decide
    have hvy : vy = 0 ∨ vy = 1 := by revert vy; decide
    rcases hvx with rfl | rfl <;> rcases hvy with rfl | rfl <;> rfl

/-- Multiplicative identity `1` is central in `ZMod2Truss3`. -/
theorem zmod2Truss3_one_central (x : ZMod2Truss3) :
    (AdditiveHeapTruss.of 1 : ZMod2Truss3) * x = x * AdditiveHeapTruss.of 1 := by
  rcases x with ⟨vx⟩
  have hvx : vx = 0 ∨ vx = 1 := by revert vx; decide
  rcases hvx with rfl | rfl <;> rfl

/-- `zmod2FlipMap` is a weighted Rota--Baxter operator of central weight `1` on `ZMod2Truss3`. -/
theorem isWeightedRotaBaxterOp_zmod2FlipMap :
    IsWeightedRotaBaxterOp (AdditiveHeapTruss.of 1 : ZMod2Truss3)
      zmod2Truss3_one_central zmod2FlipMap := by
  refine ⟨isWeightOneRotaBaxterOp_zmod2FlipMap.1, fun x y ↦ ?_⟩
  have h1 : (AdditiveHeapTruss.of 1 : ZMod2Truss3) * x * y = x * y := by
    rcases x with ⟨vx⟩; rcases y with ⟨vy⟩
    have hvx : vx = 0 ∨ vx = 1 := by revert vx; decide
    have hvy : vy = 0 ∨ vy = 1 := by revert vy; decide
    rcases hvx with rfl | rfl <;> rcases hvy with rfl | rfl <;> rfl
  rw [h1]
  exact isWeightOneRotaBaxterOp_zmod2FlipMap.2 x y

end ZMod2WeightOneExample

section TridendriformTrusses

/-- Three bi-distributive operations `succ` (`≻`), `vee` (`∨`), and `prec` (`≺`) on an abelian
heap `T` form **tridendriform truss operations** (`IsTridendriformTrussOps succ vee prec`) if
they satisfy the seven tridendriform identities. -/
def IsTridendriformTrussOps {T : Type*} [AbelianHeap T] (succ vee prec : T → T → T) : Prop :=
  (∀ a b c d : T, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄) ∧
  (∀ a b c d : T, succ a ⦃b, c, d⦄ = ⦃succ a b, succ a c, succ a d⦄) ∧
  (∀ a b c d : T, vee ⦃a, b, c⦄ d = ⦃vee a d, vee b d, vee c d⦄) ∧
  (∀ a b c d : T, vee a ⦃b, c, d⦄ = ⦃vee a b, vee a c, vee a d⦄) ∧
  (∀ a b c d : T, prec ⦃a, b, c⦄ d = ⦃prec a d, prec b d, prec c d⦄) ∧
  (∀ a b c d : T, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄) ∧
  (∀ x y z : T, prec (prec x y) z = prec x ⦃succ y z, vee y z, prec y z⦄) ∧
  (∀ x y z : T, prec (succ x y) z = succ x (prec y z)) ∧
  (∀ x y z : T, succ ⦃succ x y, vee x y, prec x y⦄ z = succ x (succ y z)) ∧
  (∀ x y z : T, vee (succ x y) z = succ x (vee y z)) ∧
  (∀ x y z : T, vee (prec x y) z = vee x (succ y z)) ∧
  (∀ x y z : T, prec (vee x y) z = vee x (prec y z)) ∧
  (∀ x y z : T, vee (vee x y) z = vee x (vee y z))

/-- A **tridendriform truss** (`TridendriformTruss T`) on an abelian heap `T`. -/
@[ext] structure TridendriformTruss (T : Type*) [AbelianHeap T] where
  /-- Right product `x ≻ y`. -/ succ : T → T → T
  /-- Middle product `x ∨ y`. -/ vee : T → T → T
  /-- Left product `x ≺ y`. -/ prec : T → T → T
  /-- Left distributivity of `succ`. -/
  bracket_succ : ∀ a b c d : T, succ ⦃a, b, c⦄ d = ⦃succ a d, succ b d, succ c d⦄
  /-- Right distributivity of `succ`. -/
  succ_bracket : ∀ a b c d : T, succ a ⦃b, c, d⦄ = ⦃succ a b, succ a c, succ a d⦄
  /-- Left distributivity of `vee`. -/
  bracket_vee : ∀ a b c d : T, vee ⦃a, b, c⦄ d = ⦃vee a d, vee b d, vee c d⦄
  /-- Right distributivity of `vee`. -/
  vee_bracket : ∀ a b c d : T, vee a ⦃b, c, d⦄ = ⦃vee a b, vee a c, vee a d⦄
  /-- Left distributivity of `prec`. -/
  bracket_prec : ∀ a b c d : T, prec ⦃a, b, c⦄ d = ⦃prec a d, prec b d, prec c d⦄
  /-- Right distributivity of `prec`. -/
  prec_bracket : ∀ a b c d : T, prec a ⦃b, c, d⦄ = ⦃prec a b, prec a c, prec a d⦄
  /-- Identity `(x ≺ y) ≺ z = x ≺ ⦃y ≻ z, y ∨ z, y ≺ z⦄`. -/
  prec_prec_total : ∀ x y z : T, prec (prec x y) z = prec x ⦃succ y z, vee y z, prec y z⦄
  /-- Identity `(x ≻ y) ≺ z = x ≻ (y ≺ z)`. -/
  prec_succ_eq : ∀ x y z : T, prec (succ x y) z = succ x (prec y z)
  /-- Identity `⦃x ≻ y, x ∨ y, x ≺ y⦄ ≻ z = x ≻ (y ≻ z)`. -/
  succ_total_succ : ∀ x y z : T, succ ⦃succ x y, vee x y, prec x y⦄ z = succ x (succ y z)
  /-- Identity `(x ≻ y) ∨ z = x ≻ (y ∨ z)`. -/
  vee_succ_eq : ∀ x y z : T, vee (succ x y) z = succ x (vee y z)
  /-- Identity `(x ≺ y) ∨ z = x ∨ (y ≻ z)`. -/
  vee_prec_eq : ∀ x y z : T, vee (prec x y) z = vee x (succ y z)
  /-- Identity `(x ∨ y) ≺ z = x ∨ (y ≺ z)`. -/
  prec_vee_eq : ∀ x y z : T, prec (vee x y) z = vee x (prec y z)
  /-- Associativity of `vee`: `(x ∨ y) ∨ z = x ∨ (y ∨ z)`. -/
  vee_assoc : ∀ x y z : T, vee (vee x y) z = vee x (vee y z)

namespace TridendriformTruss
variable {T : Type*} [AbelianHeap T]
attribute [local simp, local grind =] bracket_succ succ_bracket bracket_vee vee_bracket
  bracket_prec prec_bracket

/-- Construct a `TridendriformTruss` from `IsTridendriformTrussOps`. -/
def ofIsTridendriformTrussOps (succ vee prec : T → T → T)
    (h : IsTridendriformTrussOps succ vee prec) : TridendriformTruss T where
  succ := succ; vee := vee; prec := prec
  bracket_succ := h.1; succ_bracket := h.2.1
  bracket_vee := h.2.2.1; vee_bracket := h.2.2.2.1
  bracket_prec := h.2.2.2.2.1; prec_bracket := h.2.2.2.2.2.1
  prec_prec_total := h.2.2.2.2.2.2.1; prec_succ_eq := h.2.2.2.2.2.2.2.1
  succ_total_succ := h.2.2.2.2.2.2.2.2.1; vee_succ_eq := h.2.2.2.2.2.2.2.2.2.1
  vee_prec_eq := h.2.2.2.2.2.2.2.2.2.2.1; prec_vee_eq := h.2.2.2.2.2.2.2.2.2.2.2.1
  vee_assoc := h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Every `TridendriformTruss` satisfies `IsTridendriformTrussOps`. -/
theorem isTridendriformTrussOps (M : TridendriformTruss T) :
    IsTridendriformTrussOps M.succ M.vee M.prec :=
  ⟨M.bracket_succ, M.succ_bracket, M.bracket_vee, M.vee_bracket, M.bracket_prec,
    M.prec_bracket, M.prec_prec_total, M.prec_succ_eq, M.succ_total_succ, M.vee_succ_eq,
    M.vee_prec_eq, M.prec_vee_eq, M.vee_assoc⟩

private theorem heap_tridendriform_assoc (u₁ u₂ u₃ u₄ u₅ u₆ u₇ : T) :
    ⦃u₁, ⦃u₂, u₃, u₄⦄, ⦃u₅, u₆, u₇⦄⦄ = ⦃⦃u₁, u₂, u₅⦄, ⦃u₄, u₃, u₆⦄, u₇⦄ := by
  calc ⦃u₁, ⦃u₂, u₃, u₄⦄, ⦃u₅, u₆, u₇⦄⦄
      = ⦃⦃u₁, u₂, u₃⦄, u₄, ⦃u₅, u₆, u₇⦄⦄ := AbelianHeap.bracket_middle _ _ _ _ _
    _ = ⦃u₁, u₂, ⦃u₃, u₄, ⦃u₅, u₆, u₇⦄⦄⦄ := AbelianHeap.bracket_assoc _ _ _ _ _
    _ = ⦃u₁, u₂, ⦃⦃u₃, u₄, u₅⦄, u₆, u₇⦄⦄ := by rw [← AbelianHeap.bracket_assoc u₃ u₄ u₅ u₆ u₇]
    _ = ⦃u₁, u₂, ⦃⦃u₅, u₄, u₃⦄, u₆, u₇⦄⦄ := by rw [AbelianHeap.bracket_comm u₃ u₄ u₅]
    _ = ⦃u₁, u₂, ⦃u₅, u₄, ⦃u₃, u₆, u₇⦄⦄⦄ := by rw [AbelianHeap.bracket_assoc u₅ u₄ u₃ u₆ u₇]
    _ = ⦃⦃u₁, u₂, u₅⦄, u₄, ⦃u₃, u₆, u₇⦄⦄ := by rw [← AbelianHeap.bracket_assoc]
    _ = ⦃⦃⦃u₁, u₂, u₅⦄, u₄, u₃⦄, u₆, u₇⦄ := by rw [← AbelianHeap.bracket_assoc]
    _ = ⦃⦃u₁, u₂, u₅⦄, ⦃u₄, u₃, u₆⦄, u₇⦄ := (AbelianHeap.bracket_middle _ _ _ _ _).symm

/-- Subadjacent multiplication `x ⋄ y = ⦃x ≻ y, x ∨ y, x ≺ y⦄` of a tridendriform truss. -/
def subadjacentMul (M : TridendriformTruss T) (x y : T) : T :=
  ⦃M.succ x y, M.vee x y, M.prec x y⦄
@[simp, grind =] theorem subadjacentMul_apply (M : TridendriformTruss T) (x y : T) :
    M.subadjacentMul x y = ⦃M.succ x y, M.vee x y, M.prec x y⦄ := rfl

/-- The subadjacent multiplication of a tridendriform truss satisfies `IsTrussMul`. -/
theorem isTrussMul_subadjacent (M : TridendriformTruss T) : IsTrussMul M.subadjacentMul := by
  refine ⟨fun x y z ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · dsimp only [subadjacentMul]
    rw [M.succ_total_succ, M.bracket_vee, M.bracket_prec, M.prec_succ_eq, M.prec_prec_total,
      M.succ_bracket, M.vee_bracket, M.prec_bracket, M.vee_succ_eq, M.vee_prec_eq, M.vee_assoc,
      M.prec_vee_eq]
    exact heap_tridendriform_assoc (T := T) _ _ _ _ _ _ _
  · dsimp only [subadjacentMul]
    rw [M.succ_bracket, M.vee_bracket, M.prec_bracket]
    exact AbelianHeap.interchange _ _ _ _ _ _ _ _ _
  · dsimp only [subadjacentMul]
    rw [M.bracket_succ, M.bracket_vee, M.bracket_prec]
    exact AbelianHeap.interchange _ _ _ _ _ _ _ _ _

/-- The subadjacent truss `(T, ⦃-,-,-⦄, ⋄)` of a tridendriform truss `M`. -/
@[instance_reducible] def subadjacentTruss (M : TridendriformTruss T) : Truss T :=
  Truss.ofMul M.subadjacentMul M.isTrussMul_subadjacent

end TridendriformTruss

/-- A weighted Rota--Baxter operator `R` of central weight `a` induces a `TridendriformTruss T`
with `x ≻ y = R x * y`, `x ∨ y = a * x * y`, and `x ≺ y = x * R y`. -/
def IsWeightedRotaBaxterOp.toTridendriformTruss {T : Type*} [Truss T] {a : T}
    {ha : ∀ x : T, a * x = x * a} {R : T → T} (h : IsWeightedRotaBaxterOp a ha R) :
    TridendriformTruss T where
  succ x y := R x * y
  vee x y := a * x * y
  prec x y := x * R y
  bracket_succ _ _ _ _ := by rw [h.map_bracket, Truss.bracket_mul]
  succ_bracket _ _ _ _ := Truss.mul_bracket _ _ _ _
  bracket_vee _ _ _ _ := by rw [Truss.mul_bracket, Truss.bracket_mul]
  vee_bracket _ _ _ _ := Truss.mul_bracket _ _ _ _
  bracket_prec _ _ _ _ := Truss.bracket_mul _ _ _ _
  prec_bracket _ _ _ _ := by rw [h.map_bracket, Truss.mul_bracket]
  prec_prec_total x y z := by rw [mul_assoc, h.mul_eq y z]
  prec_succ_eq x y z := mul_assoc (R x) y (R z)
  succ_total_succ x y z := by rw [← h.mul_eq x y, mul_assoc]
  vee_succ_eq x y z := by
    calc a * (R x * y) * z = ((a * R x) * y) * z := by rw [← mul_assoc a (R x) y]
      _ = ((R x * a) * y) * z := by rw [ha (R x)]
      _ = (R x * (a * y)) * z := by rw [mul_assoc (R x) a y]
      _ = R x * (a * y * z) := mul_assoc _ _ _
  vee_prec_eq x y z := by
    calc a * (x * R y) * z = ((a * x) * R y) * z := by rw [← mul_assoc a x (R y)]
      _ = (a * x) * (R y * z) := mul_assoc _ _ _
  prec_vee_eq x y z := mul_assoc (a * x) y (R z)
  vee_assoc x y z := by
    calc a * (a * x * y) * z = (a * ((a * x) * y)) * z := rfl
      _ = ((a * (a * x)) * y) * z := by rw [← mul_assoc a (a * x) y]
      _ = ((a * (x * a)) * y) * z := by rw [ha x]
      _ = (((a * x) * a) * y) * z := by rw [← mul_assoc a x a]
      _ = ((a * x) * (a * y)) * z := by rw [mul_assoc (a * x) a y]
      _ = (a * x) * ((a * y) * z) := mul_assoc _ _ _
      _ = a * x * (a * y * z) := rfl

/-- `R` is a truss homomorphism from the subadjacent truss of `h.toTridendriformTruss` to `T`. -/
def IsWeightedRotaBaxterOp.subadjacentTrussHom {T : Type*} [inst : Truss T] {a : T}
    {ha : ∀ x : T, a * x = x * a} {R : T → T} (h : IsWeightedRotaBaxterOp a ha R) :
    @TrussHom T T h.toTridendriformTruss.subadjacentTruss inst :=
  @TrussHom.mk T T h.toTridendriformTruss.subadjacentTruss inst
    R h.map_bracket (fun x y ↦ (h.mul_eq x y).symm)

/-- Verification of the three explicit Cayley tables for `∨`, `≻`, and `≺` on `ZMod2Truss3`
induced by `zmod2FlipMap` of weight `1`. -/
theorem zmod2Truss3_tridendriform_tables :
    let M := isWeightedRotaBaxterOp_zmod2FlipMap.toTridendriformTruss
    let z0 : ZMod2Truss3 := AdditiveHeapTruss.of 0
    let z1 : ZMod2Truss3 := AdditiveHeapTruss.of 1
    (M.vee z0 z0 = z0 ∧ M.vee z0 z1 = z0 ∧ M.vee z1 z0 = z0 ∧ M.vee z1 z1 = z1) ∧
    (M.succ z0 z0 = z0 ∧ M.succ z0 z1 = z1 ∧ M.succ z1 z0 = z0 ∧ M.succ z1 z1 = z0) ∧
    (M.prec z0 z0 = z0 ∧ M.prec z0 z1 = z0 ∧ M.prec z1 z0 = z1 ∧ M.prec z1 z1 = z0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    exact AdditiveHeapTruss.ext (by decide)

end TridendriformTrusses

section TridendriformRings

/-- Three biadditive operations `succ` (`≻`), `vee` (`∨`), and `prec` (`≺`) on an abelian group
`A` form **tridendriform ring operations** (`IsTridendriformRingOps succ vee prec`) if they
satisfy the seven tridendriform identities with `x * y = x ≻ y - x ∨ y + x ≺ y`. -/
def IsTridendriformRingOps {A : Type*} [AddCommGroup A] (succ vee prec : A → A → A) : Prop :=
  (∀ x y z : A, succ (x + y) z = succ x z + succ y z) ∧
  (∀ x y z : A, succ x (y + z) = succ x y + succ x z) ∧
  (∀ x y z : A, vee (x + y) z = vee x z + vee y z) ∧
  (∀ x y z : A, vee x (y + z) = vee x y + vee x z) ∧
  (∀ x y z : A, prec (x + y) z = prec x z + prec y z) ∧
  (∀ x y z : A, prec x (y + z) = prec x y + prec x z) ∧
  (∀ x y z : A, prec (prec x y) z = prec x (succ y z - vee y z + prec y z)) ∧
  (∀ x y z : A, prec (succ x y) z = succ x (prec y z)) ∧
  (∀ x y z : A, succ (succ x y - vee x y + prec x y) z = succ x (succ y z)) ∧
  (∀ x y z : A, vee (succ x y) z = succ x (vee y z)) ∧
  (∀ x y z : A, vee (prec x y) z = vee x (succ y z)) ∧
  (∀ x y z : A, prec (vee x y) z = vee x (prec y z)) ∧
  (∀ x y z : A, vee (vee x y) z = vee x (vee y z))

/-- A **tridendriform ring** (`TridendriformRing A`) on an abelian group `A`. -/
@[ext] structure TridendriformRing (A : Type*) [AddCommGroup A] where
  /-- Right product `x ≻ y`. -/ succ : A → A → A
  /-- Middle product `x ∨ y`. -/ vee : A → A → A
  /-- Left product `x ≺ y`. -/ prec : A → A → A
  add_succ : ∀ x y z : A, succ (x + y) z = succ x z + succ y z
  succ_add : ∀ x y z : A, succ x (y + z) = succ x y + succ x z
  add_vee : ∀ x y z : A, vee (x + y) z = vee x z + vee y z
  vee_add : ∀ x y z : A, vee x (y + z) = vee x y + vee x z
  add_prec : ∀ x y z : A, prec (x + y) z = prec x z + prec y z
  prec_add : ∀ x y z : A, prec x (y + z) = prec x y + prec x z
  prec_prec_total : ∀ x y z : A, prec (prec x y) z = prec x (succ y z - vee y z + prec y z)
  prec_succ_eq : ∀ x y z : A, prec (succ x y) z = succ x (prec y z)
  succ_total_succ : ∀ x y z : A, succ (succ x y - vee x y + prec x y) z = succ x (succ y z)
  vee_succ_eq : ∀ x y z : A, vee (succ x y) z = succ x (vee y z)
  vee_prec_eq : ∀ x y z : A, vee (prec x y) z = vee x (succ y z)
  prec_vee_eq : ∀ x y z : A, prec (vee x y) z = vee x (prec y z)
  vee_assoc : ∀ x y z : A, vee (vee x y) z = vee x (vee y z)

namespace TridendriformRing
variable {A : Type*} [AddCommGroup A]

/-- Construct a `TridendriformRing` from `IsTridendriformRingOps`. -/
def ofIsTridendriformRingOps (succ vee prec : A → A → A)
    (h : IsTridendriformRingOps succ vee prec) : TridendriformRing A where
  succ := succ; vee := vee; prec := prec
  add_succ := h.1; succ_add := h.2.1
  add_vee := h.2.2.1; vee_add := h.2.2.2.1
  add_prec := h.2.2.2.2.1; prec_add := h.2.2.2.2.2.1
  prec_prec_total := h.2.2.2.2.2.2.1; prec_succ_eq := h.2.2.2.2.2.2.2.1
  succ_total_succ := h.2.2.2.2.2.2.2.2.1; vee_succ_eq := h.2.2.2.2.2.2.2.2.2.1
  vee_prec_eq := h.2.2.2.2.2.2.2.2.2.2.1; prec_vee_eq := h.2.2.2.2.2.2.2.2.2.2.2.1
  vee_assoc := h.2.2.2.2.2.2.2.2.2.2.2.2

/-- Every `TridendriformRing` satisfies `IsTridendriformRingOps`. -/
theorem isTridendriformRingOps (M : TridendriformRing A) :
    IsTridendriformRingOps M.succ M.vee M.prec :=
  ⟨M.add_succ, M.succ_add, M.add_vee, M.vee_add, M.add_prec, M.prec_add,
    M.prec_prec_total, M.prec_succ_eq, M.succ_total_succ, M.vee_succ_eq, M.vee_prec_eq,
    M.prec_vee_eq, M.vee_assoc⟩

private theorem sub_left {op : A → A → A} (hadd : ∀ x y z, op (x + y) z = op x z + op y z)
    (x y z : A) : op (x - y) z = op x z - op y z := by
  rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]

private theorem sub_right {op : A → A → A} (hadd : ∀ x y z, op x (y + z) = op x y + op x z)
    (x y z : A) : op x (y - z) = op x y - op x z := by
  rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]

/-- Convert a `TridendriformRing A` into a `TridendriformTruss (AdditiveHeap A)`. -/
def toTridendriformTruss (M : TridendriformRing A) : TridendriformTruss (AdditiveHeap A) where
  succ x y := .ofAdd (M.succ x.val y.val)
  vee x y := .ofAdd (M.vee x.val y.val)
  prec x y := .ofAdd (M.prec x.val y.val)
  bracket_succ _ _ _ _ := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, sub_left M.add_succ, M.add_succ])
  succ_bracket _ _ _ _ := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, sub_right M.succ_add, M.succ_add])
  bracket_vee _ _ _ _ := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, sub_left M.add_vee, M.add_vee])
  vee_bracket _ _ _ _ := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, sub_right M.vee_add, M.vee_add])
  bracket_prec _ _ _ _ := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, sub_left M.add_prec, M.add_prec])
  prec_bracket _ _ _ _ := AdditiveHeap.ext (by
    simp only [AdditiveHeap.val_bracket, sub_right M.prec_add, M.prec_add])
  prec_prec_total x y z := AdditiveHeap.ext (M.prec_prec_total x.val y.val z.val)
  prec_succ_eq x y z := AdditiveHeap.ext (M.prec_succ_eq x.val y.val z.val)
  succ_total_succ x y z := AdditiveHeap.ext (M.succ_total_succ x.val y.val z.val)
  vee_succ_eq x y z := AdditiveHeap.ext (M.vee_succ_eq x.val y.val z.val)
  vee_prec_eq x y z := AdditiveHeap.ext (M.vee_prec_eq x.val y.val z.val)
  prec_vee_eq x y z := AdditiveHeap.ext (M.prec_vee_eq x.val y.val z.val)
  vee_assoc x y z := AdditiveHeap.ext (M.vee_assoc x.val y.val z.val)

end TridendriformRing

/-- Convert a `TridendriformTruss T` with an element `a ∈ T` absorbing `succ`, `vee`, and `prec`
into a `TridendriformRing (AbelianHeap.Retract a)`. -/
def TridendriformTruss.toTridendriformRing {T : Type*} [AbelianHeap T]
    (M : TridendriformTruss T) (a : T)
    (ha : ∀ x : T, M.succ x a = a ∧ M.succ a x = a ∧ M.vee x a = a ∧ M.vee a x = a ∧
      M.prec x a = a ∧ M.prec a x = a) :
    TridendriformRing (AbelianHeap.Retract a) where
  succ x y := AbelianHeap.toRetract a
    (M.succ (AbelianHeap.ofRetract a x) (AbelianHeap.ofRetract a y))
  vee x y := AbelianHeap.toRetract a
    (M.vee (AbelianHeap.ofRetract a x) (AbelianHeap.ofRetract a y))
  prec x y := AbelianHeap.toRetract a
    (M.prec (AbelianHeap.ofRetract a x) (AbelianHeap.ofRetract a y))
  add_succ x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_add,
      M.bracket_succ, (ha (AbelianHeap.ofRetract a z)).2.1])
  succ_add x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_add,
      M.succ_bracket, (ha (AbelianHeap.ofRetract a x)).1])
  add_vee x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_add,
      M.bracket_vee, (ha (AbelianHeap.ofRetract a z)).2.2.2.1])
  vee_add x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_add,
      M.vee_bracket, (ha (AbelianHeap.ofRetract a x)).2.2.1])
  add_prec x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_add,
      M.bracket_prec, (ha (AbelianHeap.ofRetract a z)).2.2.2.2.2])
  prec_add x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_add,
      M.prec_bracket, (ha (AbelianHeap.ofRetract a x)).2.2.2.2.1])
  prec_prec_total x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_sub_add]
    exact M.prec_prec_total _ _ _)
  prec_succ_eq x y z := AbelianHeap.Retract.ext (M.prec_succ_eq _ _ _)
  succ_total_succ x y z := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_sub_add]
    exact M.succ_total_succ _ _ _)
  vee_succ_eq x y z := AbelianHeap.Retract.ext (M.vee_succ_eq _ _ _)
  vee_prec_eq x y z := AbelianHeap.Retract.ext (M.vee_prec_eq _ _ _)
  prec_vee_eq x y z := AbelianHeap.Retract.ext (M.prec_vee_eq _ _ _)
  vee_assoc x y z := AbelianHeap.Retract.ext (M.vee_assoc _ _ _)

end TridendriformRings

section NonDegenerateWitnesses

private def prodIntProjRB (x : RingTruss (ℤ × ℤ)) : RingTruss (ℤ × ℤ) :=
  RingTruss.ofRing (x.val.1, x.val.1)

private theorem prodIntOne_central (x : RingTruss (ℤ × ℤ)) :
    RingTruss.ofRing ((1, 1) : ℤ × ℤ) * x = x * RingTruss.ofRing ((1, 1) : ℤ × ℤ) :=
  RingTruss.ext (Prod.ext (mul_comm 1 x.val.1) (mul_comm 1 x.val.2))

private theorem isWeightedRotaBaxterOp_prodIntProjRB :
    IsWeightedRotaBaxterOp (RingTruss.ofRing ((1, 1) : ℤ × ℤ))
      prodIntOne_central prodIntProjRB := by
  refine ⟨fun a b c ↦ RingTruss.ext rfl, fun x y ↦ RingTruss.ext ?_⟩
  simp only [prodIntProjRB, RingTruss.val_bracket, RingTruss.val_mul]
  exact Prod.ext
    (by change x.val.1 * y.val.1 =
        x.val.1 * y.val.1 - 1 * x.val.1 * y.val.1 + x.val.1 * y.val.1; ring)
    (by change x.val.1 * y.val.1 =
        x.val.1 * y.val.1 - 1 * x.val.1 * y.val.1 + x.val.1 * y.val.1; ring)

private theorem prodIntProjRB_tridendriform_absorber (x : RingTruss (ℤ × ℤ)) :
    let M := isWeightedRotaBaxterOp_prodIntProjRB.toTridendriformTruss
    let a : RingTruss (ℤ × ℤ) := RingTruss.ofRing (0, 0)
    M.succ x a = a ∧ M.succ a x = a ∧ M.vee x a = a ∧ M.vee a x = a ∧
      M.prec x a = a ∧ M.prec a x = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact RingTruss.ext (Prod.ext
      (by simp [IsWeightedRotaBaxterOp.toTridendriformTruss, prodIntProjRB])
      (by simp [IsWeightedRotaBaxterOp.toTridendriformTruss, prodIntProjRB]))

/-- Concrete non-degenerate joint-hypothesis witness for `IsWeightedRotaBaxterOp`,
`WeightedRotaBaxterOp`, `IsTridendriformTrussOps`, `TridendriformTruss`,
`TridendriformTruss.toTridendriformRing`, `IsTridendriformRingOps`, `TridendriformRing`, and
`TridendriformRing.toTridendriformTruss`: on `RingTruss (ℤ × ℤ)` with central weight `(1, 1)`,
the projection `R(x, y) = (x, x)` is a non-zero, non-identity weighted Rota--Baxter operator
inducing a tridendriform truss with absorber `(0, 0)` whose three operations `succ`, `vee`, `prec`
are nonzero and pairwise distinct, and whose induced `TridendriformRing` on
`AbelianHeap.Retract (0, 0)` likewise has nonzero, pairwise distinct operations. -/
theorem exists_nontrivial_weightedRotaBaxterOp_and_tridendriform :
    ∃ (T : Type) (_ : Truss T) (w : T) (hw : ∀ x : T, w * x = x * w)
      (R : T → T) (hR : IsWeightedRotaBaxterOp w hw R) (a : T)
      (ha : ∀ x : T,
        hR.toTridendriformTruss.succ x a = a ∧
        hR.toTridendriformTruss.succ a x = a ∧
        hR.toTridendriformTruss.vee x a = a ∧
        hR.toTridendriformTruss.vee a x = a ∧
        hR.toTridendriformTruss.prec x a = a ∧
        hR.toTridendriformTruss.prec a x = a),
      (∃ x : T, R x ≠ a) ∧
      (∃ x : T, R x ≠ x) ∧
      (∃ x : T, w * x ≠ w) ∧
      Nonempty (WeightedRotaBaxterOp T w hw) ∧
      Nonempty (@TrussHom T T hR.toTridendriformTruss.subadjacentTruss ‹Truss T›) ∧
      IsTridendriformTrussOps hR.toTridendriformTruss.succ
        hR.toTridendriformTruss.vee hR.toTridendriformTruss.prec ∧
      (∃ x y : T,
        hR.toTridendriformTruss.succ x y ≠ a ∧
        hR.toTridendriformTruss.vee x y ≠ a ∧
        hR.toTridendriformTruss.prec x y ≠ a ∧
        hR.toTridendriformTruss.succ x y ≠ hR.toTridendriformTruss.vee x y ∧
        hR.toTridendriformTruss.succ x y ≠ hR.toTridendriformTruss.prec x y ∧
        hR.toTridendriformTruss.vee x y ≠ hR.toTridendriformTruss.prec x y ∧
        hR.toTridendriformTruss.subadjacentMul x y ≠ a) ∧
      let TR := hR.toTridendriformTruss.toTridendriformRing a ha
      IsTridendriformRingOps TR.succ TR.vee TR.prec ∧
      (∃ u v : AbelianHeap.Retract a,
        TR.succ u v ≠ 0 ∧ TR.vee u v ≠ 0 ∧ TR.prec u v ≠ 0 ∧
        TR.succ u v ≠ TR.vee u v ∧ TR.succ u v ≠ TR.prec u v ∧ TR.vee u v ≠ TR.prec u v) ∧
      let M' := TR.toTridendriformTruss
      IsTridendriformTrussOps M'.succ M'.vee M'.prec ∧
      (∃ p q : AdditiveHeap (AbelianHeap.Retract a),
        M'.succ p q ≠ .ofAdd 0 ∧ M'.vee p q ≠ .ofAdd 0 ∧ M'.prec p q ≠ .ofAdd 0) := by
  let a : RingTruss (ℤ × ℤ) := RingTruss.ofRing (0, 0)
  let x₀ : RingTruss (ℤ × ℤ) := RingTruss.ofRing (1, 2)
  let y₀ : RingTruss (ℤ × ℤ) := RingTruss.ofRing (3, 5)
  let u₀ : AbelianHeap.Retract a := AbelianHeap.toRetract a x₀
  let v₀ : AbelianHeap.Retract a := AbelianHeap.toRetract a y₀
  refine ⟨RingTruss (ℤ × ℤ), inferInstance, RingTruss.ofRing (1, 1), prodIntOne_central,
    prodIntProjRB, isWeightedRotaBaxterOp_prodIntProjRB, a, prodIntProjRB_tridendriform_absorber,
    ?_, ?_, ?_, ⟨isWeightedRotaBaxterOp_prodIntProjRB.toWeightedRotaBaxterOp⟩,
    ⟨isWeightedRotaBaxterOp_prodIntProjRB.subadjacentTrussHom⟩,
    isWeightedRotaBaxterOp_prodIntProjRB.toTridendriformTruss.isTridendriformTrussOps,
    ?_,
    (isWeightedRotaBaxterOp_prodIntProjRB.toTridendriformTruss.toTridendriformRing a
      prodIntProjRB_tridendriform_absorber).isTridendriformRingOps,
    ?_,
    (isWeightedRotaBaxterOp_prodIntProjRB.toTridendriformTruss.toTridendriformRing a
      prodIntProjRB_tridendriform_absorber).toTridendriformTruss.isTridendriformTrussOps,
    ?_⟩
  · refine ⟨RingTruss.ofRing (1, 0), fun h ↦ ?_⟩
    have hv := congrArg RingTruss.val h
    revert hv; decide
  · refine ⟨RingTruss.ofRing (0, 1), fun h ↦ ?_⟩
    have hv := congrArg RingTruss.val h
    revert hv; decide
  · refine ⟨RingTruss.ofRing (2, 0), fun h ↦ ?_⟩
    have hv := congrArg RingTruss.val h
    revert hv; decide
  · refine ⟨x₀, y₀, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      fun h ↦ ?_⟩ <;>
      · have hv := congrArg RingTruss.val h
        revert hv; decide
  · refine ⟨u₀, v₀, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      · have hv := congrArg (fun z : AbelianHeap.Retract a ↦ (AbelianHeap.ofRetract a z).val) h
        revert hv; decide
  · refine ⟨AdditiveHeap.ofAdd u₀, AdditiveHeap.ofAdd v₀, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      · have hv := congrArg
          (fun z : AdditiveHeap (AbelianHeap.Retract a) ↦ (AbelianHeap.ofRetract a z.val).val) h
        revert hv; decide

end NonDegenerateWitnesses

end Papers.arxiv_2504_19293
