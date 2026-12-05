module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, Jonas Hofer, Christian
   Sattler, "A Note About Models of Synthetic Algebraic Geometry", arXiv:2512.06025,
   https://arxiv.org/abs/2512.06025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06025.Defs
public import Papers.arxiv_2512_06025.TermModels
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Section 1 Obstructions: Naive Polynomial Presheaves vs. Homotopy Quotients

This module formalizes Section 1 (including Subsections 1.1 and 1.2) of Coquand–Höfer–Sattler,
*A Note About Models of Synthetic Algebraic Geometry* (`arXiv:2512.06025`), under standard Lean
axioms.

Given a commutative base ring `k`, we define the naive constant polynomial presheaf
`naivePolyPresheaf k` sending `L` to `Δ(L[X])` together with its `CubicalPresheafRing` structure,
base-ring map `ringToNaivePoly k : R ⟶ P`, and indeterminate `naivePolyX k : 1 ⟶ P`. We then
establish:

1. **Subsection 1.1 (Levelwise Problem)**:
   - `evalRingExpr` and `strict_cubicalRing_factorization`: evaluation of the free ring-term
     syntax `RingExpr L` into any strict cubical ring factors strictly through `L[X]`.
   - `not_isStrictCubicalRing_termNerve` and `no_strict_eval_factorization_termNerve`: in the Kan
     h-set `termNervePresheaf`, ring equations hold only up to path and syntactic evaluation fails
     to factor strictly through `L[X]`.
   - `polyCanonicalExpr` and `levelwise_kan_hset_factorization`: when `L` has decidable equality,
     the canonical degree-ordered polynomial representation (`l_0 + ⋯ + l_n X^n` with `l_n ≠ 0`
     for nonzero polynomials) yields a well-defined `CubicalRingHom` `Δ(L[X]) ⟶ A` into any Kan
     h-set cubical ring `A`, commuting with restriction along `f : L ⟶ M` up to cubical homotopy.
2. **Subsection 1.2 (Strict Coherence Obstruction)**:
   - `strict_coherence_counterexample`: even over a nontrivial decidable base ring, the canonical
     levelwise maps into `termNervePresheaf` fail to commute strictly with restriction.
   - `naivePoly_not_initial_presheafRing` (with field and `ℤ` specializations
     `naivePoly_not_initial_over_field` and `naivePoly_not_initial_over_int`): over any nontrivial
     commutative ring `k`, there exists **no** strictly natural `CubicalPresheafRingHom` from
     `P(L) = Δ(L[X])` to the Kan h-set presheaf ring `termNervePresheafRing k` extending
     `ringToTermNerve k` up to path and sending `X` to `varXGlobal k` up to path.

## Source correspondence

* `note.tex`, Section 1 (`lines 157–226`, `arXiv:2512.06025`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2512_06025

open CategoryTheory Opposite

/-! ### 1. The Naive Constant Polynomial Presheaf `P(L) = Δ(L[X])` -/

/-- Set-valued functor sending a finitely presented `k`-algebra `L` to `Polynomial L.obj`. -/
noncomputable abbrev naivePolySetFunctor (k : Type u) [CommRing k] : FpCommAlgCat k ⥤ Type u where
  obj L := Polynomial L.obj
  map f := TypeCat.ofHom (Polynomial.map f.hom.hom.toRingHom)
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Polynomial.map_id
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact (Polynomial.map_map f.hom.hom.toRingHom g.hom.hom.toRingHom p).symm

/-- The naive polynomial cubical presheaf `P(L) = Δ(L[X])`. -/
noncomputable abbrev naivePolyPresheaf (k : Type u) [CommRing k] : CubicalPresheaf k :=
  constPresheaf (naivePolySetFunctor k)

lemma naivePolyPresheaf_obj (k : Type u) [CommRing k] (L : FpCommAlgCat k) :
    (naivePolyPresheaf k).obj L = CubeSet.const.obj (Polynomial L.obj) := by rfl

/-- Constant cubical ring object associated to an ordinary commutative ring `R`. -/
@[expose] def constCubicalRingObj (R : Type u) [CommRing R] :
    CubicalRingObj (CubeSet.const.obj R) where
  zero := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (0 : R) }
  one := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (1 : R) }
  add := { app := fun _ ↦ TypeCat.ofHom fun (p : Fin 2 → R) ↦ p 0 + p 1 }
  neg := { app := fun _ ↦ TypeCat.ofHom fun (x : R) ↦ -x }
  mul := { app := fun _ ↦ TypeCat.ofHom fun (p : Fin 2 → R) ↦ p 0 * p 1 }
  add_assoc (x y z : R) := ⟨constPathOfEq (add_assoc x y z)⟩
  zero_add (x : R) := ⟨constPathOfEq (zero_add x)⟩
  add_comm (x y : R) := ⟨constPathOfEq (add_comm x y)⟩
  neg_add_cancel (x : R) := ⟨constPathOfEq (neg_add_cancel x)⟩
  mul_assoc (x y z : R) := ⟨constPathOfEq (mul_assoc x y z)⟩
  one_mul (x : R) := ⟨constPathOfEq (one_mul x)⟩
  mul_comm (x y : R) := ⟨constPathOfEq (mul_comm x y)⟩
  left_distrib (x y z : R) := ⟨constPathOfEq (left_distrib x y z)⟩

lemma constCubicalRingObj_addPt {R : Type u} [CommRing R] (x y : R) :
    (constCubicalRingObj R).addPt x y = x + y := by rfl

lemma constCubicalRingObj_negPt {R : Type u} [CommRing R] (x : R) :
    (constCubicalRingObj R).negPt x = -x := by rfl

lemma constCubicalRingObj_mulPt {R : Type u} [CommRing R] (x y : R) :
    (constCubicalRingObj R).mulPt x y = x * y := by rfl

/-- Strict cubical presheaf ring structure on `naivePolyPresheaf k`. -/
noncomputable def naivePolyStrictRing (k : Type u) [CommRing k] :
    StrictCubicalPresheafRing (naivePolyPresheaf k) where
  toCubicalPresheafRing :=
    { level := fun L ↦ constCubicalRingObj (Polynomial L.obj)
      zero_nat := fun f ↦ by ext _ _; exact Polynomial.map_zero f.hom.hom.toRingHom
      one_nat := fun f ↦ by ext _ _; exact Polynomial.map_one f.hom.hom.toRingHom
      add_nat := fun f ↦ by
        ext _ (p : Fin 2 → Polynomial _)
        exact (Polynomial.map_add f.hom.hom.toRingHom).symm
      neg_nat := fun f ↦ by
        ext _ (p : Polynomial _)
        exact (Polynomial.map_neg f.hom.hom.toRingHom).symm
      mul_nat := fun f ↦ by
        ext _ (p : Fin 2 → Polynomial _)
        exact (Polynomial.map_mul f.hom.hom.toRingHom).symm }
  levelStrict L :=
    { add_assoc := fun (x y z : Polynomial L.obj) ↦ add_assoc x y z
      zero_add := fun (x : Polynomial L.obj) ↦ zero_add x
      add_comm := fun (x y : Polynomial L.obj) ↦ add_comm x y
      neg_add_cancel := fun (x : Polynomial L.obj) ↦ neg_add_cancel x
      mul_assoc := fun (x y z : Polynomial L.obj) ↦ mul_assoc x y z
      one_mul := fun (x : Polynomial L.obj) ↦ one_mul x
      mul_comm := fun (x y : Polynomial L.obj) ↦ mul_comm x y
      left_distrib := fun (x y z : Polynomial L.obj) ↦ left_distrib x y z }

/-- Cubical presheaf ring structure on `naivePolyPresheaf k`. -/
noncomputable def naivePolyRing (k : Type u) [CommRing k] :
    CubicalPresheafRing (naivePolyPresheaf k) :=
  (naivePolyStrictRing k).toCubicalPresheafRing

/-- Canonical base-ring morphism `R ⟶ P` sending `l : L` to `Polynomial.C l`. -/
noncomputable def ringToNaivePoly (k : Type u) [CommRing k] :
    CubicalPresheafRingHom (ringPresheafRing k) (naivePolyRing k) where
  toNatTrans :=
    { app := fun L ↦ { app := fun _ ↦ TypeCat.ofHom (Polynomial.C : L.obj → Polynomial L.obj) }
      naturality := fun _ _ f ↦ by
        ext m l
        exact (Polynomial.map_C f.hom.hom.toRingHom).symm }
  map_zero _ := ⟨constPathOfEq Polynomial.C_0⟩
  map_one _ := ⟨constPathOfEq Polynomial.C_1⟩
  map_add L (x y : L.obj) := ⟨constPathOfEq (map_add Polynomial.C x y)⟩
  map_neg L (x : L.obj) := ⟨constPathOfEq (map_neg Polynomial.C x)⟩
  map_mul L (x y : L.obj) := ⟨constPathOfEq (map_mul Polynomial.C x y)⟩

/-- Distinguished indeterminate global section `X : 1 ⟶ P` of `naivePolyPresheaf k`. -/
noncomputable def naivePolyX (k : Type u) [CommRing k] :
    ptPresheaf k ⟶ naivePolyPresheaf k where
  app L := { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (Polynomial.X : Polynomial L.obj) }
  naturality _ _ f := by
    ext m _
    exact (Polynomial.map_X f.hom.hom.toRingHom).symm

/-! ### 2. Subsection 1.1: Levelwise Evaluation, Strict vs. Weak Rings, and Decidable Equality -/

/-- Evaluate a syntactic `RingExpr L` on `0`-cubes of any `CubicalRingObj A` given a constant map
`u₀ : L → A₀` and an element `a₀ : A₀` interpreting `X`. -/
@[expose] def evalRingExpr {L : Type u} {A : CubeSet.{u}} (RA : CubicalRingObj A)
    (u₀ : L → A.obj (op (Cube.mk 0))) (a₀ : A.obj (op (Cube.mk 0))) :
    RingExpr L → A.obj (op (Cube.mk 0))
  | .const l => u₀ l
  | .varX => a₀
  | .zero => RA.zeroPt
  | .one => RA.onePt
  | .add t₁ t₂ => RA.addPt (evalRingExpr RA u₀ a₀ t₁) (evalRingExpr RA u₀ a₀ t₂)
  | .neg t => RA.negPt (evalRingExpr RA u₀ a₀ t)
  | .mul t₁ t₂ => RA.mulPt (evalRingExpr RA u₀ a₀ t₁) (evalRingExpr RA u₀ a₀ t₂)

/-- **Subsection 1.1 (Strict Case)**: If `RA` is a strict cubical ring (`IsStrictCubicalRing RA`)
and `u₀ : L → A₀` strictly preserves ring operations, then `evalRingExpr RA u₀ a₀` factors strictly
through `RingExpr.eval : RingExpr L → Polynomial L` via a cubical ring morphism `Δ(L[X]) ⟶ A`. -/
theorem strict_cubicalRing_factorization {L : Type u} [CommRing L] {A : CubeSet.{u}}
    (RA : CubicalRingObj A) (hRA : IsStrictCubicalRing RA)
    (u₀ : L → A.obj (op (Cube.mk 0)))
    (hu_zero : u₀ 0 = RA.zeroPt) (hu_one : u₀ 1 = RA.onePt)
    (hu_add : ∀ x y, u₀ (x + y) = RA.addPt (u₀ x) (u₀ y))
    (hu_mul : ∀ x y, u₀ (x * y) = RA.mulPt (u₀ x) (u₀ y))
    (a₀ : A.obj (op (Cube.mk 0))) :
    ∃ v : CubicalRingHom (constCubicalRingObj (Polynomial L)) RA,
      (∀ t : RingExpr L, v.toHom.app (op (Cube.mk 0)) t.eval = evalRingExpr RA u₀ a₀ t) ∧
      (∀ l : L, v.toHom.app (op (Cube.mk 0)) (Polynomial.C l) = u₀ l) ∧
      v.toHom.app (op (Cube.mk 0)) Polynomial.X = a₀ := by
  let _ : CommRing (A.obj (op (Cube.mk 0))) := hRA.toCommRing
  let uHom : L →+* A.obj (op (Cube.mk 0)) :=
    { toFun := u₀
      map_one' := hu_one
      map_mul' := hu_mul
      map_zero' := hu_zero
      map_add' := hu_add }
  let v₀ : Polynomial L →+* A.obj (op (Cube.mk 0)) := Polynomial.eval₂RingHom uHom a₀
  have hv_neg : ∀ p : Polynomial L, v₀ (-p) = RA.negPt (v₀ p) := fun p ↦ v₀.map_neg p
  refine ⟨{
    toHom := constCubeHom v₀
    map_zero := ⟨by
      have h : (constCubeHom v₀).app (op (Cube.mk 0)) (0 : Polynomial L) = RA.zeroPt := by
        rw [constCubeHom_app_zero]; exact v₀.map_zero
      exact h ▸ CubeSet.Path.refl A RA.zeroPt⟩
    map_one := ⟨by
      have h : (constCubeHom v₀).app (op (Cube.mk 0)) (1 : Polynomial L) = RA.onePt := by
        rw [constCubeHom_app_zero]; exact v₀.map_one
      exact h ▸ CubeSet.Path.refl A RA.onePt⟩
    map_add := fun (p q : Polynomial L) ↦ ⟨by
      have h : (constCubeHom v₀).app (op (Cube.mk 0)) (p + q) =
          RA.addPt ((constCubeHom v₀).app (op (Cube.mk 0)) p)
            ((constCubeHom v₀).app (op (Cube.mk 0)) q) := by
        simp only [constCubeHom_app_zero]; exact v₀.map_add p q
      exact h ▸ CubeSet.Path.refl A _⟩
    map_neg := fun (p : Polynomial L) ↦ ⟨by
      have h : (constCubeHom v₀).app (op (Cube.mk 0)) (-p) =
          RA.negPt ((constCubeHom v₀).app (op (Cube.mk 0)) p) := by
        simp only [constCubeHom_app_zero]; exact hv_neg p
      exact h ▸ CubeSet.Path.refl A _⟩
    map_mul := fun (p q : Polynomial L) ↦ ⟨by
      have h : (constCubeHom v₀).app (op (Cube.mk 0)) (p * q) =
          RA.mulPt ((constCubeHom v₀).app (op (Cube.mk 0)) p)
            ((constCubeHom v₀).app (op (Cube.mk 0)) q) := by
        simp only [constCubeHom_app_zero]; exact v₀.map_mul p q
      exact h ▸ CubeSet.Path.refl A _⟩ }, ?_, ?_, ?_⟩
  · intro t
    rw [constCubeHom_app_zero]
    induction t with
    | const l => exact Polynomial.eval₂_C uHom a₀
    | varX => exact Polynomial.eval₂_X uHom a₀
    | zero => exact v₀.map_zero
    | one => exact v₀.map_one
    | add t₁ t₂ ih₁ ih₂ => exact (v₀.map_add t₁.eval t₂.eval).trans (congrArg₂ RA.addPt ih₁ ih₂)
    | neg t ih => exact (v₀.map_neg t.eval).trans (congrArg RA.negPt ih)
    | mul t₁ t₂ ih₁ ih₂ => exact (v₀.map_mul t₁.eval t₂.eval).trans (congrArg₂ RA.mulPt ih₁ ih₂)
  · intro l
    rw [constCubeHom_app_zero]
    exact Polynomial.eval₂_C uHom a₀
  · rw [constCubeHom_app_zero]
    exact Polynomial.eval₂_X uHom a₀

/-- The Kan h-set ring `termNervePresheafRing k` is **not** a strict cubical ring at any stage `L`
(`0 + 0` is syntactically `RingExpr.add .zero .zero ≠ RingExpr.zero`). -/
theorem not_isStrictCubicalRing_termNerve {k : Type u} [CommRing k] (L : FpCommAlgCat k) :
    ¬ IsStrictCubicalRing ((termNervePresheafRing k).level L) := by
  intro hS
  have h : RingExpr.add (RingExpr.zero : RingExpr L.obj) RingExpr.zero = RingExpr.zero :=
    congrArg (fun c ↦ c.toFun Fin.elim0)
      (hS.zero_add ((termNervePresheafRing k).level L).zeroPt)
  cases h

/-- Syntactic evaluation `RingExpr L → termNervePresheaf` does **not** factor strictly through
`RingExpr.eval : RingExpr L → Polynomial L`. -/
theorem no_strict_eval_factorization_termNerve {k : Type u} [CommRing k] (L : FpCommAlgCat k) :
    ¬ ∃ f : Polynomial L.obj → ((termNervePresheaf k).obj L).obj (op (Cube.mk 0)),
      ∀ t : RingExpr L.obj,
        f t.eval = evalRingExpr ((termNervePresheafRing k).level L)
          (fun l ↦ termConstCell 0 (RingExpr.const l)) (termConstCell 0 RingExpr.varX) t := by
  rintro ⟨f, hf⟩
  have h1 := hf RingExpr.zero
  have h2 := hf (RingExpr.add RingExpr.zero RingExpr.zero)
  have heval : (RingExpr.add RingExpr.zero RingExpr.zero : RingExpr L.obj).eval =
      (RingExpr.zero : RingExpr L.obj).eval := by simp
  rw [heval, h1] at h2
  have h3 : (RingExpr.zero : RingExpr L.obj) = RingExpr.add RingExpr.zero RingExpr.zero :=
    congrArg (fun c ↦ c.toFun Fin.elim0) h2
  cases h3

private def powVarX (L : Type u) : ℕ → RingExpr L
  | 0 => .one
  | n + 1 => .mul (powVarX L n) .varX

private lemma powVarX_eval {L : Type u} [CommRing L] (n : ℕ) :
    (powVarX L n).eval = Polynomial.X ^ n := by
  induction n with
  | zero => simp [powVarX]
  | succ n ih => simp [powVarX, ih, pow_succ]

private noncomputable def polyPrefixExpr {L : Type u} [CommRing L] (p : Polynomial L) :
    ℕ → RingExpr L
  | 0 => .const (p.coeff 0)
  | n + 1 => .add (polyPrefixExpr p n) (.mul (.const (p.coeff (n + 1))) (powVarX L (n + 1)))

private lemma polyPrefixExpr_eval {L : Type u} [CommRing L] (p : Polynomial L) (n : ℕ) :
    (polyPrefixExpr p n).eval =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  induction n with
  | zero => simp [polyPrefixExpr]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp [polyPrefixExpr, ih, powVarX_eval]

/-- Canonical syntactic representation `l_0 + l_1 X + ⋯ + l_n X^n` (`n = p.natDegree`, with
`l_n ≠ 0` when `p ≠ 0`) of a polynomial `p : Polynomial L` over a ring with decidable equality. -/
noncomputable def polyCanonicalExpr {L : Type u} [CommRing L] [DecidableEq L]
    (p : Polynomial L) : RingExpr L :=
  if p = 0 then .zero else polyPrefixExpr p p.natDegree

/-- `polyCanonicalExpr p` evaluates to `p` in `Polynomial L`, and for `p ≠ 0` its top coefficient
`p.coeff p.natDegree` is nonzero. -/
theorem polyCanonicalExpr_eval {L : Type u} [CommRing L] [DecidableEq L] (p : Polynomial L) :
    (polyCanonicalExpr p).eval = p ∧ (p ≠ 0 → p.coeff p.natDegree ≠ 0) := by
  refine ⟨?_, fun hp ↦ Polynomial.leadingCoeff_ne_zero.mpr hp⟩
  dsimp [polyCanonicalExpr]
  split_ifs with hp
  · subst hp; exact RingExpr.eval_zero
  · rw [polyPrefixExpr_eval]
    exact (Polynomial.as_sum_range_C_mul_X_pow p).symm

private noncomputable def quotBaseRingHom {L : Type u} [CommRing L] {A : CubeSet.{u}}
    [CubeSet.IsKan A] (RA : CubicalRingObj A)
    (u : CubicalRingHom (constCubicalRingObj L) RA) :
    let _ : CommRing (Quotient (pathSetoid A)) := RA.pathQuotientCommRing
    L →+* Quotient (pathSetoid A) :=
  let _ : CommRing (Quotient (pathSetoid A)) := RA.pathQuotientCommRing
  { toFun := fun l ↦ Quotient.mk (pathSetoid A) (u.toHom.app (op (Cube.mk 0)) l)
    map_one' := Quotient.sound u.map_one
    map_mul' := fun (x y : L) ↦ Quotient.sound (u.map_mul x y)
    map_zero' := Quotient.sound u.map_zero
    map_add' := fun (x y : L) ↦ Quotient.sound (u.map_add x y) }

private lemma quotient_evalRingExpr_eq {L : Type u} [CommRing L] {A : CubeSet.{u}}
    [CubeSet.IsKan A] (RA : CubicalRingObj A)
    (u : CubicalRingHom (constCubicalRingObj L) RA) (a₀ : A.obj (op (Cube.mk 0)))
    (t : RingExpr L) :
    let _ : CommRing (Quotient (pathSetoid A)) := RA.pathQuotientCommRing
    Quotient.mk (pathSetoid A)
        (evalRingExpr (L := L) RA (fun l ↦ u.toHom.app (op (Cube.mk 0)) l) a₀ t) =
      Polynomial.eval₂ (quotBaseRingHom RA u) (Quotient.mk (pathSetoid A) a₀) t.eval := by
  let _ : CommRing (Quotient (pathSetoid A)) := RA.pathQuotientCommRing
  induction t with
  | const l =>
    exact (Polynomial.eval₂_C (quotBaseRingHom RA u) (Quotient.mk (pathSetoid A) a₀)).symm
  | varX =>
    exact (Polynomial.eval₂_X (quotBaseRingHom RA u) (Quotient.mk (pathSetoid A) a₀)).symm
  | zero =>
    exact (Polynomial.eval₂_zero (quotBaseRingHom RA u) (Quotient.mk (pathSetoid A) a₀)).symm
  | one =>
    exact (Polynomial.eval₂_one (quotBaseRingHom RA u) (Quotient.mk (pathSetoid A) a₀)).symm
  | add t₁ t₂ ih₁ ih₂ =>
    change Quotient.mk (pathSetoid A) _ + Quotient.mk (pathSetoid A) _ = _
    rw [ih₁, ih₂, ← Polynomial.eval₂_add]
    rfl
  | neg t ih =>
    change -Quotient.mk (pathSetoid A) _ = _
    rw [ih, ← Polynomial.eval₂_neg]
    rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    change Quotient.mk (pathSetoid A) _ * Quotient.mk (pathSetoid A) _ = _
    rw [ih₁, ih₂, ← Polynomial.eval₂_mul]
    rfl

private lemma evalRingExpr_path_of_eval_eq {L : Type u} [CommRing L] {A : CubeSet.{u}}
    [CubeSet.IsKan A] (RA : CubicalRingObj A)
    (u : CubicalRingHom (constCubicalRingObj L) RA) (a₀ : A.obj (op (Cube.mk 0)))
    {t₁ t₂ : RingExpr L} (h : t₁.eval = t₂.eval) :
    Nonempty (CubeSet.Path A
      (evalRingExpr (L := L) RA (fun l ↦ u.toHom.app (op (Cube.mk 0)) l) a₀ t₁)
      (evalRingExpr (L := L) RA (fun l ↦ u.toHom.app (op (Cube.mk 0)) l) a₀ t₂)) := by
  rw [← pathSetoid_r_iff, ← Quotient.eq]
  let _ : CommRing (Quotient (pathSetoid A)) := RA.pathQuotientCommRing
  exact (quotient_evalRingExpr_eq RA u a₀ t₁).trans
    ((congrArg _ h).trans (quotient_evalRingExpr_eq RA u a₀ t₂).symm)

/-- Canonical levelwise cubical ring morphism `Δ(L[X]) ⟶ A` when `[DecidableEq L]` holds. -/
noncomputable def decidablePolyRingHom {L : Type u} [CommRing L] [DecidableEq L]
    {A : CubeSet.{u}} [CubeSet.IsKan A] (RA : CubicalRingObj A)
    (u : CubicalRingHom (constCubicalRingObj L) RA) (a₀ : A.obj (op (Cube.mk 0))) :
    CubicalRingHom (constCubicalRingObj (Polynomial L)) RA where
  toHom := constCubeHom fun p ↦
    evalRingExpr (L := L) RA (fun l ↦ u.toHom.app (op (Cube.mk 0)) l) a₀ (polyCanonicalExpr p)
  map_zero := by
    simp only [constCubeHom_app_zero]
    exact evalRingExpr_path_of_eval_eq RA u a₀ (t₂ := .zero) (polyCanonicalExpr_eval 0).1
  map_one := by
    simp only [constCubeHom_app_zero]
    exact evalRingExpr_path_of_eval_eq RA u a₀ (t₂ := .one) (polyCanonicalExpr_eval 1).1
  map_add (p q : Polynomial L) := by
    have hadd : (constCubicalRingObj (Polynomial L)).addPt p q = p + q := rfl
    rw [constCubeHom_app_zero, hadd, constCubeHom_app_zero, constCubeHom_app_zero]
    exact evalRingExpr_path_of_eval_eq RA u a₀
      (t₂ := .add (polyCanonicalExpr p) (polyCanonicalExpr q))
      (by simp [(polyCanonicalExpr_eval _).1])
  map_neg (p : Polynomial L) := by
    have hneg : (constCubicalRingObj (Polynomial L)).negPt p = -p := rfl
    rw [constCubeHom_app_zero, hneg, constCubeHom_app_zero]
    exact evalRingExpr_path_of_eval_eq RA u a₀ (t₂ := .neg (polyCanonicalExpr p))
      (by simp [(polyCanonicalExpr_eval _).1])
  map_mul (p q : Polynomial L) := by
    have hmul : (constCubicalRingObj (Polynomial L)).mulPt p q = p * q := rfl
    rw [constCubeHom_app_zero, hmul, constCubeHom_app_zero, constCubeHom_app_zero]
    exact evalRingExpr_path_of_eval_eq RA u a₀
      (t₂ := .mul (polyCanonicalExpr p) (polyCanonicalExpr q))
      (by simp [(polyCanonicalExpr_eval _).1])

/-- **Subsection 1.1 & 1.2 (Decidable Levelwise Solution & Homotopy Commutation)**:
When `L` has decidable equality, `decidablePolyRingHom` solves the levelwise universal problem
into any Kan cubical ring `A` up to cubical homotopy, and for any morphism `f : L ⟶ M` between
finitely presented `k`-algebras with decidable equality and any `CubicalPresheafRing` `(A, RA)`
with `u : R ⟶ A` and `a : 1 ⟶ A`, the levelwise maps commute with restriction up to cubical
`Homotopy`. -/
theorem levelwise_kan_hset_factorization {k : Type u} [CommRing k]
    {A : CubicalPresheaf k} [∀ N, CubeSet.IsKan (A.obj N)]
    (RA : CubicalPresheafRing A)
    (u : CubicalPresheafRingHom (ringPresheafRing k) RA)
    (a : ptPresheaf k ⟶ A)
    {L M : FpCommAlgCat k} [DecidableEq L.obj] [DecidableEq M.obj] (f : L ⟶ M) :
    let vL := decidablePolyRingHom (L := L.obj) (RA.level L) (u.level L)
      ((a.app L).app (op (Cube.mk 0)) PUnit.unit)
    let vM := decidablePolyRingHom (L := M.obj) (RA.level M) (u.level M)
      ((a.app M).app (op (Cube.mk 0)) PUnit.unit)
    (∀ t : RingExpr L.obj, Nonempty (CubeSet.Path (A.obj L)
      (vL.toHom.app (op (Cube.mk 0)) t.eval)
      (evalRingExpr (L := L.obj) (RA.level L)
        (fun l ↦ (u.toNatTrans.app L).app (op (Cube.mk 0)) l)
        ((a.app L).app (op (Cube.mk 0)) PUnit.unit) t))) ∧
    Nonempty (CubeSet.Homotopy (vL.toHom ≫ A.map f)
      ((naivePolyPresheaf k).map f ≫ vM.toHom)) := by
  intro vL vM
  let uL : L.obj → (A.obj L).obj (op (Cube.mk 0)) :=
    fun l ↦ (u.toNatTrans.app L).app (op (Cube.mk 0)) l
  let aL : (A.obj L).obj (op (Cube.mk 0)) := ((a.app L).app (op (Cube.mk 0)) PUnit.unit)
  let uM : M.obj → (A.obj M).obj (op (Cube.mk 0)) :=
    fun m ↦ (u.toNatTrans.app M).app (op (Cube.mk 0)) m
  let aM : (A.obj M).obj (op (Cube.mk 0)) := ((a.app M).app (op (Cube.mk 0)) PUnit.unit)
  refine ⟨fun t ↦ ?_, ⟨constHomotopyOfPath fun (p : Polynomial L.obj) ↦ Classical.choice ?_⟩⟩
  · have huL : (u.level L).toHom = u.toNatTrans.app L := rfl
    simp only [vL, decidablePolyRingHom, constCubeHom_app_zero, ← huL]
    exact evalRingExpr_path_of_eval_eq (RA.level L) (u.level L) aL
      (polyCanonicalExpr_eval t.eval).1
  · have hnat_eval : ∀ t : RingExpr L.obj,
        (A.map f).app (op (Cube.mk 0)) (evalRingExpr (L := L.obj) (RA.level L) uL aL t) =
        evalRingExpr (L := M.obj) (RA.level M) uM aM (t.map f.hom.hom) := by
      intro t
      induction t with
      | const l =>
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (u.toNatTrans.naturality f) (op (Cube.mk 0))) l).symm
      | varX =>
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (a.naturality f) (op (Cube.mk 0))) PUnit.unit).symm
      | zero =>
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (RA.zero_nat f) (op (Cube.mk 0))) PUnit.unit
      | one =>
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (RA.one_nat f) (op (Cube.mk 0))) PUnit.unit
      | add t₁ t₂ ih₁ ih₂ =>
        have hadd := ConcreteCategory.congr_hom
          (NatTrans.congr_app (RA.add_nat f) (op (Cube.mk 0)))
          (pairCube (evalRingExpr (L := L.obj) (RA.level L) uL aL t₁)
            (evalRingExpr (L := L.obj) (RA.level L) uL aL t₂))
        dsimp only [types_comp_apply] at hadd
        have hp : (powerMap 2 (A.map f)).app (op (Cube.mk 0))
            (pairCube (evalRingExpr (L := L.obj) (RA.level L) uL aL t₁)
              (evalRingExpr (L := L.obj) (RA.level L) uL aL t₂)) =
            pairCube ((A.map f).app (op (Cube.mk 0))
              (evalRingExpr (L := L.obj) (RA.level L) uL aL t₁))
              ((A.map f).app (op (Cube.mk 0))
                (evalRingExpr (L := L.obj) (RA.level L) uL aL t₂)) := by
          ext i; fin_cases i <;> rfl
        exact hadd.symm.trans ((congrArg ((RA.level M).add.app _) hp).trans
          (congrArg₂ (RA.level M).addPt ih₁ ih₂))
      | neg t ih =>
        have hneg := ConcreteCategory.congr_hom
          (NatTrans.congr_app (RA.neg_nat f) (op (Cube.mk 0)))
          (evalRingExpr (L := L.obj) (RA.level L) uL aL t)
        dsimp only [types_comp_apply] at hneg
        exact hneg.symm.trans (congrArg (RA.level M).negPt ih)
      | mul t₁ t₂ ih₁ ih₂ =>
        have hmul := ConcreteCategory.congr_hom
          (NatTrans.congr_app (RA.mul_nat f) (op (Cube.mk 0)))
          (pairCube (evalRingExpr (L := L.obj) (RA.level L) uL aL t₁)
            (evalRingExpr (L := L.obj) (RA.level L) uL aL t₂))
        dsimp only [types_comp_apply] at hmul
        have hp : (powerMap 2 (A.map f)).app (op (Cube.mk 0))
            (pairCube (evalRingExpr (L := L.obj) (RA.level L) uL aL t₁)
              (evalRingExpr (L := L.obj) (RA.level L) uL aL t₂)) =
            pairCube ((A.map f).app (op (Cube.mk 0))
              (evalRingExpr (L := L.obj) (RA.level L) uL aL t₁))
              ((A.map f).app (op (Cube.mk 0))
                (evalRingExpr (L := L.obj) (RA.level L) uL aL t₂)) := by
          ext i; fin_cases i <;> rfl
        exact hmul.symm.trans ((congrArg ((RA.level M).mul.app _) hp).trans
          (congrArg₂ (RA.level M).mulPt ih₁ ih₂))
    have hvLp : vL.toHom.app (op (Cube.mk 0)) p =
        evalRingExpr (L := L.obj) (RA.level L) uL aL (polyCanonicalExpr p) :=
      constCubeHom_app_zero _ p
    have hvMp : vM.toHom.app (op (Cube.mk 0)) (Polynomial.map f.hom.hom.toRingHom p) =
        evalRingExpr (L := M.obj) (RA.level M) uM aM
          (polyCanonicalExpr (Polynomial.map f.hom.hom.toRingHom p)) :=
      constCubeHom_app_zero _ (Polynomial.map f.hom.hom.toRingHom p)
    change Nonempty (CubeSet.Path (A.obj M)
      ((A.map f).app (op (Cube.mk 0)) (vL.toHom.app (op (Cube.mk 0)) p))
      (vM.toHom.app (op (Cube.mk 0)) (Polynomial.map f.hom.hom.toRingHom p)))
    rw [hvLp, hvMp, hnat_eval (polyCanonicalExpr p)]
    refine evalRingExpr_path_of_eval_eq (RA.level M) (u.level M) aM ?_
    exact (RingExpr.eval_map f.hom.hom.toRingHom (polyCanonicalExpr p)).trans
      ((congrArg (Polynomial.map f.hom.hom.toRingHom) (polyCanonicalExpr_eval p).1).trans
        (polyCanonicalExpr_eval (Polynomial.map f.hom.hom.toRingHom p)).1.symm)

/-! ### 3. Subsection 1.2: Strict Coherence Counterexample and General Impossibility Theorem -/

/-- Even over a nontrivial commutative ring `k` with decidable equality, the canonical normal-form
factorization `decidablePolyRingHom` into `termNervePresheafRing k` fails to commute **strictly**
with the evaluation morphism `k[Y] → k` sending `Y ↦ 0`. -/
theorem strict_coherence_counterexample (k : Type u) [CommRing k] [Nontrivial k]
    [DecidableEq k] :
    let K₀ : FpCommAlgCat k := FpCommAlgCat.of k k
    let L₁ : FpCommAlgCat k := FpCommAlgCat.of k (Polynomial k)
    let f₀ : L₁ ⟶ K₀ := FpCommAlgCat.ofHom (Polynomial.aeval (0 : k))
    let vK := @decidablePolyRingHom k _ ‹DecidableEq k› _ _
      ((termNervePresheafRing k).level K₀) ((ringToTermNerve k).level K₀)
      (((varXGlobal k).app K₀).app (op (Cube.mk 0)) PUnit.unit)
    let vL := @decidablePolyRingHom (Polynomial k) _ (inferInstanceAs (DecidableEq (Polynomial k)))
      _ _ ((termNervePresheafRing k).level L₁) ((ringToTermNerve k).level L₁)
      (((varXGlobal k).app L₁).app (op (Cube.mk 0)) PUnit.unit)
    vL.toHom ≫ (termNervePresheaf k).map f₀ ≠
      (naivePolyPresheaf k).map f₀ ≫ vK.toHom := by
  intro K₀ L₁ f₀ vK vL heq
  let g₀ : Polynomial k →ₐ[k] k := Polynomial.aeval (0 : k)
  have hg₀_X : g₀.toRingHom Polynomial.X = 0 := Polynomial.aeval_X (0 : k)
  let p : Polynomial (Polynomial k) := Polynomial.C (Polynomial.X : Polynomial k)
  have hp_ne : p ≠ 0 := by
    intro h
    have hx : (Polynomial.X : Polynomial k) = 0 := Polynomial.C_eq_zero.mp h
    exact Polynomial.X_ne_zero hx
  have hfp : Polynomial.map g₀.toRingHom p = (0 : Polynomial k) := by
    dsimp only [p]
    rw [Polynomial.map_C, hg₀_X, Polynomial.C_0]
  have hval : (((termNervePresheaf k).map f₀).app (op (Cube.mk 0))
      (vL.toHom.app (op (Cube.mk 0)) p)).toFun Fin.elim0 =
      (vK.toHom.app (op (Cube.mk 0)) (0 : Polynomial k)).toFun Fin.elim0 :=
    (congrArg (fun α ↦ (α.app (op (Cube.mk 0)) p).toFun Fin.elim0) heq).trans
      (congrArg (fun r ↦ (vK.toHom.app (op (Cube.mk 0)) r).toFun Fin.elim0) hfp)
  have hlhs : (((termNervePresheaf k).map f₀).app (op (Cube.mk 0))
      (vL.toHom.app (op (Cube.mk 0)) p)).toFun Fin.elim0 = RingExpr.const (0 : k) := by
    have hdeg : p.natDegree = 0 := Polynomial.natDegree_C _
    have haeval : g₀ (p.coeff 0) = (0 : k) := by
      dsimp only [p]
      rw [Polynomial.coeff_C_zero]
      exact Polynomial.aeval_X (0 : k)
    have hvLp : vL.toHom.app (op (Cube.mk 0)) p =
        evalRingExpr (L := Polynomial k) ((termNervePresheafRing k).level L₁)
          (fun l ↦ (((ringToTermNerve k).toNatTrans.app L₁).app (op (Cube.mk 0))) l)
          ((((varXGlobal k).app L₁).app (op (Cube.mk 0))) PUnit.unit)
          (polyCanonicalExpr p) :=
      @constCubeHom_app_zero (Polynomial (Polynomial k)) ((termNervePresheaf k).obj L₁) _ p
    rw [hvLp]
    simp only [polyCanonicalExpr, hp_ne, ↓reduceIte, hdeg, polyPrefixExpr, evalRingExpr]
    exact congrArg RingExpr.const haeval
  have hrhs : (vK.toHom.app (op (Cube.mk 0)) (0 : Polynomial k)).toFun Fin.elim0 =
      RingExpr.zero := by
    have hvK0 : vK.toHom.app (op (Cube.mk 0)) (0 : Polynomial k) =
        evalRingExpr (L := k) ((termNervePresheafRing k).level K₀)
          (fun l ↦ (((ringToTermNerve k).toNatTrans.app K₀).app (op (Cube.mk 0))) l)
          ((((varXGlobal k).app K₀).app (op (Cube.mk 0))) PUnit.unit)
          (polyCanonicalExpr (0 : Polynomial k)) :=
      @constCubeHom_app_zero (Polynomial k) ((termNervePresheaf k).obj K₀) _ 0
    rw [hvK0]
    simp only [polyCanonicalExpr, ↓reduceIte, evalRingExpr, termNervePresheafRing_zeroPt_toFun]
  have hcontra : RingExpr.const (0 : k) = RingExpr.zero :=
    hlhs.symm.trans (hval.trans hrhs)
  cases hcontra

/-- **Main Obstruction Theorem (Section 1 & 1.2)**: Over any nontrivial commutative ring `k`, the
naive constant polynomial presheaf `P(L) = Δ(L[X])` (`naivePolyRing k`) does **not** satisfy the
homotopy universal property of `R[X]` among Kan h-set cubical presheaf rings: there exists **no**
strictly natural `CubicalPresheafRingHom` `v : naivePolyRing k → termNervePresheafRing k`
extending `ringToTermNerve k` up to path and sending `naivePolyX k` to `varXGlobal k` up to
path. -/
theorem naivePoly_not_initial_presheafRing (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ ∃ v : CubicalPresheafRingHom (naivePolyRing k) (termNervePresheafRing k),
      (∀ (L : FpCommAlgCat k) (l : L.obj),
        Nonempty (CubeSet.Path ((termNervePresheaf k).obj L)
          ((v.toNatTrans.app L).app (op (Cube.mk 0)) (Polynomial.C l : Polynomial L.obj))
          (((ringToTermNerve k).toNatTrans.app L).app (op (Cube.mk 0)) l))) ∧
      (∀ L : FpCommAlgCat k,
        Nonempty (CubeSet.Path ((termNervePresheaf k).obj L)
          ((v.toNatTrans.app L).app (op (Cube.mk 0)) (Polynomial.X : Polynomial L.obj))
          (((varXGlobal k).app L).app (op (Cube.mk 0)) PUnit.unit))) := by
  rintro ⟨v, hu, ha⟩
  let K₀ : FpCommAlgCat k := FpCommAlgCat.of k k
  let L₁ : FpCommAlgCat k := FpCommAlgCat.of k (Polynomial k)
  let f₀ : L₁ ⟶ K₀ := FpCommAlgCat.ofHom (Polynomial.aeval (0 : k))
  let f₁ : L₁ ⟶ K₀ := FpCommAlgCat.ofHom (Polynomial.aeval (1 : k))
  have heval_eq : ∀ (L : FpCommAlgCat k) (p : Polynomial L.obj),
      (((v.toNatTrans.app L).app (op (Cube.mk 0)) p).toFun Fin.elim0).eval = p := by
    intro L
    let φ : Polynomial L.obj →+* Polynomial L.obj :=
      { toFun := fun p ↦ (((v.toNatTrans.app L).app (op (Cube.mk 0)) p).toFun Fin.elim0).eval
        map_one' := (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mp (v.map_one L)
        map_mul' := fun p q ↦
          (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mp (v.map_mul L p q)
        map_zero' := (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mp (v.map_zero L)
        map_add' := fun p q ↦
          (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mp (v.map_add L p q) }
    have hφ : φ = RingHom.id (Polynomial L.obj) := by
      apply Polynomial.ringHom_ext
      · intro l
        exact (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mp (hu L l)
      · exact (CubeSet.setoidNerve_path_iff (termSetoid L.obj) _ _).mp (ha L)
    intro p
    exact RingHom.congr_fun hφ p
  let t₀ : RingExpr K₀.obj :=
    ((v.toNatTrans.app K₀).app (op (Cube.mk 0)) (0 : Polynomial K₀.obj)).toFun Fin.elim0
  let d : ℕ := t₀.maxXDeg
  let g₀ : Polynomial k →ₐ[k] k := Polynomial.aeval (0 : k)
  let g₁ : Polynomial k →ₐ[k] k := Polynomial.aeval (1 : k)
  have hg₀_X : g₀.toRingHom Polynomial.X = 0 := Polynomial.aeval_X (0 : k)
  have hg₁_X : g₁.toRingHom Polynomial.X = 1 := Polynomial.aeval_X (1 : k)
  let q₀ : Polynomial (Polynomial k) :=
    Polynomial.C (Polynomial.X : Polynomial k) * Polynomial.X ^ (d + 1)
  have hq₀_map₀ : Polynomial.map g₀.toRingHom q₀ = (0 : Polynomial k) := by
    dsimp only [q₀]
    rw [Polynomial.map_mul, Polynomial.map_C, hg₀_X, Polynomial.C_0, zero_mul]
  have hq₀_map₁ : Polynomial.map g₁.toRingHom q₀ = (Polynomial.X ^ (d + 1) : Polynomial k) := by
    dsimp only [q₀]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      hg₁_X, Polynomial.C_1, one_mul]
  let q : Polynomial L₁.obj := q₀
  let tq : RingExpr L₁.obj :=
    ((v.toNatTrans.app L₁).app (op (Cube.mk 0)) q).toFun Fin.elim0
  have hmap₀ : Polynomial.map f₀.hom.hom.toRingHom q = (0 : Polynomial K₀.obj) := hq₀_map₀
  have hnat₀ : ((v.toNatTrans.app K₀).app (op (Cube.mk 0))
      (Polynomial.map f₀.hom.hom.toRingHom q)).toFun Fin.elim0 = tq.map f₀.hom.hom :=
    congrArg (fun c ↦ c.toFun Fin.elim0)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (v.toNatTrans.naturality f₀) (op (Cube.mk 0))) q)
  have hnat₀' : t₀ = tq.map f₀.hom.hom :=
    (congrArg (fun r ↦ ((v.toNatTrans.app K₀).app (op (Cube.mk 0)) r).toFun Fin.elim0)
      hmap₀.symm).trans hnat₀
  have hdeg_tq : tq.maxXDeg = d := by
    have h := congrArg RingExpr.maxXDeg hnat₀'
    rw [RingExpr.maxXDeg_map] at h
    exact h.symm
  have heval_f₁ : (tq.map f₁.hom.hom.toRingHom).eval =
      (Polynomial.X ^ (d + 1) : Polynomial K₀.obj) :=
    (RingExpr.eval_map f₁.hom.hom.toRingHom tq).trans ((congrArg _ (heval_eq L₁ q)).trans hq₀_map₁)
  have hdeg_le : (Polynomial.X ^ (d + 1) : Polynomial K₀.obj).natDegree ≤ d := by
    rw [← heval_f₁]
    refine (RingExpr.natDegree_eval_le_maxXDeg _).trans ?_
    rw [RingExpr.maxXDeg_map, hdeg_tq]
  have hpow : (Polynomial.X ^ (d + 1) : Polynomial K₀.obj).natDegree = d + 1 :=
    @Polynomial.natDegree_X_pow k _ ‹Nontrivial k› (d + 1)
  omega

/-- Over **any field** `k`, the naive polynomial presheaf `P(L) = Δ(L[X])` fails to satisfy the
homotopy universal property of `R[X]` in the unrelativized cubical presheaf model. -/
theorem naivePoly_not_initial_over_field (k : Type u) [Field k] :
    ¬ ∃ v : CubicalPresheafRingHom (naivePolyRing k) (termNervePresheafRing k),
      (∀ (L : FpCommAlgCat k) (l : L.obj),
        Nonempty (CubeSet.Path ((termNervePresheaf k).obj L)
          ((v.toNatTrans.app L).app (op (Cube.mk 0)) (Polynomial.C l : Polynomial L.obj))
          (((ringToTermNerve k).toNatTrans.app L).app (op (Cube.mk 0)) l))) ∧
      (∀ L : FpCommAlgCat k,
        Nonempty (CubeSet.Path ((termNervePresheaf k).obj L)
          ((v.toNatTrans.app L).app (op (Cube.mk 0)) (Polynomial.X : Polynomial L.obj))
          (((varXGlobal k).app L).app (op (Cube.mk 0)) PUnit.unit))) :=
  naivePoly_not_initial_presheafRing k

/-- Over `ℤ`, the naive polynomial presheaf `P(L) = Δ(L[X])` fails to satisfy the homotopy
universal property of `R[X]` in the unrelativized cubical presheaf model. -/
theorem naivePoly_not_initial_over_int :
    ¬ ∃ v : CubicalPresheafRingHom (naivePolyRing ℤ) (termNervePresheafRing ℤ),
      (∀ (L : FpCommAlgCat ℤ) (l : L.obj),
        Nonempty (CubeSet.Path ((termNervePresheaf ℤ).obj L)
          ((v.toNatTrans.app L).app (op (Cube.mk 0)) (Polynomial.C l : Polynomial L.obj))
          (((ringToTermNerve ℤ).toNatTrans.app L).app (op (Cube.mk 0)) l))) ∧
      (∀ L : FpCommAlgCat ℤ,
        Nonempty (CubeSet.Path ((termNervePresheaf ℤ).obj L)
          ((v.toNatTrans.app L).app (op (Cube.mk 0)) (Polynomial.X : Polynomial L.obj))
          (((varXGlobal ℤ).app L).app (op (Cube.mk 0)) PUnit.unit))) :=
  naivePoly_not_initial_presheafRing ℤ

end Papers.arxiv_2512_06025
