module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Kim, "Metric Topologies on Multiset
   Spaces as Topological Monoids and Their Group Completion", arXiv:2510.10080 (v1),
   https://arxiv.org/abs/2510.10080v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10080.SymmetricPowerTopology
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Topology.Algebra.Group.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Group Completion $\mathbb{Z}[X]$ as a Metrizable Topological Abelian Group

This module formalizes Section 5 of Donghan Kim, *Metric Topologies on Multiset Spaces as
Topological Monoids and Their Group Completion* (`arXiv:2510.10080v1`), proved in Lean with
standard axioms.

## Main declarations

- `FreeAbelianCompletion`: the Grothendieck group completion $\mathbb{Z}[X]$ of the pointed
  multiset monoid $\mathbb{N}[X]$ (`MultisetSpace X e`).
- `FreeAbelianCompletion.ofMultisetSpace`, `FreeAbelianCompletion.ofMultisetSpace_injective`,
  `FreeAbelianCompletion.ofPoint`, `FreeAbelianCompletion.ofPoint_base`,
  `FreeAbelianCompletion.ofPoint_injective`: canonical embeddings
  $\mathbb{N}[X] \hookrightarrow \mathbb{Z}[X]$ and $X \hookrightarrow \mathbb{Z}[X]$.
- `freeAbelianCompletionEquivFinsupp`: canonical additive group isomorphism
  $\mathbb{Z}[X] \simeq+ (\{e\}^c \to_0 \mathbb{Z})$.
- `FreeAbelianCompletion.posPart`, `FreeAbelianCompletion.negPart`,
  `FreeAbelianCompletion.ofMultisetSpace_posPart_sub_negPart`,
  `FreeAbelianCompletion.posPart_add_eq_add_negPart_of_eq_sub`: canonical reduced positive and
  negative multiset parts $x^+, x^- \in \mathbb{N}[X]$ of $x \in \mathbb{Z}[X]$.
- `freeAbelianDist`, `freeAbelianDist_eq_of_decomp`, `freeAbelianDist_nonneg`,
  `freeAbelianDist_self`, `freeAbelianDist_comm`, `freeAbelianDist_triangle`,
  `eq_of_freeAbelianDist_eq_zero`, `FreeAbelianCompletion.instPseudoMetricSpace`,
  `FreeAbelianCompletion.instMetricSpace`, `FreeAbelianCompletion.dist_ofMultisetSpace_sub`:
  well-definedness and metric space axioms for $d_{\mathbb{Z}[X]}$ (Definition 5.1 and
  Proposition 5.2).
- `FreeAbelianCompletion.dist_add_le`, `FreeAbelianCompletion.dist_neg_neg`,
  `FreeAbelianCompletion.isometry_neg`, `FreeAbelianCompletion.instLipschitzAdd`,
  `FreeAbelianCompletion.instContinuousAdd`, `FreeAbelianCompletion.instContinuousNeg`,
  `FreeAbelianCompletion.instIsTopologicalAddGroup`: $1$-Lipschitzness of addition with respect
  to the $\ell^1$ product metric and topological abelian group structure on $\mathbb{Z}[X]$
  (Theorem 5.3).
- `FreeAbelianCompletion.isometry_ofMultisetSpace`, `FreeAbelianCompletion.isometry_ofPoint`,
  `FreeAbelianCompletion.continuous_ofMultisetSpace`,
  `FreeAbelianCompletion.isEmbedding_ofMultisetSpace`, `FreeAbelianCompletion.isEmbedding_ofPoint`:
  isometric embeddings $X \hookrightarrow \mathbb{N}[X] \hookrightarrow \mathbb{Z}[X]$ and
  topological monoid homomorphism property of $\mathbb{N}[X] \hookrightarrow \mathbb{Z}[X]$
  (Theorem 5.4), together with a concrete matching benchmark on $(\mathbb{R}, 0)$.

## Source correspondence

- Section 5, Definition 5.1: `FreeAbelianCompletion.posPart`,
  `FreeAbelianCompletion.negPart`, `freeAbelianDist`.
- Section 5, Proposition 5.2: `freeAbelianDist_eq_of_decomp`,
  `freeAbelianDist_nonneg`, `freeAbelianDist_self`, `freeAbelianDist_comm`,
  `freeAbelianDist_triangle`, `eq_of_freeAbelianDist_eq_zero`,
  `FreeAbelianCompletion.instPseudoMetricSpace`, `FreeAbelianCompletion.instMetricSpace`.
- Section 5, Theorem 5.3:
  `FreeAbelianCompletion.dist_add_le`, `FreeAbelianCompletion.isometry_neg`,
  `FreeAbelianCompletion.instLipschitzAdd`, `FreeAbelianCompletion.instContinuousAdd`,
  `FreeAbelianCompletion.instContinuousNeg`, `FreeAbelianCompletion.instIsTopologicalAddGroup`.
- Section 5, Theorem 5.4:
  `FreeAbelianCompletion.isometry_ofMultisetSpace`, `FreeAbelianCompletion.isometry_ofPoint`,
  `FreeAbelianCompletion.continuous_ofMultisetSpace`,
  `FreeAbelianCompletion.isEmbedding_ofMultisetSpace`,
  `FreeAbelianCompletion.isEmbedding_ofPoint`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2510_10080

/-! ### Free abelian group completion $\mathbb{Z}[X]$ and reduced decompositions -/

/-- The free abelian group completion $\mathbb{Z}[X]$ of a pointed space `(X, e)`, realized as
the Grothendieck group completion of the pointed multiset monoid `MultisetSpace X e`. -/
abbrev FreeAbelianCompletion (X : Type*) (e : X) : Type _ :=
  Algebra.GrothendieckAddGroup (MultisetSpace X e)

namespace FreeAbelianCompletion

/-- Canonical additive monoid inclusion $\mathbb{N}[X] \hookrightarrow \mathbb{Z}[X]$. -/
def ofMultisetSpace {X : Type*} (e : X) : MultisetSpace X e →+ FreeAbelianCompletion X e :=
  Algebra.GrothendieckAddGroup.of

/-- Definitional unfolding of `FreeAbelianCompletion.ofMultisetSpace`. -/
theorem ofMultisetSpace_def {X : Type*} (e : X) :
    ofMultisetSpace e = Algebra.GrothendieckAddGroup.of := rfl

/-- `ofMultisetSpace e` preserves `0`. -/
@[simp, grind =]
theorem ofMultisetSpace_zero {X : Type*} (e : X) : ofMultisetSpace e 0 = 0 :=
  map_zero (ofMultisetSpace e)

/-- `ofMultisetSpace e` preserves addition. -/
@[simp, grind =]
theorem ofMultisetSpace_add {X : Type*} (e : X) (u v : MultisetSpace X e) :
    ofMultisetSpace e (u + v) = ofMultisetSpace e u + ofMultisetSpace e v :=
  map_add (ofMultisetSpace e) u v

/-- Because addition on `MultisetSpace X e` is cancellative, `ofMultisetSpace e` is injective. -/
theorem ofMultisetSpace_injective {X : Type*} (e : X) :
    Function.Injective (ofMultisetSpace e) :=
  Algebra.GrothendieckAddGroup.of_injective

/-- Every element of `FreeAbelianCompletion X e` can be written as a difference
`ofMultisetSpace e u - ofMultisetSpace e v` of two pointed multisets. -/
theorem exists_ofMultisetSpace_sub {X : Type*} (e : X) (x : FreeAbelianCompletion X e) :
    ∃ u v : MultisetSpace X e, ofMultisetSpace e u - ofMultisetSpace e v = x := by
  induction x using AddLocalization.ind with
  | H p =>
    refine ⟨p.1, p.2.1, ?_⟩
    rw [sub_eq_add_neg]
    change AddLocalization.addMonoidOf (⊤ : AddSubmonoid (MultisetSpace X e)) p.1 +
      -(AddLocalization.addMonoidOf (⊤ : AddSubmonoid (MultisetSpace X e)) p.2.1) =
        AddLocalization.mk p.1 p.2
    rw [← AddLocalization.mk_zero_eq_addMonoidOf_mk,
      ← AddLocalization.mk_zero_eq_addMonoidOf_mk, Algebra.GrothendieckAddGroup.neg_mk,
      AddLocalization.mk_add]
    simp

/-- Canonical singleton embedding `x ↦ [x]` of `X` into `FreeAbelianCompletion X e`. -/
def ofPoint {X : Type*} (e : X) (x : X) : FreeAbelianCompletion X e :=
  ofMultisetSpace e (MultisetSpace.ofPoint e x)

/-- Definitional unfolding of `FreeAbelianCompletion.ofPoint`. -/
theorem ofPoint_def {X : Type*} (e : X) (x : X) :
    ofPoint e x = ofMultisetSpace e (MultisetSpace.ofPoint e x) := rfl

/-- `FreeAbelianCompletion.ofPoint e` sends the basepoint `e` to `0`. -/
@[simp, grind =]
theorem ofPoint_base {X : Type*} (e : X) : ofPoint e e = 0 := by
  rw [ofPoint, MultisetSpace.ofPoint_base, ofMultisetSpace_zero]

/-- `FreeAbelianCompletion.ofPoint e : X → FreeAbelianCompletion X e` is injective. -/
theorem ofPoint_injective {X : Type*} (e : X) : Function.Injective (ofPoint e) :=
  (ofMultisetSpace_injective e).comp (MultisetSpace.ofPoint_injective e)

end FreeAbelianCompletion

section FinsuppEquiv

private noncomputable def multisetToIntFinsupp {X : Type*} (e : X) :
    MultisetSpace X e →+ (↥({e}ᶜ : Set X) →₀ ℤ) where
  toFun u := (MultisetSpace.equivFinsupp X e u).mapRange Nat.cast Nat.cast_zero
  map_zero' := by
    ext y
    simp
  map_add' u v := by
    ext y
    simp

private lemma lift_multisetToIntFinsupp_ofMultisetSpace {X : Type*} (e : X)
    (u : MultisetSpace X e) :
    Algebra.GrothendieckAddGroup.lift (multisetToIntFinsupp e)
      (FreeAbelianCompletion.ofMultisetSpace e u) =
        (MultisetSpace.equivFinsupp X e u).mapRange Nat.cast Nat.cast_zero :=
  DFunLike.congr_fun
    (Algebra.GrothendieckAddGroup.lift.symm_apply_apply (multisetToIntFinsupp e)) u

/-- Canonical additive group isomorphism identifying `FreeAbelianCompletion X e` with finitely
supported integer multiplicity functions `↥({e}ᶜ : Set X) →₀ ℤ` away from `e`. -/
noncomputable def freeAbelianCompletionEquivFinsupp (X : Type*) (e : X) :
    FreeAbelianCompletion X e ≃+ (↥({e}ᶜ : Set X) →₀ ℤ) where
  toFun := Algebra.GrothendieckAddGroup.lift
    { toFun := fun u ↦ (MultisetSpace.equivFinsupp X e u).mapRange Nat.cast Nat.cast_zero
      map_zero' := by ext y; simp
      map_add' := fun u v ↦ by ext y; simp }
  invFun f :=
    FreeAbelianCompletion.ofMultisetSpace e
        ((MultisetSpace.equivFinsupp X e).symm (f.mapRange Int.toNat rfl)) -
      FreeAbelianCompletion.ofMultisetSpace e
        ((MultisetSpace.equivFinsupp X e).symm ((-f).mapRange Int.toNat rfl))
  left_inv x := by
    obtain ⟨u, v, rfl⟩ := FreeAbelianCompletion.exists_ofMultisetSpace_sub e x
    set f : ↥({e}ᶜ : Set X) →₀ ℤ :=
      Algebra.GrothendieckAddGroup.lift (multisetToIntFinsupp e)
        (FreeAbelianCompletion.ofMultisetSpace e u - FreeAbelianCompletion.ofMultisetSpace e v)
    have hf : f =
        (MultisetSpace.equivFinsupp X e u).mapRange Nat.cast Nat.cast_zero -
          (MultisetSpace.equivFinsupp X e v).mapRange Nat.cast Nat.cast_zero := by
      simp only [f, map_sub, lift_multisetToIntFinsupp_ofMultisetSpace]
    let uPos : MultisetSpace X e :=
      (MultisetSpace.equivFinsupp X e).symm (f.mapRange Int.toNat rfl)
    let uNeg : MultisetSpace X e :=
      (MultisetSpace.equivFinsupp X e).symm ((-f).mapRange Int.toNat rfl)
    have hmul : uPos + v = u + uNeg := by
      apply (MultisetSpace.equivFinsupp X e).injective
      ext y
      have hfy : f y =
          (MultisetSpace.equivFinsupp X e u y : ℤ) -
            (MultisetSpace.equivFinsupp X e v y : ℤ) := by
        rw [hf]
        simp
      have huPos : MultisetSpace.equivFinsupp X e uPos y = (f y).toNat := by
        simp [uPos]
      have huNeg : MultisetSpace.equivFinsupp X e uNeg y = (-f y).toNat := by
        simp [uNeg]
      simp only [map_add, Finsupp.add_apply, huPos, huNeg]
      omega
    have hof : FreeAbelianCompletion.ofMultisetSpace e uPos +
        FreeAbelianCompletion.ofMultisetSpace e v =
        FreeAbelianCompletion.ofMultisetSpace e u +
          FreeAbelianCompletion.ofMultisetSpace e uNeg := by
      rw [← FreeAbelianCompletion.ofMultisetSpace_add,
        ← FreeAbelianCompletion.ofMultisetSpace_add, hmul]
    exact sub_eq_sub_iff_add_eq_add.mpr hof
  right_inv f := by
    change Algebra.GrothendieckAddGroup.lift (multisetToIntFinsupp e)
      (FreeAbelianCompletion.ofMultisetSpace e
          ((MultisetSpace.equivFinsupp X e).symm (f.mapRange Int.toNat rfl)) -
        FreeAbelianCompletion.ofMultisetSpace e
          ((MultisetSpace.equivFinsupp X e).symm ((-f).mapRange Int.toNat rfl))) = f
    rw [map_sub, lift_multisetToIntFinsupp_ofMultisetSpace,
      lift_multisetToIntFinsupp_ofMultisetSpace]
    ext y
    simp only [Finsupp.sub_apply, Finsupp.mapRange_apply, AddEquiv.apply_symm_apply,
      Finsupp.neg_apply]
    omega
  map_add' x y :=
    map_add (Algebra.GrothendieckAddGroup.lift
      { toFun := fun u ↦ (MultisetSpace.equivFinsupp X e u).mapRange Nat.cast Nat.cast_zero
        map_zero' := by ext y; simp
        map_add' := fun u v ↦ by ext y; simp }) x y

/-- `freeAbelianCompletionEquivFinsupp X e` sends `ofMultisetSpace e u` to the `ℕ → ℤ` cast of
`MultisetSpace.equivFinsupp X e u`. -/
@[simp, grind =]
theorem freeAbelianCompletionEquivFinsupp_ofMultisetSpace {X : Type*} (e : X)
    (u : MultisetSpace X e) :
    freeAbelianCompletionEquivFinsupp X e (FreeAbelianCompletion.ofMultisetSpace e u) =
      (MultisetSpace.equivFinsupp X e u).mapRange Nat.cast Nat.cast_zero :=
  lift_multisetToIntFinsupp_ofMultisetSpace e u

/-- `freeAbelianCompletionEquivFinsupp X e` sends `ofPoint e x` (`x ≠ e`) to
`Finsupp.single ⟨x, hx⟩ 1`. -/
@[simp, grind =]
theorem freeAbelianCompletionEquivFinsupp_ofPoint_of_ne {X : Type*} {e x : X} (hx : x ≠ e) :
    freeAbelianCompletionEquivFinsupp X e (FreeAbelianCompletion.ofPoint e x) =
      Finsupp.single ⟨x, hx⟩ 1 := by
  rw [FreeAbelianCompletion.ofPoint, freeAbelianCompletionEquivFinsupp_ofMultisetSpace]
  ext y
  change ((pointedMultisetEquivFinsupp X e (Papers.arxiv_2510_10080.ofPoint e x) y : ℕ) : ℤ) =
    Finsupp.single ⟨x, hx⟩ (1 : ℤ) y
  rw [pointedMultisetEquivFinsupp_ofPoint_of_ne hx]
  by_cases hy : y = ⟨x, hx⟩
  · subst hy; simp
  · simp [hy]

end FinsuppEquiv

namespace FreeAbelianCompletion

/-! ### Canonical positive and negative parts $x^+, x^- \in \mathbb{N}[X]$ (Definition 5.1) -/

/-- Canonical positive multiset part $x^+ \in \mathbb{N}[X]$ of $x \in \mathbb{Z}[X]$
(Definition 5.1). -/
noncomputable def posPart {X : Type*} {e : X} (x : FreeAbelianCompletion X e) :
    MultisetSpace X e :=
  (MultisetSpace.equivFinsupp X e).symm
    ((freeAbelianCompletionEquivFinsupp X e x).mapRange Int.toNat rfl)

/-- Definitional unfolding of `FreeAbelianCompletion.posPart`. -/
theorem posPart_def {X : Type*} {e : X} (x : FreeAbelianCompletion X e) :
    x.posPart = (MultisetSpace.equivFinsupp X e).symm
      ((freeAbelianCompletionEquivFinsupp X e x).mapRange Int.toNat rfl) := rfl

/-- Canonical negative multiset part $x^- \in \mathbb{N}[X]$ of $x \in \mathbb{Z}[X]$
(Definition 5.1). -/
noncomputable def negPart {X : Type*} {e : X} (x : FreeAbelianCompletion X e) :
    MultisetSpace X e :=
  (MultisetSpace.equivFinsupp X e).symm
    ((-freeAbelianCompletionEquivFinsupp X e x).mapRange Int.toNat rfl)

/-- Definitional unfolding of `FreeAbelianCompletion.negPart`. -/
theorem negPart_def {X : Type*} {e : X} (x : FreeAbelianCompletion X e) :
    x.negPart = (MultisetSpace.equivFinsupp X e).symm
      ((-freeAbelianCompletionEquivFinsupp X e x).mapRange Int.toNat rfl) := rfl

/-- Every $x \in \mathbb{Z}[X]$ decomposes canonically as $x = x^+ - x^-$. -/
@[simp, grind =]
theorem ofMultisetSpace_posPart_sub_negPart {X : Type*} {e : X}
    (x : FreeAbelianCompletion X e) :
    ofMultisetSpace e x.posPart - ofMultisetSpace e x.negPart = x :=
  (freeAbelianCompletionEquivFinsupp X e).symm_apply_apply x

/-- The positive and negative parts of $x \in \mathbb{Z}[X]$ have disjoint supports off `e`. -/
theorem posPart_negPart_disjoint {X : Type*} {e : X} (x : FreeAbelianCompletion X e)
    (y : ↥({e}ᶜ : Set X)) :
    MultisetSpace.equivFinsupp X e x.posPart y = 0 ∨
      MultisetSpace.equivFinsupp X e x.negPart y = 0 := by
  simp only [posPart, negPart, AddEquiv.apply_symm_apply, Finsupp.mapRange_apply,
    Finsupp.neg_apply]
  omega

/-- Any decomposition $x = u - v$ with $u, v \in \mathbb{N}[X]$ satisfies $x^+ + v = u + x^-$ in
`MultisetSpace X e` (Proposition 5.2 (i)). -/
theorem posPart_add_eq_add_negPart_of_eq_sub {X : Type*} {e : X}
    {x : FreeAbelianCompletion X e} {u v : MultisetSpace X e}
    (h : ofMultisetSpace e u - ofMultisetSpace e v = x) :
    x.posPart + v = u + x.negPart := by
  apply ofMultisetSpace_injective e
  rw [ofMultisetSpace_add, ofMultisetSpace_add]
  apply sub_eq_sub_iff_add_eq_add.mp
  rw [ofMultisetSpace_posPart_sub_negPart, h]

/-- Under a pseudometric on `X`, any decomposition $x = u - v$ satisfies
`dist (x.posPart + v) (u + x.negPart) = 0`. -/
theorem dist_posPart_add_eq_zero_of_eq_sub {X : Type*} [PseudoMetricSpace X] {e : X}
    {x : FreeAbelianCompletion X e} {u v : MultisetSpace X e}
    (h : ofMultisetSpace e u - ofMultisetSpace e v = x) :
    dist (x.posPart + v) (u + x.negPart) = 0 := by
  rw [posPart_add_eq_add_negPart_of_eq_sub h, dist_self]

/-- The positive part of `0` is `0`. -/
@[simp, grind =]
theorem posPart_zero {X : Type*} {e : X} : (0 : FreeAbelianCompletion X e).posPart = 0 := by
  apply (MultisetSpace.equivFinsupp X e).injective
  ext y
  simp [posPart]

/-- The negative part of `0` is `0`. -/
@[simp, grind =]
theorem negPart_zero {X : Type*} {e : X} : (0 : FreeAbelianCompletion X e).negPart = 0 := by
  apply (MultisetSpace.equivFinsupp X e).injective
  ext y
  simp [negPart]

/-- The positive part of `-x` equals the negative part of `x`. -/
@[simp, grind =]
theorem posPart_neg {X : Type*} {e : X} (x : FreeAbelianCompletion X e) :
    (-x).posPart = x.negPart := by
  simp [posPart, negPart]

/-- The negative part of `-x` equals the positive part of `x`. -/
@[simp, grind =]
theorem negPart_neg {X : Type*} {e : X} (x : FreeAbelianCompletion X e) :
    (-x).negPart = x.posPart := by
  simp [posPart, negPart]

/-- The positive part of `ofMultisetSpace e u` is `u`. -/
@[simp, grind =]
theorem posPart_ofMultisetSpace {X : Type*} {e : X} (u : MultisetSpace X e) :
    (ofMultisetSpace e u).posPart = u := by
  apply (MultisetSpace.equivFinsupp X e).injective
  ext y
  simp [posPart]

/-- The negative part of `ofMultisetSpace e u` is `0`. -/
@[simp, grind =]
theorem negPart_ofMultisetSpace {X : Type*} {e : X} (u : MultisetSpace X e) :
    (ofMultisetSpace e u).negPart = 0 := by
  apply (MultisetSpace.equivFinsupp X e).injective
  ext y
  simp [negPart]

end FreeAbelianCompletion

/-! ### Matching distance $d_{\mathbb{Z}[X]}$ (Definition 5.1, Proposition 5.2) -/

section FreeAbelianMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Matching distance $d_{\mathbb{Z}[X]}(x, y) := d_{\mathbb{N}[X]}(x^+ + y^-, y^+ + x^-)$ on
`FreeAbelianCompletion X e` (Definition 5.1). -/
noncomputable def freeAbelianDist {e : X} (x y : FreeAbelianCompletion X e) : ℝ :=
  dist (x.posPart + y.negPart) (y.posPart + x.negPart)

/-- Definitional unfolding of `freeAbelianDist`. -/
theorem freeAbelianDist_def {e : X} (x y : FreeAbelianCompletion X e) :
    freeAbelianDist x y = dist (x.posPart + y.negPart) (y.posPart + x.negPart) := rfl

/-- Well-definedness of $d_{\mathbb{Z}[X]}$ independent of positive/negative decomposition
(Proposition 5.2 (i)): for any $x = x^+ - x^-$ and $y = y^+ - y^-$,
`freeAbelianDist x y = dist (xPos + yNeg) (yPos + xNeg)`. -/
theorem freeAbelianDist_eq_of_decomp {e : X} {x y : FreeAbelianCompletion X e}
    {xPos xNeg yPos yNeg : MultisetSpace X e}
    (hx : x = FreeAbelianCompletion.ofMultisetSpace e xPos -
      FreeAbelianCompletion.ofMultisetSpace e xNeg)
    (hy : y = FreeAbelianCompletion.ofMultisetSpace e yPos -
      FreeAbelianCompletion.ofMultisetSpace e yNeg) :
    freeAbelianDist x y = dist (xPos + yNeg) (yPos + xNeg) := by
  have hxPart : x.posPart + xNeg = xPos + x.negPart :=
    FreeAbelianCompletion.posPart_add_eq_add_negPart_of_eq_sub hx.symm
  have hyPart : y.posPart + yNeg = yPos + y.negPart :=
    FreeAbelianCompletion.posPart_add_eq_add_negPart_of_eq_sub hy.symm
  calc
    freeAbelianDist x y
        = dist (x.posPart + y.negPart) (y.posPart + x.negPart) := rfl
    _ = dist ((x.posPart + y.negPart) + (xNeg + yNeg))
          ((y.posPart + x.negPart) + (xNeg + yNeg)) :=
        (MultisetSpace.dist_add_right _ _ _).symm
    _ = dist ((x.posPart + xNeg) + (y.negPart + yNeg))
          ((y.posPart + yNeg) + (x.negPart + xNeg)) := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = dist ((xPos + x.negPart) + (y.negPart + yNeg))
          ((yPos + y.negPart) + (x.negPart + xNeg)) := by
        rw [hxPart, hyPart]
    _ = dist ((xPos + yNeg) + (x.negPart + y.negPart))
          ((yPos + xNeg) + (x.negPart + y.negPart)) := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = dist (xPos + yNeg) (yPos + xNeg) :=
        MultisetSpace.dist_add_right _ _ _

/-- `freeAbelianDist` is nonnegative (Proposition 5.2 (ii)). -/
theorem freeAbelianDist_nonneg {e : X} (x y : FreeAbelianCompletion X e) :
    0 ≤ freeAbelianDist x y :=
  dist_nonneg

/-- `freeAbelianDist x x = 0` for all `x : FreeAbelianCompletion X e`. -/
@[simp, grind =]
theorem freeAbelianDist_self {e : X} (x : FreeAbelianCompletion X e) :
    freeAbelianDist x x = 0 :=
  dist_self _

/-- `freeAbelianDist` is symmetric (Proposition 5.2 (iii)). -/
theorem freeAbelianDist_comm {e : X} (x y : FreeAbelianCompletion X e) :
    freeAbelianDist x y = freeAbelianDist y x :=
  dist_comm _ _

/-- `freeAbelianDist` satisfies the triangle inequality (Proposition 5.2 (iv)). -/
theorem freeAbelianDist_triangle {e : X} (x y z : FreeAbelianCompletion X e) :
    freeAbelianDist x z ≤ freeAbelianDist x y + freeAbelianDist y z := by
  calc
    freeAbelianDist x z
        = dist (x.posPart + z.negPart) (z.posPart + x.negPart) := rfl
    _ = dist (x.posPart + z.negPart + y.negPart) (z.posPart + x.negPart + y.negPart) :=
        (MultisetSpace.dist_add_right _ _ _).symm
    _ ≤ dist (x.posPart + z.negPart + y.negPart) (y.posPart + x.negPart + z.negPart) +
          dist (y.posPart + x.negPart + z.negPart) (z.posPart + x.negPart + y.negPart) :=
        dist_triangle _ _ _
    _ = dist ((x.posPart + y.negPart) + z.negPart) ((y.posPart + x.negPart) + z.negPart) +
          dist ((y.posPart + z.negPart) + x.negPart) ((z.posPart + y.negPart) + x.negPart) := by
        simp only [add_left_comm, add_comm]
    _ = freeAbelianDist x y + freeAbelianDist y z := by
        rw [MultisetSpace.dist_add_right, MultisetSpace.dist_add_right]
        rfl

end FreeAbelianMetric

/-- On a metric space `X`, `freeAbelianDist x y = 0` implies `x = y` (Proposition 5.2 (ii)). -/
theorem eq_of_freeAbelianDist_eq_zero {X : Type*} [MetricSpace X] {e : X}
    {x y : FreeAbelianCompletion X e} (h0 : freeAbelianDist x y = 0) : x = y := by
  have heq : x.posPart + y.negPart = y.posPart + x.negPart := dist_eq_zero.mp h0
  have hof : FreeAbelianCompletion.ofMultisetSpace e x.posPart +
      FreeAbelianCompletion.ofMultisetSpace e y.negPart =
      FreeAbelianCompletion.ofMultisetSpace e y.posPart +
        FreeAbelianCompletion.ofMultisetSpace e x.negPart := by
    rw [← FreeAbelianCompletion.ofMultisetSpace_add,
      ← FreeAbelianCompletion.ofMultisetSpace_add, heq]
  rw [← FreeAbelianCompletion.ofMultisetSpace_posPart_sub_negPart x,
    ← FreeAbelianCompletion.ofMultisetSpace_posPart_sub_negPart y]
  exact sub_eq_sub_iff_add_eq_add.mpr hof

namespace FreeAbelianCompletion

/-- Pseudometric space instance on `FreeAbelianCompletion X e` induced by `freeAbelianDist`
(Proposition 5.2). -/
noncomputable instance instPseudoMetricSpace {X : Type*} [PseudoMetricSpace X] {e : X} :
    PseudoMetricSpace (FreeAbelianCompletion X e) where
  dist := freeAbelianDist
  dist_self := freeAbelianDist_self
  dist_comm := freeAbelianDist_comm
  dist_triangle := freeAbelianDist_triangle

/-- Metric space instance on `FreeAbelianCompletion X e` induced by `freeAbelianDist` when `X` is a
metric space (Proposition 5.2). -/
noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] {e : X} :
    MetricSpace (FreeAbelianCompletion X e) where
  eq_of_dist_eq_zero := eq_of_freeAbelianDist_eq_zero

/-- Definitional unfolding of `dist` on `FreeAbelianCompletion X e`. -/
theorem dist_def {X : Type*} [PseudoMetricSpace X] {e : X}
    (x y : FreeAbelianCompletion X e) :
    dist x y = dist (x.posPart + y.negPart) (y.posPart + x.negPart) := rfl

/-- Matching distance between two formal differences `ofMultisetSpace e u₁ - ofMultisetSpace e v₁`
and `ofMultisetSpace e u₂ - ofMultisetSpace e v₂`. -/
@[simp, grind =]
theorem dist_ofMultisetSpace_sub {X : Type*} [PseudoMetricSpace X] (e : X)
    (u₁ v₁ u₂ v₂ : MultisetSpace X e) :
    dist (ofMultisetSpace e u₁ - ofMultisetSpace e v₁)
      (ofMultisetSpace e u₂ - ofMultisetSpace e v₂) =
      dist (u₁ + v₂) (u₂ + v₁) :=
  freeAbelianDist_eq_of_decomp rfl rfl

/-! ### Topological abelian group structure on $\mathbb{Z}[X]$ (Theorem 5.3) -/

/-- Addition on `FreeAbelianCompletion X e` is `1`-Lipschitz with respect to the $\ell^1$ product
metric: `dist (x₁ + x₂) (y₁ + y₂) ≤ dist x₁ y₁ + dist x₂ y₂` (Theorem 5.3). -/
theorem dist_add_le {X : Type*} [PseudoMetricSpace X] {e : X}
    (x₁ x₂ y₁ y₂ : FreeAbelianCompletion X e) :
    dist (x₁ + x₂) (y₁ + y₂) ≤ dist x₁ y₁ + dist x₂ y₂ := by
  have hx : x₁ + x₂ = ofMultisetSpace e (x₁.posPart + x₂.posPart) -
      ofMultisetSpace e (x₁.negPart + x₂.negPart) := by
    rw [ofMultisetSpace_add, ofMultisetSpace_add, add_sub_add_comm,
      ofMultisetSpace_posPart_sub_negPart, ofMultisetSpace_posPart_sub_negPart]
  have hy : y₁ + y₂ = ofMultisetSpace e (y₁.posPart + y₂.posPart) -
      ofMultisetSpace e (y₁.negPart + y₂.negPart) := by
    rw [ofMultisetSpace_add, ofMultisetSpace_add, add_sub_add_comm,
      ofMultisetSpace_posPart_sub_negPart, ofMultisetSpace_posPart_sub_negPart]
  calc
    dist (x₁ + x₂) (y₁ + y₂)
        = dist ((x₁.posPart + x₂.posPart) + (y₁.negPart + y₂.negPart))
            ((y₁.posPart + y₂.posPart) + (x₁.negPart + x₂.negPart)) :=
          freeAbelianDist_eq_of_decomp hx hy
    _ = dist ((x₁.posPart + y₁.negPart) + (x₂.posPart + y₂.negPart))
          ((y₁.posPart + x₁.negPart) + (y₂.posPart + x₂.negPart)) := by
          simp only [add_assoc, add_left_comm, add_comm]
    _ ≤ dist (x₁.posPart + y₁.negPart) (y₁.posPart + x₁.negPart) +
          dist (x₂.posPart + y₂.negPart) (y₂.posPart + x₂.negPart) :=
          MultisetSpace.dist_add_le _ _ _ _
    _ = dist x₁ y₁ + dist x₂ y₂ := rfl

/-- Negation on `FreeAbelianCompletion X e` preserves distance (`dist (-x) (-y) = dist x y`). -/
@[simp, grind =]
theorem dist_neg_neg {X : Type*} [PseudoMetricSpace X] {e : X}
    (x y : FreeAbelianCompletion X e) : dist (-x) (-y) = dist x y := by
  change dist ((-x).posPart + (-y).negPart) ((-y).posPart + (-x).negPart) =
    dist (x.posPart + y.negPart) (y.posPart + x.negPart)
  rw [posPart_neg, negPart_neg, posPart_neg, negPart_neg, add_comm x.negPart y.posPart,
    add_comm y.negPart x.posPart, dist_comm]

/-- Negation on `FreeAbelianCompletion X e` is an isometry. -/
theorem isometry_neg {X : Type*} [PseudoMetricSpace X] {e : X} :
    Isometry (Neg.neg : FreeAbelianCompletion X e → FreeAbelianCompletion X e) :=
  Isometry.of_dist_eq dist_neg_neg

/-- Addition on `FreeAbelianCompletion X e` is Lipschitz (`2`-Lipschitz for Mathlib's sup product
metric, `1`-Lipschitz for the $\ell^1$ product metric; Theorem 5.3). -/
instance instLipschitzAdd {X : Type*} [PseudoMetricSpace X] {e : X} :
    LipschitzAdd (FreeAbelianCompletion X e) where
  lipschitz_add := ⟨2, LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hsum : dist (p.1 + p.2) (q.1 + q.2) ≤ dist p.1 q.1 + dist p.2 q.2 :=
      dist_add_le p.1 p.2 q.1 q.2
    have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    norm_num
    linarith⟩

/-- Addition on `FreeAbelianCompletion X e` is continuous (Theorem 5.3). -/
instance instContinuousAdd {X : Type*} [PseudoMetricSpace X] {e : X} :
    ContinuousAdd (FreeAbelianCompletion X e) :=
  inferInstance

/-- Negation on `FreeAbelianCompletion X e` is continuous (Theorem 5.3). -/
instance instContinuousNeg {X : Type*} [PseudoMetricSpace X] {e : X} :
    ContinuousNeg (FreeAbelianCompletion X e) where
  continuous_neg := isometry_neg.continuous

/-- `(FreeAbelianCompletion X e, +)` is a topological abelian group under the matching metric
$d_{\mathbb{Z}[X]}$ (Theorem 5.3). -/
instance instIsTopologicalAddGroup {X : Type*} [PseudoMetricSpace X] {e : X} :
    IsTopologicalAddGroup (FreeAbelianCompletion X e) where

/-! ### Isometric embeddings $X \hookrightarrow \mathbb{N}[X] \hookrightarrow \mathbb{Z}[X]$
(Theorem 5.4) -/

/-- The canonical inclusion `ofMultisetSpace e : MultisetSpace X e → FreeAbelianCompletion X e`
is an isometry (Theorem 5.4). -/
theorem isometry_ofMultisetSpace {X : Type*} [PseudoMetricSpace X] (e : X) :
    Isometry (ofMultisetSpace e : MultisetSpace X e → FreeAbelianCompletion X e) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  change dist ((ofMultisetSpace e u).posPart + (ofMultisetSpace e v).negPart)
    ((ofMultisetSpace e v).posPart + (ofMultisetSpace e u).negPart) = dist u v
  rw [posPart_ofMultisetSpace, negPart_ofMultisetSpace, posPart_ofMultisetSpace,
    negPart_ofMultisetSpace, add_zero, add_zero]

/-- The canonical singleton embedding `ofPoint e : X → FreeAbelianCompletion X e` is an isometry
(Theorem 5.4). -/
theorem isometry_ofPoint {X : Type*} [PseudoMetricSpace X] (e : X) :
    Isometry (ofPoint e : X → FreeAbelianCompletion X e) :=
  (isometry_ofMultisetSpace e).comp (MultisetSpace.isometry_ofPoint e)

/-- The canonical monoid homomorphism `ofMultisetSpace e : MultisetSpace X e →+
FreeAbelianCompletion X e` is continuous, making it a homomorphism of topological monoids
(Theorem 5.4). -/
@[continuity, fun_prop]
theorem continuous_ofMultisetSpace {X : Type*} [PseudoMetricSpace X] (e : X) :
    Continuous (ofMultisetSpace e : MultisetSpace X e → FreeAbelianCompletion X e) :=
  (isometry_ofMultisetSpace e).continuous

/-- The canonical singleton embedding `ofPoint e : X → FreeAbelianCompletion X e` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofPoint {X : Type*} [PseudoMetricSpace X] (e : X) :
    Continuous (ofPoint e : X → FreeAbelianCompletion X e) :=
  (isometry_ofPoint e).continuous

/-- Over a metric space `X`, `ofMultisetSpace e : MultisetSpace X e → FreeAbelianCompletion X e` is
a topological embedding (Theorem 5.4). -/
theorem isEmbedding_ofMultisetSpace {X : Type*} [MetricSpace X] (e : X) :
    Topology.IsEmbedding (ofMultisetSpace e : MultisetSpace X e → FreeAbelianCompletion X e) :=
  (isometry_ofMultisetSpace e).isEmbedding

/-- Over a metric space `X`, `ofPoint e : X → FreeAbelianCompletion X e` is a topological embedding
(Theorem 5.4). -/
theorem isEmbedding_ofPoint {X : Type*} [MetricSpace X] (e : X) :
    Topology.IsEmbedding (ofPoint e : X → FreeAbelianCompletion X e) :=
  (isometry_ofPoint e).isEmbedding

/-! ### Non-vacuity benchmark on $(\mathbb{R}, 0)$ -/

/-- Non-vacuity benchmark on $(\mathbb{R}, 0)$: the matching distance between `[3] - [1]` and
`[4] - [2]` in `FreeAbelianCompletion ℝ 0` equals `dist ([3] + [2]) ([4] + [1]) = 2`. -/
theorem benchmark_real_sub_dist :
    dist (ofPoint (0 : ℝ) 3 - ofPoint 0 1) (ofPoint 0 4 - ofPoint 0 2) = 2 := by
  rw [ofPoint, ofPoint, ofPoint, ofPoint, dist_ofMultisetSpace_sub]
  have h1 : MultisetSpace.ofPoint (0 : ℝ) 3 + MultisetSpace.ofPoint 0 2 =
      MultisetSpace.ofSym 0 2 (Sym.ofFn ![3, 2]) := by
    apply MultisetSpace.ext
    rw [MultisetSpace.val_add, MultisetSpace.val_ofPoint, MultisetSpace.val_ofPoint,
      MultisetSpace.val_ofSym, Papers.arxiv_2510_10080.ofPoint_def,
      Papers.arxiv_2510_10080.ofPoint_def, inclSym_add]
    congr 1
    apply Sym.coe_injective
    rw [Sym.coe_append, Sym.coe_replicate, Sym.coe_replicate, Sym.coe_ofFn, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_zero]
    rfl
  have h2 : MultisetSpace.ofPoint (0 : ℝ) 4 + MultisetSpace.ofPoint 0 1 =
      MultisetSpace.ofSym 0 2 (Sym.ofFn ![4, 1]) := by
    apply MultisetSpace.ext
    rw [MultisetSpace.val_add, MultisetSpace.val_ofPoint, MultisetSpace.val_ofPoint,
      MultisetSpace.val_ofSym, Papers.arxiv_2510_10080.ofPoint_def,
      Papers.arxiv_2510_10080.ofPoint_def, inclSym_add]
    congr 1
    apply Sym.coe_injective
    rw [Sym.coe_append, Sym.coe_replicate, Sym.coe_replicate, Sym.coe_ofFn, List.ofFn_succ,
      List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [h1, h2, MultisetSpace.dist_ofSym_self_len, symDist_ofFn, symTupleDist_def]
  refine le_antisymm ?_ ?_
  · refine (Finset.inf'_le (fun τ : Equiv.Perm (Fin 2) ↦
      ∑ i : Fin 2, dist ((![(3 : ℝ), 2]) i) ((![(4 : ℝ), 1]) (τ i)))
        (Finset.mem_univ 1)).trans_eq ?_
    rw [Fin.sum_univ_two]
    simp only [Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    norm_num
  · refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [Real.dist_eq]
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
      rcases Nat.eq_zero_or_pos (σ 0).1 with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by have := (σ 0).2; omega))
    rcases h0 with h0 | h0
    · have h1σ : σ 1 = 1 := by
        have hne : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        have hval : (σ 1).1 ≠ 0 := fun hc ↦ hne (Fin.ext hc)
        exact Fin.ext (by have := (σ 1).2; omega)
      rw [h0, h1σ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · have h1σ : σ 1 = 0 := by
        have hne : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        have hval : (σ 1).1 ≠ 1 := fun hc ↦ hne (Fin.ext hc)
        exact Fin.ext (by have := (σ 1).2; omega)
      rw [h0, h1σ]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

end FreeAbelianCompletion

end Papers.arxiv_2510_10080
