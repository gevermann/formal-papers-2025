module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purbita Jana, Prateek, "Continuous Algebra:
   Algebraic Semantics for Continuous Propositional Logic", arXiv:2501.13114,
   https://arxiv.org/abs/2501.13114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_13114/README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Ideal
public import Papers.arxiv_2501_13114.ContinuousAlgebra

/-!
# Ideals, Homomorphisms, Quotients, and Subdirect Representation of Continuous Algebras

This module formalizes the theory of ideals, homomorphisms, quotient algebras, direct products,
and subdirect representations of continuous algebras under standard Lean axioms:

1. **Continuous ideals and prime continuous ideals (`IsContinuousIdeal`,
   `IsPrimeContinuousIdeal`)**: subset characterizations of ideals and prime ideals of a continuous
   algebra `(A, ⊕, ¬, 0, κ)`, order-isomorphic to `MVAlgebra.Ideal A` and equivalent to
   `MVAlgebra.Ideal.IsPrime`.
2. **Continuous homomorphisms and isomorphisms (`ContinuousHom`, `ContinuousEquiv`)**: bundled
   morphisms preserving `0`, `⊕`, `¬`, and `κ`, canonical equivalences with `MVHom` and `MVEquiv`
   via automatic `κ`-preservation, kernels (`ContinuousHom.ker`), range continuous subalgebras
   (`ContinuousHom.range`), composition (`ContinuousHom.comp`), and the kernel criterion for
   injectivity (`ContinuousHom.ker_eq_bot_iff_injective`,
   `ContinuousHom.coe_ker_eq_singleton_iff_injective`).
3. **Congruence `≡_I` and quotient continuous algebras (`idealRel`,
   `instContinuousAlgebraQuotient`)**: equivalence of `¬(¬x ⊕ y) ⊕ ¬(¬y ⊕ x) ∈ I` with
   `I.setoid`, 1-Lipschitz subadditivity of `κ` with respect to Chang's distance derived from the
   continuous-algebra difference axiom, induced `ContinuousAlgebra` structure on `I.Quotient`,
   surjective canonical projection (`quotientContinuousHom`), universal quotient lifting
   (`quotientContinuousLift`), the First Isomorphism Theorem (`quotientKerContinuousEquivRange`),
   and characterization of prime quotients as continuous chains
   (`isContinuousChain_quotient_of_isPrime`, `isContinuousChain_quotient_iff_isPrime`).
4. **Direct products, projections, subdirect products, and subdirect representation
   (`instContinuousAlgebraPi`, `ContinuousHom.piProj`, `IsSubdirectProduct`,
   `isSubdirectProduct_iff_exists_ideals`, `isSubdirectProduct_primeQuotients`,
   `exists_subdirectProduct_of_continuousChains`)**: indexed products of continuous algebras,
   coordinate projection homomorphisms, universal product pairing, ideal-intersection
   characterization of subdirect products, and the theorem that every nontrivial continuous algebra
   is a subdirect product of continuous chains.

## Main declarations

- `Papers.arxiv_2501_13114.IsContinuousIdeal`,
  `Papers.arxiv_2501_13114.continuousIdealOrderIso`,
  `Papers.arxiv_2501_13114.IsPrimeContinuousIdeal`,
  `Papers.arxiv_2501_13114.isPrimeContinuousIdeal_iff_isPrime`.
- `Papers.arxiv_2501_13114.ContinuousHom`,
  `Papers.arxiv_2501_13114.ContinuousHom.equivMVHom`,
  `Papers.arxiv_2501_13114.ContinuousHom.ker`,
  `Papers.arxiv_2501_13114.ContinuousHom.range`,
  `Papers.arxiv_2501_13114.ContinuousHom.comp`,
  `Papers.arxiv_2501_13114.ContinuousHom.ker_eq_bot_iff_injective`,
  `Papers.arxiv_2501_13114.ContinuousHom.coe_ker_eq_singleton_iff_injective`,
  `Papers.arxiv_2501_13114.ContinuousEquiv`,
  `Papers.arxiv_2501_13114.ContinuousEquiv.equivMVEquiv`.
- `Papers.arxiv_2501_13114.idealRel`,
  `Papers.arxiv_2501_13114.mvDist_kappa_le`,
  `Papers.arxiv_2501_13114.instContinuousAlgebraQuotient`,
  `Papers.arxiv_2501_13114.quotientContinuousHom`,
  `Papers.arxiv_2501_13114.quotientContinuousLift`,
  `Papers.arxiv_2501_13114.quotientKerContinuousEquivRange`,
  `Papers.arxiv_2501_13114.isContinuousChain_quotient_of_isPrime`,
  `Papers.arxiv_2501_13114.isContinuousChain_quotient_iff_isPrime`.
- `Papers.arxiv_2501_13114.instContinuousAlgebraPi`,
  `Papers.arxiv_2501_13114.ContinuousHom.piProj`,
  `Papers.arxiv_2501_13114.ContinuousHom.pi`,
  `Papers.arxiv_2501_13114.IsSubdirectProduct`,
  `Papers.arxiv_2501_13114.isSubdirectProduct_iff_exists_ideals`,
  `Papers.arxiv_2501_13114.isSubdirectProduct_primeQuotients`,
  `Papers.arxiv_2501_13114.exists_subdirectProduct_of_continuousChains`.

## Source correspondence

Corresponds to Section 3 ("Ideals and Homomorphisms", lines 399–648) of
`Continuous_algebra_1.tex`:
- Definition 3.1 (lines 401–408): `IsContinuousIdeal`, `continuousIdealOrderIso`,
  `MVAlgebra.Ideal`.
- Definition 3.2 (lines 409–411): `IsPrimeContinuousIdeal`,
  `isPrimeContinuousIdeal_iff_isPrime`.
- Definition 3.3 (lines 412–421): `ContinuousHom`, `ContinuousHom.equivMVHom`,
  `ContinuousEquiv`, `ContinuousEquiv.equivMVEquiv`.
- Proposition 3.1 (lines 424–426): `ContinuousHom.ker`, `ContinuousHom.coe_ker`,
  `ContinuousHom.isContinuousIdeal_preimage_mvZero`.
- Proposition 3.2 (lines 427–429): `ContinuousHom.range`, `ContinuousHom.coe_range`,
  `ContinuousSubalgebra.instContinuousAlgebra`.
- Proposition 3.3 (`\label{p3.3}`, lines 430–440): `ContinuousHom.comp`, `ContinuousHom.id`.
- Proposition 3.4 (`\label{l3.1}`, lines 441–443): `ContinuousHom.ker_eq_bot_iff_injective`,
  `ContinuousHom.coe_ker_eq_singleton_iff_injective`.
- Equivalence relation `≡_I`, Definition 3.4, and Proposition 3.5 (lines 444–512): `idealRel`,
  `idealRel_iff_mvDist_mem`, `idealRel_iff_setoid`, `equivalence_idealRel`, `mvDist_kappa_le`,
  `instContinuousAlgebraQuotient`, `quotientContinuousHom`, `quotientContinuousLift`,
  `quotientKerContinuousEquivRange`, `isContinuousChain_quotient_of_isPrime`,
  `isContinuousChain_quotient_iff_isPrime`.
- Definition 3.5 and Proposition 3.6 (lines 516–547): `instContinuousAlgebraPi`,
  `kappa_pi_apply`.
- Definition 3.6 and Proposition 3.7 (lines 548–562): `ContinuousHom.piProj`,
  `ContinuousHom.pi`, `ContinuousHom.piEquiv`.
- Definition 3.7 (lines 564–566): `IsSubdirectProduct`, `isSubdirectProduct_def`,
  `isSubdirectProduct_iff`.
- Proposition 3.8 (lines 567–641): `isSubdirectProduct_iff_exists_ideals`.
- Theorem 3.1 (lines 642–648): `nonempty_primeIdeals_of_nontrivial`,
  `exists_isPrime_notMem_of_ne_mvZero`, `iInter_primeIdeals_eq_singleton_mvZero`,
  `isSubdirectProduct_primeQuotients`, `exists_subdirectProduct_of_continuousChains`,
  `exists_subdirectProduct_of_nontrivial_continuousChains`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_13114

/-! ### Section 1: Continuous Ideals and Prime Continuous Ideals -/

section ContinuousIdeals

/-- A subset `I ⊆ A` of a continuous algebra `A` is a *continuous ideal* if `0 ∈ I`, `I` is closed
under `⊕`, and `I` is downward closed with respect to the induced order `MVAlgebra.mvLe`. -/
def IsContinuousIdeal {A : Type*} [ContinuousAlgebra A] (I : Set A) : Prop :=
  MVAlgebra.mvZero ∈ I ∧
    (∀ ⦃x : A⦄, x ∈ I → ∀ ⦃y : A⦄, y ∈ I → MVAlgebra.mvAdd x y ∈ I) ∧
    (∀ ⦃x : A⦄, x ∈ I → ∀ ⦃y : A⦄, MVAlgebra.mvLe y x → y ∈ I)

/-- Definitional expansion of `IsContinuousIdeal`. -/
theorem isContinuousIdeal_def {A : Type*} [ContinuousAlgebra A] (I : Set A) :
    IsContinuousIdeal I =
      (MVAlgebra.mvZero ∈ I ∧
        (∀ ⦃x : A⦄, x ∈ I → ∀ ⦃y : A⦄, y ∈ I → MVAlgebra.mvAdd x y ∈ I) ∧
        (∀ ⦃x : A⦄, x ∈ I → ∀ ⦃y : A⦄, MVAlgebra.mvLe y x → y ∈ I)) := rfl

/-- Unfolding characterization of `IsContinuousIdeal`. -/
@[simp, grind =]
theorem isContinuousIdeal_iff {A : Type*} [ContinuousAlgebra A] {I : Set A} :
    IsContinuousIdeal I ↔
      MVAlgebra.mvZero ∈ I ∧
        (∀ ⦃x : A⦄, x ∈ I → ∀ ⦃y : A⦄, y ∈ I → MVAlgebra.mvAdd x y ∈ I) ∧
        (∀ ⦃x : A⦄, x ∈ I → ∀ ⦃y : A⦄, MVAlgebra.mvLe y x → y ∈ I) := Iff.rfl

theorem IsContinuousIdeal.mvZero_mem {A : Type*} [ContinuousAlgebra A] {I : Set A}
    (hI : IsContinuousIdeal I) : MVAlgebra.mvZero ∈ I := hI.1

theorem IsContinuousIdeal.mvAdd_mem {A : Type*} [ContinuousAlgebra A] {I : Set A}
    (hI : IsContinuousIdeal I) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    MVAlgebra.mvAdd x y ∈ I := hI.2.1 hx hy

theorem IsContinuousIdeal.mem_of_mvLe {A : Type*} [ContinuousAlgebra A] {I : Set A}
    (hI : IsContinuousIdeal I) {x y : A} (hx : x ∈ I) (hyx : MVAlgebra.mvLe y x) : y ∈ I :=
  hI.2.2 hx hyx

/-- Bundle a subset satisfying `IsContinuousIdeal` as an `MVAlgebra.Ideal A`. -/
def IsContinuousIdeal.toIdeal {A : Type*} [ContinuousAlgebra A] {I : Set A}
    (hI : IsContinuousIdeal I) : MVAlgebra.Ideal A where
  carrier := I
  mvZero_mem' := hI.mvZero_mem
  mvAdd_mem' hx hy := hI.mvAdd_mem hx hy
  mem_of_mvLe' hyx hx := hI.mem_of_mvLe hx hyx

@[simp, norm_cast] theorem IsContinuousIdeal.coe_toIdeal {A : Type*} [ContinuousAlgebra A]
    {I : Set A} (hI : IsContinuousIdeal I) : (hI.toIdeal : Set A) = I := rfl

@[simp, grind =] theorem IsContinuousIdeal.mem_toIdeal {A : Type*} [ContinuousAlgebra A]
    {I : Set A} (hI : IsContinuousIdeal I) {x : A} : x ∈ hI.toIdeal ↔ x ∈ I := Iff.rfl

/-- The carrier of every bundled `MVAlgebra.Ideal A` on a continuous algebra satisfies
`IsContinuousIdeal`. -/
theorem isContinuousIdeal_coe {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) :
    IsContinuousIdeal (I : Set A) :=
  ⟨I.mvZero_mem, fun _ hx _ hy ↦ I.mvAdd_mem hx hy, fun _ hx _ hyx ↦ I.mem_of_mvLe hyx hx⟩

/-- A subset `I : Set A` satisfies `IsContinuousIdeal` if and only if it is the carrier of a
bundled `MVAlgebra.Ideal A`. -/
theorem isContinuousIdeal_iff_exists_ideal {A : Type*} [ContinuousAlgebra A] (I : Set A) :
    IsContinuousIdeal I ↔ ∃ J : MVAlgebra.Ideal A, (J : Set A) = I :=
  ⟨fun hI ↦ ⟨hI.toIdeal, rfl⟩, fun ⟨J, hJ⟩ ↦ hJ ▸ isContinuousIdeal_coe J⟩

/-- Inclusion-preserving order isomorphism between subsets satisfying `IsContinuousIdeal` and
bundled ideals `MVAlgebra.Ideal A`. -/
def continuousIdealOrderIso (A : Type*) [ContinuousAlgebra A] :
    {I : Set A // IsContinuousIdeal I} ≃o MVAlgebra.Ideal A where
  toFun I := I.2.toIdeal
  invFun J := ⟨(J : Set A), isContinuousIdeal_coe J⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := MVAlgebra.Ideal.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem mem_continuousIdealOrderIso {A : Type*} [ContinuousAlgebra A]
    (I : {I : Set A // IsContinuousIdeal I}) (x : A) :
    x ∈ continuousIdealOrderIso A I ↔ x ∈ I.1 := Iff.rfl

@[simp, grind =] theorem coe_continuousIdealOrderIso_symm {A : Type*} [ContinuousAlgebra A]
    (J : MVAlgebra.Ideal A) : ((continuousIdealOrderIso A).symm J).1 = (J : Set A) := rfl

/-- A continuous ideal `I : MVAlgebra.Ideal A` is a *prime continuous ideal* if `(I : Set A)` is a
proper subset of `A` and for all `x, y : A`, either `¬(¬x ⊕ y) ∈ I` or `¬(¬y ⊕ x) ∈ I`. -/
def IsPrimeContinuousIdeal {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) : Prop :=
  (I : Set A) ≠ Set.univ ∧
    ∀ x y : A,
      MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y) ∈ I ∨
        MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) x) ∈ I

/-- Definitional expansion of `IsPrimeContinuousIdeal`. -/
theorem isPrimeContinuousIdeal_def {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) :
    IsPrimeContinuousIdeal I =
      ((I : Set A) ≠ Set.univ ∧
        ∀ x y : A,
          MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y) ∈ I ∨
            MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) x) ∈ I) := rfl

/-- Unfolding characterization of `IsPrimeContinuousIdeal`. -/
@[simp, grind =]
theorem isPrimeContinuousIdeal_iff {A : Type*} [ContinuousAlgebra A] {I : MVAlgebra.Ideal A} :
    IsPrimeContinuousIdeal I ↔
      (I : Set A) ≠ Set.univ ∧
        ∀ x y : A,
          MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y) ∈ I ∨
            MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) x) ∈ I := Iff.rfl

private lemma mvNeg_mvAdd_mvNeg_eq_mvSub {A : Type*} [MVAlgebra A] (x y : A) :
    MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y) = MVAlgebra.mvSub x y := by
  rw [← MVAlgebra.mvImp_def x y, MVAlgebra.mvNeg_mvImp]

/-- A continuous ideal `I : MVAlgebra.Ideal A` satisfies `IsPrimeContinuousIdeal I` if and only if
it is a prime MV-ideal (`I.IsPrime`). -/
theorem isPrimeContinuousIdeal_iff_isPrime {A : Type*} [ContinuousAlgebra A]
    (I : MVAlgebra.Ideal A) : IsPrimeContinuousIdeal I ↔ I.IsPrime := by
  rw [isPrimeContinuousIdeal_iff, I.isPrime_iff_mvSub_mem_or, I.isProper_iff_ne_top]
  have htop : ((⊤ : MVAlgebra.Ideal A) : Set A) = Set.univ :=
    Set.eq_univ_iff_forall.mpr MVAlgebra.Ideal.mem_top
  refine and_congr ?_ (forall₂_congr fun x y ↦ ?_)
  · rw [← htop]; exact SetLike.coe_injective.ne_iff
  · rw [mvNeg_mvAdd_mvNeg_eq_mvSub x y, mvNeg_mvAdd_mvNeg_eq_mvSub y x]

end ContinuousIdeals

/-! ### Section 2: Continuous Homomorphisms, Isomorphisms, Kernels, and Images -/

/-- Bundled *continuous homomorphism* between continuous algebras `A` and `B`: an MV-algebra
homomorphism `h : A → B` additionally preserving the unary operator `ContinuousAlgebra.kappa`. -/
structure ContinuousHom (A B : Type*) [ContinuousAlgebra A] [ContinuousAlgebra B]
    extends MVHom A B where
  /-- Preservation of `ContinuousAlgebra.kappa`. -/
  map_kappa' (x : A) : toFun (ContinuousAlgebra.kappa x) = ContinuousAlgebra.kappa (toFun x)

/-- Underlying `MVHom` of a bundled `ContinuousHom`. -/
add_decl_doc ContinuousHom.toMVHom

namespace ContinuousHom
section Basic
variable {A B C D : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B]
  [ContinuousAlgebra C] [ContinuousAlgebra D]

/-- `FunLike` instance for bundled continuous homomorphisms. -/
instance instFunLike : FunLike (ContinuousHom A B) A B where
  coe h := h.toFun
  coe_injective h₁ h₂ heq := by
    cases h₁ with | mk m₁ _ => cases h₂ with | mk m₂ _ => congr; exact DFunLike.coe_injective heq

theorem toFun_eq_coe (h : ContinuousHom A B) : h.toFun = h := rfl
theorem toMVHom_def (h : ContinuousHom A B) : ⇑h.toMVHom = ⇑h := rfl
@[simp, grind =] theorem toMVHom_apply (h : ContinuousHom A B) (x : A) : h.toMVHom x = h x := rfl
@[simp] theorem coe_mk (f : MVHom A B) (hk) : ⇑(⟨f, hk⟩ : ContinuousHom A B) = ⇑f := rfl

/-- Two continuous homomorphisms are equal if and only if they agree pointwise. -/
@[ext] theorem ext {h₁ h₂ : ContinuousHom A B} (h : ∀ x : A, h₁ x = h₂ x) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ h

@[simp, grind =] theorem map_mvZero (h : ContinuousHom A B) :
    h MVAlgebra.mvZero = MVAlgebra.mvZero := h.map_mvZero'
@[simp, grind =] theorem map_mvOne (h : ContinuousHom A B) :
    h MVAlgebra.mvOne = MVAlgebra.mvOne := h.toMVHom.map_mvOne
@[simp, grind =] theorem map_mvNeg (h : ContinuousHom A B) (x : A) :
    h (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (h x) := h.map_mvNeg' x
@[simp, grind =] theorem map_mvAdd (h : ContinuousHom A B) (x y : A) :
    h (MVAlgebra.mvAdd x y) = MVAlgebra.mvAdd (h x) (h y) := h.map_mvAdd' x y
@[simp, grind =] theorem map_mvMul (h : ContinuousHom A B) (x y : A) :
    h (MVAlgebra.mvMul x y) = MVAlgebra.mvMul (h x) (h y) := h.toMVHom.map_mvMul x y
@[simp, grind =] theorem map_mvSub (h : ContinuousHom A B) (x y : A) :
    h (MVAlgebra.mvSub x y) = MVAlgebra.mvSub (h x) (h y) := h.toMVHom.map_mvSub x y
@[simp, grind =] theorem map_mvImp (h : ContinuousHom A B) (x y : A) :
    h (MVAlgebra.mvImp x y) = MVAlgebra.mvImp (h x) (h y) := h.toMVHom.map_mvImp x y
@[simp, grind =] theorem map_mvSup (h : ContinuousHom A B) (x y : A) :
    h (MVAlgebra.mvSup x y) = MVAlgebra.mvSup (h x) (h y) := h.toMVHom.map_mvSup x y
@[simp, grind =] theorem map_mvInf (h : ContinuousHom A B) (x y : A) :
    h (MVAlgebra.mvInf x y) = MVAlgebra.mvInf (h x) (h y) := h.toMVHom.map_mvInf x y
@[simp, grind =] theorem map_mvDist (h : ContinuousHom A B) (x y : A) :
    h (MVAlgebra.mvDist x y) = MVAlgebra.mvDist (h x) (h y) := h.toMVHom.map_mvDist x y
@[simp, grind =] theorem map_kappa (h : ContinuousHom A B) (x : A) :
    h (ContinuousAlgebra.kappa x) = ContinuousAlgebra.kappa (h x) := h.map_kappa' x
@[simp, grind =] theorem map_dualKappa (h : ContinuousHom A B) (x : A) :
    h (dualKappa x) = dualKappa (h x) := by
  rw [dualKappa_def, map_mvNeg, map_kappa, map_mvNeg, ← dualKappa_def]

/-- Every continuous homomorphism is monotone with respect to `MVAlgebra.mvLe`. -/
theorem map_mvLe (h : ContinuousHom A B) {x y : A} (hxy : MVAlgebra.mvLe x y) :
    MVAlgebra.mvLe (h x) (h y) := h.toMVHom.map_mvLe hxy

/-- Upgrade any `MVHom A B` between continuous algebras to a `ContinuousHom A B` using automatic
preservation of `ContinuousAlgebra.kappa`. -/
def ofMVHom (f : MVHom A B) : ContinuousHom A B where
  toMVHom := f
  map_kappa' := mvHom_map_kappa f

theorem ofMVHom_def (f : MVHom A B) : ⇑(ofMVHom f) = ⇑f := rfl
@[simp, grind =] theorem ofMVHom_apply (f : MVHom A B) (x : A) : ofMVHom f x = f x := rfl
@[simp] theorem toMVHom_ofMVHom (f : MVHom A B) : (ofMVHom f).toMVHom = f := rfl
@[simp] theorem ofMVHom_toMVHom (h : ContinuousHom A B) : ofMVHom h.toMVHom = h := ext fun _ ↦ rfl

/-- Canonical bijection between bundled continuous homomorphisms `ContinuousHom A B` and MV-algebra
homomorphisms `MVHom A B`. -/
def equivMVHom : ContinuousHom A B ≃ MVHom A B where
  toFun := toMVHom
  invFun := ofMVHom
  left_inv := ofMVHom_toMVHom
  right_inv := toMVHom_ofMVHom

theorem equivMVHom_def : ⇑(equivMVHom (A := A) (B := B)) = toMVHom := rfl
@[simp, grind =] theorem equivMVHom_apply (h : ContinuousHom A B) : equivMVHom h = h.toMVHom := rfl
@[simp, grind =] theorem equivMVHom_symm_apply (f : MVHom A B) :
    equivMVHom.symm f = ofMVHom f := rfl

variable (A) in
/-- Identity continuous homomorphism on `A`. -/
protected def id : ContinuousHom A A := ⟨MVHom.id A, fun _ ↦ rfl⟩

/-- `ContinuousHom A A` is inhabited by `ContinuousHom.id A`. -/
instance instInhabited : Inhabited (ContinuousHom A A) := ⟨ContinuousHom.id A⟩
theorem id_def : ⇑(ContinuousHom.id A) = _root_.id := rfl
@[simp, grind =] theorem id_apply (x : A) : ContinuousHom.id A x = x := rfl
@[simp] theorem toMVHom_id : (ContinuousHom.id A).toMVHom = MVHom.id A := rfl

/-- Composition `h ∘ g` of continuous homomorphisms `g : ContinuousHom A B` and
`h : ContinuousHom B C`. -/
def comp (h : ContinuousHom B C) (g : ContinuousHom A B) : ContinuousHom A C where
  toMVHom := h.toMVHom.comp g.toMVHom
  map_kappa' x := (congrArg h (g.map_kappa x)).trans (h.map_kappa (g x))

theorem comp_def (h : ContinuousHom B C) (g : ContinuousHom A B) : ⇑(h.comp g) = h ∘ g := rfl
@[simp, grind =] theorem comp_apply (h : ContinuousHom B C) (g : ContinuousHom A B) (x : A) :
    (h.comp g) x = h (g x) := rfl
@[simp] theorem toMVHom_comp (h : ContinuousHom B C) (g : ContinuousHom A B) :
    (h.comp g).toMVHom = h.toMVHom.comp g.toMVHom := rfl
@[simp] theorem comp_assoc (k : ContinuousHom C D) (h : ContinuousHom B C) (g : ContinuousHom A B) :
    (k.comp h).comp g = k.comp (h.comp g) := rfl
@[simp] theorem comp_id (h : ContinuousHom A B) : h.comp (ContinuousHom.id A) = h := ext fun _ ↦ rfl
@[simp] theorem id_comp (h : ContinuousHom A B) : (ContinuousHom.id B).comp h = h := ext fun _ ↦ rfl

/-- Kernel ideal `h.ker = h ⁻¹' {0}` of a continuous homomorphism `h : ContinuousHom A B`. -/
def ker (h : ContinuousHom A B) : MVAlgebra.Ideal A := MVAlgebra.Ideal.ker h.toMVHom

theorem ker_def (h : ContinuousHom A B) : h.ker = MVAlgebra.Ideal.ker h.toMVHom := rfl
@[simp, norm_cast] theorem coe_ker (h : ContinuousHom A B) :
    (h.ker : Set A) = h ⁻¹' {MVAlgebra.mvZero} := rfl
@[simp, grind =] theorem mem_ker {h : ContinuousHom A B} {x : A} :
    x ∈ h.ker ↔ h x = MVAlgebra.mvZero := Iff.rfl

/-- Preimage `h ⁻¹' {MVAlgebra.mvZero}` of zero under a continuous homomorphism is a continuous
ideal. -/
theorem isContinuousIdeal_preimage_mvZero (h : ContinuousHom A B) :
    IsContinuousIdeal (h ⁻¹' ({MVAlgebra.mvZero} : Set B)) :=
  h.coe_ker ▸ isContinuousIdeal_coe h.ker

/-- A continuous homomorphism `h` has trivial kernel `h.ker = ⊥` if and only if `h` is injective. -/
theorem ker_eq_bot_iff_injective (h : ContinuousHom A B) :
    h.ker = ⊥ ↔ Function.Injective h :=
  MVAlgebra.Ideal.ker_eq_bot_iff_injective h.toMVHom

/-- A continuous homomorphism `h` satisfies `(h.ker : Set A) = {MVAlgebra.mvZero}` if and only if
`h` is injective. -/
theorem coe_ker_eq_singleton_iff_injective (h : ContinuousHom A B) :
    (h.ker : Set A) = {MVAlgebra.mvZero} ↔ Function.Injective h := by
  have hbot : ((⊥ : MVAlgebra.Ideal A) : Set A) = {MVAlgebra.mvZero} := rfl
  rw [← hbot, SetLike.coe_set_eq, ker_eq_bot_iff_injective]

/-- Range continuous subalgebra `Set.range h` of a continuous homomorphism `h`, carrying an induced
`ContinuousAlgebra` instance via `ContinuousSubalgebra.instContinuousAlgebra`. -/
def range (h : ContinuousHom A B) : ContinuousSubalgebra B where
  toMVSubalgebra := h.toMVHom.range
  kappa_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨ContinuousAlgebra.kappa x, h.map_kappa x⟩

theorem range_def (h : ContinuousHom A B) : (h.range : Set B) = Set.range h := rfl
@[simp, norm_cast] theorem coe_range (h : ContinuousHom A B) :
    (h.range : Set B) = Set.range h := rfl
@[simp, grind =] theorem mem_range {h : ContinuousHom A B} {y : B} :
    y ∈ h.range ↔ ∃ x : A, h x = y := Iff.rfl

/-- Surjective codomain restriction of `h : ContinuousHom A B` onto its range continuous subalgebra
`h.range`. -/
def rangeRestrict (h : ContinuousHom A B) : ContinuousHom A h.range where
  toMVHom := h.toMVHom.rangeRestrict
  map_kappa' x := Subtype.ext (h.map_kappa x)

theorem rangeRestrict_def (h : ContinuousHom A B) (x : A) :
    h.rangeRestrict x = ⟨h x, ⟨x, rfl⟩⟩ := rfl
@[simp, grind =] theorem coe_rangeRestrict (h : ContinuousHom A B) (x : A) :
    (h.rangeRestrict x : B) = h x := rfl
theorem rangeRestrict_surjective (h : ContinuousHom A B) :
    Function.Surjective h.rangeRestrict := h.toMVHom.rangeRestrict_surjective
@[simp] theorem ker_rangeRestrict (h : ContinuousHom A B) : h.rangeRestrict.ker = h.ker :=
  MVAlgebra.Ideal.ext fun x ↦ by rw [mem_ker, mem_ker, Subtype.ext_iff]; rfl

end Basic
end ContinuousHom

namespace ContinuousSubalgebra
variable {A : Type*} [ContinuousAlgebra A]

/-- Canonical inclusion `S → A` of a continuous subalgebra as an injective `ContinuousHom`. -/
def subtype (S : ContinuousSubalgebra A) : ContinuousHom S A :=
  ⟨S.toMVSubalgebra.subtype, fun _ ↦ rfl⟩

theorem subtype_def (S : ContinuousSubalgebra A) : ⇑S.subtype = Subtype.val := rfl
@[simp, grind =] theorem subtype_apply (S : ContinuousSubalgebra A) (x : S) :
    S.subtype x = (x : A) := rfl
theorem subtype_injective (S : ContinuousSubalgebra A) : Function.Injective S.subtype :=
  Subtype.val_injective

end ContinuousSubalgebra

/-- Bundled *continuous isomorphism* between continuous algebras `A` and `B`: a bijection `A ≃ B`
that is a continuous homomorphism. -/
structure ContinuousEquiv (A B : Type*) [ContinuousAlgebra A] [ContinuousAlgebra B]
    extends A ≃ B, ContinuousHom A B

/-- Underlying bijection `A ≃ B` of a `ContinuousEquiv`. -/
add_decl_doc ContinuousEquiv.toEquiv

/-- Underlying `ContinuousHom A B` of a `ContinuousEquiv`. -/
add_decl_doc ContinuousEquiv.toContinuousHom

namespace ContinuousEquiv
section Basic
variable {A B C : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B] [ContinuousAlgebra C]

/-- `EquivLike` instance for bundled continuous isomorphisms. -/
instance instEquivLike : EquivLike (ContinuousEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h

/-- Extensionality for `ContinuousEquiv A B`. -/
@[ext] theorem ext {e₁ e₂ : ContinuousEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toEquiv_apply (e : ContinuousEquiv A B) (x : A) : e.toEquiv x = e x := rfl
theorem toContinuousHom_def (e : ContinuousEquiv A B) : ⇑e.toContinuousHom = ⇑e := rfl
@[simp, grind =] theorem toContinuousHom_apply (e : ContinuousEquiv A B) (x : A) :
    e.toContinuousHom x = e x := rfl
theorem injective (e : ContinuousEquiv A B) : Function.Injective e := EquivLike.injective e
theorem surjective (e : ContinuousEquiv A B) : Function.Surjective e := EquivLike.surjective e
theorem bijective (e : ContinuousEquiv A B) : Function.Bijective e := EquivLike.bijective e

@[simp, grind =] theorem map_mvZero (e : ContinuousEquiv A B) :
    e MVAlgebra.mvZero = MVAlgebra.mvZero := e.map_mvZero'
@[simp, grind =] theorem map_mvOne (e : ContinuousEquiv A B) :
    e MVAlgebra.mvOne = MVAlgebra.mvOne := e.toContinuousHom.map_mvOne
@[simp, grind =] theorem map_mvNeg (e : ContinuousEquiv A B) (x : A) :
    e (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (e x) := e.map_mvNeg' x
@[simp, grind =] theorem map_mvAdd (e : ContinuousEquiv A B) (x y : A) :
    e (MVAlgebra.mvAdd x y) = MVAlgebra.mvAdd (e x) (e y) := e.map_mvAdd' x y
@[simp, grind =] theorem map_mvMul (e : ContinuousEquiv A B) (x y : A) :
    e (MVAlgebra.mvMul x y) = MVAlgebra.mvMul (e x) (e y) := e.toContinuousHom.map_mvMul x y
@[simp, grind =] theorem map_mvSub (e : ContinuousEquiv A B) (x y : A) :
    e (MVAlgebra.mvSub x y) = MVAlgebra.mvSub (e x) (e y) := e.toContinuousHom.map_mvSub x y
@[simp, grind =] theorem map_mvImp (e : ContinuousEquiv A B) (x y : A) :
    e (MVAlgebra.mvImp x y) = MVAlgebra.mvImp (e x) (e y) := e.toContinuousHom.map_mvImp x y
@[simp, grind =] theorem map_mvSup (e : ContinuousEquiv A B) (x y : A) :
    e (MVAlgebra.mvSup x y) = MVAlgebra.mvSup (e x) (e y) := e.toContinuousHom.map_mvSup x y
@[simp, grind =] theorem map_mvInf (e : ContinuousEquiv A B) (x y : A) :
    e (MVAlgebra.mvInf x y) = MVAlgebra.mvInf (e x) (e y) := e.toContinuousHom.map_mvInf x y
@[simp, grind =] theorem map_mvDist (e : ContinuousEquiv A B) (x y : A) :
    e (MVAlgebra.mvDist x y) = MVAlgebra.mvDist (e x) (e y) := e.toContinuousHom.map_mvDist x y
@[simp, grind =] theorem map_kappa (e : ContinuousEquiv A B) (x : A) :
    e (ContinuousAlgebra.kappa x) = ContinuousAlgebra.kappa (e x) := e.map_kappa' x

/-- Underlying `MVEquiv A B` of a `ContinuousEquiv A B`. -/
def toMVEquiv (e : ContinuousEquiv A B) : MVEquiv A B :=
  ⟨e.toEquiv, e.map_mvZero', e.map_mvNeg', e.map_mvAdd'⟩

theorem toMVEquiv_def (e : ContinuousEquiv A B) : ⇑e.toMVEquiv = ⇑e := rfl
@[simp, grind =] theorem toMVEquiv_apply (e : ContinuousEquiv A B) (x : A) :
    e.toMVEquiv x = e x := rfl

/-- Upgrade any `MVEquiv A B` between continuous algebras to a `ContinuousEquiv A B`. -/
def ofMVEquiv (e : MVEquiv A B) : ContinuousEquiv A B :=
  ⟨e.toEquiv, e.map_mvZero', e.map_mvNeg', e.map_mvAdd', mvHom_map_kappa e.toMVHom⟩

theorem ofMVEquiv_def (e : MVEquiv A B) : ⇑(ofMVEquiv e) = ⇑e := rfl
@[simp, grind =] theorem ofMVEquiv_apply (e : MVEquiv A B) (x : A) : ofMVEquiv e x = e x := rfl

/-- Canonical bijection between `ContinuousEquiv A B` and `MVEquiv A B`. -/
def equivMVEquiv : ContinuousEquiv A B ≃ MVEquiv A B where
  toFun := toMVEquiv
  invFun := ofMVEquiv
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := MVEquiv.ext fun _ ↦ rfl

theorem equivMVEquiv_def : ⇑(equivMVEquiv (A := A) (B := B)) = toMVEquiv := rfl
@[simp, grind =] theorem equivMVEquiv_apply (e : ContinuousEquiv A B) :
    equivMVEquiv e = e.toMVEquiv := rfl
@[simp, grind =] theorem equivMVEquiv_symm_apply (e : MVEquiv A B) :
    equivMVEquiv.symm e = ofMVEquiv e := rfl

variable (A) in
/-- Identity continuous isomorphism on `A`. -/
@[refl] def refl : ContinuousEquiv A A :=
  ⟨Equiv.refl A, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem refl_def : ⇑(ContinuousEquiv.refl A) = _root_.id := rfl
@[simp, grind =] theorem refl_apply (x : A) : ContinuousEquiv.refl A x = x := rfl

/-- Inverse of a continuous isomorphism `e : ContinuousEquiv A B`. -/
@[symm] def symm (e : ContinuousEquiv A B) : ContinuousEquiv B A where
  toEquiv := e.toEquiv.symm
  map_mvZero' := e.toMVEquiv.symm.map_mvZero'
  map_mvNeg' := e.toMVEquiv.symm.map_mvNeg'
  map_mvAdd' := e.toMVEquiv.symm.map_mvAdd'
  map_kappa' y := e.toEquiv.injective <|
    (e.right_inv (ContinuousAlgebra.kappa y)).trans
      ((congrArg ContinuousAlgebra.kappa (e.right_inv y).symm).trans (e.map_kappa' _).symm)

theorem symm_def (e : ContinuousEquiv A B) : ⇑e.symm = e.invFun := rfl
@[simp, grind =] theorem symm_apply_apply (e : ContinuousEquiv A B) (x : A) :
    e.symm (e x) = x := e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : ContinuousEquiv A B) (y : B) :
    e (e.symm y) = y := e.right_inv y
@[simp] theorem symm_symm (e : ContinuousEquiv A B) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of continuous isomorphisms. -/
@[trans] def trans (e₁ : ContinuousEquiv A B) (e₂ : ContinuousEquiv B C) : ContinuousEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mvZero' := (e₂.toContinuousHom.comp e₁.toContinuousHom).map_mvZero
  map_mvNeg' := (e₂.toContinuousHom.comp e₁.toContinuousHom).map_mvNeg
  map_mvAdd' := (e₂.toContinuousHom.comp e₁.toContinuousHom).map_mvAdd
  map_kappa' := (e₂.toContinuousHom.comp e₁.toContinuousHom).map_kappa

theorem trans_def (e₁ : ContinuousEquiv A B) (e₂ : ContinuousEquiv B C) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl
@[simp, grind =] theorem trans_apply (e₁ : ContinuousEquiv A B) (e₂ : ContinuousEquiv B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Construct a `ContinuousEquiv A B` from a bijective `ContinuousHom A B`. -/
noncomputable def ofBijective (h : ContinuousHom A B) (hb : Function.Bijective h) :
    ContinuousEquiv A B :=
  ⟨Equiv.ofBijective h hb, h.map_mvZero, h.map_mvNeg, h.map_mvAdd, h.map_kappa⟩

theorem ofBijective_def (h : ContinuousHom A B) (hb : Function.Bijective h) :
    ⇑(ofBijective h hb) = ⇑h := rfl
@[simp, grind =] theorem ofBijective_apply (h : ContinuousHom A B) (hb : Function.Bijective h)
    (x : A) : ofBijective h hb x = h x := rfl

/-- An injective continuous homomorphism `h : ContinuousHom A B` induces a continuous isomorphism
`A ≃ h.range`. -/
noncomputable def ofInjective (h : ContinuousHom A B) (hh : Function.Injective h) :
    ContinuousEquiv A h.range :=
  ofBijective h.rangeRestrict ⟨fun _ _ heq ↦ hh (congrArg Subtype.val heq),
    h.rangeRestrict_surjective⟩

@[simp, grind =] theorem coe_ofInjective_apply (h : ContinuousHom A B) (hh : Function.Injective h)
    (x : A) : (ofInjective h hh x : B) = h x := rfl

/-- Every continuous isomorphism preserves and reflects `MVAlgebra.mvLe`. -/
@[simp, grind =] theorem map_mvLe_iff (e : ContinuousEquiv A B) {x y : A} :
    MVAlgebra.mvLe (e x) (e y) ↔ MVAlgebra.mvLe x y := e.toMVEquiv.map_mvLe_iff

/-- Continuous isomorphisms preserve and reflect `IsContinuousChain`. -/
theorem isContinuousChain_iff_of_equiv (e : ContinuousEquiv A B) :
    IsContinuousChain A ↔ IsContinuousChain B := by
  rw [isContinuousChain_iff, isContinuousChain_iff]
  exact ⟨fun h b₁ b₂ ↦ by simpa only [← e.symm.map_mvLe_iff] using h (e.symm b₁) (e.symm b₂),
    fun h a₁ a₂ ↦ by simpa only [e.map_mvLe_iff] using h (e a₁) (e a₂)⟩

end Basic
end ContinuousEquiv

/-! ### Section 3: Congruence `≡_I` and Quotient Continuous Algebras `A / I` -/

section QuotientContinuousAlgebra

/-- Ideal congruence relation `x ≡_I y` defined by `¬(¬x ⊕ y) ⊕ ¬(¬y ⊕ x) ∈ I`. -/
def idealRel {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) (x y : A) : Prop :=
  MVAlgebra.mvAdd
    (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y))
    (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) x)) ∈ I

/-- Definitional expansion of `idealRel`. -/
theorem idealRel_def {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) (x y : A) :
    idealRel I x y =
      (MVAlgebra.mvAdd
        (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y))
        (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) x)) ∈ I) := rfl

private lemma mvAdd_mvNeg_mvImp_eq_mvDist {A : Type*} [MVAlgebra A] (x y : A) :
    MVAlgebra.mvAdd
      (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) y))
      (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg y) x)) = MVAlgebra.mvDist x y := by
  rw [mvNeg_mvAdd_mvNeg_eq_mvSub x y, mvNeg_mvAdd_mvNeg_eq_mvSub y x, ← MVAlgebra.mvDist_def]

/-- `idealRel I x y` holds if and only if Chang's distance `MVAlgebra.mvDist x y` belongs to `I`. -/
@[simp, grind =] theorem idealRel_iff_mvDist_mem {A : Type*} [ContinuousAlgebra A]
    (I : MVAlgebra.Ideal A) (x y : A) : idealRel I x y ↔ MVAlgebra.mvDist x y ∈ I := by
  rw [idealRel_def, mvAdd_mvNeg_mvImp_eq_mvDist]

/-- `idealRel I` coincides with the relation of `I.setoid`. -/
theorem idealRel_iff_setoid {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) (x y : A) :
    idealRel I x y ↔ I.setoid.r x y := by
  rw [idealRel_iff_mvDist_mem, I.setoid_rel_iff]

/-- Equality of binary predicates `idealRel I = I.setoid.r`. -/
theorem idealRel_eq_setoid_rel {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) :
    idealRel I = I.setoid.r :=
  funext fun x ↦ funext fun y ↦ propext (idealRel_iff_setoid I x y)

theorem idealRel_refl {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) (x : A) :
    idealRel I x x := (idealRel_iff_setoid I x x).mpr (I.setoid.iseqv.refl x)

theorem idealRel_symm {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) {x y : A}
    (h : idealRel I x y) : idealRel I y x :=
  (idealRel_iff_setoid I y x).mpr (I.setoid.iseqv.symm ((idealRel_iff_setoid I x y).mp h))

theorem idealRel_trans {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) {x y z : A}
    (hxy : idealRel I x y) (hyz : idealRel I y z) : idealRel I x z :=
  (idealRel_iff_setoid I x z).mpr
    (I.setoid.iseqv.trans ((idealRel_iff_setoid I x y).mp hxy)
      ((idealRel_iff_setoid I y z).mp hyz))

/-- `idealRel I` is an equivalence relation on `A`. -/
theorem equivalence_idealRel {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) :
    Equivalence (idealRel I) := ⟨idealRel_refl I, idealRel_symm I, idealRel_trans I⟩

/-- Two elements have the same class in `I.Quotient` if and only if `idealRel I x y`. -/
theorem quotientMk_eq_iff_idealRel {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A)
    {x y : A} : I.quotientMk x = I.quotientMk y ↔ idealRel I x y :=
  I.quotientMk_eq_iff.trans (idealRel_iff_mvDist_mem I x y).symm

/-- Subadditivity of truncated difference under `ContinuousAlgebra.kappa`:
`(κ x ⊖ κ y) ≤ (x ⊖ y)`, derived directly from `(¬κ x ⊕ κ y) ⊕ ¬(¬x ⊕ y) = ¬0`. -/
theorem mvSub_kappa_le {A : Type*} [ContinuousAlgebra A] (x y : A) :
    MVAlgebra.mvLe
      (MVAlgebra.mvSub (ContinuousAlgebra.kappa x) (ContinuousAlgebra.kappa y))
      (MVAlgebra.mvSub x y) := by
  rw [← mvNeg_mvAdd_mvNeg_eq_mvSub, ← mvNeg_mvAdd_mvNeg_eq_mvSub, MVAlgebra.mvLe_def,
    MVAlgebra.mvNeg_neg]
  exact ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne x y

/-- `ContinuousAlgebra.kappa` is 1-Lipschitz with respect to Chang's symmetric distance:
`d(κ x, κ y) ≤ d(x, y)`. -/
theorem mvDist_kappa_le {A : Type*} [ContinuousAlgebra A] (x y : A) :
    MVAlgebra.mvLe
      (MVAlgebra.mvDist (ContinuousAlgebra.kappa x) (ContinuousAlgebra.kappa y))
      (MVAlgebra.mvDist x y) := by
  rw [MVAlgebra.mvDist_def, MVAlgebra.mvDist_def]
  exact MVAlgebra.mvAdd_mono (mvSub_kappa_le x y) (mvSub_kappa_le y x)

/-- `idealRel I` is a congruence with respect to `ContinuousAlgebra.kappa`. -/
theorem idealRel_kappa {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) {x x' : A}
    (h : idealRel I x x') :
    idealRel I (ContinuousAlgebra.kappa x) (ContinuousAlgebra.kappa x') := by
  rw [idealRel_iff_mvDist_mem] at h ⊢
  exact I.mem_of_mvLe (mvDist_kappa_le x x') h

/-- Induced `ContinuousAlgebra` structure on the quotient `I.Quotient` (`A / I`) of a continuous
algebra `A` by a continuous ideal `I : MVAlgebra.Ideal A`, with `κ_I [x]_I = [κ x]_I`. -/
instance instContinuousAlgebraQuotient {A : Type*} [ContinuousAlgebra A]
    (I : MVAlgebra.Ideal A) : ContinuousAlgebra I.Quotient where
  toMVAlgebra := MVAlgebra.Ideal.instMVAlgebraQuotient I
  kappa := @_root_.Quotient.map A A I.setoid I.setoid ContinuousAlgebra.kappa
    fun x x' h ↦ I.mem_of_mvLe (mvDist_kappa_le x x') h
  kappa_eq_mvAdd_mvNeg_kappa q := I.quotient_induction_on q fun x ↦
    congrArg I.quotientMk (ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa x)
  mvAdd_mvImp_kappa_mvSub_eq_mvOne q₁ q₂ := I.quotient_induction_on q₁ fun x ↦
    I.quotient_induction_on q₂ fun y ↦
      congrArg I.quotientMk (ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne x y)

@[simp, grind =] theorem quotientMk_kappa {A : Type*} [ContinuousAlgebra A]
    (I : MVAlgebra.Ideal A) (x : A) :
    I.quotientMk (ContinuousAlgebra.kappa x) = ContinuousAlgebra.kappa (I.quotientMk x) := rfl

/-- Canonical surjective continuous homomorphism `x ↦ [x]_I` from `A` onto `I.Quotient`. -/
def quotientContinuousHom {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) :
    ContinuousHom A I.Quotient := ⟨I.quotientMkHom, fun _ ↦ rfl⟩

theorem quotientContinuousHom_def {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A) :
    ⇑(quotientContinuousHom I) = I.quotientMk := rfl
@[simp, grind =] theorem quotientContinuousHom_apply {A : Type*} [ContinuousAlgebra A]
    (I : MVAlgebra.Ideal A) (x : A) : quotientContinuousHom I x = I.quotientMk x := rfl
theorem quotientContinuousHom_surjective {A : Type*} [ContinuousAlgebra A]
    (I : MVAlgebra.Ideal A) : Function.Surjective (quotientContinuousHom I) :=
  I.quotientMk_surjective
@[simp] theorem ker_quotientContinuousHom {A : Type*} [ContinuousAlgebra A]
    (I : MVAlgebra.Ideal A) : (quotientContinuousHom I).ker = I := I.ker_quotientMkHom

/-- Universal quotient lifting for continuous homomorphisms: any `h : ContinuousHom A B` vanishing
on `I` (`I ≤ h.ker`) descends uniquely to `I.Quotient → B`. -/
def quotientContinuousLift {A B : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B]
    (I : MVAlgebra.Ideal A) (h : ContinuousHom A B) (hh : I ≤ h.ker) :
    ContinuousHom I.Quotient B where
  toMVHom := I.quotientLift h.toMVHom hh
  map_kappa' q := I.quotient_induction_on q fun x ↦ h.map_kappa x

@[simp, grind =] theorem quotientContinuousLift_quotientMk {A B : Type*} [ContinuousAlgebra A]
    [ContinuousAlgebra B] (I : MVAlgebra.Ideal A) (h : ContinuousHom A B) (hh : I ≤ h.ker)
    (x : A) : quotientContinuousLift I h hh (I.quotientMk x) = h x := rfl

@[simp] theorem quotientContinuousLift_comp_quotientContinuousHom {A B : Type*}
    [ContinuousAlgebra A] [ContinuousAlgebra B] (I : MVAlgebra.Ideal A) (h : ContinuousHom A B)
    (hh : I ≤ h.ker) : (quotientContinuousLift I h hh).comp (quotientContinuousHom I) = h :=
  ContinuousHom.ext fun _ ↦ rfl

theorem quotientContinuousLift_unique {A B : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B]
    (I : MVAlgebra.Ideal A) {h : ContinuousHom A B} (hh : I ≤ h.ker)
    {g : ContinuousHom I.Quotient B} (hg : g.comp (quotientContinuousHom I) = h) :
    g = quotientContinuousLift I h hh := by
  ext q; induction q using I.quotient_induction_on with | _ x => exact DFunLike.congr_fun hg x

/-- Universal mapping bijection `{h : ContinuousHom A B // I ≤ h.ker} ≃ ContinuousHom I.Quotient B`
for quotient continuous algebras. -/
def quotientContinuousLiftEquiv {A : Type*} [ContinuousAlgebra A] (I : MVAlgebra.Ideal A)
    (B : Type*) [ContinuousAlgebra B] :
    {h : ContinuousHom A B // I ≤ h.ker} ≃ ContinuousHom I.Quotient B where
  toFun h := quotientContinuousLift I h.1 h.2
  invFun g := ⟨g.comp (quotientContinuousHom I), fun x hx ↦ by
    rw [ContinuousHom.mem_ker, ContinuousHom.comp_apply, quotientContinuousHom_apply,
      I.quotientMk_eq_zero_iff.mpr hx, g.map_mvZero]⟩
  left_inv h := Subtype.ext (quotientContinuousLift_comp_quotientContinuousHom I h.1 h.2)
  right_inv g := (quotientContinuousLift_unique I _ rfl).symm

/-- Canonical continuous isomorphism `h.ker.Quotient ≃ B` induced by a surjective continuous
homomorphism `h : ContinuousHom A B`. -/
noncomputable def quotientKerContinuousEquivOfSurjective {A B : Type*} [ContinuousAlgebra A]
    [ContinuousAlgebra B] (h : ContinuousHom A B) (hh : Function.Surjective h) :
    ContinuousEquiv h.ker.Quotient B :=
  ContinuousEquiv.ofBijective (quotientContinuousLift h.ker h le_rfl)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using h.ker.quotient_induction_on with | _ x =>
      induction q₂ using h.ker.quotient_induction_on with | _ y =>
      have hxy : h x = h y := hq
      rw [h.ker.quotientMk_eq_iff, ContinuousHom.mem_ker, h.map_mvDist, hxy,
        MVAlgebra.mvDist_self],
     fun b ↦ by obtain ⟨x, rfl⟩ := hh b; exact ⟨h.ker.quotientMk x, rfl⟩⟩

@[simp, grind =] theorem quotientKerContinuousEquivOfSurjective_quotientMk {A B : Type*}
    [ContinuousAlgebra A] [ContinuousAlgebra B] (h : ContinuousHom A B)
    (hh : Function.Surjective h) (x : A) :
    quotientKerContinuousEquivOfSurjective h hh (h.ker.quotientMk x) = h x := rfl

/-- **First Isomorphism Theorem** for continuous algebras: for any continuous homomorphism
`h : ContinuousHom A B`, `h.ker.Quotient` is continuously isomorphic to `h.range`. -/
noncomputable def quotientKerContinuousEquivRange {A B : Type*} [ContinuousAlgebra A]
    [ContinuousAlgebra B] (h : ContinuousHom A B) :
    ContinuousEquiv h.ker.Quotient h.range :=
  ContinuousEquiv.ofBijective
    (quotientContinuousLift h.ker h.rangeRestrict h.ker_rangeRestrict.symm.le)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using h.ker.quotient_induction_on with | _ x =>
      induction q₂ using h.ker.quotient_induction_on with | _ y =>
      have hxy : h x = h y := congrArg Subtype.val hq
      rw [h.ker.quotientMk_eq_iff, ContinuousHom.mem_ker, h.map_mvDist, hxy,
        MVAlgebra.mvDist_self],
     fun y ↦ by obtain ⟨x, rfl⟩ := h.rangeRestrict_surjective y; exact ⟨h.ker.quotientMk x, rfl⟩⟩

@[simp, grind =] theorem coe_quotientKerContinuousEquivRange_quotientMk {A B : Type*}
    [ContinuousAlgebra A] [ContinuousAlgebra B] (h : ContinuousHom A B) (x : A) :
    (quotientKerContinuousEquivRange h (h.ker.quotientMk x) : B) = h x := rfl

/-- For every prime ideal `I` of a continuous algebra `A`, the quotient `I.Quotient` is a
continuous chain. -/
theorem isContinuousChain_quotient_of_isPrime {A : Type*} [ContinuousAlgebra A]
    {I : MVAlgebra.Ideal A} (hI : I.IsPrime) : IsContinuousChain I.Quotient :=
  ((isMVChain_iff_nontrivial_and_isContinuousChain I.Quotient).mp
    (I.isMVChain_quotient_iff_isPrime.mpr hI)).2

/-- An ideal `I` of a continuous algebra `A` is prime if and only if `I.Quotient` is nontrivial and
a continuous chain. -/
theorem nontrivial_and_isContinuousChain_quotient_iff_isPrime {A : Type*} [ContinuousAlgebra A]
    (I : MVAlgebra.Ideal A) :
    (Nontrivial I.Quotient ∧ IsContinuousChain I.Quotient) ↔ I.IsPrime :=
  (isMVChain_iff_nontrivial_and_isContinuousChain I.Quotient).symm.trans
    I.isMVChain_quotient_iff_isPrime

/-- For any proper ideal `I ≠ ⊤` of a continuous algebra `A`, `I.Quotient` is a continuous chain if
and only if `I` is prime. -/
theorem isContinuousChain_quotient_iff_isPrime {A : Type*} [ContinuousAlgebra A]
    {I : MVAlgebra.Ideal A} (hI : I ≠ ⊤) : IsContinuousChain I.Quotient ↔ I.IsPrime := by
  have hnt : Nontrivial I.Quotient :=
    I.nontrivial_quotient_iff_isProper.mpr (I.isProper_iff_ne_top.mpr hI)
  rw [← nontrivial_and_isContinuousChain_quotient_iff_isPrime]
  exact ⟨fun hc ↦ ⟨hnt, hc⟩, And.right⟩

end QuotientContinuousAlgebra

/-! ### Section 4: Direct Products, Projections, Subdirect Products, and Representation Theorem -/

section SubdirectProducts

/-- Coordinatewise `ContinuousAlgebra` structure on the indexed direct product `∀ i, α i` of a
family of continuous algebras. -/
instance instContinuousAlgebraPi {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)] :
    ContinuousAlgebra (∀ i, α i) where
  toMVAlgebra := MVAlgebra.instMVAlgebraPi
  kappa f i := ContinuousAlgebra.kappa (f i)
  kappa_eq_mvAdd_mvNeg_kappa f :=
    funext fun i ↦ ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa (f i)
  mvAdd_mvImp_kappa_mvSub_eq_mvOne f g :=
    funext fun i ↦ ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne (f i) (g i)

@[simp, grind =] theorem kappa_pi_apply {ι : Type*} {α : ι → Type*}
    [∀ i, ContinuousAlgebra (α i)] (f : ∀ i, α i) (j : ι) :
    (ContinuousAlgebra.kappa f) j = ContinuousAlgebra.kappa (f j) := rfl

namespace ContinuousHom

/-- Coordinate projection `π_j : (∀ i, α i) → α j` (`f ↦ f j`) as a bundled continuous
homomorphism. -/
def piProj {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)] (j : ι) :
    ContinuousHom (∀ i, α i) (α j) := ⟨MVHom.eval α j, fun _ ↦ rfl⟩

theorem piProj_def {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)] (j : ι) :
    ⇑(piProj (α := α) j) = Function.eval j := rfl
@[simp, grind =] theorem piProj_apply {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    (j : ι) (f : ∀ i, α i) : piProj j f = f j := rfl

/-- Universal product pairing `C → ∀ i, α i` induced by a family `f : ∀ i, ContinuousHom C (α i)`
of continuous homomorphisms. -/
def pi {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    {C : Type*} [ContinuousAlgebra C] (f : ∀ i : ι, ContinuousHom C (α i)) :
    ContinuousHom C (∀ i, α i) where
  toMVHom := MVHom.pi fun i ↦ (f i).toMVHom
  map_kappa' x := funext fun i ↦ (f i).map_kappa x

theorem pi_def {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    {C : Type*} [ContinuousAlgebra C] (f : ∀ i : ι, ContinuousHom C (α i)) :
    ⇑(pi f) = fun c i ↦ f i c := rfl
@[simp, grind =] theorem pi_apply {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    {C : Type*} [ContinuousAlgebra C] (f : ∀ i : ι, ContinuousHom C (α i)) (c : C) (j : ι) :
    pi f c j = f j c := rfl
@[simp] theorem piProj_comp_pi {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    {C : Type*} [ContinuousAlgebra C] (f : ∀ i : ι, ContinuousHom C (α i)) (j : ι) :
    (piProj j).comp (pi f) = f j := ext fun _ ↦ rfl

/-- Universal mapping property of indexed products of continuous algebras:
`ContinuousHom C (∀ i, α i) ≃ ∀ i, ContinuousHom C (α i)`. -/
def piEquiv {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    {C : Type*} [ContinuousAlgebra C] :
    ContinuousHom C (∀ i, α i) ≃ ∀ i : ι, ContinuousHom C (α i) where
  toFun h i := (piProj i).comp h
  invFun := pi
  left_inv _ := ext fun _ ↦ rfl
  right_inv f := funext fun i ↦ piProj_comp_pi f i

theorem piEquiv_def {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    {C : Type*} [ContinuousAlgebra C] (h : ContinuousHom C (∀ i, α i)) :
    piEquiv h = fun i ↦ (piProj i).comp h := rfl
@[simp, grind =] theorem piEquiv_apply {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    {C : Type*} [ContinuousAlgebra C] (h : ContinuousHom C (∀ i, α i)) (i : ι) :
    piEquiv h i = (piProj i).comp h := rfl
@[simp, grind =] theorem piEquiv_symm_apply {ι : Type*} {α : ι → Type*}
    [∀ i, ContinuousAlgebra (α i)] {C : Type*} [ContinuousAlgebra C]
    (f : ∀ i : ι, ContinuousHom C (α i)) : piEquiv.symm f = pi f := rfl

end ContinuousHom

/-- A continuous algebra `A` is a *subdirect product* of an indexed family `α : ι → Type*` of
continuous algebras if there exists an injective continuous homomorphism `h : A → ∀ i, α i` whose
coordinate compositions `π_j ∘ h` are surjective for every `j : ι`. -/
def IsSubdirectProduct {A : Type*} [ContinuousAlgebra A] {ι : Type*}
    (α : ι → Type*) [∀ i, ContinuousAlgebra (α i)] : Prop :=
  ∃ h : ContinuousHom A (∀ i, α i), Function.Injective h ∧
    ∀ j : ι, Function.Surjective (ContinuousHom.piProj j ∘ h)

/-- Definitional expansion of `IsSubdirectProduct`. -/
theorem isSubdirectProduct_def {A : Type*} [ContinuousAlgebra A] {ι : Type*}
    (α : ι → Type*) [∀ i, ContinuousAlgebra (α i)] :
    IsSubdirectProduct (A := A) α =
      (∃ h : ContinuousHom A (∀ i, α i), Function.Injective h ∧
        ∀ j : ι, Function.Surjective (ContinuousHom.piProj j ∘ h)) := rfl

/-- Unfolding characterization of `IsSubdirectProduct`. -/
@[simp, grind =] theorem isSubdirectProduct_iff {A : Type*} [ContinuousAlgebra A] {ι : Type*}
    {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)] :
    IsSubdirectProduct (A := A) α ↔
      ∃ h : ContinuousHom A (∀ i, α i), Function.Injective h ∧
        ∀ j : ι, Function.Surjective (ContinuousHom.piProj j ∘ h) := Iff.rfl

/-- Characterization of `IsSubdirectProduct` via bundled composition
`(ContinuousHom.piProj j).comp h`. -/
theorem isSubdirectProduct_iff_comp {A : Type*} [ContinuousAlgebra A] {ι : Type*}
    {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)] :
    IsSubdirectProduct (A := A) α ↔
      ∃ h : ContinuousHom A (∀ i, α i), Function.Injective h ∧
        ∀ j : ι, Function.Surjective ((ContinuousHom.piProj j).comp h) := Iff.rfl

/-- Any subdirect product representation of a nontrivial continuous algebra has a nonempty index
set. -/
theorem IsSubdirectProduct.nonempty_index_of_nontrivial {A : Type*} [ContinuousAlgebra A]
    [Nontrivial A] {ι : Type*} {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)]
    (hsub : IsSubdirectProduct (A := A) α) : Nonempty ι := by
  obtain ⟨h, hinj, _⟩ := hsub
  by_contra hemp
  have : IsEmpty ι := not_nonempty_iff.mp hemp
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial A›
  exact hxy (hinj (funext fun i ↦ isEmptyElim i))

/-- Ideal characterization of subdirect products: a continuous algebra `A` is a subdirect product
of `{α i}_{i ∈ ι}` if and only if there exists a family `J : ι → MVAlgebra.Ideal A` of continuous
ideals of `A` such that each `α i` is continuously isomorphic to `(J i).Quotient` and
`⋂ i, J i = {0}`. -/
theorem isSubdirectProduct_iff_exists_ideals {A : Type*} [ContinuousAlgebra A] {ι : Type*}
    {α : ι → Type*} [∀ i, ContinuousAlgebra (α i)] :
    IsSubdirectProduct (A := A) α ↔
      ∃ J : ι → MVAlgebra.Ideal A,
        (∀ i : ι, Nonempty (ContinuousEquiv (α i) (J i).Quotient)) ∧
        (⋂ i : ι, (J i : Set A)) = {MVAlgebra.mvZero} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hinj, hsurj⟩
    let J : ι → MVAlgebra.Ideal A := fun j ↦ ((ContinuousHom.piProj j).comp h).ker
    refine ⟨J, fun j ↦ ⟨(quotientKerContinuousEquivOfSurjective
      ((ContinuousHom.piProj j).comp h) (hsurj j)).symm⟩, ?_⟩
    ext x
    rw [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx i ↦ hx ▸ (J i).mvZero_mem⟩
    have hfx : h x = MVAlgebra.mvZero := funext fun i ↦ hx i
    exact hinj (hfx.trans h.map_mvZero.symm)
  · rintro ⟨J, hequiv, hinter⟩
    classical
    let Φ : ∀ i : ι, ContinuousEquiv (J i).Quotient (α i) :=
      fun i ↦ (Classical.choice (hequiv i)).symm
    let h : ContinuousHom A (∀ i, α i) :=
      ContinuousHom.pi fun i ↦ (Φ i).toContinuousHom.comp (quotientContinuousHom (J i))
    refine ⟨h, ?_, fun j ↦ ?_⟩
    · refine (ContinuousHom.coe_ker_eq_singleton_iff_injective h).mp ?_
      rw [← hinter]
      ext x
      rw [SetLike.mem_coe, ContinuousHom.mem_ker, Set.mem_iInter, funext_iff]
      refine forall_congr' fun i ↦ ?_
      rw [ContinuousHom.pi_apply, ContinuousHom.comp_apply, ContinuousEquiv.toContinuousHom_apply,
        quotientContinuousHom_apply, MVAlgebra.mvZero_pi_apply, ← (Φ i).map_mvZero,
        (Φ i).injective.eq_iff, (J i).quotientMk_eq_zero_iff, SetLike.mem_coe]
    · change Function.Surjective (⇑((ContinuousHom.piProj j).comp h))
      rw [ContinuousHom.piProj_comp_pi, ContinuousHom.comp_def, ContinuousEquiv.toContinuousHom_def]
      exact (Φ j).surjective.comp (quotientContinuousHom_surjective (J j))

/-! ### Subdirect Representation Theorem for Continuous Algebras -/

/-- Every nontrivial continuous algebra admits at least one prime continuous ideal. -/
theorem nonempty_primeIdeals_of_nontrivial (A : Type*) [ContinuousAlgebra A] [Nontrivial A] :
    Nonempty {P : MVAlgebra.Ideal A // P.IsPrime} := by
  obtain ⟨M, hM⟩ := MVAlgebra.exists_isMaximal_of_nontrivial A
  exact ⟨⟨M, hM.isPrime⟩⟩

/-- Prime ideal separation from zero in a continuous algebra: for every `a ≠ 0`, there exists a
prime ideal `P` of `A` such that `a ∉ P`. -/
theorem exists_isPrime_notMem_of_ne_mvZero {A : Type*} [ContinuousAlgebra A] {a : A}
    (ha : a ≠ MVAlgebra.mvZero) : ∃ P : MVAlgebra.Ideal A, P.IsPrime ∧ a ∉ P := by
  have ha_bot : a ∉ (⊥ : MVAlgebra.Ideal A) := by rwa [MVAlgebra.Ideal.mem_bot]
  obtain ⟨P, hP, _, haP⟩ := (⊥ : MVAlgebra.Ideal A).exists_isPrime_le_and_notMem ha_bot
  exact ⟨P, hP, haP⟩

/-- In any continuous algebra `A`, the intersection of all prime ideals is `{0}`. -/
theorem iInter_primeIdeals_eq_singleton_mvZero (A : Type*) [ContinuousAlgebra A] :
    (⋂ P : {P : MVAlgebra.Ideal A // P.IsPrime}, (P.1 : Set A)) = {MVAlgebra.mvZero} := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx P ↦ hx ▸ P.1.mvZero_mem⟩
  by_contra hne
  obtain ⟨P, hP, hxP⟩ := exists_isPrime_notMem_of_ne_mvZero hne
  exact hxP (hx ⟨P, hP⟩)

/-- Canonical continuous homomorphism `x ↦ ([x]_P)_{P ∈ Spec(A)}` into the product of all prime
quotient continuous chains of `A`. -/
def primeSubdirectHom (A : Type*) [ContinuousAlgebra A] :
    ContinuousHom A (∀ P : {P : MVAlgebra.Ideal A // P.IsPrime}, P.1.Quotient) :=
  ContinuousHom.pi fun P ↦ quotientContinuousHom P.1

@[simp, grind =] theorem primeSubdirectHom_apply {A : Type*} [ContinuousAlgebra A] (x : A)
    (P : {P : MVAlgebra.Ideal A // P.IsPrime}) :
    primeSubdirectHom A x P = P.1.quotientMk x := rfl

/-- The canonical homomorphism `primeSubdirectHom A` into the product of prime quotients is
injective. -/
theorem primeSubdirectHom_injective (A : Type*) [ContinuousAlgebra A] :
    Function.Injective (primeSubdirectHom A) := by
  refine (ContinuousHom.coe_ker_eq_singleton_iff_injective (primeSubdirectHom A)).mp ?_
  rw [← iInter_primeIdeals_eq_singleton_mvZero A]
  ext x
  rw [SetLike.mem_coe, ContinuousHom.mem_ker, Set.mem_iInter, funext_iff]
  exact forall_congr' fun P ↦ by
    rw [primeSubdirectHom_apply, MVAlgebra.mvZero_pi_apply, P.1.quotientMk_eq_zero_iff,
      SetLike.mem_coe]

/-- **Subdirect Representation Theorem** (prime-spectrum form): every continuous algebra `A` is a
subdirect product of its family of prime quotient continuous chains
`{P.1.Quotient}_{P ∈ Spec(A)}`. -/
theorem isSubdirectProduct_primeQuotients (A : Type*) [ContinuousAlgebra A] :
    IsSubdirectProduct (A := A)
      (fun P : {P : MVAlgebra.Ideal A // P.IsPrime} ↦ P.1.Quotient) :=
  (isSubdirectProduct_iff_exists_ideals (A := A)
    (α := fun P : {P : MVAlgebra.Ideal A // P.IsPrime} ↦ P.1.Quotient)).mpr
    ⟨fun P ↦ P.1, fun P ↦ ⟨ContinuousEquiv.refl P.1.Quotient⟩,
      iInter_primeIdeals_eq_singleton_mvZero A⟩

/-- **Subdirect Representation Theorem**: every nontrivial continuous algebra `A : Type u` is a
subdirect product of a nonempty family of continuous chains in the same universe `Type u`. -/
theorem exists_subdirectProduct_of_continuousChains.{u} (A : Type u) [ContinuousAlgebra A]
    [Nontrivial A] :
    ∃ (ι : Type u) (_ : Nonempty ι) (α : ι → Type u) (_ : ∀ i, ContinuousAlgebra (α i)),
      (∀ i, IsContinuousChain (α i)) ∧ IsSubdirectProduct (A := A) α :=
  ⟨{P : MVAlgebra.Ideal A // P.IsPrime}, nonempty_primeIdeals_of_nontrivial A,
    fun P ↦ P.1.Quotient, inferInstance,
    fun P ↦ isContinuousChain_quotient_of_isPrime P.2,
    isSubdirectProduct_primeQuotients A⟩

/-- Strengthened **Subdirect Representation Theorem**: every nontrivial continuous algebra
`A : Type u` is a subdirect product of a nonempty family of nontrivial continuous chains in
`Type u`. -/
theorem exists_subdirectProduct_of_nontrivial_continuousChains.{u} (A : Type u)
    [ContinuousAlgebra A] [Nontrivial A] :
    ∃ (ι : Type u) (_ : Nonempty ι) (α : ι → Type u) (_ : ∀ i, ContinuousAlgebra (α i)),
      (∀ i, Nontrivial (α i) ∧ IsContinuousChain (α i)) ∧ IsSubdirectProduct (A := A) α :=
  ⟨{P : MVAlgebra.Ideal A // P.IsPrime}, nonempty_primeIdeals_of_nontrivial A,
    fun P ↦ P.1.Quotient, inferInstance,
    fun P ↦ (nontrivial_and_isContinuousChain_quotient_iff_isPrime P.1).mpr P.2,
    isSubdirectProduct_primeQuotients A⟩

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Canonical continuous isomorphism `A × A ≃ (Bool → A)` for any continuous algebra `A`. -/
def prodSelfContinuousEquivPiBool (A : Type*) [ContinuousAlgebra A] :
    ContinuousEquiv (A × A) (Bool → A) where
  toFun p b := cond b p.1 p.2
  invFun f := (f true, f false)
  left_inv _ := rfl
  right_inv f := funext fun b ↦ by cases b <;> rfl
  map_mvZero' := funext fun b ↦ by cases b <;> rfl
  map_mvNeg' _ := funext fun b ↦ by cases b <;> rfl
  map_mvAdd' _ _ := funext fun b ↦ by cases b <;> rfl
  map_kappa' _ := funext fun b ↦ by cases b <;> rfl

/-- Explicit subdirect decomposition of the non-chain continuous algebra
`Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1` into two copies of the standard continuous chain
`Set.Icc (0 : ℝ) 1`. -/
theorem isSubdirectProduct_prod_unitInterval :
    IsSubdirectProduct (A := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)
      (fun _ : Bool ↦ Set.Icc (0 : ℝ) 1) := by
  let e := prodSelfContinuousEquivPiBool (Set.Icc (0 : ℝ) 1)
  refine ⟨e.toContinuousHom, e.injective, fun j y ↦ ?_⟩
  cases j
  · exact ⟨(MVAlgebra.mvZero, y), rfl⟩
  · exact ⟨(y, MVAlgebra.mvZero), rfl⟩

end SubdirectProducts

end Papers.arxiv_2501_13114
