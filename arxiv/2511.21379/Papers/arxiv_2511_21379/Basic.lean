module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixia Zhang, Panyue Zhou, "Triangulated
   categories arising from n-fold matrix factorizations", arXiv:2511.21379,
   https://arxiv.org/abs/2511.21379, DOI: https://doi.org/10.1142/s0219498828500818. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Categories of `n`-Fold Matrix Factorizations

This module formalizes the foundational objects, morphisms, cyclic `ℕ`-indexed differentials, and
additive category structure of the category $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ of
$n$-fold $(\mathcal{A}, T)$-factorizations of a natural transformation
$\omega : \mathrm{Id}_{\mathcal{A}} \to T$ on a category $\mathcal{A}$ with an endofunctor
$T : \mathcal{A} \to \mathcal{A}$.

## Main declarations

- `Papers.«arxiv-2511.21379».functorPow`: iterated composition powers
  $T^q : \mathcal{A} \to \mathcal{A}$ with additive and autoequivalence preservation instances.
- `Papers.«arxiv-2511.21379».nextObj`, `Papers.«arxiv-2511.21379».nextMap`: cyclic successor
  objects and induced morphisms on `Fin n`-indexed families along $T$.
- `Papers.«arxiv-2511.21379».evalObj`, `Papers.«arxiv-2511.21379».evalMap`,
  `Papers.«arxiv-2511.21379».evalD`, `Papers.«arxiv-2511.21379».compEvalD`,
  `Papers.«arxiv-2511.21379».nFoldComp`: uniform `ℕ`-extended cyclic objects, morphisms,
  differentials, $m$-fold differential composites, and $n$-fold composites (with $n = 2$
  calibrations `nFoldComp_two_zero` and `nFoldComp_two_one`).
- `Papers.«arxiv-2511.21379».NFoldFactorization`: the category of $n$-fold
  $(\mathcal{A}, T)$-factorizations of $\omega$, with `evalAt`, `dAt`, `compDAt`,
  `compDAt_n_eq_omega`, `Hom`, `Hom.at`, `isoMk`, `isIso_iff`, and component evaluation functors
  `eval`.
- `Papers.«arxiv-2511.21379».mapBiprodIso`, `Papers.«arxiv-2511.21379».functorPowMapBiprodIso`,
  `Papers.«arxiv-2511.21379».nextObjBiprodIso`: canonical binary biproduct preservation
  isomorphisms for an additive endofunctor $T$, its iterates $T^q$, and `nextObj`, including
  $2 \times 2$ block-matrix intertwining (`mapBiprodIso_hom_map_block`) and compatibility with
  $\omega$ (`omega_biprod_comp_mapBiprodIso_inv`).
- `Papers.«arxiv-2511.21379».NFoldFactorization.instPreadditive`, `zeroObj`, `isZero_iff`,
  `instHasZeroObject`, `biprodObj`, `biprodBicone`, `biprodBiconeIsBilimit`,
  `instHasBinaryBiproducts`, `instHasFiniteBiproducts`, `biprodObjEvalAtIso`, `evalD_biprodObj`:
  the additive structure, zero object, and finite biproducts on
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$.

## Source correspondence

Formalizes Section 2 (Definition 2.1, morphisms, additive structure, and Remark 2.2) of
Yixia Zhang and Panyue Zhou, *Triangulated categories arising from $n$-fold matrix
factorizations* (`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 185--327):

- Definition 2.1: `Papers.«arxiv-2511.21379».NFoldFactorization`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.Hom`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instCategory`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instPreadditive`,
  `Papers.«arxiv-2511.21379».nFoldComp_two_zero`,
  `Papers.«arxiv-2511.21379».nFoldComp_two_one`.
- Remark 2.2(1): `Papers.«arxiv-2511.21379».NFoldFactorization.isoMk`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isIso_iff`.
- Remark 2.2(2): `Papers.«arxiv-2511.21379».NFoldFactorization.zeroObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isZero_zeroObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instHasZeroObject`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isZero_iff`.
- Remark 2.2(3): `Papers.«arxiv-2511.21379».omega_biprod_comp_mapBiprodIso_inv`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.biprodObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.biprodInl`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.biprodInr`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.biprodFst`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.biprodSnd`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.biprodBicone`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.biprodBiconeIsBilimit`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instHasBinaryBiproducts`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instHasFiniteBiproducts`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory

/-! ### Iterated endofunctor powers and cyclic indexing -/

section FunctorPow

variable {A : Type u} [Category.{v} A]

/-- The `q`-fold composition iterate `T^q : A ⥤ A` of an endofunctor `T : A ⥤ A`, defined
recursively by `functorPow T 0 = 𝟭 A` and `functorPow T (q + 1) = functorPow T q ⋙ T`. -/
def functorPow (T : A ⥤ A) : ℕ → (A ⥤ A)
  | 0 => 𝟭 A
  | q + 1 => functorPow T q ⋙ T

@[simp] theorem functorPow_zero (T : A ⥤ A) : functorPow T 0 = 𝟭 A := rfl
@[simp] theorem functorPow_succ (T : A ⥤ A) (q : ℕ) :
    functorPow T (q + 1) = functorPow T q ⋙ T := rfl
@[simp] theorem functorPow_obj_zero (T : A ⥤ A) (X : A) : (functorPow T 0).obj X = X := rfl
@[simp] theorem functorPow_obj_succ (T : A ⥤ A) (q : ℕ) (X : A) :
    (functorPow T (q + 1)).obj X = T.obj ((functorPow T q).obj X) := rfl
@[simp] theorem functorPow_map_zero (T : A ⥤ A) {X Y : A} (f : X ⟶ Y) :
    (functorPow T 0).map f = f := rfl
@[simp] theorem functorPow_map_succ (T : A ⥤ A) (q : ℕ) {X Y : A} (f : X ⟶ Y) :
    (functorPow T (q + 1)).map f = T.map ((functorPow T q).map f) := rfl

/-- Applying `functorPow T q` after `T` agrees on objects with applying `T` after
`functorPow T q`. -/
theorem functorPow_obj_comm (T : A ⥤ A) (q : ℕ) (X : A) :
    (functorPow T q).obj (T.obj X) = T.obj ((functorPow T q).obj X) := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [functorPow_obj_succ, ih]

/-- Applying `functorPow T q` to `T.map f` agrees with `T.map ((functorPow T q).map f)` up to
`functorPow_obj_comm`. -/
theorem functorPow_map_comm (T : A ⥤ A) (q : ℕ) {X Y : A} (f : X ⟶ Y) :
    (functorPow T q).map (T.map f) =
      eqToHom (functorPow_obj_comm T q X) ≫ T.map ((functorPow T q).map f) ≫
        eqToHom (functorPow_obj_comm T q Y).symm := by
  induction q with
  | zero => change T.map f = eqToHom rfl ≫ T.map f ≫ eqToHom rfl; simp
  | succ q ih => rw [functorPow_map_succ, ih, T.map_comp, T.map_comp, eqToHom_map, eqToHom_map]; rfl

/-- Every iterate `functorPow T q` of an additive endofunctor `T` is additive. -/
instance instAdditiveFunctorPow [Preadditive A] (T : A ⥤ A) [T.Additive] :
    ∀ q : ℕ, (functorPow T q).Additive
  | 0 => inferInstanceAs (𝟭 A).Additive
  | q + 1 => have := instAdditiveFunctorPow T q; inferInstanceAs (functorPow T q ⋙ T).Additive

/-- Every iterate `functorPow T q` of an autoequivalence `T` is an equivalence. -/
instance instIsEquivalenceFunctorPow (T : A ⥤ A) [T.IsEquivalence] :
    ∀ q : ℕ, (functorPow T q).IsEquivalence
  | 0 => inferInstanceAs (𝟭 A).IsEquivalence
  | q + 1 =>
    have := instIsEquivalenceFunctorPow T q; inferInstanceAs (functorPow T q ⋙ T).IsEquivalence

end FunctorPow

section CyclicIndexing

variable {A : Type u} [Category.{v} A]

private lemma pos_of_neZero (n : ℕ) [NeZero n] : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

/-- The cyclic successor object of `X : Fin n → A` at index `j : Fin n`, given by `X (j + 1)`
when `j.val + 1 < n` and by `T.obj (X 0)` when `j.val + 1 = n`. -/
def nextObj (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) (j : Fin n) : A :=
  if h : j.val + 1 < n then X ⟨j.val + 1, h⟩ else T.obj (X 0)

theorem nextObj_def (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) (j : Fin n) :
    nextObj T X j = if h : j.val + 1 < n then X ⟨j.val + 1, h⟩ else T.obj (X 0) := rfl
@[simp] theorem nextObj_of_lt (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    {j : Fin n} (h : j.val + 1 < n) : nextObj T X j = X ⟨j.val + 1, h⟩ := dite_eq_left h
@[simp] theorem nextObj_of_not_lt (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    {j : Fin n} (h : ¬ j.val + 1 < n) : nextObj T X j = T.obj (X 0) := dite_eq_right h
theorem nextObj_last (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    {j : Fin n} (h : j.val + 1 = n) : nextObj T X j = T.obj (X 0) := dite_eq_right (by omega)
@[simp] theorem nextObj_last_fin (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) :
    nextObj T X ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ =
      T.obj (X 0) := dite_eq_right (show ¬ (n - 1) + 1 < n by have := pos_of_neZero n; omega)

/-- The morphism `nextObj T X j ⟶ nextObj T Y j` induced by a family `f : ∀ j, X j ⟶ Y j`,
acting as `f (j + 1)` when `j.val + 1 < n` and as `T.map (f 0)` at the last index. -/
def nextMap (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) (j : Fin n) : nextObj T X j ⟶ nextObj T Y j :=
  if h : j.val + 1 < n then
    eqToHom (nextObj_of_lt T X h) ≫ f ⟨j.val + 1, h⟩ ≫ eqToHom (nextObj_of_lt T Y h).symm
  else
    eqToHom (nextObj_of_not_lt T X h) ≫ T.map (f 0) ≫ eqToHom (nextObj_of_not_lt T Y h).symm

theorem nextMap_def (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) (j : Fin n) :
    nextMap T f j =
      if h : j.val + 1 < n then
        eqToHom (nextObj_of_lt T X h) ≫ f ⟨j.val + 1, h⟩ ≫ eqToHom (nextObj_of_lt T Y h).symm
      else
        eqToHom (nextObj_of_not_lt T X h) ≫ T.map (f 0) ≫
          eqToHom (nextObj_of_not_lt T Y h).symm := rfl
@[simp] theorem nextMap_of_lt (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) {j : Fin n} (h : j.val + 1 < n) :
    nextMap T f j =
      eqToHom (nextObj_of_lt T X h) ≫ f ⟨j.val + 1, h⟩ ≫ eqToHom (nextObj_of_lt T Y h).symm :=
  dite_eq_left h
@[simp] theorem nextMap_of_not_lt (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) {j : Fin n} (h : ¬ j.val + 1 < n) :
    nextMap T f j =
      eqToHom (nextObj_of_not_lt T X h) ≫ T.map (f 0) ≫
        eqToHom (nextObj_of_not_lt T Y h).symm := dite_eq_right h
theorem nextMap_last (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) {j : Fin n} (h : j.val + 1 = n) :
    nextMap T f j =
      eqToHom (nextObj_last T X h) ≫ T.map (f 0) ≫ eqToHom (nextObj_last T Y h).symm :=
  dite_eq_right (by omega)
@[simp] theorem nextMap_last_fin (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) :
    nextMap T f ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ =
      eqToHom (nextObj_last_fin T X) ≫ T.map (f 0) ≫ eqToHom (nextObj_last_fin T Y).symm :=
  dite_eq_right (show ¬ (n - 1) + 1 < n by have := pos_of_neZero n; omega)
@[simp] theorem nextMap_id (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) (j : Fin n) :
    nextMap T (fun i ↦ 𝟙 (X i)) j = 𝟙 (nextObj T X j) := by
  by_cases h : j.val + 1 < n <;> simp [h]
@[simp] theorem nextMap_comp (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y Z : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) (g : ∀ j : Fin n, Y j ⟶ Z j) (j : Fin n) :
    nextMap T (fun i ↦ f i ≫ g i) j = nextMap T f j ≫ nextMap T g j := by
  by_cases h : j.val + 1 < n <;> simp [h]

section NextMapPreadditive

variable [Preadditive A] (T : A ⥤ A) [T.Additive] {n : ℕ} [NeZero n] {X Y : Fin n → A}

@[simp] theorem nextMap_zero (j : Fin n) : nextMap T (fun i ↦ (0 : X i ⟶ Y i)) j = 0 := by
  by_cases h : j.val + 1 < n <;> simp [h]
@[simp] theorem nextMap_add (f g : ∀ j : Fin n, X j ⟶ Y j) (j : Fin n) :
    nextMap T (fun i ↦ f i + g i) j = nextMap T f j + nextMap T g j := by
  by_cases h : j.val + 1 < n <;> simp [h]
@[simp] theorem nextMap_neg (f : ∀ j : Fin n, X j ⟶ Y j) (j : Fin n) :
    nextMap T (fun i ↦ -f i) j = -nextMap T f j := by
  by_cases h : j.val + 1 < n <;> simp [h]
@[simp] theorem nextMap_sub (f g : ∀ j : Fin n, X j ⟶ Y j) (j : Fin n) :
    nextMap T (fun i ↦ f i - g i) j = nextMap T f j - nextMap T g j := by
  by_cases h : j.val + 1 < n <;> simp [h]
@[simp] theorem nextMap_nsmul (m : ℕ) (f : ∀ j : Fin n, X j ⟶ Y j) (j : Fin n) :
    nextMap T (fun i ↦ m • f i) j = m • nextMap T f j := by
  by_cases h : j.val + 1 < n <;>
    simp [h, Functor.map_nsmul, Preadditive.comp_nsmul, Preadditive.nsmul_comp]
@[simp] theorem nextMap_zsmul (m : ℤ) (f : ∀ j : Fin n, X j ⟶ Y j) (j : Fin n) :
    nextMap T (fun i ↦ m • f i) j = m • nextMap T f j := by
  by_cases h : j.val + 1 < n <;>
    simp [h, Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]

end NextMapPreadditive

/-! ### Uniform `ℕ`-indexed cyclic objects, maps, and differentials -/

private lemma nat_succ_div_of_mod_succ_lt {k n : ℕ} (h : k % n + 1 < n) : (k + 1) / n = k / n := by
  have hn : 0 < n := by omega
  have h1 : k + 1 = k % n + 1 + n * (k / n) := by have := Nat.div_add_mod k n; omega
  rw [h1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h, Nat.zero_add]

private lemma nat_succ_mod_of_mod_succ_lt {k n : ℕ} (h : k % n + 1 < n) :
    (k + 1) % n = k % n + 1 := by
  have h1 : k + 1 = k % n + 1 + n * (k / n) := by have := Nat.div_add_mod k n; omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private lemma nat_succ_eq_mul_div_succ {k n : ℕ} [NeZero n] (h : ¬ k % n + 1 < n) :
    k + 1 = n * (k / n + 1) := by
  have hlt := Nat.mod_lt k (pos_of_neZero n)
  have h1 := Nat.div_add_mod k n
  rw [Nat.mul_add, Nat.mul_one]; omega

/-- The `ℕ`-indexed cyclic extension of `X : Fin n → A` along `T`, sending `k : ℕ` to
`T^(k / n) (X (k % n))`. -/
def evalObj (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) (k : ℕ) : A :=
  (functorPow T (k / n)).obj (X ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩)

theorem evalObj_def (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) (k : ℕ) :
    evalObj T X k =
      (functorPow T (k / n)).obj (X ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) :=
  rfl

/-- For `k < n`, `evalObj T X k` equals `X ⟨k, hk⟩`. -/
theorem evalObj_of_lt (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) {k : ℕ} (hk : k < n) :
    evalObj T X k = X ⟨k, hk⟩ := by
  unfold evalObj
  have hmod : (⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩ : Fin n) = ⟨k, hk⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hk)
  rw [Nat.div_eq_of_lt hk, hmod, functorPow_obj_zero]

/-- At `k = 0`, `evalObj T X 0` equals `X 0`. -/
theorem evalObj_zero (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) : evalObj T X 0 = X 0 :=
  evalObj_of_lt T X (pos_of_neZero n)

/-- Shifting the index by `n` applies the endofunctor `T` to `evalObj T X k`. -/
theorem evalObj_add_n (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) (k : ℕ) :
    evalObj T X (k + n) = T.obj (evalObj T X k) := by
  unfold evalObj
  have hmod : (⟨(k + n) % n, Nat.mod_lt (k + n) (pos_of_neZero n)⟩ : Fin n) =
      ⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩ := Fin.ext (Nat.add_mod_right k n)
  rw [Nat.add_div_right k (pos_of_neZero n), hmod, functorPow_obj_succ]

/-- For `j : Fin n`, `evalObj T X (j.val + 1)` coincides with `nextObj T X j`. -/
theorem evalObj_succ_eq_nextObj (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A) (j : Fin n) :
    evalObj T X (j.val + 1) = nextObj T X j := by
  by_cases h : j.val + 1 < n
  · rw [evalObj_of_lt T X h, nextObj_of_lt T X h]
  · rw [show j.val + 1 = 0 + n by have := j.isLt; omega,
      evalObj_add_n, evalObj_zero, nextObj_of_not_lt T X h]

/-- For any `k : ℕ`, `evalObj T X (k + 1)` equals `T^(k / n) (nextObj T X (k % n))`. -/
theorem evalObj_succ_eq_functorPow_nextObj (T : A ⥤ A) {n : ℕ} [NeZero n]
    (X : Fin n → A) (k : ℕ) :
    evalObj T X (k + 1) =
      (functorPow T (k / n)).obj
        (nextObj T X ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) := by
  by_cases h : k % n + 1 < n
  · rw [nextObj_of_lt T X h]; unfold evalObj
    have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (pos_of_neZero n)⟩ : Fin n) = ⟨k % n + 1, h⟩ :=
      Fin.ext (nat_succ_mod_of_mod_succ_lt h)
    rw [nat_succ_div_of_mod_succ_lt h, hmod]
  · rw [nextObj_of_not_lt T X h, functorPow_obj_comm]; unfold evalObj
    have hdiv : (k + 1) / n = k / n + 1 := by
      rw [nat_succ_eq_mul_div_succ h, Nat.mul_div_cancel_left _ (pos_of_neZero n)]
    have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (pos_of_neZero n)⟩ : Fin n) = 0 :=
      Fin.ext (show (k + 1) % n = 0 by rw [nat_succ_eq_mul_div_succ h, Nat.mul_mod_right])
    rw [hdiv, hmod, functorPow_obj_succ]

/-- The `ℕ`-indexed cyclic extension of a family of morphisms `f : ∀ j : Fin n, X j ⟶ Y j`,
sending `k : ℕ` to `(functorPow T (k / n)).map (f (k % n))`. -/
def evalMap (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) (k : ℕ) : evalObj T X k ⟶ evalObj T Y k :=
  (functorPow T (k / n)).map (f ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩)

private lemma evalMap_congr_aux (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) (k q : ℕ) (j : Fin n)
    (hq : k / n = q) (hj : (⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩ : Fin n) = j) :
    evalMap T f k =
      eqToHom (show evalObj T X k = (functorPow T q).obj (X j) by rw [evalObj_def, hq, hj]) ≫
        (functorPow T q).map (f j) ≫
        eqToHom (show (functorPow T q).obj (Y j) = evalObj T Y k by
          rw [evalObj_def, hq, hj]) := by
  subst hq; subst hj
  change (functorPow T (k / n)).map (f ⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩) =
    eqToHom rfl ≫ (functorPow T (k / n)).map (f ⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩) ≫
      eqToHom rfl
  simp

theorem evalMap_of_lt (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) {k : ℕ} (hk : k < n) :
    evalMap T f k =
      eqToHom (evalObj_of_lt T X hk) ≫ f ⟨k, hk⟩ ≫ eqToHom (evalObj_of_lt T Y hk).symm :=
  evalMap_congr_aux T f k 0 ⟨k, hk⟩ (Nat.div_eq_of_lt hk) (Fin.ext (Nat.mod_eq_of_lt hk))

theorem evalMap_add_n (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) (k : ℕ) :
    evalMap T f (k + n) =
      eqToHom (evalObj_add_n T X k) ≫ T.map (evalMap T f k) ≫
        eqToHom (evalObj_add_n T Y k).symm :=
  evalMap_congr_aux T f (k + n) (k / n + 1) ⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩
    (Nat.add_div_right k (pos_of_neZero n)) (Fin.ext (Nat.add_mod_right k n))

private lemma evalMap_succ_eq_functorPow_nextMap (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ j : Fin n, X j ⟶ Y j) (k : ℕ) :
    evalMap T f (k + 1) =
      eqToHom (evalObj_succ_eq_functorPow_nextObj T X k) ≫
        (functorPow T (k / n)).map (nextMap T f ⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩) ≫
        eqToHom (evalObj_succ_eq_functorPow_nextObj T Y k).symm := by
  by_cases h : k % n + 1 < n
  · rw [evalMap_congr_aux T f (k + 1) (k / n) ⟨k % n + 1, h⟩
      (nat_succ_div_of_mod_succ_lt h) (Fin.ext (nat_succ_mod_of_mod_succ_lt h)),
      nextMap_of_lt T f h]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  · have hdiv : (k + 1) / n = k / n + 1 := by
      rw [nat_succ_eq_mul_div_succ h, Nat.mul_div_cancel_left _ (pos_of_neZero n)]
    have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (pos_of_neZero n)⟩ : Fin n) = 0 :=
      Fin.ext (show (k + 1) % n = 0 by rw [nat_succ_eq_mul_div_succ h, Nat.mul_mod_right])
    rw [evalMap_congr_aux T f (k + 1) (k / n + 1) 0 hdiv hmod, nextMap_of_not_lt T f h]
    simp only [Functor.map_comp, functorPow_map_comm, eqToHom_map, functorPow_map_succ,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl

/-- The `k`-th differential `evalObj T X k ⟶ evalObj T X (k + 1)` in the `ℕ`-indexed cyclic
extension of `(X, d)`, given by applying `T^(k / n)` to `d (k % n)`. -/
def evalD (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k : ℕ) : evalObj T X k ⟶ evalObj T X (k + 1) :=
  (functorPow T (k / n)).map (d ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) ≫
    eqToHom (evalObj_succ_eq_functorPow_nextObj T X k).symm

private lemma evalD_congr_aux (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k q : ℕ) (j : Fin n)
    (hq : k / n = q) (hj : (⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩ : Fin n) = j) :
    evalD T X d k =
      eqToHom (show evalObj T X k = (functorPow T q).obj (X j) by rw [evalObj_def, hq, hj]) ≫
        (functorPow T q).map (d j) ≫
        eqToHom (show (functorPow T q).obj (nextObj T X j) = evalObj T X (k + 1) by
          rw [evalObj_succ_eq_functorPow_nextObj, hq, hj]) := by
  subst hq; subst hj
  change (functorPow T (k / n)).map (d ⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩) ≫ _ =
    eqToHom rfl ≫ (functorPow T (k / n)).map (d ⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩) ≫ _
  simp

private lemma evalD_congr_index (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    evalD T X d k₁ = eqToHom (by rw [hk]) ≫ evalD T X d k₂ ≫ eqToHom (by rw [hk]) := by
  subst hk; simp

/-- For `k < n`, `evalD T X d k` agrees with `d ⟨k, hk⟩` up to the canonical object equalities. -/
theorem evalD_of_lt (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) {k : ℕ} (hk : k < n) :
    evalD T X d k =
      eqToHom (evalObj_of_lt T X hk) ≫ d ⟨k, hk⟩ ≫
        eqToHom (evalObj_succ_eq_nextObj T X ⟨k, hk⟩).symm :=
  evalD_congr_aux T X d k 0 ⟨k, hk⟩ (Nat.div_eq_of_lt hk) (Fin.ext (Nat.mod_eq_of_lt hk))

/-- Shifting the index by `n` applies `T` to `evalD T X d k`. -/
theorem evalD_add_n (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k : ℕ) :
    evalD T X d (k + n) =
      eqToHom (evalObj_add_n T X k) ≫ T.map (evalD T X d k) ≫
        eqToHom (show T.obj (evalObj T X (k + 1)) = evalObj T X (k + n + 1) by
          rw [Nat.add_right_comm k n 1, evalObj_add_n]) := by
  rw [evalD_congr_aux T X d (k + n) (k / n + 1) ⟨k % n, Nat.mod_lt k (pos_of_neZero n)⟩
    (Nat.add_div_right k (pos_of_neZero n)) (Fin.ext (Nat.add_mod_right k n))]
  change _ = eqToHom _ ≫ T.map ((functorPow T (k / n)).map _ ≫ eqToHom _) ≫ eqToHom _
  rw [T.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  rfl

/-- A family of morphisms commuting with `d` extends to morphisms commuting with `evalD` at all
indices `k : ℕ`. -/
@[reassoc]
theorem evalD_comp_evalMap (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    {dX : ∀ j : Fin n, X j ⟶ nextObj T X j} {dY : ∀ j : Fin n, Y j ⟶ nextObj T Y j}
    {f : ∀ j : Fin n, X j ⟶ Y j}
    (hcomm : ∀ j : Fin n, dX j ≫ nextMap T f j = f j ≫ dY j) (k : ℕ) :
    evalD T X dX k ≫ evalMap T f (k + 1) = evalMap T f k ≫ evalD T Y dY k := by
  rw [evalMap_succ_eq_functorPow_nextMap]
  change ((functorPow T (k / n)).map (dX ⟨k % n, _⟩) ≫
      eqToHom (evalObj_succ_eq_functorPow_nextObj T X k).symm) ≫
    eqToHom (evalObj_succ_eq_functorPow_nextObj T X k) ≫
    (functorPow T (k / n)).map (nextMap T f ⟨k % n, _⟩) ≫
    eqToHom (evalObj_succ_eq_functorPow_nextObj T Y k).symm =
    (functorPow T (k / n)).map (f ⟨k % n, _⟩) ≫
    (functorPow T (k / n)).map (dY ⟨k % n, _⟩) ≫
    eqToHom (evalObj_succ_eq_functorPow_nextObj T Y k).symm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← Functor.map_comp, hcomm, Functor.map_comp, Category.assoc]

/-- The `m`-fold composite `evalObj T X k ⟶ evalObj T X (k + m)` of consecutive differentials
starting at index `k`. -/
def compEvalD (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k : ℕ) :
    ∀ m : ℕ, evalObj T X k ⟶ evalObj T X (k + m)
  | 0 => 𝟙 (evalObj T X k)
  | m + 1 => compEvalD T X d k m ≫ evalD T X d (k + m)

@[simp] theorem compEvalD_zero (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k : ℕ) :
    compEvalD T X d k 0 = 𝟙 (evalObj T X k) := rfl
@[simp] theorem compEvalD_succ (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k m : ℕ) :
    compEvalD T X d k (m + 1) = compEvalD T X d k m ≫ evalD T X d (k + m) := rfl
theorem compEvalD_one (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k : ℕ) : compEvalD T X d k 1 = evalD T X d k :=
  Category.id_comp _

/-- Splitting an `(m₁ + m₂)`-fold differential composite at step `m₁`. -/
theorem compEvalD_add (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k m₁ m₂ : ℕ) :
    compEvalD T X d k (m₁ + m₂) =
      compEvalD T X d k m₁ ≫ compEvalD T X d (k + m₁) m₂ ≫
        eqToHom (by rw [Nat.add_assoc]) := by
  induction m₂ with
  | zero => simp
  | succ m₂ ih =>
    change compEvalD T X d k (m₁ + m₂ + 1) = _
    rw [compEvalD_succ, ih, compEvalD_succ]
    simp only [Category.assoc]; congr 2
    rw [evalD_congr_index T X d (k₁ := k + (m₁ + m₂)) (k₂ := k + m₁ + m₂)
      (Nat.add_assoc k m₁ m₂).symm]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Factoring the first differential `evalD T X d k` out on the left of
`compEvalD T X d k (m + 1)`. -/
theorem compEvalD_succ_left (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k m : ℕ) :
    compEvalD T X d k (m + 1) =
      evalD T X d k ≫ compEvalD T X d (k + 1) m ≫ eqToHom (by congr 1; omega) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [compEvalD_succ, ih, compEvalD_succ]
    simp only [Category.assoc]; congr 2
    rw [evalD_congr_index T X d (k₁ := k + (m + 1)) (k₂ := k + 1 + m) (by omega)]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Shifting the starting index of `compEvalD` by `n` applies the endofunctor `T`. -/
theorem compEvalD_add_n (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (k m : ℕ) :
    compEvalD T X d (k + n) m =
      eqToHom (evalObj_add_n T X k) ≫ T.map (compEvalD T X d k m) ≫
        eqToHom (show T.obj (evalObj T X (k + m)) = evalObj T X (k + n + m) by
          rw [Nat.add_right_comm k n m, evalObj_add_n]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [compEvalD_succ, ih, compEvalD_succ, T.map_comp,
      evalD_congr_index T X d (k₁ := k + n + m) (k₂ := k + m + n) (Nat.add_right_comm k n m),
      evalD_add_n T X d (k + m)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]

/-- A family of morphisms commuting with `d` commutes with every `m`-fold differential composite. -/
@[reassoc]
theorem compEvalD_comp_evalMap (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    {dX : ∀ j : Fin n, X j ⟶ nextObj T X j} {dY : ∀ j : Fin n, Y j ⟶ nextObj T Y j}
    {f : ∀ j : Fin n, X j ⟶ Y j}
    (hcomm : ∀ j : Fin n, dX j ≫ nextMap T f j = f j ≫ dY j) (k m : ℕ) :
    compEvalD T X dX k m ≫ evalMap T f (k + m) = evalMap T f k ≫ compEvalD T Y dY k m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [compEvalD_succ, compEvalD_succ, Category.assoc]
    change compEvalD T X dX k m ≫ evalD T X dX (k + m) ≫ evalMap T f (k + m + 1) = _
    rw [evalD_comp_evalMap T hcomm (k + m), reassoc_of% ih]

/-- The `n`-fold cyclic composite `X j ⟶ T.obj (X j)` of consecutive differentials starting at
`j : Fin n`. -/
def nFoldComp (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (j : Fin n) : X j ⟶ T.obj (X j) :=
  eqToHom (evalObj_of_lt T X j.isLt).symm ≫ compEvalD T X d j.val n ≫
    eqToHom (by rw [evalObj_add_n, evalObj_of_lt T X j.isLt])

theorem nFoldComp_eq_compEvalD (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (j : Fin n) :
    nFoldComp T X d j =
      eqToHom (evalObj_of_lt T X j.isLt).symm ≫ compEvalD T X d j.val n ≫
        eqToHom (by rw [evalObj_add_n, evalObj_of_lt T X j.isLt]) := rfl

theorem compEvalD_of_lt_eq_nFoldComp (T : A ⥤ A) {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (j : Fin n) :
    compEvalD T X d j.val n =
      eqToHom (evalObj_of_lt T X j.isLt) ≫ nFoldComp T X d j ≫
        eqToHom
          ((evalObj_add_n T X j.val).trans (congrArg T.obj (evalObj_of_lt T X j.isLt))).symm := by
  simp [nFoldComp]

/-- A family of morphisms commuting with `d` intertwines the `n`-fold composites `nFoldComp`. -/
@[reassoc]
theorem nFoldComp_comp_map (T : A ⥤ A) {n : ℕ} [NeZero n] {X Y : Fin n → A}
    {dX : ∀ j : Fin n, X j ⟶ nextObj T X j} {dY : ∀ j : Fin n, Y j ⟶ nextObj T Y j}
    {f : ∀ j : Fin n, X j ⟶ Y j}
    (hcomm : ∀ j : Fin n, dX j ≫ nextMap T f j = f j ≫ dY j) (j : Fin n) :
    nFoldComp T X dX j ≫ T.map (f j) = f j ≫ nFoldComp T Y dY j := by
  have hX : evalObj T X (j.val + n) = T.obj (X j) :=
    (evalObj_add_n T X j.val).trans (congrArg T.obj (evalObj_of_lt T X j.isLt))
  have hY : evalObj T Y (j.val + n) = T.obj (Y j) :=
    (evalObj_add_n T Y j.val).trans (congrArg T.obj (evalObj_of_lt T Y j.isLt))
  have hfn : evalMap T f (j.val + n) = eqToHom hX ≫ T.map (f j) ≫ eqToHom hY.symm := by
    rw [evalMap_add_n, evalMap_of_lt T f j.isLt]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hcomp := compEvalD_comp_evalMap T hcomm j.val n
  rw [hfn, evalMap_of_lt T f j.isLt] at hcomp
  unfold nFoldComp
  have h1 := congrArg (fun u ↦ eqToHom (evalObj_of_lt T X j.isLt).symm ≫ u ≫ eqToHom hY) hcomp
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id] using h1

/-- Calibration of `nFoldComp` at `n = 2`, index `0`: `nFoldComp T X d 0` is the composite
`d 0 ≫ d 1 : X 0 ⟶ X 1 ⟶ T.obj (X 0)`. -/
theorem nFoldComp_two_zero (T : A ⥤ A) (X : Fin 2 → A)
    (d : ∀ j : Fin 2, X j ⟶ nextObj T X j) :
    nFoldComp T X d 0 =
      d 0 ≫ eqToHom (nextObj_of_lt T X (j := (0 : Fin 2)) (by decide)) ≫
        d 1 ≫ eqToHom (nextObj_last T X (j := (1 : Fin 2)) (by decide)) := by
  unfold nFoldComp
  have h2 : compEvalD T X d (0 : Fin 2).val 2 = evalD T X d 0 ≫ evalD T X d 1 := by
    rw [compEvalD_succ, compEvalD_one]; rfl
  rw [h2, evalD_of_lt T X d (k := 0) (by decide), evalD_of_lt T X d (k := 1) (by decide)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
  rfl

/-- Calibration of `nFoldComp` at `n = 2`, index `1`: `nFoldComp T X d 1` is the composite
`d 1 ≫ T.map (d 0) : X 1 ⟶ T.obj (X 0) ⟶ T.obj (X 1)`. -/
theorem nFoldComp_two_one (T : A ⥤ A) (X : Fin 2 → A)
    (d : ∀ j : Fin 2, X j ⟶ nextObj T X j) :
    nFoldComp T X d 1 =
      d 1 ≫ eqToHom (nextObj_last T X (j := (1 : Fin 2)) (by decide)) ≫
        T.map (d 0) ≫
        eqToHom (congrArg T.obj (nextObj_of_lt T X (j := (0 : Fin 2)) (by decide))) := by
  unfold nFoldComp
  have h2 : compEvalD T X d (1 : Fin 2).val 2 = evalD T X d 1 ≫ evalD T X d (0 + 2) := by
    rw [compEvalD_succ, compEvalD_one]; rfl
  rw [h2, evalD_of_lt T X d (k := 1) (by decide), evalD_add_n T X d 0,
    evalD_of_lt T X d (k := 0) (by decide)]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, eqToHom_trans]; rfl

end CyclicIndexing

/-! ### Biproduct preservation for additive endofunctors -/

section MapBiprod

open Limits

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]

/-- The canonical isomorphism `T.obj X ⊞ T.obj Y ≅ T.obj (X ⊞ Y)` for an additive endofunctor
`T : A ⥤ A`, given explicitly by `biprod.desc (T.map biprod.inl) (T.map biprod.inr)` and
`biprod.lift (T.map biprod.fst) (T.map biprod.snd)`. -/
noncomputable def mapBiprodIso (T : A ⥤ A) [T.Additive] (X Y : A) :
    T.obj X ⊞ T.obj Y ≅ T.obj (X ⊞ Y) where
  hom := biprod.desc (T.map biprod.inl) (T.map biprod.inr)
  inv := biprod.lift (T.map biprod.fst) (T.map biprod.snd)
  hom_inv_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← T.map_comp]
  inv_hom_id := by
    rw [biprod.lift_desc, ← T.map_comp, ← T.map_comp, ← T.map_add, biprod.total, T.map_id]

theorem mapBiprodIso_hom_def (T : A ⥤ A) [T.Additive] (X Y : A) :
    (mapBiprodIso T X Y).hom = biprod.desc (T.map biprod.inl) (T.map biprod.inr) := rfl
theorem mapBiprodIso_inv_def (T : A ⥤ A) [T.Additive] (X Y : A) :
    (mapBiprodIso T X Y).inv = biprod.lift (T.map biprod.fst) (T.map biprod.snd) := rfl
@[reassoc (attr := simp)] theorem inl_mapBiprodIso_hom (T : A ⥤ A) [T.Additive] (X Y : A) :
    biprod.inl ≫ (mapBiprodIso T X Y).hom = T.map biprod.inl := biprod.inl_desc _ _
@[reassoc (attr := simp)] theorem inr_mapBiprodIso_hom (T : A ⥤ A) [T.Additive] (X Y : A) :
    biprod.inr ≫ (mapBiprodIso T X Y).hom = T.map biprod.inr := biprod.inr_desc _ _
@[reassoc (attr := simp)] theorem mapBiprodIso_inv_fst (T : A ⥤ A) [T.Additive] (X Y : A) :
    (mapBiprodIso T X Y).inv ≫ biprod.fst = T.map biprod.fst := biprod.lift_fst _ _
@[reassoc (attr := simp)] theorem mapBiprodIso_inv_snd (T : A ⥤ A) [T.Additive] (X Y : A) :
    (mapBiprodIso T X Y).inv ≫ biprod.snd = T.map biprod.snd := biprod.lift_snd _ _
@[reassoc (attr := simp)] theorem mapBiprodIso_hom_map_fst (T : A ⥤ A) [T.Additive] (X Y : A) :
    (mapBiprodIso T X Y).hom ≫ T.map biprod.fst = biprod.fst := by
  apply biprod.hom_ext' <;> simp [← T.map_comp]
@[reassoc (attr := simp)] theorem mapBiprodIso_hom_map_snd (T : A ⥤ A) [T.Additive] (X Y : A) :
    (mapBiprodIso T X Y).hom ≫ T.map biprod.snd = biprod.snd := by
  apply biprod.hom_ext' <;> simp [← T.map_comp]
@[reassoc (attr := simp)] theorem map_inl_mapBiprodIso_inv (T : A ⥤ A) [T.Additive] (X Y : A) :
    T.map biprod.inl ≫ (mapBiprodIso T X Y).inv = biprod.inl := by
  apply biprod.hom_ext <;> simp [← T.map_comp]
@[reassoc (attr := simp)] theorem map_inr_mapBiprodIso_inv (T : A ⥤ A) [T.Additive] (X Y : A) :
    T.map biprod.inr ≫ (mapBiprodIso T X Y).inv = biprod.inr := by
  apply biprod.hom_ext <;> simp [← T.map_comp]

/-- Naturality of `mapBiprodIso` with respect to diagonal biproduct morphisms `biprod.map f g`. -/
@[reassoc (attr := simp)]
theorem mapBiprodIso_hom_map_biprod_map (T : A ⥤ A) [T.Additive]
    {X₁ Y₁ X₂ Y₂ : A} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (mapBiprodIso T X₁ Y₁).hom ≫ T.map (biprod.map f g) =
      biprod.map (T.map f) (T.map g) ≫ (mapBiprodIso T X₂ Y₂).hom := by
  apply biprod.hom_ext'
  · rw [inl_mapBiprodIso_hom_assoc, ← T.map_comp, biprod.inl_map, T.map_comp,
      biprod.inl_map_assoc, inl_mapBiprodIso_hom]
  · rw [inr_mapBiprodIso_hom_assoc, ← T.map_comp, biprod.inr_map, T.map_comp,
      biprod.inr_map_assoc, inr_mapBiprodIso_hom]

/-- Inverse naturality of `mapBiprodIso` with respect to `biprod.map f g`. -/
@[reassoc (attr := simp)]
theorem map_biprod_map_mapBiprodIso_inv (T : A ⥤ A) [T.Additive]
    {X₁ Y₁ X₂ Y₂ : A} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    T.map (biprod.map f g) ≫ (mapBiprodIso T X₂ Y₂).inv =
      (mapBiprodIso T X₁ Y₁).inv ≫ biprod.map (T.map f) (T.map g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, mapBiprodIso_hom_map_biprod_map]

/-- Compatibility of `mapBiprodIso` with general `2 × 2` block morphisms
`biprod.desc (biprod.lift a c) (biprod.lift b d)`. -/
@[reassoc (attr := simp)]
theorem mapBiprodIso_hom_map_block (T : A ⥤ A) [T.Additive]
    {X₁ Y₁ X₂ Y₂ : A} (a : X₁ ⟶ X₂) (b : Y₁ ⟶ X₂) (c : X₁ ⟶ Y₂) (d : Y₁ ⟶ Y₂) :
    (mapBiprodIso T X₁ Y₁).hom ≫ T.map (biprod.desc (biprod.lift a c) (biprod.lift b d)) =
      biprod.desc (biprod.lift (T.map a) (T.map c)) (biprod.lift (T.map b) (T.map d)) ≫
        (mapBiprodIso T X₂ Y₂).hom := by
  rw [← Iso.comp_inv_eq]
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · rw [Category.assoc, Category.assoc, mapBiprodIso_inv_fst, ← Category.assoc,
      inl_mapBiprodIso_hom_assoc, ← T.map_comp, ← T.map_comp,
      biprod.inl_desc, biprod.lift_fst, biprod.inl_desc, biprod.lift_fst]
  · rw [Category.assoc, Category.assoc, mapBiprodIso_inv_snd, ← Category.assoc,
      inl_mapBiprodIso_hom_assoc, ← T.map_comp, ← T.map_comp,
      biprod.inl_desc, biprod.lift_snd, biprod.inl_desc, biprod.lift_snd]
  · rw [Category.assoc, Category.assoc, mapBiprodIso_inv_fst, ← Category.assoc,
      inr_mapBiprodIso_hom_assoc, ← T.map_comp, ← T.map_comp,
      biprod.inr_desc, biprod.lift_fst, biprod.inr_desc, biprod.lift_fst]
  · rw [Category.assoc, Category.assoc, mapBiprodIso_inv_snd, ← Category.assoc,
      inr_mapBiprodIso_hom_assoc, ← T.map_comp, ← T.map_comp,
      biprod.inr_desc, biprod.lift_snd, biprod.inr_desc, biprod.lift_snd]

/-- Inverse compatibility of `mapBiprodIso` with general `2 × 2` block morphisms. -/
@[reassoc (attr := simp)]
theorem map_block_mapBiprodIso_inv (T : A ⥤ A) [T.Additive]
    {X₁ Y₁ X₂ Y₂ : A} (a : X₁ ⟶ X₂) (b : Y₁ ⟶ X₂) (c : X₁ ⟶ Y₂) (d : Y₁ ⟶ Y₂) :
    T.map (biprod.desc (biprod.lift a c) (biprod.lift b d)) ≫ (mapBiprodIso T X₂ Y₂).inv =
      (mapBiprodIso T X₁ Y₁).inv ≫
        biprod.desc (biprod.lift (T.map a) (T.map c)) (biprod.lift (T.map b) (T.map d)) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, mapBiprodIso_hom_map_block]

/-- Any natural transformation `ω : 𝟭 A ⟶ T` is diagonal on binary biproducts after identifying
`T.obj (X ⊞ Y)` with `T.obj X ⊞ T.obj Y` via `mapBiprodIso`. -/
@[reassoc (attr := simp)]
theorem omega_biprod_comp_mapBiprodIso_inv (T : A ⥤ A) [T.Additive] (ω : 𝟭 A ⟶ T) (X Y : A) :
    ω.app (X ⊞ Y) ≫ (mapBiprodIso T X Y).inv = biprod.map (ω.app X) (ω.app Y) := by
  apply biprod.hom_ext
  · rw [Category.assoc, mapBiprodIso_inv_fst, ← ω.naturality biprod.fst]; simp
  · rw [Category.assoc, mapBiprodIso_inv_snd, ← ω.naturality biprod.snd]; simp

/-- The canonical isomorphism
`(functorPow T q).obj X ⊞ (functorPow T q).obj Y ≅ (functorPow T q).obj (X ⊞ Y)`
for an additive endofunctor `T` and any `q : ℕ`. -/
noncomputable def functorPowMapBiprodIso (T : A ⥤ A) [T.Additive] (q : ℕ) (X Y : A) :
    (functorPow T q).obj X ⊞ (functorPow T q).obj Y ≅ (functorPow T q).obj (X ⊞ Y) :=
  mapBiprodIso (functorPow T q) X Y

theorem functorPowMapBiprodIso_def (T : A ⥤ A) [T.Additive] (q : ℕ) (X Y : A) :
    functorPowMapBiprodIso T q X Y = mapBiprodIso (functorPow T q) X Y := rfl
@[reassoc (attr := simp)]
theorem inl_functorPowMapBiprodIso_hom (T : A ⥤ A) [T.Additive] (q : ℕ) (X Y : A) :
    biprod.inl ≫ (functorPowMapBiprodIso T q X Y).hom = (functorPow T q).map biprod.inl :=
  inl_mapBiprodIso_hom (functorPow T q) X Y
@[reassoc (attr := simp)]
theorem inr_functorPowMapBiprodIso_hom (T : A ⥤ A) [T.Additive] (q : ℕ) (X Y : A) :
    biprod.inr ≫ (functorPowMapBiprodIso T q X Y).hom = (functorPow T q).map biprod.inr :=
  inr_mapBiprodIso_hom (functorPow T q) X Y
@[reassoc (attr := simp)]
theorem functorPowMapBiprodIso_inv_fst (T : A ⥤ A) [T.Additive] (q : ℕ) (X Y : A) :
    (functorPowMapBiprodIso T q X Y).inv ≫ biprod.fst = (functorPow T q).map biprod.fst :=
  mapBiprodIso_inv_fst (functorPow T q) X Y
@[reassoc (attr := simp)]
theorem functorPowMapBiprodIso_inv_snd (T : A ⥤ A) [T.Additive] (q : ℕ) (X Y : A) :
    (functorPowMapBiprodIso T q X Y).inv ≫ biprod.snd = (functorPow T q).map biprod.snd :=
  mapBiprodIso_inv_snd (functorPow T q) X Y
@[simp] theorem functorPowMapBiprodIso_zero_hom (T : A ⥤ A) [T.Additive] (X Y : A) :
    (functorPowMapBiprodIso T 0 X Y).hom = 𝟙 (X ⊞ Y) := by
  apply biprod.hom_ext'
  · exact (inl_functorPowMapBiprodIso_hom T 0 X Y).trans (Category.comp_id _).symm
  · exact (inr_functorPowMapBiprodIso_hom T 0 X Y).trans (Category.comp_id _).symm
@[simp] theorem functorPowMapBiprodIso_zero_inv (T : A ⥤ A) [T.Additive] (X Y : A) :
    (functorPowMapBiprodIso T 0 X Y).inv = 𝟙 (X ⊞ Y) := by
  apply biprod.hom_ext
  · exact (functorPowMapBiprodIso_inv_fst T 0 X Y).trans (Category.id_comp _).symm
  · exact (functorPowMapBiprodIso_inv_snd T 0 X Y).trans (Category.id_comp _).symm

/-- Naturality of `functorPowMapBiprodIso` with respect to diagonal biproduct morphisms
`biprod.map f g`. -/
@[reassoc (attr := simp)]
theorem functorPowMapBiprodIso_hom_map_biprod_map (T : A ⥤ A) [T.Additive] (q : ℕ)
    {X₁ Y₁ X₂ Y₂ : A} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (functorPowMapBiprodIso T q X₁ Y₁).hom ≫ (functorPow T q).map (biprod.map f g) =
      biprod.map ((functorPow T q).map f) ((functorPow T q).map g) ≫
        (functorPowMapBiprodIso T q X₂ Y₂).hom :=
  mapBiprodIso_hom_map_biprod_map (functorPow T q) f g

/-- The canonical isomorphism `nextObj T X j ⊞ nextObj T Y j ≅ nextObj T (fun i ↦ X i ⊞ Y i) j`
identifying the binary biproduct of successor objects with the successor of the pointwise
biproduct. -/
noncomputable def nextObjBiprodIso (T : A ⥤ A) [T.Additive] {n : ℕ} [NeZero n]
    (X Y : Fin n → A) (j : Fin n) :
    nextObj T X j ⊞ nextObj T Y j ≅ nextObj T (fun i ↦ X i ⊞ Y i) j where
  hom := biprod.desc
    (nextMap T (fun i ↦ (biprod.inl : X i ⟶ X i ⊞ Y i)) j)
    (nextMap T (fun i ↦ (biprod.inr : Y i ⟶ X i ⊞ Y i)) j)
  inv := biprod.lift
    (nextMap T (fun i ↦ (biprod.fst : X i ⊞ Y i ⟶ X i)) j)
    (nextMap T (fun i ↦ (biprod.snd : X i ⊞ Y i ⟶ Y i)) j)
  hom_inv_id := by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← nextMap_comp]
  inv_hom_id := by
    rw [biprod.lift_desc, ← nextMap_comp, ← nextMap_comp, ← nextMap_add]
    simpa only [biprod.total] using nextMap_id T (fun i ↦ X i ⊞ Y i) j

@[reassoc (attr := simp)]
theorem inl_nextObjBiprodIso_hom (T : A ⥤ A) [T.Additive] {n : ℕ} [NeZero n]
    (X Y : Fin n → A) (j : Fin n) :
    biprod.inl ≫ (nextObjBiprodIso T X Y j).hom =
      nextMap T (fun i ↦ (biprod.inl : X i ⟶ X i ⊞ Y i)) j := biprod.inl_desc _ _
@[reassoc (attr := simp)]
theorem inr_nextObjBiprodIso_hom (T : A ⥤ A) [T.Additive] {n : ℕ} [NeZero n]
    (X Y : Fin n → A) (j : Fin n) :
    biprod.inr ≫ (nextObjBiprodIso T X Y j).hom =
      nextMap T (fun i ↦ (biprod.inr : Y i ⟶ X i ⊞ Y i)) j := biprod.inr_desc _ _
@[reassoc (attr := simp)]
theorem nextObjBiprodIso_inv_fst (T : A ⥤ A) [T.Additive] {n : ℕ} [NeZero n]
    (X Y : Fin n → A) (j : Fin n) :
    (nextObjBiprodIso T X Y j).inv ≫ biprod.fst =
      nextMap T (fun i ↦ (biprod.fst : X i ⊞ Y i ⟶ X i)) j := biprod.lift_fst _ _
@[reassoc (attr := simp)]
theorem nextObjBiprodIso_inv_snd (T : A ⥤ A) [T.Additive] {n : ℕ} [NeZero n]
    (X Y : Fin n → A) (j : Fin n) :
    (nextObjBiprodIso T X Y j).inv ≫ biprod.snd =
      nextMap T (fun i ↦ (biprod.snd : X i ⊞ Y i ⟶ Y i)) j := biprod.lift_snd _ _

end MapBiprod

/-! ### The category of `n`-fold matrix factorizations -/

/-- An `n`-fold `(A, T)`-factorization of a natural transformation `ω : 𝟭 A ⟶ T`, consisting of
objects `obj : Fin n → A` and differentials `d j : obj j ⟶ nextObj T obj j` whose cyclic `n`-fold
composites equal `ω.app (obj j)`. -/
structure NFoldFactorization {A : Type u} [Category.{v} A] (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (n : ℕ) [NeZero n] where
  /-- The `j`-th component object `X^j` for `j : Fin n`. -/
  obj : Fin n → A
  /-- The `j`-th differential `d^j : X^j ⟶ nextObj T obj j`. -/
  d : ∀ j : Fin n, obj j ⟶ nextObj T obj j
  /-- Every `n`-fold cyclic composite of differentials equals `ω.app (obj j)`. -/
  comp_d_eq_omega : ∀ j : Fin n, nFoldComp T obj d j = ω.app (obj j)

namespace NFoldFactorization

section Category

variable {A : Type u} [Category.{v} A] {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

/-- The `k`-th object `T^(k / n) (X.obj (k % n))` in the `ℕ`-indexed cyclic extension of `X`. -/
abbrev evalAt (X : NFoldFactorization T ω n) (k : ℕ) : A := evalObj T X.obj k

/-- The `k`-th differential `X.evalAt k ⟶ X.evalAt (k + 1)` in the cyclic extension of `X`. -/
abbrev dAt (X : NFoldFactorization T ω n) (k : ℕ) : X.evalAt k ⟶ X.evalAt (k + 1) :=
  evalD T X.obj X.d k

/-- The `m`-fold composite `X.evalAt k ⟶ X.evalAt (k + m)` of consecutive differentials of `X`. -/
abbrev compDAt (X : NFoldFactorization T ω n) (k m : ℕ) : X.evalAt k ⟶ X.evalAt (k + m) :=
  compEvalD T X.obj X.d k m

/-- If `ω` commutes with `T` (`∀ Z, ω.app (T.obj Z) = T.map (ω.app Z)`), then every `n`-fold
composite `X.compDAt k n` in the cyclic extension of `X` equals `ω.app (X.evalAt k)` composed
with the canonical object equality `T.obj (X.evalAt k) = X.evalAt (k + n)`. -/
theorem compDAt_n_eq_omega (X : NFoldFactorization T ω n)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (k : ℕ) :
    X.compDAt k n = ω.app (X.evalAt k) ≫ eqToHom (evalObj_add_n T X.obj k).symm := by
  have hcast : ∀ {a b : ℕ}, a = b →
      X.compDAt b n = ω.app (X.evalAt b) ≫ eqToHom (evalObj_add_n T X.obj b).symm →
      X.compDAt a n = ω.app (X.evalAt a) ≫ eqToHom (evalObj_add_n T X.obj a).symm := by
    rintro a b rfl; exact id
  have haux : ∀ (q r : ℕ) (hr : r < n),
      X.compDAt (r + q * n) n =
        ω.app (X.evalAt (r + q * n)) ≫ eqToHom (evalObj_add_n T X.obj (r + q * n)).symm := by
    intro q
    induction q with
    | zero =>
      intro r hr; refine hcast (b := r) (by simp) ?_
      let j : Fin n := ⟨r, hr⟩
      rw [compDAt, compEvalD_of_lt_eq_nFoldComp T X.obj X.d j, X.comp_d_eq_omega j]
      have hnat := ω.naturality (eqToHom (evalObj_of_lt T X.obj hr))
      dsimp only [Functor.id_map] at hnat
      change eqToHom (evalObj_of_lt T X.obj hr) ≫ ω.app (X.obj ⟨r, hr⟩) ≫ _ = _
      rw [← Category.assoc, hnat, Category.assoc, eqToHom_map, eqToHom_trans]
    | succ q ih =>
      intro r hr
      refine hcast (b := r + q * n + n) (by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]) ?_
      rw [compDAt, compEvalD_add_n T X.obj X.d (r + q * n) n]
      change eqToHom _ ≫ T.map (X.compDAt (r + q * n) n) ≫ eqToHom _ = _
      rw [ih r hr, Functor.map_comp, ← hω (X.evalAt (r + q * n))]
      have hnat := ω.naturality (eqToHom (evalObj_add_n T X.obj (r + q * n)))
      dsimp only [Functor.id_map] at hnat
      rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc,
        eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans]
  have hk : k % n + (k / n) * n = k := by rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod k n
  exact hcast hk.symm (haux (k / n) (k % n) (Nat.mod_lt k (pos_of_neZero n)))

/-- A morphism of `n`-fold `(A, T)`-factorizations of `ω`, consisting of component morphisms
`f j : X.obj j ⟶ Y.obj j` commuting with the differentials. -/
@[ext]
structure Hom (X Y : NFoldFactorization T ω n) where
  /-- The `j`-th component morphism `X.obj j ⟶ Y.obj j`. -/
  f : ∀ j : Fin n, X.obj j ⟶ Y.obj j
  /-- Compatibility with the differentials: `X.d j ≫ nextMap T f j = f j ≫ Y.d j`. -/
  comm : ∀ j : Fin n, X.d j ≫ nextMap T f j = f j ≫ Y.d j

attribute [reassoc] Hom.comm

/-- Category structure on `NFoldFactorization T ω n` with componentwise identities and
composition. -/
instance instCategory : Category (NFoldFactorization T ω n) where
  Hom X Y := Hom X Y
  id X := { f := fun j ↦ 𝟙 (X.obj j), comm := fun j ↦ by simp }
  comp φ ψ :=
    { f := fun j ↦ φ.f j ≫ ψ.f j
      comm := fun j ↦ by
        rw [nextMap_comp, ← Category.assoc, φ.comm j, Category.assoc, ψ.comm j, Category.assoc] }
  id_comp _ := by ext j; exact Category.id_comp _
  comp_id _ := by ext j; exact Category.comp_id _
  assoc _ _ _ := by ext j; exact Category.assoc _ _ _

@[ext] theorem hom_ext {X Y : NFoldFactorization T ω n} {φ ψ : X ⟶ Y}
    (h : ∀ j : Fin n, φ.f j = ψ.f j) : φ = ψ := Hom.ext (funext h)
@[simp] theorem id_f (X : NFoldFactorization T ω n) (j : Fin n) :
    (𝟙 X : X ⟶ X).f j = 𝟙 (X.obj j) := rfl
@[simp, reassoc] theorem comp_f {X Y Z : NFoldFactorization T ω n}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (j : Fin n) : (φ ≫ ψ).f j = φ.f j ≫ ψ.f j := rfl

/-- The `k`-th component morphism `X.evalAt k ⟶ Y.evalAt k` in the `ℕ`-indexed cyclic extension
of a morphism `φ : X ⟶ Y`, given by `(functorPow T (k / n)).map (φ.f (k % n))`. -/
def Hom.at {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k : ℕ) :
    X.evalAt k ⟶ Y.evalAt k := evalMap T φ.f k

theorem Hom.at_def {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k : ℕ) :
    φ.at k =
      (functorPow T (k / n)).map (φ.f ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) :=
  rfl
theorem Hom.at_of_lt {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) {k : ℕ} (hk : k < n) :
    φ.at k =
      eqToHom (evalObj_of_lt T X.obj hk) ≫ φ.f ⟨k, hk⟩ ≫
        eqToHom (evalObj_of_lt T Y.obj hk).symm := evalMap_of_lt T φ.f hk
theorem Hom.at_add_n {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k : ℕ) :
    φ.at (k + n) =
      eqToHom (evalObj_add_n T X.obj k) ≫ T.map (φ.at k) ≫
        eqToHom (evalObj_add_n T Y.obj k).symm := evalMap_add_n T φ.f k
@[simp] theorem Hom.at_id (X : NFoldFactorization T ω n) (k : ℕ) :
    (𝟙 X : X ⟶ X).at k = 𝟙 (X.evalAt k) := (functorPow T (k / n)).map_id _
@[simp, reassoc] theorem Hom.at_comp {X Y Z : NFoldFactorization T ω n}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (k : ℕ) : (φ ≫ ψ).at k = φ.at k ≫ ψ.at k :=
  (functorPow T (k / n)).map_comp _ _

/-- Every morphism `φ : X ⟶ Y` commutes with the extended differentials `dAt` at all indices. -/
@[reassoc] theorem Hom.dAt_comp_at {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k : ℕ) :
    X.dAt k ≫ φ.at (k + 1) = φ.at k ≫ Y.dAt k := evalD_comp_evalMap T φ.comm k

/-- Every morphism `φ : X ⟶ Y` commutes with every `m`-fold differential composite `compDAt`. -/
@[reassoc] theorem Hom.compDAt_comp_at {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k m : ℕ) :
    X.compDAt k m ≫ φ.at (k + m) = φ.at k ≫ Y.compDAt k m := compEvalD_comp_evalMap T φ.comm k m

/-- Construct an isomorphism in `NFoldFactorization T ω n` from componentwise isomorphisms
`e j : X.obj j ≅ Y.obj j` whose forward morphisms commute with the differentials. -/
def isoMk {X Y : NFoldFactorization T ω n} (e : ∀ j : Fin n, X.obj j ≅ Y.obj j)
    (comm : ∀ j : Fin n, X.d j ≫ nextMap T (fun i ↦ (e i).hom) j = (e j).hom ≫ Y.d j) :
    X ≅ Y where
  hom := { f := fun j ↦ (e j).hom, comm := comm }
  inv :=
    { f := fun j ↦ (e j).inv
      comm := fun j ↦ by
        have h1 : nextMap T (fun i ↦ (e i).hom) j ≫ nextMap T (fun i ↦ (e i).inv) j =
            𝟙 (nextObj T X.obj j) := by rw [← nextMap_comp]; simp
        have h2 := congrArg (fun u ↦ (e j).inv ≫ u ≫ nextMap T (fun i ↦ (e i).inv) j) (comm j)
        rw [Category.assoc, Category.assoc, h1, Category.comp_id, Iso.inv_hom_id_assoc] at h2
        exact h2.symm }
  hom_inv_id := hom_ext fun j ↦ (e j).hom_inv_id
  inv_hom_id := hom_ext fun j ↦ (e j).inv_hom_id

@[simp] theorem isoMk_hom_f {X Y : NFoldFactorization T ω n} (e : ∀ j : Fin n, X.obj j ≅ Y.obj j)
    (comm : ∀ j : Fin n, X.d j ≫ nextMap T (fun i ↦ (e i).hom) j = (e j).hom ≫ Y.d j)
    (j : Fin n) : (isoMk e comm).hom.f j = (e j).hom := rfl
@[simp] theorem isoMk_inv_f {X Y : NFoldFactorization T ω n} (e : ∀ j : Fin n, X.obj j ≅ Y.obj j)
    (comm : ∀ j : Fin n, X.d j ≫ nextMap T (fun i ↦ (e i).hom) j = (e j).hom ≫ Y.d j)
    (j : Fin n) : (isoMk e comm).inv.f j = (e j).inv := rfl

/-- A morphism `φ : X ⟶ Y` in `NFoldFactorization T ω n` is an isomorphism if and only if each
component `φ.f j` is an isomorphism in `A`. -/
theorem isIso_iff {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) :
    IsIso φ ↔ ∀ j : Fin n, IsIso (φ.f j) := by
  constructor
  · intro _ j
    exact ⟨⟨(inv φ).f j,
      congrArg (fun ψ : X ⟶ X ↦ ψ.f j) (IsIso.hom_inv_id φ),
      congrArg (fun ψ : Y ⟶ Y ↦ ψ.f j) (IsIso.inv_hom_id φ)⟩⟩
  · intro h
    let e : ∀ j : Fin n, X.obj j ≅ Y.obj j := fun j ↦ asIso (φ.f j)
    have hφ : φ = (isoMk e φ.comm).hom := hom_ext fun _ ↦ rfl
    rw [hφ]; infer_instance

variable (T ω n)

/-- The `j`-th projection functor `NFoldFactorization T ω n ⥤ A` sending `X` to `X.obj j` and
`φ` to `φ.f j`. -/
def eval (j : Fin n) : NFoldFactorization T ω n ⥤ A where
  obj X := X.obj j
  map φ := φ.f j
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem eval_obj (j : Fin n) (X : NFoldFactorization T ω n) :
    (eval T ω n j).obj X = X.obj j := rfl
@[simp] theorem eval_map (j : Fin n) {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) :
    (eval T ω n j).map φ = φ.f j := rfl

end Category

/-! ### Preadditive structure and zero objects -/

section Preadditive

open Limits

variable {A : Type u} [Category.{v} A] [Preadditive A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

/-- Componentwise preadditive structure on `NFoldFactorization T ω n` when `A` is preadditive
and `T` is additive. -/
instance instPreadditive : Preadditive (NFoldFactorization T ω n) where
  homGroup X Y :=
    { zero := { f := fun _ ↦ 0, comm := fun j ↦ by simp }
      add := fun φ ψ ↦
        { f := fun j ↦ φ.f j + ψ.f j
          comm := fun j ↦ by simp [Preadditive.comp_add, Preadditive.add_comp, φ.comm, ψ.comm] }
      neg := fun φ ↦ { f := fun j ↦ -φ.f j, comm := fun j ↦ by simp [φ.comm] }
      sub := fun φ ψ ↦
        { f := fun j ↦ φ.f j - ψ.f j
          comm := fun j ↦ by simp [Preadditive.comp_sub, Preadditive.sub_comp, φ.comm, ψ.comm] }
      nsmul := fun m φ ↦
        { f := fun j ↦ m • φ.f j
          comm := fun j ↦ by simp [Preadditive.comp_nsmul, Preadditive.nsmul_comp, φ.comm] }
      zsmul := fun m φ ↦
        { f := fun j ↦ m • φ.f j
          comm := fun j ↦ by simp [Preadditive.comp_zsmul, Preadditive.zsmul_comp, φ.comm] }
      add_assoc := fun _ _ _ ↦ hom_ext fun _ ↦ add_assoc _ _ _
      zero_add := fun _ ↦ hom_ext fun _ ↦ zero_add _
      add_zero := fun _ ↦ hom_ext fun _ ↦ add_zero _
      add_comm := fun _ _ ↦ hom_ext fun _ ↦ add_comm _ _
      neg_add_cancel := fun _ ↦ hom_ext fun _ ↦ neg_add_cancel _
      sub_eq_add_neg := fun _ _ ↦ hom_ext fun _ ↦ sub_eq_add_neg _ _
      nsmul_zero := fun _ ↦ hom_ext fun _ ↦ zero_nsmul _
      nsmul_succ := fun _ _ ↦ hom_ext fun _ ↦ succ_nsmul _ _
      zsmul_zero' := fun _ ↦ hom_ext fun _ ↦ zero_zsmul _
      zsmul_succ' := fun _ _ ↦ hom_ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
      zsmul_neg' := fun _ _ ↦ hom_ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _ }
  add_comp _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _

@[simp] theorem zero_f {X Y : NFoldFactorization T ω n} (j : Fin n) : (0 : X ⟶ Y).f j = 0 := rfl
@[simp] theorem add_f {X Y : NFoldFactorization T ω n} (φ ψ : X ⟶ Y) (j : Fin n) :
    (φ + ψ).f j = φ.f j + ψ.f j := rfl
@[simp] theorem neg_f {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (j : Fin n) :
    (-φ).f j = -φ.f j := rfl
@[simp] theorem sub_f {X Y : NFoldFactorization T ω n} (φ ψ : X ⟶ Y) (j : Fin n) :
    (φ - ψ).f j = φ.f j - ψ.f j := rfl
@[simp] theorem nsmul_f {X Y : NFoldFactorization T ω n} (m : ℕ) (φ : X ⟶ Y) (j : Fin n) :
    (m • φ).f j = m • φ.f j := rfl
@[simp] theorem zsmul_f {X Y : NFoldFactorization T ω n} (m : ℤ) (φ : X ⟶ Y) (j : Fin n) :
    (m • φ).f j = m • φ.f j := rfl

@[simp] theorem Hom.at_zero {X Y : NFoldFactorization T ω n} (k : ℕ) :
    (0 : X ⟶ Y).at k = 0 := (functorPow T (k / n)).map_zero _ _
@[simp] theorem Hom.at_add {X Y : NFoldFactorization T ω n} (φ ψ : X ⟶ Y) (k : ℕ) :
    (φ + ψ).at k = φ.at k + ψ.at k := (functorPow T (k / n)).map_add
@[simp] theorem Hom.at_neg {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k : ℕ) :
    (-φ).at k = -φ.at k := (functorPow T (k / n)).map_neg
@[simp] theorem Hom.at_sub {X Y : NFoldFactorization T ω n} (φ ψ : X ⟶ Y) (k : ℕ) :
    (φ - ψ).at k = φ.at k - ψ.at k := (functorPow T (k / n)).map_sub
@[simp] theorem Hom.at_nsmul {X Y : NFoldFactorization T ω n} (m : ℕ) (φ : X ⟶ Y) (k : ℕ) :
    (m • φ).at k = m • φ.at k := (functorPow T (k / n)).map_nsmul
@[simp] theorem Hom.at_zsmul {X Y : NFoldFactorization T ω n} (m : ℤ) (φ : X ⟶ Y) (k : ℕ) :
    (m • φ).at k = m • φ.at k := (functorPow T (k / n)).map_zsmul

/-- Each component projection functor `eval T ω n j` is additive. -/
instance eval_additive (j : Fin n) : (eval T ω n j).Additive where map_add := rfl

/-- An `n`-fold factorization `X` is a zero object if and only if each component `X.obj j` is a
zero object in `A`. -/
theorem isZero_iff (X : NFoldFactorization T ω n) :
    IsZero X ↔ ∀ j : Fin n, IsZero (X.obj j) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h j ↦ congrArg (fun φ : X ⟶ X ↦ φ.f j) h, fun h ↦ hom_ext h⟩

section ZeroObject

open scoped ZeroObject

variable [HasZeroObject A]

omit [T.Additive] in
variable (T ω n) in
/-- The trivial `n`-fold `(A, T)`-factorization `(0, 0)` having the zero object of `A` at every
index and zero differentials. -/
noncomputable def zeroObj : NFoldFactorization T ω n where
  obj _ := 0
  d _ := 0
  comp_d_eq_omega _ := (isZero_zero A).eq_of_src _ _

omit [T.Additive] in
@[simp] theorem zeroObj_obj (j : Fin n) : (zeroObj T ω n).obj j = 0 := rfl

omit [T.Additive] in
@[simp] theorem zeroObj_d (j : Fin n) : (zeroObj T ω n).d j = 0 := rfl

/-- The trivial `n`-fold factorization `zeroObj T ω n` is a zero object of
`NFoldFactorization T ω n`. -/
theorem isZero_zeroObj : IsZero (zeroObj T ω n) := (isZero_iff _).2 fun _ ↦ isZero_zero A

/-- Existence of a zero object in `NFoldFactorization T ω n`. -/
instance instHasZeroObject : HasZeroObject (NFoldFactorization T ω n) :=
  ⟨⟨zeroObj T ω n, isZero_zeroObj⟩⟩

end ZeroObject

/-! ### Binary and finite biproducts -/

section Biproducts

variable [HasBinaryBiproducts A]

/-- The componentwise binary biproduct `X ⊕ Y` of two `n`-fold `(A, T)`-factorizations of `ω`. -/
noncomputable def biprodObj (X Y : NFoldFactorization T ω n) : NFoldFactorization T ω n where
  obj j := X.obj j ⊞ Y.obj j
  d j := biprod.map (X.d j) (Y.d j) ≫ (nextObjBiprodIso T X.obj Y.obj j).hom
  comp_d_eq_omega j := by
    have hfst : ∀ i : Fin n,
        (biprod.map (X.d i) (Y.d i) ≫ (nextObjBiprodIso T X.obj Y.obj i).hom) ≫
          nextMap T (fun k ↦ (biprod.fst : X.obj k ⊞ Y.obj k ⟶ X.obj k)) i =
        biprod.fst ≫ X.d i := fun i ↦ by
      rw [Category.assoc, ← nextObjBiprodIso_inv_fst, Iso.hom_inv_id_assoc, biprod.map_fst]
    have hsnd : ∀ i : Fin n,
        (biprod.map (X.d i) (Y.d i) ≫ (nextObjBiprodIso T X.obj Y.obj i).hom) ≫
          nextMap T (fun k ↦ (biprod.snd : X.obj k ⊞ Y.obj k ⟶ Y.obj k)) i =
        biprod.snd ≫ Y.d i := fun i ↦ by
      rw [Category.assoc, ← nextObjBiprodIso_inv_snd, Iso.hom_inv_id_assoc, biprod.map_snd]
    rw [← cancel_mono (mapBiprodIso T (X.obj j) (Y.obj j)).inv]
    apply biprod.hom_ext
    · rw [Category.assoc, mapBiprodIso_inv_fst, nFoldComp_comp_map T hfst j,
        X.comp_d_eq_omega j, omega_biprod_comp_mapBiprodIso_inv, biprod.map_fst]; rfl
    · rw [Category.assoc, mapBiprodIso_inv_snd, nFoldComp_comp_map T hsnd j,
        Y.comp_d_eq_omega j, omega_biprod_comp_mapBiprodIso_inv, biprod.map_snd]; rfl

@[simp] theorem biprodObj_obj (X Y : NFoldFactorization T ω n) (j : Fin n) :
    (biprodObj X Y).obj j = (X.obj j ⊞ Y.obj j) := rfl
theorem biprodObj_d (X Y : NFoldFactorization T ω n) (j : Fin n) :
    (biprodObj X Y).d j =
      biprod.map (X.d j) (Y.d j) ≫ (nextObjBiprodIso T X.obj Y.obj j).hom := rfl

/-- The left inclusion `X ⟶ biprodObj X Y`. -/
noncomputable def biprodInl (X Y : NFoldFactorization T ω n) : X ⟶ biprodObj X Y where
  f _ := biprod.inl
  comm j := by
    change X.d j ≫ nextMap T (fun i ↦ (biprod.inl : X.obj i ⟶ X.obj i ⊞ Y.obj i)) j =
      biprod.inl ≫ biprod.map (X.d j) (Y.d j) ≫ (nextObjBiprodIso T X.obj Y.obj j).hom
    rw [← inl_nextObjBiprodIso_hom, biprod.inl_map_assoc]

/-- The right inclusion `Y ⟶ biprodObj X Y`. -/
noncomputable def biprodInr (X Y : NFoldFactorization T ω n) : Y ⟶ biprodObj X Y where
  f _ := biprod.inr
  comm j := by
    change Y.d j ≫ nextMap T (fun i ↦ (biprod.inr : Y.obj i ⟶ X.obj i ⊞ Y.obj i)) j =
      biprod.inr ≫ biprod.map (X.d j) (Y.d j) ≫ (nextObjBiprodIso T X.obj Y.obj j).hom
    rw [← inr_nextObjBiprodIso_hom, biprod.inr_map_assoc]

/-- The first projection `biprodObj X Y ⟶ X`. -/
noncomputable def biprodFst (X Y : NFoldFactorization T ω n) : biprodObj X Y ⟶ X where
  f _ := biprod.fst
  comm j := by
    change (biprod.map (X.d j) (Y.d j) ≫ (nextObjBiprodIso T X.obj Y.obj j).hom) ≫
      nextMap T (fun i ↦ (biprod.fst : X.obj i ⊞ Y.obj i ⟶ X.obj i)) j = biprod.fst ≫ X.d j
    rw [Category.assoc, ← nextObjBiprodIso_inv_fst, Iso.hom_inv_id_assoc, biprod.map_fst]

/-- The second projection `biprodObj X Y ⟶ Y`. -/
noncomputable def biprodSnd (X Y : NFoldFactorization T ω n) : biprodObj X Y ⟶ Y where
  f _ := biprod.snd
  comm j := by
    change (biprod.map (X.d j) (Y.d j) ≫ (nextObjBiprodIso T X.obj Y.obj j).hom) ≫
      nextMap T (fun i ↦ (biprod.snd : X.obj i ⊞ Y.obj i ⟶ Y.obj i)) j = biprod.snd ≫ Y.d j
    rw [Category.assoc, ← nextObjBiprodIso_inv_snd, Iso.hom_inv_id_assoc, biprod.map_snd]

@[simp] theorem biprodInl_f (X Y : NFoldFactorization T ω n) (j : Fin n) :
    (biprodInl X Y).f j = biprod.inl := rfl
@[simp] theorem biprodInr_f (X Y : NFoldFactorization T ω n) (j : Fin n) :
    (biprodInr X Y).f j = biprod.inr := rfl
@[simp] theorem biprodFst_f (X Y : NFoldFactorization T ω n) (j : Fin n) :
    (biprodFst X Y).f j = biprod.fst := rfl
@[simp] theorem biprodSnd_f (X Y : NFoldFactorization T ω n) (j : Fin n) :
    (biprodSnd X Y).f j = biprod.snd := rfl

/-- The explicit binary bicone on `biprodObj X Y`. -/
noncomputable def biprodBicone (X Y : NFoldFactorization T ω n) : BinaryBicone X Y where
  pt := biprodObj X Y
  fst := biprodFst X Y
  snd := biprodSnd X Y
  inl := biprodInl X Y
  inr := biprodInr X Y
  inl_fst := hom_ext fun _ ↦ biprod.inl_fst
  inl_snd := hom_ext fun _ ↦ biprod.inl_snd
  inr_fst := hom_ext fun _ ↦ biprod.inr_fst
  inr_snd := hom_ext fun _ ↦ biprod.inr_snd

@[simp] theorem biprodBicone_pt (X Y : NFoldFactorization T ω n) :
    (biprodBicone X Y).pt = biprodObj X Y := rfl
@[simp] theorem biprodBicone_fst (X Y : NFoldFactorization T ω n) :
    (biprodBicone X Y).fst = biprodFst X Y := rfl
@[simp] theorem biprodBicone_snd (X Y : NFoldFactorization T ω n) :
    (biprodBicone X Y).snd = biprodSnd X Y := rfl
@[simp] theorem biprodBicone_inl (X Y : NFoldFactorization T ω n) :
    (biprodBicone X Y).inl = biprodInl X Y := rfl
@[simp] theorem biprodBicone_inr (X Y : NFoldFactorization T ω n) :
    (biprodBicone X Y).inr = biprodInr X Y := rfl

/-- The binary bicone `biprodBicone X Y` is a bilimit bicone in `NFoldFactorization T ω n`. -/
noncomputable def biprodBiconeIsBilimit (X Y : NFoldFactorization T ω n) :
    (biprodBicone X Y).IsBilimit :=
  isBinaryBilimitOfTotal (biprodBicone X Y) (hom_ext fun _ ↦ biprod.total)

/-- Existence of binary biproducts in `NFoldFactorization T ω n`. -/
instance instHasBinaryBiproducts : HasBinaryBiproducts (NFoldFactorization T ω n) where
  has_binary_biproduct X Y :=
    HasBinaryBiproduct.mk { bicone := biprodBicone X Y, isBilimit := biprodBiconeIsBilimit X Y }

/-- Existence of all finite biproducts in `NFoldFactorization T ω n` when `A` has a zero object
and binary biproducts. -/
instance instHasFiniteBiproducts [HasZeroObject A] :
    HasFiniteBiproducts (NFoldFactorization T ω n) := by
  have : HasFiniteProducts (NFoldFactorization T ω n) :=
    hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- The canonical isomorphism `(biprodObj X Y).evalAt k ≅ X.evalAt k ⊞ Y.evalAt k` at every
extended index `k : ℕ`. -/
noncomputable def biprodObjEvalAtIso (X Y : NFoldFactorization T ω n) (k : ℕ) :
    (biprodObj X Y).evalAt k ≅ X.evalAt k ⊞ Y.evalAt k :=
  (functorPowMapBiprodIso T (k / n)
    (X.obj ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩)
    (Y.obj ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩)).symm

@[reassoc (attr := simp)]
theorem biprodObjEvalAtIso_hom_fst (X Y : NFoldFactorization T ω n) (k : ℕ) :
    (biprodObjEvalAtIso X Y k).hom ≫ biprod.fst = (biprodFst X Y).at k :=
  functorPowMapBiprodIso_inv_fst T (k / n) _ _
@[reassoc (attr := simp)]
theorem biprodObjEvalAtIso_hom_snd (X Y : NFoldFactorization T ω n) (k : ℕ) :
    (biprodObjEvalAtIso X Y k).hom ≫ biprod.snd = (biprodSnd X Y).at k :=
  functorPowMapBiprodIso_inv_snd T (k / n) _ _
@[reassoc (attr := simp)]
theorem inl_biprodObjEvalAtIso_inv (X Y : NFoldFactorization T ω n) (k : ℕ) :
    biprod.inl ≫ (biprodObjEvalAtIso X Y k).inv = (biprodInl X Y).at k :=
  inl_functorPowMapBiprodIso_hom T (k / n) _ _
@[reassoc (attr := simp)]
theorem inr_biprodObjEvalAtIso_inv (X Y : NFoldFactorization T ω n) (k : ℕ) :
    biprod.inr ≫ (biprodObjEvalAtIso X Y k).inv = (biprodInr X Y).at k :=
  inr_functorPowMapBiprodIso_hom T (k / n) _ _

/-- The `k`-th differential of `biprodObj X Y` corresponds under `biprodObjEvalAtIso` to the
block-diagonal morphism `biprod.map (X.dAt k) (Y.dAt k)`. -/
theorem evalD_biprodObj (X Y : NFoldFactorization T ω n) (k : ℕ) :
    (biprodObj X Y).dAt k =
      (biprodObjEvalAtIso X Y k).hom ≫ biprod.map (X.dAt k) (Y.dAt k) ≫
        (biprodObjEvalAtIso X Y (k + 1)).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply biprod.hom_ext
  · rw [Category.assoc, biprodObjEvalAtIso_hom_fst, Hom.dAt_comp_at,
      Category.assoc, biprod.map_fst, biprodObjEvalAtIso_hom_fst_assoc]
  · rw [Category.assoc, biprodObjEvalAtIso_hom_snd, Hom.dAt_comp_at,
      Category.assoc, biprod.map_snd, biprodObjEvalAtIso_hom_snd_assoc]

/-- Intertwining form of `evalD_biprodObj` without inverses. -/
@[reassoc]
theorem evalD_biprodObj_comp_iso_hom (X Y : NFoldFactorization T ω n) (k : ℕ) :
    (biprodObj X Y).dAt k ≫ (biprodObjEvalAtIso X Y (k + 1)).hom =
      (biprodObjEvalAtIso X Y k).hom ≫ biprod.map (X.dAt k) (Y.dAt k) := by
  rw [evalD_biprodObj, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Biproducts

end Preadditive

end NFoldFactorization

end Papers.arxiv_2511_21379
