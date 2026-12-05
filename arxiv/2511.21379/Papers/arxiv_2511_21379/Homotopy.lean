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

public import Papers.arxiv_2511_21379.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Additive

/-!
# Homotopies and the Homotopy Category of `n`-Fold Matrix Factorizations

This module formalizes diagonal homotopies between morphisms of $n$-fold
$(\mathcal{A}, T)$-factorizations of a natural transformation
$\omega : \mathrm{Id}_{\mathcal{A}} \to T$, their periodic $\mathbb{N}$-indexed extension,
algebraic operations on homotopies, the two-sided ideal of null-homotopic morphisms, and the
resulting homotopy category $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$ constructed as a
morphism-ideal quotient.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy`: diagonal homotopies
  $s = (s^0, \dots, s^{n-1})$ between parallel morphisms $f, g : X \to Y$ in
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy.at`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy.at_comm`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy.ofAt`: periodic $\mathbb{N}$-indexed
  extension of a homotopy satisfying $f_{k+1} - g_{k+1} = d_Y^k \circ s^k + s^{k+1} \circ
  d_X^{k+1}$, and reconstruction of a homotopy from a periodic $\mathbb{N}$-indexed family.
- `Papers.«arxiv-2511.21379».NFoldFactorization.IsHomotopic`: the homotopy equivalence relation
  $f \sim g$, together with reflexivity, symmetry, transitivity, and compatibility with addition
  and composition.
- `Papers.«arxiv-2511.21379».NFoldFactorization.nullHomotopicIdeal`: the two-sided morphism ideal
  of null-homotopic morphisms in $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.NFoldHomotopyCategory`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyQuotientFunctor`: the homotopy category
  $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$ and its canonical additive quotient functor,
  together with characterizations of morphism equality, null morphisms, zero objects, and
  homotopy equivalences.

## Source correspondence

Formalizes Section 2 (Definition 2.3 and the construction of the homotopy category
$\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$) of Yixia Zhang and Panyue Zhou, *Triangulated
categories arising from $n$-fold matrix factorizations* (`arXiv:2511.21379v1`, `ZZ1126.tex`,
lines 331--396):

- Definition 2.3: `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.IsHomotopic`.
- Equivalence relation and compatibility with addition and composition:
  `Papers.«arxiv-2511.21379».NFoldFactorization.isHomotopic_refl`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isHomotopic_symm`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isHomotopic_trans`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isHomotopic_add`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isHomotopic_comp`.
- Homotopy category $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$:
  `Papers.«arxiv-2511.21379».NFoldFactorization.nullHomotopicIdeal`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.NFoldHomotopyCategory`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyQuotientFunctor`.

## Formalization notes

None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory

namespace NFoldFactorization

section IndexingHelpers

variable {A : Type u} [Category.{v} A] {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

private lemma nat_succ_div_of_mod_succ_lt {k m : ℕ} (h : k % m + 1 < m) : (k + 1) / m = k / m := by
  have hm : 0 < m := by omega
  have h1 : k + 1 = k % m + 1 + m * (k / m) := by have := Nat.div_add_mod k m; omega
  rw [h1, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt h, Nat.zero_add]

private lemma nat_succ_mod_of_mod_succ_lt {k m : ℕ} (h : k % m + 1 < m) :
    (k + 1) % m = k % m + 1 := by
  have h1 : k + 1 = k % m + 1 + m * (k / m) := by have := Nat.div_add_mod k m; omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private lemma nat_succ_eq_mul_div_succ {k m : ℕ} [NeZero m] (h : ¬ k % m + 1 < m) :
    k + 1 = m * (k / m + 1) := by
  have hlt := Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne m))
  have h1 := Nat.div_add_mod k m
  rw [Nat.mul_add, Nat.mul_one]; omega

/-- For any positive index `0 < j.val`, `nextObj T X ⟨j.val - 1, _⟩ = X j`. -/
theorem nextObj_pred_eq {X : Fin n → A} (j : Fin n) (hj : 0 < j.val) :
    nextObj T X ⟨j.val - 1, by omega⟩ = X j := by
  have hlt : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
  rw [nextObj_of_lt T X hlt]
  congr 1
  exact Fin.ext (by dsimp; omega)

omit [NeZero n] in
private lemma map_congr_fin {X Y : Fin n → A} (f : ∀ i : Fin n, X i ⟶ Y i)
    {i j : Fin n} (h : i = j) :
    f i = eqToHom (congrArg X h) ≫ f j ≫ eqToHom (congrArg Y h).symm := by
  subst h; simp

private lemma nextMap_pred_eq {X Y : Fin n → A} (f : ∀ i : Fin n, X i ⟶ Y i)
    (j : Fin n) (hj : 0 < j.val) :
    nextMap T f ⟨j.val - 1, by omega⟩ =
      eqToHom (nextObj_pred_eq (T := T) (X := X) j hj) ≫ f j ≫
        eqToHom (nextObj_pred_eq (T := T) (X := Y) j hj).symm := by
  have hlt : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
  rw [nextMap_of_lt T f hlt,
    map_congr_fin f (Fin.ext (by dsimp; omega) : (⟨(⟨j.val - 1, by omega⟩ : Fin n).val + 1, hlt⟩ :
      Fin n) = j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Shifting the index of `U.evalAt (k + 1)` by `n` applies the endofunctor `T`. -/
theorem evalAt_add_n_succ (U : NFoldFactorization T ω n) (k : ℕ) :
    U.evalAt (k + n + 1) = T.obj (U.evalAt (k + 1)) := by
  change evalObj T U.obj (k + n + 1) = T.obj (evalObj T U.obj (k + 1))
  rw [Nat.add_right_comm k n 1, evalObj_add_n]

private lemma evalAt_eq_functorPow (U : NFoldFactorization T ω n) (k q : ℕ) (j : Fin n)
    (hq : k / n = q) (hj : (⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) = j) :
    U.evalAt k = (functorPow T q).obj (U.obj j) := by
  change evalObj T U.obj k = _
  rw [evalObj_def, hq, hj]

private lemma evalAt_succ_eq_functorPow_nextObj (U : NFoldFactorization T ω n) (k q : ℕ)
    (j : Fin n) (hq : k / n = q)
    (hj : (⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) = j) :
    U.evalAt (k + 1) = (functorPow T q).obj (nextObj T U.obj j) := by
  change evalObj T U.obj (k + 1) = _
  rw [evalObj_succ_eq_functorPow_nextObj, hq, hj]

private lemma hom_at_congr {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k q : ℕ) (j : Fin n)
    (hq : k / n = q)
    (hj : (⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) = j) :
    φ.at k =
      eqToHom (evalAt_eq_functorPow X k q j hq hj) ≫
        (functorPow T q).map (φ.f j) ≫
        eqToHom (evalAt_eq_functorPow Y k q j hq hj).symm := by
  subst hq; subst hj
  rw [Hom.at_def]
  change (functorPow T (k / n)).map
      (φ.f ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) =
    eqToHom rfl ≫
      (functorPow T (k / n)).map
        (φ.f ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) ≫
      eqToHom rfl
  simp

private lemma dAt_congr (U : NFoldFactorization T ω n) (k q : ℕ) (j : Fin n)
    (hq : k / n = q)
    (hj : (⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) = j) :
    U.dAt k =
      eqToHom (evalAt_eq_functorPow U k q j hq hj) ≫
        (functorPow T q).map (U.d j) ≫
        eqToHom (evalAt_succ_eq_functorPow_nextObj U k q j hq hj).symm := by
  have hk : k % n + (k / n) * n = k := by
    rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod k n
  have hcongr : ∀ {a b : ℕ} (hab : a = b),
      U.dAt a = eqToHom (by rw [hab]) ≫ U.dAt b ≫ eqToHom (by rw [hab]) := by
    rintro a b rfl; simp
  have haux : ∀ (q' r : ℕ) (hr : r < n),
      U.dAt (r + q' * n) =
        eqToHom (evalAt_eq_functorPow U (r + q' * n) q' ⟨r, hr⟩
          (by rw [Nat.add_mul_div_right r q' (Nat.pos_of_ne_zero (NeZero.ne n)),
            Nat.div_eq_of_lt hr, Nat.zero_add])
          (Fin.ext (by dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]))) ≫
        (functorPow T q').map (U.d ⟨r, hr⟩) ≫
        eqToHom (evalAt_succ_eq_functorPow_nextObj U (r + q' * n) q' ⟨r, hr⟩
          (by rw [Nat.add_mul_div_right r q' (Nat.pos_of_ne_zero (NeZero.ne n)),
            Nat.div_eq_of_lt hr, Nat.zero_add])
          (Fin.ext (by dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]))).symm := by
    intro q'
    induction q' with
    | zero =>
      intro r hr
      refine (hcongr (show r + 0 * n = r by simp)).trans ?_
      change eqToHom _ ≫ evalD T U.obj U.d r ≫ eqToHom _ = _
      rw [evalD_of_lt T U.obj U.d hr, functorPow_map_zero]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rfl
    | succ q' ih =>
      intro r hr
      have heq : r + (q' + 1) * n = r + q' * n + n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [hcongr heq]
      change eqToHom _ ≫ evalD T U.obj U.d (r + q' * n + n) ≫ eqToHom _ = _
      rw [evalD_add_n T U.obj U.d (r + q' * n)]
      change eqToHom _ ≫ (eqToHom _ ≫ T.map (U.dAt (r + q' * n)) ≫ eqToHom _) ≫ eqToHom _ = _
      rw [ih r hr, T.map_comp, T.map_comp, eqToHom_map, eqToHom_map, functorPow_map_succ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rfl
  subst hq; subst hj
  rw [hcongr hk.symm, haux (k / n) (k % n) (Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n)))]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma dAt_congr_idx (U : NFoldFactorization T ω n) {a b : ℕ} (hab : a = b) :
    U.dAt a = eqToHom (by rw [hab]) ≫ U.dAt b ≫ eqToHom (by rw [hab]) := by
  subst hab; simp

private lemma sAt_congr_idx {X Y : NFoldFactorization T ω n}
    (sAt : ∀ k : ℕ, X.evalAt (k + 1) ⟶ Y.evalAt k) {a b : ℕ} (hab : a = b) :
    sAt a = eqToHom (by rw [hab]) ≫ sAt b ≫ eqToHom (by rw [hab]) := by
  subst hab; simp

end IndexingHelpers

section Homotopy

variable {A : Type u} [Category.{v} A] [Preadditive A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

/-- A diagonal homotopy between two morphisms `f, g : X ⟶ Y` of `n`-fold `(A, T)`-factorizations
of `ω`, consisting of diagonal morphisms `s j : nextObj T X.obj j ⟶ Y.obj j` satisfying
`T.map (f.f 0 - g.f 0) = s (n - 1) ≫ Y.d (n - 1) + T.map (X.d 0 ≫ s 0)` (up to canonical
identifications) and `f.f j - g.f j = s (j - 1) ≫ Y.d (j - 1) + X.d j ≫ s j` for `0 < j`. -/
@[ext]
structure Homotopy {X Y : NFoldFactorization T ω n} (f g : X ⟶ Y) where
  /-- The `j`-th diagonal morphism `s^j : nextObj T X.obj j ⟶ Y.obj j`. -/
  s : ∀ j : Fin n, nextObj T X.obj j ⟶ Y.obj j
  /-- The homotopy identity at index `0` after applying `T`:
  `T(f^0 - g^0) = s^{n-1} ≫ d_Y^{n-1} + T(d_X^0 ≫ s^0)` up to `nextObj_last_fin`. -/
  commZero :
    T.map (f.f 0 - g.f 0) =
      eqToHom (nextObj_last_fin T X.obj).symm ≫
        s ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≫
        Y.d ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≫
        eqToHom (nextObj_last_fin T Y.obj) +
      T.map (X.d 0 ≫ s 0)
  /-- The homotopy identity at each positive index `0 < j < n`:
  `f^j - g^j = s^{j-1} ≫ d_Y^{j-1} + d_X^j ≫ s^j` up to `nextObj_pred_eq`. -/
  commSucc : ∀ (j : Fin n) (hj : 0 < j.val),
    f.f j - g.f j =
      eqToHom (nextObj_pred_eq (T := T) (X := X.obj) j hj).symm ≫
        s ⟨j.val - 1, by omega⟩ ≫ Y.d ⟨j.val - 1, by omega⟩ ≫
        eqToHom (nextObj_pred_eq (T := T) (X := Y.obj) j hj) +
      X.d j ≫ s j

variable {X Y Z W : NFoldFactorization T ω n}

/-- The `k`-th diagonal morphism `X.evalAt (k + 1) ⟶ Y.evalAt k` in the periodic `ℕ`-indexed
extension of a homotopy `h : Homotopy f g`, given by applying `T^(k / n)` to `h.s (k % n)`. -/
def Homotopy.at {f g : X ⟶ Y} (h : Homotopy f g) (k : ℕ) : X.evalAt (k + 1) ⟶ Y.evalAt k :=
  eqToHom (evalObj_succ_eq_functorPow_nextObj T X.obj k) ≫
    (functorPow T (k / n)).map (h.s ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) ≫
    eqToHom (evalObj_def T Y.obj k).symm

omit [T.Additive] in
theorem Homotopy.at_def {f g : X ⟶ Y} (h : Homotopy f g) (k : ℕ) :
    h.at k =
      eqToHom (evalObj_succ_eq_functorPow_nextObj T X.obj k) ≫
        (functorPow T (k / n)).map (h.s ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) ≫
        eqToHom (evalObj_def T Y.obj k).symm := rfl

omit [T.Additive] in
private lemma Homotopy.at_congr_aux {f g : X ⟶ Y} (h : Homotopy f g) (k q : ℕ) (j : Fin n)
    (hq : k / n = q) (hj : (⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) = j) :
    h.at k =
      eqToHom (evalAt_succ_eq_functorPow_nextObj X k q j hq hj) ≫
        (functorPow T q).map (h.s j) ≫
        eqToHom (evalAt_eq_functorPow Y k q j hq hj).symm := by
  subst hq; subst hj
  rfl

omit [T.Additive] in
/-- For `k < n`, `h.at k` agrees with `h.s ⟨k, hk⟩` up to the canonical object equalities. -/
theorem Homotopy.at_of_lt {f g : X ⟶ Y} (h : Homotopy f g) {k : ℕ} (hk : k < n) :
    h.at k =
      eqToHom (evalObj_succ_eq_nextObj T X.obj ⟨k, hk⟩) ≫
        h.s ⟨k, hk⟩ ≫ eqToHom (evalObj_of_lt T Y.obj hk).symm :=
  h.at_congr_aux k 0 ⟨k, hk⟩ (Nat.div_eq_of_lt hk) (Fin.ext (Nat.mod_eq_of_lt hk))

omit [T.Additive] in
/-- Shifting the index of `h.at` by `n` applies the endofunctor `T`. -/
theorem Homotopy.at_add_n {f g : X ⟶ Y} (h : Homotopy f g) (k : ℕ) :
    h.at (k + n) =
      eqToHom (evalAt_add_n_succ X k) ≫
        T.map (h.at k) ≫ eqToHom (evalObj_add_n T Y.obj k).symm := by
  rw [h.at_congr_aux (k + n) (k / n + 1) ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩
    (Nat.add_div_right k (Nat.pos_of_ne_zero (NeZero.ne n))) (Fin.ext (Nat.add_mod_right k n))]
  rw [Homotopy.at_def, T.map_comp, T.map_comp, eqToHom_map, eqToHom_map, functorPow_map_succ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

/-- The uniform `ℕ`-indexed homotopy identity: for every `k : ℕ`,
`f.at (k + 1) - g.at (k + 1) = h.at k ≫ Y.dAt k + X.dAt (k + 1) ≫ h.at (k + 1)`. -/
theorem Homotopy.at_comm {f g : X ⟶ Y} (h : Homotopy f g) (k : ℕ) :
    f.at (k + 1) - g.at (k + 1) = h.at k ≫ Y.dAt k + X.dAt (k + 1) ≫ h.at (k + 1) := by
  by_cases hlt : k % n + 1 < n
  · have hdiv : (k + 1) / n = k / n := nat_succ_div_of_mod_succ_lt hlt
    have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :
        Fin n) = ⟨k % n + 1, hlt⟩ :=
      Fin.ext (nat_succ_mod_of_mod_succ_lt hlt)
    let j : Fin n := ⟨k % n + 1, hlt⟩
    have hjpos : 0 < j.val := Nat.succ_pos _
    have hjm1 : (⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) =
        ⟨j.val - 1, by omega⟩ :=
      Fin.ext (Nat.add_sub_cancel _ 1).symm
    have hcomm := congrArg (fun u ↦ (functorPow T (k / n)).map u) (h.commSucc j hjpos)
    rw [Functor.map_sub, Functor.map_add, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at hcomm
    rw [hom_at_congr f (k + 1) (k / n) j hdiv hmod,
      hom_at_congr g (k + 1) (k / n) j hdiv hmod,
      ← Preadditive.comp_sub, ← Preadditive.sub_comp, hcomm,
      Preadditive.add_comp, Preadditive.comp_add,
      h.at_congr_aux k (k / n) ⟨j.val - 1, by omega⟩ rfl hjm1,
      dAt_congr Y k (k / n) ⟨j.val - 1, by omega⟩ rfl hjm1,
      dAt_congr X (k + 1) (k / n) j hdiv hmod,
      h.at_congr_aux (k + 1) (k / n) j hdiv hmod]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
  · have hmul := nat_succ_eq_mul_div_succ hlt
    have hdiv : (k + 1) / n = k / n + 1 := by
      rw [hmul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne n))]
    have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :
        Fin n) = 0 :=
      Fin.ext (by dsimp; rw [hmul, Nat.mul_mod_right])
    have hkmod : (⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ : Fin n) =
        ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ := by
      apply Fin.ext
      dsimp
      have := Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))
      omega
    have hcomm := congrArg (fun u ↦ (functorPow T (k / n)).map u) h.commZero
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map, functorPow_map_comm, functorPow_map_comm,
      Functor.map_sub, Functor.map_comp, T.map_sub, T.map_comp] at hcomm
    have hcomm' :
        (functorPow T (k / n + 1)).map (f.f 0) - (functorPow T (k / n + 1)).map (g.f 0) =
          eqToHom ((functorPow_obj_succ T (k / n) (X.obj 0)).trans
              (functorPow_obj_comm T (k / n) (X.obj 0)).symm) ≫
            eqToHom (congrArg (functorPow T (k / n)).obj (nextObj_last_fin T X.obj).symm) ≫
            (functorPow T (k / n)).map
              (h.s ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩) ≫
            (functorPow T (k / n)).map
              (Y.d ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩) ≫
            eqToHom (congrArg (functorPow T (k / n)).obj (nextObj_last_fin T Y.obj)) ≫
            eqToHom ((functorPow_obj_comm T (k / n) (Y.obj 0)).trans
              (functorPow_obj_succ T (k / n) (Y.obj 0)).symm) +
          (functorPow T (k / n + 1)).map (X.d 0) ≫ (functorPow T (k / n + 1)).map (h.s 0) := by
      have h1 := congrArg (fun u ↦
        eqToHom ((functorPow_obj_succ T (k / n) (X.obj 0)).trans
          (functorPow_obj_comm T (k / n) (X.obj 0)).symm) ≫ u ≫
        eqToHom ((functorPow_obj_comm T (k / n) (Y.obj 0)).trans
          (functorPow_obj_succ T (k / n) (Y.obj 0)).symm)) hcomm
      have hL :
          eqToHom ((functorPow_obj_succ T (k / n) (X.obj 0)).trans
            (functorPow_obj_comm T (k / n) (X.obj 0)).symm) ≫
          (eqToHom (functorPow_obj_comm T (k / n) (X.obj 0)) ≫
            (T.map ((functorPow T (k / n)).map (f.f 0)) -
              T.map ((functorPow T (k / n)).map (g.f 0))) ≫
            eqToHom (functorPow_obj_comm T (k / n) (Y.obj 0)).symm) ≫
          eqToHom ((functorPow_obj_comm T (k / n) (Y.obj 0)).trans
            (functorPow_obj_succ T (k / n) (Y.obj 0)).symm) =
          (functorPow T (k / n + 1)).map (f.f 0) - (functorPow T (k / n + 1)).map (g.f 0) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        change eqToHom rfl ≫ _ ≫ eqToHom rfl = _
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
        exact Category.comp_id _
      have hR2 :
          eqToHom ((functorPow_obj_succ T (k / n) (X.obj 0)).trans
            (functorPow_obj_comm T (k / n) (X.obj 0)).symm) ≫
          (eqToHom (functorPow_obj_comm T (k / n) (X.obj 0)) ≫
            (T.map ((functorPow T (k / n)).map (X.d 0)) ≫
              T.map ((functorPow T (k / n)).map (h.s 0))) ≫
            eqToHom (functorPow_obj_comm T (k / n) (Y.obj 0)).symm) ≫
          eqToHom ((functorPow_obj_comm T (k / n) (Y.obj 0)).trans
            (functorPow_obj_succ T (k / n) (Y.obj 0)).symm) =
          (functorPow T (k / n + 1)).map (X.d 0) ≫ (functorPow T (k / n + 1)).map (h.s 0) := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        change eqToHom rfl ≫ _ ≫ _ ≫ eqToHom rfl = _
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
        exact congrArg (_ ≫ ·) (Category.comp_id _)
      rw [hL, Preadditive.add_comp, Preadditive.comp_add, hR2] at h1
      simpa only [Category.assoc] using h1
    rw [hom_at_congr f (k + 1) (k / n + 1) 0 hdiv hmod,
      hom_at_congr g (k + 1) (k / n + 1) 0 hdiv hmod,
      ← Preadditive.comp_sub, ← Preadditive.sub_comp, hcomm',
      Preadditive.add_comp, Preadditive.comp_add,
      h.at_congr_aux k (k / n)
        ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ rfl hkmod,
      dAt_congr Y k (k / n)
        ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ rfl hkmod,
      dAt_congr X (k + 1) (k / n + 1) 0 hdiv hmod,
      h.at_congr_aux (k + 1) (k / n + 1) 0 hdiv hmod]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]

/-- Construct a diagonal homotopy `Homotopy f g` from a periodic `ℕ`-indexed family of morphisms
`sAt : ∀ k : ℕ, X.evalAt (k + 1) ⟶ Y.evalAt k` satisfying `T`-periodicity and the uniform
homotopy identity `f.at (k + 1) - g.at (k + 1) = sAt k ≫ Y.dAt k + X.dAt (k + 1) ≫ sAt (k + 1)`
for all `k : ℕ`. -/
def Homotopy.ofAt {f g : X ⟶ Y} (sAt : ∀ k : ℕ, X.evalAt (k + 1) ⟶ Y.evalAt k)
    (hper : ∀ k : ℕ,
      sAt (k + n) =
        eqToHom (evalAt_add_n_succ X k) ≫ T.map (sAt k) ≫ eqToHom (evalObj_add_n T Y.obj k).symm)
    (hcomm : ∀ k : ℕ,
      f.at (k + 1) - g.at (k + 1) = sAt k ≫ Y.dAt k + X.dAt (k + 1) ≫ sAt (k + 1)) :
    Homotopy f g where
  s j :=
    eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
      sAt j.val ≫ eqToHom (evalObj_of_lt T Y.obj j.isLt)
  commZero := by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hnm1 : n - 1 + 1 = 0 + n := by omega
    have hXeq : X.evalAt (n - 1 + 1) = T.obj (X.obj 0) := by
      change evalObj T X.obj (n - 1 + 1) = T.obj (X.obj 0)
      rw [hnm1, evalObj_add_n, evalObj_zero]
    have hYeq : Y.evalAt (n - 1 + 1) = T.obj (Y.obj 0) := by
      change evalObj T Y.obj (n - 1 + 1) = T.obj (Y.obj 0)
      rw [hnm1, evalObj_add_n, evalObj_zero]
    have h1 := congrArg (fun u ↦ eqToHom hXeq.symm ≫ u ≫ eqToHom hYeq) (hcomm (n - 1))
    have hLHS : eqToHom hXeq.symm ≫ (f.at (n - 1 + 1) - g.at (n - 1 + 1)) ≫ eqToHom hYeq =
        T.map (f.f 0 - g.f 0) := by
      have hat_eq : ∀ (φ : X ⟶ Y),
          φ.at (n - 1 + 1) = eqToHom hXeq ≫ T.map (φ.f 0) ≫ eqToHom hYeq.symm := fun φ ↦ by
        have hcongr : ∀ {a b : ℕ} (hab : a = b),
            φ.at a = eqToHom (by rw [hab]) ≫ φ.at b ≫ eqToHom (by rw [hab]) := by
          rintro a b rfl; simp
        rw [hcongr hnm1, Hom.at_add_n, Hom.at_of_lt φ hn, T.map_comp, T.map_comp,
          eqToHom_map, eqToHom_map]
        have h0 : (⟨0, hn⟩ : Fin n) = (0 : Fin n) := Fin.ext rfl
        rw [map_congr_fin φ.f h0, T.map_comp, T.map_comp, eqToHom_map, eqToHom_map]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rw [hat_eq f, hat_eq g, T.map_sub, Preadditive.sub_comp, Preadditive.comp_sub]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id]
    have hRHS1 : eqToHom hXeq.symm ≫ (sAt (n - 1) ≫ Y.dAt (n - 1)) ≫ eqToHom hYeq =
        eqToHom (nextObj_last_fin T X.obj).symm ≫
          (eqToHom (evalObj_succ_eq_nextObj T X.obj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).symm ≫
            sAt (n - 1) ≫ eqToHom (evalObj_of_lt T Y.obj (Nat.sub_lt hn Nat.one_pos))) ≫
          Y.d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≫
          eqToHom (nextObj_last_fin T Y.obj) := by
      change eqToHom hXeq.symm ≫ (sAt (n - 1) ≫ evalD T Y.obj Y.d (n - 1)) ≫ eqToHom hYeq = _
      rw [evalD_of_lt T Y.obj Y.d (Nat.sub_lt hn Nat.one_pos)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hRHS2 : eqToHom hXeq.symm ≫ (X.dAt (n - 1 + 1) ≫ sAt (n - 1 + 1)) ≫ eqToHom hYeq =
        T.map (X.d 0 ≫
          eqToHom (evalObj_succ_eq_nextObj T X.obj 0).symm ≫
            sAt (0 : Fin n).val ≫ eqToHom (evalObj_of_lt T Y.obj (0 : Fin n).isLt)) := by
      rw [dAt_congr_idx X hnm1, sAt_congr_idx sAt hnm1]
      change eqToHom hXeq.symm ≫
        ((eqToHom _ ≫ evalD T X.obj X.d (0 + n) ≫ eqToHom _) ≫
          eqToHom _ ≫ sAt (0 + n) ≫ eqToHom _) ≫ eqToHom hYeq = _
      rw [evalD_add_n T X.obj X.d 0, evalD_of_lt T X.obj X.d hn, hper 0]
      have h0 : (⟨0, hn⟩ : Fin n) = (0 : Fin n) := Fin.ext rfl
      have hd0 : X.d ⟨0, hn⟩ = eqToHom (congrArg X.obj h0) ≫ X.d 0 ≫
          eqToHom (congrArg (nextObj T X.obj) h0).symm :=
        map_congr_fin (X := X.obj) (Y := nextObj T X.obj) X.d h0
      rw [hd0]
      simp only [T.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, eqToHom_trans]
      have hval0 : (0 : Fin n).val = 0 := rfl
      have hs0 : sAt (0 : Fin n).val = eqToHom (by rw [hval0]) ≫ sAt 0 ≫ eqToHom (by rw [hval0]) :=
        sAt_congr_idx sAt hval0
      rw [hs0]
      simp only [T.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hLHS, Preadditive.add_comp, Preadditive.comp_add, hRHS1, hRHS2] at h1
    exact h1
  commSucc j hj := by
    have hjm1lt : j.val - 1 < n := by omega
    have hj1 : j.val - 1 + 1 = j.val := by omega
    have hXeq : X.evalAt (j.val - 1 + 1) = X.obj j := by
      change evalObj T X.obj (j.val - 1 + 1) = X.obj j
      rw [hj1, evalObj_of_lt T X.obj j.isLt]
    have hYeq : Y.evalAt (j.val - 1 + 1) = Y.obj j := by
      change evalObj T Y.obj (j.val - 1 + 1) = Y.obj j
      rw [hj1, evalObj_of_lt T Y.obj j.isLt]
    have h1 := congrArg (fun u ↦ eqToHom hXeq.symm ≫ u ≫ eqToHom hYeq) (hcomm (j.val - 1))
    have hLHS : eqToHom hXeq.symm ≫ (f.at (j.val - 1 + 1) - g.at (j.val - 1 + 1)) ≫ eqToHom hYeq =
        f.f j - g.f j := by
      have hat_eq : ∀ (φ : X ⟶ Y),
          φ.at (j.val - 1 + 1) = eqToHom hXeq ≫ φ.f j ≫ eqToHom hYeq.symm := fun φ ↦ by
        have hcongr : ∀ {a b : ℕ} (hab : a = b),
            φ.at a = eqToHom (by rw [hab]) ≫ φ.at b ≫ eqToHom (by rw [hab]) := by
          rintro a b rfl; simp
        rw [hcongr hj1, Hom.at_of_lt φ j.isLt]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rw [hat_eq f, hat_eq g, Preadditive.sub_comp, Preadditive.comp_sub]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id]
    have hRHS1 : eqToHom hXeq.symm ≫ (sAt (j.val - 1) ≫ Y.dAt (j.val - 1)) ≫ eqToHom hYeq =
        eqToHom (nextObj_pred_eq (T := T) (X := X.obj) j hj).symm ≫
          (eqToHom (evalObj_succ_eq_nextObj T X.obj ⟨j.val - 1, hjm1lt⟩).symm ≫
            sAt (j.val - 1) ≫ eqToHom (evalObj_of_lt T Y.obj hjm1lt)) ≫
          Y.d ⟨j.val - 1, hjm1lt⟩ ≫
          eqToHom (nextObj_pred_eq (T := T) (X := Y.obj) j hj) := by
      change eqToHom hXeq.symm ≫
        (sAt (j.val - 1) ≫ evalD T Y.obj Y.d (j.val - 1)) ≫ eqToHom hYeq = _
      rw [evalD_of_lt T Y.obj Y.d hjm1lt]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hRHS2 : eqToHom hXeq.symm ≫ (X.dAt (j.val - 1 + 1) ≫ sAt (j.val - 1 + 1)) ≫ eqToHom hYeq =
        X.d j ≫ eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
          sAt j.val ≫ eqToHom (evalObj_of_lt T Y.obj j.isLt) := by
      rw [dAt_congr_idx X hj1, sAt_congr_idx sAt hj1]
      change eqToHom hXeq.symm ≫
        ((eqToHom _ ≫ evalD T X.obj X.d j.val ≫ eqToHom _) ≫
          eqToHom _ ≫ sAt j.val ≫ eqToHom _) ≫ eqToHom hYeq = _
      rw [evalD_of_lt T X.obj X.d j.isLt]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
    rw [hLHS, Preadditive.add_comp, Preadditive.comp_add, hRHS1, hRHS2] at h1
    exact h1

@[simp]
theorem Homotopy.ofAt_s {f g : X ⟶ Y} (sAt : ∀ k : ℕ, X.evalAt (k + 1) ⟶ Y.evalAt k)
    (hper : ∀ k : ℕ,
      sAt (k + n) =
        eqToHom (evalAt_add_n_succ X k) ≫ T.map (sAt k) ≫ eqToHom (evalObj_add_n T Y.obj k).symm)
    (hcomm : ∀ k : ℕ,
      f.at (k + 1) - g.at (k + 1) = sAt k ≫ Y.dAt k + X.dAt (k + 1) ≫ sAt (k + 1))
    (j : Fin n) :
    (Homotopy.ofAt sAt hper hcomm).s j =
      eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
        sAt j.val ≫ eqToHom (evalObj_of_lt T Y.obj j.isLt) := rfl

@[simp]
theorem Homotopy.ofAt_at {f g : X ⟶ Y} (sAt : ∀ k : ℕ, X.evalAt (k + 1) ⟶ Y.evalAt k)
    (hper : ∀ k : ℕ,
      sAt (k + n) =
        eqToHom (evalAt_add_n_succ X k) ≫ T.map (sAt k) ≫ eqToHom (evalObj_add_n T Y.obj k).symm)
    (hcomm : ∀ k : ℕ,
      f.at (k + 1) - g.at (k + 1) = sAt k ≫ Y.dAt k + X.dAt (k + 1) ≫ sAt (k + 1))
    (k : ℕ) :
    (Homotopy.ofAt sAt hper hcomm).at k = sAt k := by
  have hk : k % n + (k / n) * n = k := by
    rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod k n
  have hcast : ∀ {a b : ℕ}, a = b →
      (Homotopy.ofAt sAt hper hcomm).at b = sAt b →
      (Homotopy.ofAt sAt hper hcomm).at a = sAt a := by
    rintro a b rfl; exact id
  have haux : ∀ (q r : ℕ) (hr : r < n),
      (Homotopy.ofAt sAt hper hcomm).at (r + q * n) = sAt (r + q * n) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      refine hcast (b := r) (by simp) ?_
      rw [Homotopy.at_of_lt _ hr, Homotopy.ofAt_s]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id]
    | succ q ih =>
      intro r hr
      refine hcast (b := r + q * n + n) (by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]) ?_
      rw [Homotopy.at_add_n, hper (r + q * n), ih r hr]
  exact hcast hk.symm (haux (k / n) (k % n) (Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))))

/-! ### Algebraic operations on homotopies -/

/-- The zero homotopy from `f` to `f`. -/
def Homotopy.refl (f : X ⟶ Y) : Homotopy f f where
  s _ := 0
  commZero := by simp
  commSucc _ _ := by simp

@[simp] theorem Homotopy.refl_s (f : X ⟶ Y) (j : Fin n) : (Homotopy.refl f).s j = 0 := rfl

@[simp] theorem Homotopy.refl_at (f : X ⟶ Y) (k : ℕ) : (Homotopy.refl f).at k = 0 := by
  simp [Homotopy.at_def]

/-- Reversing a homotopy `Homotopy f g` to `Homotopy g f` by negating the diagonal morphisms. -/
def Homotopy.symm {f g : X ⟶ Y} (h : Homotopy f g) : Homotopy g f where
  s j := -h.s j
  commZero := by
    rw [← neg_sub (f.f 0) (g.f 0), T.map_neg, h.commZero]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, T.map_neg, neg_add_rev]
    abel
  commSucc j hj := by
    rw [← neg_sub (f.f j) (g.f j), h.commSucc j hj]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_add_rev]
    abel

@[simp] theorem Homotopy.symm_s {f g : X ⟶ Y} (h : Homotopy f g) (j : Fin n) :
    h.symm.s j = -h.s j := rfl

@[simp] theorem Homotopy.symm_at {f g : X ⟶ Y} (h : Homotopy f g) (k : ℕ) :
    h.symm.at k = -h.at k := by
  simp [Homotopy.at_def]

/-- Concatenating homotopies `Homotopy f₁ f₂` and `Homotopy f₂ f₃` into `Homotopy f₁ f₃`. -/
def Homotopy.trans {f₁ f₂ f₃ : X ⟶ Y} (h₁ : Homotopy f₁ f₂) (h₂ : Homotopy f₂ f₃) :
    Homotopy f₁ f₃ where
  s j := h₁.s j + h₂.s j
  commZero := by
    rw [← sub_add_sub_cancel (f₁.f 0) (f₂.f 0) (f₃.f 0), T.map_add, h₁.commZero, h₂.commZero]
    simp only [Preadditive.add_comp, Preadditive.comp_add, T.map_add]
    abel
  commSucc j hj := by
    rw [← sub_add_sub_cancel (f₁.f j) (f₂.f j) (f₃.f j), h₁.commSucc j hj, h₂.commSucc j hj]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
    abel

@[simp] theorem Homotopy.trans_s {f₁ f₂ f₃ : X ⟶ Y} (h₁ : Homotopy f₁ f₂) (h₂ : Homotopy f₂ f₃)
    (j : Fin n) : (h₁.trans h₂).s j = h₁.s j + h₂.s j := rfl

@[simp] theorem Homotopy.trans_at {f₁ f₂ f₃ : X ⟶ Y} (h₁ : Homotopy f₁ f₂) (h₂ : Homotopy f₂ f₃)
    (k : ℕ) : (h₁.trans h₂).at k = h₁.at k + h₂.at k := by
  simp [Homotopy.at_def]

/-- Sum of two homotopies `Homotopy f₁ g₁` and `Homotopy f₂ g₂`. -/
def Homotopy.add {f₁ g₁ f₂ g₂ : X ⟶ Y} (h₁ : Homotopy f₁ g₁) (h₂ : Homotopy f₂ g₂) :
    Homotopy (f₁ + f₂) (g₁ + g₂) where
  s j := h₁.s j + h₂.s j
  commZero := by
    rw [add_f, add_f, add_sub_add_comm, T.map_add, h₁.commZero, h₂.commZero]
    simp only [Preadditive.add_comp, Preadditive.comp_add, T.map_add]
    abel
  commSucc j hj := by
    rw [add_f, add_f, add_sub_add_comm, h₁.commSucc j hj, h₂.commSucc j hj]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
    abel

@[simp] theorem Homotopy.add_s {f₁ g₁ f₂ g₂ : X ⟶ Y} (h₁ : Homotopy f₁ g₁) (h₂ : Homotopy f₂ g₂)
    (j : Fin n) : (h₁.add h₂).s j = h₁.s j + h₂.s j := rfl

@[simp] theorem Homotopy.add_at {f₁ g₁ f₂ g₂ : X ⟶ Y} (h₁ : Homotopy f₁ g₁) (h₂ : Homotopy f₂ g₂)
    (k : ℕ) : (h₁.add h₂).at k = h₁.at k + h₂.at k := by
  simp [Homotopy.at_def]

/-- Negation of a homotopy `Homotopy f g` giving `Homotopy (-f) (-g)`. -/
def Homotopy.neg {f g : X ⟶ Y} (h : Homotopy f g) : Homotopy (-f) (-g) where
  s j := -h.s j
  commZero := by
    rw [neg_f, neg_f, show -f.f 0 - -g.f 0 = -(f.f 0 - g.f 0) by abel, T.map_neg, h.commZero]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, T.map_neg, neg_add_rev]
    abel
  commSucc j hj := by
    rw [neg_f, neg_f, show -f.f j - -g.f j = -(f.f j - g.f j) by abel, h.commSucc j hj]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_add_rev]
    abel

@[simp] theorem Homotopy.neg_s {f g : X ⟶ Y} (h : Homotopy f g) (j : Fin n) :
    h.neg.s j = -h.s j := rfl

@[simp] theorem Homotopy.neg_at {f g : X ⟶ Y} (h : Homotopy f g) (k : ℕ) :
    h.neg.at k = -h.at k := by
  simp [Homotopy.at_def]

/-- Difference of two homotopies `Homotopy f₁ g₁` and `Homotopy f₂ g₂`. -/
def Homotopy.sub {f₁ g₁ f₂ g₂ : X ⟶ Y} (h₁ : Homotopy f₁ g₁) (h₂ : Homotopy f₂ g₂) :
    Homotopy (f₁ - f₂) (g₁ - g₂) where
  s j := h₁.s j - h₂.s j
  commZero := by
    rw [sub_f, sub_f, sub_sub_sub_comm, T.map_sub, h₁.commZero, h₂.commZero]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, T.map_sub]
    abel
  commSucc j hj := by
    rw [sub_f, sub_f, sub_sub_sub_comm, h₁.commSucc j hj, h₂.commSucc j hj]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub]
    abel

@[simp] theorem Homotopy.sub_s {f₁ g₁ f₂ g₂ : X ⟶ Y} (h₁ : Homotopy f₁ g₁) (h₂ : Homotopy f₂ g₂)
    (j : Fin n) : (h₁.sub h₂).s j = h₁.s j - h₂.s j := rfl

@[simp] theorem Homotopy.sub_at {f₁ g₁ f₂ g₂ : X ⟶ Y} (h₁ : Homotopy f₁ g₁) (h₂ : Homotopy f₂ g₂)
    (k : ℕ) : (h₁.sub h₂).at k = h₁.at k - h₂.at k := by
  simp [Homotopy.at_def]

/-- Convert a null-homotopy `Homotopy (f - g) 0` into `Homotopy f g`. -/
def Homotopy.ofSub {f g : X ⟶ Y} (h : Homotopy (f - g) 0) : Homotopy f g where
  s := h.s
  commZero := by simpa only [sub_f, zero_f, sub_zero] using h.commZero
  commSucc j hj := by simpa only [sub_f, zero_f, sub_zero] using h.commSucc j hj

@[simp] theorem Homotopy.ofSub_s {f g : X ⟶ Y} (h : Homotopy (f - g) 0) (j : Fin n) :
    h.ofSub.s j = h.s j := rfl

@[simp] theorem Homotopy.ofSub_at {f g : X ⟶ Y} (h : Homotopy (f - g) 0) (k : ℕ) :
    h.ofSub.at k = h.at k := rfl

/-- Convert a homotopy `Homotopy f g` into a null-homotopy `Homotopy (f - g) 0`. -/
def Homotopy.toNullHomotopy {f g : X ⟶ Y} (h : Homotopy f g) : Homotopy (f - g) 0 where
  s := h.s
  commZero := by simpa only [sub_f, zero_f, sub_zero] using h.commZero
  commSucc j hj := by simpa only [sub_f, zero_f, sub_zero] using h.commSucc j hj

@[simp] theorem Homotopy.toNullHomotopy_s {f g : X ⟶ Y} (h : Homotopy f g) (j : Fin n) :
    h.toNullHomotopy.s j = h.s j := rfl

@[simp] theorem Homotopy.toNullHomotopy_at {f g : X ⟶ Y} (h : Homotopy f g) (k : ℕ) :
    h.toNullHomotopy.at k = h.at k := rfl

/-- Precomposition of a homotopy `h : Homotopy f g` with a morphism `e : W ⟶ X` on the left,
yielding `Homotopy (e ≫ f) (e ≫ g)`. -/
def Homotopy.compLeft {f g : X ⟶ Y} (h : Homotopy f g) (e : W ⟶ X) :
    Homotopy (e ≫ f) (e ≫ g) where
  s j := nextMap T e.f j ≫ h.s j
  commZero := by
    rw [comp_f, comp_f, ← Preadditive.comp_sub, T.map_comp, h.commZero, Preadditive.comp_add]
    congr 1
    · rw [nextMap_last_fin T e.f]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [← T.map_comp, ← Category.assoc, ← e.comm 0, Category.assoc]
  commSucc j hj := by
    rw [comp_f, comp_f, ← Preadditive.comp_sub, h.commSucc j hj, Preadditive.comp_add]
    congr 1
    · rw [nextMap_pred_eq e.f j hj]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [← Category.assoc, ← e.comm j, Category.assoc]

omit [T.Additive] in
@[simp] theorem Homotopy.compLeft_s {f g : X ⟶ Y} (h : Homotopy f g) (e : W ⟶ X) (j : Fin n) :
    (h.compLeft e).s j = nextMap T e.f j ≫ h.s j := rfl

omit [T.Additive] in
@[simp] theorem Homotopy.compLeft_at {f g : X ⟶ Y} (h : Homotopy f g) (e : W ⟶ X) (k : ℕ) :
    (h.compLeft e).at k = e.at (k + 1) ≫ h.at k := by
  have he : e.at (k + 1) =
      eqToHom (evalObj_succ_eq_functorPow_nextObj T W.obj k) ≫
        (functorPow T (k / n)).map
          (nextMap T e.f ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩) ≫
        eqToHom (evalObj_succ_eq_functorPow_nextObj T X.obj k).symm := by
    by_cases hlt : k % n + 1 < n
    · have hdiv := nat_succ_div_of_mod_succ_lt hlt
      have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :
          Fin n) = ⟨k % n + 1, hlt⟩ := Fin.ext (nat_succ_mod_of_mod_succ_lt hlt)
      rw [hom_at_congr e (k + 1) (k / n) ⟨k % n + 1, hlt⟩ hdiv hmod, nextMap_of_lt T e.f hlt]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    · have hmul := nat_succ_eq_mul_div_succ hlt
      have hdiv : (k + 1) / n = k / n + 1 := by
        rw [hmul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne n))]
      have hmod : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (Nat.pos_of_ne_zero (NeZero.ne n))⟩ :
          Fin n) = 0 := Fin.ext (by dsimp; rw [hmul, Nat.mul_mod_right])
      rw [hom_at_congr e (k + 1) (k / n + 1) 0 hdiv hmod, nextMap_of_not_lt T e.f hlt]
      simp only [Functor.map_comp, functorPow_map_comm, eqToHom_map, functorPow_map_succ,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      rfl
  rw [Homotopy.at_def, Homotopy.compLeft_s, Functor.map_comp, he, Homotopy.at_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Postcomposition of a homotopy `h : Homotopy f g` with a morphism `k : Y ⟶ Z` on the right,
yielding `Homotopy (f ≫ k) (g ≫ k)`. -/
def Homotopy.compRight {f g : X ⟶ Y} (h : Homotopy f g) (k : Y ⟶ Z) :
    Homotopy (f ≫ k) (g ≫ k) where
  s j := h.s j ≫ k.f j
  commZero := by
    rw [comp_f, comp_f, ← Preadditive.sub_comp, T.map_comp, h.commZero, Preadditive.add_comp]
    congr 1
    · have hk : Y.d ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≫
          eqToHom (nextObj_last_fin T Y.obj) ≫ T.map (k.f 0) =
          k.f ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≫
          Z.d ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≫
          eqToHom (nextObj_last_fin T Z.obj) := by
        have h1 := congrArg (fun u ↦ u ≫ eqToHom (nextObj_last_fin T Z.obj))
          (k.comm ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩)
        rw [nextMap_last_fin T k.f] at h1
        simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h1
      simp only [Category.assoc, hk]
    · rw [← T.map_comp, Category.assoc]
  commSucc j hj := by
    rw [comp_f, comp_f, ← Preadditive.sub_comp, h.commSucc j hj, Preadditive.add_comp]
    congr 1
    · have hk : Y.d ⟨j.val - 1, by omega⟩ ≫
          eqToHom (nextObj_pred_eq (T := T) (X := Y.obj) j hj) ≫ k.f j =
          k.f ⟨j.val - 1, by omega⟩ ≫ Z.d ⟨j.val - 1, by omega⟩ ≫
          eqToHom (nextObj_pred_eq (T := T) (X := Z.obj) j hj) := by
        have h1 := congrArg (fun u ↦ u ≫ eqToHom (nextObj_pred_eq (T := T) (X := Z.obj) j hj))
          (k.comm ⟨j.val - 1, by omega⟩)
        rw [nextMap_pred_eq k.f j hj] at h1
        simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h1
      simp only [Category.assoc, hk]
    · rw [Category.assoc]

omit [T.Additive] in
@[simp] theorem Homotopy.compRight_s {f g : X ⟶ Y} (h : Homotopy f g) (k : Y ⟶ Z) (j : Fin n) :
    (h.compRight k).s j = h.s j ≫ k.f j := rfl

omit [T.Additive] in
@[simp] theorem Homotopy.compRight_at {f g : X ⟶ Y} (h : Homotopy f g) (m : Y ⟶ Z) (k : ℕ) :
    (h.compRight m).at k = h.at k ≫ m.at k := by
  rw [Homotopy.at_def, Homotopy.compRight_s, Functor.map_comp, Homotopy.at_def,
    hom_at_congr m k (k / n) ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ rfl rfl]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Horizontal composition of homotopies `h₁ : Homotopy f₁ f₂` and `h₂ : Homotopy g₁ g₂`,
yielding `Homotopy (f₁ ≫ g₁) (f₂ ≫ g₂)`. -/
def Homotopy.comp {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} (h₁ : Homotopy f₁ f₂) (h₂ : Homotopy g₁ g₂) :
    Homotopy (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  (h₁.compRight g₁).trans (h₂.compLeft f₂)

@[simp] theorem Homotopy.comp_s {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} (h₁ : Homotopy f₁ f₂)
    (h₂ : Homotopy g₁ g₂) (j : Fin n) :
    (h₁.comp h₂).s j = h₁.s j ≫ g₁.f j + nextMap T f₂.f j ≫ h₂.s j := rfl

@[simp] theorem Homotopy.comp_at {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} (h₁ : Homotopy f₁ f₂)
    (h₂ : Homotopy g₁ g₂) (k : ℕ) :
    (h₁.comp h₂).at k = h₁.at k ≫ g₁.at k + f₂.at (k + 1) ≫ h₂.at k := by
  simp [Homotopy.comp]

/-! ### The homotopy relation -/

/-- Two parallel morphisms `f, g : X ⟶ Y` of `n`-fold `(A, T)`-factorizations are *homotopic*
if there exists a diagonal homotopy `Homotopy f g` between them. -/
def IsHomotopic (f g : X ⟶ Y) : Prop :=
  Nonempty (Homotopy f g)

omit [T.Additive] in
theorem isHomotopic_def {f g : X ⟶ Y} : IsHomotopic f g ↔ Nonempty (Homotopy f g) := Iff.rfl

/-- Every morphism is homotopic to itself. -/
theorem isHomotopic_refl (f : X ⟶ Y) : IsHomotopic f f :=
  ⟨Homotopy.refl f⟩

/-- The homotopy relation is symmetric. -/
theorem isHomotopic_symm {f g : X ⟶ Y} (h : IsHomotopic f g) : IsHomotopic g f :=
  h.map Homotopy.symm

/-- The homotopy relation is transitive. -/
theorem isHomotopic_trans {f₁ f₂ f₃ : X ⟶ Y}
    (h₁ : IsHomotopic f₁ f₂) (h₂ : IsHomotopic f₂ f₃) : IsHomotopic f₁ f₃ :=
  ⟨h₁.some.trans h₂.some⟩

/-- The homotopy relation is compatible with addition of morphisms. -/
theorem isHomotopic_add {f₁ g₁ f₂ g₂ : X ⟶ Y}
    (h₁ : IsHomotopic f₁ g₁) (h₂ : IsHomotopic f₂ g₂) : IsHomotopic (f₁ + f₂) (g₁ + g₂) :=
  ⟨h₁.some.add h₂.some⟩

/-- The homotopy relation is compatible with negation of morphisms. -/
theorem isHomotopic_neg {f g : X ⟶ Y} (h : IsHomotopic f g) : IsHomotopic (-f) (-g) :=
  h.map Homotopy.neg

/-- The homotopy relation is compatible with subtraction of morphisms. -/
theorem isHomotopic_sub {f₁ g₁ f₂ g₂ : X ⟶ Y}
    (h₁ : IsHomotopic f₁ g₁) (h₂ : IsHomotopic f₂ g₂) : IsHomotopic (f₁ - f₂) (g₁ - g₂) :=
  ⟨h₁.some.sub h₂.some⟩

omit [T.Additive] in
/-- The homotopy relation is preserved by precomposition on the left. -/
theorem isHomotopic_comp_left (e : W ⟶ X) {f g : X ⟶ Y}
    (h : IsHomotopic f g) : IsHomotopic (e ≫ f) (e ≫ g) :=
  h.map fun s ↦ s.compLeft e

omit [T.Additive] in
/-- The homotopy relation is preserved by postcomposition on the right. -/
theorem isHomotopic_comp_right {f g : X ⟶ Y}
    (h : IsHomotopic f g) (k : Y ⟶ Z) : IsHomotopic (f ≫ k) (g ≫ k) :=
  h.map fun s ↦ s.compRight k

/-- The homotopy relation is compatible with composition of morphisms. -/
theorem isHomotopic_comp {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z}
    (h₁ : IsHomotopic f₁ f₂) (h₂ : IsHomotopic g₁ g₂) : IsHomotopic (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  ⟨h₁.some.comp h₂.some⟩

/-- Two morphisms `f, g : X ⟶ Y` are homotopic if and only if `f - g` is null-homotopic. -/
theorem isHomotopic_iff_sub_zero {f g : X ⟶ Y} :
    IsHomotopic f g ↔ IsHomotopic (f - g) 0 :=
  ⟨fun h ↦ h.map Homotopy.toNullHomotopy, fun h ↦ h.map Homotopy.ofSub⟩

end Homotopy

/-! ### The null-homotopic ideal and homotopy category -/

section HomotopyCategory

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (T : A ⥤ A) [T.Additive] (ω : 𝟭 A ⟶ T) (n : ℕ) [NeZero n]

/-- The two-sided morphism ideal of null-homotopic morphisms in `NFoldFactorization T ω n`. -/
def nullHomotopicIdeal : TauCeti.MorphismIdeal (NFoldFactorization T ω n) where
  hom X Y :=
    { carrier := {f : X ⟶ Y | IsHomotopic f 0}
      zero_mem' := isHomotopic_refl (0 : X ⟶ Y)
      add_mem' := fun {f g} hf hg ↦ by
        change IsHomotopic (f + g) 0
        simpa only [add_zero] using isHomotopic_add hf hg
      neg_mem' := fun {f} hf ↦ by
        change IsHomotopic (-f) 0
        simpa only [neg_zero] using isHomotopic_neg hf }
  comp_mem_left := fun {X Y Z} f {g} hg ↦ by
    change IsHomotopic (f ≫ g) 0
    simpa only [Limits.comp_zero] using isHomotopic_comp_left f hg
  comp_mem_right := fun {X Y Z} {f} g hf ↦ by
    change IsHomotopic (f ≫ g) 0
    simpa only [Limits.zero_comp] using isHomotopic_comp_right hf g

@[simp]
theorem mem_nullHomotopicIdeal_iff {X Y : NFoldFactorization T ω n} {f : X ⟶ Y} :
    f ∈ (nullHomotopicIdeal T ω n).hom X Y ↔ IsHomotopic f 0 := Iff.rfl

/-- Congruence modulo `nullHomotopicIdeal T ω n` coincides with the homotopy relation
`IsHomotopic`. -/
theorem nullHomotopicIdeal_rel_iff {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y} :
    (nullHomotopicIdeal T ω n).rel f g ↔ IsHomotopic f g := by
  rw [TauCeti.MorphismIdeal.rel_iff, mem_nullHomotopicIdeal_iff, ← isHomotopic_iff_sub_zero]

/-- The homotopy category `HFact_n(A, T, ω)` of `n`-fold `(A, T)`-factorizations of `ω`, defined
as the quotient of `NFoldFactorization T ω n` by the two-sided ideal of null-homotopic morphisms. -/
abbrev NFoldHomotopyCategory : Type (max u v) :=
  (nullHomotopicIdeal T ω n).Quotient

/-- The canonical additive quotient functor `NFoldFactorization T ω n ⥤ NFoldHomotopyCategory T ω n`
sending each morphism to its homotopy class. -/
abbrev homotopyQuotientFunctor :
    NFoldFactorization T ω n ⥤ NFoldHomotopyCategory T ω n :=
  (nullHomotopicIdeal T ω n).quotientFunctor

/-- Two parallel morphisms have the same image in `NFoldHomotopyCategory T ω n` if and only if
they are homotopic. -/
theorem homotopyQuotientFunctor_map_eq_iff {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y} :
    (homotopyQuotientFunctor T ω n).map f = (homotopyQuotientFunctor T ω n).map g ↔
      IsHomotopic f g := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_iff, mem_nullHomotopicIdeal_iff,
    ← isHomotopic_iff_sub_zero]

/-- A morphism vanishes in `NFoldHomotopyCategory T ω n` if and only if it is null-homotopic. -/
theorem homotopyQuotientFunctor_map_eq_zero_iff {X Y : NFoldFactorization T ω n} {f : X ⟶ Y} :
    (homotopyQuotientFunctor T ω n).map f = 0 ↔ IsHomotopic f 0 := by
  rw [TauCeti.MorphismIdeal.quotientFunctor_map_eq_zero_iff, mem_nullHomotopicIdeal_iff]

/-- An `n`-fold factorization is zero in `NFoldHomotopyCategory T ω n` if and only if its
identity morphism is null-homotopic (contractible). -/
theorem isZero_homotopyQuotientFunctor_obj_iff (X : NFoldFactorization T ω n) :
    Limits.IsZero ((homotopyQuotientFunctor T ω n).obj X) ↔ IsHomotopic (𝟙 X) 0 := by
  rw [TauCeti.MorphismIdeal.isZero_quotientFunctor_obj_iff, mem_nullHomotopicIdeal_iff]

/-- A morphism becomes an isomorphism in `NFoldHomotopyCategory T ω n` if and only if it is a
homotopy equivalence (admits a two-sided inverse up to homotopy). -/
theorem isIso_homotopyQuotientFunctor_map_iff {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    IsIso ((homotopyQuotientFunctor T ω n).map f) ↔
      ∃ g : Y ⟶ X, IsHomotopic (f ≫ g) (𝟙 X) ∧ IsHomotopic (g ≫ f) (𝟙 Y) := by
  rw [TauCeti.MorphismIdeal.isIso_quotientFunctor_map_iff]
  simp only [mem_nullHomotopicIdeal_iff, ← isHomotopic_iff_sub_zero]

end HomotopyCategory

end NFoldFactorization

end Papers.arxiv_2511_21379
