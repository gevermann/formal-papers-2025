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

public import Papers.arxiv_2511_21379.Homotopy
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Functor

/-!
# Suspension Functor for `n`-Fold Matrix Factorizations

This module formalizes the suspension endofunctor $\Sigma$ on the category
$\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ and on the homotopy category
$\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$ for even $n \ge 2$, together with its cyclic object
and differential formulas, additivity, and compatibility with diagonal homotopies.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionMap`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instAdditiveSuspensionFunctor`: the suspension
  endofunctor $\Sigma$ on $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ for even $n$ and its cyclic
  formulas (`suspensionObj_evalAt_eq`, `suspensionObj_dAt`, `suspensionObj_compDAt`,
  `suspensionMap_at`).
- `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy.suspension`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isHomotopic_suspensionFunctor_map`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.nullHomotopicIdeal_le_comap_suspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopySuspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instAdditiveHomotopySuspensionFunctor`:
  homotopy preservation and the induced additive suspension endofunctor on
  $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$.

## Source correspondence

Formalizes Section 3 (Definition 3.1 and Remark 3.2) of Yixia Zhang and Panyue Zhou,
*Triangulated categories arising from $n$-fold matrix factorizations* (`arXiv:2511.21379v1`,
`ZZ1126.tex`, lines 403--454):

- Definition 3.1 & Remark 3.2(1): `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionObj_evalAt_eq`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionObj_dAt`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionObj_compDAt`.
- Remark 3.2(2): `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionMap`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionFunctor`.
- Remark 3.2(3): `Papers.«arxiv-2511.21379».NFoldFactorization.instAdditiveSuspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy.suspension`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isHomotopic_suspensionFunctor_map`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopySuspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instAdditiveHomotopySuspensionFunctor`.

## Formalization notes

None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory

namespace NFoldFactorization

section PeriodicHelpers

variable {A : Type u} [Category.{v} A] {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

private lemma pos_of_neZero : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

variable (n) in
private lemma nat_induction_mod_div {P : ℕ → Prop} (h0 : ∀ r < n, P r)
    (hstep : ∀ k, P k → P (k + n)) (k : ℕ) : P k := by
  have hk : k % n + (k / n) * n = k := by rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod k n
  have haux : ∀ q r, r < n → P (r + q * n) := fun q ↦ by
    induction q with
    | zero => intro r hr; simpa using h0 r hr
    | succ q ih =>
      intro r hr; rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact hstep _ (ih r hr)
  exact hk ▸ haux (k / n) (k % n) (Nat.mod_lt k pos_of_neZero)

private lemma evalD_congr_idx (X : Fin n → A) (d : ∀ j : Fin n, X j ⟶ nextObj T X j)
    {a b : ℕ} (hab : a = b) :
    evalD T X d a = eqToHom (by rw [hab]) ≫ evalD T X d b ≫ eqToHom (by rw [hab]) := by
  subst hab; simp

private lemma hom_at_congr_idx {X Y : NFoldFactorization T ω n} (f : X ⟶ Y)
    {a b : ℕ} (hab : a = b) :
    f.at a = eqToHom (by rw [hab]) ≫ f.at b ≫ eqToHom (by rw [hab]) := by subst hab; simp

private lemma homotopy_at_congr_idx [Preadditive A]
    {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y} (h : Homotopy f g) {a b : ℕ} (hab : a = b) :
    h.at a = eqToHom (by rw [hab]) ≫ h.at b ≫ eqToHom (by rw [hab]) := by subst hab; simp

omit [NeZero n] in
private lemma fin_map_congr {X Y : Fin n → A} (f : ∀ i : Fin n, X i ⟶ Y i)
    {i j : Fin n} (h : i = j) :
    f i = eqToHom (congrArg X h) ≫ f j ≫ eqToHom (congrArg Y h).symm := by subst h; simp

private lemma evalObj_nextObj_eq (X : Fin n → A) (k : ℕ) :
    evalObj T (nextObj T X) k = evalObj T X (k + 1) :=
  (evalObj_succ_eq_functorPow_nextObj T X k).symm

private lemma nextMap_eq_at {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    nextMap T f.f j = eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
      f.at (j.val + 1) ≫ eqToHom (evalObj_succ_eq_nextObj T Y.obj j) := by
  by_cases hlt : j.val + 1 < n
  · rw [nextMap_of_lt T f.f hlt, Hom.at_of_lt f hlt]; simp
  · have hjn : j.val + 1 = 0 + n := by have := j.isLt; omega
    rw [nextMap_of_not_lt T f.f hlt, hom_at_congr_idx f hjn, Hom.at_add_n,
      Hom.at_of_lt f pos_of_neZero,
      fin_map_congr f.f (Fin.ext rfl : (⟨0, pos_of_neZero⟩ : Fin n) = 0)]
    simp only [T.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma evalD_nextObj_neg_nextMap [Preadditive A] [T.Additive]
    (X : NFoldFactorization T ω n) (k : ℕ) :
    evalD T (nextObj T X.obj) (fun j ↦ -nextMap T X.d j) k =
      eqToHom (evalObj_nextObj_eq X.obj k) ≫ (-(X.dAt (k + 1))) ≫
        eqToHom (evalObj_nextObj_eq X.obj (k + 1)).symm := by
  refine nat_induction_mod_div n
    (P := fun k ↦ evalD T (nextObj T X.obj) (fun j ↦ -nextMap T X.d j) k =
      eqToHom (evalObj_nextObj_eq X.obj k) ≫ (-(X.dAt (k + 1))) ≫
        eqToHom (evalObj_nextObj_eq X.obj (k + 1)).symm) (fun r hr ↦ ?_) (fun m ih ↦ ?_) k
  · rw [evalD_of_lt T (nextObj T X.obj) (fun j ↦ -nextMap T X.d j) hr]
    by_cases hlt : r + 1 < n
    · rw [nextMap_of_lt T X.d hlt]
      change eqToHom _ ≫ (-(eqToHom _ ≫ X.d ⟨r + 1, hlt⟩ ≫ eqToHom _)) ≫ eqToHom _ =
        eqToHom _ ≫ (-(evalD T X.obj X.d (r + 1))) ≫ eqToHom _
      rw [evalD_of_lt T X.obj X.d hlt]; simp
    · have hrn : r + 1 = 0 + n := by omega
      rw [nextMap_of_not_lt T X.d hlt]
      change eqToHom _ ≫ (-(eqToHom _ ≫ T.map (X.d 0) ≫ eqToHom _)) ≫ eqToHom _ =
        eqToHom _ ≫ (-(evalD T X.obj X.d (r + 1))) ≫ eqToHom _
      rw [evalD_congr_idx X.obj X.d hrn, evalD_add_n T X.obj X.d 0,
        evalD_of_lt T X.obj X.d pos_of_neZero,
        fin_map_congr (X := X.obj) (Y := nextObj T X.obj) X.d
          (Fin.ext rfl : (⟨0, pos_of_neZero⟩ : Fin n) = 0)]
      simp only [T.map_comp, eqToHom_map, Preadditive.neg_comp, Preadditive.comp_neg,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  · rw [evalD_add_n T (nextObj T X.obj) (fun j ↦ -nextMap T X.d j) m, ih]
    change eqToHom _ ≫ T.map (eqToHom _ ≫ (-(evalD T X.obj X.d (m + 1))) ≫ eqToHom _) ≫
        eqToHom _ = eqToHom _ ≫ (-(evalD T X.obj X.d (m + n + 1))) ≫ eqToHom _
    rw [evalD_congr_idx X.obj X.d (Nat.add_right_comm m n 1), evalD_add_n T X.obj X.d (m + 1)]
    simp only [T.map_comp, T.map_neg, eqToHom_map, Preadditive.neg_comp, Preadditive.comp_neg,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma compEvalD_nextObj_neg_nextMap [Preadditive A] [T.Additive]
    (X : NFoldFactorization T ω n) (k m : ℕ) :
    compEvalD T (nextObj T X.obj) (fun j ↦ -nextMap T X.d j) k m =
      eqToHom (evalObj_nextObj_eq X.obj k) ≫ ((-1 : ℤ) ^ m • X.compDAt (k + 1) m) ≫
        eqToHom (show X.evalAt (k + 1 + m) = evalObj T (nextObj T X.obj) (k + m) by
          rw [Nat.add_right_comm, evalObj_nextObj_eq]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [compEvalD_succ, ih, evalD_nextObj_neg_nextMap X (k + m)]
    have hidx : X.dAt (k + m + 1) = eqToHom (congrArg X.evalAt (Nat.add_right_comm k m 1)) ≫
        X.dAt (k + 1 + m) ≫
        eqToHom (congrArg X.evalAt (congrArg (· + 1) (Nat.add_right_comm k 1 m))) :=
      evalD_congr_idx X.obj X.d (Nat.add_right_comm k m 1)
    rw [hidx]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_neg, Preadditive.neg_comp]
    rw [← neg_zsmul, show -((-1 : ℤ) ^ m) = (-1 : ℤ) ^ (m + 1) by rw [pow_succ, mul_neg_one]]
    congr 1; rw [← Category.assoc (X.compDAt (k + 1) m)]; rfl

end PeriodicHelpers

/-! ### Suspension functor on `Fact_n` and `HFact_n` -/

section Suspension

variable {A : Type u} [Category.{v} A] [Preadditive A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

/-- The suspension `ΣX` of an `n`-fold `(A, T)`-factorization `X` of `ω` for even `n`, shifting
components forward cyclically (`(ΣX)^j = nextObj T X.obj j`) and negating the shifted
differentials (`d_{ΣX}^j = -nextMap T X.d j`). -/
def suspensionObj (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) : NFoldFactorization T ω n where
  obj := nextObj T X.obj
  d j := -nextMap T X.d j
  comp_d_eq_omega j := by
    rw [nFoldComp_eq_compEvalD, compEvalD_nextObj_neg_nextMap X j.val n, hn.neg_one_pow, one_zsmul,
      X.compDAt_n_eq_omega hω (j.val + 1)]
    have hnat := ω.naturality (eqToHom ((evalObj_of_lt T (nextObj T X.obj) j.isLt).symm.trans
      (evalObj_nextObj_eq X.obj j.val)))
    dsimp only [Functor.id_map] at hnat
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [← Category.assoc, hnat, Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl,
      Category.comp_id]

@[simp]
theorem suspensionObj_obj (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) (j : Fin n) :
    (suspensionObj hω hn X).obj j = nextObj T X.obj j := rfl

@[simp]
theorem suspensionObj_d (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) (j : Fin n) :
    (suspensionObj hω hn X).d j = -nextMap T X.d j := rfl

/-- The `k`-th cyclic object of `ΣX` coincides with the `(k + 1)`-st cyclic object of `X`. -/
theorem suspensionObj_evalAt_eq (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) (k : ℕ) :
    (suspensionObj hω hn X).evalAt k = X.evalAt (k + 1) :=
  evalObj_nextObj_eq X.obj k

/-- The `k`-th extended differential of `ΣX` is the negation of `X.dAt (k + 1)` up to the
canonical object equality `suspensionObj_evalAt_eq`. -/
theorem suspensionObj_dAt (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) (k : ℕ) :
    (suspensionObj hω hn X).dAt k =
      eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫ (-(X.dAt (k + 1))) ≫
        eqToHom (suspensionObj_evalAt_eq hω hn X (k + 1)).symm :=
  evalD_nextObj_neg_nextMap X k

/-- The `m`-fold extended differential composite of `ΣX` starting at `k` equals `(-1)^m` times
`X.compDAt (k + 1) m` up to `suspensionObj_evalAt_eq`. -/
theorem suspensionObj_compDAt (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) (k m : ℕ) :
    (suspensionObj hω hn X).compDAt k m =
      eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫ ((-1 : ℤ) ^ m • X.compDAt (k + 1) m) ≫
        eqToHom (show X.evalAt (k + 1 + m) = (suspensionObj hω hn X).evalAt (k + m) by
          rw [Nat.add_right_comm, suspensionObj_evalAt_eq]) :=
  compEvalD_nextObj_neg_nextMap X k m

/-- The cyclically shifted morphism `Σf : suspensionObj hω hn X ⟶ suspensionObj hω hn Y` induced
by `f : X ⟶ Y`, with `j`-th component `nextMap T f.f j`. -/
def suspensionMap (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    suspensionObj hω hn X ⟶ suspensionObj hω hn Y where
  f := nextMap T f.f
  comm j := by
    change (-nextMap T X.d j) ≫ nextMap T (nextMap T f.f) j =
      nextMap T f.f j ≫ (-nextMap T Y.d j)
    rw [Preadditive.neg_comp, Preadditive.comp_neg, ← nextMap_comp, ← nextMap_comp]
    exact congrArg Neg.neg (congrArg (fun u ↦ nextMap T u j) (funext f.comm))

@[simp]
theorem suspensionMap_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    (suspensionMap hω hn f).f j = nextMap T f.f j := rfl

@[simp]
theorem suspensionMap_id (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) :
    suspensionMap hω hn (𝟙 X) = 𝟙 (suspensionObj hω hn X) :=
  hom_ext fun j ↦ nextMap_id T X.obj j

@[simp, reassoc]
theorem suspensionMap_comp (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    suspensionMap hω hn (f ≫ g) = suspensionMap hω hn f ≫ suspensionMap hω hn g :=
  hom_ext fun j ↦ nextMap_comp T f.f g.f j

@[simp]
theorem suspensionMap_zero (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} :
    suspensionMap hω hn (0 : X ⟶ Y) = 0 :=
  hom_ext fun j ↦ nextMap_zero T j

@[simp]
theorem suspensionMap_add (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f g : X ⟶ Y) :
    suspensionMap hω hn (f + g) = suspensionMap hω hn f + suspensionMap hω hn g :=
  hom_ext fun j ↦ nextMap_add T f.f g.f j

@[simp]
theorem suspensionMap_neg (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    suspensionMap hω hn (-f) = -suspensionMap hω hn f :=
  hom_ext fun j ↦ nextMap_neg T f.f j

/-- The `k`-th cyclic component of `suspensionMap hω hn f` coincides with `f.at (k + 1)` up to
`suspensionObj_evalAt_eq`. -/
theorem suspensionMap_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (suspensionMap hω hn f).at k =
      eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫ f.at (k + 1) ≫
        eqToHom (suspensionObj_evalAt_eq hω hn Y k).symm := by
  refine nat_induction_mod_div n
    (P := fun k ↦ (suspensionMap hω hn f).at k =
      eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫ f.at (k + 1) ≫
        eqToHom (suspensionObj_evalAt_eq hω hn Y k).symm)
    (fun r hr ↦ ?_) (fun m ih ↦ ?_) k
  · rw [Hom.at_of_lt (suspensionMap hω hn f) hr]
    change eqToHom (evalObj_of_lt T (nextObj T X.obj) hr) ≫ nextMap T f.f ⟨r, hr⟩ ≫
      eqToHom (evalObj_of_lt T (nextObj T Y.obj) hr).symm = _
    rw [nextMap_eq_at f ⟨r, hr⟩]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
  · rw [Hom.at_add_n, ih, hom_at_congr_idx f (Nat.add_right_comm m n 1), Hom.at_add_n,
      T.map_comp, T.map_comp, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

variable (T ω n) in
/-- The suspension endofunctor `Σ : NFoldFactorization T ω n ⥤ NFoldFactorization T ω n` for even
`n`, sending `X` to `suspensionObj hω hn X` and `f : X ⟶ Y` to `suspensionMap hω hn f`. -/
def suspensionFunctor (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    NFoldFactorization T ω n ⥤ NFoldFactorization T ω n where
  obj := suspensionObj hω hn
  map := suspensionMap hω hn
  map_id := suspensionMap_id hω hn
  map_comp := suspensionMap_comp hω hn

@[simp]
theorem suspensionFunctor_obj (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) :
    (suspensionFunctor T ω n hω hn).obj X = suspensionObj hω hn X := rfl

@[simp]
theorem suspensionFunctor_map (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (suspensionFunctor T ω n hω hn).map f = suspensionMap hω hn f := rfl

/-- The `k`-th cyclic component of `Σf` coincides with `f.at (k + 1)` up to
`suspensionObj_evalAt_eq`. -/
theorem suspensionFunctor_map_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    ((suspensionFunctor T ω n hω hn).map f).at k =
      eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫ f.at (k + 1) ≫
        eqToHom (suspensionObj_evalAt_eq hω hn Y k).symm :=
  suspensionMap_at hω hn f k

/-- The suspension functor `suspensionFunctor T ω n hω hn` is additive. -/
instance instAdditiveSuspensionFunctor (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) : (suspensionFunctor T ω n hω hn).Additive where
  map_add := suspensionMap_add hω hn _ _

/-- A diagonal homotopy `h : Homotopy f g` induces a diagonal homotopy
`Homotopy ((suspensionFunctor T ω n hω hn).map f) ((suspensionFunctor T ω n hω hn).map g)`
whose extended diagonal morphisms are `-h.at (k + 1)`. -/
def Homotopy.suspension (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y} (h : Homotopy f g) :
    Homotopy ((suspensionFunctor T ω n hω hn).map f) ((suspensionFunctor T ω n hω hn).map g) :=
  Homotopy.ofAt (X := suspensionObj hω hn X) (Y := suspensionObj hω hn Y)
    (f := suspensionMap hω hn f) (g := suspensionMap hω hn g)
    (fun k ↦ eqToHom (suspensionObj_evalAt_eq hω hn X (k + 1)) ≫ (-(h.at (k + 1))) ≫
      eqToHom (suspensionObj_evalAt_eq hω hn Y k).symm)
    (fun k ↦ by
      rw [homotopy_at_congr_idx h (Nat.add_right_comm k n 1), Homotopy.at_add_n,
        T.map_comp, T.map_comp, T.map_neg, eqToHom_map, eqToHom_map]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans])
    (fun k ↦ by
      rw [suspensionMap_at, suspensionMap_at, suspensionObj_dAt, suspensionObj_dAt,
        ← Preadditive.comp_sub, ← Preadditive.sub_comp, h.at_comm (k + 1),
        Preadditive.add_comp, Preadditive.comp_add]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Preadditive.neg_comp, Preadditive.comp_neg, neg_neg])

@[simp]
theorem Homotopy.suspension_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y} (h : Homotopy f g) (k : ℕ) :
    (h.suspension hω hn).at k =
      eqToHom (suspensionObj_evalAt_eq hω hn X (k + 1)) ≫ (-(h.at (k + 1))) ≫
        eqToHom (suspensionObj_evalAt_eq hω hn Y k).symm :=
  Homotopy.ofAt_at (X := suspensionObj hω hn X) (Y := suspensionObj hω hn Y)
    (f := suspensionMap hω hn f) (g := suspensionMap hω hn g) _ _ _ k

/-- The suspension functor preserves the homotopy relation between morphisms. -/
theorem isHomotopic_suspensionFunctor_map (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y} (h : IsHomotopic f g) :
    IsHomotopic ((suspensionFunctor T ω n hω hn).map f)
      ((suspensionFunctor T ω n hω hn).map g) :=
  h.map (Homotopy.suspension hω hn)

variable (T ω n) in
/-- The suspension functor carries the ideal of null-homotopic morphisms into itself. -/
theorem nullHomotopicIdeal_le_comap_suspensionFunctor
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    nullHomotopicIdeal T ω n ≤
      (nullHomotopicIdeal T ω n).comap (suspensionFunctor T ω n hω hn) := by
  intro X Y f hf
  rw [TauCeti.MorphismIdeal.mem_comap_hom, mem_nullHomotopicIdeal_iff]
  have hmap := isHomotopic_suspensionFunctor_map hω hn ((mem_nullHomotopicIdeal_iff T ω n).1 hf)
  rwa [(suspensionFunctor T ω n hω hn).map_zero] at hmap

variable (T ω n) in
/-- The suspension endofunctor `Σ : NFoldHomotopyCategory T ω n ⥤ NFoldHomotopyCategory T ω n`
induced on the homotopy category `HFact_n(A, T, ω)` for even `n`. -/
noncomputable def homotopySuspensionFunctor
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    NFoldHomotopyCategory T ω n ⥤ NFoldHomotopyCategory T ω n :=
  (nullHomotopicIdeal T ω n).map (nullHomotopicIdeal T ω n)
    (suspensionFunctor T ω n hω hn) (nullHomotopicIdeal_le_comap_suspensionFunctor T ω n hω hn)

/-- The induced suspension endofunctor on `NFoldHomotopyCategory T ω n` is additive. -/
instance instAdditiveHomotopySuspensionFunctor
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    (homotopySuspensionFunctor T ω n hω hn).Additive :=
  TauCeti.MorphismIdeal.map_additive (nullHomotopicIdeal T ω n) (nullHomotopicIdeal T ω n)
    (suspensionFunctor T ω n hω hn) (nullHomotopicIdeal_le_comap_suspensionFunctor T ω n hω hn)

/-- The homotopy suspension functor commutes strictly with the quotient functor. -/
theorem homotopyQuotientFunctor_comp_homotopySuspensionFunctor
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    homotopyQuotientFunctor T ω n ⋙ homotopySuspensionFunctor T ω n hω hn =
      suspensionFunctor T ω n hω hn ⋙ homotopyQuotientFunctor T ω n :=
  TauCeti.MorphismIdeal.quotientFunctor_comp_map _ _ _ _

/-- On objects of `NFoldFactorization T ω n`, `homotopySuspensionFunctor` acts as
`suspensionObj`. -/
theorem homotopySuspensionFunctor_obj (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) (X : NFoldFactorization T ω n) :
    (homotopySuspensionFunctor T ω n hω hn).obj ((homotopyQuotientFunctor T ω n).obj X) =
      (homotopyQuotientFunctor T ω n).obj (suspensionObj hω hn X) :=
  TauCeti.MorphismIdeal.map_obj_quotientFunctor_obj _ _ _ _ X

/-- On morphisms of `NFoldFactorization T ω n`, `homotopySuspensionFunctor` acts as
`suspensionMap`. -/
theorem homotopySuspensionFunctor_map (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (homotopySuspensionFunctor T ω n hω hn).map ((homotopyQuotientFunctor T ω n).map f) =
      eqToHom (homotopySuspensionFunctor_obj hω hn X) ≫
        (homotopyQuotientFunctor T ω n).map (suspensionMap hω hn f) ≫
        eqToHom (homotopySuspensionFunctor_obj hω hn Y).symm := by
  have h := TauCeti.MorphismIdeal.map_map_quotientFunctor_map
    (nullHomotopicIdeal T ω n) (nullHomotopicIdeal T ω n)
    (suspensionFunctor T ω n hω hn) (nullHomotopicIdeal_le_comap_suspensionFunctor T ω n hω hn) f
  have h1 := congrArg (· ≫ eqToHom (TauCeti.MorphismIdeal.map_obj_quotientFunctor_obj
    (nullHomotopicIdeal T ω n) (nullHomotopicIdeal T ω n) (suspensionFunctor T ω n hω hn)
    (nullHomotopicIdeal_le_comap_suspensionFunctor T ω n hω hn) Y).symm) h
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.assoc] at h1
  exact h1

end Suspension

end NFoldFactorization

end Papers.arxiv_2511_21379
