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

public import Papers.arxiv_2511_21379.ShiftTheta
public import Papers.arxiv_2511_21379.Suspension

/-!
# Right-Rotation Inverse Suspension for `n`-Fold Matrix Factorizations

This module formalizes the right-rotation inverse suspension functor $\Sigma^{-1}$ on the category
$\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ and on the homotopy category
$\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$ for even $n \ge 2$ when $T$ comes from an additive
autoequivalence $e : \mathcal{A} \simeq \mathcal{A}$.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.invSuspensionObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.invSuspensionMap`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.invSuspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instAdditiveInvSuspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionEquivalence`: the right-rotation inverse
  suspension functor $\Sigma^{-1}$ and the resulting autoequivalence on
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy.ofSuspension`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.Homotopy.invSuspension`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopyInvSuspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.instAdditiveHomotopyInvSuspensionFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.homotopySuspensionEquivalence`: homotopy descent
  and the induced suspension autoequivalence on $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$.

## Source correspondence

Formalizes the right-rotation inverse suspension $\Sigma^{-1}$ in Corollary 3.8 of Yixia Zhang
and Panyue Zhou, *Triangulated categories arising from $n$-fold matrix factorizations*
(`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 1412--1414).

## Formalization notes

None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory

namespace NFoldFactorization

/-! ### Internal index and cyclic differential helpers -/

section Helpers

variable {A : Type u} [Category.{v} A]

/-- Every nonzero even natural number satisfies `2 ≤ n`. -/
theorem two_le_of_even_neZero {n : ℕ} [NeZero n] (hn : Even n) : 2 ≤ n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); rcases hn with ⟨k, rfl⟩; omega

/-- The last index `n - 1` in `Fin n` for `n > 0`. -/
abbrev lastIdx (n : ℕ) [NeZero n] : Fin n :=
  ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩

/-- The second-to-last index `n - 2` in `Fin n` for even `n > 0`. -/
abbrev secondLastIdx {n : ℕ} [NeZero n] (hn : Even n) : Fin n :=
  ⟨n - 2, by have := two_le_of_even_neZero hn; omega⟩

private lemma fin_map_congr {n : ℕ} {X Y : Fin n → A} (f : ∀ i : Fin n, X i ⟶ Y i)
    {i j : Fin n} (h : i = j) :
    f i = eqToHom (congrArg X h) ≫ f j ≫ eqToHom (congrArg Y h).symm := by subst h; simp

private lemma nextMap_pred_eq_aux {T : A ⥤ A} {n : ℕ} [NeZero n] {X Y : Fin n → A}
    (f : ∀ i : Fin n, X i ⟶ Y i) (j : Fin n) (hj : 0 < j.val) :
    nextMap T f ⟨j.val - 1, by omega⟩ =
      eqToHom (nextObj_pred_eq (T := T) (X := X) j hj) ≫ f j ≫
        eqToHom (nextObj_pred_eq (T := T) (X := Y) j hj).symm := by
  have hlt : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
  rw [nextMap_of_lt T f hlt, fin_map_congr f (Fin.ext (by dsimp; omega) :
    (⟨(⟨j.val - 1, by omega⟩ : Fin n).val + 1, hlt⟩ : Fin n) = j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma nat_induction_mod_div (n : ℕ) [NeZero n] {P : ℕ → Prop}
    (h0 : ∀ r < n, P r) (hstep : ∀ k, P k → P (k + n)) (k : ℕ) : P k := by
  have hk : k % n + (k / n) * n = k := by rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod k n
  have haux : ∀ q r, r < n → P (r + q * n) := fun q ↦ by
    induction q with
    | zero => intro r hr; simpa using h0 r hr
    | succ q ih =>
      intro r hr; rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact hstep _ (ih r hr)
  exact hk ▸ haux (k / n) (k % n) (Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n)))

private lemma evalObj_nextObj_eq (T : A ⥤ A) {n : ℕ} [NeZero n] (Y : Fin n → A) (k : ℕ) :
    evalObj T (nextObj T Y) k = evalObj T Y (k + 1) :=
  (evalObj_succ_eq_functorPow_nextObj T Y k).symm

private lemma evalD_nextObj_neg_nextMap_raw [Preadditive A] (T : A ⥤ A) [T.Additive]
    {n : ℕ} [NeZero n] (Y : Fin n → A) (dY : ∀ j : Fin n, Y j ⟶ nextObj T Y j) (k : ℕ) :
    evalD T (nextObj T Y) (fun j ↦ -nextMap T dY j) k =
      eqToHom (evalObj_nextObj_eq T Y k) ≫ (-(evalD T Y dY (k + 1))) ≫
        eqToHom (evalObj_nextObj_eq T Y (k + 1)).symm := by
  refine nat_induction_mod_div n
    (P := fun k ↦ evalD T (nextObj T Y) (fun j ↦ -nextMap T dY j) k =
      eqToHom (evalObj_nextObj_eq T Y k) ≫ (-(evalD T Y dY (k + 1))) ≫
        eqToHom (evalObj_nextObj_eq T Y (k + 1)).symm) (fun r hr ↦ ?_) (fun m ih ↦ ?_) k
  · rw [evalD_of_lt T (nextObj T Y) (fun j ↦ -nextMap T dY j) hr]
    by_cases hlt : r + 1 < n
    · rw [nextMap_of_lt T dY hlt]
      change eqToHom _ ≫ (-(eqToHom _ ≫ dY ⟨r + 1, hlt⟩ ≫ eqToHom _)) ≫ eqToHom _ =
        eqToHom _ ≫ (-(evalD T Y dY (r + 1))) ≫ eqToHom _
      rw [evalD_of_lt T Y dY hlt]; simp
    · have hrn : r + 1 = 0 + n := by omega
      have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      rw [nextMap_of_not_lt T dY hlt]
      change eqToHom _ ≫ (-(eqToHom _ ≫ T.map (dY 0) ≫ eqToHom _)) ≫ eqToHom _ =
        eqToHom _ ≫ (-(evalD T Y dY (r + 1))) ≫ eqToHom _
      rw [evalD_congr Y dY hrn, evalD_add_n T Y dY 0, evalD_of_lt T Y dY hpos,
        fin_map_congr (X := Y) (Y := nextObj T Y) dY (Fin.ext rfl : (⟨0, hpos⟩ : Fin n) = 0)]
      simp only [T.map_comp, eqToHom_map, Preadditive.neg_comp, Preadditive.comp_neg,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  · rw [evalD_add_n T (nextObj T Y) (fun j ↦ -nextMap T dY j) m, ih,
      evalD_congr Y dY (Nat.add_right_comm m n 1), evalD_add_n T Y dY (m + 1)]
    simp only [T.map_comp, T.map_neg, eqToHom_map, Preadditive.neg_comp, Preadditive.comp_neg,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma compEvalD_nextObj_neg_nextMap_raw [Preadditive A] (T : A ⥤ A) [T.Additive]
    {n : ℕ} [NeZero n] (Y : Fin n → A) (dY : ∀ j : Fin n, Y j ⟶ nextObj T Y j) (k m : ℕ) :
    compEvalD T (nextObj T Y) (fun j ↦ -nextMap T dY j) k m =
      eqToHom (evalObj_nextObj_eq T Y k) ≫ ((-1 : ℤ) ^ m • compEvalD T Y dY (k + 1) m) ≫
        eqToHom (by rw [Nat.add_right_comm, evalObj_nextObj_eq]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [compEvalD_succ, ih, evalD_nextObj_neg_nextMap_raw T Y dY (k + m),
      evalD_congr Y dY (Nat.add_right_comm k m 1)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_neg, Preadditive.neg_comp]
    rw [← neg_zsmul, show -((-1 : ℤ) ^ m) = (-1 : ℤ) ^ (m + 1) by rw [pow_succ, mul_neg_one]]
    congr 1; rw [← Category.assoc (compEvalD T Y dY (k + 1) m)]; rfl

end Helpers

/-! ### Right-rotation inverse suspension on `Fact_n` -/

section InvSuspensionObjFamily

variable {A : Type u} [Category.{v} A] (e : A ≌ A) {n : ℕ} [NeZero n]

/-- The right-rotated component object family of `X : Fin n → A`, sending `0` to
`T⁻¹(X (lastIdx n))` and `j > 0` to `X ⟨j.val - 1, _⟩`. -/
def invSuspensionObjFamily (X : Fin n → A) (j : Fin n) : A :=
  if _ : j.val = 0 then e.inverse.obj (X (lastIdx n)) else X ⟨j.val - 1, by omega⟩

theorem invSuspensionObjFamily_def (X : Fin n → A) (j : Fin n) :
    invSuspensionObjFamily e X j =
      if _ : j.val = 0 then e.inverse.obj (X (lastIdx n)) else X ⟨j.val - 1, by omega⟩ := rfl

@[simp] theorem invSuspensionObjFamily_zero (X : Fin n → A) :
    invSuspensionObjFamily e X 0 = e.inverse.obj (X (lastIdx n)) :=
  dite_eq_left (rfl : (0 : Fin n).val = 0)

@[simp] theorem invSuspensionObjFamily_of_pos (X : Fin n → A) {j : Fin n} (hj : 0 < j.val) :
    invSuspensionObjFamily e X j = X ⟨j.val - 1, by omega⟩ :=
  dite_eq_right (Nat.ne_of_gt hj)

theorem invSuspensionObjFamily_of_val_eq_zero (X : Fin n → A) {j : Fin n} (hj : j.val = 0) :
    invSuspensionObjFamily e X j = e.inverse.obj (X (lastIdx n)) :=
  dite_eq_left hj

/-- For `j + 1 < n`, the `j`-th successor object of `invSuspensionObjFamily e X` is `X j`. -/
theorem nextObj_invSuspensionObjFamily_of_lt (X : Fin n → A) {j : Fin n} (h : j.val + 1 < n) :
    nextObj e.functor (invSuspensionObjFamily e X) j = X j := by
  rw [nextObj_of_lt e.functor (invSuspensionObjFamily e X) h,
    invSuspensionObjFamily_of_pos e X (j := ⟨j.val + 1, h⟩) (Nat.succ_pos _)]
  exact congrArg X (Fin.ext (Nat.add_sub_cancel j.val 1))

/-- At `¬ (j + 1 < n)`, the `j`-th successor of `invSuspensionObjFamily` is
`T(T⁻¹(X (lastIdx n)))`. -/
theorem nextObj_invSuspensionObjFamily_of_not_lt (X : Fin n → A) {j : Fin n} (h : ¬ j.val + 1 < n) :
    nextObj e.functor (invSuspensionObjFamily e X) j =
      e.functor.obj (e.inverse.obj (X (lastIdx n))) := by
  rw [nextObj_of_not_lt e.functor (invSuspensionObjFamily e X) h, invSuspensionObjFamily_zero]

/-- For even `n`, the `0`-th successor object of `invSuspensionObjFamily e X` is `X 0`. -/
theorem nextObj_invSuspensionObjFamily_zero (hn : Even n) (X : Fin n → A) :
    nextObj e.functor (invSuspensionObjFamily e X) 0 = X 0 :=
  nextObj_invSuspensionObjFamily_of_lt e X (by
    have := two_le_of_even_neZero hn; change 0 + 1 < n; omega)

/-- Componentwise isomorphism `(Σ(Σ⁻¹ X))^j ≅ X j`, equal to `eqToIso` for `j < n - 1` and
`e.counitIso.app (X (lastIdx n))` at `j = n - 1`. -/
def counitCompIso (X : Fin n → A) (j : Fin n) :
    nextObj e.functor (invSuspensionObjFamily e X) j ≅ X j :=
  if hlt : j.val + 1 < n then eqToIso (nextObj_invSuspensionObjFamily_of_lt e X hlt)
  else eqToIso (nextObj_invSuspensionObjFamily_of_not_lt e X hlt) ≪≫
    e.counitIso.app (X (lastIdx n)) ≪≫
    eqToIso (congrArg X (Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega) : lastIdx n = j))

theorem counitCompIso_hom_of_lt (X : Fin n → A) {j : Fin n} (hlt : j.val + 1 < n) :
    (counitCompIso e X j).hom = eqToHom (nextObj_invSuspensionObjFamily_of_lt e X hlt) := by
  unfold counitCompIso; rw [dite_eq_left hlt]; rfl

theorem counitCompIso_inv_of_lt (X : Fin n → A) {j : Fin n} (hlt : j.val + 1 < n) :
    (counitCompIso e X j).inv = eqToHom (nextObj_invSuspensionObjFamily_of_lt e X hlt).symm := by
  unfold counitCompIso; rw [dite_eq_left hlt]; rfl

theorem counitCompIso_hom_of_not_lt (X : Fin n → A) {j : Fin n} (hlt : ¬ j.val + 1 < n) :
    (counitCompIso e X j).hom =
      eqToHom (nextObj_invSuspensionObjFamily_of_not_lt e X hlt) ≫
        e.counitIso.hom.app (X (lastIdx n)) ≫
        eqToHom (congrArg X (Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega) :
          lastIdx n = j)) := by
  unfold counitCompIso; rw [dite_eq_right hlt]; rfl

theorem counitCompIso_inv_of_not_lt (X : Fin n → A) {j : Fin n} (hlt : ¬ j.val + 1 < n) :
    (counitCompIso e X j).inv =
      eqToHom (congrArg X (Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega) : j = lastIdx n)) ≫
        e.counitIso.inv.app (X (lastIdx n)) ≫
        eqToHom (nextObj_invSuspensionObjFamily_of_not_lt e X hlt).symm := by
  unfold counitCompIso; rw [dite_eq_right hlt]
  simp only [Iso.trans_inv, eqToIso.inv, Iso.app_inv, Category.assoc]

/-- Component family of the right-rotated morphism `Σ⁻¹ f` induced by `f : ∀ j, X j ⟶ Y j`. -/
def invSuspensionMapFamily {X Y : Fin n → A} (f : ∀ j : Fin n, X j ⟶ Y j) (j : Fin n) :
    invSuspensionObjFamily e X j ⟶ invSuspensionObjFamily e Y j :=
  if hj : j.val = 0 then
    eqToHom (invSuspensionObjFamily_of_val_eq_zero e X hj) ≫ e.inverse.map (f (lastIdx n)) ≫
      eqToHom (invSuspensionObjFamily_of_val_eq_zero e Y hj).symm
  else
    eqToHom (invSuspensionObjFamily_of_pos e X (Nat.pos_of_ne_zero hj)) ≫
      f ⟨j.val - 1, by omega⟩ ≫
      eqToHom (invSuspensionObjFamily_of_pos e Y (Nat.pos_of_ne_zero hj)).symm

@[simp] theorem invSuspensionMapFamily_zero {X Y : Fin n → A} (f : ∀ j : Fin n, X j ⟶ Y j) :
    invSuspensionMapFamily e f 0 =
      eqToHom (invSuspensionObjFamily_zero e X) ≫ e.inverse.map (f (lastIdx n)) ≫
        eqToHom (invSuspensionObjFamily_zero e Y).symm :=
  dite_eq_left (c := ((0 : Fin n).val = 0)) rfl

@[simp] theorem invSuspensionMapFamily_of_pos {X Y : Fin n → A} (f : ∀ j : Fin n, X j ⟶ Y j)
    {j : Fin n} (hj : 0 < j.val) :
    invSuspensionMapFamily e f j =
      eqToHom (invSuspensionObjFamily_of_pos e X hj) ≫ f ⟨j.val - 1, by omega⟩ ≫
        eqToHom (invSuspensionObjFamily_of_pos e Y hj).symm :=
  dite_eq_right (Nat.ne_of_gt hj)

end InvSuspensionObjFamily

section InvSuspension

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor) {n : ℕ} [NeZero n]

omit [e.functor.Additive] in
/-- The right-rotated differentials `d_{\Sigma^{-1} X}^j` of `(X, d)` for even `n`, given by
`-ε_{X 0} ∘ T⁻¹(d (lastIdx n))` at `j = 0`, `-d (j - 1)` for `0 < j < n - 1`, and
`-η_{X (lastIdx n)} ∘ d (n - 2)` at `j = n - 1`. -/
def invSuspensionDiff (hn : Even n) (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj e.functor X j) (j : Fin n) :
    invSuspensionObjFamily e X j ⟶ nextObj e.functor (invSuspensionObjFamily e X) j :=
  if hj : j.val = 0 then
    -(eqToHom (invSuspensionObjFamily_of_val_eq_zero e X hj) ≫
      e.inverse.map (d (lastIdx n) ≫ eqToHom (nextObj_last_fin e.functor X)) ≫
      e.unitIso.inv.app (X 0) ≫
      eqToHom ((congrArg (nextObj e.functor (invSuspensionObjFamily e X))
        (Fin.ext hj : j = 0)).trans (nextObj_invSuspensionObjFamily_zero e hn X)).symm)
  else if hlt : j.val + 1 < n then
    -(eqToHom (invSuspensionObjFamily_of_pos e X (Nat.pos_of_ne_zero hj)) ≫
      d ⟨j.val - 1, by omega⟩ ≫
      eqToHom ((nextObj_pred_eq (T := e.functor) (X := X) j (Nat.pos_of_ne_zero hj)).trans
        (nextObj_invSuspensionObjFamily_of_lt e X hlt).symm))
  else
    -(eqToHom (invSuspensionObjFamily_of_pos e X (Nat.pos_of_ne_zero hj)) ≫
      d ⟨j.val - 1, by omega⟩ ≫
      eqToHom ((nextObj_pred_eq (T := e.functor) (X := X) j (Nat.pos_of_ne_zero hj)).trans
        (congrArg X (Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega) : j = lastIdx n))) ≫
      e.counitIso.inv.app (X (lastIdx n)) ≫
      eqToHom (nextObj_invSuspensionObjFamily_of_not_lt e X hlt).symm)

omit [e.functor.Additive] in
theorem invSuspensionDiff_zero (hn : Even n) (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj e.functor X j) :
    invSuspensionDiff e hn X d 0 =
      -(eqToHom (invSuspensionObjFamily_zero e X) ≫
        e.inverse.map (d (lastIdx n) ≫ eqToHom (nextObj_last_fin e.functor X)) ≫
        e.unitIso.inv.app (X 0) ≫ eqToHom (nextObj_invSuspensionObjFamily_zero e hn X).symm) :=
  dite_eq_left (c := ((0 : Fin n).val = 0)) rfl

omit [e.functor.Additive] in
theorem invSuspensionDiff_of_pos_of_lt (hn : Even n) (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj e.functor X j) {j : Fin n} (hj : 0 < j.val)
    (hlt : j.val + 1 < n) :
    invSuspensionDiff e hn X d j =
      -(eqToHom (invSuspensionObjFamily_of_pos e X hj) ≫ d ⟨j.val - 1, by omega⟩ ≫
        eqToHom ((nextObj_pred_eq (T := e.functor) (X := X) j hj).trans
          (nextObj_invSuspensionObjFamily_of_lt e X hlt).symm)) := by
  unfold invSuspensionDiff; rw [dite_eq_right (Nat.ne_of_gt hj), dite_eq_left hlt]

omit [e.functor.Additive] in
theorem invSuspensionDiff_of_not_lt (hn : Even n) (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj e.functor X j) {j : Fin n} (hlt : ¬ j.val + 1 < n) :
    invSuspensionDiff e hn X d j =
      -(eqToHom (invSuspensionObjFamily_of_pos e X
          (by have := two_le_of_even_neZero hn; omega)) ≫ d ⟨j.val - 1, by omega⟩ ≫
        eqToHom ((nextObj_pred_eq (T := e.functor) (X := X) j
          (by have := two_le_of_even_neZero hn; omega)).trans
          (congrArg X (Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega) : j = lastIdx n))) ≫
        e.counitIso.inv.app (X (lastIdx n)) ≫
        eqToHom (nextObj_invSuspensionObjFamily_of_not_lt e X hlt).symm) := by
  have hjne : j.val ≠ 0 := by have := two_le_of_even_neZero hn; omega
  unfold invSuspensionDiff; rw [dite_eq_right hjne, dite_eq_right hlt]

theorem counitCompIso_comm_d (hn : Even n) (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj e.functor X j) (j : Fin n) :
    (-nextMap e.functor (invSuspensionDiff e hn X d) j) ≫
        nextMap e.functor (fun i ↦ (counitCompIso e X i).hom) j =
      (counitCompIso e X j).hom ≫ d j := by
  have h2 := two_le_of_even_neZero hn
  by_cases hlt : j.val + 1 < n
  · rw [nextMap_of_lt e.functor (invSuspensionDiff e hn X d) hlt,
      nextMap_of_lt e.functor (fun i ↦ (counitCompIso e X i).hom) hlt,
      counitCompIso_hom_of_lt e X hlt]
    have hj1pos : 0 < (⟨j.val + 1, hlt⟩ : Fin n).val := Nat.succ_pos _
    have hfin : (⟨(⟨j.val + 1, hlt⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j :=
      Fin.ext (Nat.add_sub_cancel j.val 1)
    by_cases hlt2 : j.val + 1 + 1 < n
    · rw [invSuspensionDiff_of_pos_of_lt e hn X d hj1pos hlt2,
        counitCompIso_hom_of_lt e X (j := ⟨j.val + 1, hlt⟩) hlt2, fin_map_congr d hfin]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]
    · rw [invSuspensionDiff_of_not_lt e hn X d (j := ⟨j.val + 1, hlt⟩) hlt2,
        counitCompIso_hom_of_not_lt e X (j := ⟨j.val + 1, hlt⟩) hlt2, fin_map_congr d hfin]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_app_assoc,
        eqToHom_trans, Category.comp_id]
  · rw [nextMap_of_not_lt e.functor (invSuspensionDiff e hn X d) hlt,
      nextMap_of_not_lt e.functor (fun i ↦ (counitCompIso e X i).hom) hlt,
      counitCompIso_hom_of_not_lt e X hlt, invSuspensionDiff_zero e hn X d,
      counitCompIso_hom_of_lt e X (j := 0) (show (0 : Fin n).val + 1 < n by dsimp; omega)]
    obtain rfl : j = lastIdx n := Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega)
    simp only [e.functor.map_neg, e.functor.map_comp, e.inverse.map_comp, eqToHom_map,
      Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.comp_id, eqToHom_trans]
    have hnat := e.counitIso.hom.naturality (d (lastIdx n) ≫ eqToHom (nextObj_last_fin e.functor X))
    dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj] at hnat
    rw [e.inverse.map_comp, e.functor.map_comp, eqToHom_map, eqToHom_map] at hnat
    rw [(e.counit_app_functor (X 0)).symm]
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
      congrArg (eqToHom (nextObj_invSuspensionObjFamily_of_not_lt e X hlt) ≫ · ≫
        eqToHom (nextObj_last_fin e.functor X).symm) hnat

/-- The right-rotation inverse suspension `Σ⁻¹ X` of an `n`-fold `(A, T)`-factorization `X` of
`ω` for even `n`, where `T = e.functor` for an additive autoequivalence `e : A ≌ A`. -/
def invSuspensionObj (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (hn : Even n) (X : NFoldFactorization e.functor ω n) :
    NFoldFactorization e.functor ω n where
  obj := invSuspensionObjFamily e X.obj
  d := invSuspensionDiff e hn X.obj X.d
  comp_d_eq_omega j := by
    let Y := invSuspensionObjFamily e X.obj
    let dY := invSuspensionDiff e hn X.obj X.d
    let U := nextObj e.functor Y
    let dU : ∀ i : Fin n, U i ⟶ nextObj e.functor U i := fun i ↦ -nextMap e.functor dY i
    have hU : ∀ k : Fin n, nFoldComp e.functor U dU k = ω.app (U k) := fun k ↦ by
      have hcomm := nFoldComp_comp_map e.functor (counitCompIso_comm_d e hn X.obj X.d) k
      rw [X.comp_d_eq_omega k] at hcomm
      have hnat := ω.naturality (counitCompIso e X.obj k).hom
      dsimp only [Functor.id_map, Functor.id_obj] at hnat
      exact (cancel_mono (e.functor.map (counitCompIso e X.obj k).hom)).1 (hcomm.trans hnat)
    by_cases hj : j.val = 0
    · obtain rfl : j = 0 := Fin.ext hj
      apply e.functor.map_injective
      have hlast := hU (lastIdx n)
      have hUlast : U (lastIdx n) = e.functor.obj (Y 0) := nextObj_last_fin e.functor Y
      have hidx : (lastIdx n).val + 1 = 0 + n := by
        dsimp [lastIdx]; have := Nat.pos_of_ne_zero (NeZero.ne n); omega
      rw [nFoldComp_eq_compEvalD, compEvalD_nextObj_neg_nextMap_raw e.functor Y dY
        (lastIdx n).val n, hn.neg_one_pow, one_zsmul, compEvalD_congr_start Y dY hidx n,
        compEvalD_add_n e.functor Y dY 0 n,
        compEvalD_congr_start Y dY (Fin.val_zero n).symm n,
        compEvalD_of_lt_eq_nFoldComp e.functor Y dY 0] at hlast
      simp only [e.functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans] at hlast
      have hnat := ω.naturality (eqToHom hUlast)
      dsimp only [Functor.id_map, Functor.id_obj] at hnat
      have h1 := congrArg (fun u ↦ eqToHom hUlast.symm ≫ u ≫
        eqToHom (congrArg e.functor.obj hUlast)) hlast
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id] at h1
      change e.functor.map (nFoldComp e.functor Y dY 0) = e.functor.map (ω.app (Y 0))
      rw [h1, ← hω (Y 0), ← cancel_epi (eqToHom hUlast)]
      simpa only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, eqToHom_trans, Category.comp_id] using hnat.symm
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      let k : Fin n := ⟨j.val - 1, by omega⟩
      have hUk : U k = Y j := nextObj_pred_eq (T := e.functor) (X := Y) j hjpos
      have hkcomp := hU k
      rw [nFoldComp_eq_compEvalD, compEvalD_nextObj_neg_nextMap_raw e.functor Y dY k.val n,
        hn.neg_one_pow, one_zsmul,
        compEvalD_congr_start Y dY (by dsimp [k]; omega : k.val + 1 = j.val) n,
        compEvalD_of_lt_eq_nFoldComp e.functor Y dY j] at hkcomp
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hkcomp
      have hnat := ω.naturality (eqToHom hUk)
      dsimp only [Functor.id_map, Functor.id_obj] at hnat
      have h1 := congrArg (fun u ↦ eqToHom hUk.symm ≫ u ≫ eqToHom (congrArg e.functor.obj hUk))
        hkcomp
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id] at h1
      change nFoldComp e.functor Y dY j = ω.app (Y j)
      rw [h1, ← cancel_epi (eqToHom hUk)]
      simpa only [Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, eqToHom_trans, Category.comp_id] using hnat.symm

section InvSuspensionMap

variable (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)

@[simp] theorem invSuspensionObj_obj (X : NFoldFactorization e.functor ω n) (j : Fin n) :
    (invSuspensionObj e ω hω hn X).obj j = invSuspensionObjFamily e X.obj j := rfl

@[simp] theorem invSuspensionObj_d (X : NFoldFactorization e.functor ω n) (j : Fin n) :
    (invSuspensionObj e ω hω hn X).d j = invSuspensionDiff e hn X.obj X.d j := rfl

/-- The right-rotated morphism `Σ⁻¹ f : invSuspensionObj X ⟶ invSuspensionObj Y` induced by
`f : X ⟶ Y`, acting as `T⁻¹(f^{n-1})` at `0` and `f^{j-1}` at `j > 0`. -/
def invSuspensionMap {X Y : NFoldFactorization e.functor ω n} (f : X ⟶ Y) :
    invSuspensionObj e ω hω hn X ⟶ invSuspensionObj e ω hω hn Y where
  f := invSuspensionMapFamily e f.f
  comm j := by
    change invSuspensionDiff e hn X.obj X.d j ≫ nextMap e.functor (invSuspensionMapFamily e f.f) j =
      invSuspensionMapFamily e f.f j ≫ invSuspensionDiff e hn Y.obj Y.d j
    have h2 := two_le_of_even_neZero hn
    by_cases hj : j.val = 0
    · obtain rfl : j = 0 := Fin.ext hj
      have hlt0 : (0 : Fin n).val + 1 < n := by dsimp; omega
      rw [invSuspensionDiff_zero, invSuspensionDiff_zero, invSuspensionMapFamily_zero,
        nextMap_of_lt _ _ hlt0,
        invSuspensionMapFamily_of_pos e f.f (j := ⟨(0 : Fin n).val + 1, hlt0⟩) (Nat.succ_pos _)]
      have hcomm_last := f.comm (lastIdx n)
      rw [nextMap_last_fin] at hcomm_last
      have hmap := congrArg e.inverse.map
        (congrArg (· ≫ eqToHom (nextObj_last_fin e.functor Y.obj)) hcomm_last)
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        e.inverse.map_comp] at hmap
      rw [fin_map_congr f.f (Fin.ext rfl : (⟨(0 : Fin n).val + 1 - 1, by omega⟩ : Fin n) = 0)]
      have hnat := e.unitIso.inv.naturality (f.f 0)
      dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hnat
      simp only [e.inverse.map_comp, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
      congr 1; congr 1
      rw [← Category.assoc (e.unitIso.inv.app (X.obj 0)), ← hnat, Category.assoc, reassoc_of% hmap]
    · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
      by_cases hlt : j.val + 1 < n
      · rw [invSuspensionDiff_of_pos_of_lt e hn X.obj X.d hjpos hlt,
          invSuspensionDiff_of_pos_of_lt e hn Y.obj Y.d hjpos hlt,
          invSuspensionMapFamily_of_pos e f.f hjpos, nextMap_of_lt _ _ hlt,
          invSuspensionMapFamily_of_pos e f.f (j := ⟨j.val + 1, hlt⟩) (Nat.succ_pos _),
          fin_map_congr f.f (Fin.ext (Nat.add_sub_cancel j.val 1) :
            (⟨(⟨j.val + 1, hlt⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j)]
        have hcomm := f.comm ⟨j.val - 1, by omega⟩
        rw [nextMap_pred_eq_aux f.f j hjpos] at hcomm
        have hcomm' := congrArg
          (· ≫ eqToHom (nextObj_pred_eq (T := e.functor) (X := Y.obj) j hjpos)) hcomm
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hcomm'
        simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, eqToHom_trans]
        congr 1; congr 1; rw [reassoc_of% hcomm', eqToHom_trans]
      · rw [invSuspensionDiff_of_not_lt e hn X.obj X.d hlt,
          invSuspensionDiff_of_not_lt e hn Y.obj Y.d hlt,
          invSuspensionMapFamily_of_pos e f.f hjpos, nextMap_of_not_lt _ _ hlt,
          invSuspensionMapFamily_zero e f.f]
        have hcomm := f.comm ⟨j.val - 1, by omega⟩
        rw [nextMap_pred_eq_aux f.f j hjpos] at hcomm
        obtain rfl : j = lastIdx n := Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega)
        have hcomm' := congrArg
          (· ≫ eqToHom (nextObj_pred_eq (T := e.functor) (X := Y.obj) (lastIdx n) hjpos)) hcomm
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hcomm'
        have hnat := e.counitIso.inv.naturality (f.f (lastIdx n))
        dsimp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hnat
        simp only [e.functor.map_comp, eqToHom_map, Preadditive.neg_comp, Preadditive.comp_neg,
          Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
        congr 1; congr 1
        rw [← Category.assoc (e.counitIso.inv.app _), ← hnat, Category.assoc, reassoc_of% hcomm']

@[simp] theorem invSuspensionMap_f {X Y : NFoldFactorization e.functor ω n} (f : X ⟶ Y)
    (j : Fin n) : (invSuspensionMap e ω hω hn f).f j = invSuspensionMapFamily e f.f j := rfl

@[simp] theorem invSuspensionMap_id (X : NFoldFactorization e.functor ω n) :
    invSuspensionMap e ω hω hn (𝟙 X) = 𝟙 (invSuspensionObj e ω hω hn X) := by
  ext j; by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj; simp
  · rw [invSuspensionMap_f, invSuspensionMapFamily_of_pos e (Hom.f (𝟙 X)) (Nat.pos_of_ne_zero hj)]
    simp

@[simp, reassoc] theorem invSuspensionMap_comp {X Y Z : NFoldFactorization e.functor ω n}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    invSuspensionMap e ω hω hn (f ≫ g) =
      invSuspensionMap e ω hω hn f ≫ invSuspensionMap e ω hω hn g := by
  ext j; by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj; simp
  · simp [invSuspensionMapFamily_of_pos e _ (Nat.pos_of_ne_zero hj)]

@[simp] theorem invSuspensionMap_add {X Y : NFoldFactorization e.functor ω n} (f g : X ⟶ Y) :
    invSuspensionMap e ω hω hn (f + g) =
      invSuspensionMap e ω hω hn f + invSuspensionMap e ω hω hn g := by
  have : e.inverse.Additive := e.inverse_additive
  ext j; change invSuspensionMapFamily e (f + g).f j = _ + _
  by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj; simp [Preadditive.comp_add, Preadditive.add_comp]
  · simp [invSuspensionMapFamily_of_pos e _ (Nat.pos_of_ne_zero hj),
      Preadditive.comp_add, Preadditive.add_comp]

@[simp] theorem invSuspensionMap_zero {X Y : NFoldFactorization e.functor ω n} :
    invSuspensionMap e ω hω hn (0 : X ⟶ Y) = 0 := by
  have : e.inverse.Additive := e.inverse_additive
  ext j; change invSuspensionMapFamily e (0 : X ⟶ Y).f j = 0
  by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj; simp
  · simp [invSuspensionMapFamily_of_pos e _ (Nat.pos_of_ne_zero hj)]

@[simp] theorem invSuspensionMap_neg {X Y : NFoldFactorization e.functor ω n} (f : X ⟶ Y) :
    invSuspensionMap e ω hω hn (-f) = -invSuspensionMap e ω hω hn f := by
  have : e.inverse.Additive := e.inverse_additive
  ext j; change invSuspensionMapFamily e (-f).f j = -invSuspensionMapFamily e f.f j
  by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj; simp
  · simp [invSuspensionMapFamily_of_pos e _ (Nat.pos_of_ne_zero hj)]

end InvSuspensionMap

section InvSuspensionFunctor

variable (n) (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)

/-- The right-rotation inverse suspension endofunctor
`Σ⁻¹ : NFoldFactorization e.functor ω n ⥤ NFoldFactorization e.functor ω n` for even `n`. -/
def invSuspensionFunctor :
    NFoldFactorization e.functor ω n ⥤ NFoldFactorization e.functor ω n where
  obj := invSuspensionObj e ω hω hn
  map := invSuspensionMap e ω hω hn
  map_id := invSuspensionMap_id e ω hω hn
  map_comp := invSuspensionMap_comp e ω hω hn

@[simp] theorem invSuspensionFunctor_obj (X : NFoldFactorization e.functor ω n) :
    (invSuspensionFunctor e ω n hω hn).obj X = invSuspensionObj e ω hω hn X := rfl

@[simp] theorem invSuspensionFunctor_map {X Y : NFoldFactorization e.functor ω n} (f : X ⟶ Y) :
    (invSuspensionFunctor e ω n hω hn).map f = invSuspensionMap e ω hω hn f := rfl

/-- The right-rotation inverse suspension functor is additive. -/
instance instAdditiveInvSuspensionFunctor : (invSuspensionFunctor e ω n hω hn).Additive where
  map_add := invSuspensionMap_add e ω hω hn _ _

end InvSuspensionFunctor

omit [Preadditive A] [e.functor.Additive] in
/-- Componentwise isomorphism `X j ≅ (Σ⁻¹(Σ X)) j`, equal to `e.unitIso.app (X 0)` at `j = 0`
and `eqToIso` for `0 < j`. -/
def unitCompIso (X : Fin n → A) (j : Fin n) :
    X j ≅ invSuspensionObjFamily e (nextObj e.functor X) j :=
  if hj : j.val = 0 then
    eqToIso (congrArg X (Fin.ext hj : j = 0)) ≪≫ e.unitIso.app (X 0) ≪≫
      eqToIso ((congrArg e.inverse.obj (nextObj_last_fin e.functor X).symm).trans
        (invSuspensionObjFamily_of_val_eq_zero e (nextObj e.functor X) hj).symm)
  else
    eqToIso ((nextObj_pred_eq (T := e.functor) (X := X) j (Nat.pos_of_ne_zero hj)).symm.trans
      (invSuspensionObjFamily_of_pos e (nextObj e.functor X) (Nat.pos_of_ne_zero hj)).symm)

omit [Preadditive A] [e.functor.Additive] in
theorem unitCompIso_hom_zero (X : Fin n → A) :
    (unitCompIso e X 0).hom = e.unitIso.hom.app (X 0) ≫
      eqToHom ((congrArg e.inverse.obj (nextObj_last_fin e.functor X).symm).trans
        (invSuspensionObjFamily_zero e (nextObj e.functor X)).symm) := by
  unfold unitCompIso; rw [dite_eq_left (c := ((0 : Fin n).val = 0)) rfl]
  simp only [Iso.trans_hom, eqToIso.hom, Iso.app_hom, eqToHom_refl, Category.id_comp]

omit [Preadditive A] [e.functor.Additive] in
theorem unitCompIso_inv_zero (X : Fin n → A) :
    (unitCompIso e X 0).inv =
      eqToHom ((invSuspensionObjFamily_zero e (nextObj e.functor X)).trans
        (congrArg e.inverse.obj (nextObj_last_fin e.functor X))) ≫ e.unitIso.inv.app (X 0) := by
  unfold unitCompIso; rw [dite_eq_left (c := ((0 : Fin n).val = 0)) rfl]
  simp only [Iso.trans_inv, eqToIso.inv, Iso.app_inv, eqToHom_refl, Category.comp_id]

omit [Preadditive A] [e.functor.Additive] in
theorem unitCompIso_hom_of_pos (X : Fin n → A) {j : Fin n} (hj : 0 < j.val) :
    (unitCompIso e X j).hom =
      eqToHom ((nextObj_pred_eq (T := e.functor) (X := X) j hj).symm.trans
        (invSuspensionObjFamily_of_pos e (nextObj e.functor X) hj).symm) := by
  unfold unitCompIso; rw [dite_eq_right (Nat.ne_of_gt hj)]; rfl

omit [Preadditive A] [e.functor.Additive] in
theorem unitCompIso_inv_of_pos (X : Fin n → A) {j : Fin n} (hj : 0 < j.val) :
    (unitCompIso e X j).inv =
      eqToHom ((invSuspensionObjFamily_of_pos e (nextObj e.functor X) hj).trans
        (nextObj_pred_eq (T := e.functor) (X := X) j hj)) := by
  unfold unitCompIso; rw [dite_eq_right (Nat.ne_of_gt hj)]; rfl

theorem unitCompIso_comm_d (hn : Even n) (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj e.functor X j) (j : Fin n) :
    d j ≫ nextMap e.functor (fun i ↦ (unitCompIso e X i).hom) j =
      (unitCompIso e X j).hom ≫
        invSuspensionDiff e hn (nextObj e.functor X) (fun i ↦ -nextMap e.functor d i) j := by
  have : e.inverse.Additive := e.inverse_additive
  have h2 := two_le_of_even_neZero hn
  by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj
    have hlt0 : (0 : Fin n).val + 1 < n := by dsimp; omega
    rw [nextMap_of_lt _ _ hlt0, unitCompIso_hom_zero,
      unitCompIso_hom_of_pos e X (j := ⟨(0 : Fin n).val + 1, hlt0⟩) (Nat.succ_pos _),
      invSuspensionDiff_zero, nextMap_last_fin]
    have hnat := e.unitIso.hom.naturality (d 0)
    dsimp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hnat
    simp only [e.inverse.map_neg, e.inverse.map_comp, eqToHom_map, Preadditive.neg_comp,
      Preadditive.comp_neg, neg_neg, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, eqToHom_trans]
    rw [← Category.assoc (e.unitIso.hom.app (X 0)), ← hnat, e.inverse.map_id, Category.id_comp,
      Category.assoc, Iso.hom_inv_id_app_assoc]
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
    by_cases hlt : j.val + 1 < n
    · rw [nextMap_of_lt _ _ hlt, unitCompIso_hom_of_pos e X hjpos,
        unitCompIso_hom_of_pos e X (j := ⟨j.val + 1, hlt⟩) (Nat.succ_pos _),
        invSuspensionDiff_of_pos_of_lt e hn (nextObj e.functor X) _ hjpos hlt,
        nextMap_pred_eq_aux d j hjpos]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
    · rw [nextMap_of_not_lt _ _ hlt, unitCompIso_hom_of_pos e X hjpos, unitCompIso_hom_zero,
        invSuspensionDiff_of_not_lt e hn (nextObj e.functor X) _ hlt, nextMap_pred_eq_aux d j hjpos]
      obtain rfl : j = lastIdx n := Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega)
      have hinv : e.functor.map (e.unitIso.hom.app (X 0)) =
          e.counitIso.inv.app (e.functor.obj (X 0)) := by
        have htri := e.functor_unitIso_comp (X 0)
        rw [← cancel_mono (e.counitIso.hom.app (e.functor.obj (X 0))), htri]
        exact (e.counitIso.inv_hom_id_app (e.functor.obj (X 0))).symm
      simp only [e.functor.map_comp, eqToHom_map, Preadditive.neg_comp, Preadditive.comp_neg,
        neg_neg, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, hinv]
      have hnat := e.counitIso.inv.naturality (eqToHom (nextObj_last_fin e.functor X).symm)
      dsimp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hnat
      simp only [eqToHom_map] at hnat
      have h1 := congrArg (eqToHom (nextObj_last_fin e.functor X) ≫ · ≫
        eqToHom (nextObj_invSuspensionObjFamily_of_not_lt e (nextObj e.functor X) hlt).symm) hnat
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans] at h1
      rw [h1]

variable (n) (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)

/-- The counit natural isomorphism `invSuspensionFunctor ⋙ suspensionFunctor ≅ 𝟭 _` on
`NFoldFactorization e.functor ω n`. -/
def invSuspensionCompSuspensionIso :
    invSuspensionFunctor e ω n hω hn ⋙ suspensionFunctor e.functor ω n hω hn ≅
      𝟭 (NFoldFactorization e.functor ω n) :=
  NatIso.ofComponents
    (fun X ↦ isoMk (counitCompIso e X.obj) (counitCompIso_comm_d e hn X.obj X.d))
    (fun {X Y} f ↦ by
      ext j
      change nextMap e.functor (invSuspensionMapFamily e f.f) j ≫ (counitCompIso e Y.obj j).hom =
        (counitCompIso e X.obj j).hom ≫ f.f j
      by_cases hlt : j.val + 1 < n
      · rw [nextMap_of_lt _ _ hlt,
          invSuspensionMapFamily_of_pos e f.f (j := ⟨j.val + 1, hlt⟩) (Nat.succ_pos _),
          counitCompIso_hom_of_lt e X.obj hlt, counitCompIso_hom_of_lt e Y.obj hlt,
          fin_map_congr f.f (Fin.ext (Nat.add_sub_cancel j.val 1) :
            (⟨(⟨j.val + 1, hlt⟩ : Fin n).val - 1, by omega⟩ : Fin n) = j)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans, Category.comp_id]
      · rw [nextMap_of_not_lt _ _ hlt, invSuspensionMapFamily_zero,
          counitCompIso_hom_of_not_lt e X.obj hlt, counitCompIso_hom_of_not_lt e Y.obj hlt]
        obtain rfl : j = lastIdx n := Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega)
        have hnat := e.counitIso.hom.naturality (f.f (lastIdx n))
        dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj] at hnat
        simp only [e.functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, Category.comp_id, hnat])

/-- The unit natural isomorphism `𝟭 _ ≅ suspensionFunctor ⋙ invSuspensionFunctor` on
`NFoldFactorization e.functor ω n`. -/
def idIsoSuspensionCompInvSuspension :
    𝟭 (NFoldFactorization e.functor ω n) ≅
      suspensionFunctor e.functor ω n hω hn ⋙ invSuspensionFunctor e ω n hω hn :=
  NatIso.ofComponents
    (fun X ↦ isoMk (unitCompIso e X.obj) (unitCompIso_comm_d e hn X.obj X.d))
    (fun {X Y} f ↦ by
      ext j
      change f.f j ≫ (unitCompIso e Y.obj j).hom =
        (unitCompIso e X.obj j).hom ≫ invSuspensionMapFamily e (nextMap e.functor f.f) j
      by_cases hj : j.val = 0
      · obtain rfl : j = 0 := Fin.ext hj
        rw [unitCompIso_hom_zero, unitCompIso_hom_zero, invSuspensionMapFamily_zero,
          nextMap_last_fin]
        have hnat := e.unitIso.hom.naturality (f.f 0)
        dsimp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hnat
        simp only [e.inverse.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, eqToHom_trans]
        rw [← Category.assoc (f.f 0), hnat, Category.assoc]
      · have hjpos := Nat.pos_of_ne_zero hj
        rw [unitCompIso_hom_of_pos e X.obj hjpos, unitCompIso_hom_of_pos e Y.obj hjpos,
          invSuspensionMapFamily_of_pos e _ hjpos, nextMap_pred_eq_aux f.f j hjpos]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans])

/-- For an additive autoequivalence `e : A ≌ A` and even `n`, the suspension endofunctor `Σ` and
its right-rotation inverse `Σ⁻¹` form an autoequivalence of `NFoldFactorization e.functor ω n`. -/
def suspensionEquivalence :
    NFoldFactorization e.functor ω n ≌ NFoldFactorization e.functor ω n where
  functor := suspensionFunctor e.functor ω n hω hn
  inverse := invSuspensionFunctor e ω n hω hn
  unitIso := idIsoSuspensionCompInvSuspension e ω n hω hn
  counitIso := invSuspensionCompSuspensionIso e ω n hω hn
  functor_unitIso_comp X := by
    ext j
    change nextMap e.functor (fun i ↦ (unitCompIso e X.obj i).hom) j ≫
        (counitCompIso e (nextObj e.functor X.obj) j).hom = 𝟙 (nextObj e.functor X.obj j)
    by_cases hlt : j.val + 1 < n
    · rw [nextMap_of_lt _ _ hlt,
        unitCompIso_hom_of_pos e X.obj (j := ⟨j.val + 1, hlt⟩) (Nat.succ_pos _),
        counitCompIso_hom_of_lt e (nextObj e.functor X.obj) hlt]
      simp only [eqToHom_trans, eqToHom_refl]
    · rw [nextMap_of_not_lt _ _ hlt, unitCompIso_hom_zero,
        counitCompIso_hom_of_not_lt e (nextObj e.functor X.obj) hlt]
      obtain rfl : j = lastIdx n := Fin.ext (by have := j.isLt; dsimp [lastIdx]; omega)
      simp only [e.functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]
      have hnat := e.counitIso.hom.naturality (eqToHom (nextObj_last_fin e.functor X.obj).symm)
      dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj] at hnat
      simp only [eqToHom_map] at hnat
      rw [hnat, reassoc_of% (e.functor_unitIso_comp (X.obj 0))]
      simp only [eqToHom_trans, eqToHom_refl]

@[simp] theorem suspensionEquivalence_functor :
    (suspensionEquivalence e ω n hω hn).functor = suspensionFunctor e.functor ω n hω hn := rfl

@[simp] theorem suspensionEquivalence_inverse :
    (suspensionEquivalence e ω n hω hn).inverse = invSuspensionFunctor e ω n hω hn := rfl

end InvSuspension

/-! ### Homotopy preservation and `homotopySuspensionEquivalence` -/

section HomotopySuspensionEquivalence

section OfSuspension

variable {A : Type u} [Category.{v} A] [Preadditive A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

omit [Preadditive A] [T.Additive] in
private lemma hom_at_congr_idx {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) {a b : ℕ}
    (hab : a = b) : φ.at a = eqToHom (by rw [hab]) ≫ φ.at b ≫ eqToHom (by rw [hab]) := by
  subst hab; simp

omit [Preadditive A] [T.Additive] in
private lemma dAt_congr_idx (U : NFoldFactorization T ω n) {a b : ℕ} (hab : a = b) :
    U.dAt a = eqToHom (by rw [hab]) ≫ U.dAt b ≫ eqToHom (by rw [hab]) := by subst hab; simp

omit [T.Additive] in
private lemma homotopy_at_congr_idx {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y}
    (h : Homotopy f g) {a b : ℕ} (hab : a = b) :
    h.at a = eqToHom (by rw [hab]) ≫ h.at b ≫ eqToHom (by rw [hab]) := by subst hab; simp

omit [Preadditive A] [T.Additive] in
private lemma dAt_add_n (U : NFoldFactorization T ω n) (k : ℕ) :
    U.dAt (k + n) = eqToHom (evalObj_add_n T U.obj k) ≫ T.map (U.dAt k) ≫
      eqToHom (evalAt_add_n_succ U k).symm :=
  evalD_add_n T U.obj U.d k

omit [T.Additive] in
/-- Periodic `ℕ`-indexed diagonal morphism family for descending a homotopy along `suspensionMap`
when `T` is full and faithful. -/
noncomputable def ofSuspensionAt [T.Full]
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y}
    (H : Homotopy (suspensionMap hω hn f) (suspensionMap hω hn g)) :
    ∀ k : ℕ, X.evalAt (k + 1) ⟶ Y.evalAt k
  | 0 =>
    -(T.preimage (eqToHom (evalObj_add_n T X.obj 1).symm ≫
      eqToHom (congrArg X.evalAt
        (by have := Nat.pos_of_ne_zero (NeZero.ne n); omega : 1 + n = n - 1 + 1 + 1)) ≫
      eqToHom (suspensionObj_evalAt_eq hω hn X (n - 1 + 1)).symm ≫ H.at (n - 1) ≫
      eqToHom (suspensionObj_evalAt_eq hω hn Y (n - 1)) ≫
      eqToHom (congrArg Y.evalAt
        (by have := Nat.pos_of_ne_zero (NeZero.ne n); omega : n - 1 + 1 = 0 + n)) ≫
      eqToHom (evalObj_add_n T Y.obj 0)))
  | k + 1 =>
    -(eqToHom (suspensionObj_evalAt_eq hω hn X (k + 1)).symm ≫ H.at k ≫
      eqToHom (suspensionObj_evalAt_eq hω hn Y k))

private lemma ofSuspensionAt_congr_idx [T.Full]
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y}
    (H : Homotopy (suspensionMap hω hn f) (suspensionMap hω hn g)) {a b : ℕ} (hab : a = b) :
    ofSuspensionAt hω hn H a =
      eqToHom (by rw [hab]) ≫ ofSuspensionAt hω hn H b ≫ eqToHom (by rw [hab]) := by subst hab; simp

private lemma map_ofSuspensionAt [T.Full]
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y}
    (H : Homotopy (suspensionMap hω hn f) (suspensionMap hω hn g)) (k : ℕ) :
    T.map (ofSuspensionAt hω hn H k) =
      -(eqToHom (evalAt_add_n_succ X k).symm ≫
        eqToHom (congrArg X.evalAt
          (by have := Nat.pos_of_ne_zero (NeZero.ne n); omega : k + n + 1 = (k + n - 1 + 1) + 1)) ≫
        eqToHom (suspensionObj_evalAt_eq hω hn X (k + n - 1 + 1)).symm ≫ H.at (k + n - 1) ≫
        eqToHom (suspensionObj_evalAt_eq hω hn Y (k + n - 1)) ≫
        eqToHom (congrArg Y.evalAt
          (by have := Nat.pos_of_ne_zero (NeZero.ne n); omega : k + n - 1 + 1 = k + n)) ≫
        eqToHom (evalObj_add_n T Y.obj k)) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  cases k with
  | zero =>
    dsimp [ofSuspensionAt]
    rw [T.map_neg, T.map_preimage, homotopy_at_congr_idx H (by omega : 0 + n - 1 = n - 1)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  | succ k =>
    dsimp [ofSuspensionAt]
    rw [T.map_neg, T.map_comp, T.map_comp, eqToHom_map, eqToHom_map,
      homotopy_at_congr_idx H (by omega : k + 1 + n - 1 = k + n), H.at_add_n k]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- When `T` is full and faithful, any diagonal homotopy between the suspended morphisms
`suspensionMap hω hn f` and `suspensionMap hω hn g` descends to `Homotopy f g`. -/
noncomputable def Homotopy.ofSuspension [T.Full] [T.Faithful]
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y}
    (H : Homotopy (suspensionMap hω hn f) (suspensionMap hω hn g)) : Homotopy f g :=
  Homotopy.ofAt (ofSuspensionAt hω hn H)
    (fun k ↦ by
      have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      rw [ofSuspensionAt_congr_idx hω hn H (by omega : k + n = (k + n - 1) + 1),
        map_ofSuspensionAt hω hn H k]
      change eqToHom _ ≫ (-(eqToHom _ ≫ H.at (k + n - 1) ≫ eqToHom _)) ≫ eqToHom _ = _
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans])
    (fun k ↦ by
      have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      cases k with
      | zero =>
        apply T.map_injective
        have hcomm := H.at_comm (n - 1)
        rw [suspensionMap_at, suspensionMap_at, suspensionObj_dAt, suspensionObj_dAt] at hcomm
        have h0n : n - 1 + 1 = 0 + n := by omega
        have h1n : n - 1 + 1 + 1 = 1 + n := by omega
        rw [hom_at_congr_idx f h1n, hom_at_congr_idx g h1n, dAt_congr_idx X h1n,
          dAt_congr_idx Y h0n, Hom.at_add_n f 1, Hom.at_add_n g 1, dAt_add_n X 1,
          dAt_add_n Y 0] at hcomm
        have h1 := congrArg (fun u ↦ eqToHom (evalObj_add_n T X.obj 1).symm ≫
          eqToHom (congrArg X.evalAt h1n.symm) ≫
          eqToHom (suspensionObj_evalAt_eq hω hn X (n - 1 + 1)).symm ≫
          (u ≫ eqToHom (suspensionObj_evalAt_eq hω hn Y (n - 1 + 1)) ≫
            eqToHom (congrArg Y.evalAt h1n) ≫ eqToHom (evalObj_add_n T Y.obj 1))) hcomm
        rw [T.map_add, T.map_comp, map_ofSuspensionAt hω hn H 0,
          show ofSuspensionAt hω hn H (0 + 1) =
            -(eqToHom (suspensionObj_evalAt_eq hω hn X 1).symm ≫ H.at 0 ≫
              eqToHom (suspensionObj_evalAt_eq hω hn Y 0)) from rfl,
          homotopy_at_congr_idx H (by omega : 0 + n - 1 = n - 1)]
        rw [homotopy_at_congr_idx H h0n, H.at_add_n 0] at h1
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp,
          Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg, T.map_sub,
          T.map_comp, T.map_neg, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, eqToHom_trans, Category.comp_id] at h1 ⊢
        exact h1
      | succ k =>
        have hcomm := H.at_comm k
        rw [suspensionMap_at, suspensionMap_at, suspensionObj_dAt, suspensionObj_dAt,
          ← Preadditive.comp_sub, ← Preadditive.sub_comp] at hcomm
        have h1 := congrArg (fun u ↦ eqToHom (suspensionObj_evalAt_eq hω hn X (k + 1)).symm ≫
          (u ≫ eqToHom (suspensionObj_evalAt_eq hω hn Y (k + 1)))) hcomm
        dsimp only [ofSuspensionAt] at h1 ⊢
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
          Preadditive.comp_neg, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, eqToHom_trans, Category.comp_id] at h1 ⊢
        exact h1)

end OfSuspension

variable {A : Type u} [Category.{v} A] [Preadditive A]
  (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor) {n : ℕ} [NeZero n]

/-- A diagonal homotopy `h : Homotopy f g` induces a diagonal homotopy between the right-rotated
morphisms `invSuspensionMap e ω hω hn f` and `invSuspensionMap e ω hω hn g`. -/
noncomputable def Homotopy.invSuspension
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization e.functor ω n} {f g : X ⟶ Y} (h : Homotopy f g) :
    Homotopy (invSuspensionMap e ω hω hn f) (invSuspensionMap e ω hω hn g) := by
  let εX := (invSuspensionCompSuspensionIso e ω n hω hn).app X
  let εY := (invSuspensionCompSuspensionIso e ω n hω hn).app Y
  have hf : suspensionMap hω hn (invSuspensionMap e ω hω hn f) = (εX.hom ≫ f) ≫ εY.inv := by
    change (invSuspensionFunctor e ω n hω hn ⋙ suspensionFunctor e.functor ω n hω hn).map f =
      (εX.hom ≫ f) ≫ εY.inv
    rw [Iso.eq_comp_inv]; exact (invSuspensionCompSuspensionIso e ω n hω hn).hom.naturality f
  have hg : suspensionMap hω hn (invSuspensionMap e ω hω hn g) = (εX.hom ≫ g) ≫ εY.inv := by
    change (invSuspensionFunctor e ω n hω hn ⋙ suspensionFunctor e.functor ω n hω hn).map g =
      (εX.hom ≫ g) ≫ εY.inv
    rw [Iso.eq_comp_inv]; exact (invSuspensionCompSuspensionIso e ω n hω hn).hom.naturality g
  exact (hf ▸ hg ▸ (h.compLeft εX.hom).compRight εY.inv :
    Homotopy (suspensionMap hω hn (invSuspensionMap e ω hω hn f))
      (suspensionMap hω hn (invSuspensionMap e ω hω hn g))).ofSuspension hω hn

/-- The right-rotation inverse suspension functor preserves the homotopy relation. -/
theorem isHomotopic_invSuspensionFunctor_map
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization e.functor ω n} {f g : X ⟶ Y} (h : IsHomotopic f g) :
    IsHomotopic ((invSuspensionFunctor e ω n hω hn).map f)
      ((invSuspensionFunctor e ω n hω hn).map g) :=
  h.map (Homotopy.invSuspension e ω hω hn)

variable (n) in
/-- The right-rotation inverse suspension functor carries the null-homotopic ideal into itself. -/
theorem nullHomotopicIdeal_le_comap_invSuspensionFunctor
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    nullHomotopicIdeal e.functor ω n ≤
      (nullHomotopicIdeal e.functor ω n).comap (invSuspensionFunctor e ω n hω hn) := by
  intro X Y f hf; rw [TauCeti.MorphismIdeal.mem_comap_hom, mem_nullHomotopicIdeal_iff]
  have hmap := isHomotopic_invSuspensionFunctor_map e ω hω hn
    ((mem_nullHomotopicIdeal_iff e.functor ω n).1 hf)
  rwa [(invSuspensionFunctor e ω n hω hn).map_zero] at hmap

variable (n) in
/-- The right-rotation inverse suspension endofunctor
`Σ⁻¹ : NFoldHomotopyCategory e.functor ω n ⥤ NFoldHomotopyCategory e.functor ω n` induced on the
homotopy category for even `n`. -/
noncomputable def homotopyInvSuspensionFunctor
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    NFoldHomotopyCategory e.functor ω n ⥤ NFoldHomotopyCategory e.functor ω n :=
  (nullHomotopicIdeal e.functor ω n).map (nullHomotopicIdeal e.functor ω n)
    (invSuspensionFunctor e ω n hω hn)
    (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)

/-- The induced right-rotation inverse suspension endofunctor on `NFoldHomotopyCategory` is
additive. -/
instance instAdditiveHomotopyInvSuspensionFunctor
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    (homotopyInvSuspensionFunctor e ω n hω hn).Additive :=
  TauCeti.MorphismIdeal.map_additive (nullHomotopicIdeal e.functor ω n)
    (nullHomotopicIdeal e.functor ω n) (invSuspensionFunctor e ω n hω hn)
    (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)

/-- The homotopy inverse suspension functor commutes strictly with the quotient functor. -/
theorem homotopyQuotientFunctor_comp_homotopyInvSuspensionFunctor
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    homotopyQuotientFunctor e.functor ω n ⋙ homotopyInvSuspensionFunctor e ω n hω hn =
      invSuspensionFunctor e ω n hω hn ⋙ homotopyQuotientFunctor e.functor ω n :=
  TauCeti.MorphismIdeal.quotientFunctor_comp_map _ _ _ _

/-- On objects of `NFoldFactorization e.functor ω n`, `homotopyInvSuspensionFunctor` acts as
`invSuspensionObj`. -/
theorem homotopyInvSuspensionFunctor_obj
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    (homotopyInvSuspensionFunctor e ω n hω hn).obj
        ((homotopyQuotientFunctor e.functor ω n).obj X) =
      (homotopyQuotientFunctor e.functor ω n).obj (invSuspensionObj e ω hω hn X) :=
  TauCeti.MorphismIdeal.map_obj_quotientFunctor_obj _ _ _ _ X

/-- On morphisms of `NFoldFactorization e.functor ω n`, `homotopyInvSuspensionFunctor` acts as
`invSuspensionMap`. -/
theorem homotopyInvSuspensionFunctor_map
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization e.functor ω n} (f : X ⟶ Y) :
    (homotopyInvSuspensionFunctor e ω n hω hn).map ((homotopyQuotientFunctor e.functor ω n).map f) =
      eqToHom (homotopyInvSuspensionFunctor_obj e ω hω hn X) ≫
        (homotopyQuotientFunctor e.functor ω n).map (invSuspensionMap e ω hω hn f) ≫
        eqToHom (homotopyInvSuspensionFunctor_obj e ω hω hn Y).symm := by
  have h := TauCeti.MorphismIdeal.map_map_quotientFunctor_map
    (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n)
    (invSuspensionFunctor e ω n hω hn)
    (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn) f
  have h1 := congrArg (· ≫ eqToHom (TauCeti.MorphismIdeal.map_obj_quotientFunctor_obj
    (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n)
    (invSuspensionFunctor e ω n hω hn)
    (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn) Y).symm) h
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.assoc] at h1
  exact h1

theorem homotopyUnitObj_eq
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    (homotopyQuotientFunctor e.functor ω n).obj
        ((suspensionFunctor e.functor ω n hω hn ⋙ invSuspensionFunctor e ω n hω hn).obj X) =
      (homotopySuspensionFunctor e.functor ω n hω hn ⋙ homotopyInvSuspensionFunctor e ω n hω hn).obj
        ((homotopyQuotientFunctor e.functor ω n).obj X) :=
  ((homotopyInvSuspensionFunctor_obj e ω hω hn (suspensionObj hω hn X)).symm).trans
    (congrArg (homotopyInvSuspensionFunctor e ω n hω hn).obj
      (homotopySuspensionFunctor_obj hω hn X).symm)

theorem homotopyCounitObj_eq
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    (homotopyInvSuspensionFunctor e ω n hω hn ⋙ homotopySuspensionFunctor e.functor ω n hω hn).obj
        ((homotopyQuotientFunctor e.functor ω n).obj X) =
      (homotopyQuotientFunctor e.functor ω n).obj
        ((invSuspensionFunctor e ω n hω hn ⋙ suspensionFunctor e.functor ω n hω hn).obj X) :=
  (congrArg (homotopySuspensionFunctor e.functor ω n hω hn).obj
    (homotopyInvSuspensionFunctor_obj e ω hω hn X)).trans
    (homotopySuspensionFunctor_obj hω hn (invSuspensionObj e ω hω hn X))

theorem homotopyCompUnitEq
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    (nullHomotopicIdeal e.functor ω n).map (nullHomotopicIdeal e.functor ω n)
        (suspensionFunctor e.functor ω n hω hn ⋙ invSuspensionFunctor e ω n hω hn)
        ((nullHomotopicIdeal e.functor ω n).le_comap_comp
          (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n) _ _
          (nullHomotopicIdeal_le_comap_suspensionFunctor e.functor ω n hω hn)
          (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)) =
      homotopySuspensionFunctor e.functor ω n hω hn ⋙ homotopyInvSuspensionFunctor e ω n hω hn :=
  (nullHomotopicIdeal e.functor ω n).map_comp
    (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n) _ _
    (nullHomotopicIdeal_le_comap_suspensionFunctor e.functor ω n hω hn)
    (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)

theorem homotopyCompCounitEq
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    (nullHomotopicIdeal e.functor ω n).map (nullHomotopicIdeal e.functor ω n)
        (invSuspensionFunctor e ω n hω hn ⋙ suspensionFunctor e.functor ω n hω hn)
        ((nullHomotopicIdeal e.functor ω n).le_comap_comp
          (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n) _ _
          (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)
          (nullHomotopicIdeal_le_comap_suspensionFunctor e.functor ω n hω hn)) =
      homotopyInvSuspensionFunctor e ω n hω hn ⋙ homotopySuspensionFunctor e.functor ω n hω hn :=
  (nullHomotopicIdeal e.functor ω n).map_comp
    (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n) _ _
    (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)
    (nullHomotopicIdeal_le_comap_suspensionFunctor e.functor ω n hω hn)

variable (n) in
/-- The unit natural isomorphism
`𝟭 _ ≅ homotopySuspensionFunctor ⋙ homotopyInvSuspensionFunctor` on
`NFoldHomotopyCategory e.functor ω n`. -/
noncomputable def homotopyIdIsoSuspensionCompInvSuspension
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    𝟭 (NFoldHomotopyCategory e.functor ω n) ≅
      homotopySuspensionFunctor e.functor ω n hω hn ⋙ homotopyInvSuspensionFunctor e ω n hω hn :=
  eqToIso (nullHomotopicIdeal e.functor ω n).map_id.symm ≪≫
    (nullHomotopicIdeal e.functor ω n).mapNatIso (nullHomotopicIdeal e.functor ω n) (by simp)
      ((nullHomotopicIdeal e.functor ω n).le_comap_comp
        (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n) _ _
        (nullHomotopicIdeal_le_comap_suspensionFunctor e.functor ω n hω hn)
        (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn))
      (idIsoSuspensionCompInvSuspension e ω n hω hn) ≪≫
    eqToIso (homotopyCompUnitEq e ω hω hn)

variable (n) in
/-- The counit natural isomorphism
`homotopyInvSuspensionFunctor ⋙ homotopySuspensionFunctor ≅ 𝟭 _` on
`NFoldHomotopyCategory e.functor ω n`. -/
noncomputable def homotopyInvSuspensionCompSuspensionIso
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    homotopyInvSuspensionFunctor e ω n hω hn ⋙ homotopySuspensionFunctor e.functor ω n hω hn ≅
      𝟭 (NFoldHomotopyCategory e.functor ω n) :=
  eqToIso (homotopyCompCounitEq e ω hω hn).symm ≪≫
    (nullHomotopicIdeal e.functor ω n).mapNatIso (nullHomotopicIdeal e.functor ω n)
      ((nullHomotopicIdeal e.functor ω n).le_comap_comp
        (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n) _ _
        (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)
        (nullHomotopicIdeal_le_comap_suspensionFunctor e.functor ω n hω hn)) (by simp)
      (invSuspensionCompSuspensionIso e ω n hω hn) ≪≫
    eqToIso (nullHomotopicIdeal e.functor ω n).map_id

theorem homotopyIdIsoSuspensionCompInvSuspension_hom_app
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    (homotopyIdIsoSuspensionCompInvSuspension e ω n hω hn).hom.app
        ((homotopyQuotientFunctor e.functor ω n).obj X) =
      (homotopyQuotientFunctor e.functor ω n).map
          ((idIsoSuspensionCompInvSuspension e ω n hω hn).hom.app X) ≫
        eqToHom (homotopyUnitObj_eq e ω hω hn X) := by
  have hId : nullHomotopicIdeal e.functor ω n ≤
      (nullHomotopicIdeal e.functor ω n).comap (𝟭 _) := by simp
  have hSSinv := (nullHomotopicIdeal e.functor ω n).le_comap_comp
    (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n) _ _
    (nullHomotopicIdeal_le_comap_suspensionFunctor e.functor ω n hω hn)
    (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)
  have hu := (nullHomotopicIdeal e.functor ω n).mapNatTrans_app_quotientFunctor_obj
    (nullHomotopicIdeal e.functor ω n) hId hSSinv
    (idIsoSuspensionCompInvSuspension e ω n hω hn).hom X
  have hu' : ((nullHomotopicIdeal e.functor ω n).mapNatTrans
      (nullHomotopicIdeal e.functor ω n) hId hSSinv
      (idIsoSuspensionCompInvSuspension e ω n hω hn).hom).app
        ((homotopyQuotientFunctor e.functor ω n).obj X) =
      eqToHom ((nullHomotopicIdeal e.functor ω n).map_obj_quotientFunctor_obj
        (nullHomotopicIdeal e.functor ω n) (𝟭 _) hId X) ≫
        (homotopyQuotientFunctor e.functor ω n).map
          ((idIsoSuspensionCompInvSuspension e ω n hω hn).hom.app X) ≫
        eqToHom ((nullHomotopicIdeal e.functor ω n).map_obj_quotientFunctor_obj
          (nullHomotopicIdeal e.functor ω n) _ hSSinv X).symm := by
    change ((nullHomotopicIdeal e.functor ω n).mapNatTrans _ _ _ _).app
      ((nullHomotopicIdeal e.functor ω n).quotientFunctor.obj X) = _
    rw [← hu]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
  simp only [homotopyIdIsoSuspensionCompInvSuspension, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, TauCeti.MorphismIdeal.mapNatIso_hom, hu', Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]

theorem homotopyInvSuspensionCompSuspensionIso_hom_app
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization e.functor ω n) :
    (homotopyInvSuspensionCompSuspensionIso e ω n hω hn).hom.app
        ((homotopyQuotientFunctor e.functor ω n).obj X) =
      eqToHom (homotopyCounitObj_eq e ω hω hn X) ≫
        (homotopyQuotientFunctor e.functor ω n).map
          ((invSuspensionCompSuspensionIso e ω n hω hn).hom.app X) := by
  have hId : nullHomotopicIdeal e.functor ω n ≤
      (nullHomotopicIdeal e.functor ω n).comap (𝟭 _) := by simp
  have hSinvS := (nullHomotopicIdeal e.functor ω n).le_comap_comp
    (nullHomotopicIdeal e.functor ω n) (nullHomotopicIdeal e.functor ω n) _ _
    (nullHomotopicIdeal_le_comap_invSuspensionFunctor e ω n hω hn)
    (nullHomotopicIdeal_le_comap_suspensionFunctor e.functor ω n hω hn)
  have hc := (nullHomotopicIdeal e.functor ω n).mapNatTrans_app_quotientFunctor_obj
    (nullHomotopicIdeal e.functor ω n) hSinvS hId
    (invSuspensionCompSuspensionIso e ω n hω hn).hom X
  have hc' : ((nullHomotopicIdeal e.functor ω n).mapNatTrans
      (nullHomotopicIdeal e.functor ω n) hSinvS hId
      (invSuspensionCompSuspensionIso e ω n hω hn).hom).app
        ((homotopyQuotientFunctor e.functor ω n).obj X) =
      eqToHom ((nullHomotopicIdeal e.functor ω n).map_obj_quotientFunctor_obj
        (nullHomotopicIdeal e.functor ω n) _ hSinvS X) ≫
        (homotopyQuotientFunctor e.functor ω n).map
          ((invSuspensionCompSuspensionIso e ω n hω hn).hom.app X) ≫
        eqToHom ((nullHomotopicIdeal e.functor ω n).map_obj_quotientFunctor_obj
          (nullHomotopicIdeal e.functor ω n) (𝟭 _) hId X).symm := by
    change ((nullHomotopicIdeal e.functor ω n).mapNatTrans _ _ _ _).app
      ((nullHomotopicIdeal e.functor ω n).quotientFunctor.obj X) = _
    rw [← hc]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
  simp only [homotopyInvSuspensionCompSuspensionIso, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, TauCeti.MorphismIdeal.mapNatIso_hom, hc', Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable (n) in
/-- For an additive autoequivalence `e : A ≌ A` and even `n`, the suspension endofunctor `Σ` and
its right-rotation inverse `Σ⁻¹` induce an autoequivalence of the homotopy category
`NFoldHomotopyCategory e.functor ω n`. -/
noncomputable def homotopySuspensionEquivalence
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    NFoldHomotopyCategory e.functor ω n ≌ NFoldHomotopyCategory e.functor ω n where
  functor := homotopySuspensionFunctor e.functor ω n hω hn
  inverse := homotopyInvSuspensionFunctor e ω n hω hn
  unitIso := homotopyIdIsoSuspensionCompInvSuspension e ω n hω hn
  counitIso := homotopyInvSuspensionCompSuspensionIso e ω n hω hn
  functor_unitIso_comp U := by
    let X : NFoldFactorization e.functor ω n := U.as
    have hU : U = (homotopyQuotientFunctor e.functor ω n).obj X := rfl
    rw [hU, homotopyIdIsoSuspensionCompInvSuspension_hom_app]
    have hcongr : ∀ {V W : NFoldHomotopyCategory e.functor ω n} (hVW : V = W),
        (homotopyInvSuspensionCompSuspensionIso e ω n hω hn).hom.app V =
          eqToHom (congrArg _ hVW) ≫
            (homotopyInvSuspensionCompSuspensionIso e ω n hω hn).hom.app W ≫
            eqToHom hVW.symm := by rintro V W rfl; simp
    rw [hcongr (homotopySuspensionFunctor_obj hω hn X),
      homotopyInvSuspensionCompSuspensionIso_hom_app]
    simp only [Functor.map_comp, eqToHom_map, homotopySuspensionFunctor_map hω hn,
      Category.assoc, eqToHom_trans_assoc]
    have htri :
        suspensionMap hω hn ((idIsoSuspensionCompInvSuspension e ω n hω hn).hom.app X) ≫
          (invSuspensionCompSuspensionIso e ω n hω hn).hom.app (suspensionObj hω hn X) =
        𝟙 (suspensionObj hω hn X) :=
      (suspensionEquivalence e ω n hω hn).functor_unitIso_comp X
    have hcomp := (homotopyQuotientFunctor e.functor ω n).map_comp
      (suspensionMap hω hn ((idIsoSuspensionCompInvSuspension e ω n hω hn).hom.app X))
      ((invSuspensionCompSuspensionIso e ω n hω hn).hom.app (suspensionObj hω hn X))
    rw [htri, (homotopyQuotientFunctor e.functor ω n).map_id (suspensionObj hω hn X)] at hcomp
    change eqToHom (homotopySuspensionFunctor_obj hω hn X) ≫
        (homotopyQuotientFunctor e.functor ω n).map
          (suspensionMap hω hn ((idIsoSuspensionCompInvSuspension e ω n hω hn).hom.app X)) ≫
        eqToHom rfl ≫
        (homotopyQuotientFunctor e.functor ω n).map
          ((invSuspensionCompSuspensionIso e ω n hω hn).hom.app (suspensionObj hω hn X)) ≫
        eqToHom (homotopySuspensionFunctor_obj hω hn X).symm = _
    rw [eqToHom_refl, Category.id_comp, ← Category.assoc
        ((homotopyQuotientFunctor e.functor ω n).map _),
      ← hcomp, Category.id_comp, eqToHom_trans, eqToHom_refl]

@[simp] theorem homotopySuspensionEquivalence_functor
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    (homotopySuspensionEquivalence e ω n hω hn).functor =
      homotopySuspensionFunctor e.functor ω n hω hn := rfl

@[simp] theorem homotopySuspensionEquivalence_inverse
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hn : Even n) :
    (homotopySuspensionEquivalence e ω n hω hn).inverse =
      homotopyInvSuspensionFunctor e ω n hω hn := rfl

end HomotopySuspensionEquivalence

end NFoldFactorization

end Papers.arxiv_2511_21379
