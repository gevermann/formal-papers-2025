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

/-!
# Shift Functor and `θ^s` Functors for `n`-Fold Matrix Factorizations

This module formalizes the natural transformation identities for an autoequivalence
$e : \mathcal{A} \simeq \mathcal{A}$ and a commuting natural transformation
$\omega : \mathrm{Id}_{\mathcal{A}} \to T$ (where $T = e.\mathrm{functor}$), the unsigned cyclic
shift functor $S : \mathrm{Fact}_n(\mathcal{A}, T, \omega) \to \mathrm{Fact}_n(\mathcal{A}, T,
\omega)$, and the canonical functors $\theta^s : \mathcal{A} \to \mathrm{Fact}_n(\mathcal{A},
T, \omega)$ for all $s \in \mathrm{Fin}\ n$.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.omegaInv`: the natural transformation
  $\omega^{(-1)} = \epsilon \circ T^{-1}\omega : T^{-1} \to \mathrm{Id}_{\mathcal{A}}$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.triangle_functor`, `triangle_inverse`,
  `eta_comp_map_omegaInv`, `unitInv_comp_omega`, `map_omega_comp_unitInv_inverse`,
  `omegaInv_comp_counitInv`: the two triangular identities for the adjoint pair $(T^{-1}, T)$ and
  the four key identities for $\omega^{(-1)}$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.shiftObj`, `shiftFunctor`,
  `shiftFunctor_additive`, `shiftCompEvalLastIso`, `shiftPowCompEvalLastIso`: the unsigned cyclic
  shift functor $S$, its additivity, and its evaluation compatibility isomorphisms.
- `Papers.«arxiv-2511.21379».NFoldFactorization.thetaObj`, `thetaFunctor`,
  `thetaFunctor_additive`, `thetaFunctor_d_isIso`: the functors $\theta^s$ for all
  $s : \mathrm{Fin}\ n$, generalizing $\theta^0$ and $\theta^1$.

## Source correspondence

Formalizes Section 4 (equations (4.1)–(4.6), the functors $\theta^s$ and shift functor $S$) of
Yixia Zhang and Panyue Zhou, *Triangulated categories arising from $n$-fold matrix
factorizations* (`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 1427--1501):

- Equations (4.1)–(4.2): `Papers.«arxiv-2511.21379».NFoldFactorization.triangle_functor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.triangle_inverse`.
- Equations (4.3)–(4.6): `Papers.«arxiv-2511.21379».NFoldFactorization.omegaInv`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.eta_comp_map_omegaInv`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.unitInv_comp_omega`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.map_omega_comp_unitInv_inverse`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.omegaInv_comp_counitInv`.
- Functors $\theta^0, \theta^1$ (and general $\theta^s$):
  `Papers.«arxiv-2511.21379».NFoldFactorization.thetaObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.thetaFunctor`.
- Shifted factorization $S(X)$: `Papers.«arxiv-2511.21379».NFoldFactorization.shiftObj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.shiftFunctor`.

## Formalization notes

None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory

namespace NFoldFactorization

/-! ### Internal indexing and differential-composition helpers -/

section Helpers

variable {A : Type u} [Category.{v} A]

private lemma pos_of_neZero (n : ℕ) [NeZero n] : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

/-- Equality congruence for `evalObj` along index equalities. -/
theorem evalObj_eq_of_eq {T : A ⥤ A} {n : ℕ} [NeZero n] (X : Fin n → A) {a b : ℕ}
    (h : a = b) : evalObj T X a = evalObj T X b := congrArg (evalObj T X) h

/-- For `k < n`, `evalObj T X (k + n)` equals `T.obj (X ⟨k, hk⟩)`. -/
theorem evalObj_add_n_of_lt {T : A ⥤ A} {n : ℕ} [NeZero n] (X : Fin n → A)
    {k : ℕ} (hk : k < n) : evalObj T X (k + n) = T.obj (X ⟨k, hk⟩) :=
  (evalObj_add_n T X k).trans (congrArg T.obj (evalObj_of_lt T X hk))

/-- Index congruence for `evalD`. -/
theorem evalD_congr {T : A ⥤ A} {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) {a b : ℕ} (h : a = b) :
    evalD T X d a = eqToHom (by rw [h]) ≫ evalD T X d b ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Starting-index congruence for `compEvalD`. -/
theorem compEvalD_congr_start {T : A ⥤ A} {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) {a b : ℕ} (h : a = b) (m : ℕ) :
    compEvalD T X d a m = eqToHom (by rw [h]) ≫ compEvalD T X d b m ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Length congruence for `compEvalD`. -/
theorem compEvalD_congr_len {T : A ⥤ A} {n : ℕ} [NeZero n] (X : Fin n → A)
    (d : ∀ j : Fin n, X j ⟶ nextObj T X j) (a : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    compEvalD T X d a m₁ = compEvalD T X d a m₂ ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Index congruence for `Hom.at`. -/
theorem hom_at_congr {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) {a b : ℕ} (h : a = b) :
    φ.at a = eqToHom (by rw [h]) ≫ φ.at b ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Express `X.d j` via `evalD T X.obj X.d j.val`. -/
theorem d_eq_evalD {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    (X : NFoldFactorization T ω n) (j : Fin n) :
    X.d j = eqToHom (evalObj_of_lt T X.obj j.isLt).symm ≫ evalD T X.obj X.d j.val ≫
      eqToHom (evalObj_succ_eq_nextObj T X.obj j) := by
  rw [evalD_of_lt T X.obj X.d j.isLt]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
    Category.comp_id]

/-- Rightward step relation for `compEvalD` with `X.d j`. -/
theorem compDAt_step_right {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    (X : NFoldFactorization T ω n) (a m : ℕ) (j : Fin n) (h : a + m = j.val) :
    compEvalD T X.obj X.d a m ≫
        eqToHom ((evalObj_eq_of_eq X.obj h).trans (evalObj_of_lt T X.obj j.isLt)) ≫ X.d j =
      compEvalD T X.obj X.d a (m + 1) ≫
        eqToHom ((evalObj_eq_of_eq X.obj (by omega : a + (m + 1) = j.val + 1)).trans
          (evalObj_succ_eq_nextObj T X.obj j)) := by
  rw [compEvalD_succ, d_eq_evalD, evalD_congr X.obj X.d h]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Leftward step relation for `compEvalD` with `X.d j`. -/
theorem compDAt_step_left {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    (X : NFoldFactorization T ω n) (j : Fin n) (m : ℕ) :
    X.d j ≫ eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
        compEvalD T X.obj X.d (j.val + 1) m =
      eqToHom (evalObj_of_lt T X.obj j.isLt).symm ≫ compEvalD T X.obj X.d j.val (m + 1) ≫
        eqToHom (evalObj_eq_of_eq X.obj (by omega)) := by
  rw [compEvalD_succ_left, d_eq_evalD]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
    Category.comp_id]

/-- Splitting a composite differential along `m = m₁ + m₂`. -/
theorem compDAt_split {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    (X : NFoldFactorization T ω n) (a m₁ m₂ m : ℕ) (hm : m = m₁ + m₂) :
    compEvalD T X.obj X.d a m =
      compEvalD T X.obj X.d a m₁ ≫ compEvalD T X.obj X.d (a + m₁) m₂ ≫
        eqToHom (evalObj_eq_of_eq X.obj (by omega)) := by
  rw [compEvalD_congr_len X.obj X.d a hm, compEvalD_add]
  simp only [Category.assoc, eqToHom_trans]

/-- The `n`-fold composite of differentials starting at `j : Fin n` equals `ω.app (X.obj j)`
modulo the canonical object equalities. -/
theorem compDAt_omega_obj {T : A ⥤ A} {ω : 𝟭 A ⟶ T}
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    {n : ℕ} [NeZero n] (X : NFoldFactorization T ω n) (j : Fin n) :
    eqToHom (evalObj_of_lt T X.obj j.isLt).symm ≫ compEvalD T X.obj X.d j.val n ≫
      eqToHom (evalObj_add_n_of_lt X.obj j.isLt) = ω.app (X.obj j) := by
  have h1 := X.compDAt_n_eq_omega hω j.val
  change compEvalD T X.obj X.d j.val n = ω.app (evalObj T X.obj j.val) ≫ _ at h1
  rw [h1]
  have hnat := ω.naturality (eqToHom (evalObj_of_lt T X.obj j.isLt).symm)
  dsimp only [Functor.id_map] at hnat
  rw [← Category.assoc, ← Category.assoc, hnat, Category.assoc, Category.assoc,
    eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma evalObj_shift_aux {T : A ⥤ A} {n : ℕ} [NeZero n] (X : Fin n → A) (k : ℕ) :
    evalObj T (fun i : Fin n ↦ evalObj T X (i.val + 1)) k = evalObj T X (k + 1) := by
  rw [evalObj_def]
  have hmodlt : k % n < n := Nat.mod_lt k (pos_of_neZero n)
  by_cases h : k % n + 1 < n
  · dsimp only; rw [evalObj_of_lt T X h, evalObj_def]
    have h1 : k + 1 = (k % n + 1) + n * (k / n) := by have := Nat.div_add_mod k n; omega
    have hdiv : (k + 1) / n = k / n := by
      rw [h1, Nat.add_mul_div_left _ _ (pos_of_neZero n), Nat.div_eq_of_lt h, Nat.zero_add]
    have hmod : (k + 1) % n = k % n + 1 := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    have hfin : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (pos_of_neZero n)⟩ : Fin n) =
        ⟨k % n + 1, h⟩ := Fin.ext hmod
    rw [hdiv, hfin]
  · dsimp only
    rw [show k % n + 1 = 0 + n by omega, evalObj_add_n, evalObj_zero, functorPow_obj_comm,
      evalObj_def]
    have h1 : k + 1 = n * (k / n + 1) := by
      have := Nat.div_add_mod k n; rw [Nat.mul_add, Nat.mul_one]; omega
    have hdiv : (k + 1) / n = k / n + 1 := by
      rw [h1, Nat.mul_div_cancel_left _ (pos_of_neZero n)]
    have hmod : (k + 1) % n = 0 := by rw [h1, Nat.mul_mod_right]
    have hfin : (⟨(k + 1) % n, Nat.mod_lt (k + 1) (pos_of_neZero n)⟩ : Fin n) = 0 := Fin.ext hmod
    rw [hdiv, hfin, functorPow_obj_succ]

end Helpers

/-! ### Key identities for `ω^{(-1)}` and an autoequivalence -/

section OmegaInv

variable {A : Type u} [Category.{v} A]

/-- The natural transformation `ω^{(-1)} = ε ∘ T⁻¹ω : T⁻¹ ⟶ 𝟭 A` associated to an autoequivalence
`e : A ≌ A` (with `T = e.functor`, `T⁻¹ = e.inverse`, and counit `ε = e.unitIso.inv` of
`(T⁻¹, T)`) and a natural transformation `ω : 𝟭 A ⟶ e.functor`. -/
def omegaInv (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor) : e.inverse ⟶ 𝟭 A where
  app X := e.inverse.map (ω.app X) ≫ e.unitIso.inv.app X
  naturality X Y f := by
    have hε := e.unitIso.inv.naturality f
    have hωf := ω.naturality f
    dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hε hωf ⊢
    rw [Category.assoc, ← hε, ← Category.assoc, ← e.inverse.map_comp, hωf, e.inverse.map_comp,
      Category.assoc]

theorem omegaInv_app_def (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor) (X : A) :
    (omegaInv e ω).app X = e.inverse.map (ω.app X) ≫ e.unitIso.inv.app X := rfl

/-- First triangular identity for `(T⁻¹, T)`: `η_{T X} ≫ T(ε_X) = 𝟙 (T X)`. -/
@[reassoc]
theorem triangle_functor (e : A ≌ A) (X : A) :
    e.counitIso.inv.app (e.functor.obj X) ≫ e.functor.map (e.unitIso.inv.app X) =
      𝟙 (e.functor.obj X) :=
  e.counitInv_functor_comp X

/-- Second triangular identity for `(T⁻¹, T)`: `T⁻¹(η_X) ≫ ε_{T⁻¹ X} = 𝟙 (T⁻¹ X)`. -/
@[reassoc]
theorem triangle_inverse (e : A ≌ A) (X : A) :
    e.inverse.map (e.counitIso.inv.app X) ≫ e.unitIso.inv.app (e.inverse.obj X) =
      𝟙 (e.inverse.obj X) :=
  e.inverse_counitInv_comp X

/-- Key identity (4.3): `η_X ≫ T(ω^{(-1)}_X) = ω_X`. -/
@[simp, reassoc]
theorem eta_comp_map_omegaInv (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor) (X : A) :
    e.counitIso.inv.app X ≫ e.functor.map ((omegaInv e ω).app X) = ω.app X := by
  rw [omegaInv_app_def, e.functor.map_comp]
  have hnat := e.counitIso.inv.naturality (ω.app X)
  dsimp only [Functor.id_map, Functor.comp_map, Functor.id_obj] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc, triangle_functor, Category.comp_id]

/-- Key identity (4.4): `ε_X ≫ ω_X = ω^{(-1)}_{T X}` when `ω` commutes with `T`. -/
@[reassoc]
theorem unitInv_comp_omega (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (X : A) :
    e.unitIso.inv.app X ≫ ω.app X = (omegaInv e ω).app (e.functor.obj X) := by
  rw [omegaInv_app_def, hω X]
  have hnat := e.unitIso.inv.naturality (ω.app X)
  dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hnat
  exact hnat.symm

/-- Key identity (4.5):
`T⁻¹(ω_{T⁻¹ X}) ≫ ε_{T⁻¹ X} = T⁻¹(T⁻¹(ω_X)) ≫ T⁻¹(ε_X)` when `ω` commutes with `T`. -/
@[reassoc]
theorem map_omega_comp_unitInv_inverse (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (X : A) :
    e.inverse.map (ω.app (e.inverse.obj X)) ≫ e.unitIso.inv.app (e.inverse.obj X) =
      e.inverse.map (e.inverse.map (ω.app X)) ≫ e.inverse.map (e.unitIso.inv.app X) := by
  have h1 : e.unitIso.inv.app (e.inverse.obj X) = e.inverse.map (e.counitIso.hom.app X) := by
    rw [← cancel_epi (e.inverse.map (e.counitIso.inv.app X)), triangle_inverse,
      ← e.inverse.map_comp, e.counitIso.inv_hom_id_app, e.inverse.map_id]; rfl
  rw [h1, ← e.inverse.map_comp, ← e.inverse.map_comp]
  congr 1
  apply e.functor.map_injective
  rw [e.functor.map_comp, e.functor.map_comp, ← hω (e.inverse.obj X)]
  have hnatω := ω.naturality (e.counitIso.hom.app X)
  dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_obj] at hnatω
  have htri : e.functor.map (e.unitIso.inv.app X) = e.counitIso.hom.app (e.functor.obj X) :=
    (e.counit_app_functor X).symm
  have hnatc := e.counitIso.hom.naturality (ω.app X)
  dsimp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj] at hnatc
  rw [htri, hnatc, ← hnatω]

/-- Key identity (4.6): `ω^{(-1)}_X ≫ η_X = ω_{T⁻¹ X}` when `ω` commutes with `T`. -/
@[simp, reassoc]
theorem omegaInv_comp_counitInv (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (X : A) :
    (omegaInv e ω).app X ≫ e.counitIso.inv.app X = ω.app (e.inverse.obj X) := by
  apply e.functor.map_injective
  rw [e.functor.map_comp, ← hω (e.inverse.obj X), ← cancel_epi (e.counitIso.inv.app X),
    ← Category.assoc, eta_comp_map_omegaInv]
  have hnat := ω.naturality (e.counitIso.inv.app X)
  dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_obj] at hnat
  rw [← hnat]

end OmegaInv

/-! ### Unsigned cyclic shift functor `S` -/

section ShiftFunctor

variable {A : Type u} [Category.{v} A]

/-- Canonical identification of `X.evalAt (j + 2)` with `nextObj T (shiftObj X).obj j`. -/
theorem shiftObj_nextObj_eq {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    (X : NFoldFactorization T ω n) (j : Fin n) :
    X.evalAt (j.val + 1 + 1) = nextObj T (fun i : Fin n ↦ X.evalAt (i.val + 1)) j := by
  by_cases h : j.val + 1 < n
  · rw [nextObj_of_lt T (fun i : Fin n ↦ X.evalAt (i.val + 1)) h]
  · rw [nextObj_of_not_lt T (fun i : Fin n ↦ X.evalAt (i.val + 1)) h]
    have hjeq : j.val + 1 = n := by have := j.isLt; omega
    change evalObj T X.obj (j.val + 1 + 1) = T.obj (evalObj T X.obj (0 + 1))
    rw [hjeq, show n + 1 = 1 + n by omega, evalObj_add_n]

/-- The shifted `n`-fold `(A, T)`-factorization `S(X)` sending component `j` to `X.evalAt (j + 1)`
and differential `j` to `X.dAt (j + 1)` up to the canonical object equalities. -/
def shiftObj {T : A ⥤ A} {ω : 𝟭 A ⟶ T}
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    {n : ℕ} [NeZero n] (X : NFoldFactorization T ω n) : NFoldFactorization T ω n where
  obj j := X.evalAt (j.val + 1)
  d j := X.dAt (j.val + 1) ≫ eqToHom (shiftObj_nextObj_eq X j)
  comp_d_eq_omega j := by
    let Y : Fin n → A := fun i ↦ X.evalAt (i.val + 1)
    let dY : ∀ i : Fin n, Y i ⟶ nextObj T Y i := fun i ↦
      X.dAt (i.val + 1) ≫ eqToHom (shiftObj_nextObj_eq X i)
    have heval : ∀ k : ℕ, evalObj T Y k = X.evalAt (k + 1) := evalObj_shift_aux X.obj
    have hdAt : ∀ k : ℕ, evalD T Y dY k =
        eqToHom (heval k) ≫ evalD T X.obj X.d (k + 1) ≫ eqToHom (heval (k + 1)).symm := by
      have haux : ∀ (q r : ℕ) (hr : r < n),
          evalD T Y dY (r + q * n) =
            eqToHom (heval (r + q * n)) ≫ evalD T X.obj X.d (r + q * n + 1) ≫
              eqToHom (heval (r + q * n + 1)).symm := by
        intro q; induction q with
        | zero =>
          intro r hr
          rw [Nat.zero_mul, Nat.add_zero, evalD_of_lt T Y dY hr]
          change eqToHom _ ≫ (evalD T X.obj X.d (r + 1) ≫ eqToHom _) ≫ eqToHom _ = _
          simp only [Category.assoc, eqToHom_trans]
        | succ q ih =>
          intro r hr
          have hidx : r + (q + 1) * n = r + q * n + n := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          rw [evalD_congr Y dY hidx, evalD_add_n T Y dY (r + q * n), ih r hr,
            T.map_comp, T.map_comp, eqToHom_map, eqToHom_map,
            evalD_congr X.obj X.d (show r + (q + 1) * n + 1 = r + q * n + 1 + n by omega),
            evalD_add_n T X.obj X.d (r + q * n + 1)]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      intro k
      have hk : k = k % n + (k / n) * n := by
        rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod k n).symm
      rw [evalD_congr Y dY hk, haux (k / n) (k % n) (Nat.mod_lt k (pos_of_neZero n)),
        evalD_congr X.obj X.d (show k + 1 = k % n + k / n * n + 1 by omega)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hcomp : ∀ (k m : ℕ), compEvalD T Y dY k m =
        eqToHom (heval k) ≫ compEvalD T X.obj X.d (k + 1) m ≫ eqToHom (by
          rw [heval (k + m), show k + m + 1 = k + 1 + m by omega]) := by
      intro k m; induction m with
      | zero => simp
      | succ m ih =>
        rw [compEvalD_succ, ih, hdAt (k + m), compEvalD_succ,
          evalD_congr X.obj X.d (show k + m + 1 = k + 1 + m by omega)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans]
    change nFoldComp T Y dY j = ω.app (Y j)
    have hωX := X.compDAt_n_eq_omega hω (j.val + 1)
    change compEvalD T X.obj X.d (j.val + 1) n = ω.app (evalObj T X.obj (j.val + 1)) ≫ _ at hωX
    rw [nFoldComp_eq_compEvalD, hcomp j.val n, hωX]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans,
      Category.comp_id]; rfl

/-- The unsigned cyclic shift functor `S : NFoldFactorization T ω n ⥤ NFoldFactorization T ω n`. -/
def shiftFunctor (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (n : ℕ) [NeZero n] : NFoldFactorization T ω n ⥤ NFoldFactorization T ω n where
  obj X := shiftObj hω X
  map {X Y} φ :=
    { f := fun j ↦ φ.at (j.val + 1)
      comm := fun j ↦ by
        have hnext : nextMap T (fun i : Fin n ↦ φ.at (i.val + 1)) j =
            eqToHom (shiftObj_nextObj_eq X j).symm ≫ φ.at (j.val + 1 + 1) ≫
              eqToHom (shiftObj_nextObj_eq Y j) := by
          by_cases h : j.val + 1 < n
          · rw [nextMap_of_lt T _ h]
          · rw [nextMap_of_not_lt T _ h]
            have hidx : j.val + 1 + 1 = 1 + n := by have := j.isLt; omega
            rw [hom_at_congr φ hidx, Hom.at_add_n φ 1]
            have h0 : ((0 : Fin n).val + 1) = 1 := rfl
            rw [hom_at_congr φ h0]
            simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
              eqToHom_trans]
        change (X.dAt (j.val + 1) ≫ eqToHom (shiftObj_nextObj_eq X j)) ≫
            nextMap T (fun i ↦ φ.at (i.val + 1)) j =
          φ.at (j.val + 1) ≫ Y.dAt (j.val + 1) ≫ eqToHom (shiftObj_nextObj_eq Y j)
        rw [hnext]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [Hom.dAt_comp_at_assoc] }
  map_id X := hom_ext fun j ↦ Hom.at_id X (j.val + 1)
  map_comp φ ψ := hom_ext fun j ↦ Hom.at_comp φ ψ (j.val + 1)

@[simp]
theorem shiftFunctor_obj_obj (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (n : ℕ) [NeZero n] (X : NFoldFactorization T ω n) (j : Fin n) :
    ((shiftFunctor T ω hω n).obj X).obj j = X.evalAt (j.val + 1) := rfl

@[simp]
theorem shiftFunctor_map_f (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (n : ℕ) [NeZero n] {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (j : Fin n) :
    ((shiftFunctor T ω hω n).map φ).f j = φ.at (j.val + 1) := rfl

/-- The extended objects of `S(X)` are obtained by shifting the index of `X.evalAt` by `1`. -/
@[simp]
theorem shiftFunctor_obj_evalAt (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (n : ℕ) [NeZero n] (X : NFoldFactorization T ω n) (k : ℕ) :
    ((shiftFunctor T ω hω n).obj X).evalAt k = X.evalAt (k + 1) :=
  evalObj_shift_aux X.obj k

/-- The extended morphism components of `S(φ)` agree with `φ.at (k + 1)` up to
`shiftFunctor_obj_evalAt`. -/
theorem shiftFunctor_map_at (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (n : ℕ) [NeZero n] {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k : ℕ) :
    ((shiftFunctor T ω hω n).map φ).at k =
      eqToHom (shiftFunctor_obj_evalAt T ω hω n X k) ≫ φ.at (k + 1) ≫
        eqToHom (shiftFunctor_obj_evalAt T ω hω n Y k).symm := by
  have haux : ∀ (q r : ℕ) (hr : r < n),
      ((shiftFunctor T ω hω n).map φ).at (r + q * n) =
        eqToHom (shiftFunctor_obj_evalAt T ω hω n X (r + q * n)) ≫ φ.at (r + q * n + 1) ≫
          eqToHom (shiftFunctor_obj_evalAt T ω hω n Y (r + q * n)).symm := by
    intro q; induction q with
    | zero =>
      intro r hr
      rw [Nat.zero_mul, Nat.add_zero, Hom.at_of_lt _ hr, shiftFunctor_map_f]; rfl
    | succ q ih =>
      intro r hr
      have hidx : r + (q + 1) * n = r + q * n + n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [hom_at_congr _ hidx, Hom.at_add_n _ (r + q * n), ih r hr,
        T.map_comp, T.map_comp, eqToHom_map, eqToHom_map,
        hom_at_congr φ (show r + (q + 1) * n + 1 = r + q * n + 1 + n by omega),
        Hom.at_add_n φ (r + q * n + 1)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hk : k = k % n + (k / n) * n := by
    rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod k n).symm
  rw [hom_at_congr _ hk, haux (k / n) (k % n) (Nat.mod_lt k (pos_of_neZero n)),
    hom_at_congr φ (show k + 1 = k % n + k / n * n + 1 by omega)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The shift functor `shiftFunctor T ω hω n` is additive when `A` is preadditive and `T` is
additive. -/
instance shiftFunctor_additive [Preadditive A] (T : A ⥤ A) [T.Additive] (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (n : ℕ) [NeZero n] :
    (shiftFunctor T ω hω n).Additive where
  map_add := hom_ext fun j ↦ Hom.at_add _ _ (j.val + 1)

private lemma shiftPow_obj_evalAt (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (n : ℕ) [NeZero n] :
    ∀ (q : ℕ) (X : NFoldFactorization T ω n) (k : ℕ),
      ((functorPow (shiftFunctor T ω hω n) q).obj X).evalAt k = X.evalAt (k + q)
  | 0, _, _ => rfl
  | q + 1, X, k => by
    change ((shiftFunctor T ω hω n).obj ((functorPow (shiftFunctor T ω hω n) q).obj X)).evalAt k =
      X.evalAt (k + (q + 1))
    rw [shiftFunctor_obj_evalAt, shiftPow_obj_evalAt T ω hω n q X (k + 1),
      show k + 1 + q = k + (q + 1) by omega]

private lemma shiftPow_map_at (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (n : ℕ) [NeZero n] :
    ∀ (q : ℕ) {X Y : NFoldFactorization T ω n} (φ : X ⟶ Y) (k : ℕ),
      ((functorPow (shiftFunctor T ω hω n) q).map φ).at k =
        eqToHom (shiftPow_obj_evalAt T ω hω n q X k) ≫ φ.at (k + q) ≫
          eqToHom (shiftPow_obj_evalAt T ω hω n q Y k).symm
  | 0, _, _, φ, k => by change φ.at k = eqToHom rfl ≫ φ.at k ≫ eqToHom rfl; simp
  | q + 1, X, Y, φ, k => by
    change ((shiftFunctor T ω hω n).map ((functorPow (shiftFunctor T ω hω n) q).map φ)).at k = _
    rw [shiftFunctor_map_at, shiftPow_map_at T ω hω n q φ (k + 1),
      hom_at_congr φ (show k + 1 + q = k + (q + 1) by omega)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl

/-- The canonical natural isomorphism `S ⋙ pr^{n-1} ≅ pr^0 ⋙ T`. -/
def shiftCompEvalLastIso (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (n : ℕ) [NeZero n] :
    shiftFunctor T ω hω n ⋙
        eval T ω n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≅
      eval T ω n 0 ⋙ T :=
  NatIso.ofComponents
    (fun X ↦ eqToIso (show X.evalAt (n - 1 + 1) = T.obj (X.obj 0) from
      (evalObj_eq_of_eq X.obj (show n - 1 + 1 = 0 + n by have := pos_of_neZero n; omega)).trans
        ((evalObj_add_n T X.obj 0).trans (congrArg T.obj (evalObj_zero T X.obj)))))
    (fun {X Y} φ ↦ by
      have hX : X.evalAt (n - 1 + 1) = T.obj (X.obj 0) :=
        (evalObj_eq_of_eq X.obj (show n - 1 + 1 = 0 + n by have := pos_of_neZero n; omega)).trans
          ((evalObj_add_n T X.obj 0).trans (congrArg T.obj (evalObj_zero T X.obj)))
      have hY : Y.evalAt (n - 1 + 1) = T.obj (Y.obj 0) :=
        (evalObj_eq_of_eq Y.obj (show n - 1 + 1 = 0 + n by have := pos_of_neZero n; omega)).trans
          ((evalObj_add_n T Y.obj 0).trans (congrArg T.obj (evalObj_zero T Y.obj)))
      change φ.at (n - 1 + 1) ≫ eqToHom hY = eqToHom hX ≫ T.map (φ.f 0)
      have h0 : φ.at 0 = eqToHom (evalObj_zero T X.obj) ≫ φ.f 0 ≫
          eqToHom (evalObj_zero T Y.obj).symm := Hom.at_of_lt φ (pos_of_neZero n)
      rw [hom_at_congr φ (show n - 1 + 1 = 0 + n by have := pos_of_neZero n; omega),
        Hom.at_add_n φ 0, h0]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, eqToHom_trans, Category.comp_id])

/-- For any `s` with `1 ≤ s` and `s < n`, the canonical natural isomorphism
`S^s ⋙ pr^{n-1} ≅ pr^{s-1} ⋙ T`. -/
def shiftPowCompEvalLastIso (T : A ⥤ A) (ω : 𝟭 A ⟶ T)
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (n : ℕ) [NeZero n]
    (s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) :
    functorPow (shiftFunctor T ω hω n) s ⋙
        eval T ω n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≅
      eval T ω n ⟨s - 1, by omega⟩ ⋙ T :=
  NatIso.ofComponents
    (fun X ↦ eqToIso (by
      have hlt : n - 1 < n := Nat.sub_lt (pos_of_neZero n) Nat.one_pos
      change ((functorPow (shiftFunctor T ω hω n) s).obj X).obj ⟨n - 1, hlt⟩ =
        T.obj (X.obj ⟨s - 1, by omega⟩)
      rw [← evalObj_of_lt T ((functorPow (shiftFunctor T ω hω n) s).obj X).obj hlt]
      change ((functorPow (shiftFunctor T ω hω n) s).obj X).evalAt (n - 1) = _
      rw [shiftPow_obj_evalAt T ω hω n s X (n - 1)]
      exact (evalObj_eq_of_eq X.obj (show n - 1 + s = (s - 1) + n by omega)).trans
        (evalObj_add_n_of_lt X.obj (by omega))))
    (fun {X Y} φ ↦ by
      have hlt : n - 1 < n := Nat.sub_lt (pos_of_neZero n) Nat.one_pos
      have hX : ((functorPow (shiftFunctor T ω hω n) s).obj X).obj ⟨n - 1, hlt⟩ =
          T.obj (X.obj ⟨s - 1, by omega⟩) := by
        rw [← evalObj_of_lt T ((functorPow (shiftFunctor T ω hω n) s).obj X).obj hlt]
        change ((functorPow (shiftFunctor T ω hω n) s).obj X).evalAt (n - 1) = _
        rw [shiftPow_obj_evalAt T ω hω n s X (n - 1)]
        exact (evalObj_eq_of_eq X.obj (show n - 1 + s = (s - 1) + n by omega)).trans
          (evalObj_add_n_of_lt X.obj (by omega))
      have hY : ((functorPow (shiftFunctor T ω hω n) s).obj Y).obj ⟨n - 1, hlt⟩ =
          T.obj (Y.obj ⟨s - 1, by omega⟩) := by
        rw [← evalObj_of_lt T ((functorPow (shiftFunctor T ω hω n) s).obj Y).obj hlt]
        change ((functorPow (shiftFunctor T ω hω n) s).obj Y).evalAt (n - 1) = _
        rw [shiftPow_obj_evalAt T ω hω n s Y (n - 1)]
        exact (evalObj_eq_of_eq Y.obj (show n - 1 + s = (s - 1) + n by omega)).trans
          (evalObj_add_n_of_lt Y.obj (by omega))
      change ((functorPow (shiftFunctor T ω hω n) s).map φ).f ⟨n - 1, hlt⟩ ≫ eqToHom hY =
        eqToHom hX ≫ T.map (φ.f ⟨s - 1, by omega⟩)
      have hf := Hom.at_of_lt ((functorPow (shiftFunctor T ω hω n) s).map φ) hlt
      have hf' : ((functorPow (shiftFunctor T ω hω n) s).map φ).f ⟨n - 1, hlt⟩ =
          eqToHom (evalObj_of_lt T _ hlt).symm ≫
            ((functorPow (shiftFunctor T ω hω n) s).map φ).at (n - 1) ≫
            eqToHom (evalObj_of_lt T _ hlt) := by
        rw [hf]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          eqToHom_trans, Category.comp_id]
      rw [hf', shiftPow_map_at T ω hω n s φ (n - 1),
        hom_at_congr φ (show n - 1 + s = (s - 1) + n by omega), Hom.at_add_n φ (s - 1),
        Hom.at_of_lt φ (show s - 1 < n by omega)]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, eqToHom_trans, Category.comp_id])

end ShiftFunctor

/-! ### Functors `θ^s` for all `s : Fin n` -/

section ThetaFunctor

variable {A : Type u} [Category.{v} A]

/-- Component object family `j ↦ if j < s then T⁻¹ C else C` for `θ^s(C)`. -/
def thetaObjFamily (e : A ≌ A) {n : ℕ} (s : Fin n) (C : A) (j : Fin n) : A :=
  if j.val < s.val then e.inverse.obj C else C

theorem thetaObjFamily_of_lt (e : A ≌ A) {n : ℕ} (s : Fin n) (C : A) {j : Fin n}
    (h : j.val < s.val) : thetaObjFamily e s C j = e.inverse.obj C := ite_eq_left h

theorem thetaObjFamily_of_ge (e : A ≌ A) {n : ℕ} (s : Fin n) (C : A) {j : Fin n}
    (h : ¬ j.val < s.val) : thetaObjFamily e s C j = C := ite_eq_right h

theorem thetaObjFamily_zero_eq (e : A ≌ A) {n : ℕ} [NeZero n] (C : A) (j : Fin n) :
    thetaObjFamily e 0 C j = C := ite_eq_right (Nat.not_lt_zero _)

/-- Component differential family for `θ^s(C)`. -/
def thetaDiff (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor) {n : ℕ} [NeZero n]
    (s : Fin n) (C : A) (j : Fin n) :
    thetaObjFamily e s C j ⟶ nextObj e.functor (thetaObjFamily e s C) j :=
  if hj : j.val + 1 < n then
    if h1 : j.val + 1 < s.val then
      eqToHom (thetaObjFamily_of_lt e s C (by omega)) ≫ 𝟙 (e.inverse.obj C) ≫
        eqToHom ((nextObj_of_lt e.functor _ hj).trans (thetaObjFamily_of_lt e s C h1)).symm
    else if h2 : j.val + 1 = s.val then
      eqToHom (thetaObjFamily_of_lt e s C (by omega)) ≫ (omegaInv e ω).app C ≫
        eqToHom ((nextObj_of_lt e.functor _ hj).trans (thetaObjFamily_of_ge e s C (by omega))).symm
    else
      eqToHom (thetaObjFamily_of_ge e s C (by omega)) ≫ 𝟙 C ≫
        eqToHom ((nextObj_of_lt e.functor _ hj).trans (thetaObjFamily_of_ge e s C (by omega))).symm
  else
    if hs : 0 < s.val then
      eqToHom (thetaObjFamily_of_ge e s C (by have := j.isLt; have := s.isLt; omega)) ≫
        e.counitIso.inv.app C ≫
        eqToHom ((nextObj_of_not_lt e.functor _ hj).trans
          (congrArg e.functor.obj (thetaObjFamily_of_lt e s C hs))).symm
    else
      eqToHom (thetaObjFamily_of_ge e s C (by omega)) ≫ ω.app C ≫
        eqToHom ((nextObj_of_not_lt e.functor _ hj).trans
          (congrArg e.functor.obj (thetaObjFamily_of_ge e s C (by omega)))).symm

theorem thetaDiff_def (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor) {n : ℕ} [NeZero n]
    (s : Fin n) (C : A) (j : Fin n) :
    thetaDiff e ω s C j =
      if hj : j.val + 1 < n then
        if h1 : j.val + 1 < s.val then
          eqToHom (thetaObjFamily_of_lt e s C (by omega)) ≫ 𝟙 (e.inverse.obj C) ≫
            eqToHom ((nextObj_of_lt e.functor _ hj).trans (thetaObjFamily_of_lt e s C h1)).symm
        else if h2 : j.val + 1 = s.val then
          eqToHom (thetaObjFamily_of_lt e s C (by omega)) ≫ (omegaInv e ω).app C ≫
            eqToHom ((nextObj_of_lt e.functor _ hj).trans
              (thetaObjFamily_of_ge e s C (by omega))).symm
        else
          eqToHom (thetaObjFamily_of_ge e s C (by omega)) ≫ 𝟙 C ≫
            eqToHom ((nextObj_of_lt e.functor _ hj).trans
              (thetaObjFamily_of_ge e s C (by omega))).symm
      else
        if hs : 0 < s.val then
          eqToHom (thetaObjFamily_of_ge e s C (by have := j.isLt; have := s.isLt; omega)) ≫
            e.counitIso.inv.app C ≫
            eqToHom ((nextObj_of_not_lt e.functor _ hj).trans
              (congrArg e.functor.obj (thetaObjFamily_of_lt e s C hs))).symm
        else
          eqToHom (thetaObjFamily_of_ge e s C (by omega)) ≫ ω.app C ≫
            eqToHom ((nextObj_of_not_lt e.functor _ hj).trans
              (congrArg e.functor.obj (thetaObjFamily_of_ge e s C (by omega)))).symm :=
  rfl

private lemma compEvalD_theta_zero (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    {n : ℕ} [NeZero n] (C : A) (j : Fin n) :
    nFoldComp e.functor (thetaObjFamily e 0 C) (thetaDiff e ω 0 C) j =
      ω.app (thetaObjFamily e 0 C j) := by
  have hobj_lt : ∀ {k : ℕ} (hk : k < n), evalObj e.functor (thetaObjFamily e 0 C) k = C :=
    fun hk ↦ (evalObj_of_lt e.functor _ hk).trans (thetaObjFamily_zero_eq e C _)
  have hobj_add : ∀ {k : ℕ} (hk : k < n),
      evalObj e.functor (thetaObjFamily e 0 C) (k + n) = e.functor.obj C :=
    fun {k} hk ↦ (evalObj_add_n e.functor _ k).trans (congrArg e.functor.obj (hobj_lt hk))
  have hd_lt : ∀ {k : ℕ} (hk : k + 1 < n),
      evalD e.functor (thetaObjFamily e 0 C) (thetaDiff e ω 0 C) k =
        eqToHom (hobj_lt (by omega)) ≫ 𝟙 C ≫ eqToHom (hobj_lt hk).symm := fun {k} hk ↦ by
    rw [evalD_of_lt e.functor _ _ (by omega)]; unfold thetaDiff
    rw [dite_eq_left hk, dite_eq_right (show ¬ k + 1 < (0 : Fin n).val from Nat.not_lt_zero _),
      dite_eq_right (show ¬ k + 1 = (0 : Fin n).val by change ¬ k + 1 = 0; omega)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hd_last : evalD e.functor (thetaObjFamily e 0 C) (thetaDiff e ω 0 C) (n - 1) =
      eqToHom (hobj_lt (Nat.sub_lt (pos_of_neZero n) Nat.one_pos)) ≫ ω.app C ≫
        eqToHom ((evalObj_eq_of_eq _ (show n - 1 + 1 = 0 + n by
          have := pos_of_neZero n; omega)).trans (hobj_add (pos_of_neZero n))).symm := by
    rw [evalD_of_lt e.functor _ _ (Nat.sub_lt (pos_of_neZero n) Nat.one_pos)]; unfold thetaDiff
    rw [dite_eq_right (show ¬ n - 1 + 1 < n by have := pos_of_neZero n; omega),
      dite_eq_right (show ¬ 0 < (0 : Fin n).val from Nat.not_lt_zero _)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hrun : ∀ (k m : ℕ) (hkm : k + m < n),
      compEvalD e.functor (thetaObjFamily e 0 C) (thetaDiff e ω 0 C) k m =
        eqToHom (hobj_lt (by omega)) ≫ 𝟙 C ≫ eqToHom (hobj_lt hkm).symm := by
    intro k m; induction m with
    | zero => intro hkm; simp
    | succ m ih =>
      intro hkm
      rw [compEvalD_succ, ih (by omega), hd_lt (by omega)]
      simp only [Category.id_comp, eqToHom_trans]
  have htop : compEvalD e.functor (thetaObjFamily e 0 C) (thetaDiff e ω 0 C) n j.val =
      eqToHom ((evalObj_eq_of_eq _ (show n = 0 + n by omega)).trans (hobj_add (pos_of_neZero n))) ≫
        𝟙 (e.functor.obj C) ≫
        eqToHom ((evalObj_eq_of_eq _ (show n + j.val = j.val + n by omega)).trans
          (hobj_add j.isLt)).symm := by
    rw [compEvalD_congr_start _ _ (show n = 0 + n by omega), compEvalD_add_n,
      hrun 0 j.val (by simp), e.functor.map_comp, e.functor.map_comp,
      e.functor.map_id, eqToHom_map, eqToHom_map]
    simp only [Category.id_comp, eqToHom_trans]
  rw [nFoldComp_eq_compEvalD,
    compEvalD_congr_len _ _ j.val (show n = (n - 1 - j.val) + (1 + j.val) by
      have := j.isLt; omega),
    compEvalD_add, compEvalD_add, compEvalD_one,
    hrun j.val (n - 1 - j.val) (by have := j.isLt; omega),
    evalD_congr _ _ (show j.val + (n - 1 - j.val) = n - 1 by have := j.isLt; omega), hd_last,
    compEvalD_congr_start _ _ (show j.val + (n - 1 - j.val) + 1 = n by have := j.isLt; omega),
    htop]
  simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hnat := ω.naturality (eqToHom (thetaObjFamily_zero_eq e C j))
  dsimp only [Functor.id_map] at hnat
  rw [← Category.assoc, hnat, Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

private lemma compEvalD_theta_pos (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    {n : ℕ} [NeZero n] (s : Fin n) (hs : 0 < s.val) (C : A) (j : Fin n) :
    nFoldComp e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) j =
      ω.app (thetaObjFamily e s C j) := by
  have hlt_obj : ∀ {k : ℕ} (hk : k < s.val),
      evalObj e.functor (thetaObjFamily e s C) k = e.inverse.obj C :=
    fun {k} hk ↦ (evalObj_of_lt e.functor _ (lt_trans hk s.isLt)).trans
      (thetaObjFamily_of_lt e s C (j := ⟨k, lt_trans hk s.isLt⟩) hk)
  have hge_obj : ∀ {k : ℕ} (hk1 : s.val ≤ k) (hk2 : k < n),
      evalObj e.functor (thetaObjFamily e s C) k = C :=
    fun {k} hk1 hk2 ↦ (evalObj_of_lt e.functor _ hk2).trans
      (thetaObjFamily_of_ge e s C (j := ⟨k, hk2⟩) (by dsimp; omega))
  have hlt_n_obj : ∀ {k : ℕ} (hk : k < s.val),
      evalObj e.functor (thetaObjFamily e s C) (k + n) = e.functor.obj (e.inverse.obj C) :=
    fun {k} hk ↦ (evalObj_add_n e.functor _ k).trans (congrArg e.functor.obj (hlt_obj hk))
  have hge_n_obj : ∀ {k : ℕ} (hk1 : s.val ≤ k) (hk2 : k < n),
      evalObj e.functor (thetaObjFamily e s C) (k + n) = e.functor.obj C :=
    fun {k} hk1 hk2 ↦ (evalObj_add_n e.functor _ k).trans (congrArg e.functor.obj (hge_obj hk1 hk2))
  have hd_lt_s : ∀ {k : ℕ} (hk : k + 1 < s.val),
      evalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) k =
        eqToHom (hlt_obj (by omega)) ≫ 𝟙 (e.inverse.obj C) ≫ eqToHom (hlt_obj hk).symm :=
    fun {k} hk ↦ by
      rw [evalD_of_lt e.functor _ _ (by have := s.isLt; omega)]; unfold thetaDiff
      rw [dite_eq_left (lt_trans hk s.isLt), dite_eq_left hk]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hd_eq_s : evalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) (s.val - 1) =
      eqToHom (hlt_obj (by omega)) ≫ (omegaInv e ω).app C ≫
        eqToHom (hge_obj (by omega) (by have := s.isLt; omega)).symm := by
    rw [evalD_of_lt e.functor _ _ (by have := s.isLt; omega)]; unfold thetaDiff
    rw [dite_eq_left (show s.val - 1 + 1 < n by have := s.isLt; omega),
      dite_eq_right (show ¬ s.val - 1 + 1 < s.val by omega),
      dite_eq_left (show s.val - 1 + 1 = s.val by omega)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hd_ge_s : ∀ {k : ℕ} (hk1 : s.val ≤ k) (hk2 : k + 1 < n),
      evalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) k =
        eqToHom (hge_obj hk1 (by omega)) ≫ 𝟙 C ≫ eqToHom (hge_obj (by omega) hk2).symm :=
    fun {k} hk1 hk2 ↦ by
      rw [evalD_of_lt e.functor _ _ (by omega)]; unfold thetaDiff
      rw [dite_eq_left hk2, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hd_last : evalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) (n - 1) =
      eqToHom (hge_obj (by have := s.isLt; omega) (Nat.sub_lt (pos_of_neZero n) Nat.one_pos)) ≫
        e.counitIso.inv.app C ≫
        eqToHom ((evalObj_eq_of_eq _ (show n - 1 + 1 = 0 + n by
          have := pos_of_neZero n; omega)).trans (hlt_n_obj hs)).symm := by
    rw [evalD_of_lt e.functor _ _ (Nat.sub_lt (pos_of_neZero n) Nat.one_pos)]; unfold thetaDiff
    rw [dite_eq_right (show ¬ n - 1 + 1 < n by have := pos_of_neZero n; omega), dite_eq_left hs]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hrun_lt : ∀ (k m : ℕ) (hkm : k + m < s.val),
      compEvalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) k m =
        eqToHom (hlt_obj (by omega)) ≫ 𝟙 (e.inverse.obj C) ≫ eqToHom (hlt_obj hkm).symm := by
    intro k m; induction m with
    | zero => intro hkm; simp
    | succ m ih =>
      intro hkm; rw [compEvalD_succ, ih (by omega), hd_lt_s (by omega)]
      simp only [Category.id_comp, eqToHom_trans]
  have hrun_ge : ∀ (k m : ℕ) (hk1 : s.val ≤ k) (hkm : k + m < n),
      compEvalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) k m =
        eqToHom (hge_obj hk1 (by omega)) ≫ 𝟙 C ≫
          eqToHom (hge_obj (by omega) hkm).symm := by
    intro k m; induction m with
    | zero => intro hk1 hkm; simp
    | succ m ih =>
      intro hk1 hkm; rw [compEvalD_succ, ih hk1 (by omega), hd_ge_s (by omega) (by omega)]
      simp only [Category.id_comp, eqToHom_trans]
  by_cases hj : j.val < s.val
  · have hrun_top : compEvalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) n j.val =
        eqToHom ((evalObj_eq_of_eq _ (show n = 0 + n by omega)).trans (hlt_n_obj hs)) ≫
          𝟙 (e.functor.obj (e.inverse.obj C)) ≫
          eqToHom ((evalObj_eq_of_eq _ (show n + j.val = j.val + n by omega)).trans
            (hlt_n_obj hj)).symm := by
      rw [compEvalD_congr_start _ _ (show n = 0 + n by omega), compEvalD_add_n,
        hrun_lt 0 j.val (by omega), e.functor.map_comp, e.functor.map_comp, e.functor.map_id,
        eqToHom_map, eqToHom_map]
      simp only [Category.id_comp, eqToHom_trans]
    rw [nFoldComp_eq_compEvalD,
      compEvalD_congr_len _ _ j.val (show n = (s.val - 1 - j.val) +
        (1 + ((n - 1 - s.val) + (1 + j.val))) by have := s.isLt; omega),
      compEvalD_add, compEvalD_add, compEvalD_add, compEvalD_add, compEvalD_one, compEvalD_one,
      hrun_lt j.val (s.val - 1 - j.val) (by omega),
      evalD_congr _ _ (show j.val + (s.val - 1 - j.val) = s.val - 1 by omega), hd_eq_s,
      compEvalD_congr_start _ _ (show j.val + (s.val - 1 - j.val) + 1 = s.val by omega),
      hrun_ge s.val (n - 1 - s.val) (le_refl _) (by have := s.isLt; omega),
      evalD_congr _ _ (show j.val + (s.val - 1 - j.val) + 1 + (n - 1 - s.val) = n - 1 by
        have := s.isLt; omega), hd_last,
      compEvalD_congr_start _ _ (show j.val + (s.val - 1 - j.val) + 1 + (n - 1 - s.val) + 1 = n by
        have := s.isLt; omega), hrun_top]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, eqToHom_trans]
    rw [omegaInv_comp_counitInv_assoc e ω hω C]
    have hnat := ω.naturality (eqToHom (thetaObjFamily_of_lt e s C hj))
    dsimp only [Functor.id_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  · have hrun_top1 :
        compEvalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) n (s.val - 1) =
        eqToHom ((evalObj_eq_of_eq _ (show n = 0 + n by omega)).trans (hlt_n_obj hs)) ≫
          𝟙 (e.functor.obj (e.inverse.obj C)) ≫
          eqToHom ((evalObj_eq_of_eq _ (show n + (s.val - 1) = (s.val - 1) + n by omega)).trans
            (hlt_n_obj (by omega))).symm := by
      rw [compEvalD_congr_start _ _ (show n = 0 + n by omega), compEvalD_add_n,
        hrun_lt 0 (s.val - 1) (by omega), e.functor.map_comp, e.functor.map_comp, e.functor.map_id,
        eqToHom_map, eqToHom_map]
      simp only [Category.id_comp, eqToHom_trans]
    have hd_eq_s_top :
        evalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C) (n + (s.val - 1)) =
        eqToHom ((evalObj_eq_of_eq _ (show n + (s.val - 1) = (s.val - 1) + n by omega)).trans
          (hlt_n_obj (by omega))) ≫ e.functor.map ((omegaInv e ω).app C) ≫
          eqToHom ((evalObj_eq_of_eq _ (show n + (s.val - 1) + 1 = s.val + n by omega)).trans
            (hge_n_obj (le_refl _) s.isLt)).symm := by
      rw [evalD_congr _ _ (show n + (s.val - 1) = (s.val - 1) + n by omega),
        evalD_add_n, hd_eq_s, e.functor.map_comp, e.functor.map_comp, eqToHom_map, eqToHom_map]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    have hrun_top2 :
        compEvalD e.functor (thetaObjFamily e s C) (thetaDiff e ω s C)
          (n + (s.val - 1) + 1) (j.val - s.val) =
        eqToHom ((evalObj_eq_of_eq _ (show n + (s.val - 1) + 1 = s.val + n by omega)).trans
          (hge_n_obj (le_refl _) s.isLt)) ≫ 𝟙 (e.functor.obj C) ≫
          eqToHom ((evalObj_eq_of_eq _ (show n + (s.val - 1) + 1 + (j.val - s.val) = j.val + n by
            omega)).trans (hge_n_obj (by omega) j.isLt)).symm := by
      rw [compEvalD_congr_start _ _ (show n + (s.val - 1) + 1 = s.val + n by omega),
        compEvalD_add_n, hrun_ge s.val (j.val - s.val) (le_refl _) (by have := j.isLt; omega),
        e.functor.map_comp, e.functor.map_comp, e.functor.map_id, eqToHom_map, eqToHom_map]
      simp only [Category.id_comp, eqToHom_trans]
    rw [nFoldComp_eq_compEvalD,
      compEvalD_congr_len _ _ j.val (show n = (n - 1 - j.val) +
        (1 + ((s.val - 1) + (1 + (j.val - s.val)))) by have := j.isLt; omega),
      compEvalD_add, compEvalD_add, compEvalD_add, compEvalD_add, compEvalD_one, compEvalD_one,
      hrun_ge j.val (n - 1 - j.val) (by omega) (by have := j.isLt; omega),
      evalD_congr _ _ (show j.val + (n - 1 - j.val) = n - 1 by have := j.isLt; omega), hd_last,
      compEvalD_congr_start _ _ (show j.val + (n - 1 - j.val) + 1 = n by have := j.isLt; omega),
      hrun_top1,
      evalD_congr _ _ (show j.val + (n - 1 - j.val) + 1 + (s.val - 1) = n + (s.val - 1) by
        have := j.isLt; omega), hd_eq_s_top,
      compEvalD_congr_start _ _ (show j.val + (n - 1 - j.val) + 1 + (s.val - 1) + 1 =
        n + (s.val - 1) + 1 by have := j.isLt; omega), hrun_top2]
    simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, eqToHom_trans]
    rw [eta_comp_map_omegaInv_assoc e ω C]
    have hnat := ω.naturality (eqToHom (thetaObjFamily_of_ge e s C hj))
    dsimp only [Functor.id_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl,
      Category.comp_id]

/-- The `n`-fold factorization `θ^s(C)` associated to an object `C : A` and an index `s : Fin n`. -/
def thetaObj (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (C : A) : NFoldFactorization e.functor ω n where
  obj := thetaObjFamily e s C
  d := thetaDiff e ω s C
  comp_d_eq_omega j := by
    by_cases hs : 0 < s.val
    · exact compEvalD_theta_pos e ω hω s hs C j
    · have hs0 : s = 0 := Fin.ext (by change s.val = 0; omega)
      subst hs0; exact compEvalD_theta_zero e ω C j

/-- The functor `θ^s : A ⥤ NFoldFactorization e.functor ω n` for any `s : Fin n`. -/
def thetaFunctor (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) : A ⥤ NFoldFactorization e.functor ω n where
  obj C := thetaObj e ω hω n s C
  map {C₁ C₂} f :=
    { f := fun j ↦
        if h : j.val < s.val then
          eqToHom (thetaObjFamily_of_lt e s C₁ h) ≫ e.inverse.map f ≫
            eqToHom (thetaObjFamily_of_lt e s C₂ h).symm
        else
          eqToHom (thetaObjFamily_of_ge e s C₁ h) ≫ f ≫
            eqToHom (thetaObjFamily_of_ge e s C₂ h).symm
      comm := fun j ↦ by
        let m : ∀ i : Fin n, thetaObjFamily e s C₁ i ⟶ thetaObjFamily e s C₂ i := fun i ↦
          if h : i.val < s.val then
            eqToHom (thetaObjFamily_of_lt e s C₁ h) ≫ e.inverse.map f ≫
              eqToHom (thetaObjFamily_of_lt e s C₂ h).symm
          else
            eqToHom (thetaObjFamily_of_ge e s C₁ h) ≫ f ≫
              eqToHom (thetaObjFamily_of_ge e s C₂ h).symm
        change thetaDiff e ω s C₁ j ≫ nextMap e.functor m j = m j ≫ thetaDiff e ω s C₂ j
        by_cases hj : j.val + 1 < n
        · rw [nextMap_of_lt e.functor m hj]; unfold thetaDiff; dsimp only [m]
          rw [dite_eq_left hj, dite_eq_left hj]
          by_cases h1 : j.val + 1 < s.val
          · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left h1,
              dite_eq_left (show j.val < s.val by omega)]
            simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
          · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h1]
            by_cases h2 : j.val + 1 = s.val
            · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_left (show j.val < s.val by omega)]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
                eqToHom_trans]
              have hnat := (omegaInv e ω).naturality f; dsimp only [Functor.id_map] at hnat
              rw [reassoc_of% hnat]
            · rw [dite_eq_right h2, dite_eq_right h2,
                dite_eq_right (show ¬ j.val < s.val by omega)]
              simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        · rw [nextMap_of_not_lt e.functor m hj]; unfold thetaDiff; dsimp only [m]
          rw [dite_eq_right hj, dite_eq_right hj,
            dite_eq_right (show ¬ j.val < s.val by have := j.isLt; have := s.isLt; omega)]
          by_cases hs : 0 < s.val
          · rw [dite_eq_left hs, dite_eq_left hs,
              dite_eq_left (show (0 : Fin n).val < s.val from hs)]
            simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
              eqToHom_refl, Category.id_comp, eqToHom_trans]
            have hnat := e.counitIso.inv.naturality f
            dsimp only [Functor.id_map, Functor.comp_map] at hnat
            rw [← reassoc_of% hnat]
          · rw [dite_eq_right hs, dite_eq_right hs,
              dite_eq_right (show ¬ (0 : Fin n).val < s.val from hs)]
            simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
              eqToHom_refl, Category.id_comp, eqToHom_trans]
            have hnat := ω.naturality f; dsimp only [Functor.id_map] at hnat
            rw [← reassoc_of% hnat] }
  map_id C := hom_ext fun j ↦ by
    change (if h : j.val < s.val then
      eqToHom (thetaObjFamily_of_lt e s C h) ≫ e.inverse.map (𝟙 C) ≫
        eqToHom (thetaObjFamily_of_lt e s C h).symm
      else eqToHom (thetaObjFamily_of_ge e s C h) ≫ 𝟙 C ≫
        eqToHom (thetaObjFamily_of_ge e s C h).symm) = 𝟙 (thetaObjFamily e s C j)
    by_cases h : j.val < s.val
    · rw [dite_eq_left h, e.inverse.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · rw [dite_eq_right h, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {C₁ C₂ C₃} f g := hom_ext fun j ↦ by
    change (if h : j.val < s.val then
        eqToHom (thetaObjFamily_of_lt e s C₁ h) ≫ e.inverse.map (f ≫ g) ≫
          eqToHom (thetaObjFamily_of_lt e s C₃ h).symm
      else eqToHom (thetaObjFamily_of_ge e s C₁ h) ≫ (f ≫ g) ≫
        eqToHom (thetaObjFamily_of_ge e s C₃ h).symm) =
      (if h : j.val < s.val then
        eqToHom (thetaObjFamily_of_lt e s C₁ h) ≫ e.inverse.map f ≫
          eqToHom (thetaObjFamily_of_lt e s C₂ h).symm
      else eqToHom (thetaObjFamily_of_ge e s C₁ h) ≫ f ≫
        eqToHom (thetaObjFamily_of_ge e s C₂ h).symm) ≫
      (if h : j.val < s.val then
        eqToHom (thetaObjFamily_of_lt e s C₂ h) ≫ e.inverse.map g ≫
          eqToHom (thetaObjFamily_of_lt e s C₃ h).symm
      else eqToHom (thetaObjFamily_of_ge e s C₂ h) ≫ g ≫
        eqToHom (thetaObjFamily_of_ge e s C₃ h).symm)
    by_cases h : j.val < s.val
    · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, e.inverse.map_comp]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp]
theorem thetaFunctor_obj_obj_of_lt (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (C : A) {j : Fin n} (h : j.val < s.val) :
    ((thetaFunctor e ω hω n s).obj C).obj j = e.inverse.obj C :=
  thetaObjFamily_of_lt e s C h

@[simp]
theorem thetaFunctor_obj_obj_of_ge (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (C : A) {j : Fin n} (h : ¬ j.val < s.val) :
    ((thetaFunctor e ω hω n s).obj C).obj j = C :=
  thetaObjFamily_of_ge e s C h

theorem thetaFunctor_obj_obj_zero (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (C : A) (j : Fin n) :
    ((thetaFunctor e ω hω n 0).obj C).obj j = C :=
  thetaObjFamily_zero_eq e C j

@[simp]
theorem thetaFunctor_map_f_of_lt (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) {C₁ C₂ : A} (f : C₁ ⟶ C₂) {j : Fin n} (h : j.val < s.val) :
    ((thetaFunctor e ω hω n s).map f).f j =
      eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C₁ h) ≫ e.inverse.map f ≫
        eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C₂ h).symm :=
  dite_eq_left h

@[simp]
theorem thetaFunctor_map_f_of_ge (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) {C₁ C₂ : A} (f : C₁ ⟶ C₂) {j : Fin n} (h : ¬ j.val < s.val) :
    ((thetaFunctor e ω hω n s).map f).f j =
      eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C₁ h) ≫ f ≫
        eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C₂ h).symm :=
  dite_eq_right h

/-- The functor `thetaFunctor e ω hω n s` is additive when `A` is preadditive and `e.functor`
is additive. -/
instance thetaFunctor_additive [Preadditive A] (e : A ≌ A) [e.functor.Additive]
    (ω : 𝟭 A ⟶ e.functor) (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) : (thetaFunctor e ω hω n s).Additive where
  map_add {C₁ C₂} f g := hom_ext fun j ↦ by
    by_cases h : j.val < s.val
    · rw [add_f, thetaFunctor_map_f_of_lt _ _ _ _ _ _ h,
        thetaFunctor_map_f_of_lt _ _ _ _ _ _ h, thetaFunctor_map_f_of_lt _ _ _ _ _ _ h,
        e.inverse.map_add, Preadditive.add_comp, Preadditive.comp_add]
    · rw [add_f, thetaFunctor_map_f_of_ge _ _ _ _ _ _ h,
        thetaFunctor_map_f_of_ge _ _ _ _ _ _ h, thetaFunctor_map_f_of_ge _ _ _ _ _ _ h,
        Preadditive.add_comp, Preadditive.comp_add]

/-- Every differential of `θ^s(C)` at index `j` with `s ≤ j` and `j + 1 < n` is an isomorphism
(in fact, `𝟙 C` up to canonical object equalities). -/
theorem thetaFunctor_d_isIso (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (C : A) {j : Fin n} (hsj : s.val ≤ j.val)
    (hjn : j.val + 1 < n) :
    IsIso (((thetaFunctor e ω hω n s).obj C).d j) := by
  change IsIso (thetaDiff e ω s C j)
  unfold thetaDiff
  rw [dite_eq_left hjn, dite_eq_right (by omega), dite_eq_right (by omega)]
  infer_instance

/-- Forward-propagation lemma along constant-object differential segments of `θ^s(C) ⟶ X`. -/
theorem theta_hom_forward_step (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    {n : ℕ} [NeZero n] (s : Fin n) (C : A) (X : NFoldFactorization e.functor ω n)
    (φ : (thetaObj e ω hω n s C : NFoldFactorization e.functor ω n) ⟶ X) {a : ℕ} :
    ∀ (m : ℕ) (ha : a + m < n) (hconst : ∀ i : ℕ, i < m → a + i + 1 ≠ s.val),
      φ.f ⟨a + m, ha⟩ =
        eqToHom (by
          have ha0 : a < n := Nat.lt_of_le_of_lt (Nat.le_add_right a m) ha
          change thetaObjFamily e s C ⟨a + m, ha⟩ = thetaObjFamily e s C ⟨a, ha0⟩
          by_cases h1 : a < s.val
          · have h2 : a + m < s.val := by
              by_contra hge
              have hlt_s : s.val - 1 - a < m := by omega
              exact hconst (s.val - 1 - a) hlt_s (by omega)
            exact (thetaObjFamily_of_lt e s C (j := ⟨a + m, ha⟩) h2).trans
              (thetaObjFamily_of_lt e s C (j := ⟨a, ha0⟩) h1).symm
          · exact (thetaObjFamily_of_ge e s C (j := ⟨a + m, ha⟩) (by dsimp; omega)).trans
              (thetaObjFamily_of_ge e s C (j := ⟨a, ha0⟩) h1).symm) ≫
        φ.f ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a m) ha⟩ ≫
        eqToHom (evalObj_of_lt e.functor X.obj
          (Nat.lt_of_le_of_lt (Nat.le_add_right a m) ha)).symm ≫
        compEvalD e.functor X.obj X.d a m ≫ eqToHom (evalObj_of_lt e.functor X.obj ha)
  | 0, ha, _ => by
    simp only [Nat.add_zero, compEvalD_zero, Category.id_comp, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
  | m + 1, ha, hconst => by
    have hm' : a + m < n := by omega
    have hlt : a + m + 1 < n := by omega
    have hne : a + m + 1 ≠ s.val := hconst m (Nat.lt_succ_self m)
    have hc := φ.comm ⟨a + m, hm'⟩
    rw [nextMap_of_lt e.functor _ hlt] at hc
    have hsame : thetaObjFamily e s C ⟨a + m, hm'⟩ = thetaObjFamily e s C ⟨a + m + 1, hlt⟩ := by
      by_cases h1 : a + m + 1 < s.val
      · exact (thetaObjFamily_of_lt e s C (j := ⟨a + m, hm'⟩) (by dsimp; omega)).trans
          (thetaObjFamily_of_lt e s C (j := ⟨a + m + 1, hlt⟩) h1).symm
      · exact (thetaObjFamily_of_ge e s C (j := ⟨a + m, hm'⟩) (by dsimp; omega)).trans
          (thetaObjFamily_of_ge e s C (j := ⟨a + m + 1, hlt⟩) h1).symm
    have hd : thetaDiff e ω s C ⟨a + m, hm'⟩ =
        eqToHom (hsame.trans
          (nextObj_of_lt e.functor (thetaObjFamily e s C) (j := ⟨a + m, hm'⟩) hlt).symm) := by
      unfold thetaDiff; rw [dite_eq_left hlt]
      by_cases h1 : a + m + 1 < s.val
      · rw [dite_eq_left h1]; simp only [Category.id_comp, eqToHom_trans]
      · rw [dite_eq_right h1, dite_eq_right hne]; simp only [Category.id_comp, eqToHom_trans]
    change thetaDiff e ω s C ⟨a + m, hm'⟩ ≫ _ = _ at hc
    rw [hd] at hc
    have h1 : φ.f ⟨a + (m + 1), ha⟩ =
        eqToHom hsame.symm ≫ φ.f ⟨a + m, hm'⟩ ≫ X.d ⟨a + m, hm'⟩ ≫
          eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨a + m, hm'⟩) hlt) := by
      have hc' : eqToHom (hsame.trans (nextObj_of_lt e.functor (thetaObjFamily e s C)
            (j := ⟨a + m, hm'⟩) hlt).symm) ≫
          eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C) (j := ⟨a + m, hm'⟩) hlt) ≫
          φ.f ⟨a + m + 1, hlt⟩ ≫
          eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨a + m, hm'⟩) hlt).symm =
          φ.f ⟨a + m, hm'⟩ ≫ X.d ⟨a + m, hm'⟩ := hc
      have ht : ∀ {A₁ A₂ A₃ B : A} (p : A₁ = A₂) (q : A₃ = A₂) (u : A₂ ⟶ B),
          eqToHom (p.trans q.symm) ≫ eqToHom q ≫ u = eqToHom p ≫ u := by
        rintro _ _ _ _ rfl rfl u; simp
      have hc'' : eqToHom hsame ≫ φ.f ⟨a + m + 1, hlt⟩ ≫
          eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨a + m, hm'⟩) hlt).symm =
          φ.f ⟨a + m, hm'⟩ ≫ X.d ⟨a + m, hm'⟩ := (ht hsame _ _).symm.trans hc'
      have h2 := congrArg (fun u ↦
        eqToHom hsame.symm ≫ u ≫ eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨a + m, hm'⟩) hlt))
        hc''
      have ht2 : ∀ {A₁ A₂ B₀ B₁ B₂ : A} (p : A₁ = A₂) (q : B₁ = B₂) (u : A₂ ⟶ B₁)
          (v : A₁ ⟶ B₀) (w : B₀ ⟶ B₂),
          eqToHom p.symm ≫ (eqToHom p ≫ u ≫ eqToHom q) ≫ eqToHom q.symm =
            eqToHom p.symm ≫ (v ≫ w) ≫ eqToHom q.symm →
          u = eqToHom p.symm ≫ v ≫ w ≫ eqToHom q.symm := by
        rintro _ _ _ _ _ rfl rfl u v w h; simpa [Category.assoc] using h
      exact ht2 hsame (nextObj_of_lt e.functor X.obj (j := ⟨a + m, hm'⟩) hlt).symm
        (φ.f ⟨a + m + 1, hlt⟩) _ _ h2
    have ih := theta_hom_forward_step e ω hω s C X φ m hm' (fun i hi ↦ hconst i (by omega))
    have hstep := congrArg (fun u ↦
      u ≫ eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨a + m, hm'⟩) hlt))
      (compDAt_step_right X a m ⟨a + m, hm'⟩ rfl)
    simp only [Category.assoc, eqToHom_trans] at hstep
    rw [h1, ih]
    have hstep'' :
        ∀ (p₁ : thetaObjFamily e s C ⟨a + m + 1, hlt⟩ = thetaObjFamily e s C ⟨a, by omega⟩)
        (p₂ : thetaObjFamily e s C ⟨a + m, hm'⟩ = thetaObjFamily e s C ⟨a, by omega⟩)
        (g : thetaObjFamily e s C ⟨a, by omega⟩ ⟶ X.obj ⟨a, by omega⟩),
        eqToHom hsame.symm ≫ (eqToHom p₂ ≫ g ≫
          eqToHom (evalObj_of_lt e.functor X.obj (by omega : a < n)).symm ≫
          compEvalD e.functor X.obj X.d a m ≫ eqToHom (evalObj_of_lt e.functor X.obj hm')) ≫
          X.d ⟨a + m, hm'⟩ ≫ eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨a + m, hm'⟩) hlt) =
        eqToHom p₁ ≫ g ≫ eqToHom (evalObj_of_lt e.functor X.obj (by omega : a < n)).symm ≫
          compEvalD e.functor X.obj X.d a (m + 1) ≫ eqToHom (evalObj_of_lt e.functor X.obj ha) := by
      intro p₁ p₂ g
      simp only [Category.assoc]
      have hl := congrArg (fun u ↦ eqToHom hsame.symm ≫ eqToHom p₂ ≫ g ≫
        eqToHom (evalObj_of_lt e.functor X.obj (by omega : a < n)).symm ≫ u) hstep
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using hl
    exact hstep'' _ _ _

/-- Backward-propagation lemma along constant-object differential segments of `X ⟶ θ^s(C)`. -/
theorem hom_theta_backward_step (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    {n : ℕ} [NeZero n] (s : Fin n) (C : A) (X : NFoldFactorization e.functor ω n)
    (φ : X ⟶ (thetaObj e ω hω n s C : NFoldFactorization e.functor ω n)) {b : ℕ} (hb : b < n) :
    ∀ (m : ℕ) (hm : m ≤ b) (hconst : ∀ i : ℕ, i < m → b - m + i + 1 ≠ s.val),
      φ.f ⟨b - m, by omega⟩ =
        eqToHom (evalObj_of_lt e.functor X.obj (by omega : b - m < n)).symm ≫
        compEvalD e.functor X.obj X.d (b - m) m ≫
        eqToHom ((evalObj_eq_of_eq X.obj (by omega : b - m + m = b)).trans
          (evalObj_of_lt e.functor X.obj hb)) ≫
        φ.f ⟨b, hb⟩ ≫
        eqToHom (by
          change thetaObjFamily e s C ⟨b, hb⟩ = thetaObjFamily e s C ⟨b - m, by omega⟩
          by_cases h1 : b < s.val
          · exact (thetaObjFamily_of_lt e s C (j := ⟨b, hb⟩) h1).trans
              (thetaObjFamily_of_lt e s C (j := ⟨b - m, by omega⟩) (by dsimp; omega)).symm
          · have h2 : ¬ b - m < s.val := by
              intro hlt
              have hlt' : s.val - 1 - (b - m) < m := by omega
              exact hconst (s.val - 1 - (b - m)) hlt' (by omega)
            exact (thetaObjFamily_of_ge e s C (j := ⟨b, hb⟩) h1).trans
              (thetaObjFamily_of_ge e s C (j := ⟨b - m, by omega⟩) h2).symm)
  | 0, _, _ => by
    simp only [Nat.sub_zero, compEvalD_zero, eqToHom_refl, Category.comp_id,
      Category.id_comp, eqToHom_trans_assoc]
  | m + 1, hm, hconst => by
    have hlt : b - (m + 1) + 1 < n := by omega
    have hne : b - (m + 1) + 1 ≠ s.val := hconst 0 (Nat.zero_lt_succ m)
    have hc := φ.comm ⟨b - (m + 1), by omega⟩
    rw [nextMap_of_lt e.functor _ hlt] at hc
    have hsame : thetaObjFamily e s C ⟨b - (m + 1), by omega⟩ =
        thetaObjFamily e s C ⟨b - (m + 1) + 1, hlt⟩ := by
      by_cases h1 : b - (m + 1) + 1 < s.val
      · exact (thetaObjFamily_of_lt e s C (j := ⟨b - (m + 1), by omega⟩) (by dsimp; omega)).trans
          (thetaObjFamily_of_lt e s C (j := ⟨b - (m + 1) + 1, hlt⟩) h1).symm
      · exact (thetaObjFamily_of_ge e s C (j := ⟨b - (m + 1), by omega⟩) (by dsimp; omega)).trans
          (thetaObjFamily_of_ge e s C (j := ⟨b - (m + 1) + 1, hlt⟩) h1).symm
    have hd : thetaDiff e ω s C ⟨b - (m + 1), by omega⟩ =
        eqToHom (hsame.trans (nextObj_of_lt e.functor (thetaObjFamily e s C)
          (j := ⟨b - (m + 1), by omega⟩) hlt).symm) := by
      unfold thetaDiff; rw [dite_eq_left hlt]
      by_cases h1 : b - (m + 1) + 1 < s.val
      · rw [dite_eq_left h1]; simp only [Category.id_comp, eqToHom_trans]
      · rw [dite_eq_right h1, dite_eq_right hne]; simp only [Category.id_comp, eqToHom_trans]
    change _ = _ ≫ thetaDiff e ω s C ⟨b - (m + 1), by omega⟩ at hc
    rw [hd] at hc
    have hfin : (⟨b - (m + 1) + 1, hlt⟩ : Fin n) = ⟨b - m, by omega⟩ := Fin.ext (by dsimp; omega)
    have h1 : φ.f ⟨b - (m + 1), by omega⟩ =
        X.d ⟨b - (m + 1), by omega⟩ ≫
          eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨b - (m + 1), by omega⟩) hlt) ≫
          eqToHom (congrArg X.obj hfin) ≫
          φ.f ⟨b - m, by omega⟩ ≫
          eqToHom (by
            change thetaObjFamily e s C ⟨b - m, by omega⟩ =
              thetaObjFamily e s C ⟨b - (m + 1), by omega⟩
            exact (congrArg (thetaObjFamily e s C) hfin.symm).trans hsame.symm) := by
      have ht : ∀ {A₁ A₂ A₃ B : A} (p : A₁ = A₂) (q : A₃ = A₂) (u : B ⟶ A₁),
          u ≫ eqToHom (p.trans q.symm) = u ≫ eqToHom p ≫ eqToHom q.symm := by
        rintro _ _ _ _ rfl rfl u; simp
      have hc' : X.d ⟨b - (m + 1), by omega⟩ ≫
          eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨b - (m + 1), by omega⟩) hlt) ≫
          φ.f ⟨b - (m + 1) + 1, hlt⟩ ≫
          eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
            (j := ⟨b - (m + 1), by omega⟩) hlt).symm =
          φ.f ⟨b - (m + 1), by omega⟩ ≫ eqToHom hsame ≫
            eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
              (j := ⟨b - (m + 1), by omega⟩) hlt).symm :=
        hc.trans (ht hsame (nextObj_of_lt e.functor (thetaObjFamily e s C)
          (j := ⟨b - (m + 1), by omega⟩) hlt) _)
      have h2 := congrArg (fun u ↦
        u ≫ eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
          (j := ⟨b - (m + 1), by omega⟩) hlt) ≫ eqToHom hsame.symm) hc'
      have ht_cancel : ∀ {C₁ C₂ C₃ D : A} (p : C₁ = C₂) (q : C₃ = C₂) (u : D ⟶ C₁),
          ((u ≫ eqToHom p ≫ eqToHom q.symm) ≫ eqToHom q ≫ eqToHom p.symm) = u := by
        rintro _ _ _ _ rfl rfl u; simp
      have h2_rhs : (φ.f ⟨b - (m + 1), by omega⟩ ≫ eqToHom hsame ≫
            eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
              (j := ⟨b - (m + 1), by omega⟩) hlt).symm) ≫
            eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
              (j := ⟨b - (m + 1), by omega⟩) hlt) ≫ eqToHom hsame.symm =
          φ.f ⟨b - (m + 1), by omega⟩ :=
        ht_cancel hsame (nextObj_of_lt e.functor (thetaObjFamily e s C)
          (j := ⟨b - (m + 1), by omega⟩) hlt) _
      have ht_cancel2 : ∀ {B₀ B₁ B₂ C₁ C₂ C₃ : A} (p : C₂ = C₁) (q : C₃ = C₁)
          (u₁ : B₀ ⟶ B₁) (u₂ : B₁ ⟶ B₂) (v : B₂ ⟶ C₁),
          ((u₁ ≫ u₂ ≫ v ≫ eqToHom q.symm) ≫ eqToHom q ≫ eqToHom p.symm) =
            u₁ ≫ u₂ ≫ v ≫ eqToHom p.symm := by
        rintro _ _ _ _ _ _ rfl rfl u₁ u₂ v; simp
      have h2_lhs : ((X.d ⟨b - (m + 1), by omega⟩ ≫
            eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨b - (m + 1), by omega⟩) hlt) ≫
            φ.f ⟨b - (m + 1) + 1, hlt⟩ ≫
            eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
              (j := ⟨b - (m + 1), by omega⟩) hlt).symm) ≫
            eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
              (j := ⟨b - (m + 1), by omega⟩) hlt) ≫ eqToHom hsame.symm) =
          X.d ⟨b - (m + 1), by omega⟩ ≫
            eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨b - (m + 1), by omega⟩) hlt) ≫
            φ.f ⟨b - (m + 1) + 1, hlt⟩ ≫ eqToHom hsame.symm :=
        ht_cancel2 hsame (nextObj_of_lt e.functor (thetaObjFamily e s C)
          (j := ⟨b - (m + 1), by omega⟩) hlt) _ _ _
      have hcast : ∀ {j₁ j₂ : Fin n} (h : j₁ = j₂)
          (p₁ : thetaObjFamily e s C j₁ = thetaObjFamily e s C ⟨b - (m + 1), by omega⟩),
          φ.f j₁ ≫ eqToHom p₁ =
          eqToHom (congrArg X.obj h) ≫ φ.f j₂ ≫
            eqToHom ((congrArg (thetaObjFamily e s C) h.symm).trans p₁) := by
        intro j₁ j₂ h p₁; subst h; simp
      have h2_lhs' : ((X.d ⟨b - (m + 1), by omega⟩ ≫
            eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨b - (m + 1), by omega⟩) hlt) ≫
            φ.f ⟨b - (m + 1) + 1, hlt⟩ ≫
            eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
              (j := ⟨b - (m + 1), by omega⟩) hlt).symm) ≫
            eqToHom (nextObj_of_lt e.functor (thetaObjFamily e s C)
              (j := ⟨b - (m + 1), by omega⟩) hlt) ≫ eqToHom hsame.symm) =
          X.d ⟨b - (m + 1), by omega⟩ ≫
            eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨b - (m + 1), by omega⟩) hlt) ≫
            eqToHom (congrArg X.obj hfin) ≫ φ.f ⟨b - m, by omega⟩ ≫
            eqToHom ((congrArg (thetaObjFamily e s C) hfin.symm).trans hsame.symm) := by
        rw [h2_lhs, hcast hfin hsame.symm]
      exact (h2_rhs.symm.trans h2.symm).trans h2_lhs'
    have ih := hom_theta_backward_step e ω hω s C X φ hb m (by omega) (fun i hi ↦ by
      have := hconst (i + 1) (by omega)
      rwa [show b - (m + 1) + (i + 1) + 1 = b - m + i + 1 by omega] at this)
    have hstep := congrArg (fun u ↦
      u ≫ eqToHom ((evalObj_eq_of_eq X.obj (by omega : b - (m + 1) + 1 + m = b)).trans
        (evalObj_of_lt e.functor X.obj hb))) (compDAt_step_left X ⟨b - (m + 1), by omega⟩ m)
    simp only [Category.assoc, eqToHom_trans] at hstep
    rw [h1, ih]
    have hstep'' : ∀ (p₁ : thetaObjFamily e s C ⟨b, hb⟩ =
          thetaObjFamily e s C ⟨b - m, by omega⟩)
        (p₂ : thetaObjFamily e s C ⟨b - m, by omega⟩ =
          thetaObjFamily e s C ⟨b - (m + 1), by omega⟩)
        (p₃ : thetaObjFamily e s C ⟨b, hb⟩ =
          thetaObjFamily e s C ⟨b - (m + 1), by omega⟩)
        (g : X.obj ⟨b, hb⟩ ⟶ thetaObjFamily e s C ⟨b, hb⟩),
        X.d ⟨b - (m + 1), by omega⟩ ≫
          eqToHom (nextObj_of_lt e.functor X.obj (j := ⟨b - (m + 1), by omega⟩) hlt) ≫
          eqToHom (congrArg X.obj hfin) ≫
          (eqToHom (evalObj_of_lt e.functor X.obj (by omega : b - m < n)).symm ≫
            compEvalD e.functor X.obj X.d (b - m) m ≫
            eqToHom ((evalObj_eq_of_eq X.obj (by omega : b - m + m = b)).trans
              (evalObj_of_lt e.functor X.obj hb)) ≫ g ≫ eqToHom p₁) ≫
          eqToHom p₂ =
        eqToHom (evalObj_of_lt e.functor X.obj (by omega : b - (m + 1) < n)).symm ≫
          compEvalD e.functor X.obj X.d (b - (m + 1)) (m + 1) ≫
          eqToHom ((evalObj_eq_of_eq X.obj (by omega : b - (m + 1) + (m + 1) = b)).trans
            (evalObj_of_lt e.functor X.obj hb)) ≫
          g ≫ eqToHom p₃ := by
      intro p₁ p₂ p₃ g
      have hc_start := compEvalD_congr_start X.obj X.d
        (show b - m = b - (m + 1) + 1 by omega) m
      rw [hc_start]
      simp only [Category.assoc]
      have hl := congrArg (fun u ↦ u ≫ g ≫ eqToHom p₃) hstep
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp] using hl
    exact hstep'' _ _ _ _

end ThetaFunctor

end NFoldFactorization

end Papers.arxiv_2511_21379
