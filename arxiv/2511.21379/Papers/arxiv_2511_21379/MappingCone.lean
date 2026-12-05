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

public import Papers.arxiv_2511_21379.Suspension

/-!
# Mapping Cones and Homotopy Invariance for `n`-Fold Matrix Factorizations

This module formalizes the mapping cone $C_f = \Sigma X \oplus Y$ of a morphism
$f : X \to Y$ in $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ for even $n \ge 2$, together with the
canonical cone morphisms $i_f : Y \to C_f$ and $\pi_f : C_f \to \Sigma X$, cone exactness in
$\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$, contractibility of $C_{\mathrm{id}_X}$, $2 \times 2$
block-matrix morphism constructors, and homotopy invariance of mapping cones.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.mappingCone`, `mappingConeEvalAtIso`,
  `evalD_mappingCone`, `compDAt_mappingCone`: the mapping cone $C_f = \Sigma X \oplus Y$ and its
  $2 \times 2$ block differential formulas.
- `Papers.«arxiv-2511.21379».NFoldFactorization.coneInr`, `coneFst`, `coneInr_comp_coneFst`,
  `homotopyCompConeInr`, `homotopyConeFstCompSuspension`,
  `contractingHomotopyMappingConeId`, `isZero_homotopyQuotientFunctor_mappingCone_id`: canonical
  cone morphisms $i_f$ and $\pi_f$, cone exactness in $\mathrm{HFact}_{n}(\mathcal{A}, T, \omega)$,
  and contractibility of $C_{\mathrm{id}_X}$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.mappingConeDesc`, `mappingConeLift`,
  `mappingConeBlock`, `mappingConeMapOfHomotopy`, `mappingConeIsoOfHomotopy`,
  `nonempty_iso_mappingCone_of_isHomotopic`,
  `nonempty_iso_homotopyQuotient_mappingCone_of_isHomotopic`: block constructors and homotopy
  invariance of mapping cones.

## Source correspondence

Formalizes Section 3 (Definition 3.3, canonical morphisms $i_f$ and $\pi_f$, Remark 3.6(2), and
cone-homotopy lemmas used in Theorem 3.7) of Yixia Zhang and Panyue Zhou, *Triangulated categories
arising from $n$-fold matrix factorizations* (`arXiv:2511.21379v1`, `ZZ1126.tex`,
lines 460--561, 774--802, 872--942, 1145--1223):

- Definition 3.3 & $i_f, \pi_f$: `Papers.«arxiv-2511.21379».NFoldFactorization.mappingCone`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.coneInr`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.coneFst`.
- Remark 3.6(2): `Papers.«arxiv-2511.21379».NFoldFactorization.mappingConeIsoOfHomotopy`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.nonempty_iso_mappingCone_of_isHomotopic`,
  `NFoldFactorization.nonempty_iso_homotopyQuotient_mappingCone_of_isHomotopic`.

## Formalization notes

- In Remark 3.6(2) (`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 774--801), the explicit $2 \times 2$
  block matrices for $\lambda : C_{f_1} \to C_{f_2}$ and $\lambda^{-1} : C_{f_2} \to C_{f_1}$
  induced by a homotopy $s = (s^0, \dots, s^{n-1})$ between $f_1$ and $f_2$ are printed with $0$ in
  the bottom-right entry ($\begin{bmatrix} 1 & 0 \\ \pm s^j & 0 \end{bmatrix}$). With $1$ in the
  bottom-right entry ($\begin{bmatrix} 1 & 0 \\ \pm s^j & 1 \end{bmatrix}$), $\lambda$ and
  $\lambda^{-1}$ are mutually inverse isomorphisms $C_{f_1} \cong C_{f_2}$ in
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ compatible with $i_{f_i}$ and $\pi_{f_i}$
  (`mappingConeIsoOfHomotopy`).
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

end PeriodicHelpers

/-! ### Mapping cones and canonical cone morphisms -/

section MappingCone

open Limits

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

private lemma biprod_map_id (X Y : A) : biprod.map (𝟙 X) (𝟙 Y) = 𝟙 (X ⊞ Y) := by
  apply biprod.hom_ext' <;> simp

private lemma biprod_map_comp {X₁ Y₁ X₂ Y₂ X₃ Y₃ : A}
    (f₁ : X₁ ⟶ X₂) (g₁ : Y₁ ⟶ Y₂) (f₂ : X₂ ⟶ X₃) (g₂ : Y₂ ⟶ Y₃) :
    biprod.map f₁ g₁ ≫ biprod.map f₂ g₂ = biprod.map (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply biprod.hom_ext' <;> simp

private lemma biprod_lift_comp {P Q₁ Q₂ R : A} (u : P ⟶ Q₁) (v : P ⟶ Q₂) (g : Q₁ ⊞ Q₂ ⟶ R) :
    biprod.lift u v ≫ g = u ≫ (biprod.inl ≫ g) + v ≫ (biprod.inr ≫ g) := by
  rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← biprod.lift_eq]

private noncomputable def evalObjBiprodIso (P Q : Fin n → A) (k : ℕ) :
    evalObj T (fun j ↦ P j ⊞ Q j) k ≅ evalObj T P k ⊞ evalObj T Q k :=
  (functorPowMapBiprodIso T (k / n)
    (P ⟨k % n, Nat.mod_lt k pos_of_neZero⟩)
    (Q ⟨k % n, Nat.mod_lt k pos_of_neZero⟩)).symm

private lemma evalObjBiprodIso_hom_fst (P Q : Fin n → A) (k : ℕ) :
    (evalObjBiprodIso (T := T) P Q k).hom ≫ biprod.fst =
      (functorPow T (k / n)).map (biprod.fst : P _ ⊞ Q _ ⟶ P _) :=
  functorPowMapBiprodIso_inv_fst T (k / n) _ _

private lemma evalObjBiprodIso_hom_snd (P Q : Fin n → A) (k : ℕ) :
    (evalObjBiprodIso (T := T) P Q k).hom ≫ biprod.snd =
      (functorPow T (k / n)).map (biprod.snd : P _ ⊞ Q _ ⟶ Q _) :=
  functorPowMapBiprodIso_inv_snd T (k / n) _ _

private lemma inl_evalObjBiprodIso_inv (P Q : Fin n → A) (k : ℕ) :
    biprod.inl ≫ (evalObjBiprodIso (T := T) P Q k).inv =
      (functorPow T (k / n)).map (biprod.inl : P _ ⟶ P _ ⊞ Q _) :=
  inl_functorPowMapBiprodIso_hom T (k / n) _ _

private lemma inr_evalObjBiprodIso_inv (P Q : Fin n → A) (k : ℕ) :
    biprod.inr ≫ (evalObjBiprodIso (T := T) P Q k).inv =
      (functorPow T (k / n)).map (biprod.inr : Q _ ⟶ P _ ⊞ Q _) :=
  inr_functorPowMapBiprodIso_hom T (k / n) _ _

private lemma evalObjBiprodIso_of_lt_hom (P Q : Fin n → A) {r : ℕ} (hr : r < n) :
    (evalObjBiprodIso (T := T) P Q r).hom =
      eqToHom (evalObj_of_lt T (fun j ↦ P j ⊞ Q j) hr) ≫
        biprod.map (eqToHom (evalObj_of_lt T P hr).symm) (eqToHom (evalObj_of_lt T Q hr).symm) := by
  apply biprod.hom_ext
  · rw [evalObjBiprodIso_hom_fst, Category.assoc, biprod.map_fst]
    exact evalMap_of_lt T (fun j ↦ (biprod.fst : P j ⊞ Q j ⟶ P j)) hr
  · rw [evalObjBiprodIso_hom_snd, Category.assoc, biprod.map_snd]
    exact evalMap_of_lt T (fun j ↦ (biprod.snd : P j ⊞ Q j ⟶ Q j)) hr

private lemma evalObjBiprodIso_of_lt_inv (P Q : Fin n → A) {r : ℕ} (hr : r < n) :
    (evalObjBiprodIso (T := T) P Q r).inv =
      biprod.map (eqToHom (evalObj_of_lt T P hr)) (eqToHom (evalObj_of_lt T Q hr)) ≫
        eqToHom (evalObj_of_lt T (fun j ↦ P j ⊞ Q j) hr).symm := by
  rw [← cancel_mono (evalObjBiprodIso (T := T) P Q r).hom, Iso.inv_hom_id,
    evalObjBiprodIso_of_lt_hom P Q hr]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    biprod_map_comp, eqToHom_trans, biprod_map_id]

private lemma evalObjBiprodIso_add_n_hom (P Q : Fin n → A) (k : ℕ) :
    (evalObjBiprodIso (T := T) P Q (k + n)).hom =
      eqToHom (evalObj_add_n T (fun j ↦ P j ⊞ Q j) k) ≫
        T.map (evalObjBiprodIso (T := T) P Q k).hom ≫
        (mapBiprodIso T (evalObj T P k) (evalObj T Q k)).inv ≫
        biprod.map (eqToHom (evalObj_add_n T P k).symm) (eqToHom (evalObj_add_n T Q k).symm) := by
  apply biprod.hom_ext
  · rw [evalObjBiprodIso_hom_fst]
    change evalMap T (fun j ↦ (biprod.fst : P j ⊞ Q j ⟶ P j)) (k + n) = _
    rw [evalMap_add_n]
    simp only [Category.assoc, biprod.map_fst, mapBiprodIso_inv_fst_assoc, ← T.map_comp_assoc,
      evalObjBiprodIso_hom_fst]
    rfl
  · rw [evalObjBiprodIso_hom_snd]
    change evalMap T (fun j ↦ (biprod.snd : P j ⊞ Q j ⟶ Q j)) (k + n) = _
    rw [evalMap_add_n]
    simp only [Category.assoc, biprod.map_snd, mapBiprodIso_inv_snd_assoc, ← T.map_comp_assoc,
      evalObjBiprodIso_hom_snd]
    rfl

private lemma nextObjBiprodIso_hom_comp_evalObjBiprodIso_hom (P Q : Fin n → A)
    {r : ℕ} (hr : r < n) :
    (nextObjBiprodIso T P Q ⟨r, hr⟩).hom ≫
      eqToHom (evalObj_succ_eq_nextObj T (fun j ↦ P j ⊞ Q j) ⟨r, hr⟩).symm ≫
      (evalObjBiprodIso (T := T) P Q (r + 1)).hom =
      biprod.map
        (eqToHom (evalObj_succ_eq_nextObj T P ⟨r, hr⟩).symm)
        (eqToHom (evalObj_succ_eq_nextObj T Q ⟨r, hr⟩).symm) := by
  rw [← Iso.eq_inv_comp]
  apply biprod.hom_ext
  · rw [Category.assoc, Category.assoc, biprod.map_fst, nextObjBiprodIso_inv_fst_assoc,
      evalObjBiprodIso_hom_fst]
    change _ ≫ evalMap T (fun i ↦ (biprod.fst : P i ⊞ Q i ⟶ P i)) (r + 1) = _
    by_cases hlt : r + 1 < n
    · rw [nextMap_of_lt T (fun i ↦ (biprod.fst : P i ⊞ Q i ⟶ P i)) hlt,
        evalMap_of_lt T (fun i ↦ (biprod.fst : P i ⊞ Q i ⟶ P i)) hlt]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    · have hrn : r + 1 = 0 + n := by omega
      have hcongr : ∀ {a b : ℕ} (hab : a = b),
          evalMap T (fun i ↦ (biprod.fst : P i ⊞ Q i ⟶ P i)) a =
            eqToHom (by rw [hab]) ≫ evalMap T (fun i ↦ (biprod.fst : P i ⊞ Q i ⟶ P i)) b ≫
              eqToHom (by rw [hab]) := by rintro a b rfl; simp
      rw [nextMap_of_not_lt T (fun i ↦ (biprod.fst : P i ⊞ Q i ⟶ P i)) hlt, hcongr hrn,
        evalMap_add_n, evalMap_of_lt T (fun i ↦ (biprod.fst : P i ⊞ Q i ⟶ P i)) pos_of_neZero,
        fin_map_congr (X := fun i ↦ P i ⊞ Q i) (Y := P) (fun i ↦ biprod.fst)
          (Fin.ext rfl : (⟨0, pos_of_neZero⟩ : Fin n) = 0)]
      simp only [T.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  · rw [Category.assoc, Category.assoc, biprod.map_snd, nextObjBiprodIso_inv_snd_assoc,
      evalObjBiprodIso_hom_snd]
    change _ ≫ evalMap T (fun i ↦ (biprod.snd : P i ⊞ Q i ⟶ Q i)) (r + 1) = _
    by_cases hlt : r + 1 < n
    · rw [nextMap_of_lt T (fun i ↦ (biprod.snd : P i ⊞ Q i ⟶ Q i)) hlt,
        evalMap_of_lt T (fun i ↦ (biprod.snd : P i ⊞ Q i ⟶ Q i)) hlt]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    · have hrn : r + 1 = 0 + n := by omega
      have hcongr : ∀ {a b : ℕ} (hab : a = b),
          evalMap T (fun i ↦ (biprod.snd : P i ⊞ Q i ⟶ Q i)) a =
            eqToHom (by rw [hab]) ≫ evalMap T (fun i ↦ (biprod.snd : P i ⊞ Q i ⟶ Q i)) b ≫
              eqToHom (by rw [hab]) := by rintro a b rfl; simp
      rw [nextMap_of_not_lt T (fun i ↦ (biprod.snd : P i ⊞ Q i ⟶ Q i)) hlt, hcongr hrn,
        evalMap_add_n, evalMap_of_lt T (fun i ↦ (biprod.snd : P i ⊞ Q i ⟶ Q i)) pos_of_neZero,
        fin_map_congr (X := fun i ↦ P i ⊞ Q i) (Y := Q) (fun i ↦ biprod.snd)
          (Fin.ext rfl : (⟨0, pos_of_neZero⟩ : Fin n) = 0)]
      simp only [T.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private noncomputable def mappingConeD
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    (suspensionObj hω hn X).obj j ⊞ Y.obj j ⟶
      nextObj T (fun i ↦ (suspensionObj hω hn X).obj i ⊞ Y.obj i) j :=
  biprod.desc (biprod.lift ((suspensionObj hω hn X).d j) (nextMap T f.f j))
    (biprod.lift 0 (Y.d j)) ≫ (nextObjBiprodIso T (suspensionObj hω hn X).obj Y.obj j).hom

private lemma evalD_mappingConeD
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).inv ≫
      evalD T (fun j ↦ (suspensionObj hω hn X).obj j ⊞ Y.obj j) (mappingConeD hω hn f) k ≫
      (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + 1)).hom =
      biprod.desc (biprod.lift ((suspensionObj hω hn X).dAt k)
        (eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫ f.at (k + 1)))
        (biprod.lift 0 (Y.dAt k)) := by
  refine nat_induction_mod_div n
    (P := fun k ↦ (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).inv ≫
      evalD T (fun j ↦ (suspensionObj hω hn X).obj j ⊞ Y.obj j) (mappingConeD hω hn f) k ≫
      (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + 1)).hom =
      biprod.desc (biprod.lift ((suspensionObj hω hn X).dAt k)
        (eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫ f.at (k + 1)))
        (biprod.lift 0 (Y.dAt k)))
    (fun r hr ↦ ?_) (fun m ih ↦ ?_) k
  · rw [evalObjBiprodIso_of_lt_inv _ _ hr, evalD_of_lt _ _ _ hr]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    unfold mappingConeD
    rw [Category.assoc, nextObjBiprodIso_hom_comp_evalObjBiprodIso_hom _ _ hr]
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · rw [biprod.inl_map_assoc, biprod.inl_desc_assoc, Category.assoc, Category.assoc,
        biprod.map_fst, Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
        ← Category.assoc _ biprod.fst]
      have hfst : biprod.lift ((suspensionObj hω hn X).d ⟨r, hr⟩)
          (nextMap T f.f ⟨r, hr⟩ : (suspensionObj hω hn X).obj ⟨r, hr⟩ ⟶ nextObj T Y.obj ⟨r, hr⟩) ≫
          biprod.fst = (suspensionObj hω hn X).d ⟨r, hr⟩ := biprod.lift_fst _ _
      rw [hfst]
      exact (evalD_of_lt T (suspensionObj hω hn X).obj (suspensionObj hω hn X).d hr).symm
    · rw [biprod.inl_map_assoc, biprod.inl_desc_assoc, Category.assoc, Category.assoc,
        biprod.map_snd, Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
        ← Category.assoc _ biprod.snd]
      have hsnd : biprod.lift ((suspensionObj hω hn X).d ⟨r, hr⟩)
          (nextMap T f.f ⟨r, hr⟩ : (suspensionObj hω hn X).obj ⟨r, hr⟩ ⟶ nextObj T Y.obj ⟨r, hr⟩) ≫
          biprod.snd = nextMap T f.f ⟨r, hr⟩ := biprod.lift_snd _ _
      rw [hsnd, nextMap_eq_at f ⟨r, hr⟩]
      change eqToHom (evalObj_of_lt T (nextObj T X.obj) hr) ≫
        (eqToHom _ ≫ f.at (r + 1) ≫ eqToHom _) ≫
        eqToHom (evalObj_succ_eq_nextObj T Y.obj ⟨r, hr⟩).symm = _
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl
    · rw [biprod.inr_map_assoc, biprod.inr_desc_assoc, Category.assoc, Category.assoc,
        biprod.map_fst, biprod.lift_fst_assoc, zero_comp, comp_zero, Category.assoc,
        biprod.inr_desc_assoc, biprod.lift_fst]
    · rw [biprod.inr_map_assoc, biprod.inr_desc_assoc, Category.assoc, Category.assoc,
        biprod.map_snd, biprod.lift_snd_assoc, Category.assoc, biprod.inr_desc_assoc,
        biprod.lift_snd]
      exact (evalD_of_lt T Y.obj Y.d hr).symm
  · have hinv : (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (m + n)).inv =
        biprod.map (eqToHom (evalObj_add_n T (suspensionObj hω hn X).obj m))
          (eqToHom (evalObj_add_n T Y.obj m)) ≫
          (mapBiprodIso T ((suspensionObj hω hn X).evalAt m) (Y.evalAt m)).hom ≫
          T.map (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj m).inv ≫
          eqToHom (evalObj_add_n T (fun j ↦ (suspensionObj hω hn X).obj j ⊞ Y.obj j) m).symm := by
      rw [← cancel_mono (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (m + n)).hom,
        Iso.inv_hom_id, evalObjBiprodIso_add_n_hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp, Iso.hom_inv_id_assoc,
        biprod_map_comp, eqToHom_trans, biprod_map_id]
    rw [hinv, evalD_add_n _ _ _ m]
    have hmn : m + n + 1 = m + 1 + n := Nat.add_right_comm m n 1
    have hiso : (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (m + n + 1)).hom =
        eqToHom (by rw [hmn]) ≫
          (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (m + 1 + n)).hom ≫
          biprod.map (eqToHom (by rw [hmn])) (eqToHom (by rw [hmn])) := by
      have hgen : ∀ {a b : ℕ} (hab : a = b),
          (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj a).hom =
            eqToHom (by rw [hab]) ≫
              (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj b).hom ≫
              biprod.map (eqToHom (by rw [hab])) (eqToHom (by rw [hab])) := by
        rintro a b rfl; simp only [eqToHom_refl, Category.id_comp, biprod_map_id, Category.comp_id]
      exact hgen hmn
    rw [hiso, evalObjBiprodIso_add_n_hom _ _ (m + 1)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← T.map_comp_assoc, ih, mapBiprodIso_hom_map_block_assoc, T.map_zero, Iso.hom_inv_id_assoc,
      biprod_map_comp]
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp only [Category.assoc, biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.map_fst,
        biprod.lift_fst_assoc, biprod.lift_fst]
      change _ = evalD T (suspensionObj hω hn X).obj (suspensionObj hω hn X).d (m + n)
      rw [evalD_add_n, eqToHom_trans]
    · simp only [Category.assoc, biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.map_snd,
        biprod.lift_snd_assoc, biprod.lift_snd, T.map_comp, eqToHom_map]
      rw [hom_at_congr_idx f hmn, Hom.at_add_n]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    · simp
    · simp only [Category.assoc, biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.map_snd,
        biprod.lift_snd_assoc, biprod.lift_snd]
      change _ = evalD T Y.obj Y.d (m + n)
      rw [evalD_add_n, eqToHom_trans]

private lemma compEvalD_mappingConeD
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k m : ℕ) :
    (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).inv ≫
      compEvalD T (fun j ↦ (suspensionObj hω hn X).obj j ⊞ Y.obj j) (mappingConeD hω hn f) k m ≫
      (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + m)).hom =
      biprod.desc (biprod.lift ((suspensionObj hω hn X).compDAt k m)
        (if hm : Even m then 0 else eqToHom (suspensionObj_evalAt_eq hω hn X k) ≫ f.at (k + 1) ≫
          Y.compDAt (k + 1) (m - 1) ≫
          eqToHom (by congr 1; have : m ≠ 0 := by rintro rfl; exact hm Even.zero
                      omega))) (biprod.lift 0 (Y.compDAt k m)) := by
  induction m with
  | zero =>
    rw [dite_eq_left Even.zero, compEvalD_zero, Category.id_comp]
    change (evalObjBiprodIso _ _ k).inv ≫ (evalObjBiprodIso _ _ k).hom = _
    rw [Iso.inv_hom_id]; apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
  | succ m ih =>
    rw [compEvalD_succ]
    have hsplit : (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).inv ≫
        (compEvalD T _ (mappingConeD hω hn f) k m ≫ evalD T _ (mappingConeD hω hn f) (k + m)) ≫
        (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + (m + 1))).hom =
      ((evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).inv ≫
        compEvalD T _ (mappingConeD hω hn f) k m ≫
        (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + m)).hom) ≫
      ((evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + m)).inv ≫
        evalD T _ (mappingConeD hω hn f) (k + m) ≫
        (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + (m + 1))).hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hev : (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + m)).inv ≫
        evalD T (fun j ↦ (suspensionObj hω hn X).obj j ⊞ Y.obj j) (mappingConeD hω hn f) (k + m) ≫
        (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + (m + 1))).hom =
        biprod.desc
          (biprod.lift ((suspensionObj hω hn X).dAt (k + m) :
              _ ⟶ (suspensionObj hω hn X).evalAt (k + (m + 1)))
            (eqToHom (suspensionObj_evalAt_eq hω hn X (k + m)) ≫ f.at (k + m + 1) :
              _ ⟶ Y.evalAt (k + (m + 1))))
          (biprod.lift (0 : _ ⟶ (suspensionObj hω hn X).evalAt (k + (m + 1)))
            (Y.dAt (k + m) : _ ⟶ Y.evalAt (k + (m + 1)))) := evalD_mappingConeD hω hn f (k + m)
    rw [hsplit, ih, hev]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, biprod.inl_desc, biprod.lift_desc]
      apply biprod.hom_ext
      · simp only [Preadditive.add_comp, Category.assoc, biprod.lift_fst, comp_zero, add_zero]
        exact (compEvalD_succ T (suspensionObj hω hn X).obj (suspensionObj hω hn X).d k m).symm
      · simp only [Preadditive.add_comp, Category.assoc, biprod.lift_snd]
        refine (congrArg₂ (· + ·) (congrArg (_ ≫ ·) (biprod.lift_snd _ _))
          (congrArg (_ ≫ ·) (biprod.lift_snd _ _))).trans ?_
        by_cases hm : Even m
        · have hsucc : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.2 hm
          rw [dite_eq_left hm, dite_eq_right hsucc, zero_comp, add_zero,
            suspensionObj_compDAt hω hn X k m, hm.neg_one_pow, one_zsmul,
            hom_at_congr_idx f (Nat.add_right_comm k m 1)]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [f.compDAt_comp_at_assoc (k + 1) m]; rfl
        · have hodd : Odd m := Nat.not_even_iff_odd.1 hm
          rw [dite_eq_right hm, dite_eq_left hodd.add_one, suspensionObj_compDAt hω hn X k m,
            hodd.neg_one_pow, neg_one_zsmul, hom_at_congr_idx f (Nat.add_right_comm k m 1)]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            Preadditive.neg_comp, Preadditive.comp_neg]
          rw [f.compDAt_comp_at_assoc (k + 1) m]
          have hm1 : m - 1 + 1 = m := by have : m ≠ 0 := fun h ↦ hm (h ▸ Even.zero); omega
          have hY : Y.compDAt (k + 1) (m - 1) ≫
              eqToHom (by congr 1; omega : Y.evalAt (k + 1 + (m - 1)) = Y.evalAt (k + m)) ≫
              Y.dAt (k + m) = Y.compDAt (k + 1) m ≫ eqToHom (by congr 1; omega) := by
            have hcongr : ∀ {a b : ℕ} (hab : a = b), compEvalD T Y.obj Y.d (k + 1) a =
                compEvalD T Y.obj Y.d (k + 1) b ≫ eqToHom (by rw [hab]) := by rintro a b rfl; simp
            change Y.compDAt (k + 1) (m - 1) ≫ eqToHom _ ≫ evalD T Y.obj Y.d (k + m) = _
            rw [evalD_congr_idx Y.obj Y.d (show k + m = k + 1 + (m - 1) by omega)]
            simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            change compEvalD T Y.obj Y.d (k + 1) (m - 1) ≫ evalD T Y.obj Y.d _ ≫ _ = _
            rw [← Category.assoc, ← compEvalD_succ, hcongr hm1, Category.assoc, eqToHom_trans]
          rw [hY]; exact neg_add_cancel _
    · rw [biprod.inr_desc_assoc, biprod.inr_desc, biprod.lift_desc, zero_comp, zero_add]
      apply biprod.hom_ext
      · simp only [Category.assoc, biprod.lift_fst, comp_zero]
      · simp only [Category.assoc, biprod.lift_snd]
        exact (congrArg (Y.compDAt k m ≫ ·) (biprod.lift_snd _ _)).trans
          (compEvalD_succ T Y.obj Y.d k m).symm

/-- The mapping cone `C_f = ΣX ⊕ Y` of a morphism `f : X ⟶ Y` in `NFoldFactorization T ω n` for
even `n`, with component objects `(ΣX)^j ⊞ Y^j` and lower-triangular block differentials
`[[-d_X^{j+1}, 0], [f^{j+1}, d_Y^j]]`. -/
noncomputable def mappingCone (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) : NFoldFactorization T ω n where
  obj j := (suspensionObj hω hn X).obj j ⊞ Y.obj j
  d j :=
    biprod.desc (biprod.lift ((suspensionObj hω hn X).d j) (nextMap T f.f j))
      (biprod.lift 0 (Y.d j)) ≫ (nextObjBiprodIso T (suspensionObj hω hn X).obj Y.obj j).hom
  comp_d_eq_omega j := by
    rw [← cancel_mono (mapBiprodIso T ((suspensionObj hω hn X).obj j) (Y.obj j)).inv,
      omega_biprod_comp_mapBiprodIso_inv, nFoldComp_eq_compEvalD]
    have hcomp := compEvalD_mappingConeD hω hn f j.val n
    rw [dite_eq_left hn, evalObjBiprodIso_of_lt_inv _ _ j.isLt,
      evalObjBiprodIso_add_n_hom _ _ j.val, evalObjBiprodIso_of_lt_hom _ _ j.isLt] at hcomp
    have h1 := congrArg
      (fun u ↦ biprod.map (eqToHom (evalObj_of_lt T (suspensionObj hω hn X).obj j.isLt).symm)
          (eqToHom (evalObj_of_lt T Y.obj j.isLt).symm) ≫ u ≫
        biprod.map (eqToHom (evalObj_add_n T (suspensionObj hω hn X).obj j.val))
          (eqToHom (evalObj_add_n T Y.obj j.val)) ≫
        biprod.map (eqToHom (congrArg T.obj (evalObj_of_lt T (suspensionObj hω hn X).obj j.isLt)))
          (eqToHom (congrArg T.obj (evalObj_of_lt T Y.obj j.isLt)))) hcomp
    have hmap_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ W : A}
        (f₁ : X₁ ⟶ X₂) (g₁ : Y₁ ⟶ Y₂) (f₂ : X₂ ⟶ X₃) (g₂ : Y₂ ⟶ Y₃) (w : X₃ ⊞ Y₃ ⟶ W),
        biprod.map f₁ g₁ ≫ (biprod.map f₂ g₂ ≫ w) = biprod.map (f₁ ≫ f₂) (g₁ ≫ g₂) ≫ w := by
      intros; rw [← Category.assoc, biprod_map_comp]
    simp only [Category.assoc, hmap_assoc, eqToHom_trans, eqToHom_refl,
      biprod_map_id, Category.id_comp, T.map_comp, eqToHom_map,
      map_biprod_map_mapBiprodIso_inv_assoc, biprod_map_comp, eqToHom_trans_assoc,
      Category.comp_id] at h1
    rw [Category.assoc, Category.assoc]
    refine h1.trans ?_
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · rw [biprod.inl_map_assoc, biprod.inl_desc_assoc, Category.assoc, Category.assoc,
        biprod.map_fst, biprod.lift_fst_assoc, Category.assoc, biprod.inl_map_assoc,
        biprod.inl_fst, Category.comp_id, (suspensionObj hω hn X).compDAt_n_eq_omega hω j.val]
      have hnat := ω.naturality (eqToHom (evalObj_of_lt T (suspensionObj hω hn X).obj j.isLt).symm)
      dsimp only [Functor.id_map] at hnat
      rw [← Category.assoc, ← Category.assoc, hnat]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · rw [biprod.inl_map_assoc, biprod.inl_desc_assoc, Category.assoc, Category.assoc,
        biprod.map_snd, biprod.lift_snd_assoc, zero_comp, comp_zero, Category.assoc,
        biprod.inl_map_assoc, biprod.inl_snd, comp_zero]
    · rw [biprod.inr_map_assoc, biprod.inr_desc_assoc, Category.assoc, Category.assoc,
        biprod.map_fst, biprod.lift_fst_assoc, zero_comp, comp_zero, Category.assoc,
        biprod.inr_map_assoc, biprod.inr_fst, comp_zero]
    · rw [biprod.inr_map_assoc, biprod.inr_desc_assoc, Category.assoc, Category.assoc,
        biprod.map_snd, biprod.lift_snd_assoc, Category.assoc, biprod.inr_map_assoc,
        biprod.inr_snd, Category.comp_id, Y.compDAt_n_eq_omega hω j.val]
      have hnat := ω.naturality (eqToHom (evalObj_of_lt T Y.obj j.isLt).symm)
      dsimp only [Functor.id_map] at hnat
      rw [← Category.assoc, ← Category.assoc, hnat]
      simp only [Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_refl, Category.comp_id]

@[simp]
theorem mappingCone_obj (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    (mappingCone hω hn f).obj j = ((suspensionObj hω hn X).obj j ⊞ Y.obj j) := rfl

theorem mappingCone_d (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    (mappingCone hω hn f).d j =
      biprod.desc (biprod.lift ((suspensionObj hω hn X).d j) (nextMap T f.f j))
        (biprod.lift 0 (Y.d j)) ≫
      (nextObjBiprodIso T (suspensionObj hω hn X).obj Y.obj j).hom := rfl

/-- The canonical inclusion `i_f : Y ⟶ mappingCone hω hn f` given componentwise by `biprod.inr`. -/
noncomputable def coneInr (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) : Y ⟶ mappingCone hω hn f where
  f _ := biprod.inr
  comm j := by
    change Y.d j ≫ nextMap T
        (fun i ↦ (biprod.inr : Y.obj i ⟶ (suspensionObj hω hn X).obj i ⊞ Y.obj i)) j =
      biprod.inr ≫ biprod.desc (biprod.lift ((suspensionObj hω hn X).d j) (nextMap T f.f j))
        (biprod.lift 0 (Y.d j)) ≫ (nextObjBiprodIso T (suspensionObj hω hn X).obj Y.obj j).hom
    rw [biprod.inr_desc_assoc]
    have hlift : biprod.lift (0 : Y.obj j ⟶ nextObj T (suspensionObj hω hn X).obj j) (Y.d j) =
        Y.d j ≫ biprod.inr := by apply biprod.hom_ext <;> simp
    rw [hlift, Category.assoc, inr_nextObjBiprodIso_hom]

/-- The canonical projection `π_f : mappingCone hω hn f ⟶ suspensionObj hω hn X` given
componentwise by `biprod.fst`. -/
noncomputable def coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    mappingCone hω hn f ⟶ suspensionObj hω hn X where
  f _ := biprod.fst
  comm j := by
    change (biprod.desc (biprod.lift (-nextMap T X.d j) (nextMap T f.f j))
        (biprod.lift 0 (Y.d j)) ≫ (nextObjBiprodIso T (nextObj T X.obj) Y.obj j).hom) ≫
      nextMap T (fun i ↦ (biprod.fst : nextObj T X.obj i ⊞ Y.obj i ⟶ nextObj T X.obj i)) j =
      biprod.fst ≫ (-nextMap T X.d j)
    rw [Category.assoc, ← nextObjBiprodIso_inv_fst, Iso.hom_inv_id_assoc]
    apply biprod.hom_ext' <;> simp

@[simp]
theorem coneInr_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    (coneInr hω hn f).f j = biprod.inr := rfl

@[simp]
theorem coneFst_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (j : Fin n) :
    (coneFst hω hn f).f j = biprod.fst := rfl

/-- The composite `i_f ≫ π_f` of the canonical cone morphisms vanishes in
`NFoldFactorization T ω n`. -/
@[simp, reassoc]
theorem coneInr_comp_coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    coneInr hω hn f ≫ coneFst hω hn f = 0 :=
  hom_ext fun _ ↦ biprod.inr_fst

/-- The canonical isomorphism `(mappingCone hω hn f).evalAt k ≅ X.evalAt (k + 1) ⊞ Y.evalAt k`
at every extended index `k : ℕ`. -/
noncomputable def mappingConeEvalAtIso (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingCone hω hn f).evalAt k ≅ X.evalAt (k + 1) ⊞ Y.evalAt k :=
  (functorPowMapBiprodIso T (k / n)
    ((suspensionObj hω hn X).obj ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩)
    (Y.obj ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩)).symm ≪≫
    biprod.mapIso (eqToIso (suspensionObj_evalAt_eq hω hn X k)) (Iso.refl (Y.evalAt k))

@[reassoc (attr := simp)]
theorem mappingConeEvalAtIso_hom_fst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f k).hom ≫ biprod.fst =
      (coneFst hω hn f).at k ≫ eqToHom (suspensionObj_evalAt_eq hω hn X k) := by
  change ((evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).hom ≫
    biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X k)) (𝟙 (Y.evalAt k))) ≫ biprod.fst = _
  rw [Category.assoc, biprod.map_fst, ← Category.assoc, evalObjBiprodIso_hom_fst]; rfl

@[reassoc (attr := simp)]
theorem mappingConeEvalAtIso_hom_snd (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f k).hom ≫ biprod.snd =
      (functorPow T (k / n)).map
        (biprod.snd : (suspensionObj hω hn X).obj
          ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ ⊞ Y.obj _ ⟶ Y.obj _) := by
  change ((evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).hom ≫
    biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X k)) (𝟙 (Y.evalAt k))) ≫ biprod.snd = _
  rw [Category.assoc, biprod.map_snd, Category.comp_id, evalObjBiprodIso_hom_snd]

@[reassoc (attr := simp)]
theorem inl_mappingConeEvalAtIso_inv (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    biprod.inl ≫ (mappingConeEvalAtIso hω hn f k).inv =
      eqToHom (suspensionObj_evalAt_eq hω hn X k).symm ≫
        (functorPow T (k / n)).map
          (biprod.inl : (suspensionObj hω hn X).obj
            ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne n))⟩ ⟶
            (suspensionObj hω hn X).obj _ ⊞ Y.obj _) := by
  change biprod.inl ≫ (biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X k).symm)
    (𝟙 (Y.evalAt k)) ≫ (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).inv) = _
  rw [biprod.inl_map_assoc, inl_evalObjBiprodIso_inv]; rfl

@[reassoc (attr := simp)]
theorem inr_mappingConeEvalAtIso_inv (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    biprod.inr ≫ (mappingConeEvalAtIso hω hn f k).inv = (coneInr hω hn f).at k := by
  change biprod.inr ≫ (biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X k).symm)
    (𝟙 (Y.evalAt k)) ≫ (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).inv) = _
  rw [biprod.inr_map_assoc, Category.id_comp, inr_evalObjBiprodIso_inv]; rfl

theorem coneInr_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (coneInr hω hn f).at k = biprod.inr ≫ (mappingConeEvalAtIso hω hn f k).inv :=
  (inr_mappingConeEvalAtIso_inv hω hn f k).symm

theorem coneFst_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (coneFst hω hn f).at k =
      (mappingConeEvalAtIso hω hn f k).hom ≫ biprod.fst ≫
        eqToHom (suspensionObj_evalAt_eq hω hn X k).symm := by
  rw [mappingConeEvalAtIso_hom_fst_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

@[reassoc (attr := simp)]
theorem coneInr_at_comp_iso_hom (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (coneInr hω hn f).at k ≫ (mappingConeEvalAtIso hω hn f k).hom = biprod.inr := by
  rw [coneInr_at, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem iso_inv_comp_coneFst_at (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f k).inv ≫ (coneFst hω hn f).at k =
      biprod.fst ≫ eqToHom (suspensionObj_evalAt_eq hω hn X k).symm := by
  rw [coneFst_at, Iso.inv_hom_id_assoc]

/-- The `k`-th extended differential of `mappingCone hω hn f`, expressed under
`mappingConeEvalAtIso` as the `2 × 2` lower-triangular block matrix
`[[-X.dAt (k + 1), 0], [f.at (k + 1), Y.dAt k]]`. -/
theorem evalD_mappingCone (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f k).inv ≫ (mappingCone hω hn f).dAt k ≫
      (mappingConeEvalAtIso hω hn f (k + 1)).hom =
      biprod.desc (biprod.lift (-(X.dAt (k + 1))) (f.at (k + 1))) (biprod.lift 0 (Y.dAt k)) := by
  change (biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X k).symm) (𝟙 (Y.evalAt k)) ≫
      (evalObjBiprodIso _ _ k).inv) ≫ evalD T _ (mappingConeD hω hn f) k ≫
    ((evalObjBiprodIso _ _ (k + 1)).hom ≫
      biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X (k + 1))) (𝟙 (Y.evalAt (k + 1)))) = _
  rw [Category.assoc, ← Category.assoc (evalObjBiprodIso _ _ k).inv,
    ← Category.assoc ((evalObjBiprodIso _ _ k).inv ≫ _),
    Category.assoc (evalObjBiprodIso _ _ k).inv, evalD_mappingConeD hω hn f k]
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [suspensionObj_dAt]

/-- The `m`-fold extended differential composite of `mappingCone hω hn f` starting at `k`,
expressed under `mappingConeEvalAtIso`. -/
theorem compDAt_mappingCone (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k m : ℕ) :
    (mappingConeEvalAtIso hω hn f k).inv ≫ (mappingCone hω hn f).compDAt k m ≫
      (mappingConeEvalAtIso hω hn f (k + m)).hom =
      biprod.desc
        (biprod.lift
          (((-1 : ℤ) ^ m • X.compDAt (k + 1) m) ≫
            eqToHom (congrArg X.evalAt (Nat.add_right_comm k 1 m)))
          (if hm : Even m then 0
           else f.at (k + 1) ≫ Y.compDAt (k + 1) (m - 1) ≫
             eqToHom (by congr 1; have : m ≠ 0 := by rintro rfl; exact hm Even.zero
                         omega)))
        (biprod.lift 0 (Y.compDAt k m)) := by
  change (biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X k).symm) (𝟙 (Y.evalAt k)) ≫
      (evalObjBiprodIso _ _ k).inv) ≫ compEvalD T _ (mappingConeD hω hn f) k m ≫
    ((evalObjBiprodIso _ _ (k + m)).hom ≫
      biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X (k + m))) (𝟙 (Y.evalAt (k + m)))) = _
  rw [Category.assoc, ← Category.assoc (evalObjBiprodIso _ _ k).inv,
    ← Category.assoc ((evalObjBiprodIso _ _ k).inv ≫ _),
    Category.assoc (evalObjBiprodIso _ _ k).inv, compEvalD_mappingConeD hω hn f k m]
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  · simp [suspensionObj_compDAt]
  · simp only [Category.assoc, biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.lift_snd,
      biprod.map_snd, Category.comp_id]; split_ifs <;> simp
  · simp
  · simp

private lemma mappingConeEvalAtIso_add_n_hom
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f (k + n)).hom =
      eqToHom (evalObj_add_n T (mappingCone hω hn f).obj k) ≫
        T.map (mappingConeEvalAtIso hω hn f k).hom ≫
        (mapBiprodIso T (X.evalAt (k + 1)) (Y.evalAt k)).inv ≫
        biprod.map (eqToHom (evalAt_add_n_succ X k).symm)
          (eqToHom (evalObj_add_n T Y.obj k).symm) := by
  change (evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj (k + n)).hom ≫
      biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X (k + n))) (𝟙 (Y.evalAt (k + n))) =
    eqToHom (evalObj_add_n T (fun j ↦ (suspensionObj hω hn X).obj j ⊞ Y.obj j) k) ≫
      T.map ((evalObjBiprodIso (T := T) (suspensionObj hω hn X).obj Y.obj k).hom ≫
        biprod.map (eqToHom (suspensionObj_evalAt_eq hω hn X k)) (𝟙 (Y.evalAt k))) ≫
      (mapBiprodIso T (X.evalAt (k + 1)) (Y.evalAt k)).inv ≫
      biprod.map (eqToHom (evalAt_add_n_succ X k).symm) (eqToHom (evalObj_add_n T Y.obj k).symm)
  rw [evalObjBiprodIso_add_n_hom]
  simp only [Category.assoc, T.map_comp, map_biprod_map_mapBiprodIso_inv_assoc,
    biprod_map_comp, eqToHom_map, eqToHom_trans, T.map_id, Category.id_comp, Category.comp_id]

private lemma mappingConeEvalAtIso_add_n_inv
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) (k : ℕ) :
    (mappingConeEvalAtIso hω hn f (k + n)).inv =
      biprod.map (eqToHom (evalAt_add_n_succ X k)) (eqToHom (evalObj_add_n T Y.obj k)) ≫
        (mapBiprodIso T (X.evalAt (k + 1)) (Y.evalAt k)).hom ≫
        T.map (mappingConeEvalAtIso hω hn f k).inv ≫
        eqToHom (evalObj_add_n T (mappingCone hω hn f).obj k).symm := by
  rw [← cancel_mono (mappingConeEvalAtIso hω hn f (k + n)).hom, Iso.inv_hom_id,
    mappingConeEvalAtIso_add_n_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp, Iso.hom_inv_id_assoc,
    biprod_map_comp, eqToHom_trans, biprod_map_id]

private lemma mappingConeEvalAtIso_congr_idx
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) {a b : ℕ} (hab : a = b) :
    (mappingConeEvalAtIso hω hn f a).hom =
      eqToHom (by rw [hab]) ≫ (mappingConeEvalAtIso hω hn f b).hom ≫
        biprod.map (eqToHom (by rw [hab])) (eqToHom (by rw [hab])) := by
  subst hab
  simp only [eqToHom_refl, Category.id_comp, biprod_map_id, Category.comp_id]

/-! ### Cone exactness and contractibility of `C_{𝟙 X}` -/

/-- The composite `f ≫ coneInr hω hn f` is null-homotopic via the diagonal homotopy with
extended components `biprod.inl ≫ (mappingConeEvalAtIso hω hn f k).inv`. -/
noncomputable def homotopyCompConeInr (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    Homotopy (f ≫ coneInr hω hn f) 0 :=
  Homotopy.ofAt
    (fun k ↦ biprod.inl ≫ (mappingConeEvalAtIso hω hn f k).inv)
    (fun k ↦ by
      rw [mappingConeEvalAtIso_add_n_inv, biprod.inl_map_assoc, inl_mapBiprodIso_hom_assoc,
        T.map_comp, Category.assoc])
    (fun k ↦ by
      rw [Hom.at_zero, sub_zero, Hom.at_comp, coneInr_at]
      have hd : (mappingConeEvalAtIso hω hn f k).inv ≫ (mappingCone hω hn f).dAt k =
          biprod.desc (biprod.lift (-(X.dAt (k + 1))) (f.at (k + 1))) (biprod.lift 0 (Y.dAt k)) ≫
            (mappingConeEvalAtIso hω hn f (k + 1)).inv := by
        rw [Iso.eq_comp_inv, Category.assoc, evalD_mappingCone]
      rw [Category.assoc, hd, biprod.inl_desc_assoc]
      have hl : biprod.lift (-(X.dAt (k + 1))) (f.at (k + 1)) =
          (-(X.dAt (k + 1))) ≫ biprod.inl + f.at (k + 1) ≫ biprod.inr := by
        apply biprod.hom_ext <;> simp
      rw [hl, Preadditive.add_comp, Category.assoc, Category.assoc, Preadditive.neg_comp]
      abel)

/-- The composite `f ≫ coneInr hω hn f` is null-homotopic. -/
theorem isHomotopic_comp_coneInr_zero (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    IsHomotopic (f ≫ coneInr hω hn f) 0 :=
  ⟨homotopyCompConeInr hω hn f⟩

/-- The composite `coneFst hω hn f ≫ suspensionMap hω hn f` is null-homotopic via the diagonal
homotopy with extended components
`(mappingConeEvalAtIso hω hn f (k + 1)).hom ≫ biprod.snd ≫ eqToHom _`. -/
noncomputable def homotopyConeFstCompSuspension (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    Homotopy (coneFst hω hn f ≫ suspensionMap hω hn f) 0 :=
  Homotopy.ofAt
    (fun k ↦ (mappingConeEvalAtIso hω hn f (k + 1)).hom ≫ biprod.snd ≫
      eqToHom (suspensionObj_evalAt_eq hω hn Y k).symm)
    (fun k ↦ by
      rw [mappingConeEvalAtIso_congr_idx hω hn f (Nat.add_right_comm k n 1),
        mappingConeEvalAtIso_add_n_hom]
      simp only [Category.assoc, biprod.map_snd_assoc, mapBiprodIso_inv_snd_assoc,
        T.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans])
    (fun k ↦ by
      rw [Hom.at_zero, sub_zero, Hom.at_comp, suspensionMap_at, coneFst_at, suspensionObj_dAt]
      have hd : (mappingCone hω hn f).dAt (k + 1) ≫
          (mappingConeEvalAtIso hω hn f (k + 1 + 1)).hom =
          (mappingConeEvalAtIso hω hn f (k + 1)).hom ≫
            biprod.desc (biprod.lift (-(X.dAt (k + 2))) (f.at (k + 2)))
              (biprod.lift 0 (Y.dAt (k + 1))) := by
        rw [← Iso.inv_comp_eq, evalD_mappingCone]
      rw [← Category.assoc ((mappingCone hω hn f).dAt (k + 1)), hd]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← Preadditive.comp_add]
      congr 1
      apply biprod.hom_ext' <;> simp)

/-- The composite `coneFst hω hn f ≫ suspensionMap hω hn f` is null-homotopic. -/
theorem isHomotopic_coneFst_comp_suspension_zero (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    IsHomotopic (coneFst hω hn f ≫ suspensionMap hω hn f) 0 :=
  ⟨homotopyConeFstCompSuspension hω hn f⟩

/-- In `NFoldHomotopyCategory T ω n`, the composite `[f] ≫ [i_f]` vanishes. -/
@[simp, reassoc]
theorem homotopyQuotientFunctor_map_comp_coneInr
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (homotopyQuotientFunctor T ω n).map f ≫
      (homotopyQuotientFunctor T ω n).map (coneInr hω hn f) = 0 := by
  rw [← (homotopyQuotientFunctor T ω n).map_comp, homotopyQuotientFunctor_map_eq_zero_iff]
  exact isHomotopic_comp_coneInr_zero hω hn f

/-- In `NFoldHomotopyCategory T ω n`, the composite `[i_f] ≫ [π_f]` vanishes. -/
@[simp, reassoc]
theorem homotopyQuotientFunctor_map_coneInr_comp_coneFst
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (homotopyQuotientFunctor T ω n).map (coneInr hω hn f) ≫
      (homotopyQuotientFunctor T ω n).map (coneFst hω hn f) = 0 := by
  rw [← (homotopyQuotientFunctor T ω n).map_comp, coneInr_comp_coneFst,
    (homotopyQuotientFunctor T ω n).map_zero]

/-- In `NFoldHomotopyCategory T ω n`, the composite `[π_f] ≫ Σ[f]` vanishes (up to
`homotopySuspensionFunctor_obj`). -/
@[reassoc]
theorem homotopyQuotientFunctor_map_coneFst_comp_suspension
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} (f : X ⟶ Y) :
    (homotopyQuotientFunctor T ω n).map (coneFst hω hn f) ≫
      eqToHom (homotopySuspensionFunctor_obj hω hn X).symm ≫
      (homotopySuspensionFunctor T ω n hω hn).map ((homotopyQuotientFunctor T ω n).map f) = 0 := by
  rw [homotopySuspensionFunctor_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Category.assoc, ← (homotopyQuotientFunctor T ω n).map_comp,
    (homotopyQuotientFunctor_map_eq_zero_iff T ω n).2
      (isHomotopic_coneFst_comp_suspension_zero hω hn f),
    zero_comp]

/-- Explicit contracting homotopy witnessing that `mappingCone hω hn (𝟙 X)` is contractible. -/
noncomputable def contractingHomotopyMappingConeId
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) :
    Homotopy (𝟙 (mappingCone hω hn (𝟙 X))) 0 :=
  Homotopy.ofAt
    (fun k ↦ (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).hom ≫ biprod.snd ≫ biprod.inl ≫
      (mappingConeEvalAtIso hω hn (𝟙 X) k).inv)
    (fun k ↦ by
      rw [mappingConeEvalAtIso_congr_idx hω hn (𝟙 X) (Nat.add_right_comm k n 1),
        mappingConeEvalAtIso_add_n_hom, mappingConeEvalAtIso_add_n_inv]
      simp only [Category.assoc, biprod.map_snd_assoc, mapBiprodIso_inv_snd_assoc,
        biprod.inl_map_assoc, inl_mapBiprodIso_hom_assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, T.map_comp])
    (fun k ↦ by
      rw [Hom.at_id, Hom.at_zero, sub_zero]
      have hd1 : (mappingConeEvalAtIso hω hn (𝟙 X) k).inv ≫ (mappingCone hω hn (𝟙 X)).dAt k =
          biprod.desc (biprod.lift (-(X.dAt (k + 1))) (𝟙 _)) (biprod.lift 0 (X.dAt k)) ≫
            (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).inv := by
        rw [Iso.eq_comp_inv, Category.assoc, evalD_mappingCone, Hom.at_id]
      have hd2 : (mappingCone hω hn (𝟙 X)).dAt (k + 1) ≫
          (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1 + 1)).hom =
          (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).hom ≫
            biprod.desc (biprod.lift (-(X.dAt (k + 2))) (𝟙 _)) (biprod.lift 0 (X.dAt (k + 1))) := by
        rw [← Iso.inv_comp_eq, ← Hom.at_id X (k + 1 + 1), evalD_mappingCone]
      have h1 : ((mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).hom ≫ biprod.snd ≫ biprod.inl ≫
          (mappingConeEvalAtIso hω hn (𝟙 X) k).inv) ≫ (mappingCone hω hn (𝟙 X)).dAt k =
          (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).hom ≫ (biprod.snd ≫ biprod.inl ≫
            biprod.desc (biprod.lift (-(X.dAt (k + 1))) (𝟙 _)) (biprod.lift 0 (X.dAt k))) ≫
          (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).inv := by simp only [Category.assoc, hd1]
      have h2 : (mappingCone hω hn (𝟙 X)).dAt (k + 1) ≫
          ((mappingConeEvalAtIso hω hn (𝟙 X) (k + 1 + 1)).hom ≫ biprod.snd ≫ biprod.inl ≫
            (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).inv) =
          (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).hom ≫
          (biprod.desc (biprod.lift (-(X.dAt (k + 2))) (𝟙 _)) (biprod.lift 0 (X.dAt (k + 1))) ≫
            biprod.snd ≫ biprod.inl) ≫ (mappingConeEvalAtIso hω hn (𝟙 X) (k + 1)).inv := by
        rw [← Category.assoc ((mappingCone hω hn (𝟙 X)).dAt (k + 1)), hd2]
        simp only [Category.assoc]
      rw [h1, h2, ← Preadditive.comp_add, ← Preadditive.add_comp]
      have hsum : biprod.snd ≫ biprod.inl ≫
          biprod.desc (biprod.lift (-(X.dAt (k + 1))) (𝟙 _)) (biprod.lift 0 (X.dAt k)) +
          biprod.desc (biprod.lift (-(X.dAt (k + 2))) (𝟙 _)) (biprod.lift 0 (X.dAt (k + 1))) ≫
          biprod.snd ≫ biprod.inl = 𝟙 (X.evalAt (k + 2) ⊞ X.evalAt (k + 1)) := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp
      rw [hsum, Category.id_comp, Iso.hom_inv_id])

/-- The mapping cone of the identity morphism `𝟙 X` is a zero object in
`NFoldHomotopyCategory T ω n`. -/
theorem isZero_homotopyQuotientFunctor_mappingCone_id
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    (X : NFoldFactorization T ω n) :
    IsZero ((homotopyQuotientFunctor T ω n).obj (mappingCone hω hn (𝟙 X))) :=
  (isZero_homotopyQuotientFunctor_obj_iff T ω n _).2 ⟨contractingHomotopyMappingConeId hω hn X⟩

/-! ### Block-matrix morphism constructors for mapping cones -/

private lemma nextMap_biprod_lift {P Q₁ Q₂ : Fin n → A}
    (u : ∀ i, P i ⟶ Q₁ i) (v : ∀ i, P i ⟶ Q₂ i) (j : Fin n) :
    nextMap T (fun i ↦ biprod.lift (u i) (v i)) j =
      biprod.lift (nextMap T u j) (nextMap T v j) ≫ (nextObjBiprodIso T Q₁ Q₂ j).hom := by
  rw [← Iso.comp_inv_eq]
  apply biprod.hom_ext
  · rw [Category.assoc, nextObjBiprodIso_inv_fst, ← nextMap_comp, biprod.lift_fst]
    exact congrArg (fun g ↦ nextMap T g j) (funext fun i ↦ biprod.lift_fst (u i) (v i))
  · rw [Category.assoc, nextObjBiprodIso_inv_snd, ← nextMap_comp, biprod.lift_snd]
    exact congrArg (fun g ↦ nextMap T g j) (funext fun i ↦ biprod.lift_snd (u i) (v i))

private lemma nextObjBiprodIso_hom_nextMap_desc {P₁ P₂ Q : Fin n → A}
    (u : ∀ i, P₁ i ⟶ Q i) (v : ∀ i, P₂ i ⟶ Q i) (j : Fin n) :
    (nextObjBiprodIso T P₁ P₂ j).hom ≫ nextMap T (fun i ↦ biprod.desc (u i) (v i)) j =
      biprod.desc (nextMap T u j) (nextMap T v j) := by
  apply biprod.hom_ext'
  · rw [inl_nextObjBiprodIso_hom_assoc, ← nextMap_comp, biprod.inl_desc]
    exact congrArg (fun g ↦ nextMap T g j) (funext fun i ↦ biprod.inl_desc (u i) (v i))
  · rw [inr_nextObjBiprodIso_hom_assoc, ← nextMap_comp, biprod.inr_desc]
    exact congrArg (fun g ↦ nextMap T g j) (funext fun i ↦ biprod.inr_desc (u i) (v i))

/-- Construct a morphism `mappingCone hω hn f ⟶ Z` from component morphisms
`u j : nextObj T X.obj j ⟶ Z.obj j` and `v j : Y.obj j ⟶ Z.obj j` satisfying the
componentwise differential compatibility equations. -/
noncomputable def mappingConeDesc (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y)
    (u : ∀ j : Fin n, nextObj T X.obj j ⟶ Z.obj j) (v : ∀ j : Fin n, Y.obj j ⟶ Z.obj j)
    (hu : ∀ j : Fin n,
      (-nextMap T X.d j) ≫ nextMap T u j + nextMap T f.f j ≫ nextMap T v j = u j ≫ Z.d j)
    (hv : ∀ j : Fin n, Y.d j ≫ nextMap T v j = v j ≫ Z.d j) :
    mappingCone hω hn f ⟶ Z where
  f j := (biprod.desc (u j) (v j) : (suspensionObj hω hn X).obj j ⊞ Y.obj j ⟶ Z.obj j)
  comm j := by
    change (biprod.desc (biprod.lift (-nextMap T X.d j) (nextMap T f.f j))
        (biprod.lift 0 (Y.d j)) ≫ (nextObjBiprodIso T (nextObj T X.obj) Y.obj j).hom) ≫
      nextMap T (fun i ↦ biprod.desc (u i) (v i)) j = biprod.desc (u j) (v j) ≫ Z.d j
    rw [Category.assoc, nextObjBiprodIso_hom_nextMap_desc]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, biprod.lift_desc, hu j]
    · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, biprod.lift_desc, zero_comp, zero_add, hv j]

@[simp]
theorem mappingConeDesc_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y)
    (u : ∀ j : Fin n, nextObj T X.obj j ⟶ Z.obj j)
    (v : ∀ j : Fin n, Y.obj j ⟶ Z.obj j) (hu hv) (j : Fin n) :
    (mappingConeDesc hω hn f u v hu hv).f j =
      (biprod.desc (u j) (v j) : (suspensionObj hω hn X).obj j ⊞ Y.obj j ⟶ Z.obj j) := rfl

/-- Construct a morphism `Z ⟶ mappingCone hω hn f` from component morphisms
`u j : Z.obj j ⟶ nextObj T X.obj j` and `v j : Z.obj j ⟶ Y.obj j` satisfying the
componentwise differential compatibility equations. -/
noncomputable def mappingConeLift (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y)
    (u : ∀ j : Fin n, Z.obj j ⟶ nextObj T X.obj j) (v : ∀ j : Fin n, Z.obj j ⟶ Y.obj j)
    (hu : ∀ j : Fin n, Z.d j ≫ nextMap T u j = u j ≫ (-nextMap T X.d j))
    (hv : ∀ j : Fin n, Z.d j ≫ nextMap T v j = u j ≫ nextMap T f.f j + v j ≫ Y.d j) :
    Z ⟶ mappingCone hω hn f where
  f j := (biprod.lift (u j) (v j) : Z.obj j ⟶ (suspensionObj hω hn X).obj j ⊞ Y.obj j)
  comm j := by
    change Z.d j ≫ nextMap T (fun i ↦ biprod.lift (u i) (v i)) j =
      biprod.lift (u j) (v j) ≫ biprod.desc (biprod.lift (-nextMap T X.d j) (nextMap T f.f j))
        (biprod.lift 0 (Y.d j)) ≫ (nextObjBiprodIso T (nextObj T X.obj) Y.obj j).hom
    rw [nextMap_biprod_lift, ← Category.assoc, ← Category.assoc]
    congr 1
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod_lift_comp]
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, comp_zero,
        add_zero, hu j]
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod_lift_comp]
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_snd, hv j]

@[simp]
theorem mappingConeLift_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y Z : NFoldFactorization T ω n} (f : X ⟶ Y)
    (u : ∀ j : Fin n, Z.obj j ⟶ nextObj T X.obj j)
    (v : ∀ j : Fin n, Z.obj j ⟶ Y.obj j) (hu hv) (j : Fin n) :
    (mappingConeLift hω hn f u v hu hv).f j =
      (biprod.lift (u j) (v j) : Z.obj j ⟶ (suspensionObj hω hn X).obj j ⊞ Y.obj j) := rfl

/-- Construct a `2 × 2` block morphism `mappingCone hω hn f₁ ⟶ mappingCone hω hn f₂` from its
four component blocks `a`, `b`, `c`, `d` satisfying the four block differential equations. -/
noncomputable def mappingConeBlock (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (a : ∀ j : Fin n, nextObj T X₁.obj j ⟶ nextObj T X₂.obj j)
    (b : ∀ j : Fin n, Y₁.obj j ⟶ nextObj T X₂.obj j)
    (c : ∀ j : Fin n, nextObj T X₁.obj j ⟶ Y₂.obj j)
    (d : ∀ j : Fin n, Y₁.obj j ⟶ Y₂.obj j)
    (ha : ∀ j : Fin n, (-nextMap T X₁.d j) ≫ nextMap T a j + nextMap T f₁.f j ≫ nextMap T b j =
      a j ≫ (-nextMap T X₂.d j))
    (hb : ∀ j : Fin n, Y₁.d j ≫ nextMap T b j = b j ≫ (-nextMap T X₂.d j))
    (hc : ∀ j : Fin n, (-nextMap T X₁.d j) ≫ nextMap T c j + nextMap T f₁.f j ≫ nextMap T d j =
      a j ≫ nextMap T f₂.f j + c j ≫ Y₂.d j)
    (hd : ∀ j : Fin n, Y₁.d j ≫ nextMap T d j = b j ≫ nextMap T f₂.f j + d j ≫ Y₂.d j) :
    mappingCone hω hn f₁ ⟶ mappingCone hω hn f₂ :=
  mappingConeDesc hω hn f₁
    (fun j ↦ (biprod.lift (a j) (c j) : _ ⟶ (suspensionObj hω hn X₂).obj j ⊞ Y₂.obj j))
    (fun j ↦ (biprod.lift (b j) (d j) : _ ⟶ (suspensionObj hω hn X₂).obj j ⊞ Y₂.obj j))
    (fun j ↦ by
      change (-nextMap T X₁.d j) ≫ nextMap T (fun i ↦ biprod.lift (a i) (c i)) j +
          nextMap T f₁.f j ≫ nextMap T (fun i ↦ biprod.lift (b i) (d i)) j =
        biprod.lift (a j) (c j) ≫ biprod.desc (biprod.lift (-nextMap T X₂.d j) (nextMap T f₂.f j))
          (biprod.lift 0 (Y₂.d j)) ≫ (nextObjBiprodIso T (nextObj T X₂.obj) Y₂.obj j).hom
      rw [nextMap_biprod_lift a c, nextMap_biprod_lift b d, ← Category.assoc, ← Category.assoc,
        ← Preadditive.add_comp, ← Category.assoc]
      congr 1
      apply biprod.hom_ext
      · rw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod.lift_fst, biprod.lift_fst,
          Category.assoc, biprod_lift_comp]
        simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, comp_zero,
          add_zero, ha j]
      · rw [Preadditive.add_comp, Category.assoc, Category.assoc, biprod.lift_snd, biprod.lift_snd,
          Category.assoc, biprod_lift_comp]
        simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_snd, hc j])
    (fun j ↦ by
      change Y₁.d j ≫ nextMap T (fun i ↦ biprod.lift (b i) (d i)) j =
        biprod.lift (b j) (d j) ≫ biprod.desc (biprod.lift (-nextMap T X₂.d j) (nextMap T f₂.f j))
          (biprod.lift 0 (Y₂.d j)) ≫ (nextObjBiprodIso T (nextObj T X₂.obj) Y₂.obj j).hom
      rw [nextMap_biprod_lift b d, ← Category.assoc, ← Category.assoc]
      congr 1
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod_lift_comp]
        simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, comp_zero,
          add_zero, hb j]
      · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod_lift_comp]
        simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_snd, hd j])

@[simp]
theorem mappingConeBlock_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (a : ∀ j : Fin n, nextObj T X₁.obj j ⟶ nextObj T X₂.obj j)
    (b : ∀ j : Fin n, Y₁.obj j ⟶ nextObj T X₂.obj j)
    (c : ∀ j : Fin n, nextObj T X₁.obj j ⟶ Y₂.obj j)
    (d : ∀ j : Fin n, Y₁.obj j ⟶ Y₂.obj j) (ha hb hc hd) (j : Fin n) :
    (mappingConeBlock hω hn f₁ f₂ a b c d ha hb hc hd).f j =
      (biprod.desc (biprod.lift (a j) (c j)) (biprod.lift (b j) (d j)) :
        (suspensionObj hω hn X₁).obj j ⊞ Y₁.obj j ⟶
          (suspensionObj hω hn X₂).obj j ⊞ Y₂.obj j) := rfl

omit [HasBinaryBiproducts A] in
private lemma homotopy_s_comm_next {X Y : NFoldFactorization T ω n} {f g : X ⟶ Y}
    (h : Homotopy f g) (j : Fin n) :
    (-nextMap T X.d j) ≫ nextMap T h.s j + nextMap T f.f j =
      nextMap T g.f j + h.s j ≫ Y.d j := by
  have h1 := congrArg (fun u ↦ eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫ u ≫
    eqToHom (evalObj_succ_eq_nextObj T Y.obj j)) (h.at_comm j.val)
  have hL : eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
      (f.at (j.val + 1) - g.at (j.val + 1)) ≫ eqToHom (evalObj_succ_eq_nextObj T Y.obj j) =
      nextMap T f.f j - nextMap T g.f j := by
    rw [nextMap_eq_at f j, nextMap_eq_at g j, Preadditive.sub_comp, Preadditive.comp_sub]
  have hR1 : eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
      (h.at j.val ≫ Y.dAt j.val) ≫ eqToHom (evalObj_succ_eq_nextObj T Y.obj j) =
      h.s j ≫ Y.d j := by
    change eqToHom _ ≫ (h.at j.val ≫ evalD T Y.obj Y.d j.val) ≫ eqToHom _ = _
    rw [Homotopy.at_of_lt h j.isLt, evalD_of_lt T Y.obj Y.d j.isLt]; simp
  have hR2 : eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
      (X.dAt (j.val + 1) ≫ h.at (j.val + 1)) ≫ eqToHom (evalObj_succ_eq_nextObj T Y.obj j) =
      nextMap T X.d j ≫ nextMap T h.s j := by
    change eqToHom _ ≫ (evalD T X.obj X.d (j.val + 1) ≫ h.at (j.val + 1)) ≫ eqToHom _ = _
    by_cases hlt : j.val + 1 < n
    · rw [evalD_of_lt T X.obj X.d hlt, Homotopy.at_of_lt h hlt, nextMap_of_lt T X.d hlt,
        nextMap_of_lt T h.s hlt]; simp
    · have hjn : j.val + 1 = 0 + n := by have := j.isLt; omega
      rw [evalD_congr_idx X.obj X.d hjn, homotopy_at_congr_idx h hjn,
        evalD_add_n T X.obj X.d 0, Homotopy.at_add_n h 0,
        evalD_of_lt T X.obj X.d pos_of_neZero, Homotopy.at_of_lt h pos_of_neZero,
        nextMap_of_not_lt T X.d hlt, nextMap_of_not_lt T h.s hlt,
        fin_map_congr (X := X.obj) (Y := nextObj T X.obj) X.d
          (Fin.ext rfl : (⟨0, pos_of_neZero⟩ : Fin n) = 0),
        fin_map_congr (X := nextObj T X.obj) (Y := Y.obj) h.s
          (Fin.ext rfl : (⟨0, pos_of_neZero⟩ : Fin n) = 0)]
      simp only [T.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, eqToHom_trans]
  rw [Preadditive.add_comp, Preadditive.comp_add, hL, hR1, hR2] at h1
  rw [Preadditive.neg_comp, sub_eq_iff_eq_add.mp h1]; abel

/-- Given morphisms `α : X₁ ⟶ X₂`, `β : Y₁ ⟶ Y₂`, and a homotopy `h : Homotopy (f₁ ≫ β) (α ≫ f₂)`,
the lower-triangular block morphism `[[Σα, 0], [h.s, β]] : mappingCone f₁ ⟶ mappingCone f₂`
completes `(α, β)` to a morphism of canonical sixtuples. -/
noncomputable def mappingConeMapOfHomotopy (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂)
    (h : Homotopy (f₁ ≫ β) (α ≫ f₂)) :
    mappingCone hω hn f₁ ⟶ mappingCone hω hn f₂ :=
  mappingConeBlock hω hn f₁ f₂ (fun j ↦ nextMap T α.f j) (fun _ ↦ 0) (fun j ↦ h.s j)
    (fun j ↦ β.f j)
    (fun j ↦ by rw [nextMap_zero, comp_zero, add_zero]; exact (suspensionMap hω hn α).comm j)
    (fun j ↦ by rw [nextMap_zero, comp_zero, zero_comp])
    (fun j ↦ by
      have hc := homotopy_s_comm_next h j
      rw [show (f₁ ≫ β).f = fun i ↦ f₁.f i ≫ β.f i from rfl,
        show (α ≫ f₂).f = fun i ↦ α.f i ≫ f₂.f i from rfl, nextMap_comp, nextMap_comp] at hc
      exact hc)
    (fun j ↦ by rw [zero_comp, zero_add]; exact β.comm j)

@[simp]
theorem mappingConeMapOfHomotopy_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂)
    (h : Homotopy (f₁ ≫ β) (α ≫ f₂)) (j : Fin n) :
    (mappingConeMapOfHomotopy hω hn α β h).f j =
      (biprod.desc (biprod.lift (nextMap T α.f j) (h.s j)) (biprod.lift 0 (β.f j)) :
        (suspensionObj hω hn X₁).obj j ⊞ Y₁.obj j ⟶
          (suspensionObj hω hn X₂).obj j ⊞ Y₂.obj j) := rfl

@[reassoc (attr := simp)]
theorem coneInr_comp_mappingConeMapOfHomotopy (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂) (h : Homotopy (f₁ ≫ β) (α ≫ f₂)) :
    coneInr hω hn f₁ ≫ mappingConeMapOfHomotopy hω hn α β h = β ≫ coneInr hω hn f₂ := by
  ext j; rw [comp_f, comp_f, coneInr_f, coneInr_f, mappingConeMapOfHomotopy_f]
  refine (fun {P₁ P₂ Q₁ Q₂ : A} (u : P₁ ⟶ P₂) (v : P₁ ⟶ Q₂) (w : Q₁ ⟶ Q₂) ↦ (?_ :
    (biprod.inr : Q₁ ⟶ P₁ ⊞ Q₁) ≫ biprod.desc (biprod.lift u v) (biprod.lift 0 w) =
      w ≫ biprod.inr)) (nextMap T α.f j) (h.s j) (β.f j)
  apply biprod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem mappingConeMapOfHomotopy_comp_coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X₁ Y₁ X₂ Y₂ : NFoldFactorization T ω n}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (α : X₁ ⟶ X₂) (β : Y₁ ⟶ Y₂) (h : Homotopy (f₁ ≫ β) (α ≫ f₂)) :
    mappingConeMapOfHomotopy hω hn α β h ≫ coneFst hω hn f₂ =
      coneFst hω hn f₁ ≫ suspensionMap hω hn α := by
  ext j; rw [comp_f, comp_f, coneFst_f, coneFst_f, mappingConeMapOfHomotopy_f, suspensionMap_f]
  refine (fun {P₁ P₂ Q₁ Q₂ : A} (u : P₁ ⟶ P₂) (v : P₁ ⟶ Q₂) (w : Q₁ ⟶ Q₂) ↦ (?_ :
    biprod.desc (biprod.lift u v) (biprod.lift 0 w) ≫ (biprod.fst : P₂ ⊞ Q₂ ⟶ P₂) =
      (biprod.fst : P₁ ⊞ Q₁ ⟶ P₁) ≫ u)) (nextMap T α.f j) (h.s j) (β.f j)
  apply biprod.hom_ext' <;> simp

/-! ### Homotopy invariance of mapping cones -/

/-- A diagonal homotopy `h : Homotopy f₁ f₂` induces an isomorphism
`mappingCone hω hn f₁ ≅ mappingCone hω hn f₂` in `NFoldFactorization T ω n`. -/
noncomputable def mappingConeIsoOfHomotopy (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    mappingCone hω hn f₁ ≅ mappingCone hω hn f₂ where
  hom := mappingConeMapOfHomotopy hω hn (𝟙 X) (𝟙 Y)
    { s := h.s
      commZero := by simpa only [Category.comp_id, Category.id_comp] using h.commZero
      commSucc := fun j hj ↦ by
        simpa only [Category.comp_id, Category.id_comp] using h.commSucc j hj }
  inv := mappingConeMapOfHomotopy hω hn (𝟙 X) (𝟙 Y)
    { s := h.symm.s
      commZero := by simpa only [Category.comp_id, Category.id_comp] using h.symm.commZero
      commSucc := fun j hj ↦ by
        simpa only [Category.comp_id, Category.id_comp] using h.symm.commSucc j hj }
  hom_inv_id := by
    ext j; rw [comp_f, id_f, mappingConeMapOfHomotopy_f, mappingConeMapOfHomotopy_f,
      show (𝟙 X : X ⟶ X).f = fun i ↦ 𝟙 (X.obj i) from rfl, nextMap_id, id_f, Homotopy.symm_s]
    refine (fun {P Q : A} (s : P ⟶ Q) ↦ (?_ :
      biprod.desc (biprod.lift (𝟙 P) s) (biprod.lift 0 (𝟙 Q)) ≫
        biprod.desc (biprod.lift (𝟙 P) (-s)) (biprod.lift 0 (𝟙 Q)) = 𝟙 (P ⊞ Q))) (h.s j)
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [biprod_lift_comp]
  inv_hom_id := by
    ext j; rw [comp_f, id_f, mappingConeMapOfHomotopy_f, mappingConeMapOfHomotopy_f,
      show (𝟙 X : X ⟶ X).f = fun i ↦ 𝟙 (X.obj i) from rfl, nextMap_id, id_f, Homotopy.symm_s]
    refine (fun {P Q : A} (s : P ⟶ Q) ↦ (?_ :
      biprod.desc (biprod.lift (𝟙 P) (-s)) (biprod.lift 0 (𝟙 Q)) ≫
        biprod.desc (biprod.lift (𝟙 P) s) (biprod.lift 0 (𝟙 Q)) = 𝟙 (P ⊞ Q))) (h.s j)
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [biprod_lift_comp]

@[simp]
theorem mappingConeIsoOfHomotopy_hom_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂)
    (j : Fin n) :
    (mappingConeIsoOfHomotopy hω hn h).hom.f j =
      (biprod.desc (biprod.lift (𝟙 (nextObj T X.obj j)) (h.s j)) (biprod.lift 0 (𝟙 (Y.obj j))) :
        (suspensionObj hω hn X).obj j ⊞ Y.obj j ⟶ (suspensionObj hω hn X).obj j ⊞ Y.obj j) := by
  change (mappingConeMapOfHomotopy hω hn (𝟙 X) (𝟙 Y) _).f j = _
  rw [mappingConeMapOfHomotopy_f, show (𝟙 X : X ⟶ X).f = fun i ↦ 𝟙 (X.obj i) from rfl,
    nextMap_id, id_f]

@[simp]
theorem mappingConeIsoOfHomotopy_inv_f (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂)
    (j : Fin n) :
    (mappingConeIsoOfHomotopy hω hn h).inv.f j =
      (biprod.desc (biprod.lift (𝟙 (nextObj T X.obj j)) (-h.s j)) (biprod.lift 0 (𝟙 (Y.obj j))) :
        (suspensionObj hω hn X).obj j ⊞ Y.obj j ⟶ (suspensionObj hω hn X).obj j ⊞ Y.obj j) := by
  change (mappingConeMapOfHomotopy hω hn (𝟙 X) (𝟙 Y) _).f j = _
  rw [mappingConeMapOfHomotopy_f, show (𝟙 X : X ⟶ X).f = fun i ↦ 𝟙 (X.obj i) from rfl,
    nextMap_id, id_f, Homotopy.symm_s]

@[reassoc (attr := simp)]
theorem coneInr_comp_mappingConeIsoOfHomotopy_hom (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    coneInr hω hn f₁ ≫ (mappingConeIsoOfHomotopy hω hn h).hom = coneInr hω hn f₂ := by
  change coneInr hω hn f₁ ≫ mappingConeMapOfHomotopy hω hn (𝟙 X) (𝟙 Y) _ = _
  rw [coneInr_comp_mappingConeMapOfHomotopy, Category.id_comp]

@[reassoc (attr := simp)]
theorem mappingConeIsoOfHomotopy_hom_comp_coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    (mappingConeIsoOfHomotopy hω hn h).hom ≫ coneFst hω hn f₂ = coneFst hω hn f₁ := by
  change mappingConeMapOfHomotopy hω hn (𝟙 X) (𝟙 Y) _ ≫ coneFst hω hn f₂ = _
  rw [mappingConeMapOfHomotopy_comp_coneFst, suspensionMap_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem coneInr_comp_mappingConeIsoOfHomotopy_inv (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    coneInr hω hn f₂ ≫ (mappingConeIsoOfHomotopy hω hn h).inv = coneInr hω hn f₁ := by
  rw [Iso.comp_inv_eq, coneInr_comp_mappingConeIsoOfHomotopy_hom]

@[reassoc (attr := simp)]
theorem mappingConeIsoOfHomotopy_inv_comp_coneFst (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    (mappingConeIsoOfHomotopy hω hn h).inv ≫ coneFst hω hn f₁ = coneFst hω hn f₂ := by
  rw [Iso.inv_comp_eq, mappingConeIsoOfHomotopy_hom_comp_coneFst]

/-- Homotopic morphisms have isomorphic mapping cones in `NFoldFactorization T ω n`. -/
theorem nonempty_iso_mappingCone_of_isHomotopic (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z))
    (hn : Even n) {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : IsHomotopic f₁ f₂) :
    Nonempty (mappingCone hω hn f₁ ≅ mappingCone hω hn f₂) :=
  h.map (mappingConeIsoOfHomotopy hω hn)

/-- Homotopic morphisms have isomorphic mapping cones in `NFoldHomotopyCategory T ω n`. -/
theorem nonempty_iso_homotopyQuotient_mappingCone_of_isHomotopic
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n)
    {X Y : NFoldFactorization T ω n} {f₁ f₂ : X ⟶ Y} (h : IsHomotopic f₁ f₂) :
    Nonempty ((homotopyQuotientFunctor T ω n).obj (mappingCone hω hn f₁) ≅
      (homotopyQuotientFunctor T ω n).obj (mappingCone hω hn f₂)) :=
  h.map fun s ↦ (homotopyQuotientFunctor T ω n).mapIso (mappingConeIsoOfHomotopy hω hn s)

end MappingCone
end NFoldFactorization
end Papers.arxiv_2511_21379
