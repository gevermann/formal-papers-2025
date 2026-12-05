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

/-!
# Adjoint Pairs `(θ^s, pr^s)`, `(pr^{n-1}, θ^0)`, `(pr^{s-1} ∘ T, θ^s)`, and `(pr^{n-1} ∘ S, θ^1)`

This module formalizes the $2n$ adjoint pairs between the evaluation functors
$\mathrm{pr}^s : \mathrm{Fact}_n(\mathcal{A}, T, \omega) \to \mathcal{A}$ and the canonical
functors $\theta^s : \mathcal{A} \to \mathrm{Fact}_n(\mathcal{A}, T, \omega)$ for an
autoequivalence $e : \mathcal{A} \simeq \mathcal{A}$ (with $T = e.\mathrm{functor}$) and a
commuting natural transformation $\omega : \mathrm{Id}_{\mathcal{A}} \to T$.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.thetaAdjEval`: the left adjunctions
  $(\theta^s, \mathrm{pr}^s)$ for all $s : \mathrm{Fin}\ n$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.evalLastAdjThetaZero`: the right adjunction
  $(\mathrm{pr}^{n-1}, \theta^0)$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.evalPrevCompFunctorAdjTheta`: the right adjunctions
  $(\mathrm{pr}^{s-1} \circ T, \theta^s)$ for all $s : \mathrm{Fin}\ n$ with $0 < s$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.shiftCompEvalLastAdjThetaOne`: the right adjunction
  $(\mathrm{pr}^{n-1} \circ S, \theta^1)$ for $2 \le n$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.shiftPowCompEvalLastAdjTheta`: the generalized
  right adjunctions $(\mathrm{pr}^{n-1} \circ S^s, \theta^s)$ for all $s : \mathrm{Fin}\ n$ with
  $0 < s$.

## Source correspondence

Formalizes Lemma 4.5 (`\label{lem3}`) of Yixia Zhang and Panyue Zhou, *Triangulated categories
arising from $n$-fold matrix factorizations* (`arXiv:2511.21379v1`, `ZZ1126.tex`,
lines 1642--1860):

- Left adjunctions $(\theta^s, \mathrm{pr}^s)$:
  `Papers.«arxiv-2511.21379».NFoldFactorization.thetaAdjEval`.
- Right adjunction $(\mathrm{pr}^{n-1}, \theta^0)$:
  `Papers.«arxiv-2511.21379».NFoldFactorization.evalLastAdjThetaZero`.
- Right adjunctions $(\mathrm{pr}^{s-1} \circ T, \theta^s)$ ($0 < s < n$):
  `Papers.«arxiv-2511.21379».NFoldFactorization.evalPrevCompFunctorAdjTheta`.
- Right adjunction $(\mathrm{pr}^{n-1} \circ S, \theta^1)$ ($n \ge 2$):
  `Papers.«arxiv-2511.21379».NFoldFactorization.shiftCompEvalLastAdjThetaOne`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory

namespace NFoldFactorization

section Adjunctions

variable {A : Type u} [Category.{v} A]

private lemma pos_of_neZero (n : ℕ) [NeZero n] : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

private lemma functor_map_unitIso_hom (e : A ≌ A) (Z : A) :
    e.functor.map (e.unitIso.hom.app Z) = e.counitIso.inv.app (e.functor.obj Z) := by
  rw [← cancel_mono (e.functor.map (e.unitIso.inv.app Z)), ← e.functor.map_comp,
    e.unitIso.hom_inv_id_app, e.functor.map_id, triangle_functor]
  rfl

@[reassoc]
private lemma unitIso_hom_inverse_counitIso_hom (e : A ≌ A) (C : A) :
    e.unitIso.hom.app (e.inverse.obj C) ≫ e.inverse.map (e.counitIso.hom.app C) =
      𝟙 (e.inverse.obj C) := by
  rw [← cancel_epi (e.unitIso.inv.app (e.inverse.obj C)), e.unitIso.inv_hom_id_app_assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [Category.comp_id, ← cancel_epi (e.inverse.map (e.counitIso.inv.app C)),
    ← e.inverse.map_comp, e.counitIso.inv_hom_id_app, e.inverse.map_id, triangle_inverse]
  rfl

@[reassoc]
private lemma compDAt_step_left' {T : A ⥤ A} {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    (X : NFoldFactorization T ω n) (j : Fin n) (m : ℕ) :
    eqToHom (evalObj_of_lt T X.obj j.isLt).symm ≫ compEvalD T X.obj X.d j.val (m + 1) =
      X.d j ≫ eqToHom (evalObj_succ_eq_nextObj T X.obj j).symm ≫
        compEvalD T X.obj X.d (j.val + 1) m ≫
        eqToHom (evalObj_eq_of_eq X.obj (by omega)) := by
  symm
  rw [reassoc_of% (compDAt_step_left X j m), eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Component transpose `θ^s(C) ⟶ X` of a morphism `g : C ⟶ X.obj s`. -/
def thetaAdjEvalInvFun (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    {n : ℕ} [NeZero n] (s : Fin n) (C : A) (X : NFoldFactorization e.functor ω n)
    (g : C ⟶ X.obj s) : (thetaFunctor e ω hω n s).obj C ⟶ X where
  f j :=
    if hj : j.val < s.val then
      eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C hj) ≫
        e.inverse.map (g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
          compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
          eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
            j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt))) ≫
        e.unitIso.inv.app (X.obj j)
    else
      eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C hj) ≫ g ≫
        eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
        compEvalD e.functor X.obj X.d s.val (j.val - s.val) ≫
        eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val - s.val) = j.val)).trans
          (evalObj_of_lt e.functor X.obj j.isLt))
  comm j := by
    let fm : ∀ i : Fin n, thetaObjFamily e s C i ⟶ X.obj i := fun i ↦
      if hj : i.val < s.val then
        eqToHom (thetaObjFamily_of_lt e s C hj) ≫
          e.inverse.map (g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
            compEvalD e.functor X.obj X.d s.val (i.val + n - s.val) ≫
            eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (i.val + n - s.val) =
              i.val + n)).trans (evalObj_add_n_of_lt X.obj i.isLt))) ≫
          e.unitIso.inv.app (X.obj i)
      else
        eqToHom (thetaObjFamily_of_ge e s C hj) ≫ g ≫
          eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
          compEvalD e.functor X.obj X.d s.val (i.val - s.val) ≫
          eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (i.val - s.val) = i.val)).trans
            (evalObj_of_lt e.functor X.obj i.isLt))
    change thetaDiff e ω s C j ≫ nextMap e.functor fm j = fm j ≫ X.d j
    by_cases hjn : j.val + 1 < n
    · rw [nextMap_of_lt e.functor fm hjn, thetaDiff_def, dite_eq_left hjn]; dsimp only [fm]
      by_cases h1 : j.val + 1 < s.val
      · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left (show j.val < s.val by omega)]
        simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
        have hnat := e.unitIso.inv.naturality (X.d j)
        have hnat2 := e.unitIso.inv.naturality (eqToHom (nextObj_of_lt e.functor X.obj hjn).symm)
        dsimp only [Functor.comp_map, Functor.id_map] at hnat hnat2
        have hεd : e.unitIso.inv.app (X.obj j) ≫ X.d j =
            e.inverse.map (e.functor.map (X.d j)) ≫
              e.unitIso.inv.app (nextObj e.functor X.obj j) := hnat.symm
        have hε2 : e.unitIso.inv.app (nextObj e.functor X.obj j) =
            e.inverse.map (e.functor.map (eqToHom (nextObj_of_lt e.functor X.obj hjn))) ≫
              e.unitIso.inv.app (X.obj ⟨j.val + 1, hjn⟩) ≫
              eqToHom (nextObj_of_lt e.functor X.obj hjn).symm := by
          have h := congrArg (fun u ↦
            e.inverse.map (e.functor.map (eqToHom (nextObj_of_lt e.functor X.obj hjn))) ≫ u) hnat2
          rw [← Category.assoc, ← e.inverse.map_comp, ← e.functor.map_comp, eqToHom_trans,
            eqToHom_refl, e.functor.map_id, e.inverse.map_id, Category.id_comp] at h
          exact h
        rw [hεd]
        have heq_main : e.inverse.map (g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
              compEvalD e.functor X.obj X.d s.val (j.val + 1 + n - s.val) ≫
              eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + 1 + n - s.val) =
                j.val + 1 + n)).trans (evalObj_add_n_of_lt X.obj hjn))) ≫
              e.unitIso.inv.app (X.obj ⟨j.val + 1, hjn⟩) ≫
              eqToHom (nextObj_of_lt e.functor X.obj hjn).symm =
            e.inverse.map (g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
              compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
              eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
                j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt))) ≫
              e.inverse.map (e.functor.map (X.d j)) ≫
              e.unitIso.inv.app (nextObj e.functor X.obj j) := by
          have heq_inner : g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
              compEvalD e.functor X.obj X.d s.val (j.val + 1 + n - s.val) ≫
              eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + 1 + n - s.val) =
                j.val + 1 + n)).trans (evalObj_add_n_of_lt X.obj hjn)) =
              (g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
              compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
              eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
                j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt))) ≫
              e.functor.map (X.d j ≫ eqToHom (nextObj_of_lt e.functor X.obj hjn)) := by
            rw [compEvalD_congr_len X.obj X.d s.val (show j.val + 1 + n - s.val =
              (j.val + n - s.val) + 1 by omega), compEvalD_succ, d_eq_evalD,
              evalD_congr X.obj X.d (show s.val + (j.val + n - s.val) = j.val + n by omega),
              evalD_add_n e.functor X.obj X.d j.val]
            simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
              eqToHom_trans]
          have hgoal_in := (congrArg e.inverse.map heq_inner).trans (e.inverse.map_comp _ _)
          rw [hgoal_in, hε2]
          simp only [e.functor.map_comp, e.inverse.map_comp, Category.assoc]
        simpa only [Category.assoc] using
          congrArg (eqToHom (thetaObjFamily_of_lt e s C (by omega)) ≫ ·) heq_main
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : j.val + 1 = s.val
        · rw [dite_eq_left h2, dite_eq_left (show j.val < s.val by omega)]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have hnat := e.unitIso.inv.naturality (X.d j)
          dsimp only [Functor.comp_map, Functor.id_map] at hnat
          have hεd : e.unitIso.inv.app (X.obj j) ≫ X.d j =
              e.inverse.map (e.functor.map (X.d j)) ≫
                e.unitIso.inv.app (nextObj e.functor X.obj j) := hnat.symm
          have hcomp_n : compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
              eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
                j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt)) ≫ e.functor.map (X.d j) =
              compEvalD e.functor X.obj X.d s.val n ≫
                eqToHom ((evalObj_add_n_of_lt X.obj s.isLt).trans (congrArg e.functor.obj
                  ((congrArg X.obj (Fin.ext h2.symm)).trans
                    (nextObj_of_lt e.functor X.obj hjn).symm))) := by
            rw [compEvalD_congr_len X.obj X.d s.val
              (show n = (j.val + n - s.val) + 1 by omega), compEvalD_succ, d_eq_evalD,
              evalD_congr X.obj X.d (show s.val + (j.val + n - s.val) = j.val + n by omega),
              evalD_add_n e.functor X.obj X.d j.val]
            simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
              eqToHom_trans]
          have hωs := compDAt_omega_obj hω X s
          have hcomp_ω : g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
              compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
              eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
                j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt)) ≫ e.functor.map (X.d j) =
              g ≫ ω.app (X.obj s) ≫ eqToHom (congrArg e.functor.obj ((congrArg X.obj
                (Fin.ext h2.symm)).trans (nextObj_of_lt e.functor X.obj hjn).symm)) := by
            have hcomp_n' : compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
                eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
                  j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt)) ≫ e.functor.map (X.d j) =
                compEvalD e.functor X.obj X.d s.val n ≫
                  eqToHom (evalObj_add_n_of_lt X.obj s.isLt) ≫
                  eqToHom (congrArg e.functor.obj ((congrArg X.obj (Fin.ext h2.symm)).trans
                    (nextObj_of_lt e.functor X.obj hjn).symm)) := by
              rw [hcomp_n]; simp
            rw [hcomp_n']
            have hωs' : eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                (compEvalD e.functor X.obj X.d s.val n ≫
                  eqToHom (evalObj_add_n_of_lt X.obj s.isLt)) = ω.app (X.obj s) := by
              simpa only [Category.assoc] using hωs
            have hlhs : eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                compEvalD e.functor X.obj X.d s.val n ≫
                eqToHom (evalObj_add_n_of_lt X.obj s.isLt) ≫
                eqToHom (congrArg e.functor.obj ((congrArg X.obj (Fin.ext h2.symm)).trans
                  (nextObj_of_lt e.functor X.obj hjn).symm)) =
                ω.app (X.obj s) ≫ eqToHom (congrArg e.functor.obj ((congrArg X.obj
                  (Fin.ext h2.symm)).trans (nextObj_of_lt e.functor X.obj hjn).symm)) := by
              rw [← Category.assoc (compEvalD _ _ _ s.val n), ← hωs']
              simp only [Category.assoc]
            exact congrArg (g ≫ ·) hlhs
          have hnatω := ω.naturality g; dsimp only [Functor.id_map] at hnatω
          have hnatε1 := e.unitIso.inv.naturality
            (eqToHom ((congrArg X.obj (Fin.ext h2.symm)).trans
              (nextObj_of_lt e.functor X.obj hjn).symm))
          have hnatε2 := e.unitIso.inv.naturality g
          dsimp only [Functor.comp_map, Functor.id_map] at hnatε1 hnatε2
          have heq_main : (omegaInv e ω).app C ≫ g ≫
                eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                compEvalD e.functor X.obj X.d s.val (j.val + 1 - s.val) ≫
                eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + 1 - s.val) =
                  j.val + 1)).trans (evalObj_of_lt e.functor X.obj hjn)) ≫
                eqToHom (nextObj_of_lt e.functor X.obj hjn).symm =
              e.inverse.map (g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
                eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
                  j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt))) ≫
                e.unitIso.inv.app (X.obj j) ≫ X.d j := by
            rw [hεd, ← Category.assoc (e.inverse.map _), ← e.inverse.map_comp]
            have hrw : (g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                  compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
                  eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
                    j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt))) ≫
                  e.functor.map (X.d j) =
                (g ≫ ω.app (X.obj s)) ≫ eqToHom (congrArg e.functor.obj ((congrArg X.obj
                  (Fin.ext h2.symm)).trans (nextObj_of_lt e.functor X.obj hjn).symm)) := by
              simpa only [Category.assoc] using hcomp_ω
            have hmap_eq : e.inverse.map (e.functor.map (eqToHom
                  ((congrArg X.obj (Fin.ext h2.symm)).trans
                    (nextObj_of_lt e.functor X.obj hjn).symm))) =
                e.inverse.map (eqToHom (congrArg e.functor.obj
                  ((congrArg X.obj (Fin.ext h2.symm)).trans
                    (nextObj_of_lt e.functor X.obj hjn).symm))) := by
              rw [eqToHom_map]
            rw [hrw, hnatω, Category.assoc, e.inverse.map_comp, e.inverse.map_comp, Category.assoc,
              Category.assoc, ← hmap_eq, hnatε1, reassoc_of% hnatε2,
              compEvalD_congr_len X.obj X.d s.val (show j.val + 1 - s.val = 0 by omega),
              compEvalD_zero]
            simp only [omegaInv_app_def, Category.assoc, Category.id_comp, eqToHom_trans]
          simpa only [Category.assoc] using
            congrArg (eqToHom (thetaObjFamily_of_lt e s C (by omega)) ≫ ·) heq_main
        · rw [dite_eq_right h2, dite_eq_right (show ¬ j.val < s.val by omega)]
          simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl]
          have hstep := compDAt_step_right X s.val (j.val - s.val) j (by omega)
          have hstep' : compEvalD e.functor X.obj X.d s.val (j.val + 1 - s.val) ≫
              eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + 1 - s.val) =
                j.val + 1)).trans (evalObj_of_lt e.functor X.obj hjn)) ≫
              eqToHom (nextObj_of_lt e.functor X.obj hjn).symm =
              compEvalD e.functor X.obj X.d s.val (j.val - s.val) ≫
              eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val - s.val) =
                j.val)).trans (evalObj_of_lt e.functor X.obj j.isLt)) ≫ X.d j := by
            rw [compEvalD_congr_len X.obj X.d s.val
              (show j.val + 1 - s.val = (j.val - s.val) + 1 by omega)]
            simp only [Category.assoc, eqToHom_trans]
            exact hstep.symm.trans (by simp)
          simpa only [Category.assoc] using
            congrArg (eqToHom _ ≫ g ≫ eqToHom _ ≫ ·) hstep'
    · rw [nextMap_of_not_lt e.functor fm hjn, thetaDiff_def, dite_eq_right hjn]; dsimp only [fm]
      have hj_val : j.val = n - 1 := by have := j.isLt; omega
      have hj_last : j = ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ := Fin.ext hj_val
      subst hj_last
      have hlast_ge : ¬ (⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ : Fin n).val <
          s.val := by
        have := s.isLt; dsimp; omega
      rw [dite_eq_right hlast_ge]
      by_cases hs : 0 < s.val
      · rw [dite_eq_left hs, dite_eq_left (show (0 : Fin n).val < s.val from hs)]
        simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        let arg0 := g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
          compEvalD e.functor X.obj X.d s.val ((0 : Fin n).val + n - s.val) ≫
          eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + ((0 : Fin n).val + n - s.val) =
            (0 : Fin n).val + n)).trans (evalObj_add_n_of_lt X.obj (0 : Fin n).isLt))
        have hnat := e.counitIso.inv.naturality arg0
        dsimp only [Functor.id_map, Functor.comp_map] at hnat
        have hnat' : e.counitIso.inv.app C ≫ e.functor.map (e.inverse.map arg0) =
            arg0 ≫ e.counitIso.inv.app (e.functor.obj (X.obj 0)) := hnat.symm
        have htri : e.counitIso.inv.app (e.functor.obj (X.obj 0)) ≫
            e.functor.map (e.unitIso.inv.app (X.obj 0)) = 𝟙 _ := triangle_functor e (X.obj 0)
        have heq1 : e.counitIso.inv.app C ≫ e.functor.map (e.inverse.map g) ≫
            eqToHom (congrArg e.functor.obj (congrArg e.inverse.obj
              (evalObj_of_lt e.functor X.obj s.isLt).symm)) ≫
            e.functor.map (e.inverse.map (compEvalD e.functor X.obj X.d s.val
              ((0 : Fin n).val + n - s.val))) ≫
            eqToHom (congrArg e.functor.obj (congrArg e.inverse.obj
              ((evalObj_eq_of_eq X.obj (by omega : s.val + ((0 : Fin n).val + n - s.val) =
                (0 : Fin n).val + n)).trans (evalObj_add_n_of_lt X.obj (0 : Fin n).isLt)))) ≫
            e.functor.map (e.unitIso.inv.app (X.obj 0)) =
            arg0 := by
          have hlhs : e.counitIso.inv.app C ≫ e.functor.map (e.inverse.map arg0) ≫
              e.functor.map (e.unitIso.inv.app (X.obj 0)) = arg0 := by
            rw [← Category.assoc _ (e.functor.map (e.inverse.map arg0)), hnat', Category.assoc,
              htri]
            exact Category.comp_id arg0
          simpa only [arg0, Functor.map_comp, e.inverse.map_comp, eqToHom_map,
            Category.assoc] using hlhs
        have hstep := compDAt_step_right X s.val (n - 1 - s.val)
          ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ (by have := s.isLt; omega)
        have hstep' : arg0 ≫ eqToHom (nextObj_last_fin e.functor X.obj).symm =
            g ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
            compEvalD e.functor X.obj X.d s.val (n - 1 - s.val) ≫
            eqToHom ((evalObj_eq_of_eq X.obj (by have := s.isLt; omega : s.val + (n - 1 - s.val) =
              n - 1)).trans (evalObj_of_lt e.functor X.obj
              (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
            X.d ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ := by
          dsimp only [arg0]
          rw [compEvalD_congr_len X.obj X.d s.val (show (0 : Fin n).val + n - s.val =
            (n - 1 - s.val) + 1 by have := s.isLt; change 0 + n - s.val = _; omega)]
          simp only [Category.assoc, eqToHom_trans]
          exact congrArg (g ≫ eqToHom _ ≫ ·) (hstep.symm.trans (by simp))
        simpa only [Category.assoc] using
          congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ eqToHom _) heq1).trans hstep')
      · rw [dite_eq_right hs, dite_eq_right (show ¬ (0 : Fin n).val < s.val from hs)]
        simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, eqToHom_trans]
        have hs0 : s = 0 := Fin.ext (by change s.val = 0; omega)
        subst hs0
        have hnatω := ω.naturality g; dsimp only [Functor.id_map] at hnatω
        have hstep := compDAt_step_right X (0 : Fin n).val (n - 1 - (0 : Fin n).val)
          ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ (by have := pos_of_neZero n; omega)
        have hωs := compDAt_omega_obj hω X 0
        rw [compEvalD_congr_len X.obj X.d (0 : Fin n).val (Nat.sub_self _), compEvalD_zero,
          e.functor.map_comp, e.functor.map_id, eqToHom_map]
        simp only [Category.id_comp, eqToHom_trans]
        have hfin0 : (0 : Fin n).val = 0 := Fin.val_zero n
        have hsum1 : (0 : Fin n).val + (n - 1 - (0 : Fin n).val) = n - 1 := by
          simp only [hfin0, Nat.sub_zero, Nat.zero_add]
        have hsum2 : (0 : Fin n).val + n = (0 : Fin n).val + n := rfl
        have h_pair2 : ∀ {C₁ C₂ C₃ C₄ : A} (p₁ : C₁ = C₂) (p₂ : C₂ = C₄)
            (q₁ : C₁ = C₃) (q₂ : C₃ = C₄),
            eqToHom p₁ ≫ eqToHom p₂ = eqToHom q₁ ≫ eqToHom q₂ := by
          intro C₁ C₂ C₃ C₄ p₁ p₂ q₁ q₂; subst p₁ p₂ q₁; simp
        have hstep' : eqToHom (evalObj_of_lt e.functor X.obj (0 : Fin n).isLt).symm ≫
            compEvalD e.functor X.obj X.d (0 : Fin n).val n ≫
            eqToHom (evalObj_add_n_of_lt X.obj (0 : Fin n).isLt) ≫
            eqToHom (nextObj_last_fin e.functor X.obj).symm =
            eqToHom (evalObj_of_lt e.functor X.obj (0 : Fin n).isLt).symm ≫
            compEvalD e.functor X.obj X.d (0 : Fin n).val (n - 1 - (0 : Fin n).val) ≫
            eqToHom ((evalObj_eq_of_eq X.obj hsum1).trans
              (evalObj_of_lt e.functor X.obj (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
            X.d ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ := by
          have hne : n = n - 1 - (0 : Fin n).val + 1 := by
            simp only [hfin0, Nat.sub_zero]; have := pos_of_neZero n; omega
          have hlast_eq : (0 : Fin n).val + (n - 1 - (0 : Fin n).val + 1) =
              (⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ : Fin n).val + 1 := by
            simp only [hfin0, Nat.sub_zero, Nat.zero_add]
          have hstep2 := compDAt_step_right X (0 : Fin n).val (n - 1 - (0 : Fin n).val)
            ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩
            (by simp only [hfin0, Nat.sub_zero, Nat.zero_add])
          have hs' := congrArg (eqToHom (evalObj_of_lt e.functor X.obj (0 : Fin n).isLt).symm ≫ ·)
            hstep2.symm
          rw [compEvalD_congr_len X.obj X.d (0 : Fin n).val hne]
          simp only [Category.assoc] at hs' ⊢
          have h_fin0b : (⟨(0 : Fin n).val, (0 : Fin n).isLt⟩ : Fin n) = 0 := Fin.ext rfl
          have h_end_eq : eqToHom (evalObj_add_n_of_lt X.obj (0 : Fin n).isLt) ≫
              eqToHom (nextObj_last_fin e.functor X.obj).symm =
              eqToHom ((evalObj_add_n_of_lt X.obj (0 : Fin n).isLt).trans
                ((congrArg (fun i ↦ e.functor.obj (X.obj i)) h_fin0b).trans
                  (nextObj_last_fin e.functor X.obj).symm)) := by
            rw [eqToHom_trans]
          have h_mid : eqToHom (congrArg (evalObj e.functor X.obj)
                (congrArg (HAdd.hAdd (0 : Fin n).val) hne.symm)) ≫
              eqToHom ((evalObj_add_n_of_lt X.obj (0 : Fin n).isLt).trans
                ((congrArg (fun i ↦ e.functor.obj (X.obj i)) h_fin0b).trans
                  (nextObj_last_fin e.functor X.obj).symm)) =
              eqToHom (evalObj_eq_of_eq X.obj hlast_eq) ≫
              eqToHom (evalObj_succ_eq_nextObj e.functor X.obj
                ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩) := by
            apply h_pair2
          rw [h_end_eq, h_mid]
          simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using hs'
        have hlhs : eqToHom (thetaObjFamily_of_ge e 0 C hlast_ge) ≫ ω.app C ≫
            e.functor.map g ≫ eqToHom (nextObj_last_fin e.functor X.obj).symm =
            eqToHom (thetaObjFamily_of_ge e 0 C hlast_ge) ≫ g ≫
            eqToHom (evalObj_of_lt e.functor X.obj (0 : Fin n).isLt).symm ≫
            compEvalD e.functor X.obj X.d (0 : Fin n).val (n - 1 - (0 : Fin n).val) ≫
            eqToHom ((evalObj_eq_of_eq X.obj hsum1).trans
              (evalObj_of_lt e.functor X.obj (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
            X.d ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ := by
          rw [← reassoc_of% hnatω, ← reassoc_of% hωs]
          simpa only [Category.assoc] using
            congrArg (eqToHom (thetaObjFamily_of_ge e 0 C hlast_ge) ≫ g ≫ ·) hstep'
        exact hlhs

/-- Left adjunction `(θ^s, pr^s)` for any `s : Fin n`. -/
def thetaAdjEval (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) :
    thetaFunctor e ω hω n s ⊣ eval e.functor ω n s :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun C X ↦
        { toFun := fun φ ↦
            eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C (Nat.not_lt.2 (le_refl _))).symm ≫
              φ.f s
          invFun := thetaAdjEvalInvFun e ω hω s C X
          left_inv := fun φ ↦ hom_ext fun j ↦ by
            let φ' : (thetaObj e ω hω n s C : NFoldFactorization e.functor ω n) ⟶ X := φ
            let fm' : ∀ i : Fin n, thetaObjFamily e s C i ⟶ X.obj i := φ'.f
            let g0 : C ⟶ X.obj s :=
              eqToHom (thetaObjFamily_of_ge e s C (Nat.not_lt.2 (le_refl _))).symm ≫ fm' s
            have hgoal : (if hj : j.val < s.val then
                eqToHom (thetaObjFamily_of_lt e s C hj) ≫
                  e.inverse.map (g0 ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                    compEvalD e.functor X.obj X.d s.val (j.val + n - s.val) ≫
                    eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val + n - s.val) =
                      j.val + n)).trans (evalObj_add_n_of_lt X.obj j.isLt))) ≫
                  e.unitIso.inv.app (X.obj j)
              else
                eqToHom (thetaObjFamily_of_ge e s C hj) ≫ g0 ≫
                  eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                  compEvalD e.functor X.obj X.d s.val (j.val - s.val) ≫
                  eqToHom ((evalObj_eq_of_eq X.obj (by omega : s.val + (j.val - s.val) =
                    j.val)).trans (evalObj_of_lt e.functor X.obj j.isLt))) = fm' j := by
              have hfm_congr : ∀ {j₁ j₂ : Fin n} (h : j₁ = j₂),
                  fm' j₁ = eqToHom (congrArg (thetaObjFamily e s C) h) ≫ fm' j₂ ≫
                    eqToHom (congrArg X.obj h.symm) := by
                intro j₁ j₂ h; subst h; simp
              dsimp only [g0]
              by_cases hj : j.val < s.val
              · rw [dite_eq_left hj]
                have hs_pos : 0 < s.val := by omega
                have hs0_lt : (0 : Fin n).val < s.val := by simp [hs_pos]
                have hlast_raw := theta_hom_forward_step e ω hω s C X φ' (a := s.val)
                  (n - 1 - s.val) (by have := s.isLt; omega) (fun i _ ↦ by omega)
                have hlast : fm' ⟨s.val + (n - 1 - s.val), by have := s.isLt; omega⟩ =
                    eqToHom ((thetaObjFamily_of_ge e s C
                      (by dsimp; have := s.isLt; omega)).trans
                      (thetaObjFamily_of_ge e s C (by dsimp; omega)).symm) ≫
                    fm' ⟨s.val, Nat.lt_of_le_of_lt (Nat.le_add_right s.val
                      (n - 1 - s.val)) (by have := s.isLt; omega)⟩ ≫
                    eqToHom (evalObj_of_lt e.functor X.obj _).symm ≫
                    compEvalD e.functor X.obj X.d s.val (n - 1 - s.val) ≫
                    eqToHom (evalObj_of_lt e.functor X.obj _) := hlast_raw
                have hfin_last : (⟨s.val + (n - 1 - s.val), by have := s.isLt; omega⟩ : Fin n) =
                    ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ :=
                  Fin.ext (by dsimp; have := s.isLt; omega)
                have hcomm_last : thetaDiff e ω s C ⟨n - 1, Nat.sub_lt (pos_of_neZero n)
                      Nat.one_pos⟩ ≫
                    nextMap e.functor fm' ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ =
                    fm' ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                    X.d ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ :=
                  φ'.comm ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩
                rw [nextMap_last_fin e.functor] at hcomm_last
                have hd_last : thetaDiff e ω s C ⟨n - 1, Nat.sub_lt (pos_of_neZero n)
                      Nat.one_pos⟩ =
                    eqToHom (thetaObjFamily_of_ge e s C (by have := s.isLt; dsimp; omega)) ≫
                      e.counitIso.inv.app C ≫
                      eqToHom ((nextObj_last_fin e.functor (thetaObjFamily e s C)).trans
                        (congrArg e.functor.obj (thetaObjFamily_of_lt e s C hs0_lt))).symm := by
                  rw [thetaDiff_def,
                    dite_eq_right (show ¬ n - 1 + 1 < n by have := pos_of_neZero n; omega),
                    dite_eq_left hs_pos]
                rw [hd_last] at hcomm_last
                have evalObj_add_n_zero :
                    evalObj e.functor X.obj (0 + n) = e.functor.obj (X.obj 0) :=
                  (evalObj_add_n e.functor X.obj 0).trans
                    (congrArg e.functor.obj (evalObj_zero e.functor X.obj))
                have hTφ0 : (e.counitIso.inv.app C : C ⟶ _) ≫
                    e.functor.map (eqToHom (thetaObjFamily_of_lt e s C hs0_lt).symm ≫ fm' 0) =
                    eqToHom (thetaObjFamily_of_ge e s C (Nat.not_lt.2 (le_refl _))).symm ≫
                    fm' s ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                    compEvalD e.functor X.obj X.d s.val (n - s.val) ≫
                    eqToHom ((evalObj_eq_of_eq X.obj
                      (by omega : s.val + (n - s.val) = 0 + n)).trans evalObj_add_n_zero) := by
                  have h1 := congrArg (fun u ↦
                    eqToHom (thetaObjFamily_of_ge e s C (by have := s.isLt; dsimp; omega)).symm ≫
                      u ≫ eqToHom (nextObj_last_fin e.functor X.obj)) hcomm_last
                  dsimp only [Functor.id_obj, Functor.comp_obj] at h1
                  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
                    eqToHom_trans, Category.comp_id] at h1
                  rw [e.functor.map_comp, eqToHom_map, h1]
                  have hfins' : (⟨s.val, Nat.lt_of_le_of_lt
                      (Nat.le_add_right s.val (n - 1 - s.val)) (by have := s.isLt; omega)⟩ :
                      Fin n) = s := rfl
                  rw [hfm_congr hfin_last.symm, hlast, hfm_congr hfins']
                  have hstep := compDAt_step_right X s.val (n - 1 - s.val)
                    ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩
                    (by dsimp; have := s.isLt; omega)
                  have hne : n - s.val = (n - 1 - s.val) + 1 := by have := s.isLt; omega
                  have h_inner := congrArg (· ≫ eqToHom (nextObj_last_fin e.functor X.obj)) hstep
                  simp only [Category.assoc, eqToHom_trans] at h_inner
                  have h_pair2 : ∀ {C₁ C₂ C₃ C₄ : A} (p₁ : C₁ = C₂) (p₂ : C₂ = C₄)
                      (q₁ : C₁ = C₃) (q₂ : C₃ = C₄),
                      eqToHom p₁ ≫ eqToHom p₂ = eqToHom q₁ ≫ eqToHom q₂ := by
                    intro C₁ C₂ C₃ C₄ p₁ p₂ q₁ q₂; subst p₁ p₂ q₁; simp
                  have h_eq1 : eqToHom (congrArg (evalObj e.functor X.obj)
                        (congrArg (HAdd.hAdd s.val) hne.symm)) ≫
                      eqToHom ((evalObj_eq_of_eq X.obj
                        (by omega : s.val + (n - s.val) = 0 + n)).trans evalObj_add_n_zero) =
                      eqToHom ((evalObj_eq_of_eq X.obj (by dsimp; have := s.isLt; omega :
                        s.val + (n - 1 - s.val + 1) =
                          (⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ :
                            Fin n).val + 1)).trans
                        (evalObj_succ_eq_nextObj e.functor X.obj
                          ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩)) ≫
                      eqToHom (nextObj_last_fin e.functor X.obj) :=
                    h_pair2 _ _ _ _
                  have h_mid : (eqToHom (congrArg X.obj hfins'.symm) ≫
                      eqToHom (evalObj_of_lt e.functor X.obj _).symm ≫
                      compEvalD e.functor X.obj X.d s.val (n - 1 - s.val) ≫
                      eqToHom (evalObj_of_lt e.functor X.obj _) ≫
                      eqToHom (congrArg X.obj hfin_last) ≫
                      X.d ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                      eqToHom (nextObj_last_fin e.functor X.obj)) =
                      eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                      compEvalD e.functor X.obj X.d s.val (n - s.val) ≫
                      eqToHom ((evalObj_eq_of_eq X.obj
                        (by omega : s.val + (n - s.val) = 0 + n)).trans evalObj_add_n_zero) := by
                    symm
                    rw [compEvalD_congr_len X.obj X.d s.val hne, Category.assoc,
                      h_eq1, eqToHom_trans, ← h_inner]
                    simp only [eqToHom_trans_assoc]
                  simp only [Category.assoc]
                  rw [h_mid]
                  simp only [eqToHom_trans_assoc]
                have hφ0 : eqToHom (thetaObjFamily_of_lt e s C hs0_lt).symm ≫ fm' 0 =
                    e.inverse.map (
                      eqToHom (thetaObjFamily_of_ge e s C (Nat.not_lt.2 (le_refl _))).symm ≫
                      fm' s ≫ eqToHom (evalObj_of_lt e.functor X.obj s.isLt).symm ≫
                      compEvalD e.functor X.obj X.d s.val (n - s.val) ≫
                      eqToHom ((evalObj_eq_of_eq X.obj
                        (by omega : s.val + (n - s.val) = 0 + n)).trans evalObj_add_n_zero)) ≫
                    (e.unitIso.inv.app (X.obj 0) :
                      e.inverse.obj (e.functor.obj (X.obj 0)) ⟶ X.obj 0) := by
                  have h2 := congrArg (fun u ↦ e.inverse.map u ≫
                    (e.unitIso.inv.app (X.obj 0) :
                      e.inverse.obj (e.functor.obj (X.obj 0)) ⟶ X.obj 0)) hTφ0
                  rw [e.inverse.map_comp, Category.assoc] at h2
                  have hnat := e.unitIso.inv.naturality
                    (eqToHom (thetaObjFamily_of_lt e s C hs0_lt).symm ≫ fm' 0)
                  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj,
                    Functor.id_obj] at hnat
                  rw [hnat, ← Category.assoc, triangle_inverse] at h2
                  exact (Category.id_comp _).symm.trans h2
                have hj_step_raw := theta_hom_forward_step e ω hω s C X φ' (a := 0) j.val
                  (by rw [Nat.zero_add]; exact j.isLt) (fun i hi ↦ by omega)
                have hj_step : fm' ⟨0 + j.val, by rw [Nat.zero_add]; exact j.isLt⟩ =
                    eqToHom ((thetaObjFamily_of_lt e s C (by dsimp; omega)).trans
                      (thetaObjFamily_of_lt e s C (by dsimp; omega)).symm) ≫
                    fm' ⟨0, Nat.lt_of_le_of_lt (Nat.le_add_right 0 j.val)
                      (by rw [Nat.zero_add]; exact j.isLt)⟩ ≫
                    eqToHom (evalObj_of_lt e.functor X.obj _).symm ≫
                    compEvalD e.functor X.obj X.d 0 j.val ≫
                    eqToHom (evalObj_of_lt e.functor X.obj
                      (by rw [Nat.zero_add]; exact j.isLt)) := hj_step_raw
                have hfinj : (⟨0 + j.val, by rw [Nat.zero_add]; exact j.isLt⟩ : Fin n) = j :=
                  Fin.ext (Nat.zero_add _)
                have hfin0' : (⟨0, Nat.lt_of_le_of_lt (Nat.le_add_right 0 j.val)
                    (by rw [Nat.zero_add]; exact j.isLt)⟩ : Fin n) = 0 := Fin.ext rfl
                have hj_eq : fm' j =
                    eqToHom (thetaObjFamily_of_lt e s C hj) ≫
                    (eqToHom (thetaObjFamily_of_lt e s C hs0_lt).symm ≫ fm' 0) ≫
                    eqToHom (evalObj_zero e.functor X.obj).symm ≫
                    compEvalD e.functor X.obj X.d 0 j.val ≫
                    eqToHom ((evalObj_eq_of_eq X.obj (Nat.zero_add j.val)).trans
                      (evalObj_of_lt e.functor X.obj j.isLt)) := by
                  rw [hfm_congr hfinj.symm, hj_step, hfm_congr hfin0']
                  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
                rw [hj_eq, hφ0]
                dsimp only [Functor.comp_obj, Functor.id_obj]
                have hnat := e.unitIso.inv.naturality
                  (eqToHom (evalObj_zero e.functor X.obj).symm ≫
                    compEvalD e.functor X.obj X.d 0 j.val ≫
                    eqToHom ((evalObj_eq_of_eq X.obj (Nat.zero_add j.val)).trans
                      (evalObj_of_lt e.functor X.obj j.isLt)))
                dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj,
                  Functor.id_obj] at hnat
                rw [Category.assoc (e.inverse.map _), ← hnat,
                  ← Category.assoc (e.inverse.map _), ← e.inverse.map_comp]
                congr 2
                rw [compDAt_split X s.val (n - s.val) j.val (j.val + n - s.val) (by omega),
                  compEvalD_congr_start X.obj X.d
                    (show s.val + (n - s.val) = 0 + n by omega) j.val,
                  compEvalD_add_n]
                simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
                  eqToHom_trans]
              · rw [dite_eq_right hj]
                have hj_step_raw := theta_hom_forward_step e ω hω s C X φ' (a := s.val)
                  (j.val - s.val) (by have := j.isLt; omega) (fun i _ ↦ by omega)
                have hj_step : fm' ⟨s.val + (j.val - s.val), by have := j.isLt; omega⟩ =
                    eqToHom ((thetaObjFamily_of_ge e s C (by dsimp; omega)).trans
                      (thetaObjFamily_of_ge e s C (by dsimp; omega)).symm) ≫
                    fm' ⟨s.val, Nat.lt_of_le_of_lt (Nat.le_add_right s.val
                      (j.val - s.val)) (by have := j.isLt; omega)⟩ ≫
                    eqToHom (evalObj_of_lt e.functor X.obj _).symm ≫
                    compEvalD e.functor X.obj X.d s.val (j.val - s.val) ≫
                    eqToHom (evalObj_of_lt e.functor X.obj _) := hj_step_raw
                have hfinj : (⟨s.val + (j.val - s.val), by have := j.isLt; omega⟩ : Fin n) = j :=
                  Fin.ext (by dsimp; omega)
                have hfins : (⟨s.val, Nat.lt_of_le_of_lt (Nat.le_add_right s.val (j.val - s.val))
                    (by have := j.isLt; omega)⟩ : Fin n) = s := rfl
                rw [hfm_congr hfinj.symm, hj_step, hfm_congr hfins]
                simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
            exact hgoal
          right_inv := fun g ↦ by
            let g' : C ⟶ X.obj s := g
            suffices eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C
                  (Nat.not_lt.2 (le_refl _))).symm ≫
                (thetaAdjEvalInvFun e ω hω s C X g').f s = g' from this
            dsimp only [thetaAdjEvalInvFun]
            rw [dite_eq_right (Nat.not_lt.2 (le_refl _)),
              compEvalD_congr_len X.obj X.d s.val (Nat.sub_self s.val), compEvalD_zero]
            simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl,
              eqToHom_trans, Category.comp_id] }
      homEquiv_naturality_left_symm := fun {C₁ C₂ X} f g ↦ hom_ext fun j ↦ by
        let g' : C₂ ⟶ X.obj s := g
        suffices (thetaAdjEvalInvFun e ω hω s C₁ X (f ≫ g')).f j =
            (((thetaFunctor e ω hω n s).map f) ≫ thetaAdjEvalInvFun e ω hω s C₂ X g').f j from this
        dsimp only [thetaAdjEvalInvFun, comp_f]
        by_cases hj : j.val < s.val
        · rw [dite_eq_left hj, dite_eq_left hj, thetaFunctor_map_f_of_lt _ _ _ _ _ _ hj]
          simp only [e.inverse.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
        · rw [dite_eq_right hj, dite_eq_right hj, thetaFunctor_map_f_of_ge _ _ _ _ _ _ hj]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      homEquiv_naturality_right := fun {C X₁ X₂} φ h ↦ by
        suffices eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C
              (Nat.not_lt.2 (le_refl _))).symm ≫ (φ ≫ h).f s =
            (eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C
              (Nat.not_lt.2 (le_refl _))).symm ≫ φ.f s) ≫ h.f s from this
        rw [comp_f, Category.assoc] }

theorem thetaAdjEval_homEquiv_symm_f_self (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (C : A) (X : NFoldFactorization e.functor ω n)
    (g : C ⟶ X.obj s) :
    (((thetaAdjEval e ω hω n s).homEquiv C X).symm g).f s =
      eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C (Nat.not_lt.2 (le_refl _))) ≫ g := by
  unfold thetaAdjEval
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change (thetaAdjEvalInvFun e ω hω s C X g).f s = _
  dsimp only [thetaAdjEvalInvFun]
  rw [dite_eq_right (Nat.not_lt.2 (le_refl _)),
    compEvalD_congr_len X.obj X.d s.val (Nat.sub_self s.val), compEvalD_zero]
  simp only [Category.id_comp, eqToHom_refl, eqToHom_trans, Category.comp_id]

/-- Forward transpose `X ⟶ θ^0(C)` of a morphism `g : X.obj (n - 1) ⟶ C`. -/
def evalLastAdjThetaZeroToFun (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    {n : ℕ} [NeZero n] (X : NFoldFactorization e.functor ω n) (C : A)
    (g : X.obj ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ⟶ C) :
    X ⟶ (thetaFunctor e ω hω n 0).obj C where
  f j :=
    eqToHom (evalObj_of_lt e.functor X.obj j.isLt).symm ≫
      compEvalD e.functor X.obj X.d j.val (n - 1 - j.val) ≫
      eqToHom ((evalObj_eq_of_eq X.obj
        (by have := j.isLt; omega : j.val + (n - 1 - j.val) = n - 1)).trans
        (evalObj_of_lt e.functor X.obj
          (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos))) ≫
      g ≫ eqToHom (thetaFunctor_obj_obj_zero e ω hω n C j).symm
  comm j := by
    let fm : ∀ i : Fin n, X.obj i ⟶ thetaObjFamily e 0 C i := fun i ↦
      eqToHom (evalObj_of_lt e.functor X.obj i.isLt).symm ≫
        compEvalD e.functor X.obj X.d i.val (n - 1 - i.val) ≫
        eqToHom ((evalObj_eq_of_eq X.obj (by have := i.isLt; omega : i.val + (n - 1 - i.val) =
          n - 1)).trans (evalObj_of_lt e.functor X.obj
          (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
        g ≫ eqToHom (thetaObjFamily_zero_eq e C i).symm
    change X.d j ≫ nextMap e.functor fm j = fm j ≫ thetaDiff e ω 0 C j
    by_cases hjn : j.val + 1 < n
    · rw [nextMap_of_lt e.functor fm hjn, thetaDiff_def]; dsimp only [fm]
      rw [dite_eq_left hjn,
        dite_eq_right (show ¬ j.val + 1 < (0 : Fin n).val by
          rw [Fin.val_zero]; exact Nat.not_lt_zero _),
        dite_eq_right (show ¬ j.val + 1 = (0 : Fin n).val by
          rw [Fin.val_zero]; exact Nat.succ_ne_zero _)]
      simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      have hstep := compDAt_step_left X j (n - 1 - (j.val + 1))
      rw [compEvalD_congr_len X.obj X.d j.val
        (show n - 1 - j.val = (n - 1 - (j.val + 1)) + 1 by omega), reassoc_of% hstep]
      simp only [Category.assoc, eqToHom_trans_assoc]
    · rw [nextMap_of_not_lt e.functor fm hjn, thetaDiff_def]; dsimp only [fm]
      rw [dite_eq_right hjn,
        dite_eq_right (show ¬ 0 < (0 : Fin n).val by rw [Fin.val_zero]; exact Nat.not_lt_zero _)]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, eqToHom_trans]
      have hjfin : j = ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ :=
        Fin.ext (by dsimp; have := j.isLt; omega)
      subst hjfin
      dsimp only
      rw [compEvalD_congr_len X.obj X.d (n - 1) (Nat.sub_self _), compEvalD_zero]
      simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]
      have hnatω := ω.naturality g; dsimp only [Functor.id_map] at hnatω
      rw [reassoc_of% hnatω]
      have hωlast := compDAt_omega_obj hω X ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩
      rw [← reassoc_of% hωlast, compEvalD_congr_len X.obj X.d (n - 1)
          (show n = (n - 1) + 1 by have := pos_of_neZero n; omega), Category.assoc,
        compDAt_step_left'_assoc X ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ (n - 1),
        compEvalD_congr_start X.obj X.d
          (show n - 1 + 1 = 0 + n by have := pos_of_neZero n; omega) (n - 1),
        compEvalD_add_n]
      simp only [Fin.val_zero, Nat.sub_zero, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Right adjunction `(pr^{n-1}, θ^0)` from Lemma 4.5. -/
def evalLastAdjThetaZero (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] :
    eval e.functor ω n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ⊣
      thetaFunctor e ω hω n 0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X C ↦
        { toFun := evalLastAdjThetaZeroToFun e ω hω X C
          invFun := fun φ ↦
            CategoryStruct.comp
              (X := X.obj ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩)
              (φ.f ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩)
              (eqToHom (thetaFunctor_obj_obj_zero e ω hω n C _))
          left_inv := fun g ↦ by
            let g' : X.obj ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ⟶
              C := g
            suffices (evalLastAdjThetaZeroToFun e ω hω X C g').f
                  ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≫
                eqToHom (thetaFunctor_obj_obj_zero e ω hω n C _) = g' from this
            dsimp only [evalLastAdjThetaZeroToFun]
            rw [compEvalD_congr_len X.obj X.d (n - 1) (Nat.sub_self _), compEvalD_zero]
            simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              eqToHom_trans, Category.comp_id]
          right_inv := fun φ ↦ hom_ext fun j ↦ by
            dsimp only [evalLastAdjThetaZeroToFun]
            have hb_raw := hom_theta_backward_step e ω hω 0 C X φ
              (Nat.sub_lt (pos_of_neZero n) Nat.one_pos) (n - 1 - j.val)
              (Nat.sub_le _ _) (fun i _ ↦ by change _ ≠ 0; omega)
            have hb : φ.f ⟨n - 1 - (n - 1 - j.val), by omega⟩ =
                eqToHom (evalObj_of_lt e.functor X.obj (by omega)).symm ≫
                compEvalD e.functor X.obj X.d (n - 1 - (n - 1 - j.val)) (n - 1 - j.val) ≫
                eqToHom ((evalObj_eq_of_eq X.obj
                  (by omega : n - 1 - (n - 1 - j.val) + (n - 1 - j.val) = n - 1)).trans
                  (evalObj_of_lt e.functor X.obj
                    (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
                φ.f ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                eqToHom ((thetaFunctor_obj_obj_zero e ω hω n C _).trans
                  (thetaFunctor_obj_obj_zero e ω hω n C _).symm) := hb_raw
            have hsub : n - 1 - (n - 1 - j.val) = j.val := by have := j.isLt; omega
            have hcast : ∀ {a : ℕ} (ha : a < n) (heq : a = j.val),
                φ.f ⟨a, ha⟩ =
                  eqToHom (evalObj_of_lt e.functor X.obj ha).symm ≫
                  compEvalD e.functor X.obj X.d a (n - 1 - j.val) ≫
                  eqToHom ((evalObj_eq_of_eq X.obj (by omega : a + (n - 1 - j.val) = n - 1)).trans
                    (evalObj_of_lt e.functor X.obj
                      (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
                  φ.f ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                  eqToHom ((thetaFunctor_obj_obj_zero e ω hω n C _).trans
                    (thetaFunctor_obj_obj_zero e ω hω n C _).symm) →
                φ.f j =
                  eqToHom (evalObj_of_lt e.functor X.obj j.isLt).symm ≫
                  compEvalD e.functor X.obj X.d j.val (n - 1 - j.val) ≫
                  eqToHom ((evalObj_eq_of_eq X.obj
                    (by have := j.isLt; omega : j.val + (n - 1 - j.val) = n - 1)).trans
                    (evalObj_of_lt e.functor X.obj
                      (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
                  φ.f ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                  eqToHom ((thetaFunctor_obj_obj_zero e ω hω n C _).trans
                    (thetaFunctor_obj_obj_zero e ω hω n C _).symm) := by
              rintro a ha rfl h; exact h
            rw [hcast (by omega) hsub hb]
            simp only [Category.assoc, eqToHom_trans] }
      homEquiv_naturality_left_symm := fun {X₁ X₂ C} f φ ↦ by
        suffices (f ≫ φ).f _ ≫ eqToHom (thetaFunctor_obj_obj_zero e ω hω n C _) =
            f.f _ ≫ φ.f _ ≫ eqToHom (thetaFunctor_obj_obj_zero e ω hω n C _) from this
        rw [comp_f, Category.assoc]
      homEquiv_naturality_right := fun {X C₁ C₂} g f ↦ hom_ext fun j ↦ by
        let g' : X.obj ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ⟶
          C₁ := g
        suffices (evalLastAdjThetaZeroToFun e ω hω X C₂ (g' ≫ f)).f j =
            (evalLastAdjThetaZeroToFun e ω hω X C₁ g' ≫
              (thetaFunctor e ω hω n 0).map f).f j from this
        dsimp only [evalLastAdjThetaZeroToFun, comp_f]
        rw [thetaFunctor_map_f_of_ge _ _ _ _ _ _
          (by rw [Fin.val_zero]; exact Nat.not_lt_zero _)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }

theorem evalLastAdjThetaZero_homEquiv_f_last (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (X : NFoldFactorization e.functor ω n) (C : A)
    (g : X.obj ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ⟶ C) :
    ((evalLastAdjThetaZero e ω hω n).homEquiv X C g).f
        ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ =
      g ≫ eqToHom (thetaFunctor_obj_obj_zero e ω hω n C _).symm := by
  unfold evalLastAdjThetaZero
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change (evalLastAdjThetaZeroToFun e ω hω X C g).f _ = _
  dsimp only [evalLastAdjThetaZeroToFun]
  rw [compEvalD_congr_len X.obj X.d (n - 1) (Nat.sub_self _), compEvalD_zero]
  simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]

/-- Forward transpose `X ⟶ θ^s(C)` of `g : T(X.obj (s - 1)) ⟶ C` for `0 < s`. -/
def evalPrevAdjThetaToFun (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    {n : ℕ} [NeZero n] (s : Fin n) (hs : 0 < s.val)
    (X : NFoldFactorization e.functor ω n) (C : A)
    (g : e.functor.obj (X.obj ⟨s.val - 1, by omega⟩) ⟶ C) :
    X ⟶ (thetaFunctor e ω hω n s).obj C where
  f j :=
    if hj : j.val < s.val then
      eqToHom (evalObj_of_lt e.functor X.obj j.isLt).symm ≫
        compEvalD e.functor X.obj X.d j.val (s.val - 1 - j.val) ≫
        eqToHom ((evalObj_eq_of_eq X.obj (by omega : j.val + (s.val - 1 - j.val) = s.val - 1)).trans
          (evalObj_of_lt e.functor X.obj (by omega : s.val - 1 < n))) ≫
        e.unitIso.hom.app (X.obj ⟨s.val - 1, by omega⟩) ≫
        e.inverse.map g ≫ eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C hj).symm
    else
      eqToHom (evalObj_of_lt e.functor X.obj j.isLt).symm ≫
        compEvalD e.functor X.obj X.d j.val (s.val - 1 + n - j.val) ≫
        eqToHom ((evalObj_eq_of_eq X.obj (by omega : j.val + (s.val - 1 + n - j.val) =
          (s.val - 1) + n)).trans (evalObj_add_n_of_lt X.obj (by omega : s.val - 1 < n))) ≫
        g ≫ eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C hj).symm
  comm j := by
    let fm : ∀ i : Fin n, X.obj i ⟶ thetaObjFamily e s C i := fun i ↦
      if hj : i.val < s.val then
        eqToHom (evalObj_of_lt e.functor X.obj i.isLt).symm ≫
          compEvalD e.functor X.obj X.d i.val (s.val - 1 - i.val) ≫
          eqToHom ((evalObj_eq_of_eq X.obj (by omega : i.val + (s.val - 1 - i.val) =
            s.val - 1)).trans (evalObj_of_lt e.functor X.obj (by omega : s.val - 1 < n))) ≫
          e.unitIso.hom.app (X.obj ⟨s.val - 1, by omega⟩) ≫
          e.inverse.map g ≫ eqToHom (thetaObjFamily_of_lt e s C hj).symm
      else
        eqToHom (evalObj_of_lt e.functor X.obj i.isLt).symm ≫
          compEvalD e.functor X.obj X.d i.val (s.val - 1 + n - i.val) ≫
          eqToHom ((evalObj_eq_of_eq X.obj (by omega : i.val + (s.val - 1 + n - i.val) =
            (s.val - 1) + n)).trans (evalObj_add_n_of_lt X.obj (by omega : s.val - 1 < n))) ≫
          g ≫ eqToHom (thetaObjFamily_of_ge e s C hj).symm
    change X.d j ≫ nextMap e.functor fm j = fm j ≫ thetaDiff e ω s C j
    by_cases hjn : j.val + 1 < n
    · rw [nextMap_of_lt e.functor fm hjn, thetaDiff_def, dite_eq_left hjn]; dsimp only [fm]
      by_cases h1 : j.val + 1 < s.val
      · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left (show j.val < s.val by omega)]
        simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        have hstep := compDAt_step_left X j (s.val - 1 - (j.val + 1))
        rw [compEvalD_congr_len X.obj X.d j.val
          (show s.val - 1 - j.val = (s.val - 1 - (j.val + 1)) + 1 by omega),
          reassoc_of% hstep]
        simp only [Category.assoc, eqToHom_trans_assoc]
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : j.val + 1 = s.val
        · rw [dite_eq_left h2, dite_eq_left (show j.val < s.val by omega)]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            eqToHom_trans]
          have hjfin : j = ⟨s.val - 1, by clear j fm hjn h1 h2; omega⟩ :=
            Fin.ext (by dsimp; omega)
          subst hjfin
          dsimp only
          rw [compEvalD_congr_len X.obj X.d (s.val - 1) (Nat.sub_self _), compEvalD_zero]
          simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]
          have hnatω := (omegaInv e ω).naturality g; dsimp only [Functor.id_map] at hnatω
          rw [reassoc_of% hnatω, ← unitInv_comp_omega_assoc e ω hω,
            e.unitIso.hom_inv_id_app_assoc]
          have hωprev := compDAt_omega_obj hω X ⟨s.val - 1, by omega⟩
          rw [← reassoc_of% hωprev, compEvalD_congr_len X.obj X.d (s.val - 1)
              (show n = (s.val - 1 + n - (s.val - 1 + 1)) + 1 by omega)]
          have hstep := compDAt_step_left X ⟨s.val - 1, by omega⟩
            (s.val - 1 + n - (s.val - 1 + 1))
          rw [reassoc_of% hstep]
          simp only [Category.assoc, eqToHom_trans_assoc]
        · rw [dite_eq_right h2, dite_eq_right (show ¬ j.val < s.val by omega)]
          simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
          have hstep := compDAt_step_left X j (s.val - 1 + n - (j.val + 1))
          rw [compEvalD_congr_len X.obj X.d j.val
            (show s.val - 1 + n - j.val = (s.val - 1 + n - (j.val + 1)) + 1 by omega),
            reassoc_of% hstep]
          simp only [Category.assoc, eqToHom_trans_assoc]
    · rw [nextMap_of_not_lt e.functor fm hjn, thetaDiff_def]; dsimp only [fm]
      rw [dite_eq_right hjn, dite_eq_left hs,
        dite_eq_left (show (0 : Fin n).val < s.val by rw [Fin.val_zero]; exact hs),
        dite_eq_right (show ¬ j.val < s.val by have := j.isLt; have := s.isLt; omega)]
      simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, eqToHom_trans]
      have hnatη := e.counitIso.inv.naturality g
      dsimp only [Functor.id_map, Functor.comp_map] at hnatη
      rw [functor_map_unitIso_hom, ← reassoc_of% hnatη,
        compEvalD_congr_len X.obj X.d j.val
          (show s.val - 1 + n - j.val = (s.val - 1) + 1 by have := j.isLt; omega),
        Category.assoc, compDAt_step_left'_assoc X j (s.val - 1),
        compEvalD_congr_start X.obj X.d (show j.val + 1 = 0 + n by have := j.isLt; omega)
          (s.val - 1), compEvalD_add_n]
      simp only [Fin.val_zero, Nat.sub_zero, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Right adjunction `(pr^{s-1} ⋙ T, θ^s)` for any `s : Fin n` with `0 < s.val`. -/
def evalPrevCompFunctorAdjTheta (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (hs : 0 < s.val) :
    (eval e.functor ω n ⟨s.val - 1, by omega⟩ ⋙ e.functor) ⊣ thetaFunctor e ω hω n s :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X C ↦
        { toFun := evalPrevAdjThetaToFun e ω hω s hs X C
          invFun := fun φ ↦
            CategoryStruct.comp
              (X := e.functor.obj (X.obj ⟨s.val - 1, by omega⟩))
              (e.functor.map (X := X.obj ⟨s.val - 1, by omega⟩)
                (CategoryStruct.comp (X := X.obj ⟨s.val - 1, by omega⟩)
                  (φ.f ⟨s.val - 1, by omega⟩)
                  (eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C (by dsimp; omega)))))
              (e.counitIso.hom.app C)
          left_inv := fun g ↦ by
            let g' : e.functor.obj (X.obj ⟨s.val - 1, by omega⟩) ⟶ C := g
            suffices e.functor.map (((evalPrevAdjThetaToFun e ω hω s hs X C g').f
                  ⟨s.val - 1, by omega⟩ : X.obj ⟨s.val - 1, by omega⟩ ⟶ _) ≫
                eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C (by dsimp; omega))) ≫
                e.counitIso.hom.app C = g' from this
            dsimp only [evalPrevAdjThetaToFun]
            rw [dite_eq_left (show (⟨s.val - 1, by omega⟩ : Fin n).val < s.val by dsimp; omega),
              compEvalD_congr_len X.obj X.d (s.val - 1) (Nat.sub_self _), compEvalD_zero]
            simp only [Category.id_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              eqToHom_trans, Category.comp_id, Functor.map_comp]
            have hnat := e.counitIso.hom.naturality g'
            dsimp only [Functor.comp_map, Functor.id_map] at hnat
            rw [hnat, functor_map_unitIso_hom, e.counitIso.inv_hom_id_app_assoc]
          right_inv := fun φ ↦ hom_ext fun j ↦ by
            dsimp only [evalPrevAdjThetaToFun]
            by_cases hj : j.val < s.val
            · rw [dite_eq_left hj]
              have hb_raw := hom_theta_backward_step e ω hω s C X φ (by omega : s.val - 1 < n)
                (s.val - 1 - j.val) (Nat.sub_le _ _) (fun i hi ↦ by omega)
              have hb : φ.f ⟨s.val - 1 - (s.val - 1 - j.val), by omega⟩ =
                  eqToHom (evalObj_of_lt e.functor X.obj (by omega)).symm ≫
                  compEvalD e.functor X.obj X.d (s.val - 1 - (s.val - 1 - j.val))
                    (s.val - 1 - j.val) ≫
                  eqToHom ((evalObj_eq_of_eq X.obj
                    (by omega : s.val - 1 - (s.val - 1 - j.val) + (s.val - 1 - j.val) =
                      s.val - 1)).trans
                    (evalObj_of_lt e.functor X.obj (by omega : s.val - 1 < n))) ≫
                  φ.f ⟨s.val - 1, by omega⟩ ≫
                  eqToHom ((thetaFunctor_obj_obj_of_lt e ω hω n s C
                    (j := ⟨s.val - 1, by omega⟩) (by dsimp; omega)).trans
                    (thetaFunctor_obj_obj_of_lt e ω hω n s C
                      (j := ⟨s.val - 1 - (s.val - 1 - j.val), by omega⟩)
                      (by dsimp; omega)).symm) := hb_raw
              have hsub : s.val - 1 - (s.val - 1 - j.val) = j.val := by omega
              have hcast : ∀ {a : ℕ} (ha : a < n) (heq : a = j.val),
                  φ.f ⟨a, ha⟩ =
                    eqToHom (evalObj_of_lt e.functor X.obj ha).symm ≫
                    compEvalD e.functor X.obj X.d a (s.val - 1 - j.val) ≫
                    eqToHom ((evalObj_eq_of_eq X.obj (by omega : a + (s.val - 1 - j.val) =
                      s.val - 1)).trans
                      (evalObj_of_lt e.functor X.obj (by omega : s.val - 1 < n))) ≫
                    φ.f ⟨s.val - 1, by omega⟩ ≫
                    eqToHom ((thetaFunctor_obj_obj_of_lt e ω hω n s C
                      (j := ⟨s.val - 1, by omega⟩) (by dsimp; omega)).trans
                      (thetaFunctor_obj_obj_of_lt e ω hω n s C
                        (j := ⟨a, ha⟩) (by dsimp; omega)).symm) →
                  φ.f j =
                    eqToHom (evalObj_of_lt e.functor X.obj j.isLt).symm ≫
                    compEvalD e.functor X.obj X.d j.val (s.val - 1 - j.val) ≫
                    eqToHom ((evalObj_eq_of_eq X.obj (by omega : j.val + (s.val - 1 - j.val) =
                      s.val - 1)).trans
                      (evalObj_of_lt e.functor X.obj (by omega : s.val - 1 < n))) ≫
                    φ.f ⟨s.val - 1, by omega⟩ ≫
                    eqToHom ((thetaFunctor_obj_obj_of_lt e ω hω n s C
                      (j := ⟨s.val - 1, by omega⟩) (by dsimp; omega)).trans
                      (thetaFunctor_obj_obj_of_lt e ω hω n s C hj).symm) := by
                rintro a ha rfl h; exact h
              rw [hcast (by omega) hsub hb]
              have hnat := e.unitIso.hom.naturality
                ((φ.f ⟨s.val - 1, by omega⟩ : X.obj ⟨s.val - 1, by omega⟩ ⟶ _) ≫
                  eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C (by dsimp; omega)))
              dsimp only [Functor.id_map, Functor.comp_map] at hnat
              rw [e.inverse.map_comp, Category.assoc, ← reassoc_of% hnat,
                unitIso_hom_inverse_counitIso_hom_assoc]
              simp only [eqToHom_trans]
            · rw [dite_eq_right hj]
              have hs0_lt : (0 : Fin n).val < s.val := by rw [Fin.val_zero]; exact hs
              have hb_ge_raw := hom_theta_backward_step e ω hω s C X φ
                (Nat.sub_lt (pos_of_neZero n) Nat.one_pos) (n - 1 - j.val)
                (Nat.sub_le _ _) (fun i _ ↦ by have := j.isLt; omega)
              have hb_ge : φ.f ⟨n - 1 - (n - 1 - j.val), by omega⟩ =
                  eqToHom (evalObj_of_lt e.functor X.obj (by omega)).symm ≫
                  compEvalD e.functor X.obj X.d (n - 1 - (n - 1 - j.val)) (n - 1 - j.val) ≫
                  eqToHom ((evalObj_eq_of_eq X.obj
                    (by omega : n - 1 - (n - 1 - j.val) + (n - 1 - j.val) = n - 1)).trans
                    (evalObj_of_lt e.functor X.obj
                      (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
                  φ.f ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                  eqToHom ((thetaFunctor_obj_obj_of_ge e ω hω n s C
                    (by have := s.isLt; dsimp; omega)).trans
                    (thetaFunctor_obj_obj_of_ge e ω hω n s C
                      (j := ⟨n - 1 - (n - 1 - j.val), by omega⟩)
                      (by dsimp; omega)).symm) := hb_ge_raw
              have hsub : n - 1 - (n - 1 - j.val) = j.val := by have := j.isLt; omega
              have hcast_ge : ∀ {a : ℕ} (ha : a < n) (heq : a = j.val),
                  φ.f ⟨a, ha⟩ =
                    eqToHom (evalObj_of_lt e.functor X.obj ha).symm ≫
                    compEvalD e.functor X.obj X.d a (n - 1 - j.val) ≫
                    eqToHom ((evalObj_eq_of_eq X.obj (by omega : a + (n - 1 - j.val) = n - 1)).trans
                      (evalObj_of_lt e.functor X.obj
                        (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
                    φ.f ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                    eqToHom ((thetaFunctor_obj_obj_of_ge e ω hω n s C
                      (by have := s.isLt; dsimp; omega)).trans
                      (thetaFunctor_obj_obj_of_ge e ω hω n s C
                        (j := ⟨a, ha⟩) (by dsimp; omega)).symm) →
                  φ.f j =
                    eqToHom (evalObj_of_lt e.functor X.obj j.isLt).symm ≫
                    compEvalD e.functor X.obj X.d j.val (n - 1 - j.val) ≫
                    eqToHom ((evalObj_eq_of_eq X.obj
                      (by have := j.isLt; omega : j.val + (n - 1 - j.val) = n - 1)).trans
                      (evalObj_of_lt e.functor X.obj
                        (Nat.sub_lt (pos_of_neZero n) Nat.one_pos))) ≫
                    φ.f ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                    eqToHom ((thetaFunctor_obj_obj_of_ge e ω hω n s C
                      (by have := s.isLt; dsimp; omega)).trans
                      (thetaFunctor_obj_obj_of_ge e ω hω n s C hj).symm) := by
                rintro a ha rfl h; exact h
              have hb0_raw := hom_theta_backward_step e ω hω s C X φ (by omega : s.val - 1 < n)
                (s.val - 1) (le_refl _) (fun i hi ↦ by omega)
              have hb0 : φ.f ⟨s.val - 1 - (s.val - 1), by omega⟩ =
                  eqToHom (evalObj_of_lt e.functor X.obj (by omega)).symm ≫
                  compEvalD e.functor X.obj X.d (s.val - 1 - (s.val - 1)) (s.val - 1) ≫
                  eqToHom ((evalObj_eq_of_eq X.obj
                    (by omega : s.val - 1 - (s.val - 1) + (s.val - 1) = s.val - 1)).trans
                    (evalObj_of_lt e.functor X.obj (by omega : s.val - 1 < n))) ≫
                  φ.f ⟨s.val - 1, by omega⟩ ≫
                  eqToHom ((thetaFunctor_obj_obj_of_lt e ω hω n s C
                    (j := ⟨s.val - 1, by omega⟩) (by dsimp; omega)).trans
                    (thetaFunctor_obj_obj_of_lt e ω hω n s C
                      (j := ⟨s.val - 1 - (s.val - 1), by omega⟩)
                      (by dsimp; omega)).symm) := hb0_raw
              have hcast0 : ∀ {a : ℕ} (ha : a < n) (heq : a = 0),
                  φ.f ⟨a, ha⟩ =
                    eqToHom (evalObj_of_lt e.functor X.obj ha).symm ≫
                    compEvalD e.functor X.obj X.d a (s.val - 1) ≫
                    eqToHom ((evalObj_eq_of_eq X.obj (by omega : a + (s.val - 1) = s.val - 1)).trans
                      (evalObj_of_lt e.functor X.obj (by omega : s.val - 1 < n))) ≫
                    φ.f ⟨s.val - 1, by omega⟩ ≫
                    eqToHom ((thetaFunctor_obj_obj_of_lt e ω hω n s C
                      (j := ⟨s.val - 1, by omega⟩) (by dsimp; omega)).trans
                      (thetaFunctor_obj_obj_of_lt e ω hω n s C
                        (j := ⟨a, ha⟩) (by dsimp; omega)).symm) →
                  φ.f 0 =
                    eqToHom (evalObj_zero e.functor X.obj).symm ≫
                    compEvalD e.functor X.obj X.d 0 (s.val - 1) ≫
                    eqToHom ((evalObj_eq_of_eq X.obj (Nat.zero_add _)).trans
                      (evalObj_of_lt e.functor X.obj (by omega : s.val - 1 < n))) ≫
                    φ.f ⟨s.val - 1, by omega⟩ ≫
                    eqToHom ((thetaFunctor_obj_obj_of_lt e ω hω n s C
                      (j := ⟨s.val - 1, by omega⟩) (by dsimp; omega)).trans
                      (thetaFunctor_obj_obj_of_lt e ω hω n s C hs0_lt).symm) := by
                rintro a ha rfl h
                have hφ_congr : ∀ {j₁ j₂ : Fin n} (p : j₁ = j₂),
                    φ.f j₁ = eqToHom (congrArg X.obj p) ≫ φ.f j₂ ≫
                      eqToHom (congrArg ((thetaFunctor e ω hω n s).obj C).obj p.symm) := by
                  rintro _ _ rfl; simp
                have h0 : (0 : Fin n) = ⟨0, ha⟩ := Fin.ext rfl
                rw [hφ_congr h0, h]
                simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
              have hφ0 := hcast0 (by omega) (Nat.sub_self _) hb0
              have hc := φ.comm ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩
              rw [nextMap_last_fin e.functor] at hc
              have hd_last : ((thetaFunctor e ω hω n s).obj C).d
                    ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ =
                  eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C
                    (by have := s.isLt; dsimp; omega)) ≫
                    e.counitIso.inv.app C ≫
                    eqToHom ((nextObj_last_fin e.functor
                      ((thetaFunctor e ω hω n s).obj C).obj).trans
                      (congrArg e.functor.obj
                        (thetaFunctor_obj_obj_of_lt e ω hω n s C hs0_lt))).symm := by
                have hd' : thetaDiff e ω s C
                      ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ =
                    eqToHom (thetaObjFamily_of_ge e s C (by have := s.isLt; dsimp; omega)) ≫
                      e.counitIso.inv.app C ≫
                      eqToHom ((nextObj_last_fin e.functor (thetaObjFamily e s C)).trans
                        (congrArg e.functor.obj (thetaObjFamily_of_lt e s C hs0_lt))).symm := by
                  rw [thetaDiff_def,
                    dite_eq_right (show ¬ n - 1 + 1 < n by have := pos_of_neZero n; omega),
                    dite_eq_left hs]
                exact hd'
              rw [hd_last] at hc
              have hlast_eq : φ.f ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ ≫
                  eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C
                    (by have := s.isLt; dsimp; omega)) =
                  eqToHom (evalObj_of_lt e.functor X.obj
                    (Nat.sub_lt (pos_of_neZero n) Nat.one_pos)).symm ≫
                  compEvalD e.functor X.obj X.d (n - 1) s.val ≫
                  eqToHom ((evalObj_eq_of_eq X.obj (by omega : n - 1 + s.val =
                    (s.val - 1) + n)).trans
                    (evalObj_add_n_of_lt X.obj (by omega : s.val - 1 < n))) ≫
                  e.functor.map (X := X.obj ⟨s.val - 1, by omega⟩)
                    (CategoryStruct.comp (X := X.obj ⟨s.val - 1, by omega⟩)
                      (φ.f ⟨s.val - 1, by omega⟩)
                      (eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C (by dsimp; omega)))) ≫
                  e.counitIso.hom.app C := by
                have h1 := congrArg (fun u ↦
                  u ≫ eqToHom (nextObj_last_fin e.functor
                      ((thetaFunctor e ω hω n s).obj C).obj) ≫
                    eqToHom (congrArg e.functor.obj
                      (thetaFunctor_obj_obj_of_lt e ω hω n s C hs0_lt)) ≫
                    e.counitIso.hom.app C) hc
                simp only [Functor.id_obj, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
                  Category.id_comp, e.counitIso.inv_hom_id_app, Category.comp_id] at h1
                rw [← h1, hφ0, compEvalD_congr_len X.obj X.d (n - 1)
                    (show s.val = (s.val - 1) + 1 by omega),
                  Category.assoc,
                  compDAt_step_left'_assoc X
                    ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩ (s.val - 1),
                  compEvalD_congr_start X.obj X.d
                    (show n - 1 + 1 = 0 + n by have := pos_of_neZero n; omega) (s.val - 1),
                  compEvalD_add_n]
                simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
                  eqToHom_trans]
              rw [hcast_ge (by omega) hsub hb_ge]
              have hsplit_eq : eqToHom ((thetaFunctor_obj_obj_of_ge e ω hω n s C
                    (j := ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩)
                    (by have := s.isLt; dsimp; omega)).trans
                    (thetaFunctor_obj_obj_of_ge e ω hω n s C hj).symm) =
                  eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C
                    (j := ⟨n - 1, Nat.sub_lt (pos_of_neZero n) Nat.one_pos⟩)
                    (by have := s.isLt; dsimp; omega)) ≫
                    eqToHom (thetaFunctor_obj_obj_of_ge e ω hω n s C hj).symm := by
                rw [eqToHom_trans]
              rw [hsplit_eq, ← Category.assoc (φ.f _), hlast_eq,
                compDAt_split X j.val (n - 1 - j.val) s.val (s.val - 1 + n - j.val)
                  (by have := j.isLt; omega),
                compEvalD_congr_start X.obj X.d
                  (show j.val + (n - 1 - j.val) = n - 1 by have := j.isLt; omega) s.val]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] }
      homEquiv_naturality_left_symm := fun {X₁ X₂ C} f φ ↦ by
        suffices e.functor.map (X := X₁.obj ⟨s.val - 1, by omega⟩)
              (CategoryStruct.comp (X := X₁.obj ⟨s.val - 1, by omega⟩)
                ((f ≫ φ).f ⟨s.val - 1, by omega⟩)
                (eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C (by dsimp; omega)))) ≫
              e.counitIso.hom.app C =
            e.functor.map (f.f ⟨s.val - 1, by omega⟩) ≫
              e.functor.map (X := X₂.obj ⟨s.val - 1, by omega⟩)
                (CategoryStruct.comp (X := X₂.obj ⟨s.val - 1, by omega⟩)
                  (φ.f ⟨s.val - 1, by omega⟩)
                  (eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C (by dsimp; omega)))) ≫
              e.counitIso.hom.app C from this
        rw [comp_f, Category.assoc, e.functor.map_comp, Category.assoc]
      homEquiv_naturality_right := fun {X C₁ C₂} g f ↦ hom_ext fun j ↦ by
        let g' : e.functor.obj (X.obj ⟨s.val - 1, by omega⟩) ⟶ C₁ := g
        suffices (evalPrevAdjThetaToFun e ω hω s hs X C₂ (g' ≫ f)).f j =
            (evalPrevAdjThetaToFun e ω hω s hs X C₁ g' ≫
              (thetaFunctor e ω hω n s).map f).f j from this
        dsimp only [evalPrevAdjThetaToFun, comp_f]
        by_cases hj : j.val < s.val
        · rw [dite_eq_left hj, dite_eq_left hj, thetaFunctor_map_f_of_lt _ _ _ _ _ _ hj]
          simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
        · rw [dite_eq_right hj, dite_eq_right hj, thetaFunctor_map_f_of_ge _ _ _ _ _ _ hj]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }

theorem evalPrevCompFunctorAdjTheta_homEquiv_f_prev (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (hs : 0 < s.val)
    (X : NFoldFactorization e.functor ω n) (C : A)
    (g : e.functor.obj (X.obj ⟨s.val - 1, by omega⟩) ⟶ C) :
    ((evalPrevCompFunctorAdjTheta e ω hω n s hs).homEquiv X C g).f ⟨s.val - 1, by omega⟩ =
      e.unitIso.hom.app (X.obj ⟨s.val - 1, by omega⟩) ≫ e.inverse.map g ≫
        eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n s C (by dsimp; omega)).symm := by
  unfold evalPrevCompFunctorAdjTheta
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change (evalPrevAdjThetaToFun e ω hω s hs X C g).f ⟨s.val - 1, by omega⟩ = _
  dsimp only [evalPrevAdjThetaToFun]
  rw [dite_eq_left (by omega),
    compEvalD_congr_len X.obj X.d (s.val - 1) (Nat.sub_self _), compEvalD_zero]
  simp only [Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]

/-- Right adjunction `(pr^{n-1} ∘ S, θ^1)` from Lemma 4.5 (for `2 ≤ n`). -/
def shiftCompEvalLastAdjThetaOne (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (shiftFunctor e.functor ω hω n ⋙
        eval e.functor ω n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩) ⊣
      thetaFunctor e ω hω n ⟨1, by omega⟩ :=
  (evalPrevCompFunctorAdjTheta e ω hω n ⟨1, by omega⟩ Nat.zero_lt_one).ofNatIsoLeft
    (shiftCompEvalLastIso e.functor ω hω n).symm

/-- Generalized right adjunction `(pr^{n-1} ∘ S^s, θ^s)` for any `s : Fin n` with `0 < s.val`. -/
def shiftPowCompEvalLastAdjTheta (e : A ≌ A) (ω : 𝟭 A ⟶ e.functor)
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (hs : 0 < s.val) :
    (functorPow (shiftFunctor e.functor ω hω n) s.val ⋙
        eval e.functor ω n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩) ⊣
      thetaFunctor e ω hω n s :=
  (evalPrevCompFunctorAdjTheta e ω hω n s hs).ofNatIsoLeft
    (shiftPowCompEvalLastIso e.functor ω hω n s.val hs s.isLt).symm

end Adjunctions

end NFoldFactorization

end Papers.arxiv_2511_21379
