module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Kumbhakar, Varadharaj Ravi
   Srinivasan, "A note on internality of certain differential systems", arXiv:2509.02439,
   https://arxiv.org/abs/2509.02439, DOI: https://doi.org/10.4153/S0008439526101787. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02439.Defs
public import PaperLib.FieldTheory.DifferentialGalois.ConstantRelations
public import PaperLib.FieldTheory.DifferentialGalois.RationalDifferential
public import PaperLib.FieldTheory.FunctionField.GenusZeroDescent
public import PaperLib.FieldTheory.Transcendence.LinearDisjointness

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental

/-!
# Riccati Characterization of Internal First-Order Autonomous Equations (`arXiv:2509.02439`)

This module formalizes Theorem 2 and the accompanying Remark from
Partha Kumbhakar and Varadharaj Ravi Srinivasan, *A note on internality of certain differential
systems* (`arXiv:2509.02439`):

1. **Theorem 2 (`f_is_riccati`)**: Over a characteristic-zero differential field `(K, D_K)` with
   universal differential extension `(U, D_U)` and `f : RatFunc K`, the scalar differential
   equation `x' = f(x)` (`ode1System f`) is internal to the constants of `U` if and only if
   `f(X) = a₂ X² + a₁ X + a₀` for some `a₀, a₁, a₂ : K`.
2. **Remark after Theorem 2 (`riccati_of_ratFunc_eq_adjoin_simple`)**: When `K(x) = K(y)` in a
   differential extension `(E, D_E)` of `(K, D_K)` with `x` transcendental over `K`, `x' = f(x)`,
   and `y' = a₂ y² + a₁ y + a₀` (`a₀, a₁, a₂ ∈ K`) — as occurs in the specialization where `K` is
   algebraically closed and `x' = f(x)` is both internal and weakly orthogonal to the constants —
   `y` is a Möbius transformation `(α x + β) / (γ x + δ)` over `K`, so
   `f(X) = b₂ X² + b₁ X + b₀` for some `b₀, b₁, b₂ : K`.

## Main declarations

* `Papers.arxiv_2509_02439.f_is_riccati`
* `Papers.arxiv_2509_02439.riccati_of_ratFunc_eq_adjoin_simple`

## Source correspondence

Corresponds to `PKVRS_IC.tex`:
* Lines 121–137: `f_is_riccati`.
* Lines 141–144 (Remark after Theorem 2): `riccati_of_ratFunc_eq_adjoin_simple`.

## Formalization Notes

None.
-/

public section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2509_02439

noncomputable section

section Helpers

private lemma isDifferentialIntermediateField_adjoin_simple_ode1
    {k K U : Type*} [CommRing k] [Field K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (h_ext : ∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a))
    (f : RatFunc K) {x : U} (hx : D_U x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom) :
    K⟮x⟯.IsDifferentialIntermediateField D_U := by
  intro z hz
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K z).mp hz
  have haeval_mem : ∀ p : K[X], Polynomial.aeval x p ∈ K⟮x⟯ := fun p ↦
    (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨p, 1, by simp⟩
  have hDx_mem : D_U x ∈ K⟮x⟯ := by
    rw [hx]
    exact K⟮x⟯.div_mem (haeval_mem f.num) (haeval_mem f.denom)
  have hpoly : ∀ p : K[X], D_U (Polynomial.aeval x p) ∈ K⟮x⟯ := fun p ↦ by
    rw [Derivation.apply_aeval_eq_polyMapCoeffs D_K D_U h_ext x p]
    exact K⟮x⟯.add_mem (haeval_mem _) (K⟮x⟯.mul_mem (haeval_mem _) hDx_mem)
  rw [D_U.leibniz_div, sq]
  simp only [smul_eq_mul]
  exact K⟮x⟯.mul_mem
    (K⟮x⟯.mul_mem (K⟮x⟯.inv_mem (haeval_mem s)) (K⟮x⟯.inv_mem (haeval_mem s)))
    (K⟮x⟯.sub_mem (K⟮x⟯.mul_mem (haeval_mem s) (hpoly r))
      (K⟮x⟯.mul_mem (haeval_mem r) (hpoly s)))

private lemma deriv_eq_zero_of_isAlgebraic_constantSubfield
    {k M L : Type*} [CommRing k] [Field M] [CharZero M] [Field L]
    [Algebra k M] [Algebra k L] [Algebra M L]
    {D_M : Derivation k M M} {D_L : Derivation k L L}
    (hML : ∀ a : M, D_L (algebraMap M L a) = algebraMap M L (D_M a))
    {x : L} (hx : IsAlgebraic D_M.constantSubfield x) :
    D_L x = 0 := by
  let CM := D_M.constantSubfield
  have hCL : ∀ c : CM, D_L (algebraMap CM L c) = 0 := fun c ↦ by
    change D_L (algebraMap M L c.1) = 0
    rw [hML, Derivation.mem_constantSubfield_iff.mp c.2, map_zero]
  have _ : CharZero CM :=
    ⟨fun _ _ hmn ↦ Nat.cast_injective (R := M) (congrArg Subtype.val hmn)⟩
  let P : CM[X] := minpoly CM x
  have hP_sep : P.Separable := (minpoly.irreducible hx.isIntegral).separable
  have hP_eval : Polynomial.aeval x P = 0 := minpoly.aeval CM x
  have hP'_ne : Polynomial.aeval x (Polynomial.derivative P) ≠ 0 :=
    hP_sep.aeval_derivative_ne_zero hP_eval
  have h1 := congrArg D_L hP_eval
  rw [map_zero] at h1
  let D_L_int : Derivation ℤ L L :=
    { toFun := D_L
      map_add' := D_L.map_add
      map_smul' := fun n y ↦ map_zsmul D_L n y
      map_one_eq_zero' := D_L.map_one_eq_zero
      leibniz' := D_L.leibniz }
  have hCL_int : ∀ c : CM,
      D_L_int (algebraMap CM L c) = algebraMap CM L ((0 : Derivation ℤ CM CM) c) :=
    fun c ↦ by
      have hc0 : D_L (algebraMap CM L c) = 0 := hCL c
      simpa [D_L_int] using hc0
  have h2 := Derivation.apply_aeval_eq_polyMapCoeffs
    (0 : Derivation ℤ CM CM) D_L_int hCL_int x P
  change D_L (Polynomial.aeval x P) = _ at h2
  have h0 : (0 : Derivation ℤ CM CM).polyMapCoeffs P = 0 := by
    ext n
    simp
  rw [h2, h0, map_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1).resolve_left hP'_ne

private lemma linearDisjoint_constantSubfield_of_adjoin
    {k M E U : Type*} [CommRing k] [Field M] [Field E] [Field U]
    [Algebra k M] [Algebra k E]
    [Algebra M E] [Algebra E U] [Algebra M U]
    [IsScalarTower M E U]
    {D_M : Derivation k M M} {D_E : Derivation k E E}
    (hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a))
    {r : ℕ} (c : Fin r → D_E.constantSubfield) :
    let F : IntermediateField D_M.constantSubfield U :=
      IntermediateField.adjoin D_M.constantSubfield
        (Set.range fun i ↦ algebraMap E U (c i : E))
    (IsScalarTower.toAlgHom D_M.constantSubfield M U).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom D_M.constantSubfield F U).fieldRange := by
  classical
  let CM := D_M.constantSubfield
  let F : IntermediateField CM U :=
    IntermediateField.adjoin CM (Set.range fun i ↦ algebraMap E U (c i : E))
  have hF_E : ∀ z ∈ F, ∃ w : E, algebraMap E U w = z ∧ D_E w = 0 := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact ⟨(c i : E), rfl, Derivation.mem_constantSubfield_iff.mp (c i).2⟩
    | algebraMap a =>
      refine ⟨algebraMap M E a.1, (IsScalarTower.algebraMap_apply M E U a.1).symm, ?_⟩
      rw [hME, Derivation.mem_constantSubfield_iff.mp a.2, map_zero]
    | add u v _ _ ihu ihv =>
      obtain ⟨wu, hwu, hdu⟩ := ihu
      obtain ⟨wv, hwv, hdv⟩ := ihv
      exact ⟨wu + wv, by simp [hwu, hwv], by rw [map_add, hdu, hdv, add_zero]⟩
    | inv u _ ihu =>
      obtain ⟨wu, hwu, hdu⟩ := ihu
      exact ⟨wu⁻¹, by simp [hwu], by rw [D_E.leibniz_inv, smul_eq_mul, hdu, mul_zero]⟩
    | mul u v _ _ ihu ihv =>
      obtain ⟨wu, hwu, hdu⟩ := ihu
      obtain ⟨wv, hwv, hdv⟩ := ihv
      exact ⟨wu * wv, by simp [hwu, hwv], by
        rw [D_E.leibniz, smul_eq_mul, smul_eq_mul, hdu, hdv, mul_zero, mul_zero, add_zero]⟩
  let bF := Module.Basis.ofVectorSpace CM F
  have hF_const : ∀ i, ∃ w : D_E.constantSubring, algebraMap E U (w : E) = (bF i : U) :=
    fun i ↦ by
      obtain ⟨w, hwu, hdw⟩ := hF_E (bF i : U) (bF i).2
      exact ⟨⟨w, Derivation.mem_constantSubring_iff.mpr hdw⟩, hwu⟩
  choose v_sr hv_sr using hF_const
  let _ : Algebra CM D_E.constantSubring := Derivation.constantAlgebra hME
  have hv_li : LinearIndependent CM v_sr := by
    refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
    refine linearIndependent_iff'.mp bF.linearIndependent s g ?_ i hi
    apply Subtype.ext
    have hval := congrArg (fun z : D_E.constantSubring ↦ algebraMap E U (z : E)) hg
    have hval0 : algebraMap E U (∑ j ∈ s, (g j • v_sr j : D_E.constantSubring) : E) = 0 := by
      have h0 : ((∑ j ∈ s, g j • v_sr j : D_E.constantSubring) : E) = 0 := by
        rw [hg, Subring.coe_zero]
      push_cast at h0
      exact (congrArg (algebraMap E U) h0).trans (map_zero _)
    have hsum : ∑ j ∈ s, algebraMap E U ((g j • v_sr j : D_E.constantSubring) : E) =
        ((∑ j ∈ s, g j • bF j : F) : U) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoe : ((g j • v_sr j : D_E.constantSubring) : E) =
          algebraMap M E ((g j : CM) : M) * (v_sr j : E) := by
        change (Derivation.constantRingHom hME (g j) * v_sr j : D_E.constantSubring).1 = _
        rw [Subring.coe_mul, Derivation.coe_constantRingHom_apply]
      rw [hcoe, map_mul, ← IsScalarTower.algebraMap_apply M E U, hv_sr j]
      change algebraMap CM U (g j) * (bF j : U) = ((g j • bF j : F) : U)
      rw [← Algebra.smul_def]
      rfl
    rw [map_sum] at hval0
    exact hsum.symm.trans hval0
  have hli_E : LinearIndependent M (fun i ↦ (v_sr i : E)) :=
    Derivation.linearIndependent_constants_of_extends hME hv_li
  have hli_U : LinearIndependent M (fun i ↦ (bF i : U)) := by
    have hcomp : (fun i ↦ (bF i : U)) = (algebraMap E U) ∘ (fun i ↦ (v_sr i : E)) := by
      ext i
      exact (hv_sr i).symm
    rw [hcomp]
    exact hli_E.map' (IsScalarTower.toAlgHom M E U).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap E U).injective)
  have hsymm : (IsScalarTower.toAlgHom CM F U).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom CM M U).fieldRange := by
    let bF_range := bF.map (IsScalarTower.toAlgHom CM F U).equivFieldRange.toLinearEquiv
    refine IntermediateField.LinearDisjoint.of_basis_left bF_range ?_
    rw [linearIndependent_iff'] at hli_U ⊢
    intro s g hg i hi
    apply (IsScalarTower.toAlgHom CM M U).equivFieldRange.symm.injective
    rw [map_zero]
    refine hli_U s (fun j ↦ (IsScalarTower.toAlgHom CM M U).equivFieldRange.symm (g j)) ?_ i hi
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
    have hj' : algebraMap M U ((IsScalarTower.toAlgHom CM M U).equivFieldRange.symm (g j)) =
        (g j : U) := congrArg Subtype.val
      ((IsScalarTower.toAlgHom CM M U).equivFieldRange.apply_symm_apply (g j))
    simp only [Function.comp_apply, bF_range, Module.Basis.map_apply,
      AlgEquiv.toLinearEquiv_apply, Algebra.smul_def]
    exact congrArg (· * (bF j : U)) hj'
  rw [IntermediateField.linearDisjoint_iff'] at hsymm
  rw [IntermediateField.linearDisjoint_iff']
  exact hsymm.symm

private lemma algebraicIndependent_of_linearDisjoint_left
    {k M F U ι : Type*} [Field k] [Field M] [Field F] [Field U]
    [Algebra k M] [Algebra k F] [Algebra k U] [Algebra M U] [Algebra F U]
    [IsScalarTower k M U] [IsScalarTower k F U]
    (hdisj : (IsScalarTower.toAlgHom k M U).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F U).fieldRange)
    {z : ι → F} (hz : AlgebraicIndependent k z) :
    AlgebraicIndependent M (fun i ↦ algebraMap F U (z i)) := by
  classical
  have hdisj_F : (IsScalarTower.toAlgHom k M U).fieldRange.LinearDisjoint F := by
    rw [IntermediateField.linearDisjoint_iff]
    rw [IntermediateField.linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra] at hdisj
    exact hdisj
  let monF : (ι →₀ ℕ) → F := fun m ↦ m.prod fun i e ↦ z i ^ e
  have hmon_li : LinearIndependent k monF := by
    rw [linearIndependent_iff']
    intro s c hc m hm
    let P : MvPolynomial ι k := ∑ n ∈ s, MvPolynomial.monomial n (c n)
    have hP_eval : MvPolynomial.aeval z P = 0 := by
      simp only [P, map_sum, MvPolynomial.aeval_monomial]
      have hterm : ∀ n ∈ s, algebraMap k F (c n) * (n.prod fun i e ↦ z i ^ e) =
          c n • monF n := fun n _ ↦ by
        rw [Algebra.smul_def]
      rw [Finset.sum_congr rfl hterm]
      exact hc
    have hP0 : P = 0 :=
      (algebraicIndependent_iff_injective_aeval.mp hz) (by simpa using hP_eval)
    have hc_m := congrArg (fun q : MvPolynomial ι k ↦ q.coeff m) hP0
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero] at hc_m
    rw [Finset.sum_ite_eq'] at hc_m
    simpa [hm] using hc_m
  have hmon_li_M : LinearIndependent M (algebraMap F U ∘ monF) := by
    have h1 := hdisj_F.linearIndependent_right' hmon_li
    let e : (IsScalarTower.toAlgHom k M U).fieldRange ≃ₐ[k] M :=
      (IsScalarTower.toAlgHom k M U).equivFieldRange.symm
    refine h1.map_of_surjective_injective e (AddMonoidHom.id U) e.surjective
      (fun _ h ↦ h) fun a b ↦ ?_
    simp only [AddMonoidHom.id_apply, Algebra.smul_def]
    have ha : algebraMap M U (e a) = (a : U) := congrArg Subtype.val
      ((IsScalarTower.toAlgHom k M U).equivFieldRange.apply_symm_apply a)
    exact congrArg (· * b) ha.symm
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q hPQ
  rw [← sub_eq_zero]
  set R := P - Q
  have hR_eval : MvPolynomial.aeval (fun i ↦ algebraMap F U (z i)) R = 0 := by
    rw [map_sub, hPQ, sub_self]
  have hsum : ∑ m ∈ R.support, R.coeff m • (algebraMap F U ∘ monF) m = 0 := by
    have hR_sum : MvPolynomial.aeval (fun i ↦ algebraMap F U (z i)) R =
        ∑ m ∈ R.support, R.coeff m • (algebraMap F U ∘ monF) m := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Function.comp_apply, monF, map_finsuppProd, map_pow, Algebra.smul_def]
      rfl
    exact hR_sum.symm.trans hR_eval
  ext m
  by_cases hm : m ∈ R.support
  · simpa [R] using linearIndependent_iff'.mp hmon_li_M R.support R.coeff hsum m hm
  · simpa [R] using MvPolynomial.notMem_support_iff.mp hm

section
universe u_k u_M u_F u_E u_U

private lemma trdeg_le_of_linearDisjoint
    {k : Type u_k} {M : Type u_M} {F : Type u_F} {E : Type u_E} {U : Type u_U}
    [Field k] [Field M] [Field F] [Field E] [Field U]
    [Algebra k M] [Algebra k F] [Algebra k U] [Algebra M E] [Algebra E U] [Algebra M U]
    [Algebra F E] [Algebra F U] [IsScalarTower k M U] [IsScalarTower k F U] [IsScalarTower M E U]
    (hFE : ∀ x : F, algebraMap E U (algebraMap F E x) = algebraMap F U x)
    (hdisj : (IsScalarTower.toAlgHom k M U).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F U).fieldRange) :
    Cardinal.lift.{u_E, u_F} (Algebra.trdeg k F) ≤
      Cardinal.lift.{u_F, u_E} (Algebra.trdeg M E) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k F
  have hs_M : AlgebraicIndependent M (fun i : s ↦ algebraMap F E (i : F)) := by
    have hU := algebraicIndependent_of_linearDisjoint_left hdisj hs.1
    have hcomp : (fun i : s ↦ algebraMap F U (i : F)) =
        (IsScalarTower.toAlgHom M E U) ∘ (fun i : s ↦ algebraMap F E (i : F)) := by
      ext i
      exact (hFE i.1).symm
    rw [hcomp] at hU
    exact hU.of_comp (IsScalarTower.toAlgHom M E U)
  have hcard : Cardinal.lift.{u_E, u_F} (Cardinal.mk s) ≤
      Cardinal.lift.{u_F, u_E} (Algebra.trdeg M E) := by
    have := hs_M.lift_cardinalMk_le_trdeg
    simpa only [Cardinal.lift_le] using this
  have htr : Cardinal.lift.{u_F, u_F} (Cardinal.mk s) =
      Cardinal.lift.{u_F, u_F} (Algebra.trdeg k F) := by
    have := hs.lift_cardinalMk_eq_trdeg
    exact Cardinal.lift_inj.mp (by simpa only [Cardinal.lift_lift] using this)
  have h1 := congrArg Cardinal.lift.{u_E, u_F} htr
  simp only [Cardinal.lift_id] at htr h1
  rw [← h1]
  exact hcard

end

private lemma exists_descent_generator_of_constantCompositum
    {CM F M U : Type*} [Field CM] [PerfectField CM] [Field F] [Field M] [Field U] [IsAlgClosed U]
    [Algebra CM F] [Algebra CM M] [Algebra CM U] [Algebra F U] [Algebra M U]
    [IsScalarTower CM F U] [IsScalarTower CM M U]
    (hF : TauCeti.IsFunctionField CM F)
    (hdisj : (IsScalarTower.toAlgHom CM M U).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom CM F U).fieldRange)
    (e : let _ := TauCeti.constantCompositumAlgebra F M U
      TauCeti.constantCompositum F M U ≃ₐ[M] RatFunc M)
    {l : ℕ} (c : Fin l → F) (hc : IntermediateField.adjoin CM (Set.range c) = ⊤) :
    ∃ (k₀ : IntermediateField CM U) (_ : FiniteDimensional CM k₀) (t : U),
      Transcendental k₀ t ∧
      IntermediateField.adjoin k₀ (Set.range (algebraMap F U ∘ c)) = k₀⟮t⟯ := by
  let _ : Algebra M (TauCeti.constantCompositum F M U) := TauCeti.constantCompositumAlgebra F M U
  exact TauCeti.IsFunctionField.exists_finiteDimensional_adjoin_eq_adjoin_simple
    hF U hdisj e c hc

end Helpers

section MainTheorems

universe u

private lemma riccati_of_constant_generators
    {k : Type*} {K M E U : Type u} [CommRing k] [Field K] [CharZero K] [Field M] [Field E]
    [Field U] [IsAlgClosed U]
    [Algebra k M] [Algebra k E] [Algebra k U]
    [Algebra K M] [Algebra K U] [Algebra M E] [Algebra E U] [Algebra M U]
    [IsScalarTower K M U] [IsScalarTower k M U] [IsScalarTower M E U]
    {D_M : Derivation k M M} {D_E : Derivation k E E} {D_U : Derivation k U U}
    (hMU : ∀ a : M, D_U (algebraMap M U a) = algebraMap M U (D_M a))
    (hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a))
    (hEU : ∀ a : E, D_U (algebraMap E U a) = algebraMap E U (D_E a))
    (f : RatFunc K) {x : U} (hx_tr_M : Transcendental M x)
    (hDx_K : D_U x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom)
    (e_E : E ≃ₐ[M] M⟮x⟯)
    (he_E : ∀ z : E, ((e_E z : M⟮x⟯) : U) = algebraMap E U z)
    {r : ℕ} (c' : Fin r → D_E.constantSubfield)
    (hE_fg_const : IntermediateField.adjoin M (Set.range fun i ↦ (c' i : E)) = ⊤) :
    ∃ a₀ a₁ a₂ : K,
      f = RatFunc.C a₂ * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X + RatFunc.C a₀ := by
  classical
  let CM := D_M.constantSubfield
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have _ : CharZero CM :=
    ⟨fun _ _ hmn ↦ Nat.cast_injective (R := M) (congrArg Subtype.val hmn)⟩
  have _ : PerfectField CM := PerfectField.ofCharZero
  let F : IntermediateField CM U :=
    IntermediateField.adjoin CM (Set.range fun i ↦ algebraMap E U (c' i : E))
  have hdisj := linearDisjoint_constantSubfield_of_adjoin (U := U) hME c'
  have hE_mem : ∀ z : E, algebraMap E U z ∈ M⟮x⟯ := fun z ↦ by
    rw [← he_E z]
    exact (e_E z).2
  have hF_le_Mx : ∀ z ∈ F, z ∈ M⟮x⟯ := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem _ hu =>
      obtain ⟨i, rfl⟩ := hu
      exact hE_mem (c' i : E)
    | algebraMap a =>
      change algebraMap M U a.1 ∈ M⟮x⟯
      exact M⟮x⟯.algebraMap_mem a.1
    | add _ _ _ _ hu hv => exact M⟮x⟯.add_mem hu hv
    | inv _ _ hu => exact M⟮x⟯.inv_mem hu
    | mul _ _ _ _ hu hv => exact M⟮x⟯.mul_mem hu hv
  have hcomp_set : (TauCeti.constantCompositum F M U : Set U) = (M⟮x⟯ : Set U) := by
    apply Set.Subset.antisymm
    · intro z hz
      rw [SetLike.mem_coe, TauCeti.constantCompositum_def] at hz
      induction hz using IntermediateField.adjoin_induction with
      | mem _ hw =>
        obtain ⟨m, rfl⟩ := hw
        exact M⟮x⟯.algebraMap_mem m
      | algebraMap a => exact hF_le_Mx a.1 a.2
      | add _ _ _ _ hu hv => exact M⟮x⟯.add_mem hu hv
      | inv _ _ hu => exact M⟮x⟯.inv_mem hu
      | mul _ _ _ _ hu hv => exact M⟮x⟯.mul_mem hu hv
    · intro z hz
      let xE : E := e_E.symm (IntermediateField.AdjoinSimple.gen M x)
      have hx_in_E : xE ∈ IntermediateField.adjoin M (Set.range fun i ↦ (c' i : E)) := by
        rw [hE_fg_const]
        exact IntermediateField.mem_top
      have hsub_gen : ∀ i : Fin r,
          algebraMap E U (c' i : E) ∈ TauCeti.constantCompositum F M U := fun i ↦ by
        have hmemF : algebraMap E U (c' i : E) ∈ F :=
          IntermediateField.subset_adjoin CM _ ⟨i, rfl⟩
        exact (TauCeti.constantCompositum F M U).algebraMap_mem
          ⟨algebraMap E U (c' i : E), hmemF⟩
      have hmap : ∀ w ∈ IntermediateField.adjoin M (Set.range fun i ↦ (c' i : E)),
          algebraMap E U w ∈ TauCeti.constantCompositum F M U := by
        intro w hw
        induction hw using IntermediateField.adjoin_induction with
        | mem _ hu =>
          obtain ⟨i, rfl⟩ := hu
          exact hsub_gen i
        | algebraMap a =>
          rw [← IsScalarTower.algebraMap_apply M E U a, TauCeti.constantCompositum_def]
          exact IntermediateField.subset_adjoin F _ ⟨a, rfl⟩
        | add _ _ _ _ hu hv =>
          rw [map_add]; exact (TauCeti.constantCompositum F M U).add_mem hu hv
        | inv _ _ hu =>
          rw [map_inv₀]; exact (TauCeti.constantCompositum F M U).inv_mem hu
        | mul _ _ _ _ hu hv =>
          rw [map_mul]; exact (TauCeti.constantCompositum F M U).mul_mem hu hv
      have hx_in_comp : x ∈ TauCeti.constantCompositum F M U := by
        have hxE_val : algebraMap E U xE = x := by
          rw [← he_E xE]
          simp [xE]
        exact hxE_val ▸ hmap xE hx_in_E
      induction hz using IntermediateField.adjoin_induction with
      | mem _ hwx => exact hwx ▸ hx_in_comp
      | algebraMap a =>
        change algebraMap M U a ∈ TauCeti.constantCompositum F M U
        rw [TauCeti.constantCompositum_def]
        exact IntermediateField.subset_adjoin F _ ⟨a, rfl⟩
      | add _ _ _ _ hu hv => exact (TauCeti.constantCompositum F M U).add_mem hu hv
      | inv _ _ hu => exact (TauCeti.constantCompositum F M U).inv_mem hu
      | mul _ _ _ _ hu hv => exact (TauCeti.constantCompositum F M U).mul_mem hu hv
  have hcomp_mem : ∀ w : U, w ∈ TauCeti.constantCompositum F M U ↔ w ∈ M⟮x⟯ := fun w ↦ by
    simp only [← SetLike.mem_coe, hcomp_set]
  let _ : Algebra M (TauCeti.constantCompositum F M U) := TauCeti.constantCompositumAlgebra F M U
  let e_comp_Mx : TauCeti.constantCompositum F M U ≃ₐ[M] M⟮x⟯ :=
    { toFun := fun z ↦ ⟨z.1, (hcomp_mem z.1).mp z.2⟩
      invFun := fun z ↦ ⟨z.1, (hcomp_mem z.1).mpr z.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  have e_comp : TauCeti.constantCompositum F M U ≃ₐ[M] RatFunc M :=
    e_comp_Mx.trans (RatFunc.algEquivOfTranscendental x hx_tr_M).symm
  let c_F : Fin r → F := fun i ↦
    ⟨algebraMap E U (c' i : E), IntermediateField.subset_adjoin CM _ ⟨i, rfl⟩⟩
  have hc_F_top : IntermediateField.adjoin CM (Set.range c_F) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    have himg : (algebraMap F U) '' (Set.range c_F) =
        Set.range fun i ↦ algebraMap E U (c' i : E) := by
      ext z
      simp [c_F]
    change IntermediateField.adjoin CM ((algebraMap F U) '' Set.range c_F) = F
    rw [himg]
  have _ : Algebra.EssFiniteType CM F := by
    rw [IntermediateField.essFiniteType_iff]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  have htr_F : Algebra.trdeg CM F = 1 := by
    let fFMx : F →+* M⟮x⟯ :=
      { toFun := fun a ↦ ⟨(a : U), hF_le_Mx a.1 a.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl }
    let _ : Algebra F M⟮x⟯ := fFMx.toAlgebra
    have hFMx_compat : ∀ z : F, algebraMap M⟮x⟯ U (algebraMap F M⟮x⟯ z) = algebraMap F U z :=
      fun _ ↦ rfl
    have hle_lift : Cardinal.lift.{u, u} (Algebra.trdeg CM F) ≤
        Cardinal.lift.{u, u} (Algebra.trdeg M M⟮x⟯) :=
      trdeg_le_of_linearDisjoint hFMx_compat hdisj
    have hle : Algebra.trdeg CM F ≤ Algebra.trdeg M M⟮x⟯ := Cardinal.lift_le.mp hle_lift
    have htr_Mx : Algebra.trdeg M M⟮x⟯ = 1 := hx_tr_M.trdeg_adjoin_eq_one
    rw [htr_Mx] at hle
    have hne0 : Algebra.trdeg CM F ≠ 0 := by
      intro h0
      have _ : Algebra.IsAlgebraic CM F := trdeg_eq_zero_iff.mp h0
      have hx_alg_M : IsAlgebraic M x := by
        have hcomp_alg : ∀ z ∈ TauCeti.constantCompositum F M U, IsAlgebraic M z := by
          intro z hz
          rw [TauCeti.constantCompositum_def] at hz
          induction hz using IntermediateField.adjoin_induction with
          | mem _ hm =>
            obtain ⟨m, rfl⟩ := hm
            exact isAlgebraic_algebraMap m
          | algebraMap f =>
            have hf_CM : IsAlgebraic CM f := Algebra.IsAlgebraic.isAlgebraic f
            have hf_U : IsAlgebraic CM (algebraMap F U f) :=
              hf_CM.algHom (IsScalarTower.toAlgHom CM F U)
            exact hf_U.tower_top M
          | add _ _ _ _ ha hb => exact ha.add hb
          | inv _ _ ha => exact IsAlgebraic.inv_iff.mpr ha
          | mul _ _ _ _ ha hb => exact ha.mul hb
        exact hcomp_alg x ((hcomp_mem x).mpr (IntermediateField.mem_adjoin_simple_self M x))
      exact hx_tr_M hx_alg_M
    rcases Cardinal.le_one_iff.mp hle with h0 | h1
    · exact absurd h0 hne0
    · exact h1
  have hF_ff : TauCeti.IsFunctionField CM F :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr htr_F
  obtain ⟨k₀, hk₀_fin, t, ht_tr_k₀, hkt⟩ :=
    exists_descent_generator_of_constantCompositum hF_ff hdisj e_comp c_F hc_F_top
  have ht_const : D_U t = 0 := by
    have ht_in_k₀c : t ∈ IntermediateField.adjoin k₀ (Set.range (algebraMap F U ∘ c_F)) := by
      rw [hkt]
      exact IntermediateField.mem_adjoin_simple_self k₀ t
    have hk₀_const : ∀ a : k₀, D_U (a : U) = 0 := fun a ↦ by
      have ha_alg : IsAlgebraic CM (a : U) :=
        (Algebra.IsAlgebraic.isAlgebraic (R := CM) a).algHom k₀.val
      exact deriv_eq_zero_of_isAlgebraic_constantSubfield hMU ha_alg
    have hcF_const : ∀ i : Fin r, D_U (algebraMap F U (c_F i)) = 0 := fun i ↦ by
      change D_U (algebraMap E U (c' i : E)) = 0
      exact (hEU (c' i : E)).trans
        (by rw [Derivation.mem_constantSubfield_iff.mp (c' i).2, map_zero])
    have hall : ∀ z ∈ IntermediateField.adjoin k₀ (Set.range (algebraMap F U ∘ c_F)),
        D_U z = 0 := by
      intro z hz
      induction hz using IntermediateField.adjoin_induction with
      | mem _ hw =>
        obtain ⟨i, rfl⟩ := hw
        exact hcF_const i
      | algebraMap a => exact hk₀_const a
      | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | inv _ _ hu => rw [D_U.leibniz_inv, smul_eq_mul, hu, mul_zero]
      | mul _ _ _ _ hu hv =>
        rw [D_U.leibniz, smul_eq_mul, smul_eq_mul, hu, hv, mul_zero, mul_zero, add_zero]
    exact hall t ht_in_k₀c
  let M_tilde : IntermediateField M U := IntermediateField.adjoin M (k₀ : Set U)
  have _ : Algebra.IsAlgebraic M M_tilde := by
    refine IntermediateField.isAlgebraic_adjoin fun z hz ↦ ?_
    have hz_CM : IsAlgebraic CM z :=
      (Algebra.IsAlgebraic.isAlgebraic (R := CM) (⟨z, hz⟩ : k₀)).algHom k₀.val
    exact (hz_CM.tower_top M).isIntegral
  have hx_tr_Mt : Transcendental M_tilde x := hx_tr_M.extendScalars M_tilde
  have hMx_eq_c : M⟮x⟯ = IntermediateField.adjoin M (Set.range (algebraMap F U ∘ c_F)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      let xE : E := e_E.symm (IntermediateField.AdjoinSimple.gen M x)
      have hx_in_E : xE ∈ IntermediateField.adjoin M (Set.range fun i ↦ (c' i : E)) := by
        rw [hE_fg_const]
        exact IntermediateField.mem_top
      have hmap : ∀ w ∈ IntermediateField.adjoin M (Set.range fun i ↦ (c' i : E)),
          algebraMap E U w ∈ IntermediateField.adjoin M (Set.range (algebraMap F U ∘ c_F)) := by
        intro w hw
        induction hw using IntermediateField.adjoin_induction with
        | mem _ hu =>
          obtain ⟨i, rfl⟩ := hu
          exact IntermediateField.subset_adjoin M _ ⟨i, rfl⟩
        | algebraMap a =>
          rw [← IsScalarTower.algebraMap_apply M E U a]
          exact (IntermediateField.adjoin M _).algebraMap_mem a
        | add _ _ _ _ hu hv =>
          rw [map_add]; exact (IntermediateField.adjoin M _).add_mem hu hv
        | inv _ _ hu =>
          rw [map_inv₀]; exact (IntermediateField.adjoin M _).inv_mem hu
        | mul _ _ _ _ hu hv =>
          rw [map_mul]; exact (IntermediateField.adjoin M _).mul_mem hu hv
      have hxE_val : algebraMap E U xE = x := by
        rw [← he_E xE]
        simp [xE]
      exact hxE_val ▸ hmap xE hx_in_E
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hE_mem (c' i : E)
  have hMt_eq : M_tilde⟮x⟯ = M_tilde⟮t⟯ := by
    have hk₀_le : ∀ a ∈ k₀, a ∈ M_tilde := fun a ha ↦ IntermediateField.subset_adjoin M _ ha
    have ht_in_k₀c : t ∈ IntermediateField.adjoin k₀ (Set.range (algebraMap F U ∘ c_F)) := by
      rw [hkt]
      exact IntermediateField.mem_adjoin_simple_self k₀ t
    have hc_in_k₀t : ∀ i, algebraMap F U (c_F i) ∈ k₀⟮t⟯ := fun i ↦ by
      rw [← hkt]
      exact IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩
    have h1 : t ∈ M_tilde⟮x⟯ := by
      have hsub1 : ∀ z ∈ IntermediateField.adjoin k₀ (Set.range (algebraMap F U ∘ c_F)),
          z ∈ M_tilde⟮x⟯ := by
        intro z hz
        induction hz using IntermediateField.adjoin_induction with
        | mem _ hu =>
          obtain ⟨i, rfl⟩ := hu
          have hci_Mx : algebraMap F U (c_F i) ∈ M⟮x⟯ := by
            rw [hMx_eq_c]
            exact IntermediateField.subset_adjoin M _ ⟨i, rfl⟩
          have hMx_le : ∀ w ∈ M⟮x⟯, w ∈ M_tilde⟮x⟯ := by
            intro w hw
            induction hw using IntermediateField.adjoin_induction with
            | mem _ hwx => exact hwx ▸ IntermediateField.mem_adjoin_simple_self M_tilde x
            | algebraMap a =>
              rw [IsScalarTower.algebraMap_apply M M_tilde U]
              exact M_tilde⟮x⟯.algebraMap_mem _
            | add _ _ _ _ hu hv => exact M_tilde⟮x⟯.add_mem hu hv
            | inv _ _ hu => exact M_tilde⟮x⟯.inv_mem hu
            | mul _ _ _ _ hu hv => exact M_tilde⟮x⟯.mul_mem hu hv
          exact hMx_le _ hci_Mx
        | algebraMap a => exact M_tilde⟮x⟯.algebraMap_mem ⟨a.1, hk₀_le a.1 a.2⟩
        | add _ _ _ _ hu hv => exact M_tilde⟮x⟯.add_mem hu hv
        | inv _ _ hu => exact M_tilde⟮x⟯.inv_mem hu
        | mul _ _ _ _ hu hv => exact M_tilde⟮x⟯.mul_mem hu hv
      exact hsub1 t ht_in_k₀c
    have h2 : x ∈ M_tilde⟮t⟯ := by
      have hx_Mc : x ∈ IntermediateField.adjoin M (Set.range (algebraMap F U ∘ c_F)) := by
        rw [← hMx_eq_c]
        exact IntermediateField.mem_adjoin_simple_self M x
      have hsub2 : ∀ z ∈ IntermediateField.adjoin M (Set.range (algebraMap F U ∘ c_F)),
          z ∈ M_tilde⟮t⟯ := by
        intro z hz
        induction hz using IntermediateField.adjoin_induction with
        | mem _ hu =>
          obtain ⟨i, rfl⟩ := hu
          have hkt_le : ∀ w ∈ k₀⟮t⟯, w ∈ M_tilde⟮t⟯ := by
            intro w hw
            induction hw using IntermediateField.adjoin_induction with
            | mem _ hwt => exact hwt ▸ IntermediateField.mem_adjoin_simple_self M_tilde t
            | algebraMap a => exact M_tilde⟮t⟯.algebraMap_mem ⟨a.1, hk₀_le a.1 a.2⟩
            | add _ _ _ _ hu hv => exact M_tilde⟮t⟯.add_mem hu hv
            | inv _ _ hu => exact M_tilde⟮t⟯.inv_mem hu
            | mul _ _ _ _ hu hv => exact M_tilde⟮t⟯.mul_mem hu hv
          exact hkt_le _ (hc_in_k₀t i)
        | algebraMap a =>
          rw [IsScalarTower.algebraMap_apply M M_tilde U]
          exact M_tilde⟮t⟯.algebraMap_mem _
        | add _ _ _ _ hu hv => exact M_tilde⟮t⟯.add_mem hu hv
        | inv _ _ hu => exact M_tilde⟮t⟯.inv_mem hu
        | mul _ _ _ _ hu hv => exact M_tilde⟮t⟯.mul_mem hu hv
      exact hsub2 x hx_Mc
    exact le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr h2)
      (IntermediateField.adjoin_simple_le_iff.mpr h1)
  have hMt_diff : M_tilde.IsDifferentialIntermediateField D_U := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem w hw =>
      have hw_alg : IsAlgebraic CM w :=
        (Algebra.IsAlgebraic.isAlgebraic (R := CM) (⟨w, hw⟩ : k₀)).algHom k₀.val
      rw [deriv_eq_zero_of_isAlgebraic_constantSubfield hMU hw_alg]
      exact M_tilde.zero_mem
    | algebraMap a =>
      rw [hMU a]
      exact M_tilde.algebraMap_mem (D_M a)
    | add _ _ _ _ hu hv => rw [map_add]; exact M_tilde.add_mem hu hv
    | inv _ huM hu =>
      rw [D_U.leibniz_inv, smul_eq_mul]
      exact M_tilde.mul_mem (M_tilde.neg_mem (pow_mem (M_tilde.inv_mem huM) 2)) hu
    | mul _ _ huM hvM hu hv =>
      rw [D_U.leibniz, smul_eq_mul, smul_eq_mul]
      exact M_tilde.add_mem (M_tilde.mul_mem huM hv) (M_tilde.mul_mem hvM hu)
  let _ : Algebra k M_tilde := M_tilde.algebra'
  let _ : IsScalarTower k M_tilde U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_Mt : Derivation k M_tilde M_tilde := hMt_diff.restrictDerivation
  have hMtU : ∀ a : M_tilde, D_U (algebraMap M_tilde U a) = algebraMap M_tilde U (D_Mt a) :=
    fun _ ↦ rfl
  let e_Mt : M_tilde⟮x⟯ ≃ₐ[M_tilde] RatFunc M_tilde :=
    (RatFunc.algEquivOfTranscendental x hx_tr_Mt).symm
  have ht_mem : t ∈ M_tilde⟮x⟯ := hMt_eq ▸ IntermediateField.mem_adjoin_simple_self M_tilde t
  let t_sub : M_tilde⟮x⟯ := ⟨t, ht_mem⟩
  let r₀ : RatFunc M_tilde := e_Mt t_sub
  have htop : M_tilde⟮r₀⟯ = ⊤ := by
    have hmap : (M_tilde⟮t_sub⟯).map e_Mt.toAlgHom = M_tilde⟮r₀⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    have ht_top : M_tilde⟮t_sub⟯ = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin]
      simpa [t_sub, IntermediateField.lift_top] using hMt_eq.symm
    rw [← hmap, ht_top]
    ext z
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and, iff_true]
    exact ⟨e_Mt.symm z, e_Mt.apply_symm_apply z⟩
  obtain ⟨α, β, γ, δ, hdet, hmob⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  have hC : ∀ a : M_tilde, ((e_Mt.symm (RatFunc.C a) : M_tilde⟮x⟯) : U) = algebraMap M_tilde U a :=
    fun a ↦ by
      rw [← RatFunc.algebraMap_eq_C, e_Mt.symm.commutes]
      rfl
  have hX : ((e_Mt.symm RatFunc.X : M_tilde⟮x⟯) : U) = x := by
    simp [e_Mt, RatFunc.algEquivOfTranscendental_X]
  have hden : algebraMap M_tilde U γ * x + algebraMap M_tilde U δ ≠ 0 := by
    have hden_ne : RatFunc.C γ * RatFunc.X + RatFunc.C δ ≠ 0 := RatFunc.mobiusOf_den_ne_zero hdet
    intro h0
    apply hden_ne
    apply e_Mt.symm.injective
    apply (algebraMap M_tilde⟮x⟯ U).injective
    rw [map_zero, map_zero, map_add, map_mul, map_add, map_mul]
    simpa [hC, hX] using h0
  have ht_eq : t = (algebraMap M_tilde U α * x + algebraMap M_tilde U β) /
      (algebraMap M_tilde U γ * x + algebraMap M_tilde U δ) := by
    have h1 := congrArg (fun z : RatFunc M_tilde ↦ ((e_Mt.symm z : M_tilde⟮x⟯) : U)) hmob
    have he_t : ((e_Mt.symm r₀ : M_tilde⟮x⟯) : U) = t := by simp [r₀, t_sub]
    rw [he_t] at h1
    rw [← h1, RatFunc.mobiusOf_def]
    simp [hC, hX]
  have hconst : D_U ((algebraMap M_tilde U α * x + algebraMap M_tilde U β) /
      (algebraMap M_tilde U γ * x + algebraMap M_tilde U δ)) = 0 :=
    ht_eq ▸ ht_const
  obtain ⟨a₀, a₁, a₂, hDx_ric⟩ := Derivation.eq_riccati_of_mobius_const hMtU hdet hden hconst
  rw [hDx_ric] at hDx_K
  let _ : Algebra K M_tilde := RingHom.toAlgebra ((algebraMap M M_tilde).comp (algebraMap K M))
  let _ : IsScalarTower K M_tilde U := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsScalarTower.algebraMap_apply K M U a).trans
      (IsScalarTower.algebraMap_apply M M_tilde U (algebraMap K M a))
  obtain ⟨b₀, b₁, b₂, _, _, _, hf⟩ :=
    Derivation.ratFunc_eq_quadratic_of_aeval_eq_quadratic hx_tr_Mt f hDx_K.symm
  exact ⟨b₀, b₁, b₂, hf⟩

private lemma internalToConstants_ode1System_forward
    {k : Type*} {K U : Type u} [CommRing k] [Field K] [CharZero K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : D_K.IsUniversalDiffExtension D_U) (f : RatFunc K)
    (hint : IsInternalToConstants (K := K) D_U (ode1System f)) :
    ∃ a₀ a₁ a₂ : K,
      f = RatFunc.C a₂ * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X + RatFunc.C a₀ := by
  classical
  have _ : IsAlgClosed U := hU.isAlgClosed
  rw [isInternalToConstants_iff] at hint
  obtain ⟨m, ySol, hy_gen, hmem⟩ := hint
  let M : IntermediateField K U := IntermediateField.adjoin K (Set.range (Function.uncurry ySol))
  have hM_diff : M.IsDifferentialIntermediateField D_U :=
    isDifferentialIntermediateField_adjoin_genericSolutions hU.extends hy_gen
  have hM_fg : Derivation.IsDiffFinitelyGenerated K hM_diff.restrictDerivation :=
    isDiffFinitelyGenerated_adjoin_genericSolutions hU.extends hy_gen
  let D_M : Derivation k M M := hM_diff.restrictDerivation
  have hMU : ∀ a : M, D_U (algebraMap M U a) = algebraMap M U (D_M a) := fun _ ↦ rfl
  obtain ⟨xVec, hx_M_gen⟩ := exists_genericSolution_over hU hM_diff hM_fg (ode1System f)
  let x : U := xVec 0
  have hxVec_eq : ![x] = xVec := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  have hx_M_gen' : IsGenericSolution (K := M) D_U
      (mapODESystem (algebraMap K M) (ode1System f)) ![x] := by
    rwa [hxVec_eq]
  have hx_K_gen : IsGenericSolution (K := K) D_U (ode1System f) ![x] :=
    hx_M_gen'.of_intermediateField M
  let fM : RatFunc M := RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap K M))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap K M).injective)) f
  have hx_M_ode : IsGenericSolution (K := M) D_U (ode1System fM) ![x] := by
    simpa [mapODESystem_ode1System, fM] using hx_M_gen'
  rw [isGenericSolution_ode1System_iff] at hx_M_ode
  obtain ⟨hx_tr_M, hDx_M⟩ := hx_M_ode
  have hx_K_iff := (isGenericSolution_ode1System_iff D_U f x).mp hx_K_gen
  obtain ⟨_, hDx_K⟩ := hx_K_iff
  obtain ⟨l, c, hcx⟩ := hmem ![x] hx_K_gen
  have hx_mem_U : x ∈ IntermediateField.adjoin M (Set.range fun p : Fin l ↦ (c p : U)) := by
    have hx0 := hcx 0
    change x ∈ IntermediateField.adjoin K
      (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U))) at hx0
    have heq :
        (IntermediateField.adjoin M (Set.range fun p : Fin l ↦ (c p : U))).restrictScalars K =
        IntermediateField.adjoin K
          (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U))) := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.adjoin_union]
    rw [← IntermediateField.mem_restrictScalars K, heq]
    exact hx0
  let _ : Algebra k M := M.algebra'
  let _ : IsScalarTower k M U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let E : IntermediateField M U := M⟮x⟯
  have hE_diff : E.IsDifferentialIntermediateField D_U :=
    isDifferentialIntermediateField_adjoin_simple_ode1 hMU fM hDx_M
  let _ : Algebra k E := E.algebra'
  let _ : IsScalarTower k M E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let D_E : Derivation k E E := hE_diff.restrictDerivation
  have hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a) := fun a ↦
    Subtype.ext (hMU a)
  have hEU : ∀ a : E, D_U (algebraMap E U a) = algebraMap E U (D_E a) := fun _ ↦ rfl
  have hE_sub : ∀ z : E, algebraMap E U z ∈
      IntermediateField.adjoin M (Set.range fun p : Fin l ↦ (c p : U)) := by
    intro z
    have hz_mem : (z : U) ∈ M⟮x⟯ := z.2
    have hle : M⟮x⟯ ≤ IntermediateField.adjoin M (Set.range fun p : Fin l ↦ (c p : U)) :=
      IntermediateField.adjoin_simple_le_iff.mpr hx_mem_U
    exact hle hz_mem
  have hC_const : ∀ z ∈ Set.range (fun p : Fin l ↦ (c p : U)), D_U z = 0 := by
    rintro _ ⟨p, rfl⟩
    exact Derivation.mem_constantSubfield_iff.mp (c p).2
  have hE_const_gen : IntermediateField.adjoin M (D_E.constantSubfield : Set E) = ⊤ :=
    Derivation.adjoin_constantSubfield_eq_top_of_le_adjoin_constants hME hEU hC_const hE_sub
  let xE : E := IntermediateField.AdjoinSimple.gen M x
  have hxE_mem : xE ∈ IntermediateField.adjoin M (D_E.constantSubfield : Set E) := by
    rw [hE_const_gen]
    exact IntermediateField.mem_top
  obtain ⟨T, hT_sub, _⟩ := IntermediateField.exists_finset_of_mem_adjoin hxE_mem
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let c' : Fin T.card → D_E.constantSubfield := fun i ↦ ⟨(eT i : E), hT_sub (eT i).2⟩
  have hE_fg_const : IntermediateField.adjoin M (Set.range fun i ↦ (c' i : E)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hx_in : xE ∈ IntermediateField.adjoin M (Set.range fun i ↦ (c' i : E)) := by
      have hrange : (Set.range fun i ↦ (c' i : E)) = (T : Set E) := by
        ext w
        constructor
        · rintro ⟨i, rfl⟩
          exact (eT i).2
        · intro hw
          exact ⟨eT.symm ⟨w, hw⟩, congrArg Subtype.val (eT.apply_symm_apply ⟨w, hw⟩)⟩
      rwa [hrange]
    have htop : M⟮xE⟯ = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_singleton]
      rfl
    have hle : M⟮xE⟯ ≤ IntermediateField.adjoin M (Set.range fun i ↦ (c' i : E)) :=
      IntermediateField.adjoin_simple_le_iff.mpr hx_in
    exact hle (htop ▸ IntermediateField.mem_top)
  exact riccati_of_constant_generators hMU hME hEU f hx_tr_M hDx_K AlgEquiv.refl (fun _ ↦ rfl) c'
    hE_fg_const

private lemma internalToConstants_ode1System_of_riccati
    {k : Type*} {K U : Type u} [CommRing k] [Field K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : D_K.IsUniversalDiffExtension D_U) (f : RatFunc K) {a₀ a₁ a₂ : K}
    (hf : f = RatFunc.C a₂ * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X + RatFunc.C a₀) :
    IsInternalToConstants (K := K) D_U (ode1System f) := by
  classical
  have heval : ∀ z : U, Polynomial.aeval z f.num / Polynomial.aeval z f.denom =
      algebraMap K U a₂ * z ^ 2 + algebraMap K U a₁ * z + algebraMap K U a₀ := fun z ↦ by
    have hp : f = algebraMap K[X] (RatFunc K) (Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) := by
      rw [hf]
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hp, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]
    simp
  let S₀ : Finset U := ∅
  let M₀ := Derivation.diffAdjoin K D_U (S₀ : Set U)
  have hM₀_diff : M₀.IsDifferentialIntermediateField D_U :=
    Derivation.isDifferentialIntermediateField_diffAdjoin hU.extends (S₀ : Set U)
  have hM₀_fg : Derivation.IsDiffFinitelyGenerated K hM₀_diff.restrictDerivation :=
    Derivation.isDiffFinitelyGenerated_diffAdjoin hU.extends S₀
  obtain ⟨v₁, hv₁⟩ := exists_genericSolution_over hU hM₀_diff hM₀_fg (ode1System f)
  let x₁ : U := v₁ 0
  have hv₁_eq : ![x₁] = v₁ := by ext i; rw [Fin.eq_zero i]; rfl
  have hx₁_K : IsGenericSolution (K := K) D_U (ode1System f) ![x₁] :=
    (hv₁_eq ▸ hv₁).of_intermediateField M₀
  have hDx₁ : D_U x₁ = algebraMap K U a₂ * x₁ ^ 2 + algebraMap K U a₁ * x₁ + algebraMap K U a₀ := by
    rw [← heval x₁]
    exact ((isGenericSolution_ode1System_iff D_U f x₁).mp hx₁_K).2
  let S₁ : Finset U := {x₁}
  let M₁ := Derivation.diffAdjoin K D_U (S₁ : Set U)
  have hM₁_diff : M₁.IsDifferentialIntermediateField D_U :=
    Derivation.isDifferentialIntermediateField_diffAdjoin hU.extends (S₁ : Set U)
  have hM₁_fg : Derivation.IsDiffFinitelyGenerated K hM₁_diff.restrictDerivation :=
    Derivation.isDiffFinitelyGenerated_diffAdjoin hU.extends S₁
  obtain ⟨v₂, hv₂⟩ := exists_genericSolution_over hU hM₁_diff hM₁_fg (ode1System f)
  let x₂ : U := v₂ 0
  have hv₂_eq : ![x₂] = v₂ := by ext i; rw [Fin.eq_zero i]; rfl
  have hx₂_M₁ : IsGenericSolution (K := M₁) D_U
      (mapODESystem (algebraMap K M₁) (ode1System f)) ![x₂] := hv₂_eq ▸ hv₂
  have hx₂_K : IsGenericSolution (K := K) D_U (ode1System f) ![x₂] :=
    hx₂_M₁.of_intermediateField M₁
  have hx₁₂ : x₁ ≠ x₂ := by
    intro heq
    rw [mapODESystem_ode1System] at hx₂_M₁
    have htr : Transcendental M₁ x₂ := ((isGenericSolution_ode1System_iff D_U _ x₂).mp hx₂_M₁).1
    have hx₁_M₁ : x₁ ∈ M₁ := Derivation.subset_diffAdjoin K D_U (S₁ : Set U) (by simp [S₁])
    exact htr (heq ▸ isAlgebraic_algebraMap (⟨x₁, hx₁_M₁⟩ : M₁))
  let S₂ : Finset U := {x₁, x₂}
  let M₂ := Derivation.diffAdjoin K D_U (S₂ : Set U)
  have hM₂_diff : M₂.IsDifferentialIntermediateField D_U :=
    Derivation.isDifferentialIntermediateField_diffAdjoin hU.extends (S₂ : Set U)
  have hM₂_fg : Derivation.IsDiffFinitelyGenerated K hM₂_diff.restrictDerivation :=
    Derivation.isDiffFinitelyGenerated_diffAdjoin hU.extends S₂
  obtain ⟨v₃, hv₃⟩ := exists_genericSolution_over hU hM₂_diff hM₂_fg (ode1System f)
  let x₃ : U := v₃ 0
  have hv₃_eq : ![x₃] = v₃ := by ext i; rw [Fin.eq_zero i]; rfl
  have hx₃_M₂ : IsGenericSolution (K := M₂) D_U
      (mapODESystem (algebraMap K M₂) (ode1System f)) ![x₃] := hv₃_eq ▸ hv₃
  have hx₃_K : IsGenericSolution (K := K) D_U (ode1System f) ![x₃] :=
    hx₃_M₂.of_intermediateField M₂
  have hx₁₃ : x₁ ≠ x₃ := by
    intro heq
    rw [mapODESystem_ode1System] at hx₃_M₂
    have htr : Transcendental M₂ x₃ := ((isGenericSolution_ode1System_iff D_U _ x₃).mp hx₃_M₂).1
    have hx₁_M₂ : x₁ ∈ M₂ := Derivation.subset_diffAdjoin K D_U (S₂ : Set U) (by simp [S₂])
    exact htr (heq ▸ isAlgebraic_algebraMap (⟨x₁, hx₁_M₂⟩ : M₂))
  have hx₂₃ : x₂ ≠ x₃ := by
    intro heq
    rw [mapODESystem_ode1System] at hx₃_M₂
    have htr : Transcendental M₂ x₃ := ((isGenericSolution_ode1System_iff D_U _ x₃).mp hx₃_M₂).1
    have hx₂_M₂ : x₂ ∈ M₂ := Derivation.subset_diffAdjoin K D_U (S₂ : Set U) (by simp [S₂])
    exact htr (heq ▸ isAlgebraic_algebraMap (⟨x₂, hx₂_M₂⟩ : M₂))
  have hDx₂ : D_U x₂ = algebraMap K U a₂ * x₂ ^ 2 + algebraMap K U a₁ * x₂ + algebraMap K U a₀ := by
    rw [← heval x₂]
    exact ((isGenericSolution_ode1System_iff D_U f x₂).mp hx₂_K).2
  have hDx₃ : D_U x₃ = algebraMap K U a₂ * x₃ ^ 2 + algebraMap K U a₁ * x₃ + algebraMap K U a₀ := by
    rw [← heval x₃]
    exact ((isGenericSolution_ode1System_iff D_U f x₃).mp hx₃_K).2
  let ySol : Fin 3 → Fin 1 → U := ![ ![x₁], ![x₂], ![x₃] ]
  rw [isInternalToConstants_iff]
  refine ⟨3, ySol, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · fin_cases i
    · exact hx₁_K
    · exact hx₂_K
    · exact hx₃_K
  · let x : U := y 0
    have hy_eq : ![x] = y := by ext i; rw [Fin.eq_zero i]; rfl
    have hx_K : IsGenericSolution (K := K) D_U (ode1System f) ![x] := hy_eq ▸ hy
    have hDx : D_U x = algebraMap K U a₂ * x ^ 2 + algebraMap K U a₁ * x + algebraMap K U a₀ := by
      rw [← heval x]
      exact ((isGenericSolution_ode1System_iff D_U f x).mp hx_K).2
    by_cases hxx₁ : x = x₁
    · refine ⟨0, Fin.elim0, fun j ↦ ?_⟩
      rw [Fin.eq_zero j]
      change x ∈ IntermediateField.adjoin K (Set.range (Function.uncurry ySol) ∪ Set.range _)
      rw [hxx₁]
      exact IntermediateField.subset_adjoin K _ (Or.inl ⟨(0, 0), rfl⟩)
    · let cVal : U := ((x - x₂) * (x₃ - x₁)) / ((x - x₁) * (x₃ - x₂))
      have hcVal : D_U cVal = 0 :=
        Derivation.riccati_crossRatio_deriv_eq_zero D_U hDx hDx₁ hDx₂ hDx₃
      let c : Fin 1 → D_U.constantSubfield :=
        fun _ ↦ ⟨cVal, Derivation.mem_constantSubfield_iff.mpr hcVal⟩
      refine ⟨1, c, fun j ↦ ?_⟩
      rw [Fin.eq_zero j]
      change x ∈ IntermediateField.adjoin K
        (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U)))
      have hcr := Derivation.mem_adjoin_of_riccati_crossRatio K hxx₁ hx₁₂ hx₁₃ hx₂₃
      have hsub : ({x₁, x₂, x₃, cVal} : Set U) ⊆
          (IntermediateField.adjoin K
            (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U))) : Set U) := by
        intro z hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨(0, 0), rfl⟩)
        · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨(1, 0), rfl⟩)
        · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨(2, 0), rfl⟩)
        · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨0, rfl⟩)
      exact (IntermediateField.adjoin_le_iff.mpr hsub) hcr

/-- **Theorem 2 (`f-is-ricatti`, Kumbhakar–Srinivasan)**: over a characteristic-zero differential
field `(K, D_K)` with universal differential extension `(U, D_U)`, the autonomous first-order
differential equation `x' = f(x)` (`ode1System f`) is internal to the constants of `U` if and only
if `f(X) = a₂ X² + a₁ X + a₀` is a polynomial over `K` of degree at most `2`. -/
theorem f_is_riccati
    {k : Type*} {K U : Type u} [CommRing k] [Field K] [CharZero K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : D_K.IsUniversalDiffExtension D_U) (f : RatFunc K) :
    IsInternalToConstants (K := K) D_U (ode1System f) ↔
      ∃ a₀ a₁ a₂ : K,
        f = RatFunc.C a₂ * RatFunc.X ^ 2 + RatFunc.C a₁ * RatFunc.X + RatFunc.C a₀ := by
  refine ⟨internalToConstants_ode1System_forward hU f, ?_⟩
  rintro ⟨a₀, a₁, a₂, hf⟩
  exact internalToConstants_ode1System_of_riccati hU f hf

/-- **Remark after Theorem 2 (Kumbhakar–Srinivasan)**: in a differential extension `(E, D_E)` of
`(K, D_K)`, if `K(x) = K(y)` where `x` is transcendental over `K` with `x' = f(x)` (`f : RatFunc K`)
and `y` satisfies a Riccati equation `y' = a₂ y² + a₁ y + a₀` over `K`, then `y` is a Möbius
transformation `(α x + β) / (γ x + δ)` over `K`, and differentiating yields
`f(X) = b₂ X² + b₁ X + b₀` for some `b₀, b₁, b₂ : K`. -/
theorem riccati_of_ratFunc_eq_adjoin_simple
    {k K E : Type*} [CommRing k] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E]
    {D_K : Derivation k K K} {D_E : Derivation k E E}
    (h_ext : ∀ a : K, D_E (algebraMap K E a) = algebraMap K E (D_K a))
    (f : RatFunc K) {x y : E} (hx : Transcendental K x) (heq : K⟮x⟯ = K⟮y⟯)
    (hDx : D_E x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom)
    {a₀ a₁ a₂ : K}
    (hDy : D_E y = algebraMap K E a₂ * y ^ 2 + algebraMap K E a₁ * y + algebraMap K E a₀) :
    ∃ b₀ b₁ b₂ : K,
      f = RatFunc.C b₂ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C b₀ := by
  let e : K⟮x⟯ ≃ₐ[K] RatFunc K := (RatFunc.algEquivOfTranscendental x hx).symm
  have hy_mem : y ∈ K⟮x⟯ := heq ▸ IntermediateField.mem_adjoin_simple_self K y
  let y_sub : K⟮x⟯ := ⟨y, hy_mem⟩
  let r : RatFunc K := e y_sub
  have htop : K⟮r⟯ = ⊤ := by
    have hmap : (K⟮y_sub⟯).map e.toAlgHom = K⟮r⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    have hy_top : K⟮y_sub⟯ = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin]
      simpa [y_sub, IntermediateField.lift_top] using heq.symm
    rw [← hmap, hy_top]
    ext z
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and, iff_true]
    exact ⟨e.symm z, e.apply_symm_apply z⟩
  obtain ⟨α, β, γ, δ, hdet, hmob⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  have hC : ∀ a : K, ((e.symm (RatFunc.C a) : K⟮x⟯) : E) = algebraMap K E a := fun a ↦ by
    rw [← RatFunc.algebraMap_eq_C, e.symm.commutes]
    rfl
  have hX : ((e.symm RatFunc.X : K⟮x⟯) : E) = x := by
    simp [e, RatFunc.algEquivOfTranscendental_X]
  have hden : algebraMap K E γ * x + algebraMap K E δ ≠ 0 := by
    have hden_ne : RatFunc.C γ * RatFunc.X + RatFunc.C δ ≠ 0 := RatFunc.mobiusOf_den_ne_zero hdet
    intro h0
    apply hden_ne
    apply e.symm.injective
    apply (algebraMap K⟮x⟯ E).injective
    rw [map_zero, map_zero, map_add, map_mul]
    simpa [hC, hX] using h0
  have hy_eq : y = (algebraMap K E α * x + algebraMap K E β) /
      (algebraMap K E γ * x + algebraMap K E δ) := by
    have h1 := congrArg (fun z : RatFunc K ↦ ((e.symm z : K⟮x⟯) : E)) hmob
    have he_y : ((e.symm r : K⟮x⟯) : E) = y := by simp [r, y_sub]
    rw [he_y] at h1
    rw [← h1, RatFunc.mobiusOf_def]
    simp [hC, hX]
  let u := algebraMap K E α * x + algebraMap K E β
  let v := algebraMap K E γ * x + algebraMap K E δ
  have hy_uv : y = u / v := hy_eq
  have hDy_div := congrArg D_E hy_uv
  rw [hDy, D_E.leibniz_div, smul_eq_mul] at hDy_div
  have hDu : D_E u = algebraMap K E (D_K α) * x + algebraMap K E α * D_E x +
      algebraMap K E (D_K β) := by
    simp only [u, map_add, Derivation.leibniz, h_ext, smul_eq_mul]
    ring
  have hDv : D_E v = algebraMap K E (D_K γ) * x + algebraMap K E γ * D_E x +
      algebraMap K E (D_K δ) := by
    simp only [v, map_add, Derivation.leibniz, h_ext, smul_eq_mul]
    ring
  have hmul_v2 := congrArg (· * v ^ 2) hDy_div
  have hmul_lhs : (algebraMap K E a₂ * y ^ 2 + algebraMap K E a₁ * y + algebraMap K E a₀) *
      v ^ 2 = algebraMap K E a₂ * u ^ 2 + algebraMap K E a₁ * u * v +
      algebraMap K E a₀ * v ^ 2 := by
    rw [hy_uv, div_pow, add_mul, add_mul]
    have h1 : algebraMap K E a₂ * (u ^ 2 / v ^ 2) * v ^ 2 = algebraMap K E a₂ * u ^ 2 := by
      rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hden)]
    have h2 : algebraMap K E a₁ * (u / v) * v ^ 2 = algebraMap K E a₁ * u * v := by
      rw [sq, mul_assoc, ← mul_assoc (u / v), div_mul_cancel₀ _ hden]
      ring
    rw [h1, h2]
  have hmul_rhs : (v⁻¹ ^ 2 * (v • D_E u - u • D_E v)) * v ^ 2 = v * D_E u - u * D_E v := by
    simp only [smul_eq_mul]
    rw [inv_pow, mul_comm (v ^ 2)⁻¹ _, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hden), mul_one]
  rw [hmul_lhs, hmul_rhs, hDu, hDv] at hmul_v2
  let d := α * δ - β * γ
  have hd_ne : algebraMap K E d ≠ 0 := (map_ne_zero _).mpr hdet
  let c₂ : K := a₂ * α ^ 2 + a₁ * α * γ + a₀ * γ ^ 2 - (γ * D_K α - α * D_K γ)
  let c₁ : K := 2 * a₂ * α * β + a₁ * (α * δ + β * γ) + 2 * a₀ * γ * δ -
    (γ * D_K β + δ * D_K α - α * D_K δ - β * D_K γ)
  let c₀ : K := a₂ * β ^ 2 + a₁ * β * δ + a₀ * δ ^ 2 - (δ * D_K β - β * D_K δ)
  have hquad_d : algebraMap K E d * D_E x =
      algebraMap K E c₂ * x ^ 2 + algebraMap K E c₁ * x + algebraMap K E c₀ := by
    simp only [c₂, c₁, c₀, d, u, v, map_sub, map_add, map_mul, map_pow, map_ofNat] at hmul_v2 ⊢
    linear_combination -hmul_v2
  have hDx_quad : D_E x = algebraMap K E (c₂ / d) * x ^ 2 + algebraMap K E (c₁ / d) * x +
      algebraMap K E (c₀ / d) := by
    apply mul_left_cancel₀ hd_ne
    rw [hquad_d]
    simp only [map_div₀]
    field_simp [hd_ne]
  rw [hDx_quad] at hDx
  obtain ⟨b₀, b₁, b₂, _, _, _, hf⟩ :=
    Derivation.ratFunc_eq_quadratic_of_aeval_eq_quadratic hx f hDx.symm
  exact ⟨b₀, b₁, b₂, hf⟩

end MainTheorems

end

end Papers.arxiv_2509_02439
