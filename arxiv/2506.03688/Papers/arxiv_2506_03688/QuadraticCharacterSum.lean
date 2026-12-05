module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, "On
   irredundant orthogonal arrays", arXiv:2506.03688 (v1), https://arxiv.org/abs/2506.03688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.FunctionField.Radical.Genus
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Weil Quadratic Character Sum Bounds and Pairwise-Square Point Sets

This module provides the finite-field character-sum helper used in Section 3.6 (Corollary 2(2))
of Maryam Bajalan and Peter Boyvalenkov, *On irredundant orthogonal arrays* (`arXiv:2506.03688v1`),
following Jin and Xing (2016, Theorem 3.2(2)):

1. Via the quadratic function field $K = F(X)[Y]/(Y^2 - \prod_{j \in S}(X - \alpha_j))$,
   Stichtenoth's hyperelliptic genus formula (`TauCeti.two_mul_genus_eq_of_pow_eq_of_squarefree`),
   and the Hasse–Weil bound (`TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt`),
   every nonempty subset $S$ of distinct elements $\alpha_j \in F$ over a finite field $F$ of odd
   characteristic satisfies
   $$\Bigl|\sum_{x \in F} \chi_F\Bigl(\prod_{j \in S} (x - \alpha_j)\Bigr)\Bigr|
     \le (|S| - 1)\sqrt{|F|}.$$
2. Consequently, whenever $4^n n^2 \le |F|$ and $m \le n$, there exists an injective tuple
   $\alpha : \mathrm{Fin}\ m \to F$ such that $\alpha_i - \alpha_j$ is a square in $F$ for all
   $j < i$.

## Main declarations

* `Papers.«arxiv-2506.03688».abs_sum_quadraticChar_prod_sub_le`: Weil quadratic character sum
  bound for products of distinct linear factors over finite fields of odd characteristic.
* `Papers.«arxiv-2506.03688».exists_injective_pairwise_isSquare_sub`: inductive construction of
  `m ≤ n` distinct elements of `F` with pairwise-square differences whenever `4 ^ n * n ^ 2 ≤ |F|`.

## Source correspondence

* `Irredundant_Orthogonal_Arrays.tex` (`arXiv:2506.03688v1`):
  * Section 3.6, Corollary 2(2) (`q ≡ 1 (mod 4)` and `q ≥ 4 ^ n * n ^ 2`):
    `Papers.«arxiv-2506.03688».exists_injective_pairwise_isSquare_sub`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_03688

open Finset Polynomial TauCeti
open scoped IntermediateField

section QuadraticCharacterBound

variable {F : Type*} [Field F]

private lemma two_ne_zero_of_ringChar_ne_two (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h0
  apply hchar
  refine ringChar.eq_iff.mpr ⟨fun n ↦ ?_⟩
  constructor
  · intro hn
    rw [← Nat.mod_add_div n 2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h0, zero_mul, add_zero]
      at hn
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · exact Nat.dvd_of_mod_eq_zero hm
    · rw [hm, Nat.cast_one] at hn
      exact False.elim (one_ne_zero hn)
  · rintro ⟨k, rfl⟩
    simp [h0]

private lemma squarefree_prod_X_sub_C {ι : Type*} (s : Finset ι) (α : ι → F)
    (hα : Set.InjOn α s) :
    Squarefree (∏ j ∈ s, (X - C (α j)) : F[X]) := by
  rw [← Finset.prod_coe_sort s (fun j ↦ X - C (α j))]
  exact (separable_prod_X_sub_C_iff.mpr fun a b hab ↦
    Subtype.ext (hα a.2 b.2 hab)).squarefree

private noncomputable def adjoinRootXSubCEquiv (x : F) :
    AdjoinRoot (X - C x : F[X]) ≃ₐ[F] F :=
  let fRing : AdjoinRoot (X - C x : F[X]) →+* F :=
    AdjoinRoot.lift (RingHom.id F) x (by rw [eval₂_sub, eval₂_X, eval₂_C]; exact sub_self x)
  let toH : AdjoinRoot (X - C x : F[X]) →ₐ[F] F :=
    { fRing with
      commutes' := fun a ↦ by
        change fRing (AdjoinRoot.of (X - C x) a) = a
        exact AdjoinRoot.lift_of _ }
  let invH : F →ₐ[F] AdjoinRoot (X - C x : F[X]) :=
    Algebra.ofId F (AdjoinRoot (X - C x : F[X]))
  AlgEquiv.ofAlgHom toH invH
    (AlgHom.ext fun a ↦ toH.commutes a)
    (AdjoinRoot.algHom_ext (by
      change invH (fRing (AdjoinRoot.root (X - C x))) = AdjoinRoot.root (X - C x)
      rw [AdjoinRoot.lift_root]
      have h0 : AdjoinRoot.mk (X - C x) (X - C x) = 0 := AdjoinRoot.mk_self
      rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
      exact h0.symm))

private lemma adjoinRootXSubCEquiv_mk (x : F) (p : F[X]) :
    adjoinRootXSubCEquiv x (AdjoinRoot.mk (X - C x) p) = p.eval x := by
  change (AdjoinRoot.lift (RingHom.id F) x
    (by rw [eval₂_sub, eval₂_X, eval₂_C]; exact sub_self x))
    (AdjoinRoot.mk (X - C x) p) = p.eval x
  rw [AdjoinRoot.lift_mk]
  rfl

private lemma card_rationalPlaces_fiber_linear [Fintype F] [DecidableEq F]
    {K : Type*} [Field K] [Algebra F K] [Algebra (RatFunc F) K]
    [IsScalarTower F (RatFunc F) K] [FiniteDimensional (RatFunc F) K]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hf_sqf : Squarefree f)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) f))
    (hmin : minpoly (RatFunc F) y = X ^ 2 - C (algebraMap F[X] (RatFunc F) f))
    (hfr : Module.finrank (RatFunc F) K = 2) (x : F) :
    Nat.card {Q : Place F K |
      Q.degree = 1 ∧ Q.restrict F (RatFunc F) = Place.adicOfIrreducible (irreducible_X_sub_C x)} =
    (1 + quadraticChar F (f.eval x)).toNat := by
  classical
  set E₀ := RatFunc F
  set u : E₀ := algebraMap F[X] E₀ f
  have hE₀ : IsFunctionField F E₀ := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hE₀.finite_extension
  set q := X - C x
  have hqi : Irreducible q := irreducible_X_sub_C x
  set P := Place.ofPrime F E₀ (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  have hPadic : Place.adicOfIrreducible hqi = P := Place.adicOfIrreducible_def hqi
  rw [hPadic]
  have hP_deg : P.degree = 1 := by
    rw [← hPadic, Place.degree_adicOfIrreducible hqi, natDegree_X_sub_C]
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  by_cases hqf : q ∣ f
  · have hPord : P.ord u = 1 := by
      rw [← hPadic]
      change (Place.adicOfIrreducible hqi).ord (algebraMap F[X] E₀ f) = 1
      rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hqi hf_sqf, ite_eq_left hqf]
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F)
      (F' := K) hE₀ hK P
    have hQ₀' : Q₀.restrict F E₀ = P := hQ₀
    have htr : Place.IsTotallyRamified E₀ Q₀ :=
      Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one F E₀ (P' := Q₀) hfr hy two_ne_zero
        (by rw [hQ₀', hPord]; simp)
    have hQ₀_deg : Q₀.degree = 1 := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree F E₀ Q₀, hQ₀', hP_deg,
        Place.relativeDegree_eq_one_of_isTotallyRamified F E₀ (P' := Q₀) htr, mul_one]
    have hset : {Q : Place F K | Q.degree = 1 ∧ Q.restrict F E₀ = P} = {Q₀} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hQP⟩ ↦ Place.eq_of_isTotallyRamified F E₀ (P' := Q₀) htr
        (hQP.trans hQ₀'.symm), fun hQ ↦ hQ ▸ ⟨hQ₀_deg, hQ₀'⟩⟩
    have hfeval : f.eval x = 0 := by
      obtain ⟨g, rfl⟩ := hqf
      simp [q]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton, hfeval, quadraticChar_zero, add_zero]
    rfl
  · have hPord0 : P.ord u = 0 := by
      rw [← hPadic]
      change (Place.adicOfIrreducible hqi).ord (algebraMap F[X] E₀ f) = 0
      rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree hqi hf_sqf, ite_eq_right hqf]
    have hu_mem : u ∈ P.integers := by
      rw [Place.mem_integers_iff_ord_nonneg, hPord0]
    set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem⟩
    let hres_equiv : P.ResidueField ≃ₐ[F] F :=
      (Place.quotientAlgEquivResidueFieldOfPrime F E₀
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)).symm.trans
        ((Ideal.quotientEquivAlgOfEq F
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm).symm.trans
          (adjoinRootXSubCEquiv x))
    have hc₀_map : hres_equiv c₀ = f.eval x := by
      have hmk : c₀ = algebraMap F[X] P.ResidueField f := by
        dsimp only [c₀, P]
        rw [Place.algebraMap_residueField]
        congr 1
      have hstep :
          ∀ z : F[X] ⧸ (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi).asIdeal,
            ((Ideal.quotientEquivAlgOfEq F
              (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm).symm.trans
              (adjoinRootXSubCEquiv x)) z =
            adjoinRootXSubCEquiv x
              ((Ideal.quotientEquivAlgOfEq F
                (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm).symm z) :=
        fun _ ↦ rfl
      rw [hmk, ← Place.quotientAlgEquivResidueFieldOfPrime_mk,
        ← Ideal.quotientEquivAlgOfEq_mk F
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm]
      dsimp only [hres_equiv]
      rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hstep, AlgEquiv.symm_apply_apply]
      exact adjoinRootXSubCEquiv_mk x f
    have hfeval_ne : f.eval x ≠ 0 := by
      intro h0
      apply hqf
      exact dvd_iff_isRoot.mpr h0
    set φ : P.integers[X] := X ^ 2 - C ⟨u, hu_mem⟩
    have hφ_min : φ.map (algebraMap P.integers E₀) = minpoly E₀ y := by
      rw [hmin]
      simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      rfl
    have hφ_res : φ.map (IsLocalRing.residue P.integers) = X ^ 2 - C c₀ := by
      simp [φ, c₀]
    by_cases hsq : IsSquare (f.eval x)
    · obtain ⟨r, hr⟩ := hsq
      have hr_ne : r ≠ 0 := by
        intro h0
        subst h0
        simp only [mul_zero] at hr
        exact hfeval_ne hr
      have hr_neg_ne : r ≠ -r := by
        intro h0
        have : (2 : F) * r = 0 := by linear_combination h0
        rcases mul_eq_zero.mp this with h2 | hr0
        · exact h2F h2
        · exact hr_ne hr0
      set r₁ : P.ResidueField := hres_equiv.symm r
      set r₂ : P.ResidueField := hres_equiv.symm (-r)
      have hr12_ne : r₁ ≠ r₂ := fun h ↦ hr_neg_ne (hres_equiv.symm.injective h)
      have hfac_res :
          (∏ b : Bool, (if b then X - C r₁ else X - C r₂)) =
            φ.map (IsLocalRing.residue P.integers) := by
        rw [hφ_res, Fintype.prod_bool]
        apply Polynomial.map_injective hres_equiv.toRingHom hres_equiv.injective
        simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, ↓reduceIte,
          Bool.false_eq_true, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
          RingHom.coe_coe, Polynomial.map_pow, r₁, r₂, AlgEquiv.apply_symm_apply, hc₀_map]
        rw [hr, C_mul, map_neg, sq]
        ring
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F)
        (k' := F) hE₀ P hgen hφ_min (ι := Bool)
        (γ := fun b ↦ if b then X - C r₁ else X - C r₂)
        (fun b ↦ by cases b <;> exact monic_X_sub_C _)
        (fun b ↦ by cases b <;> exact irreducible_X_sub_C _)
        (fun b₁ b₂ h ↦ by
          cases b₁ <;> cases b₂
          · rfl
          · exfalso
            have h0 := congrArg (fun p : P.ResidueField[X] ↦ p.eval r₁) h
            simp only [Bool.false_eq_true, ite_false, ite_true, eval_sub, eval_X, eval_C,
              sub_self] at h0
            exact hr12_ne (sub_eq_zero.mp h0)
          · exfalso
            have h0 := congrArg (fun p : P.ResidueField[X] ↦ p.eval r₁) h
            simp only [ite_true, Bool.false_eq_true, ite_false, eval_sub, eval_X, eval_C,
              sub_self] at h0
            exact hr12_ne (sub_eq_zero.mp h0.symm)
          · rfl)
        hfac_res
      have hbij : Bool ≃ {Q : Place F K | Q.degree = 1 ∧ Q.restrict F E₀ = P} :=
        { toFun := fun b ↦ ⟨(e b).1, ⟨by
            have hrel := he b
            cases b
            · simp only [Bool.false_eq_true, ite_false, natDegree_X_sub_C] at hrel
              rw [Place.degree_eq_degree_restrict_mul_relativeDegree F E₀ (e false).1,
                (e false).2, hP_deg, hrel, mul_one]
            · simp only [ite_true, natDegree_X_sub_C] at hrel
              rw [Place.degree_eq_degree_restrict_mul_relativeDegree F E₀ (e true).1,
                (e true).2, hP_deg, hrel, mul_one], (e b).2⟩⟩
          invFun := fun Q ↦ e.symm ⟨Q.1, Q.2.2⟩
          left_inv := fun b ↦ by simp
          right_inv := fun Q ↦ by
            dsimp only
            apply Subtype.ext
            exact congrArg (fun z : {P' : Place F K // P'.restrict F E₀ = P} ↦ z.1)
              (e.apply_symm_apply ⟨Q.1, Q.2.2⟩) }
      rw [← Nat.card_congr hbij]
      simp [(quadraticChar_one_iff_isSquare hfeval_ne).mpr ⟨r, hr⟩]
    · have hirr_F : Irreducible (X ^ 2 - C (f.eval x) : F[X]) := by
        refine irreducible_of_degree_le_three_of_not_isRoot
          (by rw [natDegree_X_pow_sub_C]; simp) ?_
        intro a ha
        rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha
        exact hsq ⟨a, by rw [← ha, sq]⟩
      have hirr_res : Irreducible (X ^ 2 - C c₀ : P.ResidueField[X]) := by
        have hmap_eq : Polynomial.mapEquiv hres_equiv.toRingEquiv (X ^ 2 - C c₀) =
            X ^ 2 - C (f.eval x) := by
          simp [Polynomial.mapEquiv_apply, hc₀_map]
        rw [← hmap_eq] at hirr_F
        exact (MulEquiv.irreducible_iff
          (Polynomial.mapEquiv hres_equiv.toRingEquiv).toMulEquiv).mp hirr_F
      have hfac_res :
          (∏ _u : Unit, (X ^ 2 - C c₀)) =
            φ.map (IsLocalRing.residue P.integers) := by
        simp [hφ_res]
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F)
        (k' := F) hE₀ P hgen hφ_min (ι := Unit) (γ := fun _ ↦ X ^ 2 - C c₀)
        (fun _ ↦ monic_X_pow_sub_C c₀ two_ne_zero)
        (fun _ ↦ hirr_res)
        (fun _ _ _ ↦ rfl)
        hfac_res
      have hemp : IsEmpty {Q : Place F K | Q.degree = 1 ∧ Q.restrict F E₀ = P} := by
        refine ⟨fun Q ↦ ?_⟩
        set u₀ : Unit := e.symm ⟨Q.1, Q.2.2⟩
        have hrel := he u₀
        have heqQ : (e u₀).1 = Q.1 := congrArg Subtype.val (e.apply_symm_apply ⟨Q.1, Q.2.2⟩)
        rw [heqQ, natDegree_X_pow_sub_C] at hrel
        have hdeg := Q.2.1
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree F E₀ Q.1, Q.2.2, hP_deg,
          hrel] at hdeg
        omega
      have hchi_neg : quadraticChar F (f.eval x) = -1 := by
        rcases quadraticChar_isQuadratic F (f.eval x) with h | h | h
        · exact False.elim (hfeval_ne (quadraticChar_eq_zero_iff.mp h))
        · exact False.elim (hsq ((quadraticChar_one_iff_isSquare hfeval_ne).mp h))
        · exact h
      simp [hchi_neg]

private lemma card_rationalPlaces_fiber_infty
    {K : Type*} [Field K] [Algebra F K] [Algebra (RatFunc F) K]
    [IsScalarTower F (RatFunc F) K] [FiniteDimensional (RatFunc F) K]
    (hchar : ringChar F ≠ 2) {f : F[X]} (hf_mon : f.Monic)
    {y : K} (hgen : (RatFunc F)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) f))
    (hfr : Module.finrank (RatFunc F) K = 2) :
    Nat.card {Q : Place F K | Q.degree = 1 ∧ Q.restrict F (RatFunc F) = Place.infty F} =
      if Odd f.natDegree then 1 else 2 := by
  classical
  set E₀ := RatFunc F
  set u : E₀ := algebraMap F[X] E₀ f
  have hE₀ : IsFunctionField F E₀ := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hE₀.finite_extension
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  split_ifs with hodd
  · obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F)
      (F' := K) hE₀ hK (Place.infty F)
    have hQ₀' : Q₀.restrict F E₀ = Place.infty F := hQ₀
    have hgcd_inf : Int.gcd 2 ((Place.infty F).ord u) = 1 := by
      rw [Place.ord_infty, RatFunc.intDegree_polynomial, Int.gcd_neg]
      change Nat.gcd 2 f.natDegree = 1
      exact Nat.coprime_two_left.mpr hodd
    have htr : Place.IsTotallyRamified E₀ Q₀ :=
      Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one F E₀ (P' := Q₀) hfr hy two_ne_zero
        (by rw [hQ₀']; exact hgcd_inf)
    have hQ₀_deg : Q₀.degree = 1 := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree F E₀ Q₀, hQ₀', Place.degree_infty,
        Place.relativeDegree_eq_one_of_isTotallyRamified F E₀ (P' := Q₀) htr, mul_one]
    have hset : {Q : Place F K | Q.degree = 1 ∧ Q.restrict F E₀ = Place.infty F} = {Q₀} := by
      ext Q
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hQP⟩ ↦ Place.eq_of_isTotallyRamified F E₀ (P' := Q₀) htr
        (hQP.trans hQ₀'.symm), fun hQ ↦ hQ ▸ ⟨hQ₀_deg, hQ₀'⟩⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  · have heven : Even f.natDegree := Nat.not_odd_iff_even.mp hodd
    obtain ⟨m, hm⟩ := heven
    have hX_ne : (RatFunc.X : E₀) ≠ 0 := RatFunc.X_ne_zero
    set z : K := y * algebraMap E₀ K ((RatFunc.X : E₀)⁻¹ ^ m)
    set uInf : E₀ := u * (RatFunc.X : E₀)⁻¹ ^ (2 * m)
    have hz_sq : z ^ 2 = algebraMap E₀ K uInf := by
      dsimp only [z, uInf]
      rw [mul_pow, hy, ← map_pow, ← pow_mul, ← map_mul]
      congr 2
      ring
    have hgen_z : E₀⟮z⟯ = ⊤ := by
      have hy_eq : y = z * algebraMap E₀ K ((RatFunc.X : E₀) ^ m) := by
        dsimp only [z]
        rw [mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hX_ne, one_pow, map_one, mul_one]
      have hymem : y ∈ E₀⟮z⟯ := by
        rw [hy_eq]
        exact mul_mem (IntermediateField.mem_adjoin_simple_self E₀ z)
          (IntermediateField.algebraMap_mem _ _)
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_simple_le_iff]
      exact hymem
    have hord_inf : (Place.infty F).ord uInf = 0 := by
      dsimp only [uInf]
      rw [(Place.infty F).ord_mul (RatFunc.algebraMap_ne_zero hf_mon.ne_zero)
        (pow_ne_zero _ (inv_ne_zero hX_ne)), Place.ord_infty, RatFunc.intDegree_polynomial,
        (Place.infty F).ord_pow, Place.ord_inv, Place.ord_infty, RatFunc.intDegree_X]
      omega
    have huInf_mem : uInf ∈ (Place.infty F).integers := by
      rw [Place.mem_integers_iff_ord_nonneg, hord_inf]
    have hint_deg : uInf.intDegree = 0 := by
      have h0 := hord_inf
      rw [Place.ord_infty] at h0
      omega
    have hnum_lc : uInf.num.leadingCoeff = 1 := by
      have huInf_eq : uInf = algebraMap F[X] E₀ f / algebraMap F[X] E₀ (X ^ (2 * m)) := by
        dsimp only [uInf, u]
        rw [map_pow, RatFunc.algebraMap_X, inv_pow, div_eq_mul_inv]
      have hmul : uInf.num * (X ^ (2 * m) : F[X]) = f * uInf.denom := by
        have h1 : (algebraMap F[X] E₀ uInf.num) * (algebraMap F[X] E₀ (X ^ (2 * m))) =
            (algebraMap F[X] E₀ f) * (algebraMap F[X] E₀ uInf.denom) := by
          have hnd : algebraMap F[X] E₀ uInf.num / algebraMap F[X] E₀ uInf.denom =
              algebraMap F[X] E₀ f / algebraMap F[X] E₀ (X ^ (2 * m)) :=
            (RatFunc.num_div_denom uInf).trans huInf_eq
          have hden1 : algebraMap F[X] E₀ uInf.denom ≠ 0 :=
            RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero uInf)
          have hden2 : algebraMap F[X] E₀ (X ^ (2 * m)) ≠ 0 :=
            RatFunc.algebraMap_ne_zero (monic_X_pow (2 * m)).ne_zero
          calc algebraMap F[X] E₀ uInf.num * algebraMap F[X] E₀ (X ^ (2 * m))
              = (algebraMap F[X] E₀ uInf.num / algebraMap F[X] E₀ uInf.denom) *
                  algebraMap F[X] E₀ uInf.denom * algebraMap F[X] E₀ (X ^ (2 * m)) := by
                rw [div_mul_cancel₀ _ hden1]
            _ = (algebraMap F[X] E₀ f / algebraMap F[X] E₀ (X ^ (2 * m))) *
                  algebraMap F[X] E₀ (X ^ (2 * m)) * algebraMap F[X] E₀ uInf.denom := by
                rw [hnd]; ring
            _ = algebraMap F[X] E₀ f * algebraMap F[X] E₀ uInf.denom := by
                rw [div_mul_cancel₀ _ hden2]
        rw [← map_mul, ← map_mul] at h1
        exact RatFunc.algebraMap_injective F h1
      have hlc := congrArg Polynomial.leadingCoeff hmul
      rw [leadingCoeff_mul, leadingCoeff_mul, (monic_X_pow (2 * m)).leadingCoeff,
        hf_mon.leadingCoeff, (RatFunc.monic_denom uInf).leadingCoeff, mul_one, one_mul] at hlc
      exact hlc
    have hres_one : IsLocalRing.residue (Place.infty F).integers ⟨uInf, huInf_mem⟩ = 1 := by
      have hlt := Place.valuation_infty_sub_leadingCoeff_div_lt_one hint_deg
      rw [(RatFunc.monic_denom uInf).leadingCoeff, hnum_lc, div_one, map_one] at hlt
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue (Place.infty F).integers), ← map_sub]
      exact ((Place.infty F).residue_eq_zero_iff_valuation_lt_one).mpr hlt
    have hmin_z : minpoly E₀ z = X ^ 2 - C uInf := by
      have hdvd : minpoly E₀ z ∣ X ^ 2 - C uInf :=
        minpoly.dvd E₀ z (by rw [map_sub, aeval_X_pow, aeval_C, hz_sq, sub_self])
      have hdeg_min : (minpoly E₀ z).natDegree = 2 := by
        rw [← hfr, ← IntermediateField.finrank_top', ← hgen_z,
          IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z)]
      exact (eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic (Algebra.IsIntegral.isIntegral z))
        (monic_X_pow_sub_C uInf two_ne_zero) hdvd
        (by rw [natDegree_X_pow_sub_C]; omega)).symm
    set φInf : (Place.infty F).integers[X] := X ^ 2 - C ⟨uInf, huInf_mem⟩
    have hφ_min : φInf.map (algebraMap (Place.infty F).integers E₀) = minpoly E₀ z := by
      rw [hmin_z]
      simp only [φInf, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      rfl
    have hneg1_ne : (1 : (Place.infty F).ResidueField) ≠ -1 := by
      intro h0
      have h2 : (2 : (Place.infty F).ResidueField) = 0 := by linear_combination h0
      rw [← map_ofNat (algebraMap F (Place.infty F).ResidueField) 2] at h2
      exact h2F ((algebraMap F (Place.infty F).ResidueField).injective
        (h2.trans (map_zero _).symm))
    have hfac_res :
        (∏ b : Bool, (if b then X - C 1 else X - C (-1))) =
          φInf.map (IsLocalRing.residue (Place.infty F).integers) := by
      rw [Fintype.prod_bool]
      simp only [φInf, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hres_one, ite_true,
        Bool.false_eq_true, ite_false, map_neg, map_one]
      ring
    obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F)
      (k' := F) hE₀ (Place.infty F) hgen_z hφ_min (ι := Bool)
      (γ := fun b ↦ if b then X - C 1 else X - C (-1))
      (fun b ↦ by cases b <;> exact monic_X_sub_C _)
      (fun b ↦ by cases b <;> exact irreducible_X_sub_C _)
      (fun b₁ b₂ h ↦ by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          have h0 := congrArg (fun p : (Place.infty F).ResidueField[X] ↦ p.eval 1) h
          simp only [Bool.false_eq_true, ite_false, ite_true, eval_sub, eval_X, eval_C,
            sub_self, sub_neg_eq_add] at h0
          exact hneg1_ne (by linear_combination h0)
        · exfalso
          have h0 := congrArg (fun p : (Place.infty F).ResidueField[X] ↦ p.eval 1) h
          simp only [ite_true, Bool.false_eq_true, ite_false, eval_sub, eval_X, eval_C,
            sub_self, sub_neg_eq_add] at h0
          exact hneg1_ne (by linear_combination -h0)
        · rfl)
      hfac_res
    have hbij : Bool ≃ {Q : Place F K | Q.degree = 1 ∧ Q.restrict F E₀ = Place.infty F} :=
      { toFun := fun b ↦ ⟨(e b).1, ⟨by
          have hrel := he b
          cases b
          · simp only [Bool.false_eq_true, ite_false, natDegree_X_sub_C] at hrel
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F E₀ (e false).1,
              (e false).2, Place.degree_infty, hrel, mul_one]
          · simp only [ite_true, natDegree_X_sub_C] at hrel
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F E₀ (e true).1,
              (e true).2, Place.degree_infty, hrel, mul_one], (e b).2⟩⟩
        invFun := fun Q ↦ e.symm ⟨Q.1, Q.2.2⟩
        left_inv := fun b ↦ by simp
        right_inv := fun Q ↦ by
          dsimp only
          apply Subtype.ext
          exact congrArg (fun z : {P' : Place F K // P'.restrict F E₀ = Place.infty F} ↦ z.1)
            (e.apply_symm_apply ⟨Q.1, Q.2.2⟩) }
    rw [← Nat.card_congr hbij]
    simp

/-- **Weil quadratic character sum bound** (Weil 1948 / Bombieri 1974 / Stichtenoth Theorem
5.2.3): for any finite field `F` of odd characteristic (`ringChar F ≠ 2`), any injective
`α : Fin m → F`, and any nonempty `S : Finset (Fin m)`,
`|(∑ x : F, quadraticChar F (∏ j ∈ S, (x - α j)) : ℝ)| ≤`
`(S.card - 1) * Real.sqrt (Fintype.card F)`. -/
theorem abs_sum_quadraticChar_prod_sub_le [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {m : ℕ} {α : Fin m → F} (hα : Function.Injective α)
    {S : Finset (Fin m)} (hSne : S.Nonempty) :
    |(∑ x : F, quadraticChar F (∏ j ∈ S, (x - α j)) : ℝ)| ≤
      ((S.card : ℝ) - 1) * Real.sqrt (Fintype.card F : ℝ) := by
  classical
  set E₀ := RatFunc F
  set f : F[X] := ∏ j ∈ S, (X - C (α j))
  set u : E₀ := algebraMap F[X] E₀ f
  have hf_mon : f.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (α j)
  have hf_deg : f.natDegree = S.card := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (α j)]
    simp
  have hf_sqf : Squarefree f := squarefree_prod_X_sub_C S α hα.injOn
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  obtain ⟨j₀, hj₀⟩ := hSne
  set P₀ := Place.adicOfIrreducible (irreducible_X_sub_C (α j₀))
  have hP₀_ord : P₀.ord u = 1 := by
    change (Place.adicOfIrreducible (irreducible_X_sub_C (α j₀))).ord (algebraMap F[X] E₀ f) = 1
    rw [Place.ord_adicOfIrreducible_algebraMap_of_squarefree
      (irreducible_X_sub_C (α j₀)) hf_sqf]
    exact ite_eq_left (Finset.dvd_prod_of_mem _ hj₀)
  have hirr_Y : Irreducible (X ^ 2 - C u : E₀[X]) :=
    P₀.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one two_ne_zero
      (by rw [Place.ord_valuation, hP₀_ord]; simp)
  have _ : Fact (Irreducible (X ^ 2 - C u : E₀[X])) := ⟨hirr_Y⟩
  let K := AdjoinRoot (X ^ 2 - C u : E₀[X])
  set y : K := AdjoinRoot.root (X ^ 2 - C u : E₀[X])
  have hy_sq : y ^ 2 = algebraMap E₀ K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 - C u : E₀[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hgen : E₀⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hmon_Y : (X ^ 2 - C u : E₀[X]).Monic := monic_X_pow_sub_C u two_ne_zero
  have hmin : minpoly E₀ y = X ^ 2 - C u :=
    (minpoly.eq_of_irreducible_of_monic hirr_Y
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmon_Y).symm
  have hfr : Module.finrank E₀ K = 2 := by
    rw [(AdjoinRoot.powerBasis hmon_Y.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim hmon_Y.ne_zero, natDegree_X_pow_sub_C]
  have _ : FiniteDimensional E₀ K := (AdjoinRoot.powerBasis hmon_Y.ne_zero).finite
  have _ : Algebra.IsSeparable E₀ K :=
    isSeparable_of_pow_eq_of_adjoin_eq_top
      (by rw [← map_natCast (algebraMap F E₀)]; exact (_root_.map_ne_zero _).mpr h2F)
      hy_sq hgen
  have hE₀ : IsFunctionField F E₀ := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hE₀.finite_extension
  have hexK : IsIntegrallyClosedIn F K :=
    isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one hE₀ inferInstance
      hgen hy_sq h2F P₀ (by rw [hP₀_ord]; simp)
  have hgenus := two_mul_genus_eq_of_pow_eq_of_squarefree (k := F) (F := K)
    hgen hy_sq h2F hf_sqf (hf_deg ▸ Finset.card_pos.mpr ⟨j₀, hj₀⟩)
  rw [hf_deg] at hgenus
  have hhw := abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt (k := F) (F := K) hK hexK
  have hcardF : (Nat.card F : ℝ) = (Fintype.card F : ℝ) := by rw [Nat.card_eq_fintype_card]
  set R₁ : Finset (Place F K) := (Place.finite_setOf_degree_le hK 1).toFinset.filter (·.degree = 1)
  have hR₁_card : Nat.card {Q : Place F K | Q.degree = 1} = R₁.card := by
    have hfin : ({Q : Place F K | Q.degree = 1}).Finite :=
      (Place.finite_setOf_degree_le hK 1).subset fun Q hQ ↦ le_of_eq hQ
    have hset : R₁ = hfin.toFinset := by
      ext Q
      simp only [R₁, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  set R_inf : Finset (Place F K) := R₁.filter (fun Q ↦ Q.restrict F E₀ = Place.infty F)
  set R_fin : Finset (Place F K) := R₁.filter (fun Q ↦ Q.restrict F E₀ ≠ Place.infty F)
  have hR₁_split : R₁.card = R_inf.card + R_fin.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1
    ext Q
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hR_inf_card : R_inf.card = if Odd S.card then 1 else 2 := by
    have hset_inf : R_inf =
        (Place.finite_setOf_degree_le hK 1).toFinset.filter
          (fun Q ↦ Q.degree = 1 ∧ Q.restrict F E₀ = Place.infty F) := by
      ext Q
      simp only [R_inf, R₁, Finset.mem_filter]
      tauto
    have hcard_eq : R_inf.card =
        Nat.card {Q : Place F K | Q.degree = 1 ∧ Q.restrict F E₀ = Place.infty F} := by
      have hfin : ({Q : Place F K | Q.degree = 1 ∧ Q.restrict F E₀ = Place.infty F}).Finite :=
        (Place.finite_setOf_degree_le hK 1).subset fun Q hQ ↦ le_of_eq hQ.1
      have hset2 : R_inf = hfin.toFinset := by
        ext Q
        simp only [hset_inf, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h.1, h⟩⟩
      rw [hset2, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    rw [hcard_eq, card_rationalPlaces_fiber_infty hchar hf_mon hgen hy_sq hfr, hf_deg]
  let toRoot : Place F K → F := fun Q ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F E₀) with
    | none => 0
    | some q => -q.1.coeff 0
  have htoRoot : ∀ Q ∈ R_fin,
      Q.restrict F E₀ = Place.adicOfIrreducible (irreducible_X_sub_C (toRoot Q)) := by
    intro Q hQ
    obtain ⟨hQR, hne_inf⟩ := Finset.mem_filter.mp hQ
    have hQdeg : Q.degree = 1 := (Finset.mem_filter.mp hQR).2
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F E₀) with
      _ | ⟨q, hqm, hqi⟩
    · exfalso
      have h1 := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at h1
      exact hne_inf h1
    · have h1 := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at h1
      have hq_deg : q.natDegree = 1 := by
        have hdvd := Place.degree_eq_degree_restrict_mul_relativeDegree F E₀ Q
        rw [hQdeg, h1, Place.degree_adicOfIrreducible hqi] at hdvd
        have hpos : 0 < q.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
        have hrel : 1 ≤ Place.relativeDegree F E₀ Q := Place.one_le_relativeDegree F E₀ Q
        nlinarith
      have hq1 : q.coeff 1 = 1 := by
        rw [← hq_deg]
        exact hqm.coeff_natDegree
      have hq_eq : q = X - C (-q.coeff 0) := by
        conv_lhs =>
          rw [eq_X_add_C_of_natDegree_le_one (le_of_eq hq_deg), hq1, map_one, one_mul]
        rw [map_neg, sub_neg_eq_add, add_comm]
      have hroot_eq : toRoot Q = -q.coeff 0 := by simp [toRoot, hopt]
      rw [h1, hroot_eq]
      congr 1
  have hR_fin_card : R_fin.card = ∑ x : F, (1 + quadraticChar F (f.eval x)).toNat := by
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (s := R_fin) (t := (Finset.univ : Finset F)) (g := toRoot)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.card_eq_sum_ones]
    have hfin : ({Q : Place F K |
        Q.degree = 1 ∧ Q.restrict F E₀ = Place.adicOfIrreducible (irreducible_X_sub_C x)}).Finite :=
      (Place.finite_setOf_degree_le hK 1).subset fun Q hQ ↦ le_of_eq hQ.1
    have hset : R_fin.filter (fun Q ↦ toRoot Q = x) = hfin.toFinset := by
      ext Q
      simp only [R_fin, R₁, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨_, hdeg⟩, hne_inf⟩, hrx⟩
        have hres := htoRoot Q (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (le_of_eq hdeg), hdeg⟩, hne_inf⟩)
        rw [hrx] at hres
        exact ⟨hdeg, hres⟩
      · rintro ⟨hdeg, hres⟩
        have hne_inf : Q.restrict F E₀ ≠ Place.infty F := by
          rw [hres]
          exact Place.adicOfIrreducible_ne_infty _
        have hrx : toRoot Q = x := by
          simp only [toRoot, hres,
            Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F
              ⟨X - C x, monic_X_sub_C x, irreducible_X_sub_C x⟩]
          simp
        exact ⟨⟨⟨le_of_eq hdeg, hdeg⟩, hne_inf⟩, hrx⟩
    rw [hset, ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq,
      card_rationalPlaces_fiber_linear hchar hf_sqf hgen hy_sq hmin hfr x]
  have hsum_nat :
      ((∑ x : F, (1 + quadraticChar F (f.eval x)).toNat : ℕ) : ℤ) =
        (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f.eval x) := by
    push_cast
    have hcard_z : (Fintype.card F : ℤ) = ∑ _x : F, (1 : ℤ) := by simp
    rw [hcard_z, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases quadraticChar_isQuadratic F (f.eval x) with h | h | h <;> simp [h]
  have hfeval_eq : ∀ x : F, f.eval x = ∏ j ∈ S, (x - α j) := by
    intro x
    simp [f, eval_prod]
  simp_rw [← hfeval_eq]
  rw [hR₁_card, hR₁_split, hR_inf_card, hR_fin_card, hcardF] at hhw
  by_cases hodd : Odd S.card
  · simp only [hodd, ↓reduceIte] at hhw
    have hgcd1 : Nat.gcd 2 S.card = 1 := Nat.coprime_two_left.mpr hodd
    have hg2 : 2 * (genus F K : ℤ) = (S.card : ℤ) - 1 := by omega
    have hg_real : 2 * (genus F K : ℝ) = (S.card : ℝ) - 1 := by exact_mod_cast hg2
    have hdiff :
        (((1 + ∑ x : F, (1 + quadraticChar F (f.eval x)).toNat : ℕ) : ℝ) -
          ((Fintype.card F : ℝ) + 1)) =
        (∑ x : F, quadraticChar F (f.eval x) : ℝ) := by
      have hz : ((1 + ∑ x : F, (1 + quadraticChar F (f.eval x)).toNat : ℕ) : ℤ) -
          ((Fintype.card F : ℤ) + 1) = ∑ x : F, quadraticChar F (f.eval x) := by
        rw [Nat.cast_add, hsum_nat]
        push_cast
        ring
      exact_mod_cast hz
    rw [hdiff, hg_real] at hhw
    exact hhw
  · simp only [hodd, ↓reduceIte] at hhw
    have heven : Even S.card := Nat.not_odd_iff_even.mp hodd
    have hgcd2 : Nat.gcd 2 S.card = 2 := by
      obtain ⟨k, hk⟩ := heven
      rw [hk, ← two_mul]
      simp
    have hg2 : 2 * (genus F K : ℤ) = (S.card : ℤ) - 2 := by omega
    have hg_real : 2 * (genus F K : ℝ) = (S.card : ℝ) - 2 := by exact_mod_cast hg2
    have hdiff :
        (((2 + ∑ x : F, (1 + quadraticChar F (f.eval x)).toNat : ℕ) : ℝ) -
          ((Fintype.card F : ℝ) + 1)) =
        (∑ x : F, quadraticChar F (f.eval x) : ℝ) + 1 := by
      have hz : ((2 + ∑ x : F, (1 + quadraticChar F (f.eval x)).toNat : ℕ) : ℤ) -
          ((Fintype.card F : ℤ) + 1) = (∑ x : F, quadraticChar F (f.eval x)) + 1 := by
        rw [Nat.cast_add, hsum_nat]
        push_cast
        ring
      exact_mod_cast hz
    rw [hdiff, hg_real] at hhw
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
        exact_mod_cast (Fintype.card_pos (α := F))
      exact Real.one_le_sqrt.mpr h1
    have habs_tri :
        |(∑ x : F, quadraticChar F (f.eval x) : ℝ)| ≤
          |(∑ x : F, quadraticChar F (f.eval x) : ℝ) + 1| + 1 := by
      have h1 := abs_add_le ((∑ x : F, quadraticChar F (f.eval x) : ℝ) + 1) (-1)
      simp only [add_neg_cancel_right, abs_neg, abs_one] at h1
      exact h1
    nlinarith

private lemma int_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

private lemma two_mul_sum_powerset_card_add_one {ι : Type*} (s : Finset ι) :
    2 * (∑ t ∈ s.powerset, (t.card + 1)) = (s.card + 2) * 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ι)) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' : a ∉ t₁ := fun h ↦ ha (Finset.mem_powerset.mp ht₁ h)
        have ht₂' : a ∉ t₂ := fun h ↦ ha (Finset.mem_powerset.mp ht₂ h)
        ext x
        rcases eq_or_ne x a with rfl | hxa
        · exact ⟨fun h ↦ False.elim (ht₁' h), fun h ↦ False.elim (ht₂' h)⟩
        · have hmem := Finset.ext_iff.mp heq x
          simpa [Finset.mem_insert, hxa] using hmem
      rw [Finset.sum_image hinj]
      have hcard_ins : ∀ t ∈ s.powerset, ((insert a t).card + 1) = (t.card + 1) + 1 := by
        intro t ht
        have hat : a ∉ t := fun h ↦ ha (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem hat]
      have hsum_ins :
          (∑ x ∈ s.powerset, ((insert a x).card + 1)) =
            (∑ x ∈ s.powerset, (x.card + 1)) + 2 ^ s.card := by
        rw [Finset.sum_congr rfl hcard_ins, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_powerset, smul_eq_mul, mul_one]
      rw [hsum_ins, Finset.card_insert_of_notMem ha, pow_succ]
      linarith
    · rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rcases Finset.mem_image.mp ht₂ with ⟨t', _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a t'))

private lemma exists_forall_isSquare_sub_of_injective [Fintype F]
    (hchar : ringChar F ≠ 2) {n m : ℕ} (hm : m < n)
    (hq : 4 ^ n * n ^ 2 ≤ Fintype.card F)
    {α : Fin m → F} (hα : Function.Injective α) :
    ∃ x : F, ∀ j : Fin m, x ≠ α j ∧ IsSquare (x - α j) := by
  classical
  let W : F → ℤ := fun x ↦ ∏ j : Fin m, (1 + quadraticChar F (x - α j))
  have hW_expand : ∀ x : F, W x =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        quadraticChar F ((∏ j ∈ S, (X - C (α j))).eval x) := by
    intro x
    dsimp only [W]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [eval_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  set P := (Finset.univ : Finset (Fin m)).powerset
  have hemp : (∅ : Finset (Fin m)) ∈ P := Finset.empty_mem_powerset _
  have hrange_bound :
      (∑ x ∈ Finset.univ.image α, W x) ≤ (m : ℤ) * (2 ^ m : ℤ) := by
    have hle_each : ∀ x ∈ Finset.univ.image α, W x ≤ (2 ^ m : ℤ) := by
      intro x _
      dsimp only [W]
      calc ∏ j : Fin m, (1 + quadraticChar F (x - α j))
          ≤ ∏ _j : Fin m, (2 : ℤ) :=
            int_prod_le_prod_of_nonneg Finset.univ _ _
              (fun j _ ↦ by
                rcases quadraticChar_isQuadratic F (x - α j) with h | h | h <;> simp [h])
              (fun j _ ↦ by
                rcases quadraticChar_isQuadratic F (x - α j) with h | h | h <;> simp [h])
        _ = (2 ^ m : ℤ) := by simp
    calc (∑ x ∈ Finset.univ.image α, W x)
        ≤ ∑ _x ∈ Finset.univ.image α, (2 ^ m : ℤ) := Finset.sum_le_sum hle_each
      _ = ((Finset.univ.image α).card : ℤ) * (2 ^ m : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℤ) * (2 ^ m : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.image α).card ≤ m :=
            (Finset.card_image_le).trans (by simp [Fintype.card_fin])
          exact_mod_cast hcard
  have hstrict : (m : ℤ) * (2 ^ m : ℤ) < ∑ x : F, W x := by
    suffices hreal : ((m : ℝ) * (2 : ℝ) ^ m) < (∑ x : F, W x : ℤ) by
      exact_mod_cast hreal
    have hsum_swap : (∑ x : F, W x) =
        (Fintype.card F : ℤ) +
          ∑ S ∈ P.erase ∅, ∑ x : F, quadraticChar F (∏ j ∈ S, (x - α j)) := by
      simp_rw [hW_expand]
      rw [Finset.sum_comm, ← Finset.add_sum_erase P _ hemp]
      congr 1
      · simp [Finset.card_univ]
      · refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        simp [eval_prod]
    have herr_each : ∀ S ∈ P.erase ∅,
        -((S.card : ℝ) - 1) * Real.sqrt (Fintype.card F : ℝ) ≤
          (∑ x : F, quadraticChar F (∏ j ∈ S, (x - α j)) : ℤ) := by
      intro S hS
      have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
      have hb := abs_sum_quadraticChar_prod_sub_le hchar hα hSne
      have hneg := neg_le_of_abs_le hb
      push_cast at hneg ⊢
      linarith
    have herr_sum :
        -(∑ S ∈ P.erase ∅, ((S.card : ℝ) - 1)) * Real.sqrt (Fintype.card F : ℝ) ≤
          ((∑ S ∈ P.erase ∅, ∑ x : F, quadraticChar F (∏ j ∈ S, (x - α j)) : ℤ) : ℝ) := by
      have h1 := Finset.sum_le_sum herr_each
      push_cast at h1 ⊢
      rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h1
      linarith
    have hcoef_le : (∑ S ∈ P.erase ∅, ((S.card : ℝ) - 1)) ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
      have htot := two_mul_sum_powerset_card_add_one (Finset.univ : Finset (Fin m))
      simp only [Finset.card_univ, Fintype.card_fin] at htot
      have hsplit1 : (∑ S ∈ P, (S.card + 1)) = (∑ S ∈ P, S.card) + P.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      have hsplit2 := Finset.add_sum_erase P (fun S ↦ S.card) hemp
      simp only [Finset.card_empty, zero_add] at hsplit2
      have hP_card : P.card = 2 ^ m := by simp [P, Fintype.card_fin]
      set B2 := 2 ^ m
      have hdist : (m + 2) * B2 = m * B2 + 2 * B2 := by ring
      have htot' : 2 * (∑ S ∈ P, (S.card + 1)) = (m + 2) * B2 := htot
      have hsum_cards : 2 * ∑ S ∈ P.erase ∅, S.card = m * B2 := by
        omega
      have hsum_sub :
          (∑ S ∈ P.erase ∅, ((S.card : ℝ) - 1)) =
            (∑ S ∈ P.erase ∅, (S.card : ℝ)) - ((2 : ℝ) ^ m - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hemp, hP_card,
          nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
      have hsc_real : (∑ S ∈ P.erase ∅, (S.card : ℝ)) = ((m : ℝ) * (2 : ℝ) ^ m) / 2 := by
        have hz : 2 * (∑ S ∈ P.erase ∅, (S.card : ℝ)) = (m : ℝ) * (2 : ℝ) ^ m := by
          exact_mod_cast hsum_cards
        linarith
      have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (n - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : m ≤ n - 1)
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm.le
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ m)
      rw [hsum_sub, hsc_real]
      have hhalf : ((m : ℝ) * (2 : ℝ) ^ m) / 2 ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
        nlinarith
      linarith
    have hsqrt_ge : (2 : ℝ) ^ n * (n : ℝ) ≤ Real.sqrt (Fintype.card F : ℝ) := by
      have hq_real : ((2 : ℝ) ^ n * (n : ℝ)) ^ 2 ≤ (Fintype.card F : ℝ) := by
        have h4n : ((2 ^ n * n) ^ 2 : ℕ) = 4 ^ n * n ^ 2 := by
          calc (2 ^ n * n) ^ 2 = (2 ^ 2) ^ n * n ^ 2 := by
                rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
            _ = 4 ^ n * n ^ 2 := by norm_num
        have hnat : (2 ^ n * n) ^ 2 ≤ Fintype.card F := h4n ▸ hq
        exact_mod_cast hnat
      exact Real.le_sqrt_of_sq_le hq_real
    have h2n_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hB_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (n - 1))
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hm_lt_n : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm
    have hpow_m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : m ≤ n - 1)
    have hq_eq_sq : (Fintype.card F : ℝ) =
        Real.sqrt (Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card F : ℝ) := by nlinarith
    rw [hsum_swap, Int.cast_add, Int.cast_natCast, hq_eq_sq]
    have hmul_coef :
        (∑ S ∈ P.erase ∅, ((S.card : ℝ) - 1)) * Real.sqrt (Fintype.card F : ℝ) ≤
          (n : ℝ) * (2 : ℝ) ^ (n - 1) * Real.sqrt (Fintype.card F : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef_le hsqrt_pos.le
    have hsq_ge2 : 2 * (n : ℝ) * (2 : ℝ) ^ (n - 1) ≤ Real.sqrt (Fintype.card F : ℝ) := by
      rw [h2n_eq] at hsqrt_ge
      linarith
    have hdiff_ge :
        (n : ℝ) * (2 : ℝ) ^ (n - 1) ≤
          Real.sqrt (Fintype.card F : ℝ) - (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
      linarith
    have hprod_ge :
        (2 * (n : ℝ) * (2 : ℝ) ^ (n - 1)) * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) ≤
          Real.sqrt (Fintype.card F : ℝ) *
            (Real.sqrt (Fintype.card F : ℝ) - (n : ℝ) * (2 : ℝ) ^ (n - 1)) :=
      mul_le_mul hsq_ge2 hdiff_ge (by positivity) (by positivity)
    have hsmall :
        (m : ℝ) * (2 : ℝ) ^ m <
          (2 * (n : ℝ) * (2 : ℝ) ^ (n - 1)) * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) := by
      have h1 : (m : ℝ) * (2 : ℝ) ^ m < (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
        have : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        nlinarith
      have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) * (2 : ℝ) ^ (n - 1) := by nlinarith
      nlinarith
    linarith
  have hex_x : ∃ x ∈ Finset.univ \ Finset.univ.image α, 0 < W x := by
    by_contra! hall_le
    have hsplit_univ : (∑ x : F, W x) =
        (∑ x ∈ Finset.univ.image α, W x) + ∑ x ∈ Finset.univ \ Finset.univ.image α, W x := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image α)), add_comm]
    have hrest : (∑ x ∈ Finset.univ \ Finset.univ.image α, W x) ≤ 0 :=
      Finset.sum_nonpos hall_le
    linarith
  obtain ⟨x, hx_not_mem, hx_pos⟩ := hex_x
  refine ⟨x, fun j ↦ ?_⟩
  have hne : x ≠ α j := by
    intro heq
    apply (Finset.mem_sdiff.mp hx_not_mem).2
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩
  refine ⟨hne, ?_⟩
  have hfac_pos : 0 < 1 + quadraticChar F (x - α j) := by
    by_contra! hle
    have hfac0 : 1 + quadraticChar F (x - α j) = 0 := by
      rcases quadraticChar_isQuadratic F (x - α j) with h | h | h
      · simp [h] at hle
      · simp [h] at hle
      · simp [h]
    have hW0 : W x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hfac0
    omega
  have hchi1 : quadraticChar F (x - α j) = 1 := by
    rcases quadraticChar_isQuadratic F (x - α j) with h | h | h
    · have hsub0 : x - α j = 0 := quadraticChar_eq_zero_iff.mp h
      exact False.elim (hne (sub_eq_zero.mp hsub0))
    · exact h
    · omega
  exact (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hne)).mp hchi1

/-- **Pairwise-square evaluation points (Jin–Xing 2016, Theorem 3.2(2))**: Over any finite field
`F` of odd characteristic (`ringChar F ≠ 2`) with `4 ^ n * n ^ 2 ≤ Fintype.card F`, for every
`m ≤ n` there exists an injective tuple `α : Fin m → F` such that `IsSquare (α i - α j)` holds
for all `j < i`. -/
theorem exists_injective_pairwise_isSquare_sub [Fintype F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hq : 4 ^ n * n ^ 2 ≤ Fintype.card F) :
    ∀ m ≤ n, ∃ α : Fin m → F,
      Function.Injective α ∧ ∀ i j : Fin m, j < i → IsSquare (α i - α j) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro hm1
    obtain ⟨α, hα_inj, hα_sq⟩ := ih (by omega)
    obtain ⟨x, hx⟩ := exists_forall_isSquare_sub_of_injective hchar (by omega) hq hα_inj
    refine ⟨Fin.snoc α x, ?_, ?_⟩
    · intro i j heq
      revert heq
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j₀ heq' ↦ ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq'
        exact False.elim ((hx j₀).1 heq')
      · refine Fin.lastCases (fun heq' ↦ ?_) (fun j₀ heq' ↦ ?_) j
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq'
          exact False.elim ((hx i₀).1 heq'.symm)
        · simp only [Fin.snoc_castSucc] at heq'
          exact congrArg Fin.castSucc (hα_inj heq')
    · intro i j hlt
      revert hlt
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · refine Fin.lastCases (fun hlt' ↦ False.elim (lt_irrefl _ hlt')) (fun j₀ _ ↦ ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hx j₀).2
      · refine Fin.lastCases (fun hlt' ↦ ?_) (fun j₀ hlt' ↦ ?_) j
        · exact False.elim (lt_asymm (Fin.castSucc_lt_last i₀) hlt')
        · simp only [Fin.snoc_castSucc]
          exact hα_sq i₀ j₀ hlt'

end QuadraticCharacterBound

end Papers.arxiv_2506_03688
