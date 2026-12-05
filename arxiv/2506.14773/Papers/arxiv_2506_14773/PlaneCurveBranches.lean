module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Colangelo, "Configurations in the
   Euclidean plane associated to a system of equations", arXiv:2506.14773,
   https://arxiv.org/abs/2506.14773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Series

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Plane Algebraic Curve Branches, Bézout Divisibility, and Segre Multilinear Zeros

This file develops the complex plane algebraic curve, valuation-theoretic branch (place),
formal Laurent series expansion, bivariate Bézout divisibility, and Segre $(\mathbb{P}^1)^4$
multilinear intersection infrastructure used in the study of planar distance-sum configurations.

## Main declarations

* `dvd_of_infinite_eval_eq_zero`: an irreducible polynomial in
  `MvPolynomial (Fin 2) ℂ` sharing infinitely many common zeros in `ℂ²` with another bivariate
  polynomial divides it.
* `exists_irreducible_infinite_subset_of_eval_eq_zero`: if a nonzero bivariate
  polynomial vanishes on an infinite subset of `ℂ²`, some irreducible factor vanishes on an
  infinite subset thereof.
* `PlaneCurveCoordRing`, `PlaneCurveFunctionField`,
  `planeCurveEval`: the coordinate ring, function field, and canonical
  polynomial evaluation map of an irreducible complex plane curve.
* `curveCoordY0`, `curveCoordY1`: the canonical coordinate
  functions in `PlaneCurveFunctionField f`, generating the function field over `ℂ` with at least
  one coordinate transcendental (`transcendental_curveCoordY0_or_Y1`).
* `isFunctionField_planeCurve`,
  `degree_place_planeCurve_eq_one`: `PlaneCurveFunctionField f` is an algebraic
  function field over `ℂ` whose places all have residue degree one.
* `branchLaurentAlgHom`: the injective `ℂ`-algebra expansion of elements of
  `PlaneCurveFunctionField f` into `LaurentSeries ℂ` at a place with chosen uniformizer, preserving
  valuations, orders, and integral power series.
* `finite_poles_planeCurve`,
  `mem_range_algebraMap_iff_forall_ord_nonneg`: finiteness of poles of rational
  functions on an irreducible complex plane curve and characterization of constants as functions
  without poles (Seidenberg's theorem).
* `IsPlaceCenteredAtAffine`, `IsAffinePlace`,
  `IsPlaceAtInfinity`: affine places and places at infinity of a plane curve,
  together with uniqueness of affine centers, existence of branches over every affine curve point
  (`exists_place_isPlaceCenteredAtAffine`), and homogeneous asymptotic directions
  at infinity (`IsPlaceAtInfinity.exists_homogeneous_dir`).
* `evalSegreMultilinear`,
  `exists_common_zero_segreMultilinear`: nonemptiness of the common zero locus on
  $(\mathbb{P}^1(\mathbb{C}))^4$ of any four multilinear forms of multidegree $(1, 1, 1, 1)$.

## Source correspondence

* Section 2 (plane curve branches, formal Laurent series representations, affine and infinite
  branch centers, and Seidenberg's theorem on poles of rational functions):
  `PlaneCurveFunctionField`, `branchLaurentAlgHom`, `IsPlaceCenteredAtAffine`, `IsAffinePlace`,
  `IsPlaceAtInfinity`, `exists_place_isPlaceCenteredAtAffine`,
  `IsPlaceAtInfinity.exists_homogeneous_dir`, `finite_poles_planeCurve`,
  `mem_range_algebraMap_iff_forall_ord_nonneg`.
* Section 5 (irreducible curve component extraction, polynomial vanishing on infinitely many curve
  points, and nonemptiness of multilinear projective intersections):
  `dvd_of_infinite_eval_eq_zero`, `exists_irreducible_infinite_subset_of_eval_eq_zero`,
  `planeCurveEval_eq_zero_of_infinite_zeros`, `exists_common_zero_segreMultilinear`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped IntermediateField LaurentSeries Polynomial Polynomial.Bivariate WithZero

namespace Papers.arxiv_2506_14773

/-! ### 1. Bivariate Bézout divisibility and irreducible component extraction over `ℂ` -/

section BezoutBivariate

/-- Evaluating `q ∈ ℂ[X][Y]` by specializing the first variable to `x` and the second to `y` agrees
with multivariate evaluation of `Polynomial.Bivariate.equivMvPolynomial ℂ q` at `![x, y]`. -/
private theorem eval_map_evalRingHom_eq_eval_equivMvPolynomial (q : ℂ[X][Y]) (x y : ℂ) :
    (q.map (Polynomial.evalRingHom x)).eval y =
      MvPolynomial.eval ![x, y] (Polynomial.Bivariate.equivMvPolynomial ℂ q) := by
  have h := AlgHom.congr_fun
    (Polynomial.Bivariate.aevalAeval_comp_equivMvPolynomial_symm (R := ℂ) x y)
    (Polynomial.Bivariate.equivMvPolynomial ℂ q)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    MvPolynomial.aeval_eq_eval] at h
  rw [← h, Polynomial.aevalAeval_eq_eval₂, Polynomial.eval_map]
  congr 1

/-- If a bivariate polynomial `q ∈ ℂ[X][Y]` vanishes along infinitely many second coordinates over
a fixed first coordinate `x₀`, then `C (X - C x₀)` divides `q`. -/
private theorem C_X_sub_C_dvd_of_infinite_fiber {q : ℂ[X][Y]} {x₀ : ℂ}
    (hinf : {z : ℂ | (q.map (Polynomial.evalRingHom x₀)).eval z = 0}.Infinite) :
    Polynomial.C (Polynomial.X - Polynomial.C x₀) ∣ q := by
  have hmap0 : q.map (Polynomial.evalRingHom x₀) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ hinf
  have hcoeff : ∀ k : ℕ, Polynomial.X - Polynomial.C x₀ ∣ q.coeff k := fun k ↦ by
    rw [Polynomial.dvd_iff_isRoot]
    have hk := congrArg (fun r : ℂ[X] ↦ r.coeff k) hmap0
    simpa [Polynomial.coeff_map] using hk
  choose r hr using hcoeff
  refine ⟨∑ k ∈ q.support, Polynomial.C (r k) * Polynomial.X ^ k, ?_⟩
  conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, ← Polynomial.C_mul, ← hr k]

/-- An irreducible polynomial in `ℂ[X][Y]` of positive `Y`-degree is primitive over `ℂ[X]`. -/
private theorem isPrimitive_of_irreducible_of_natDegree_pos {F : ℂ[X][Y]}
    (hF : Irreducible F) (hdeg : 0 < F.natDegree) : F.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro d hd
  obtain ⟨Q, hQ⟩ := hd
  rcases hF.isUnit_or_isUnit hQ with hu | hu
  · exact Polynomial.isUnit_C.mp hu
  · exfalso
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp only [map_zero, zero_mul] at hQ
      exact hF.ne_zero hQ
    have hQd : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hFd : F.natDegree = 0 := by
      rw [hQ, Polynomial.natDegree_C_mul hd0, hQd]
    omega

/-- An irreducible complex bivariate polynomial sharing infinitely many common zeros in `ℂ²` with
another complex bivariate polynomial divides it. -/
theorem dvd_of_infinite_eval_eq_zero {f g : MvPolynomial (Fin 2) ℂ} (hf : Irreducible f)
    (hinf : {y : Fin 2 → ℂ | MvPolynomial.eval y f = 0 ∧ MvPolynomial.eval y g = 0}.Infinite) :
    f ∣ g := by
  by_contra hndvd
  set e := Polynomial.Bivariate.equivMvPolynomial ℂ
  set F : ℂ[X][Y] := e.symm f
  set G : ℂ[X][Y] := e.symm g
  have hF : Irreducible F := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hf
  have hFG : ¬ F ∣ G := fun ⟨Q, hQ⟩ ↦ hndvd ⟨e Q, by
    simpa [F, G] using congrArg e hQ⟩
  set Z := {y : Fin 2 → ℂ | MvPolynomial.eval y f = 0 ∧ MvPolynomial.eval y g = 0}
  have hy_eq : ∀ y : Fin 2 → ℂ, ![y 0, y 1] = y := fun y ↦ by
    ext i; fin_cases i <;> rfl
  rcases Nat.eq_zero_or_pos F.natDegree with hdeg0 | hdegpos
  · set f₀ : ℂ[X] := F.coeff 0
    have hFC : F = Polynomial.C f₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hf₀_ne : f₀ ≠ 0 := by
      rintro h0
      exact hF.ne_zero (by simp [hFC, h0])
    have hf₀_irr : Irreducible f₀ := by
      refine ⟨fun hu ↦ hF.not_isUnit (hFC ▸ hu.map Polynomial.C), fun a b hab ↦ ?_⟩
      exact (hF.isUnit_or_isUnit (by rw [hFC, hab, map_mul])).imp
        Polynomial.isUnit_C.mp Polynomial.isUnit_C.mp
    have hZ_union : Z ⊆ ⋃ x ∈ f₀.roots.toFinset, (fun z : ℂ ↦ ![x, z]) ''
        {z : ℂ | (G.map (Polynomial.evalRingHom x)).eval z = 0} := by
      intro y hy
      have hyF := eval_map_evalRingHom_eq_eval_equivMvPolynomial F (y 0) (y 1)
      rw [e.apply_symm_apply, hy_eq, hy.1] at hyF
      have hy0_mem : y 0 ∈ f₀.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf₀_ne, Polynomial.IsRoot]
        simpa [hFC] using hyF
      refine Set.mem_biUnion hy0_mem ⟨y 1, ?_, hy_eq y⟩
      have hyG := eval_map_evalRingHom_eq_eval_equivMvPolynomial G (y 0) (y 1)
      rw [e.apply_symm_apply, hy_eq, hy.2] at hyG
      exact hyG
    have hex : ∃ x ∈ f₀.roots.toFinset,
        ((fun z : ℂ ↦ ![x, z]) ''
          {z : ℂ | (G.map (Polynomial.evalRingHom x)).eval z = 0}).Infinite := by
      by_contra! hall
      exact hinf ((f₀.roots.toFinset.finite_toSet.biUnion fun x hx ↦ hall x hx).subset hZ_union)
    obtain ⟨x₀, hx₀, himg_inf⟩ := hex
    have hdvdG : Polynomial.C (Polynomial.X - Polynomial.C x₀) ∣ G :=
      C_X_sub_C_dvd_of_infinite_fiber (himg_inf.of_image _)
    have hx₀_root : Polynomial.IsRoot f₀ x₀ :=
      (Polynomial.mem_roots hf₀_ne).mp (Multiset.mem_toFinset.mp hx₀)
    obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hx₀_root
    have hq₀_unit : IsUnit q₀ := by
      rcases hf₀_irr.isUnit_or_isUnit hq₀ with hu | hu
      · exact absurd (Polynomial.degree_eq_zero_of_isUnit hu) (by simp)
      · exact hu
    have hf₀_dvd : f₀ ∣ Polynomial.X - Polynomial.C x₀ := by
      obtain ⟨u, rfl⟩ := hq₀_unit
      exact ⟨↑u⁻¹, by simp [hq₀, mul_assoc]⟩
    refine hFG (hFC ▸ (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun k ↦
      hf₀_dvd.trans ((Polynomial.C_dvd_iff_dvd_coeff _ _).mp hdvdG k))
  · have hprim : F.IsPrimitive := isPrimitive_of_irreducible_of_natDegree_pos hF hdegpos
    set φ := algebraMap ℂ[X] (RatFunc ℂ)
    have hinj : Function.Injective φ := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    have hFK_irr : Irreducible (F.map φ) :=
      (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℂ)).mp hF
    have hFK_ndvd : ¬ F.map φ ∣ G.map φ :=
      mt (hprim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℂ)).mpr hFG
    have hcop : IsCoprime (F.map φ) (G.map φ) := hFK_irr.coprime_iff_not_dvd.mpr hFK_ndvd
    obtain ⟨aK, bK, habK⟩ := hcop
    obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) aK
    obtain ⟨d, hd0, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) bK
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hc hd
    have hc_ne : (c : ℂ[X]) ≠ 0 := nonZeroDivisors.ne_zero hc0
    have hd_ne : (d : ℂ[X]) ≠ 0 := nonZeroDivisors.ne_zero hd0
    set A : ℂ[X][Y] :=
      Polynomial.C (d : ℂ[X]) * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) aK
    set B : ℂ[X][Y] :=
      Polynomial.C (c : ℂ[X]) * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) bK
    set cd : ℂ[X] := (c : ℂ[X]) * (d : ℂ[X])
    have hcd_ne : cd ≠ 0 := mul_ne_zero hc_ne hd_ne
    have hBez : A * F + B * G = Polynomial.C cd := by
      apply Polynomial.map_injective φ hinj
      have hA : A.map φ = Polynomial.C (φ d) * (Polynomial.C (φ c) * aK) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        exact congrArg (Polynomial.C (φ d) * ·) hc
      have hB : B.map φ = Polynomial.C (φ c) * (Polynomial.C (φ d) * bK) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        exact congrArg (Polynomial.C (φ c) * ·) hd
      rw [Polynomial.map_add, Polynomial.map_mul φ (p := A), Polynomial.map_mul φ (p := B),
        Polynomial.map_C, hA, hB]
      calc (Polynomial.C (φ d) * (Polynomial.C (φ c) * aK)) * F.map φ +
            (Polynomial.C (φ c) * (Polynomial.C (φ d) * bK)) * G.map φ
          = (Polynomial.C (φ c) * Polynomial.C (φ d)) * (aK * F.map φ + bK * G.map φ) := by ring
        _ = Polynomial.C (φ cd) := by rw [habK, mul_one, ← Polynomial.C_mul, ← map_mul]
    have hZ_union : Z ⊆ ⋃ x ∈ cd.roots.toFinset, (fun z : ℂ ↦ ![x, z]) ''
        {z : ℂ | (F.map (Polynomial.evalRingHom x)).eval z = 0} := by
      intro y hy
      have hyF := eval_map_evalRingHom_eq_eval_equivMvPolynomial F (y 0) (y 1)
      have hyG := eval_map_evalRingHom_eq_eval_equivMvPolynomial G (y 0) (y 1)
      rw [e.apply_symm_apply, hy_eq, hy.1] at hyF
      rw [e.apply_symm_apply, hy_eq, hy.2] at hyG
      have hcd_zero : cd.eval (y 0) = 0 := by
        have h1 := congrArg (fun Q : ℂ[X][Y] ↦
          (Q.map (Polynomial.evalRingHom (y 0))).eval (y 1)) hBez
        simpa [Polynomial.map_add, Polynomial.map_mul, hyF, hyG] using h1.symm
      have hy0_mem : y 0 ∈ cd.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hcd_ne]
        exact hcd_zero
      exact Set.mem_biUnion hy0_mem ⟨y 1, hyF, hy_eq y⟩
    have hex : ∃ x ∈ cd.roots.toFinset,
        ((fun z : ℂ ↦ ![x, z]) ''
          {z : ℂ | (F.map (Polynomial.evalRingHom x)).eval z = 0}).Infinite := by
      by_contra! hall
      exact hinf ((cd.roots.toFinset.finite_toSet.biUnion fun x hx ↦ hall x hx).subset hZ_union)
    obtain ⟨x₀, -, himg_inf⟩ := hex
    have hdvdF : Polynomial.C (Polynomial.X - Polynomial.C x₀) ∣ F :=
      C_X_sub_C_dvd_of_infinite_fiber (himg_inf.of_image _)
    have hunit : IsUnit (Polynomial.X - Polynomial.C x₀) :=
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ hdvdF
    exact absurd (Polynomial.degree_eq_zero_of_isUnit hunit) (by simp)

/-- If a nonzero complex bivariate polynomial `h` vanishes on an infinite set `S ⊆ ℂ²`, then `h`
has an irreducible factor vanishing on an infinite subset of `S`. -/
theorem exists_irreducible_infinite_subset_of_eval_eq_zero {S : Set (Fin 2 → ℂ)}
    {h : MvPolynomial (Fin 2) ℂ} (hh : h ≠ 0) (hS : S.Infinite)
    (hzero : ∀ y ∈ S, MvPolynomial.eval y h = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Irreducible f ∧ {y ∈ S | MvPolynomial.eval y f = 0}.Infinite := by
  classical
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hh
  set F := (UniqueFactorizationMonoid.factors h).toFinset
  have hS_sub : S ⊆ ⋃ f ∈ F, {y ∈ S | MvPolynomial.eval y f = 0} := by
    intro y hy
    have hy0 : MvPolynomial.eval y ((UniqueFactorizationMonoid.factors h).prod * ↑u) = 0 := by
      rw [hu]
      exact hzero y hy
    rw [map_mul, mul_eq_zero] at hy0
    have hu_ne : MvPolynomial.eval y (u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval y)).ne_zero
    have hprod0 : MvPolynomial.eval y (UniqueFactorizationMonoid.factors h).prod = 0 :=
      hy0.resolve_right hu_ne
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
    obtain ⟨f, hf, hfy⟩ := hprod0
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hf) ⟨hy, hfy⟩
  by_contra! hall
  have hfin : (⋃ f ∈ F, {y ∈ S | MvPolynomial.eval y f = 0}).Finite :=
    F.finite_toSet.biUnion fun f hf ↦ hall f
      (UniqueFactorizationMonoid.irreducible_of_factor f (Multiset.mem_toFinset.mp hf))
  exact hS (hfin.subset hS_sub)

end BezoutBivariate

/-! ### 2. Plane curve function field, places, Laurent expansions, and Seidenberg's theorem -/

section PlaneCurveFunctionField

/-- The coordinate ring `ℂ[Y₀, Y₁] / (f)` of the complex plane curve defined by `f = 0`. -/
abbrev PlaneCurveCoordRing (f : MvPolynomial (Fin 2) ℂ) : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ Ideal.span ({f} : Set (MvPolynomial (Fin 2) ℂ))

/-- When `f` is irreducible in `ℂ[Y₀, Y₁]`, the coordinate ring `PlaneCurveCoordRing f` is an
integral domain. -/
scoped instance instIsDomainPlaneCurveCoordRing (f : MvPolynomial (Fin 2) ℂ)
    [Fact (Irreducible f)] :
    IsDomain (PlaneCurveCoordRing f) := by
  rw [Ideal.Quotient.isDomain_iff_prime]
  exact (Ideal.span_singleton_prime (Fact.out : Irreducible f).ne_zero).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp Fact.out)

/-- The rational function field `Frac(ℂ[Y₀, Y₁] / (f))` of the complex plane curve `f = 0`. -/
abbrev PlaneCurveFunctionField (f : MvPolynomial (Fin 2) ℂ) : Type :=
  FractionRing (PlaneCurveCoordRing f)

/-- Canonical `ℂ`-algebra homomorphism evaluating bivariate polynomials in the function field of
the plane curve `f = 0`. -/
noncomputable def planeCurveEval (f : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] PlaneCurveFunctionField f :=
  (IsScalarTower.toAlgHom ℂ (PlaneCurveCoordRing f) (PlaneCurveFunctionField f)).comp
    (Ideal.Quotient.mkₐ ℂ (Ideal.span ({f} : Set (MvPolynomial (Fin 2) ℂ))))

theorem planeCurveEval_def (f : MvPolynomial (Fin 2) ℂ) :
    planeCurveEval f =
      (IsScalarTower.toAlgHom ℂ (PlaneCurveCoordRing f) (PlaneCurveFunctionField f)).comp
        (Ideal.Quotient.mkₐ ℂ (Ideal.span ({f} : Set (MvPolynomial (Fin 2) ℂ)))) :=
  rfl

/-- Evaluating a constant polynomial in `PlaneCurveFunctionField f` yields the corresponding
scalar from `ℂ`. -/
@[grind =]
theorem planeCurveEval_C (f : MvPolynomial (Fin 2) ℂ) (c : ℂ) :
    planeCurveEval f (MvPolynomial.C c) = algebraMap ℂ (PlaneCurveFunctionField f) c :=
  (planeCurveEval f).commutes c

@[simp, grind =]
theorem planeCurveEval_self (f : MvPolynomial (Fin 2) ℂ) :
    planeCurveEval f f = 0 := by
  rw [planeCurveEval_def, AlgHom.comp_apply]
  have h0 : Ideal.Quotient.mkₐ ℂ (Ideal.span ({f} : Set (MvPolynomial (Fin 2) ℂ))) f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [h0, map_zero]

/-- For an irreducible polynomial `f`, `planeCurveEval f p = 0` holds if and only if `f ∣ p`. -/
theorem planeCurveEval_eq_zero_iff_dvd {f : MvPolynomial (Fin 2) ℂ} (hf : Irreducible f)
    {p : MvPolynomial (Fin 2) ℂ} :
    planeCurveEval f p = 0 ↔ f ∣ p := by
  have : Fact (Irreducible f) := ⟨hf⟩
  rw [planeCurveEval_def, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    (map_eq_zero_iff _ (IsFractionRing.injective (PlaneCurveCoordRing f)
      (PlaneCurveFunctionField f))),
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- If `p` vanishes together with an irreducible `f` on infinitely many points of `ℂ²`, then `p`
vanishes in `PlaneCurveFunctionField f`. -/
theorem planeCurveEval_eq_zero_of_infinite_zeros (f : MvPolynomial (Fin 2) ℂ)
    [Fact (Irreducible f)] {p : MvPolynomial (Fin 2) ℂ}
    (hinf : {y : Fin 2 → ℂ | MvPolynomial.eval y f = 0 ∧ MvPolynomial.eval y p = 0}.Infinite) :
    planeCurveEval f p = 0 :=
  (planeCurveEval_eq_zero_iff_dvd Fact.out).mpr (dvd_of_infinite_eval_eq_zero Fact.out hinf)

/-- Every element of `PlaneCurveFunctionField f` is a ratio of two polynomial evaluations with
nonvanishing denominator. -/
theorem exists_div_planeCurveEval (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (L : PlaneCurveFunctionField f) :
    ∃ p q : MvPolynomial (Fin 2) ℂ, planeCurveEval f q ≠ 0 ∧
      L = planeCurveEval f p / planeCurveEval f q := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := PlaneCurveCoordRing f) L
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hb0 : (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) q : PlaneCurveCoordRing f) ≠ 0 :=
    nonZeroDivisors.ne_zero hb
  refine ⟨p, q, ?_, rfl⟩
  rw [planeCurveEval_def, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0

/-- First canonical coordinate function `y₀` in the function field of the plane curve `f = 0`. -/
noncomputable def curveCoordY0 (f : MvPolynomial (Fin 2) ℂ) : PlaneCurveFunctionField f :=
  planeCurveEval f (MvPolynomial.X 0)

theorem curveCoordY0_def (f : MvPolynomial (Fin 2) ℂ) :
    curveCoordY0 f = planeCurveEval f (MvPolynomial.X 0) :=
  rfl

@[simp, grind =]
theorem planeCurveEval_X_zero (f : MvPolynomial (Fin 2) ℂ) :
    planeCurveEval f (MvPolynomial.X 0) = curveCoordY0 f :=
  rfl

/-- Second canonical coordinate function `y₁` in the function field of the plane curve `f = 0`. -/
noncomputable def curveCoordY1 (f : MvPolynomial (Fin 2) ℂ) : PlaneCurveFunctionField f :=
  planeCurveEval f (MvPolynomial.X 1)

theorem curveCoordY1_def (f : MvPolynomial (Fin 2) ℂ) :
    curveCoordY1 f = planeCurveEval f (MvPolynomial.X 1) :=
  rfl

@[simp, grind =]
theorem planeCurveEval_X_one (f : MvPolynomial (Fin 2) ℂ) :
    planeCurveEval f (MvPolynomial.X 1) = curveCoordY1 f :=
  rfl

@[simp, grind =]
theorem aeval_curveCoord_eq_planeCurveEval (f : MvPolynomial (Fin 2) ℂ)
    (p : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![curveCoordY0 f, curveCoordY1 f] p = planeCurveEval f p := by
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
  fin_cases i <;> simp

/-- The coordinate functions `curveCoordY0 f` and `curveCoordY1 f` generate the function field
`PlaneCurveFunctionField f` over `ℂ`. -/
theorem adjoin_curveCoord_eq_top (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)] :
    ℂ⟮curveCoordY0 f, curveCoordY1 f⟯ = ⊤ := by
  have hmem : ∀ p : MvPolynomial (Fin 2) ℂ,
      planeCurveEval f p ∈ ℂ⟮curveCoordY0 f, curveCoordY1 f⟯ := by
    intro p
    rw [← aeval_curveCoord_eq_planeCurveEval]
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact IntermediateField.algebraMap_mem _ c
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine mul_mem hp ?_
      fin_cases i
      · exact IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ rfl)
  rw [eq_top_iff]
  intro L _
  obtain ⟨p, q, -, rfl⟩ := exists_div_planeCurveEval f L
  exact div_mem (hmem p) (hmem q)

/-- Every element of a field extension of `ℂ` that is algebraic over `ℂ` lies in the image of
`algebraMap ℂ F`. -/
private theorem mem_range_algebraMap_of_isAlgebraic {F : Type*} [Field F] [Algebra ℂ F] {x : F}
    (hx : IsAlgebraic ℂ x) : x ∈ Set.range (algebraMap ℂ F) := by
  have hx' : x ∈ algebraicClosure ℂ F := mem_algebraicClosure_iff.mpr hx
  have hbot : algebraicClosure ℂ F = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ F)
  rw [hbot, IntermediateField.mem_bot] at hx'
  exact hx'

/-- For every irreducible polynomial `f ∈ ℂ[Y₀, Y₁]`, at least one of the two coordinate functions
`curveCoordY0 f` and `curveCoordY1 f` is transcendental over `ℂ`. -/
theorem transcendental_curveCoordY0_or_Y1 (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)] :
    Transcendental ℂ (curveCoordY0 f) ∨ Transcendental ℂ (curveCoordY1 f) := by
  by_contra h
  rw [Transcendental, Transcendental, not_or, not_not, not_not] at h
  obtain ⟨c₀, hc₀⟩ := mem_range_algebraMap_of_isAlgebraic h.1
  obtain ⟨c₁, hc₁⟩ := mem_range_algebraMap_of_isAlgebraic h.2
  have hdvd0 : f ∣ MvPolynomial.X 0 - MvPolynomial.C c₀ := by
    rw [← planeCurveEval_eq_zero_iff_dvd Fact.out, map_sub, ← curveCoordY0_def, planeCurveEval_C,
      ← hc₀, sub_self]
  have hdvd1 : f ∣ MvPolynomial.X 1 - MvPolynomial.C c₁ := by
    rw [← planeCurveEval_eq_zero_iff_dvd Fact.out, map_sub, ← curveCoordY1_def, planeCurveEval_C,
      ← hc₁, sub_self]
  set e := Polynomial.Bivariate.equivMvPolynomial ℂ
  set F : ℂ[X][Y] := e.symm f
  have hF0 : F ∣ Polynomial.C (Polynomial.X - Polynomial.C c₀) := by
    obtain ⟨q, hq⟩ := hdvd0
    refine ⟨e.symm q, ?_⟩
    have := congrArg e.symm hq
    simpa [e, F] using this
  have hF1 : F ∣ Polynomial.X - Polynomial.C (Polynomial.C c₁) := by
    obtain ⟨q, hq⟩ := hdvd1
    refine ⟨e.symm q, ?_⟩
    have := congrArg e.symm hq
    simpa [e, F] using this
  have hdeg0 : F.natDegree = 0 := by
    have hne : (Polynomial.C (Polynomial.X - Polynomial.C c₀) : ℂ[X][Y]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Polynomial.X_sub_C_ne_zero c₀)
    have hle := Polynomial.natDegree_le_of_dvd hF0 hne
    simpa using hle
  have hFC : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  obtain ⟨Q, hQ⟩ := hF1
  have hcoeff1 : F.coeff 0 * Q.coeff 1 = 1 := by
    have hk := congrArg (fun R : ℂ[X][Y] ↦ R.coeff 1) hQ
    rw [hFC, Polynomial.coeff_C_mul] at hk
    simpa using hk.symm
  have huF : IsUnit F := by
    rw [hFC]
    exact (IsUnit.of_mul_eq_one (Q.coeff 1) hcoeff1).map Polynomial.C
  exact (Fact.out : Irreducible f).not_isUnit ((MulEquiv.isUnit_map e.symm.toMulEquiv).mp huF)

/-- For every irreducible polynomial `f ∈ ℂ[Y₀, Y₁]`, `PlaneCurveFunctionField f` is an algebraic
function field of transcendence degree one over `ℂ`. -/
theorem isFunctionField_planeCurve (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)] :
    TauCeti.IsFunctionField ℂ (PlaneCurveFunctionField f) := by
  have hf0 : f ≠ 0 := (Fact.out : Irreducible f).ne_zero
  have hroot : MvPolynomial.aeval ![curveCoordY0 f, curveCoordY1 f] f = 0 := by
    rw [aeval_curveCoord_eq_planeCurveEval, planeCurveEval_self]
  rcases transcendental_curveCoordY0_or_Y1 f with hx | hy
  · exact TauCeti.isFunctionField_of_aeval_eq_zero hf0 hx (adjoin_curveCoord_eq_top f) hroot
  · set g := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f
    have hg0 : g ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).injective).mpr hf0
    have hgen' : ℂ⟮curveCoordY1 f, curveCoordY0 f⟯ = ⊤ := by
      rw [Set.pair_comm]
      exact adjoin_curveCoord_eq_top f
    have hroot' : MvPolynomial.aeval ![curveCoordY1 f, curveCoordY0 f] g = 0 := by
      rw [MvPolynomial.aeval_rename]
      have hswap : ![curveCoordY1 f, curveCoordY0 f] ∘ Equiv.swap (0 : Fin 2) 1 =
          ![curveCoordY0 f, curveCoordY1 f] := by
        ext i; fin_cases i <;> rfl
      rw [hswap, hroot]
    exact TauCeti.isFunctionField_of_aeval_eq_zero hg0 hy hgen' hroot'

/-- Over the algebraically closed constant field `ℂ`, every place of `PlaneCurveFunctionField f`
has residue degree `1`. -/
theorem degree_place_planeCurve_eq_one (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) :
    γ.degree = 1 :=
  γ.degree_eq_one_of_isAlgClosed_of_isFunctionField (isFunctionField_planeCurve f)

/-- Every place `γ` of `PlaneCurveFunctionField f` admits a uniformizer of additive order `1`. -/
theorem exists_ord_eq_one_planeCurve (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) :
    ∃ t : PlaneCurveFunctionField f, γ.ord t = 1 := by
  obtain ⟨t, ht⟩ := γ.exists_isUniformizer
  exact ⟨t, γ.isUniformizer_iff_ord_eq_one.mp ht⟩

/-- Formal Laurent series expansion `PlaneCurveFunctionField f →ₐ[ℂ] LaurentSeries ℂ` at a branch
(place) `γ` with chosen uniformizer `t` satisfying `γ.ord t = 1`. -/
noncomputable def branchLaurentAlgHom (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) :
    PlaneCurveFunctionField f →ₐ[ℂ] LaurentSeries ℂ :=
  (γ.completionEquivLaurentSeries (degree_place_planeCurve_eq_one f γ) ht).toAlgHom.comp
    γ.completionEmbedding

theorem branchLaurentAlgHom_def (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) :
    branchLaurentAlgHom f γ ht =
      (γ.completionEquivLaurentSeries (degree_place_planeCurve_eq_one f γ) ht).toAlgHom.comp
        γ.completionEmbedding :=
  rfl

/-- The formal Laurent series expansion at any place `γ` is injective. -/
theorem branchLaurentAlgHom_injective (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) :
    Function.Injective (branchLaurentAlgHom f γ ht) :=
  (branchLaurentAlgHom f γ ht).injective

@[simp, grind =]
theorem branchLaurentAlgHom_uniformizer (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) :
    branchLaurentAlgHom f γ ht t = ((PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) := by
  rw [branchLaurentAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    γ.completionEquivLaurentSeries_uniformizer]

@[simp]
theorem branchLaurentAlgHom_coe_integers (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) (x : γ.integers) :
    branchLaurentAlgHom f γ ht (x : PlaneCurveFunctionField f) =
      (γ.powerSeriesExpansion (degree_place_planeCurve_eq_one f γ) ht x : LaurentSeries ℂ) := by
  rw [branchLaurentAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← γ.completionIntegersEmbedding_apply x, γ.completionEquivLaurentSeries_apply_integer,
    γ.completionIntegersEquivPowerSeries_completionIntegersEmbedding]

@[simp]
theorem exists_powerSeries_eq_branchLaurentAlgHom_iff_mem_integers
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) (L : PlaneCurveFunctionField f) :
    (∃ φ : PowerSeries ℂ, (φ : LaurentSeries ℂ) = branchLaurentAlgHom f γ ht L) ↔
      L ∈ γ.integers := by
  rw [branchLaurentAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    γ.exists_powerSeries_eq_completionEquivLaurentSeries_iff_mem_integers,
    γ.completionPlace.mem_integers_iff, γ.completionPlace_valuation,
    γ.valuation_completionEmbedding, γ.mem_integers_iff]

@[simp, grind =]
theorem valuation_branchLaurentAlgHom (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) (L : PlaneCurveFunctionField f) :
    Valued.v (branchLaurentAlgHom f γ ht L) = γ.valuation L := by
  rw [branchLaurentAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    γ.valuation_completionEquivLaurentSeries, γ.completionPlace_valuation,
    γ.valuation_completionEmbedding]

@[simp, grind =]
theorem ord_branchLaurentAlgHom (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) (L : PlaneCurveFunctionField f) :
    Valuation.ord (Valued.v : Valuation (LaurentSeries ℂ) ℤᵐ⁰)
        (branchLaurentAlgHom f γ ht L) = γ.ord L := by
  rw [branchLaurentAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    γ.ord_completionEquivLaurentSeries, γ.ord_completionEmbedding]

@[simp, grind =]
theorem order_branchLaurentAlgHom (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {t : PlaneCurveFunctionField f}
    (ht : γ.ord t = 1) (L : PlaneCurveFunctionField f) :
    (branchLaurentAlgHom f γ ht L).order = γ.ord L := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · have hne : branchLaurentAlgHom f γ ht L ≠ 0 :=
      (map_ne_zero_iff _ (branchLaurentAlgHom_injective f γ ht)).mpr hL
    have hv := TauCeti.LaurentSeries.valuation_eq_exp_neg_order hne
    rw [valuation_branchLaurentAlgHom, γ.valuation_eq_exp_neg_ord hL, WithZero.exp_inj,
      neg_inj] at hv
    exact hv.symm

/-- Every rational function `L` on an irreducible complex plane curve has only finitely many poles
(Seidenberg's theorem, first part). -/
theorem finite_poles_planeCurve (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (L : PlaneCurveFunctionField f) :
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f) | γ.ord L < 0}.Finite :=
  TauCeti.Place.finite_setOf_ord_neg (isFunctionField_planeCurve f) L

/-- Every rational function `L` on an irreducible complex plane curve has only finitely many
zeros. -/
theorem finite_zeros_planeCurve (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (L : PlaneCurveFunctionField f) :
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f) | 0 < γ.ord L}.Finite :=
  TauCeti.Place.finite_setOf_ord_pos (isFunctionField_planeCurve f) L

/-- A rational function `L` on an irreducible complex plane curve is a constant if and only if it
has no poles at any place (Seidenberg's theorem, second part). -/
theorem mem_range_algebraMap_iff_forall_ord_nonneg (f : MvPolynomial (Fin 2) ℂ)
    [Fact (Irreducible f)] (L : PlaneCurveFunctionField f) :
    L ∈ Set.range (algebraMap ℂ (PlaneCurveFunctionField f)) ↔
      ∀ γ : TauCeti.Place ℂ (PlaneCurveFunctionField f), 0 ≤ γ.ord L := by
  constructor
  · rintro ⟨c, rfl⟩ γ
    rw [γ.ord_algebraMap]
  · intro hord
    have hmem : L ∈ algebraicClosure ℂ (PlaneCurveFunctionField f) :=
      (TauCeti.Place.mem_algebraicClosure_iff_forall_mem_integers
        (isFunctionField_planeCurve f)).mpr fun γ ↦ γ.mem_integers_iff_ord_nonneg.mpr (hord γ)
    exact mem_range_algebraMap_of_isAlgebraic (mem_algebraicClosure_iff.mp hmem)

end PlaneCurveFunctionField

/-! ### 3. Affine places and places at infinity of complex plane curves -/

section AffineAndInfinitePlaces

/-- A place `γ` of the plane curve `f = 0` is centered at the affine point `η ∈ ℂ²` if both shifted
coordinates `y₀ - η 0` and `y₁ - η 1` lie in the maximal ideal of `γ`. -/
def IsPlaceCenteredAtAffine (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) (η : Fin 2 → ℂ) : Prop :=
  γ.valuation (curveCoordY0 f - algebraMap ℂ _ (η 0)) < 1 ∧
    γ.valuation (curveCoordY1 f - algebraMap ℂ _ (η 1)) < 1

theorem isPlaceCenteredAtAffine_def (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) (η : Fin 2 → ℂ) :
    IsPlaceCenteredAtAffine f γ η =
      (γ.valuation (curveCoordY0 f - algebraMap ℂ _ (η 0)) < 1 ∧
        γ.valuation (curveCoordY1 f - algebraMap ℂ _ (η 1)) < 1) :=
  rfl

@[grind =]
theorem isPlaceCenteredAtAffine_iff (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ} :
    IsPlaceCenteredAtAffine f γ η ↔
      γ.valuation (curveCoordY0 f - algebraMap ℂ _ (η 0)) < 1 ∧
        γ.valuation (curveCoordY1 f - algebraMap ℂ _ (η 1)) < 1 :=
  Iff.rfl

/-- A place `γ` of `f = 0` is an affine place if it is centered at some affine point `η ∈ ℂ²`. -/
def IsAffinePlace (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) : Prop :=
  ∃ η : Fin 2 → ℂ, IsPlaceCenteredAtAffine f γ η

theorem isAffinePlace_def (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) :
    IsAffinePlace f γ = ∃ η : Fin 2 → ℂ, IsPlaceCenteredAtAffine f γ η :=
  rfl

/-- A place `γ` of `f = 0` is a place at infinity if it is not centered at any affine point. -/
def IsPlaceAtInfinity (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) : Prop :=
  ¬ IsAffinePlace f γ

theorem isPlaceAtInfinity_def (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) :
    IsPlaceAtInfinity f γ = ¬ IsAffinePlace f γ :=
  rfl

@[simp, grind =]
theorem isPlaceAtInfinity_iff (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} :
    IsPlaceAtInfinity f γ ↔ ¬ IsAffinePlace f γ :=
  Iff.rfl

/-- A place centered at an affine point is an affine place. -/
theorem IsPlaceCenteredAtAffine.isAffinePlace (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) :
    IsAffinePlace f γ :=
  ⟨η, hγ⟩

/-- A place of a complex plane curve is affine if and only if both canonical coordinates have
valuation at most `1` (i.e., are regular at the place). -/
theorem isAffinePlace_iff (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} :
    IsAffinePlace f γ ↔
      γ.valuation (curveCoordY0 f) ≤ 1 ∧ γ.valuation (curveCoordY1 f) ≤ 1 := by
  constructor
  · rintro ⟨η, h0, h1⟩
    have hle : ∀ (z : PlaneCurveFunctionField f) (c : ℂ),
        γ.valuation (z - algebraMap ℂ _ c) < 1 → γ.valuation z ≤ 1 := fun z c hz ↦ by
      have hadd : z = (z - algebraMap ℂ _ c) + algebraMap ℂ _ c := (sub_add_cancel z _).symm
      rw [hadd]
      exact (γ.valuation.map_add _ _).trans (max_le hz.le
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one γ.valuation c))
    exact ⟨hle _ _ h0, hle _ _ h1⟩
  · rintro ⟨hy0, hy1⟩
    have hrat := (γ.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp
      (degree_place_planeCurve_eq_one f γ)
    obtain ⟨c₀, hc₀⟩ := hrat (curveCoordY0 f) (γ.mem_integers_iff.mpr hy0)
    obtain ⟨c₁, hc₁⟩ := hrat (curveCoordY1 f) (γ.mem_integers_iff.mpr hy1)
    exact ⟨![c₀, c₁], hc₀, hc₁⟩

/-- The affine center of an affine place is unique. -/
theorem IsPlaceCenteredAtAffine.unique (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η₁ η₂ : Fin 2 → ℂ}
    (h₁ : IsPlaceCenteredAtAffine f γ η₁) (h₂ : IsPlaceCenteredAtAffine f γ η₂) :
    η₁ = η₂ := by
  ext i
  fin_cases i
  · exact γ.eq_of_valuation_sub_lt_one h₁.1 h₂.1
  · exact γ.eq_of_valuation_sub_lt_one h₁.2 h₂.2

/-- At an affine place, every polynomial in `ℂ[Y₀, Y₁]` evaluates into the valuation ring
`γ.integers`. -/
theorem IsPlaceCenteredAtAffine.planeCurveEval_mem_integers
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) (p : MvPolynomial (Fin 2) ℂ) :
    planeCurveEval f p ∈ γ.integers := by
  obtain ⟨hy0, hy1⟩ := (isAffinePlace_iff f).mp (hγ.isAffinePlace f)
  let y₀' : γ.integers := ⟨curveCoordY0 f, γ.mem_integers_iff.mpr hy0⟩
  let y₁' : γ.integers := ⟨curveCoordY1 f, γ.mem_integers_iff.mpr hy1⟩
  have hcoe : ((MvPolynomial.aeval ![y₀', y₁'] p : γ.integers) : PlaneCurveFunctionField f) =
      planeCurveEval f p := by
    rw [← aeval_curveCoord_eq_planeCurveEval]
    change ((IsScalarTower.toAlgHom ℂ γ.integers (PlaneCurveFunctionField f)).comp
      (MvPolynomial.aeval ![y₀', y₁'])) p =
      (MvPolynomial.aeval ![curveCoordY0 f, curveCoordY1 f]) p
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
    fin_cases i <;> simp [y₀', y₁']
  rw [← hcoe]
  exact Subtype.property _

/-- At an affine place, every polynomial evaluation has valuation at most `1`. -/
theorem IsPlaceCenteredAtAffine.valuation_planeCurveEval_le_one
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) (p : MvPolynomial (Fin 2) ℂ) :
    γ.valuation (planeCurveEval f p) ≤ 1 :=
  γ.mem_integers_iff.mp (hγ.planeCurveEval_mem_integers f p)

/-- At a place `γ` centered at the affine point `η ∈ ℂ²`, a polynomial `p` has valuation strictly
less than `1` if and only if `p(η) = 0`. -/
theorem IsPlaceCenteredAtAffine.valuation_planeCurveEval_lt_one_iff
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) (p : MvPolynomial (Fin 2) ℂ) :
    γ.valuation (planeCurveEval f p) < 1 ↔ MvPolynomial.eval η p = 0 := by
  obtain ⟨hy0, hy1⟩ := (isAffinePlace_iff f).mp (hγ.isAffinePlace f)
  let y₀' : γ.integers := ⟨curveCoordY0 f, γ.mem_integers_iff.mpr hy0⟩
  let y₁' : γ.integers := ⟨curveCoordY1 f, γ.mem_integers_iff.mpr hy1⟩
  have hsub : ∀ (z : γ.integers) (c : ℂ),
      IsLocalRing.residue γ.integers z = algebraMap ℂ γ.ResidueField c ↔
        γ.valuation ((z : PlaneCurveFunctionField f) - algebraMap ℂ _ c) < 1 := fun z c ↦ by
    have hcoe : ((z - algebraMap ℂ γ.integers c : γ.integers) : PlaneCurveFunctionField f) =
        (z : PlaneCurveFunctionField f) - algebraMap ℂ _ c := by
      rw [AddSubgroupClass.coe_sub, γ.coe_algebraMap_constants]
    rw [← hcoe, ← γ.residue_eq_zero_iff_valuation_lt_one, map_sub, sub_eq_zero,
      γ.algebraMap_residueField]
  have hres0 : IsLocalRing.residue γ.integers y₀' = algebraMap ℂ γ.ResidueField (η 0) :=
    (hsub y₀' (η 0)).mpr hγ.1
  have hres1 : IsLocalRing.residue γ.integers y₁' = algebraMap ℂ γ.ResidueField (η 1) :=
    (hsub y₁' (η 1)).mpr hγ.2
  set q : γ.integers := MvPolynomial.aeval ![y₀', y₁'] p
  have hq_coe : (q : PlaneCurveFunctionField f) = planeCurveEval f p := by
    rw [← aeval_curveCoord_eq_planeCurveEval]
    change ((IsScalarTower.toAlgHom ℂ γ.integers (PlaneCurveFunctionField f)).comp
      (MvPolynomial.aeval ![y₀', y₁'])) p =
      (MvPolynomial.aeval ![curveCoordY0 f, curveCoordY1 f]) p
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
    fin_cases i <;> simp [y₀', y₁']
  let resAlg : γ.integers →ₐ[ℂ] γ.ResidueField :=
    { IsLocalRing.residue γ.integers with
      commutes' c := (γ.algebraMap_residueField c).symm }
  have hq_res : IsLocalRing.residue γ.integers q =
      algebraMap ℂ γ.ResidueField (MvPolynomial.eval η p) := by
    change (resAlg.comp (MvPolynomial.aeval ![y₀', y₁'])) p =
      ((Algebra.ofId ℂ γ.ResidueField).comp (MvPolynomial.aeval η)) p
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    fin_cases i
    · exact hres0
    · exact hres1
  rw [← hq_coe, ← γ.residue_eq_zero_iff_valuation_lt_one, hq_res,
    map_eq_zero_iff _ (algebraMap ℂ γ.ResidueField).injective]

/-- Every affine point `η` at which a place of `f = 0` is centered lies on the curve `f = 0`. -/
theorem IsPlaceCenteredAtAffine.eval_eq_zero (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) :
    MvPolynomial.eval η f = 0 := by
  rw [← hγ.valuation_planeCurveEval_lt_one_iff f, planeCurveEval_self, map_zero]
  exact zero_lt_one

/-- At a place `γ` centered at `η`, a polynomial `p` not divisible by `f` has positive order at `γ`
if and only if `p(η) = 0`. -/
theorem IsPlaceCenteredAtAffine.ord_planeCurveEval_pos_iff
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) {p : MvPolynomial (Fin 2) ℂ}
    (hp : planeCurveEval f p ≠ 0) :
    0 < γ.ord (planeCurveEval f p) ↔ MvPolynomial.eval η p = 0 := by
  rw [← γ.valuation_lt_one_iff_ord_pos hp, hγ.valuation_planeCurveEval_lt_one_iff f]

/-- At a place `γ` centered at `η`, any polynomial `p` with `p(η) ≠ 0` has valuation `1`. -/
theorem IsPlaceCenteredAtAffine.valuation_planeCurveEval_eq_one_of_eval_ne_zero
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) {p : MvPolynomial (Fin 2) ℂ}
    (hp : MvPolynomial.eval η p ≠ 0) :
    γ.valuation (planeCurveEval f p) = 1 :=
  le_antisymm (hγ.valuation_planeCurveEval_le_one f p)
    (not_lt.mp (mt (hγ.valuation_planeCurveEval_lt_one_iff f p).mp hp))

/-- At a place `γ` centered at `η`, any polynomial `p` with `p(η) ≠ 0` has order `0`. -/
theorem IsPlaceCenteredAtAffine.ord_planeCurveEval_eq_zero_of_eval_ne_zero
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} {η : Fin 2 → ℂ}
    (hγ : IsPlaceCenteredAtAffine f γ η) {p : MvPolynomial (Fin 2) ℂ}
    (hp : MvPolynomial.eval η p ≠ 0) :
    γ.ord (planeCurveEval f p) = 0 := by
  rw [γ.ord_def, hγ.valuation_planeCurveEval_eq_one_of_eval_ne_zero f hp, WithZero.log_one,
    neg_zero]

/-- Every affine point `η ∈ ℂ²` satisfying `f(η) = 0` is the center of at least one place (branch)
of `PlaneCurveFunctionField f`. -/
theorem exists_place_isPlaceCenteredAtAffine (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {η : Fin 2 → ℂ} (hη : MvPolynomial.eval η f = 0) :
    ∃ γ : TauCeti.Place ℂ (PlaneCurveFunctionField f), IsPlaceCenteredAtAffine f γ η := by
  set R : Subring (PlaneCurveFunctionField f) := (planeCurveEval f).range.toSubring
  have hkR : ∀ c : ℂ, algebraMap ℂ (PlaneCurveFunctionField f) c ∈ R :=
    fun c ↦ (planeCurveEval f).range.algebraMap_mem c
  have hker : Ideal.span ({f} : Set (MvPolynomial (Fin 2) ℂ)) ≤
      RingHom.ker (MvPolynomial.eval η) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hη
  let evCoord : PlaneCurveCoordRing f →+* ℂ :=
    Ideal.Quotient.lift (Ideal.span ({f} : Set (MvPolynomial (Fin 2) ℂ))) (MvPolynomial.eval η)
      fun _ hp ↦ hker hp
  have hinj : Function.Injective
      (algebraMap (PlaneCurveCoordRing f) (PlaneCurveFunctionField f)) :=
    IsFractionRing.injective (PlaneCurveCoordRing f) (PlaneCurveFunctionField f)
  have hsurj_coord : ∀ r : R, ∃ a : PlaneCurveCoordRing f,
      algebraMap (PlaneCurveCoordRing f) (PlaneCurveFunctionField f) a = (r : _) := by
    rintro ⟨_, p, rfl⟩
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  let liftCoord : R →+* PlaneCurveCoordRing f :=
    { toFun r := Classical.choose (hsurj_coord r)
      map_zero' := hinj (by rw [Classical.choose_spec (hsurj_coord 0), map_zero]; rfl)
      map_one' := hinj (by rw [Classical.choose_spec (hsurj_coord 1), map_one]; rfl)
      map_add' x y := hinj (by
        rw [Classical.choose_spec (hsurj_coord (x + y)), map_add,
          Classical.choose_spec (hsurj_coord x), Classical.choose_spec (hsurj_coord y)]
        rfl)
      map_mul' x y := hinj (by
        rw [Classical.choose_spec (hsurj_coord (x * y)), map_mul,
          Classical.choose_spec (hsurj_coord x), Classical.choose_spec (hsurj_coord y)]
        rfl) }
  let evR : R →+* ℂ := evCoord.comp liftCoord
  have hevR : ∀ p : MvPolynomial (Fin 2) ℂ,
      evR ⟨planeCurveEval f p, p, rfl⟩ = MvPolynomial.eval η p := fun p ↦ by
    have hchoose : liftCoord ⟨planeCurveEval f p, p, rfl⟩ = Ideal.Quotient.mk _ p :=
      hinj (Classical.choose_spec (hsurj_coord ⟨planeCurveEval f p, p, rfl⟩))
    rw [RingHom.comp_apply, hchoose]
    rfl
  set I : Ideal R := RingHom.ker evR
  have hI_top : I ≠ ⊤ := RingHom.ker_ne_top evR
  let z₀ : R := ⟨planeCurveEval f (MvPolynomial.X 0 - MvPolynomial.C (η 0)), _, rfl⟩
  let z₁ : R := ⟨planeCurveEval f (MvPolynomial.X 1 - MvPolynomial.C (η 1)), _, rfl⟩
  have hz₀_val : (z₀ : PlaneCurveFunctionField f) = curveCoordY0 f - algebraMap ℂ _ (η 0) := by
    simp [z₀]
  have hz₁_val : (z₁ : PlaneCurveFunctionField f) = curveCoordY1 f - algebraMap ℂ _ (η 1) := by
    simp [z₁]
  have hz₀_mem : z₀ ∈ I := by
    rw [RingHom.mem_ker, hevR]
    simp
  have hz₁_mem : z₁ ∈ I := by
    rw [RingHom.mem_ker, hevR]
    simp
  have hI_bot : I ≠ ⊥ := by
    intro hbot
    have hz₀0 : (z₀ : PlaneCurveFunctionField f) = 0 :=
      congrArg Subtype.val ((Ideal.mem_bot.mp (hbot ▸ hz₀_mem)))
    have hz₁0 : (z₁ : PlaneCurveFunctionField f) = 0 :=
      congrArg Subtype.val ((Ideal.mem_bot.mp (hbot ▸ hz₁_mem)))
    rw [hz₀_val, sub_eq_zero] at hz₀0
    rw [hz₁_val, sub_eq_zero] at hz₁0
    rcases transcendental_curveCoordY0_or_Y1 f with hx | hy
    · exact hx (hz₀0 ▸ isAlgebraic_algebraMap (η 0))
    · exact hy (hz₁0 ▸ isAlgebraic_algebraMap (η 1))
  obtain ⟨γ, -, hγI⟩ := TauCeti.Place.exists_forall_mem_integers_and_valuation_lt_one
    (isFunctionField_planeCurve f) hkR hI_top hI_bot
  refine ⟨γ, ?_, ?_⟩
  · rw [← hz₀_val]
    exact hγI z₀ hz₀_mem
  · rw [← hz₁_val]
    exact hγI z₁ hz₁_mem

/-- Every place at infinity `γ` of `PlaneCurveFunctionField f` admits a pole scale `u` with
`1 < γ.valuation u` and a nonzero asymptotic direction `η ∈ ℂ²` such that `y₀ / u ≡ η 0` and
`y₁ / u ≡ η 1` modulo the maximal ideal of `γ`. -/
theorem IsPlaceAtInfinity.exists_homogeneous_dir (f : MvPolynomial (Fin 2) ℂ)
    [Fact (Irreducible f)] {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)}
    (hγ : IsPlaceAtInfinity f γ) :
    ∃ (u : PlaneCurveFunctionField f) (η : Fin 2 → ℂ),
      u ≠ 0 ∧ 1 < γ.valuation u ∧ η ≠ 0 ∧
        γ.valuation (curveCoordY0 f / u - algebraMap ℂ _ (η 0)) < 1 ∧
        γ.valuation (curveCoordY1 f / u - algebraMap ℂ _ (η 1)) < 1 := by
  rw [isPlaceAtInfinity_iff, isAffinePlace_iff, not_and_or, not_le, not_le] at hγ
  set y₀ := curveCoordY0 f
  set y₁ := curveCoordY1 f
  rcases le_or_gt (γ.valuation y₁) (γ.valuation y₀) with hle | hlt
  · have hy₀_gt : 1 < γ.valuation y₀ := hγ.elim id fun h1 ↦ h1.trans_le hle
    have hy₀_ne : y₀ ≠ 0 := by
      rintro h0
      rw [h0, map_zero] at hy₀_gt
      exact not_lt_of_ge zero_le hy₀_gt
    have hdiv_mem : y₁ / y₀ ∈ γ.integers := by
      rcases eq_or_ne y₁ 0 with hy₁0 | hy₁_ne
      · simp [hy₁0]
      · rw [γ.valuation_eq_exp_neg_ord hy₁_ne, γ.valuation_eq_exp_neg_ord hy₀_ne,
          WithZero.exp_le_exp] at hle
        rw [γ.mem_integers_iff_ord_nonneg, γ.ord_div hy₁_ne hy₀_ne]
        omega
    have hrat := (γ.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp
      (degree_place_planeCurve_eq_one f γ)
    obtain ⟨c₁, hc₁⟩ := hrat (y₁ / y₀) hdiv_mem
    refine ⟨y₀, ![1, c₁], hy₀_ne, hy₀_gt, ?_, ?_, hc₁⟩
    · intro h0
      exact one_ne_zero (congrFun h0 0)
    · simp [div_self hy₀_ne]
  · have hy₁_gt : 1 < γ.valuation y₁ := hγ.elim (fun h0 ↦ h0.trans hlt) id
    have hy₁_ne : y₁ ≠ 0 := by
      rintro h0
      rw [h0, map_zero] at hy₁_gt
      exact not_lt_of_ge zero_le hy₁_gt
    have hdiv_lt : γ.valuation (y₀ / y₁) < 1 := by
      rcases eq_or_ne y₀ 0 with hy₀0 | hy₀_ne
      · simp [hy₀0]
      · rw [γ.valuation_eq_exp_neg_ord hy₀_ne, γ.valuation_eq_exp_neg_ord hy₁_ne,
          WithZero.exp_lt_exp] at hlt
        rw [γ.valuation_lt_one_iff_ord_pos (div_ne_zero hy₀_ne hy₁_ne), γ.ord_div hy₀_ne hy₁_ne]
        omega
    refine ⟨y₁, ![0, 1], hy₁_ne, hy₁_gt, ?_, ?_, ?_⟩
    · intro h0
      exact one_ne_zero (congrFun h0 1)
    · simpa using hdiv_lt
    · simp [div_self hy₁_ne]

end AffineAndInfinitePlaces

/-! ### 4. Segre $(\mathbb{P}^1)^4$ multilinear common-zero theorem -/

section SegreMultilinear

/-- Evaluation of a multilinear form `H` of multidegree `(1, 1, 1, 1)` on four homogeneous pairs
`p : Fin 4 → Fin 2 → ℂ`. -/
noncomputable def evalSegreMultilinear (p : Fin 4 → Fin 2 → ℂ) (H : (Fin 4 → Fin 2) → ℂ) : ℂ :=
  ∑ idx : Fin 4 → Fin 2, H idx * ∏ r : Fin 4, p r (idx r)

theorem evalSegreMultilinear_def (p : Fin 4 → Fin 2 → ℂ) (H : (Fin 4 → Fin 2) → ℂ) :
    evalSegreMultilinear p H = ∑ idx : Fin 4 → Fin 2, H idx * ∏ r : Fin 4, p r (idx r) :=
  rfl

@[simp, grind =]
theorem evalSegreMultilinear_zero_right (p : Fin 4 → Fin 2 → ℂ) :
    evalSegreMultilinear p 0 = 0 := by
  simp [evalSegreMultilinear_def]

/-- Monomial generator `∏ r : Fin 4, X (r, idx r)` of the Segre cone coordinate ring inside
`MvPolynomial (Fin 4 × Fin 2) ℂ`. -/
private noncomputable def segreMonomial (idx : Fin 4 → Fin 2) :
    MvPolynomial (Fin 4 × Fin 2) ℂ :=
  ∏ r : Fin 4, MvPolynomial.X (r, idx r)

/-- The Segre cone subalgebra `ℂ[∏ r, X_{r, idx(r)}]` inside `MvPolynomial (Fin 4 × Fin 2) ℂ`. -/
private noncomputable def SegreSubalg : Subalgebra ℂ (MvPolynomial (Fin 4 × Fin 2) ℂ) :=
  Algebra.adjoin ℂ (Set.range segreMonomial)

private instance : Algebra.FiniteType ℂ SegreSubalg :=
  Algebra.FiniteType.adjoin_of_finite (Set.finite_range segreMonomial)

private instance : IsNoetherianRing SegreSubalg :=
  Algebra.FiniteType.isNoetherianRing ℂ SegreSubalg

/-- Bundled Segre monomial inside `SegreSubalg`. -/
private noncomputable def segreGen (idx : Fin 4 → Fin 2) : SegreSubalg :=
  ⟨segreMonomial idx, Algebra.subset_adjoin ⟨idx, rfl⟩⟩

private theorem segreMonomial_ne_zero (idx : Fin 4 → Fin 2) : segreMonomial idx ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun r _ ↦ MvPolynomial.X_ne_zero (r, idx r)

private theorem segreGen_ne_zero (idx : Fin 4 → Fin 2) : segreGen idx ≠ 0 :=
  fun h ↦ segreMonomial_ne_zero idx (congrArg Subtype.val h)

/-- Rank-one Segre identity: for any base index `idx₀` and any `idx`,
`segreMonomial idx * segreMonomial idx₀ ^ 3 = ∏ r, segreMonomial (Function.update idx₀ r (idx r))`.
-/
private theorem segreMonomial_mul_pow_three (idx idx₀ : Fin 4 → Fin 2) :
    segreMonomial idx * segreMonomial idx₀ ^ 3 =
      ∏ r : Fin 4, segreMonomial (Function.update idx₀ r (idx r)) := by
  classical
  simp only [segreMonomial]
  rw [Finset.prod_comm]
  have hinner : ∀ s : Fin 4,
      ∏ r : Fin 4, MvPolynomial.X (R := ℂ) (s, Function.update idx₀ r (idx r) s) =
        MvPolynomial.X (s, idx s) * MvPolynomial.X (s, idx₀ s) ^ 3 := fun s ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
    congr 1
    have hconst : ∀ r ∈ Finset.univ.erase s,
        MvPolynomial.X (R := ℂ) (s, Function.update idx₀ r (idx r) s) =
          MvPolynomial.X (s, idx₀ s) := fun r hr ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr).symm]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    have hcard : (Finset.univ.erase s).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_fin]
    rw [hcard]
  simp_rw [hinner, Finset.prod_mul_distrib, ← Finset.prod_pow]

/-- Assignment of the eight variables of `MvPolynomial (Fin 4 × Fin 2) ℂ` into
`MvPolynomial (Fin 5) ℂ` realizing the Segre affine chart `idxZero = 0`. -/
private noncomputable def segreChartVar : Fin 4 × Fin 2 → MvPolynomial (Fin 5) ℂ :=
  fun ⟨r, j⟩ ↦
    if r = 0 then
      if j = 0 then MvPolynomial.X 0 else MvPolynomial.X 0 * MvPolynomial.X 1
    else
      if j = 0 then 1 else MvPolynomial.X r.succ

private theorem aeval_segreChartVar_segreMonomial (idx : Fin 4 → Fin 2) :
    MvPolynomial.aeval segreChartVar (segreMonomial idx) =
      MvPolynomial.X 0 * ∏ r : Fin 4, if idx r = 0 then 1 else MvPolynomial.X r.succ := by
  rw [segreMonomial, map_prod]
  simp only [Fin.prod_univ_four, MvPolynomial.aeval_X, segreChartVar]
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp only [↓reduceIte, h10, h20, h30, Fin.succ_zero_eq_one]
  by_cases h0 : idx 0 = 0 <;> simp [h0, mul_assoc]

/-- The Segre chart isomorphism `Localization.Away (segreGen 0) ≃ₐ[ℂ] Localization.Away (X 0)` on
five variables. -/
private noncomputable def segreLocalizationEquiv :
    Localization.Away (segreGen 0) ≃ₐ[ℂ]
      Localization.Away (MvPolynomial.X (0 : Fin 5) : MvPolynomial (Fin 5) ℂ) := by
  set z₀ : SegreSubalg := segreGen 0
  set L := Localization.Away z₀
  set X₀ : MvPolynomial (Fin 5) ℂ := MvPolynomial.X 0
  set W := Localization.Away X₀
  let chartOnSub : SegreSubalg →ₐ[ℂ] W :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 5) ℂ) W).comp
      ((MvPolynomial.aeval segreChartVar).comp SegreSubalg.val)
  have hchart_gen : ∀ idx : Fin 4 → Fin 2,
      chartOnSub (segreGen idx) = algebraMap (MvPolynomial (Fin 5) ℂ) W
        (X₀ * ∏ r : Fin 4, if idx r = 0 then 1 else MvPolynomial.X r.succ) := fun idx ↦ by
    change algebraMap (MvPolynomial (Fin 5) ℂ) W
      (MvPolynomial.aeval segreChartVar (segreMonomial idx)) = _
    rw [aeval_segreChartVar_segreMonomial]
  have hz₀_map : chartOnSub z₀ = algebraMap (MvPolynomial (Fin 5) ℂ) W X₀ := by
    simpa [z₀] using hchart_gen 0
  have hz₀_unit : IsUnit (chartOnSub z₀) := by
    rw [hz₀_map]
    exact IsLocalization.Away.algebraMap_isUnit X₀
  let fwd : L →ₐ[ℂ] W := IsLocalization.Away.liftAlgHom z₀ hz₀_unit
  let w : Fin 5 → L := Fin.cases (algebraMap SegreSubalg L z₀) fun r ↦
    algebraMap SegreSubalg L (segreGen (Function.update 0 r 1)) *
      IsLocalization.Away.invSelf (S := L) z₀
  let backPoly : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] L := MvPolynomial.aeval w
  have hX₀_unit : IsUnit (backPoly X₀) := by
    have hbw0 : backPoly X₀ = w 0 := MvPolynomial.aeval_X w 0
    rw [hbw0]
    exact IsLocalization.Away.algebraMap_isUnit (S := L) z₀
  let bwd : W →ₐ[ℂ] L := IsLocalization.Away.liftAlgHom X₀ hX₀_unit
  have hfwd_inv : fwd (IsLocalization.Away.invSelf (S := L) z₀) =
      IsLocalization.Away.invSelf (S := W) X₀ := by
    have hmul : algebraMap (MvPolynomial (Fin 5) ℂ) W X₀ *
        fwd (IsLocalization.Away.invSelf (S := L) z₀) = 1 := by
      rw [← hz₀_map]
      have hz := IsLocalization.Away.mul_invSelf (S := L) z₀
      have hfm := congrArg fwd hz
      rw [map_mul, map_one] at hfm
      have hfz : fwd (algebraMap SegreSubalg L z₀) = chartOnSub z₀ :=
        IsLocalization.Away.lift_eq z₀ hz₀_unit z₀
      rwa [hfz] at hfm
    exact IsUnit.mul_left_cancel (IsLocalization.Away.algebraMap_isUnit (S := W) X₀)
      (hmul.trans (IsLocalization.Away.mul_invSelf (S := W) X₀).symm)
  have hfb : fwd.comp bwd = AlgHom.id ℂ W := by
    refine IsLocalization.algHom_ext (Submonoid.powers X₀) ?_
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    change fwd (bwd (algebraMap (MvPolynomial (Fin 5) ℂ) W (MvPolynomial.X i))) =
      algebraMap (MvPolynomial (Fin 5) ℂ) W (MvPolynomial.X i)
    have hbwd_X : bwd (algebraMap (MvPolynomial (Fin 5) ℂ) W (MvPolynomial.X i)) = w i := by
      simp [bwd, backPoly]
    rw [hbwd_X]
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · simp [w, fwd, hz₀_map, X₀]
    · simp only [w, Fin.cases_succ, map_mul]
      have hupd : chartOnSub (segreGen (Function.update 0 r 1)) =
          algebraMap (MvPolynomial (Fin 5) ℂ) W (X₀ * MvPolynomial.X r.succ) := by
        rw [hchart_gen]
        congr 2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have herase : ∀ s ∈ Finset.univ.erase r,
            (if Function.update (0 : Fin 4 → Fin 2) r 1 s = 0 then
              (1 : MvPolynomial (Fin 5) ℂ) else MvPolynomial.X s.succ) = 1 := fun s hs ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
          rfl
        rw [ite_eq_right h10, Finset.prod_congr rfl herase, Finset.prod_const_one, mul_one]
      have hfwd_alg : fwd (algebraMap SegreSubalg L (segreGen (Function.update 0 r 1))) =
          chartOnSub (segreGen (Function.update 0 r 1)) := by
        simp [fwd]
      rw [hfwd_alg, hupd, hfwd_inv, map_mul, mul_right_comm,
        IsLocalization.Away.mul_invSelf, one_mul]
  have hbf : bwd.comp fwd = AlgHom.id ℂ L := by
    refine IsLocalization.algHom_ext (Submonoid.powers z₀) ?_
    have hsub_eq : ∀ u : SegreSubalg,
        bwd (fwd (algebraMap SegreSubalg L u)) = algebraMap SegreSubalg L u := by
      intro ⟨p, hp⟩
      refine Algebra.adjoin_induction (hx := hp)
        (fun q hq ↦ ?_)
        (fun c ↦ by
          change bwd (fwd (algebraMap SegreSubalg L (algebraMap ℂ SegreSubalg c))) =
            algebraMap SegreSubalg L (algebraMap ℂ SegreSubalg c)
          rw [← IsScalarTower.algebraMap_apply ℂ SegreSubalg L, AlgHom.commutes, AlgHom.commutes])
        (fun a b ha hb ih_a ih_b ↦ by
          change bwd (fwd (algebraMap SegreSubalg L (⟨a, ha⟩ + ⟨b, hb⟩))) =
            algebraMap SegreSubalg L (⟨a, ha⟩ + ⟨b, hb⟩)
          rw [map_add, map_add, map_add, ih_a, ih_b])
        (fun a b ha hb ih_a ih_b ↦ by
          change bwd (fwd (algebraMap SegreSubalg L (⟨a, ha⟩ * ⟨b, hb⟩))) =
            algebraMap SegreSubalg L (⟨a, ha⟩ * ⟨b, hb⟩)
          rw [map_mul, map_mul, map_mul, ih_a, ih_b])
      obtain ⟨idx, rfl⟩ := hq
      change bwd (fwd (algebraMap SegreSubalg L (segreGen idx))) =
        algebraMap SegreSubalg L (segreGen idx)
      have hfwd_idx :
          fwd (algebraMap SegreSubalg L (segreGen idx)) = chartOnSub (segreGen idx) := by
        simp [fwd]
      rw [hfwd_idx, hchart_gen]
      have hbwd_poly : ∀ P : MvPolynomial (Fin 5) ℂ,
          bwd (algebraMap (MvPolynomial (Fin 5) ℂ) W P) = backPoly P := fun P ↦ by
        simp [bwd]
      rw [hbwd_poly]
      simp only [backPoly, map_mul, map_prod, MvPolynomial.aeval_X, X₀]
      have hfactor : ∀ r : Fin 4,
          MvPolynomial.aeval w (if idx r = 0 then (1 : MvPolynomial (Fin 5) ℂ)
            else MvPolynomial.X r.succ) =
          algebraMap SegreSubalg L (segreGen (Function.update 0 r (idx r))) *
            IsLocalization.Away.invSelf (S := L) z₀ := fun r ↦ by
        have hr01 : idx r = 0 ∨ idx r = 1 := by
          generalize idx r = j
          fin_cases j <;> simp
        rcases hr01 with hr0 | hr1
        · rw [hr0, ite_eq_left rfl, map_one]
          have hup0 : Function.update (0 : Fin 4 → Fin 2) r 0 = 0 := by
            ext s
            by_cases hs : s = r
            · subst hs; simp
            · simp [hs]
          rw [hup0]
          exact (IsLocalization.Away.mul_invSelf (S := L) z₀).symm
        · rw [hr1]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          rw [ite_eq_right h10, MvPolynomial.aeval_X]
          rfl
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      have hrank1_sub : segreGen idx * z₀ ^ 3 =
          ∏ r : Fin 4, segreGen (Function.update 0 r (idx r)) := by
        apply Subtype.ext
        simpa [segreGen, z₀] using segreMonomial_mul_pow_three idx 0
      rw [← map_prod, ← hrank1_sub, map_mul, map_pow]
      have hinv1 := IsLocalization.Away.mul_invSelf (S := L) z₀
      have hw0 : w 0 = algebraMap SegreSubalg L z₀ := rfl
      rw [hw0]
      calc algebraMap SegreSubalg L z₀ *
            ((algebraMap SegreSubalg L (segreGen idx) * algebraMap SegreSubalg L z₀ ^ 3) *
              IsLocalization.Away.invSelf (S := L) z₀ ^ 4)
          = algebraMap SegreSubalg L (segreGen idx) *
              (algebraMap SegreSubalg L z₀ * IsLocalization.Away.invSelf (S := L) z₀) ^ 4 := by
            ring
        _ = algebraMap SegreSubalg L (segreGen idx) := by rw [hinv1, one_pow, mul_one]
    ext u
    exact hsub_eq u
  exact AlgEquiv.ofAlgHom fwd bwd hfb hbf

/-- The Segre cone subalgebra `SegreSubalg` has Krull dimension `5`. -/
private theorem ringKrullDim_segreSubalg : ringKrullDim SegreSubalg = 5 := by
  rw [← TauCeti.ringKrullDim_localization_away ℂ (segreGen_ne_zero 0)
      (Localization.Away (segreGen 0)),
    ringKrullDim_eq_of_ringEquiv segreLocalizationEquiv.toRingEquiv,
    TauCeti.ringKrullDim_localization_away ℂ
      (MvPolynomial.X_ne_zero (0 : Fin 5) : (MvPolynomial.X 0 : MvPolynomial (Fin 5) ℂ) ≠ 0) _,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]
  simp

/-- Any four multilinear forms `H : Fin 4 → (Fin 4 → Fin 2) → ℂ` of multidegree `(1, 1, 1, 1)` have
a common zero `p : Fin 4 → Fin 2 → ℂ` with `p r ≠ 0` for each `r : Fin 4`, i.e., a common point in
$(\mathbb{P}^1(\mathbb{C}))^4$. -/
theorem exists_common_zero_segreMultilinear (H : Fin 4 → (Fin 4 → Fin 2) → ℂ) :
    ∃ p : Fin 4 → Fin 2 → ℂ, (∀ r : Fin 4, p r ≠ 0) ∧
      ∀ i : Fin 4, evalSegreMultilinear p (H i) = 0 := by
  classical
  let ev0 : SegreSubalg →ₐ[ℂ] ℂ :=
    (MvPolynomial.aeval (0 : Fin 4 × Fin 2 → ℂ)).comp SegreSubalg.val
  have hev0_gen : ∀ idx : Fin 4 → Fin 2, ev0 (segreGen idx) = 0 := fun idx ↦ by
    simp [ev0, segreGen, segreMonomial, Fin.prod_univ_four]
  have hev0_surj : Function.Surjective ev0.toRingHom :=
    fun c ↦ ⟨algebraMap ℂ SegreSubalg c, ev0.commutes c⟩
  set m : Ideal SegreSubalg := RingHom.ker ev0.toRingHom
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hev0_surj
  have hm_ht : (m.height : WithBot ℕ∞) = 5 := by
    rw [TauCeti.height_eq_ringKrullDim_of_isMaximal ℂ m, ringKrullDim_segreSubalg]
  let h : Fin 4 → SegreSubalg := fun i ↦
    ∑ idx : Fin 4 → Fin 2, H i idx • segreGen idx
  have hh_mem : ∀ i : Fin 4, h i ∈ m := fun i ↦ by
    change ev0 (h i) = 0
    simp [h, hev0_gen]
  let s : Finset SegreSubalg := Finset.univ.image h
  set J : Ideal SegreSubalg := Ideal.span (s : Set SegreSubalg)
  have hJm : J ≤ m := Ideal.span_le.mpr fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hh_mem i
  have hm_not_le : ¬ m ≤ J.radical := by
    intro hmJ
    obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (hJm.trans_lt hm.ne_top.lt_top).ne
    have hPm : m = P :=
      hm.eq_of_le hP.1.1.ne_top (hmJ.trans (hP.1.1.radical_le_iff.mpr hP.1.2))
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
    have hscard : s.card ≤ 4 := Finset.card_image_le.trans (by simp)
    rw [← hPm] at h1
    have h2 : (m.height : WithBot ℕ∞) ≤ (4 : ℕ∞) :=
      WithBot.coe_le_coe.mpr (h1.trans (Nat.cast_le.mpr hscard))
    rw [hm_ht] at h2
    exact absurd h2 (by decide)
  obtain ⟨a, ha_m, ha_not_rad⟩ := Set.not_subset.mp hm_not_le
  let π : MvPolynomial (Fin 4 → Fin 2) ℂ →ₐ[ℂ] SegreSubalg := MvPolynomial.aeval segreGen
  have hπ_surj : Function.Surjective π := by
    intro ⟨p, hp⟩
    refine Algebra.adjoin_induction (hx := hp)
      (fun q hq ↦ ?_)
      (fun c ↦ ⟨MvPolynomial.C c, by ext; simp [π]⟩)
      (fun x y hx hy ⟨qx, hqx⟩ ⟨qy, hqy⟩ ↦
        ⟨qx + qy, Subtype.ext (by rw [map_add, hqx, hqy]; rfl)⟩)
      (fun x y hx hy ⟨qx, hqx⟩ ⟨qy, hqy⟩ ↦
        ⟨qx * qy, Subtype.ext (by rw [map_mul, hqx, hqy]; rfl)⟩)
    obtain ⟨idx, rfl⟩ := hq
    exact ⟨MvPolynomial.X idx, MvPolynomial.aeval_X segreGen idx⟩
  obtain ⟨q, hπq⟩ := hπ_surj a
  set I : Ideal (MvPolynomial (Fin 4 → Fin 2) ℂ) := J.comap π.toRingHom
  have hq_not_rad : q ∉ I.radical := by
    rintro ⟨n, hn⟩
    exact ha_not_rad ⟨n, by rwa [← hπq, ← map_pow]⟩
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)] at hq_not_rad
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hq_not_rad
  push Not at hq_not_rad
  obtain ⟨v, hv_zero, hvq⟩ := hq_not_rad
  have hv_ne : v ≠ 0 := by
    rintro rfl
    have hev0_comp : ev0.comp π = MvPolynomial.aeval (0 : (Fin 4 → Fin 2) → ℂ) := by
      refine MvPolynomial.algHom_ext fun idx ↦ ?_
      simp [π, hev0_gen]
    have h0q : MvPolynomial.aeval (0 : (Fin 4 → Fin 2) → ℂ) q = 0 := by
      rw [← AlgHom.congr_fun hev0_comp q, AlgHom.comp_apply, hπq]
      exact ha_m
    exact hvq h0q
  have hex_idx₀ : ∃ idx₀ : Fin 4 → Fin 2, v idx₀ ≠ 0 := by
    by_contra! hall
    exact hv_ne (funext hall)
  obtain ⟨idx₀, hv_idx₀⟩ := hex_idx₀
  have hv_lin : ∀ i : Fin 4, ∑ idx : Fin 4 → Fin 2, H i idx * v idx = 0 := fun i ↦ by
    let Q : MvPolynomial (Fin 4 → Fin 2) ℂ :=
      ∑ idx : Fin 4 → Fin 2, MvPolynomial.C (H i idx) * MvPolynomial.X idx
    have hQ_mem : Q ∈ I := by
      change π Q ∈ J
      have hπQ : π Q = h i := by
        simp [Q, π, h, Algebra.smul_def]
      rw [hπQ]
      exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem h (Finset.mem_univ i)))
    have hvQ := hv_zero Q hQ_mem
    simpa [Q] using hvQ
  have hv_rank1 : ∀ idx : Fin 4 → Fin 2,
      v idx * v idx₀ ^ 3 = ∏ r : Fin 4, v (Function.update idx₀ r (idx r)) := fun idx ↦ by
    let R : MvPolynomial (Fin 4 → Fin 2) ℂ :=
      MvPolynomial.X idx * MvPolynomial.X idx₀ ^ 3 -
        ∏ r : Fin 4, MvPolynomial.X (Function.update idx₀ r (idx r))
    have hR_mem : R ∈ I := by
      change π R ∈ J
      have hπR : π R = 0 := by
        apply Subtype.ext
        simp only [R, π, map_sub, map_mul, map_pow, map_prod, MvPolynomial.aeval_X]
        change segreMonomial idx * segreMonomial idx₀ ^ 3 -
          ∏ r : Fin 4, segreMonomial (Function.update idx₀ r (idx r)) = 0
        rw [segreMonomial_mul_pow_three, sub_self]
      rw [hπR]
      exact J.zero_mem
    have hvR := hv_zero R hR_mem
    simp only [R, map_sub, map_mul, map_pow, map_prod, MvPolynomial.aeval_X, sub_eq_zero] at hvR
    exact hvR
  refine ⟨fun r j ↦ v (Function.update idx₀ r j), fun r hr ↦ ?_, fun i ↦ ?_⟩
  · have := congrFun hr (idx₀ r)
    dsimp only at this
    rw [Function.update_eq_self, Pi.zero_apply] at this
    exact hv_idx₀ this
  · rw [evalSegreMultilinear_def]
    simp_rw [← hv_rank1, ← mul_assoc, ← Finset.sum_mul, hv_lin i, zero_mul]

end SegreMultilinear

end Papers.arxiv_2506_14773
