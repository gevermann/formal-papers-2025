module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Kontogeorgis, Orestis Lygdas, "On
   the de Rham cohomology of cyclic covers", arXiv:2511.19696, https://arxiv.org/abs/2511.19696.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19696.Residues
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.FieldTheory.ArtinSchreier.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Genus
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Ramification and Principal Divisors of Artin–Schreier Covers

This module develops the function-field arithmetic of normalized Artin–Schreier curves
`y^p - y = f(x) / ∏ (x - ρ_i)^{l_i}` over a field of characteristic `p ≥ 3`
(`DeRhamCohomologyCyclicCovers-Part1.tex` §3.1 L625–651), establishing ramification indices,
different exponents, valuation orders, explicit principal-divisor identities, and the Erratum #2
refutation of `(y)₀ = (f(x))₀`.

## Main declarations

* `Papers.«arxiv-2511.19696».ArtinSchreierCover`: normalized Artin–Schreier cover
  `y^p - y = f / ∏ (x - ρ_i)^{l_i}` with `p ≥ 3`, `r > 0`, `p ∤ l_i`, `f(0) ≠ 0`, `deg f = ∑ l_i`.
* `Papers.«arxiv-2511.19696».ArtinSchreierCover.ramificationIdx_branchPlace`,
  `Papers.«arxiv-2511.19696».ArtinSchreierCover.differentExponent_branchPlace`,
  `Papers.«arxiv-2511.19696».ArtinSchreierCover.gZero`,
  `Papers.«arxiv-2511.19696».ArtinSchreierCover.card_restrict_eq_of_ne`,
  `Papers.«arxiv-2511.19696».ArtinSchreierCover.card_fiberFinset_zero`: wild ramification over
  `ρ_i`, unramified splitting elsewhere, and fiber cardinalities above `0` and `∞`.
* `Papers.«arxiv-2511.19696».ArtinSchreierCover.principal_x_eq`, `principal_y_eq`,
  `principal_denomPoly_eq`, `principal_yPowSubOne_eq`: explicit principal divisor formulas.
* `Papers.«arxiv-2511.19696».ArtinSchreierCover.zeros_f_eq_zeros_y_add_zeros_yPowSubOne` and
  `Papers.«arxiv-2511.19696».ArtinSchreierCover.zeros_y_ne_zeros_f`: sharp divisor relation
  `(f(x))₀ = (y)₀ + (y^{p-1} - 1)₀` and disproof of `(y)₀ = (f(x))₀`.
* `Papers.«arxiv-2511.19696».exists_artinSchreierCover`: non-vacuity under standard Lean axioms.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§3.1 L625–651).

## Formalization notes

* L644, L646, L681 write `(y)₀ = (f(x))₀`; in fact `(f(x))₀ = (y)₀ + (y^{p-1} - 1)₀` with
  `(y^{p-1} - 1)₀ > 0` whenever `0 < r` (`zeros_y_ne_zeros_f`).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry Polynomial
open scoped IntermediateField

namespace Papers.arxiv_2511_19696

section Cover

universe u v

/-- Normalized Artin–Schreier cover `y ^ p - y = f(x) / ∏ (x - ρ_i) ^ l_i` of `ℙ¹` over a
field `k` of characteristic `p ≥ 3`. -/
structure ArtinSchreierCover (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] where
  /-- Odd prime characteristic `p ≥ 3` of the base field `k`. -/
  p : ℕ
  hp : Fact p.Prime
  hchar : CharP k p
  hp3 : 3 ≤ p
  /-- Number `r > 0` of finite branch points in `𝔸¹(k)`. -/
  r : ℕ
  hr : 0 < r
  /-- Distinct finite branch points `ρ₁, …, ρ_r ∈ k`. -/
  ρ : Fin r → k
  hρ_inj : Function.Injective ρ
  /-- Pole orders `l₁, …, l_r ≥ 1` coprime to `p`. -/
  l : Fin r → ℕ
  hl_pos : ∀ i, 0 < l i
  hl_coprime : ∀ i, ¬ p ∣ l i
  /-- Numerator polynomial `f(x)` with `f(0) ≠ 0`, `f(ρ_i) ≠ 0`, and `deg f = ∑ l_i`. -/
  f : k[X]
  hf_eval : ∀ i, f.eval (ρ i) ≠ 0
  hf_zero : f.eval 0 ≠ 0
  hf_deg : f.natDegree = ∑ i, l i
  /-- Artin–Schreier generator `y ∈ F` satisfying `y^p - y = f(x) / ∏ (x - ρ_i)^{l_i}`. -/
  y : F
  hgen : (RatFunc k)⟮y⟯ = ⊤
  hy : y ^ p - y = algebraMap (RatFunc k) F
    (algebraMap k[X] (RatFunc k) f /
      algebraMap k[X] (RatFunc k) (∏ i, (X - C (ρ i)) ^ l i))

namespace ArtinSchreierCover

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (A : ArtinSchreierCover k F)

/-- Denominator polynomial `∏ i, (X - C (ρ i)) ^ l i` of the Artin–Schreier equation. -/
noncomputable def denomPoly : k[X] :=
  ∏ i : Fin A.r, (X - C (A.ρ i)) ^ A.l i

theorem denomPoly_def :
    A.denomPoly = ∏ i : Fin A.r, (X - C (A.ρ i)) ^ A.l i := (rfl)

/-- Rational function `r(x) = f(x) / ∏ (x - ρ_i) ^ l_i` on the right-hand side. -/
noncomputable def rhs : RatFunc k :=
  algebraMap k[X] (RatFunc k) A.f / algebraMap k[X] (RatFunc k) A.denomPoly

theorem rhs_def :
    A.rhs = algebraMap k[X] (RatFunc k) A.f / algebraMap k[X] (RatFunc k) A.denomPoly := (rfl)

/-- Image of the coordinate function `x` in `F`. -/
noncomputable def x (_A : ArtinSchreierCover k F) : F :=
  algebraMap (RatFunc k) F RatFunc.X

theorem x_def : A.x = algebraMap (RatFunc k) F RatFunc.X := (rfl)

/-- Place of `k(x)` at `x = ρ_i`. -/
noncomputable def branchPlaceRatFunc (i : Fin A.r) : Place k (RatFunc k) :=
  Place.adicOfIrreducible (irreducible_X_sub_C (A.ρ i))

theorem branchPlaceRatFunc_def (i : Fin A.r) :
    A.branchPlaceRatFunc i = Place.adicOfIrreducible (irreducible_X_sub_C (A.ρ i)) := (rfl)

/-- Ramification index above `x = 0` (`p` if `0` is a branch point, `1` otherwise). -/
noncomputable def eZero : ℕ :=
  @ite _ (∃ i : Fin A.r, A.ρ i = 0) (Classical.propDecidable _) A.p 1

theorem eZero_def [Decidable (∃ i : Fin A.r, A.ρ i = 0)] :
    A.eZero = if ∃ i : Fin A.r, A.ρ i = 0 then A.p else 1 := by
  classical
  simp only [eZero]
  split_ifs <;> rfl

theorem eZero_pos : 0 < A.eZero := by
  classical
  rw [A.eZero_def]
  split_ifs
  · exact A.hp.out.pos
  · exact one_pos

/-- Number of places above `x = 0` (`1` if `0` is a branch point, `p` otherwise, §3.1 L640). -/
noncomputable def gZero : ℕ :=
  @ite _ (∃ i : Fin A.r, A.ρ i = 0) (Classical.propDecidable _) 1 A.p

theorem gZero_def [Decidable (∃ i : Fin A.r, A.ρ i = 0)] :
    A.gZero = if ∃ i : Fin A.r, A.ρ i = 0 then 1 else A.p := by
  classical
  simp only [gZero]
  split_ifs <;> rfl

theorem gZero_pos : 0 < A.gZero := by
  classical
  rw [A.gZero_def]
  split_ifs
  · exact one_pos
  · exact A.hp.out.pos

@[simp]
theorem f_ne_zero : A.f ≠ 0 := by
  intro hf0
  have h := A.hf_zero
  simp [hf0] at h

theorem natDegree_f_pos : 0 < A.f.natDegree := by
  rw [A.hf_deg]
  exact Finset.sum_pos (fun i _ ↦ A.hl_pos i) ⟨⟨0, A.hr⟩, Finset.mem_univ _⟩

private lemma monic_prod_X_sub_C_pow (a : Fin A.r → ℕ) :
    (∏ j : Fin A.r, (X - C (A.ρ j)) ^ a j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (A.ρ j)).pow (a j)

private lemma natDegree_prod_X_sub_C_pow (a : Fin A.r → ℕ) :
    (∏ j : Fin A.r, (X - C (A.ρ j)) ^ a j).natDegree = ∑ j : Fin A.r, a j := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (A.ρ j)).pow (a j)]
  simp

theorem denomPoly_monic : A.denomPoly.Monic :=
  A.monic_prod_X_sub_C_pow A.l

@[simp]
theorem denomPoly_ne_zero : A.denomPoly ≠ 0 :=
  A.denomPoly_monic.ne_zero

theorem natDegree_denomPoly : A.denomPoly.natDegree = ∑ i : Fin A.r, A.l i :=
  A.natDegree_prod_X_sub_C_pow A.l

@[simp]
theorem rhs_ne_zero : A.rhs ≠ 0 :=
  div_ne_zero (RatFunc.algebraMap_ne_zero A.f_ne_zero)
    (RatFunc.algebraMap_ne_zero A.denomPoly_ne_zero)

@[simp]
theorem x_ne_zero : A.x ≠ 0 :=
  (A.x_def ▸ map_ne_zero_iff (algebraMap (RatFunc k) F)
    (FaithfulSMul.algebraMap_injective _ _)).mpr RatFunc.X_ne_zero

theorem transcendental_x : Transcendental k A.x := by
  rw [A.x_def]
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr RatFunc.transcendental_X

theorem aeval_x_eq_algebraMap (q : k[X]) :
    Polynomial.aeval A.x q = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) := by
  rw [A.x_def, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

theorem algebraMap_f_ne_zero :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) A.f) ≠ 0 := by
  rw [map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (RatFunc k) F)]
  exact RatFunc.algebraMap_ne_zero A.f_ne_zero

@[simp]
theorem aeval_f_ne_zero : Polynomial.aeval A.x A.f ≠ 0 := by
  rw [aeval_x_eq_algebraMap]
  exact A.algebraMap_f_ne_zero

@[simp]
theorem aeval_denomPoly_ne_zero : Polynomial.aeval A.x A.denomPoly ≠ 0 := by
  rw [aeval_x_eq_algebraMap, map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (RatFunc k) F)]
  exact RatFunc.algebraMap_ne_zero A.denomPoly_ne_zero

theorem y_pow_sub_self : A.y ^ A.p - A.y = algebraMap (RatFunc k) F A.rhs := by
  rw [rhs_def, denomPoly_def]
  exact A.hy

theorem y_mul_y_pow_sub_one_eq_rhs :
    A.y * (A.y ^ (A.p - 1) - 1) = algebraMap (RatFunc k) F A.rhs := by
  have hp1 : 1 ≤ A.p := by have := A.hp3; omega
  rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp1, A.y_pow_sub_self]

@[simp]
theorem y_ne_zero : A.y ≠ 0 := by
  intro hy0
  have h := A.y_mul_y_pow_sub_one_eq_rhs
  rw [hy0, zero_mul, eq_comm, map_eq_zero] at h
  exact A.rhs_ne_zero h

@[simp]
theorem yPowSubOne_ne_zero : A.y ^ (A.p - 1) - 1 ≠ 0 := by
  intro h0
  have h := A.y_mul_y_pow_sub_one_eq_rhs
  rw [h0, mul_zero, eq_comm, map_eq_zero] at h
  exact A.rhs_ne_zero h

theorem branchPlaceRatFunc_injective : Function.Injective A.branchPlaceRatFunc :=
  fun _ _ h ↦ A.hρ_inj (Place.adicOfIrreducible_X_sub_C_injective h)

@[simp]
theorem branchPlaceRatFunc_ne_infty (i : Fin A.r) :
    A.branchPlaceRatFunc i ≠ Place.infty k :=
  Place.adicOfIrreducible_ne_infty _

theorem charP_ratFunc : CharP (RatFunc k) A.p := by
  have _ := A.hchar
  exact charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k (RatFunc k)) A.p

theorem charP_F : CharP F A.p := by
  have _ := A.hchar
  exact charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k F) A.p

private lemma not_associated_X_sub_C_of_ne {i j : Fin A.r} (hij : j ≠ i) :
    ¬ Associated (X - C (A.ρ i)) (X - C (A.ρ j)) := by
  intro h
  have heq := eq_of_monic_of_associated (monic_X_sub_C (A.ρ i)) (monic_X_sub_C (A.ρ j)) h
  have hev := congrArg (eval (A.ρ j)) heq
  simp only [eval_sub, eval_X, eval_C, sub_self, sub_eq_zero] at hev
  exact hij (A.hρ_inj hev)

lemma ord_adicOfIrreducible_eq_zero_of_not_dvd {k₀ : Type*} [Field k₀]
    {q r : k₀[X]} (hq : Irreducible q) (hdvd : ¬ q ∣ r) :
    (Place.adicOfIrreducible hq).ord (algebraMap k₀[X] (RatFunc k₀) r) = 0 := by
  have hr0 : r ≠ 0 := fun h0 ↦ hdvd (h0 ▸ dvd_zero q)
  rw [Place.ord_adicOfIrreducible_algebraMap,
    (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hr0)).mpr hdvd]
  rfl

lemma ord_branchPlaceRatFunc_prod_X_sub_C_pow (a : Fin A.r → ℕ) (i : Fin A.r) :
    (A.branchPlaceRatFunc i).ord
        (algebraMap k[X] (RatFunc k) (∏ j, (X - C (A.ρ j)) ^ a j)) = (a i : ℤ) := by
  rw [map_prod, Place.ord_prod _ _ fun j _ ↦
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))]
  have hterm : ∀ j : Fin A.r,
      (A.branchPlaceRatFunc i).ord (algebraMap k[X] (RatFunc k) ((X - C (A.ρ j)) ^ a j)) =
        if j = i then (a i : ℤ) else 0 := fun j ↦ by
    rw [map_pow, Place.ord_pow, branchPlaceRatFunc_def, map_sub, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    split_ifs with hij
    · subst hij
      rw [Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
    · rw [Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _
        (A.not_associated_X_sub_C_of_ne hij), mul_zero]
  simp_rw [hterm]
  simp

lemma ord_ne_prod_X_sub_C_pow (a : Fin A.r → ℕ) {P : Place k (RatFunc k)}
    (hPinf : P ≠ Place.infty k) (hP : ∀ i, P ≠ A.branchPlaceRatFunc i) :
    P.ord (algebraMap k[X] (RatFunc k) (∏ j, (X - C (A.ρ j)) ^ a j)) = 0 := by
  rw [map_prod, Place.ord_prod _ _ fun j _ ↦
    RatFunc.algebraMap_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_pow, Place.ord_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    Place.ord_X_sub_C_eq_zero_of_ne (A.ρ j) (hP j) hPinf, mul_zero]

theorem ord_rhs_branchPlaceRatFunc (i : Fin A.r) :
    (A.branchPlaceRatFunc i).ord A.rhs = -(A.l i : ℤ) := by
  rw [rhs_def, (A.branchPlaceRatFunc i).ord_div (RatFunc.algebraMap_ne_zero A.f_ne_zero)
    (RatFunc.algebraMap_ne_zero A.denomPoly_ne_zero), denomPoly_def,
    A.ord_branchPlaceRatFunc_prod_X_sub_C_pow A.l i, branchPlaceRatFunc_def,
    ord_adicOfIrreducible_eq_zero_of_not_dvd (irreducible_X_sub_C (A.ρ i))
      fun hd ↦ A.hf_eval i (Polynomial.dvd_iff_isRoot.mp hd), zero_sub]

theorem ord_rhs_infty : (Place.infty k).ord A.rhs = 0 := by
  rw [rhs_def, (Place.infty k).ord_div (RatFunc.algebraMap_ne_zero A.f_ne_zero)
    (RatFunc.algebraMap_ne_zero A.denomPoly_ne_zero)]
  simp only [Place.ord_infty, RatFunc.intDegree_polynomial, A.hf_deg, A.natDegree_denomPoly,
    sub_self]

theorem rhs_mem_integers_infty : A.rhs ∈ (Place.infty k).integers :=
  (Place.infty k).mem_integers_iff_ord_nonneg.mpr (by rw [A.ord_rhs_infty])

theorem ord_rhs_nonneg_of_ne {P : Place k (RatFunc k)}
    (hP : ∀ i : Fin A.r, P ≠ A.branchPlaceRatFunc i) : 0 ≤ P.ord A.rhs := by
  by_cases hinf : P = Place.infty k
  · rw [hinf, A.ord_rhs_infty]
  · rw [rhs_def, P.ord_div (RatFunc.algebraMap_ne_zero A.f_ne_zero)
      (RatFunc.algebraMap_ne_zero A.denomPoly_ne_zero), denomPoly_def,
      A.ord_ne_prod_X_sub_C_pow A.l hinf hP, sub_zero]
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl hinf
    · rw [Place.ord_adicOfIrreducible_algebraMap]
      exact Int.natCast_nonneg _

theorem rhs_mem_integers_of_ne {P : Place k (RatFunc k)}
    (hP : ∀ i : Fin A.r, P ≠ A.branchPlaceRatFunc i) : A.rhs ∈ P.integers :=
  P.mem_integers_iff_ord_nonneg.mpr (A.ord_rhs_nonneg_of_ne hP)

theorem rhs_ne_pow_sub_self : ∀ w : RatFunc k, w ^ A.p - w ≠ A.rhs := by
  let _ := A.hp
  let _ := A.charP_ratFunc
  let i₀ : Fin A.r := ⟨0, A.hr⟩
  refine TauCeti.ne_pow_sub_self_of_exists_reduced_artinSchreier_pole
    (v := (A.branchPlaceRatFunc i₀).valuation) A.p ⟨0, ?_, ?_⟩
  · rw [zero_pow A.hp.out.ne_zero, sub_zero, sub_zero, Place.ord_valuation,
      A.ord_rhs_branchPlaceRatFunc i₀]
    exact neg_lt_zero.mpr (Nat.cast_pos.mpr (A.hl_pos i₀))
  · rw [zero_pow A.hp.out.ne_zero, sub_zero, sub_zero, Place.ord_valuation,
      A.ord_rhs_branchPlaceRatFunc i₀, dvd_neg]
    exact_mod_cast A.hl_coprime i₀

theorem isSplittingField :
    Polynomial.IsSplittingField (RatFunc k) F (X ^ A.p - X - C A.rhs) := by
  let _ := A.hp
  let _ := A.charP_ratFunc
  exact ArtinSchreier.isSplittingField A.y_pow_sub_self A.hgen

include A in
theorem finiteDimensional : FiniteDimensional (RatFunc k) F := by
  let _ := A.isSplittingField
  exact Polynomial.IsSplittingField.finiteDimensional F (X ^ A.p - X - C A.rhs)

include A in
theorem isIntegral : Algebra.IsIntegral (RatFunc k) F :=
  let _ := A.finiteDimensional
  inferInstance

theorem finrank_eq : Module.finrank (RatFunc k) F = A.p := by
  let _ := A.hp
  let _ := A.charP_ratFunc
  exact ArtinSchreier.finrank_eq A.y_pow_sub_self A.hgen A.rhs_ne_pow_sub_self

include A in
theorem finiteDimensional_adjoin_x : FiniteDimensional k⟮A.x⟯ F := by
  let _ := A.finiteDimensional
  have hpos : 0 < Module.finrank k⟮A.x⟯ F := by
    rw [A.x_def, TauCeti.finrank_adjoin_algebraMap_X]
    exact Module.finrank_pos
  exact Module.finite_of_finrank_pos hpos

include A in
theorem isGalois : IsGalois (RatFunc k) F := by
  let _ := A.hp
  let _ := A.charP_ratFunc
  exact ArtinSchreier.isGalois A.y_pow_sub_self A.hgen

include A in
theorem isSeparable : Algebra.IsSeparable (RatFunc k) F := by
  let _ := A.isGalois
  exact IsGalois.to_isSeparable

include A in
theorem isFunctionField : IsFunctionField k F := by
  let _ := A.finiteDimensional
  exact (IsFunctionField.ratFunc k).finite_extension

include A in
theorem isIntegrallyClosedIn : IsIntegrallyClosedIn k F := by
  let _ := A.hp
  let _ := A.charP_ratFunc
  let i₀ : Fin A.r := ⟨0, A.hr⟩
  refine TauCeti.isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole
    (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc A.p A.hgen A.y_pow_sub_self
    (A.branchPlaceRatFunc i₀) ⟨0, ?_, ?_⟩
  · rw [zero_pow A.hp.out.ne_zero, sub_zero, sub_zero, A.ord_rhs_branchPlaceRatFunc i₀]
    exact neg_lt_zero.mpr (Nat.cast_pos.mpr (A.hl_pos i₀))
  · rw [zero_pow A.hp.out.ne_zero, sub_zero, sub_zero, A.ord_rhs_branchPlaceRatFunc i₀, dvd_neg]
    exact_mod_cast A.hl_coprime i₀

theorem isSeparable_adjoin_x : Algebra.IsSeparable k⟮A.x⟯ F := by
  let _ := A.isSeparable
  rw [A.x_def]
  exact TauCeti.isSeparable_adjoin_algebraMap_X_iff.mpr A.isSeparable

end ArtinSchreierCover

end Cover

section RamificationAndDivisors

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (A : ArtinSchreierCover k F)

namespace ArtinSchreierCover

/-- Unique place `P_i` of `F` lying above `x = ρ_i`. -/
noncomputable def branchPlace (i : Fin A.r) : Place k F :=
  let _ := A.finiteDimensional
  (Place.restrict_surjective_of_finiteDimensional (k := k) (F := RatFunc k) (k' := k)
    (F' := F) (IsFunctionField.ratFunc k) A.isFunctionField (A.branchPlaceRatFunc i)).choose

theorem branchPlace_restrict [Algebra.IsIntegral (RatFunc k) F] (i : Fin A.r) :
    (A.branchPlace i).restrict k (RatFunc k) = A.branchPlaceRatFunc i :=
  let _ := A.finiteDimensional
  (Place.restrict_surjective_of_finiteDimensional (k := k) (F := RatFunc k) (k' := k)
    (F' := F) (IsFunctionField.ratFunc k) A.isFunctionField
    (A.branchPlaceRatFunc i)).choose_spec

theorem branchPlace_injective : Function.Injective A.branchPlace := by
  let _ := A.isIntegral
  intro i j hij
  apply A.branchPlaceRatFunc_injective
  rw [← A.branchPlace_restrict i, ← A.branchPlace_restrict j, hij]

private lemma branchPlace_pole_aux [Algebra.IsIntegral (RatFunc k) F] (i : Fin A.r) :
    ((A.branchPlace i).restrict k (RatFunc k)).ord A.rhs < 0 ∧
      Int.gcd A.p (((A.branchPlace i).restrict k (RatFunc k)).ord A.rhs) = 1 := by
  rw [A.branchPlace_restrict i, A.ord_rhs_branchPlaceRatFunc i]
  refine ⟨neg_lt_zero.mpr (Nat.cast_pos.mpr (A.hl_pos i)), ?_⟩
  refine Int.isCoprime_iff_gcd_eq_one.mp
    ((Nat.prime_iff_prime_int.mp A.hp.out).coprime_iff_not_dvd.mpr ?_)
  rw [dvd_neg]
  exact_mod_cast A.hl_coprime i

theorem isTotallyRamified_branchPlace (i : Fin A.r) :
    Place.IsTotallyRamified (RatFunc k) (A.branchPlace i) := by
  let _ := A.isIntegral
  have h := A.branchPlace_pole_aux i
  exact Place.isTotallyRamified_of_pow_sub_self_eq_of_gcd_ord_eq_one k (RatFunc k)
    A.hp.out.one_lt A.hgen A.y_pow_sub_self h.1 h.2

theorem ramificationIdx_branchPlace (i : Fin A.r) :
    Place.ramificationIdx (RatFunc k) (A.branchPlace i) = A.p := by
  let _ := A.isIntegral
  have h := A.branchPlace_pole_aux i
  exact Place.ramificationIdx_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k (RatFunc k)
    A.hp.out.one_lt A.hgen A.y_pow_sub_self h.1 h.2

theorem restrict_eq_branchPlaceRatFunc_iff [Algebra.IsIntegral (RatFunc k) F]
    {Q : Place k F} {i : Fin A.r} :
    Q.restrict k (RatFunc k) = A.branchPlaceRatFunc i ↔ Q = A.branchPlace i := by
  let _ := A.finiteDimensional
  constructor
  · intro hQ
    exact Place.eq_of_isTotallyRamified k (RatFunc k) (A.isTotallyRamified_branchPlace i)
      (hQ.trans (A.branchPlace_restrict i).symm)
  · rintro rfl
    exact A.branchPlace_restrict i

theorem differentExponent_branchPlace [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] (i : Fin A.r) :
    Place.differentExponent k (RatFunc k) (A.branchPlace i) = (A.p - 1) * (A.l i + 1) := by
  let _ := A.hp
  let _ := A.charP_ratFunc
  have hord : ((A.branchPlace i).restrict k (RatFunc k)).ord A.rhs = -(A.l i : ℤ) := by
    rw [A.branchPlace_restrict i, A.ord_rhs_branchPlaceRatFunc i]
  have hndvd : ¬ (A.p : ℤ) ∣ ((A.branchPlace i).restrict k (RatFunc k)).ord A.rhs := by
    rw [hord, dvd_neg]
    exact_mod_cast A.hl_coprime i
  exact Place.differentExponent_eq_of_pow_sub_self_eq_of_ord_eq_neg k (RatFunc k)
    (IsFunctionField.ratFunc k) A.isFunctionField A.p (A.l i) A.hgen A.y_pow_sub_self
    hord hndvd

theorem degree_branchPlace (i : Fin A.r) : (A.branchPlace i).degree = 1 := by
  let _ := A.finiteDimensional
  let _ := A.isIntegral
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := k) (F := RatFunc k)
    (A.branchPlace i), A.branchPlace_restrict i, A.branchPlaceRatFunc_def i,
    Place.degree_adicOfIrreducible_X_sub_C,
    Place.relativeDegree_eq_one_of_isTotallyRamified k (RatFunc k)
      (A.isTotallyRamified_branchPlace i), mul_one]

theorem ord_y_branchPlace (i : Fin A.r) : (A.branchPlace i).ord A.y = -(A.l i : ℤ) := by
  let _ := A.isIntegral
  have h := A.branchPlace_pole_aux i
  rw [Place.ord_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k (RatFunc k)
    A.hp.out.one_lt A.hgen A.y_pow_sub_self h.1 h.2,
    A.branchPlace_restrict i, A.ord_rhs_branchPlaceRatFunc i]

theorem ord_yPowSubOne_branchPlace (i : Fin A.r) :
    (A.branchPlace i).ord (A.y ^ (A.p - 1) - 1) = -(((A.p - 1 : ℕ) * A.l i : ℕ) : ℤ) := by
  let _ := A.isIntegral
  have hprod := congrArg (A.branchPlace i).ord A.y_mul_y_pow_sub_one_eq_rhs
  rw [(A.branchPlace i).ord_mul A.y_ne_zero A.yPowSubOne_ne_zero,
    Place.ord_algebraMap_restrict k (RatFunc k), A.ramificationIdx_branchPlace i,
    A.branchPlace_restrict i, A.ord_rhs_branchPlaceRatFunc i, A.ord_y_branchPlace i] at hprod
  have hp1 : 1 ≤ A.p := by have := A.hp3; omega
  push_cast [hp1]
  linarith

theorem ramificationIdx_eq_one_of_ne {Q : Place k F} (hQ : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    Place.ramificationIdx (RatFunc k) Q = 1 := by
  let _ := A.hp
  let _ := A.charP_ratFunc
  let _ := A.finiteDimensional
  let _ := A.isIntegral
  let _ := A.isSeparable
  exact Place.ramificationIdx_eq_one_of_pow_sub_self_eq_of_mem_integers k (RatFunc k) A.p
    A.hgen A.y_pow_sub_self
    (A.rhs_mem_integers_of_ne fun i h ↦ hQ i (A.restrict_eq_branchPlaceRatFunc_iff.mp h))

theorem differentExponent_eq_zero_of_ne [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] {Q : Place k F}
    (hQ : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    Place.differentExponent k (RatFunc k) Q = 0 := by
  let _ := A.hp
  let _ := A.charP_ratFunc
  exact Place.differentExponent_eq_zero_of_pow_sub_self_eq_of_mem_integers k (RatFunc k) A.p
    A.hgen A.y_pow_sub_self
    (A.rhs_mem_integers_of_ne fun i h ↦ hQ i (A.restrict_eq_branchPlaceRatFunc_iff.mp h))

theorem ord_y_nonneg_of_ne {Q : Place k F} (hQ : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    0 ≤ Q.ord A.y := by
  let _ := A.isIntegral
  by_contra! hyneg
  have hp1 : 1 < A.p := A.hp.out.one_lt
  have hpow : Q.ord (A.y ^ A.p) < Q.ord (-A.y) := by
    rw [Q.ord_pow, Q.ord_neg]
    nlinarith
  have hsub : Q.ord (A.y ^ A.p - A.y) = Q.ord (A.y ^ A.p) := by
    rw [sub_eq_add_neg, Q.ord_add_eq_min_of_ord_ne (pow_ne_zero _ A.y_ne_zero)
      (neg_ne_zero.mpr A.y_ne_zero) (ne_of_lt hpow), min_eq_left (le_of_lt hpow)]
  have hrhs : algebraMap (RatFunc k) F A.rhs ∈ Q.integers :=
    (Place.mem_integers_restrict_iff k (RatFunc k) Q A.rhs).mp
      (A.rhs_mem_integers_of_ne fun i h ↦ hQ i (A.restrict_eq_branchPlaceRatFunc_iff.mp h))
  rw [← A.y_pow_sub_self, Q.mem_integers_iff_ord_nonneg, hsub, Q.ord_pow] at hrhs
  nlinarith

theorem ord_yPowSubOne_nonneg_of_ne {Q : Place k F} (hQ : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    0 ≤ Q.ord (A.y ^ (A.p - 1) - 1) :=
  Q.mem_integers_iff_ord_nonneg.mp
    (sub_mem (pow_mem (Q.mem_integers_iff_ord_nonneg.mpr (A.ord_y_nonneg_of_ne hQ)) _)
      Q.integers.one_mem)

theorem ne_branchPlace_of_restrict_eq_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) (i : Fin A.r) : Q ≠ A.branchPlace i := by
  intro h
  rw [h, A.branchPlace_restrict i] at hQ
  exact A.branchPlaceRatFunc_ne_infty i hQ

theorem ord_y_eq_zero_of_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) : Q.ord A.y = 0 := by
  have hne := A.ne_branchPlace_of_restrict_eq_infty hQ
  have hy := A.ord_y_nonneg_of_ne hne
  have hyp := A.ord_yPowSubOne_nonneg_of_ne hne
  have hprod := congrArg Q.ord A.y_mul_y_pow_sub_one_eq_rhs
  rw [Q.ord_mul A.y_ne_zero A.yPowSubOne_ne_zero, Place.ord_algebraMap_restrict k (RatFunc k),
    hQ, A.ord_rhs_infty, mul_zero] at hprod
  omega

theorem ord_yPowSubOne_eq_zero_of_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    Q.ord (A.y ^ (A.p - 1) - 1) = 0 := by
  have hne := A.ne_branchPlace_of_restrict_eq_infty hQ
  have hy := A.ord_y_nonneg_of_ne hne
  have hyp := A.ord_yPowSubOne_nonneg_of_ne hne
  have hprod := congrArg Q.ord A.y_mul_y_pow_sub_one_eq_rhs
  rw [Q.ord_mul A.y_ne_zero A.yPowSubOne_ne_zero, Place.ord_algebraMap_restrict k (RatFunc k),
    hQ, A.ord_rhs_infty, mul_zero] at hprod
  omega

/-- Finite fibre of places of `F` lying above a place `P` of `k(x)`. -/
noncomputable def fiberFinset (P : Place k (RatFunc k)) : Finset (Place k F) := by
  classical
  have _ := A.finiteDimensional
  have _ := A.isIntegral
  exact (Place.finite_setOf_restrict_eq (k := k) (F := RatFunc k) (k' := k) (F' := F) P).toFinset

@[simp]
theorem mem_fiberFinset_iff [Algebra.IsIntegral (RatFunc k) F]
    (P : Place k (RatFunc k)) (Q : Place k F) :
    Q ∈ A.fiberFinset P ↔ Q.restrict k (RatFunc k) = P := by
  rw [fiberFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem card_restrict_eq_of_ne [IsAlgClosed k] [FiniteDimensional (RatFunc k) F]
    {P : Place k (RatFunc k)} (hP : ∀ i : Fin A.r, P ≠ A.branchPlaceRatFunc i) :
    (Place.finite_setOf_restrict_eq (k := k) (F := RatFunc k) (k' := k)
      (F' := F) P).toFinset.card = A.p := by
  classical
  let _ := A.isSeparable
  let s := (Place.finite_setOf_restrict_eq (k := k) (F := RatFunc k) (k' := k)
    (F' := F) P).toFinset
  have hs : ∀ Q : Place k F, Q ∈ s ↔ Q.restrict k (RatFunc k) = P := fun Q ↦ by simp [s]
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable
    k (RatFunc k) P hs
  have hterm : ∀ Q ∈ s, Place.ramificationIdx (RatFunc k) Q *
      Place.relativeDegree k (RatFunc k) Q = 1 := fun Q hQ ↦ by
    have hQres : Q.restrict k (RatFunc k) = P := (hs Q).mp hQ
    have hne : ∀ i, Q ≠ A.branchPlace i := fun i h ↦
      hP i (hQres ▸ A.restrict_eq_branchPlaceRatFunc_iff.mpr h)
    have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree (k := k) (F := RatFunc k) Q
    rw [Q.degree_eq_one_of_isAlgClosed_of_isFunctionField A.isFunctionField,
      (Q.restrict k (RatFunc k)).degree_eq_one_of_isAlgClosed_of_isFunctionField
        (IsFunctionField.ratFunc k), one_mul] at hdeg
    rw [A.ramificationIdx_eq_one_of_ne hne, ← hdeg, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one, A.finrank_eq] at hsum
  exact hsum

theorem card_restrict_infty_eq [IsAlgClosed k] [FiniteDimensional (RatFunc k) F] :
    (Place.finite_setOf_restrict_eq (k := k) (F := RatFunc k) (k' := k)
      (F' := F) (Place.infty k)).toFinset.card = A.p :=
  A.card_restrict_eq_of_ne fun i h ↦ (A.branchPlaceRatFunc_ne_infty i) h.symm

theorem card_fiberFinset_infty [IsAlgClosed k] :
    (A.fiberFinset (Place.infty k)).card = A.p := by
  let _ := A.finiteDimensional
  simpa [fiberFinset] using A.card_restrict_infty_eq

theorem card_fiberFinset_zero [IsAlgClosed k] :
    (A.fiberFinset (Place.adicOfIrreducible (irreducible_X (R := k)))).card = A.gZero := by
  classical
  let _ := A.finiteDimensional
  let _ := A.isIntegral
  have hX : Place.adicOfIrreducible (irreducible_X (R := k)) =
      Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) := by
    rw [Place.adicOfIrreducible_eq_adicOfIrreducible_iff, C_0, sub_zero]
  rw [A.gZero_def]
  split_ifs with h0
  · obtain ⟨i, hi⟩ := h0
    have heq : A.fiberFinset (Place.adicOfIrreducible (irreducible_X (R := k))) =
        {A.branchPlace i} := by
      ext Q
      rw [A.mem_fiberFinset_iff, Finset.mem_singleton, hX, ← hi, ← A.branchPlaceRatFunc_def i,
        A.restrict_eq_branchPlaceRatFunc_iff]
    rw [heq, Finset.card_singleton]
  · simpa [fiberFinset] using A.card_restrict_eq_of_ne fun i hi ↦ h0 ⟨i, by
      have hP : Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) = A.branchPlaceRatFunc i :=
        hX.symm.trans hi
      rw [branchPlaceRatFunc_def] at hP
      exact (Place.adicOfIrreducible_X_sub_C_injective hP).symm⟩

theorem ramificationIdx_zero_eq [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))) :
    Place.ramificationIdx (RatFunc k) Q = A.eZero := by
  classical
  rw [A.eZero_def]
  have hX : Place.adicOfIrreducible (irreducible_X (R := k)) =
      Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) := by
    rw [Place.adicOfIrreducible_eq_adicOfIrreducible_iff, C_0, sub_zero]
  split_ifs with h0
  · obtain ⟨i, hi⟩ := h0
    have hQbr : Q = A.branchPlace i := by
      rw [← A.restrict_eq_branchPlaceRatFunc_iff, hQ, hX, branchPlaceRatFunc_def, hi]
    rw [hQbr, A.ramificationIdx_branchPlace i]
  · refine A.ramificationIdx_eq_one_of_ne fun i hQi ↦ h0 ⟨i, ?_⟩
    have hP : Place.adicOfIrreducible (irreducible_X_sub_C (0 : k)) = A.branchPlaceRatFunc i :=
      hX.symm.trans (hQ.symm.trans (A.restrict_eq_branchPlaceRatFunc_iff.mpr hQi))
    rw [branchPlaceRatFunc_def] at hP
    exact (Place.adicOfIrreducible_X_sub_C_injective hP).symm

theorem ord_x_of_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) : Q.ord A.x = -1 := by
  rw [A.x_def, Place.ord_algebraMap_restrict k (RatFunc k), hQ,
    A.ramificationIdx_eq_one_of_ne (A.ne_branchPlace_of_restrict_eq_infty hQ),
    Place.ord_infty, RatFunc.intDegree_X]
  ring

theorem ord_x_of_zero [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))) :
    Q.ord A.x = A.eZero := by
  rw [A.x_def, Place.ord_algebraMap_restrict k (RatFunc k), hQ, A.ramificationIdx_zero_eq hQ,
    Place.ord_adicOfIrreducible_X_self, mul_one]

theorem ord_x_of_ne [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQ0 : Q.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k))) :
    Q.ord A.x = 0 := by
  rw [A.x_def, Place.ord_algebraMap_restrict k (RatFunc k),
    Place.ord_X_eq_zero_of_ne hQ0 hQinf, mul_zero]

theorem x_mem_integers_iff [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F} :
    A.x ∈ Q.integers ↔ Q.restrict k (RatFunc k) ≠ Place.infty k := by
  rw [A.x_def, ← Place.mem_integers_restrict_iff k (RatFunc k) Q RatFunc.X,
    ne_eq, ← Place.X_notMem_integers_iff_eq_infty, not_not]

theorem x_inv_mem_integers_iff [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F} :
    A.x⁻¹ ∈ Q.integers ↔
      Q.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k)) := by
  rw [Q.mem_integers_iff_ord_nonneg, Q.ord_inv]
  by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
  · simp [A.ord_x_of_infty hinf, hinf, (Place.adicOfIrreducible_ne_infty _).symm]
  · by_cases h0 : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))
    · rw [A.ord_x_of_zero h0]
      simp [h0, A.eZero_pos.ne']
    · simp [A.ord_x_of_ne hinf h0, h0]

theorem ord_denomPoly_branchPlace (i : Fin A.r) :
    (A.branchPlace i).ord (Polynomial.aeval A.x A.denomPoly) = A.p * A.l i := by
  let _ := A.isIntegral
  rw [A.aeval_x_eq_algebraMap, denomPoly_def, Place.ord_algebraMap_restrict k (RatFunc k),
    A.ramificationIdx_branchPlace i, A.branchPlace_restrict i,
    A.ord_branchPlaceRatFunc_prod_X_sub_C_pow A.l i]

theorem ord_denomPoly_of_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    Q.ord (Polynomial.aeval A.x A.denomPoly) = -(∑ i : Fin A.r, (A.l i : ℤ)) := by
  rw [A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k), hQ,
    A.ramificationIdx_eq_one_of_ne (A.ne_branchPlace_of_restrict_eq_infty hQ),
    Place.ord_infty, RatFunc.intDegree_polynomial, A.natDegree_denomPoly]
  simp

theorem ord_denomPoly_of_ne [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k)
    (hQbr : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    Q.ord (Polynomial.aeval A.x A.denomPoly) = 0 := by
  rw [A.aeval_x_eq_algebraMap, denomPoly_def, Place.ord_algebraMap_restrict k (RatFunc k),
    A.ord_ne_prod_X_sub_C_pow A.l hQinf fun i h ↦
      hQbr i (A.restrict_eq_branchPlaceRatFunc_iff.mp h), mul_zero]

theorem ord_f_branchPlace (i : Fin A.r) :
    (A.branchPlace i).ord (Polynomial.aeval A.x A.f) = 0 := by
  let _ := A.isIntegral
  rw [A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k),
    A.branchPlace_restrict i, branchPlaceRatFunc_def,
    ord_adicOfIrreducible_eq_zero_of_not_dvd (irreducible_X_sub_C (A.ρ i))
      fun hd ↦ A.hf_eval i (Polynomial.dvd_iff_isRoot.mp hd), mul_zero]

theorem ord_f_of_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) :
    Q.ord (Polynomial.aeval A.x A.f) = -(∑ i : Fin A.r, (A.l i : ℤ)) := by
  rw [A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k), hQ,
    A.ramificationIdx_eq_one_of_ne (A.ne_branchPlace_of_restrict_eq_infty hQ),
    Place.ord_infty, RatFunc.intDegree_polynomial, A.hf_deg]
  simp

theorem ord_f_of_zero [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQ : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))) :
    Q.ord (Polynomial.aeval A.x A.f) = 0 := by
  rw [A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k), hQ,
    ord_adicOfIrreducible_eq_zero_of_not_dvd (irreducible_X (R := k))
      fun hd ↦ A.hf_zero (by simpa [Polynomial.X_dvd_iff, ← Polynomial.coeff_zero_eq_eval_zero]
        using hd), mul_zero]

theorem ord_f_nonneg_of_ne_infty [Algebra.IsIntegral (RatFunc k) F] {Q : Place k F}
    (hQinf : Q.restrict k (RatFunc k) ≠ Place.infty k) :
    0 ≤ Q.ord (Polynomial.aeval A.x A.f) := by
  rw [A.aeval_x_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k)]
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (Q.restrict k (RatFunc k)) with
    h | ⟨q, hq, hqeq⟩
  · exact absurd h hQinf
  · rw [hqeq, Place.ord_adicOfIrreducible_algebraMap]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem coeff_sum_zsmul_branchPlace_self (c : Fin A.r → ℤ) (i : Fin A.r) :
    (∑ j : Fin A.r, c j • WeilDivisor.ofPoint (A.branchPlace j)).coeff (A.branchPlace i) =
      c i := by
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · change (c i • WeilDivisor.ofPoint (A.branchPlace i)).coeff (A.branchPlace i) = c i
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
  · intro j _ hji
    change (c j • WeilDivisor.ofPoint (A.branchPlace j)).coeff (A.branchPlace i) = 0
    rw [WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hji (A.branchPlace_injective h).symm), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem coeff_sum_zsmul_branchPlace_of_ne (c : Fin A.r → ℤ) {Q : Place k F}
    (hQ : ∀ i : Fin A.r, Q ≠ A.branchPlace i) :
    (∑ j : Fin A.r, c j • WeilDivisor.ofPoint (A.branchPlace j)).coeff Q = 0 := by
  rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change (c j • WeilDivisor.ofPoint (A.branchPlace j)).coeff Q = 0
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ j), mul_zero]

/-- Explicit principal divisor `(x) = e₀ ∑_{P ∣ 0} P - ∑_{P ∣ ∞} P` (§3.1 L643). -/
theorem principal_x_eq :
    Divisor.principal A.isFunctionField (Units.mk0 A.x A.x_ne_zero) =
      (A.eZero : ℤ) • (∑ P ∈ A.fiberFinset (Place.adicOfIrreducible (irreducible_X (R := k))),
          WeilDivisor.ofPoint P) -
        ∑ P ∈ A.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  classical
  let _ := A.isIntegral
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sum_ofPoint, WeilDivisor.coeff_sum_ofPoint]
  simp only [A.mem_fiberFinset_iff]
  by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
  · simp [A.ord_x_of_infty hinf, hinf,
      (Place.adicOfIrreducible_ne_infty (irreducible_X (R := k))).symm]
  · by_cases h0 : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))
    · simp [A.ord_x_of_zero h0, h0]
    · simp [A.ord_x_of_ne hinf h0, h0, hinf]

/-- Explicit pole divisor `(y)_∞ = ∑_i l_i P_i` (§3.1 L644). -/
theorem poles_y_eq :
    Divisor.poles A.isFunctionField (Units.mk0 A.y A.y_ne_zero) =
      ∑ i : Fin A.r, (A.l i : ℤ) • WeilDivisor.ofPoint (A.branchPlace i) := by
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_poles, Units.val_mk0]
  by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hbr
    rw [A.ord_y_branchPlace i, neg_neg, max_eq_left (Int.natCast_nonneg _),
      A.coeff_sum_zsmul_branchPlace_self]
  · push Not at hbr
    rw [max_eq_right (neg_nonpos.mpr (A.ord_y_nonneg_of_ne hbr)),
      A.coeff_sum_zsmul_branchPlace_of_ne _ hbr]

/-- Explicit principal divisor `(y) = (y)₀ - ∑_i l_i P_i` (§3.1 L644). -/
theorem principal_y_eq :
    Divisor.principal A.isFunctionField (Units.mk0 A.y A.y_ne_zero) =
      Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) -
        ∑ i : Fin A.r, (A.l i : ℤ) • WeilDivisor.ofPoint (A.branchPlace i) := by
  rw [← Divisor.zeros_sub_poles, A.poles_y_eq]

/-- Explicit principal divisor of `∏ (x - ρ_i)^{l_i}` (§3.1 L648). -/
theorem principal_denomPoly_eq :
    Divisor.principal A.isFunctionField
        (Units.mk0 (Polynomial.aeval A.x A.denomPoly) A.aeval_denomPoly_ne_zero) =
      (A.p : ℤ) • (∑ i : Fin A.r, (A.l i : ℤ) • WeilDivisor.ofPoint (A.branchPlace i)) -
        (∑ i : Fin A.r, (A.l i : ℤ)) •
          ∑ P ∈ A.fiberFinset (Place.infty k), WeilDivisor.ofPoint P := by
  classical
  let _ := A.isIntegral
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sum_ofPoint]
  simp only [A.mem_fiberFinset_iff]
  by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hbr
    have hne : (A.branchPlace i).restrict k (RatFunc k) ≠ Place.infty k := by
      rw [A.branchPlace_restrict i]
      exact A.branchPlaceRatFunc_ne_infty i
    rw [A.ord_denomPoly_branchPlace i, A.coeff_sum_zsmul_branchPlace_self]
    simp only [hne, ↓reduceIte, mul_zero, sub_zero]
  · push Not at hbr
    rw [A.coeff_sum_zsmul_branchPlace_of_ne _ hbr, mul_zero, zero_sub]
    by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
    · simp [A.ord_denomPoly_of_infty hinf, hinf]
    · simp [A.ord_denomPoly_of_ne hinf hbr, hinf]

/-- **Erratum #2 sharp repair**: `(f(x))₀ = (y)₀ + (y^{p-1} - 1)₀` in `Divisor k F`. -/
theorem zeros_f_eq_zeros_y_add_zeros_yPowSubOne :
    Divisor.zeros A.isFunctionField
        (Units.mk0 (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) A.f))
          A.algebraMap_f_ne_zero) =
      Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) +
        Divisor.zeros A.isFunctionField
          (Units.mk0 (A.y ^ (A.p - 1) - 1) A.yPowSubOne_ne_zero) := by
  let _ := A.isIntegral
  ext Q
  simp only [WeilDivisor.coeff_add, Divisor.coeff_zeros, Units.val_mk0, ← A.aeval_x_eq_algebraMap]
  by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hbr
    have hy : (A.branchPlace i).ord A.y ≤ 0 := by rw [A.ord_y_branchPlace i]; omega
    have hyp : (A.branchPlace i).ord (A.y ^ (A.p - 1) - 1) ≤ 0 := by
      rw [A.ord_yPowSubOne_branchPlace i]; omega
    rw [A.ord_f_branchPlace i, max_eq_right hy, max_eq_right hyp]
    simp
  · push Not at hbr
    by_cases hinf : Q.restrict k (RatFunc k) = Place.infty k
    · have hf : Q.ord (Polynomial.aeval A.x A.f) ≤ 0 := by
        rw [A.ord_f_of_infty hinf]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _)
      rw [A.ord_y_eq_zero_of_infty hinf, A.ord_yPowSubOne_eq_zero_of_infty hinf, max_eq_right hf]
      simp
    · have hy := A.ord_y_nonneg_of_ne hbr
      have hyp := A.ord_yPowSubOne_nonneg_of_ne hbr
      have heq : Q.ord A.y + Q.ord (A.y ^ (A.p - 1) - 1) =
          Q.ord (Polynomial.aeval A.x A.f) := by
        have h1 := congrArg Q.ord A.y_mul_y_pow_sub_one_eq_rhs
        rw [Q.ord_mul A.y_ne_zero A.yPowSubOne_ne_zero, A.rhs_def, map_div₀,
          ← A.aeval_x_eq_algebraMap, ← A.aeval_x_eq_algebraMap,
          Q.ord_div A.aeval_f_ne_zero A.aeval_denomPoly_ne_zero,
          A.ord_denomPoly_of_ne hinf hbr, sub_zero] at h1
        exact h1
      rw [max_eq_left hy, max_eq_left hyp,
        max_eq_left (by omega : 0 ≤ Q.ord (Polynomial.aeval A.x A.f)), heq]

theorem zeros_f_aeval_eq_zeros_y_add_zeros_yPowSubOne :
    Divisor.zeros A.isFunctionField (Units.mk0 (Polynomial.aeval A.x A.f) A.aeval_f_ne_zero) =
      Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) +
        Divisor.zeros A.isFunctionField
          (Units.mk0 (A.y ^ (A.p - 1) - 1) A.yPowSubOne_ne_zero) := by
  convert A.zeros_f_eq_zeros_y_add_zeros_yPowSubOne using 2
  exact Units.ext (A.aeval_x_eq_algebraMap A.f)

theorem poles_yPowSubOne_eq :
    Divisor.poles A.isFunctionField (Units.mk0 (A.y ^ (A.p - 1) - 1) A.yPowSubOne_ne_zero) =
      ∑ i : Fin A.r, (((A.p - 1) * A.l i : ℕ) : ℤ) • WeilDivisor.ofPoint (A.branchPlace i) := by
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_poles, Units.val_mk0]
  by_cases hbr : ∃ i : Fin A.r, Q = A.branchPlace i
  · obtain ⟨i, rfl⟩ := hbr
    rw [A.ord_yPowSubOne_branchPlace i, neg_neg, max_eq_left (Int.natCast_nonneg _),
      A.coeff_sum_zsmul_branchPlace_self]
  · push Not at hbr
    rw [max_eq_right (neg_nonpos.mpr (A.ord_yPowSubOne_nonneg_of_ne hbr)),
      A.coeff_sum_zsmul_branchPlace_of_ne _ hbr]

/-- Explicit principal divisor `(y^{p-1} - 1) = (y^{p-1} - 1)₀ - (p - 1) ∑_i l_i P_i`
(§3.1 L649). -/
theorem principal_yPowSubOne_eq :
    Divisor.principal A.isFunctionField
        (Units.mk0 (A.y ^ (A.p - 1) - 1) A.yPowSubOne_ne_zero) =
      Divisor.zeros A.isFunctionField
          (Units.mk0 (A.y ^ (A.p - 1) - 1) A.yPowSubOne_ne_zero) -
        ((A.p - 1 : ℕ) : ℤ) •
          ∑ i : Fin A.r, (A.l i : ℤ) • WeilDivisor.ofPoint (A.branchPlace i) := by
  rw [← Divisor.zeros_sub_poles, A.poles_yPowSubOne_eq, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← Nat.cast_mul]

theorem zeros_yPowSubOne_ne_zero :
    Divisor.zeros A.isFunctionField
        (Units.mk0 (A.y ^ (A.p - 1) - 1) A.yPowSubOne_ne_zero) ≠ 0 := by
  intro h0
  have hdeg := congrArg Divisor.degree h0
  rw [Divisor.degree_zeros_eq_degree_poles, A.poles_yPowSubOne_eq, map_sum,
    Divisor.degree_zero] at hdeg
  have hterm : ∀ i : Fin A.r,
      Divisor.degree ((((A.p - 1) * A.l i : ℕ) : ℤ) • WeilDivisor.ofPoint (A.branchPlace i)) =
        (((A.p - 1) * A.l i : ℕ) : ℤ) := fun i ↦ by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, A.degree_branchPlace i, Nat.cast_one,
      mul_one]
  simp_rw [hterm] at hdeg
  have hpos : 0 < ∑ i : Fin A.r, (((A.p - 1) * A.l i : ℕ) : ℤ) :=
    Finset.sum_pos (fun i _ ↦ Int.natCast_pos.mpr (Nat.mul_pos (by have := A.hp3; omega)
      (A.hl_pos i))) ⟨⟨0, A.hr⟩, Finset.mem_univ _⟩
  omega

/-- **Erratum #2 refutation**: under all §3.1 assumptions of
`DeRhamCohomologyCyclicCovers-Part1.tex`, `(y)₀ ≠ (f(x))₀` (refuting L644, L646, L681). -/
theorem zeros_y_ne_zeros_f :
    Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) ≠
      Divisor.zeros A.isFunctionField
        (Units.mk0 (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) A.f))
          A.algebraMap_f_ne_zero) := by
  intro h
  rw [A.zeros_f_eq_zeros_y_add_zeros_yPowSubOne, eq_comm, add_eq_left] at h
  exact A.zeros_yPowSubOne_ne_zero h

theorem zeros_y_ne_zeros_aeval_f :
    Divisor.zeros A.isFunctionField (Units.mk0 A.y A.y_ne_zero) ≠
      Divisor.zeros A.isFunctionField
        (Units.mk0 (Polynomial.aeval A.x A.f) A.aeval_f_ne_zero) := by
  convert A.zeros_y_ne_zeros_f using 2
  exact Units.ext (A.aeval_x_eq_algebraMap A.f)

end ArtinSchreierCover

/-- Non-vacuity of `ArtinSchreierCover` over an algebraically closed field of char `3`. -/
theorem exists_artinSchreierCover :
    ∃ (k F : Type) (_ : Field k) (_ : Field F) (_ : Algebra k F)
      (_ : Algebra (RatFunc k) F) (_ : IsScalarTower k (RatFunc k) F) (_ : IsAlgClosed k),
      Nonempty (ArtinSchreierCover k F) := by
  let k := AlgebraicClosure (ZMod 3)
  let _ : CharP k 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) k).injective 3
  let u : RatFunc k :=
    algebraMap k[X] (RatFunc k) (X + 1) / algebraMap k[X] (RatFunc k) (X - 1)
  let P₁ : Place k (RatFunc k) := Place.adicOfIrreducible (irreducible_X_sub_C (1 : k))
  have hf1 : (X + 1 : k[X]).eval 1 ≠ 0 := by
    simp only [eval_add, eval_X, eval_one]
    have h2 : (1 + 1 : k) = (2 : ℕ) := by norm_num
    rw [h2, ne_eq, CharP.cast_eq_zero_iff k 3 2]
    decide
  have hord : P₁.ord u = -1 := by
    have hnum : (X + 1 : k[X]) = X + C 1 := by simp
    have hden : (X - 1 : k[X]) = X - C 1 := by simp
    rw [show u = algebraMap k[X] (RatFunc k) (X + C 1) / algebraMap k[X] (RatFunc k) (X - C 1)
        by rw [← hnum, ← hden],
      P₁.ord_div (RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 1))
        (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 1))]
    have ha : P₁.ord (algebraMap k[X] (RatFunc k) (X + C 1)) = 0 :=
      ArtinSchreierCover.ord_adicOfIrreducible_eq_zero_of_not_dvd (irreducible_X_sub_C (1 : k))
        fun h ↦ hf1 (by simpa [hnum] using Polynomial.dvd_iff_isRoot.mp h)
    have hb : P₁.ord (algebraMap k[X] (RatFunc k) (X - C 1)) = 1 := by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      exact Place.ord_adicOfIrreducible_X_sub_C_self (1 : k)
    omega
  have hu : ∀ w : RatFunc k, w ^ 3 - w ≠ u := by
    let _ : CharP (RatFunc k) 3 :=
      charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k (RatFunc k)) 3
    refine TauCeti.ne_pow_sub_self_of_exists_reduced_artinSchreier_pole
      (v := P₁.valuation) 3 ⟨0, ?_, ?_⟩ <;> simp [Place.ord_valuation, hord]
  have hirr : Fact (Irreducible (X ^ 3 - X - C u : (RatFunc k)[X])) :=
    ⟨TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C 3 hu⟩
  let F := AdjoinRoot (X ^ 3 - X - C u : (RatFunc k)[X])
  let y : F := AdjoinRoot.root (X ^ 3 - X - C u : (RatFunc k)[X])
  have hy : y ^ 3 - y = algebraMap (RatFunc k) F u := by
    have hr := AdjoinRoot.eval₂_root (X ^ 3 - X - C u : (RatFunc k)[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at hr
    exact sub_eq_zero.mp hr
  refine ⟨k, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨{
      p := 3, hp := ⟨by decide⟩, hchar := inferInstance, hp3 := le_rfl,
      r := 1, hr := one_pos, ρ := fun _ ↦ 1, hρ_inj := fun _ _ _ ↦ Subsingleton.elim _ _,
      l := fun _ ↦ 1, hl_pos := fun _ ↦ one_pos, hl_coprime := fun _ ↦ by decide,
      f := X + 1, hf_eval := fun _ ↦ hf1, hf_zero := by simp, hf_deg := by simp,
      y := y, hgen := IntermediateField.adjoin_root_eq_top _, hy := by simpa [u] using hy }⟩⟩

end RamificationAndDivisors

end Papers.arxiv_2511_19696
