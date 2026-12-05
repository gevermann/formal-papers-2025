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

public import PaperLib.FieldTheory.DifferentialGalois.UniversalExtension
public import PaperLib.FieldTheory.Transcendence.RationalFunctionField
public import PaperLib.RingTheory.Derivation.Simple
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.FieldTheory.RatFunc.Map

/-!
# Core Definitions for Differential System Internality (`arXiv:2509.02439`)

This module formalizes the foundational definitions and basic structural properties from the
introductory section of Partha Kumbhakar and Varadharaj Ravi Srinivasan, *A note on internality of
certain differential systems* (`arXiv:2509.02439`):

1. Embeddings of univariate rational functions `RatFunc K` into multivariate rational function
   fields `FractionRing (MvPolynomial (Fin n) K)` and the canonical encodings of scalar equations
   `x' = f(x)` (`ode1System`) and skew-exponential systems `x' = f(x), y' = g(x) y`
   (`skewExpSystem`).
2. Generic solutions over `K` inside a differential extension `U` (`IsGenericSolution`), together
   with their equivalence to `Algebra.trdeg K K(y₁, ..., yₙ) = n` and rational evaluation.
3. Almost internality (`IsAlmostInternalToConstants`) and internality (`IsInternalToConstants`) to
   the constant subfield `D_U.constantSubfield`.
4. Existence of generic solutions over any finitely generated differential intermediate field `M`
   inside a universal differential field extension `U` (`exists_genericSolution_over`).

## Main declarations

* `Papers.arxiv_2509_02439.ratFuncToMv`, `Papers.arxiv_2509_02439.mapODESystem`,
  `Papers.arxiv_2509_02439.ode1System`, `Papers.arxiv_2509_02439.skewExpSystem`
* `Papers.arxiv_2509_02439.algebraicIndependent_iff_trdeg_adjoin_eq`,
  `Papers.arxiv_2509_02439.algebraicIndependent_finTwo_iff`
* `Papers.arxiv_2509_02439.IsGenericSolution`,
  `Papers.arxiv_2509_02439.isGenericSolution_iff_trdeg_adjoin_eq`,
  `Papers.arxiv_2509_02439.isGenericSolution_ode1System_iff`,
  `Papers.arxiv_2509_02439.isGenericSolution_skewExpSystem_iff`
* `Papers.arxiv_2509_02439.IsAlmostInternalToConstants`,
  `Papers.arxiv_2509_02439.IsInternalToConstants`
* `Papers.arxiv_2509_02439.exists_genericSolution_over`

## Source correspondence

Corresponds to `PKVRS_IC.tex`:
* Lines 75–86: `IsGenericSolution`, `IsAlmostInternalToConstants`,
  `IsInternalToConstants`.
* Lines 90–96, line 121, and lines 178–185:
  `ode1System`, `skewExpSystem`.
* Footnote 2 (line 110): `exists_genericSolution_over`.

## Formalization Notes

None.
-/

public section

open scoped IntermediateField Polynomial

namespace Papers.arxiv_2509_02439

noncomputable section

section RationalSystemMaps

variable {K : Type*} [Field K]

private def polyToMvHom (n : ℕ) (i : Fin n) :
    K[X] →ₐ[K] FractionRing (MvPolynomial (Fin n) K) :=
  (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K))).comp (Polynomial.aeval (MvPolynomial.X i))

private lemma polyToMvHom_injective (n : ℕ) (i : Fin n) :
    Function.Injective (polyToMvHom (K := K) n i) := by
  intro p q hpq
  have hpq' : Polynomial.aeval (MvPolynomial.X i) p = Polynomial.aeval (MvPolynomial.X i) q :=
    IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) hpq
  let ev : MvPolynomial (Fin n) K →ₐ[K] K[X] :=
    MvPolynomial.aeval (fun j : Fin n ↦ if j = i then Polynomial.X else 0)
  have hev : ∀ r : K[X], ev (Polynomial.aeval (MvPolynomial.X i) r) = r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [ev]
  simpa [hev] using congrArg ev hpq'

/-- Embed the univariate rational function field `RatFunc K` into the `i`-th coordinate of
`FractionRing (MvPolynomial (Fin n) K)`. -/
def ratFuncToMv (n : ℕ) (i : Fin n) :
    RatFunc K →ₐ[K] FractionRing (MvPolynomial (Fin n) K) :=
  IsFractionRing.liftAlgHom (polyToMvHom_injective n i)

@[simp]
theorem ratFuncToMv_algebraMap (n : ℕ) (i : Fin n) (p : K[X]) :
    ratFuncToMv n i (algebraMap K[X] (RatFunc K) p) =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (Polynomial.aeval (MvPolynomial.X i) p) := by
  rw [ratFuncToMv, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

@[simp]
theorem ratFuncToMv_C (n : ℕ) (i : Fin n) (c : K) :
    ratFuncToMv n i (RatFunc.C c) =
      algebraMap K (FractionRing (MvPolynomial (Fin n) K)) c := by
  rw [← RatFunc.algebraMap_eq_C, AlgHom.commutes]

@[simp]
theorem ratFuncToMv_X (n : ℕ) (i : Fin n) :
    ratFuncToMv n i RatFunc.X = PaperLib.MvPolynomial.fractionRingX K (Fin n) i := by
  rw [← RatFunc.algebraMap_X, ratFuncToMv_algebraMap, Polynomial.aeval_X,
    PaperLib.MvPolynomial.fractionRingX_apply]

/-- Evaluating `ratFuncToMv n i f` at an algebraically independent tuple `y : Fin n → U` agrees
with rational evaluation `Polynomial.aeval (y i) f.num / Polynomial.aeval (y i) f.denom`. -/
@[simp]
theorem fractionRingLiftOfAlgIndep_ratFuncToMv {U : Type*} [Field U] [Algebra K U]
    {n : ℕ} (i : Fin n) {y : Fin n → U} (hy : AlgebraicIndependent K y) (f : RatFunc K) :
    PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy (ratFuncToMv n i f) =
      Polynomial.aeval (y i) f.num / Polynomial.aeval (y i) f.denom := by
  have hpoly : ∀ p : K[X],
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy
        (ratFuncToMv n i (algebraMap K[X] (RatFunc K) p)) = Polynomial.aeval (y i) p := by
    intro p
    rw [ratFuncToMv_algebraMap, PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap]
    have heq : (MvPolynomial.aeval (R := K) y).comp
        (Polynomial.aeval (R := K) (MvPolynomial.X (R := K) i)) =
        Polynomial.aeval (R := K) (y i) :=
      Polynomial.algHom_ext (by simp)
    exact AlgHom.congr_fun heq p
  conv_lhs => rw [← f.num_div_denom]
  rw [map_div₀, map_div₀, hpoly, hpoly]

/-- Map a rational ODE system `f : Fin n → FractionRing (MvPolynomial (Fin n) K)` along a field
embedding `φ : K →+* M`. -/
def mapODESystem {M : Type*} [Field M] (φ : K →+* M) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) :
    Fin n → FractionRing (MvPolynomial (Fin n) M) :=
  fun i ↦ IsFractionRing.map
    (A := MvPolynomial (Fin n) K) (B := MvPolynomial (Fin n) M)
    (K := FractionRing (MvPolynomial (Fin n) K)) (L := FractionRing (MvPolynomial (Fin n) M))
    (j := MvPolynomial.map φ) (MvPolynomial.map_injective φ φ.injective) (f i)

/-- Definitional unfolding of `mapODESystem`. -/
theorem mapODESystem_def {M : Type*} [Field M] (φ : K →+* M) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) (i : Fin n) :
    mapODESystem φ f i =
      IsFractionRing.map
        (A := MvPolynomial (Fin n) K) (B := MvPolynomial (Fin n) M)
        (K := FractionRing (MvPolynomial (Fin n) K))
        (L := FractionRing (MvPolynomial (Fin n) M))
        (j := MvPolynomial.map φ) (MvPolynomial.map_injective φ φ.injective) (f i) := by
  rfl

@[simp]
theorem mapODESystem_ratFuncToMv {M : Type*} [Field M] (φ : K →+* M)
    {n : ℕ} (i j : Fin n) (r : RatFunc K) :
    mapODESystem φ (fun _ ↦ ratFuncToMv n i r) j =
      ratFuncToMv n i (RatFunc.mapRingHom (Polynomial.mapRingHom φ)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ φ.injective)) r) := by
  have hpoly_map : ∀ p : K[X],
      (Polynomial.aeval (MvPolynomial.X i) p).map φ =
        Polynomial.aeval (MvPolynomial.X i) (p.map φ) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, Polynomial.map_add, map_add, ha, hb]
    | monomial m c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      simp [MvPolynomial.algebraMap_eq]
  have hmap_poly : ∀ p : K[X],
      mapODESystem φ (fun _ ↦ ratFuncToMv n i (algebraMap K[X] (RatFunc K) p)) j =
        ratFuncToMv n i (algebraMap M[X] (RatFunc M) (p.map φ)) := by
    intro p
    rw [mapODESystem_def, ratFuncToMv_algebraMap, IsFractionRing.map, IsLocalization.map_eq,
      ratFuncToMv_algebraMap]
    congr 1
    exact hpoly_map p
  conv_lhs => rw [← r.num_div_denom]
  conv_rhs => rw [← r.num_div_denom]
  have hnum_den : mapODESystem φ (fun _ ↦ ratFuncToMv n i
      (algebraMap K[X] (RatFunc K) r.num / algebraMap K[X] (RatFunc K) r.denom)) j =
      mapODESystem φ (fun _ ↦ ratFuncToMv n i (algebraMap K[X] (RatFunc K) r.num)) j /
        mapODESystem φ (fun _ ↦ ratFuncToMv n i (algebraMap K[X] (RatFunc K) r.denom)) j := by
    rw [mapODESystem_def, map_div₀, map_div₀]
    rfl
  rw [hnum_den, hmap_poly, hmap_poly, map_div₀, map_div₀, RatFunc.mapRingHom_algebraMap,
    RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom]

/-- Compatibility of `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep` with `mapODESystem` when
`y` is algebraically independent over an extension `M` of `K`. -/
theorem fractionRingLiftOfAlgIndep_mapODESystem {M U : Type*} [Field M] [Field U]
    [Algebra K M] [Algebra M U] [Algebra K U] [IsScalarTower K M U] {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) {y : Fin n → U}
    (hy : AlgebraicIndependent M y) (i : Fin n) :
    PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy (mapODESystem (algebraMap K M) f i) =
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep
        (hy.restrictScalars (algebraMap K M).injective) (f i) := by
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) (f i)
  have hpq' : f i = algebraMap _ _ p / algebraMap _ _ (q : MvPolynomial (Fin n) K) := hpq.symm
  rw [hpq', map_div₀]
  have hmap : mapODESystem (algebraMap K M) f i =
      algebraMap (MvPolynomial (Fin n) M) _ (p.map (algebraMap K M)) /
        algebraMap (MvPolynomial (Fin n) M) _ ((q : MvPolynomial (Fin n) K).map
          (algebraMap K M)) := by
    rw [mapODESystem_def, hpq', map_div₀, IsFractionRing.map, IsLocalization.map_eq,
      IsLocalization.map_eq]
  rw [hmap, map_div₀]
  have hnum : PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy
      (algebraMap (MvPolynomial (Fin n) M) _ (p.map (algebraMap K M))) =
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep
        (hy.restrictScalars (algebraMap K M).injective)
        (algebraMap (MvPolynomial (Fin n) K) _ p) := by
    rw [PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap,
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap,
      MvPolynomial.aeval_map_algebraMap]
  have hden : PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy
      (algebraMap (MvPolynomial (Fin n) M) _ ((q : MvPolynomial (Fin n) K).map
        (algebraMap K M))) =
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep
        (hy.restrictScalars (algebraMap K M).injective)
        (algebraMap (MvPolynomial (Fin n) K) _ (q : MvPolynomial (Fin n) K)) := by
    rw [PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap,
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap,
      MvPolynomial.aeval_map_algebraMap]
  rw [hnum, hden]

/-- The 1-variable autonomous differential equation `x' = f(x)` represented as a rational ODE
system over `K`. -/
def ode1System (f : RatFunc K) : Fin 1 → FractionRing (MvPolynomial (Fin 1) K) :=
  fun _ ↦ ratFuncToMv 1 0 f

/-- Definitional unfolding of `ode1System`. -/
theorem ode1System_def (f : RatFunc K) :
    ode1System f = fun _ ↦ ratFuncToMv 1 0 f := by
  rfl

@[simp]
theorem ode1System_apply (f : RatFunc K) (i : Fin 1) :
    ode1System f i = ratFuncToMv 1 0 f := by
  rfl

/-- The 2-variable skew-exponential differential system `x' = f(x), y' = g(x) y` represented as
a rational ODE system over `K`. -/
def skewExpSystem (f g : RatFunc K) : Fin 2 → FractionRing (MvPolynomial (Fin 2) K) :=
  ![ratFuncToMv 2 0 f, ratFuncToMv 2 0 g * PaperLib.MvPolynomial.fractionRingX K (Fin 2) 1]

/-- Definitional unfolding of `skewExpSystem`. -/
theorem skewExpSystem_def (f g : RatFunc K) :
    skewExpSystem f g =
      ![ratFuncToMv 2 0 f,
        ratFuncToMv 2 0 g * PaperLib.MvPolynomial.fractionRingX K (Fin 2) 1] := by
  rfl

@[simp]
theorem skewExpSystem_zero (f g : RatFunc K) :
    skewExpSystem f g 0 = ratFuncToMv 2 0 f := by
  rfl

@[simp]
theorem skewExpSystem_one (f g : RatFunc K) :
    skewExpSystem f g 1 =
      ratFuncToMv 2 0 g * PaperLib.MvPolynomial.fractionRingX K (Fin 2) 1 := by
  rfl

@[simp]
theorem mapODESystem_ode1System {M : Type*} [Field M] (φ : K →+* M) (f : RatFunc K) :
    mapODESystem φ (ode1System f) =
      ode1System (RatFunc.mapRingHom (Polynomial.mapRingHom φ)
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ φ.injective)) f) := by
  ext i
  exact mapODESystem_ratFuncToMv φ 0 i f

@[simp]
theorem mapODESystem_skewExpSystem {M : Type*} [Field M] (φ : K →+* M) (f g : RatFunc K) :
    mapODESystem φ (skewExpSystem f g) =
      skewExpSystem
        (RatFunc.mapRingHom (Polynomial.mapRingHom φ)
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ φ.injective)) f)
        (RatFunc.mapRingHom (Polynomial.mapRingHom φ)
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ φ.injective)) g) := by
  ext i
  fin_cases i
  · exact mapODESystem_ratFuncToMv φ 0 0 f
  · change IsFractionRing.map (MvPolynomial.map_injective φ φ.injective)
        (ratFuncToMv 2 0 g * PaperLib.MvPolynomial.fractionRingX K (Fin 2) 1) =
      ratFuncToMv 2 0 _ * PaperLib.MvPolynomial.fractionRingX M (Fin 2) 1
    rw [map_mul]
    congr 1
    · exact mapODESystem_ratFuncToMv φ 0 1 g
    · rw [PaperLib.MvPolynomial.fractionRingX_apply, IsFractionRing.map, IsLocalization.map_eq,
        MvPolynomial.map_X, PaperLib.MvPolynomial.fractionRingX_apply]

end RationalSystemMaps

section AlgebraicIndependenceBridges

variable {K U : Type*} [Field K] [Field U] [Algebra K U]

private lemma isAlgebraic_algebraAdjoin_intermediateFieldAdjoin {n : ℕ} (y : Fin n → U) :
    Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range fun i : Fin n ↦
        (⟨y i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ :
          IntermediateField.adjoin K (Set.range y))))
      ↥(IntermediateField.adjoin K (Set.range y)) := by
  let L := IntermediateField.adjoin K (Set.range y)
  let yL : Fin n → L := fun i ↦ ⟨y i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  let R₀ := Algebra.adjoin K (Set.range yL)
  constructor
  intro z
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp z.2
  by_cases hb0 : b = 0
  · rw [hb0, div_zero] at hab
    have hz0 : z = 0 := Subtype.ext hab
    rw [hz0]
    exact isAlgebraic_zero
  · have hmem : ∀ u ∈ Algebra.adjoin K (Set.range y),
        ∃ r : R₀, ((r : L) : U) = u := by
      intro u hu
      refine Algebra.adjoin_induction
        (fun x hx ↦ by
          obtain ⟨i, rfl⟩ := hx
          exact ⟨⟨yL i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, rfl⟩)
        (fun c ↦ ⟨algebraMap K R₀ c, by
          change ((algebraMap K L c : L) : U) = algebraMap K U c
          simp⟩)
        (fun x w _ _ ⟨rx, hrx⟩ ⟨rw', hrw⟩ ↦ ⟨rx + rw', by simp [hrx, hrw]⟩)
        (fun x w _ _ ⟨rx, hrx⟩ ⟨rw', hrw⟩ ↦ ⟨rx * rw', by simp [hrx, hrw]⟩)
        hu
    obtain ⟨ra, hra⟩ := hmem a ha
    obtain ⟨rb, hrb⟩ := hmem b hb
    have hrb0 : rb ≠ 0 := fun h0 ↦ hb0 (by rw [← hrb, h0]; rfl)
    refine ⟨Polynomial.C rb * Polynomial.X - Polynomial.C ra, ?_, ?_⟩
    · intro h0
      have hcoeff := congrArg (fun p ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hcoeff
      exact hrb0 hcoeff
    · apply Subtype.ext
      have hmul : (z : U) * b = a := by rw [hab, div_mul_cancel₀ _ hb0]
      have hae : ((Polynomial.aeval z (Polynomial.C rb * Polynomial.X - Polynomial.C ra) : L) : U) =
          ((rb : L) : U) * (z : U) - ((ra : L) : U) := by
        rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
        change ((algebraMap R₀ L rb : L) : U) * (z : U) - ((algebraMap R₀ L ra : L) : U) = _
        rfl
      rw [hae, hra, hrb, IntermediateField.coe_zero]
      linear_combination hmul

/-- For a finite tuple `y : Fin n → U`, `AlgebraicIndependent K y` holds if and only if
`Algebra.trdeg K ↥(IntermediateField.adjoin K (Set.range y)) = n`. -/
theorem algebraicIndependent_iff_trdeg_adjoin_eq {n : ℕ} (y : Fin n → U) :
    AlgebraicIndependent K y ↔
      Algebra.trdeg K ↥(IntermediateField.adjoin K (Set.range y)) = (n : Cardinal) := by
  classical
  let L := IntermediateField.adjoin K (Set.range y)
  let yL : Fin n → L := fun i ↦ ⟨y i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range yL)) L :=
    isAlgebraic_algebraAdjoin_intermediateFieldAdjoin y
  constructor
  · intro hy
    have hyL : AlgebraicIndependent K yL := by
      rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
      intro P Q hPQ
      apply hy
      have hcomp : (L.val : ↥L →ₐ[K] U).comp (MvPolynomial.aeval yL) = MvPolynomial.aeval y := by
        ext i; simp [yL]
      calc
        MvPolynomial.aeval y P = (L.val : ↥L →ₐ[K] U) (MvPolynomial.aeval yL P) := by
          rw [← AlgHom.comp_apply, hcomp]
        _ = (L.val : ↥L →ₐ[K] U) (MvPolynomial.aeval yL Q) := congrArg L.val hPQ
        _ = MvPolynomial.aeval y Q := by rw [← AlgHom.comp_apply, hcomp]
    have htb : IsTranscendenceBasis K yL :=
      (hyL.isTranscendenceBasis_iff_isAlgebraic).mpr halg
    have hlift := htb.lift_cardinalMk_eq_trdeg
    have hmk : (Cardinal.mk (Fin n) : Cardinal.{0}) = (n : Cardinal.{0}) := Cardinal.mk_fin n
    rw [hmk, Cardinal.lift_natCast, eq_comm] at hlift
    exact Cardinal.lift_eq_nat_iff.mp hlift
  · intro htr
    obtain ⟨t, ht_sub, htb⟩ := exists_isTranscendenceBasis_subset (R := K) (A := L) (Set.range yL)
    have ht_fin : t.Finite := (Set.finite_range yL).subset ht_sub
    have hcard_t : (ht_fin.toFinset.card : Cardinal) = (n : Cardinal) := by
      have hlift := htb.lift_cardinalMk_eq_trdeg
      have hmk : Cardinal.mk t = (ht_fin.toFinset.card : Cardinal) := by
        simpa [ht_fin.coe_toFinset] using (Cardinal.mk_coe_finset (s := ht_fin.toFinset))
      rw [hmk, htr, Cardinal.lift_natCast, Cardinal.lift_natCast] at hlift
      exact hlift
    have hcard_nat : ht_fin.toFinset.card = n := Nat.cast_injective hcard_t
    have hsub_fin : ht_fin.toFinset ⊆ Finset.univ.image yL := by
      intro z hz
      rw [Finset.mem_image]
      have hz_range : z ∈ Set.range yL := ht_sub (ht_fin.mem_toFinset.mp hz)
      obtain ⟨i, rfl⟩ := hz_range
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have himg_card : (Finset.univ.image yL).card = n := by
      have h1 : n ≤ (Finset.univ.image yL).card := by
        calc
          n = ht_fin.toFinset.card := hcard_nat.symm
          _ ≤ (Finset.univ.image yL).card := Finset.card_le_card hsub_fin
      have h2 : (Finset.univ.image yL).card ≤ n := by
        simpa using (Finset.card_image_le (f := yL) (s := Finset.univ))
      omega
    have hyL_inj : Function.Injective yL := by
      have himg_card' : (Finset.univ.image yL).card = (Finset.univ : Finset (Fin n)).card := by
        simpa [Finset.card_univ, Fintype.card_fin] using himg_card
      have hinj_set : Set.InjOn yL ↑(Finset.univ : Finset (Fin n)) :=
        (Finset.card_image_iff (f := yL) (s := (Finset.univ : Finset (Fin n)))).mp himg_card'
      intro i j hij
      exact hinj_set (Finset.mem_univ i) (Finset.mem_univ j) hij
    have ht_eq : t = Set.range yL := by
      apply Set.eq_of_subset_of_subset ht_sub
      have hfin_eq : ht_fin.toFinset = Finset.univ.image yL :=
        Finset.eq_of_subset_of_card_le hsub_fin (by omega)
      intro z hz
      obtain ⟨i, rfl⟩ := hz
      have hmem : yL i ∈ ht_fin.toFinset := by
        rw [hfin_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact ht_fin.mem_toFinset.mp hmem
    let e : Fin n ≃ t :=
      { toFun := fun i ↦ ⟨yL i, ht_eq ▸ ⟨i, rfl⟩⟩
        invFun := fun z ↦ (show ∃ i : Fin n, yL i = z.1 from ht_eq ▸ z.2).choose
        left_inv := fun i ↦ hyL_inj (show ∃ j : Fin n, yL j = yL i from ⟨i, rfl⟩).choose_spec
        right_inv := fun z ↦ Subtype.ext
          (show ∃ i : Fin n, yL i = z.1 from ht_eq ▸ z.2).choose_spec }
    have hyL_ind : AlgebraicIndependent K yL := by
      have hcomp : yL = (fun z : t ↦ (z : L)) ∘ e := by
        ext i
        rfl
      rw [hcomp]
      exact htb.1.comp e e.injective
    rw [algebraicIndependent_iff_injective_aeval]
    intro P Q hPQ
    refine (algebraicIndependent_iff_injective_aeval.mp hyL_ind) (Subtype.ext ?_)
    have hcomp : (L.val : ↥L →ₐ[K] U).comp (MvPolynomial.aeval yL) = MvPolynomial.aeval y := by
      ext i; simp [yL]
    calc
      (MvPolynomial.aeval yL P : U) = (L.val : ↥L →ₐ[K] U) (MvPolynomial.aeval yL P) := rfl
      _ = MvPolynomial.aeval y P := by rw [← AlgHom.comp_apply, hcomp]
      _ = MvPolynomial.aeval y Q := hPQ
      _ = (L.val : ↥L →ₐ[K] U) (MvPolynomial.aeval yL Q) := by rw [← AlgHom.comp_apply, hcomp]
      _ = (MvPolynomial.aeval yL Q : U) := rfl

/-- Two elements `x, y : U` are algebraically independent over `K` if and only if `x` is
transcendental over `K` and `y` is transcendental over `K(x)`. -/
theorem algebraicIndependent_finTwo_iff (x y : U) :
    AlgebraicIndependent K ![x, y] ↔ Transcendental K x ∧ Transcendental K⟮x⟯ y := by
  classical
  constructor
  · intro hxy
    have hx : Transcendental K x := by
      have hx_ind : AlgebraicIndependent K (fun _ : Unit ↦ x) :=
        hxy.comp (fun _ : Unit ↦ (0 : Fin 2)) (fun _ _ _ ↦ rfl)
      exact (algebraicIndependent_singleton_iff (R := K) (x := fun _ : Unit ↦ x) ()).mp hx_ind
    refine ⟨hx, ?_⟩
    rintro ⟨p, hp0, hp⟩
    let e : RatFunc K ≃ₐ[K] K⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
    let q : (RatFunc K)[X] := p.map e.symm.toRingHom
    have hq0 : q ≠ 0 := (Polynomial.map_ne_zero_iff e.symm.injective).mpr hp0
    have hex_den : ∃ D : K[X], D ≠ 0 ∧
        ∀ n ∈ q.support, ∃ N : K[X], q.coeff n * algebraMap K[X] (RatFunc K) D =
          algebraMap K[X] (RatFunc K) N := by
      let D : K[X] := ∏ n ∈ q.support, (q.coeff n).denom
      refine ⟨D, Finset.prod_ne_zero_iff.mpr fun n _ ↦ (q.coeff n).denom_ne_zero, fun n hn ↦ ?_⟩
      let D' : K[X] := ∏ m ∈ q.support.erase n, (q.coeff m).denom
      have hD : D = (q.coeff n).denom * D' := by
        dsimp [D, D']
        exact (Finset.mul_prod_erase q.support (fun m ↦ (q.coeff m).denom) hn).symm
      refine ⟨(q.coeff n).num * D', ?_⟩
      rw [hD, map_mul, map_mul]
      conv_lhs =>
        arg 1
        rw [← (q.coeff n).num_div_denom]
      have hden0 : algebraMap K[X] (RatFunc K) (q.coeff n).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (q.coeff n).denom_ne_zero
      field_simp [hden0]
    obtain ⟨D, hD0, hD_spec⟩ := hex_den
    let N : ℕ → K[X] := fun n ↦ if hn : n ∈ q.support then (hD_spec n hn).choose else 0
    have hN_spec : ∀ n : ℕ, q.coeff n * algebraMap K[X] (RatFunc K) D =
        algebraMap K[X] (RatFunc K) (N n) := fun n ↦ by
      by_cases hn : n ∈ q.support
      · have hch := (hD_spec n hn).choose_spec
        change q.coeff n * algebraMap K[X] (RatFunc K) D =
          algebraMap K[X] (RatFunc K) (if hn' : n ∈ q.support then (hD_spec n hn').choose else 0)
        simp only [hn, ↓reduceDIte]
        exact hch
      · simp [N, Polynomial.notMem_support_iff.mp hn]
    let toP0 : K[X] →ₐ[K] MvPolynomial (Fin 2) K := Polynomial.aeval (MvPolynomial.X 0)
    let P : MvPolynomial (Fin 2) K :=
      ∑ n ∈ q.support, toP0 (N n) * (MvPolynomial.X 1) ^ n
    have hP_ne0 : P ≠ 0 := by
      obtain ⟨n₀, hn₀⟩ := Polynomial.support_nonempty.mpr hq0
      have hqn₀ : q.coeff n₀ ≠ 0 := Polynomial.mem_support_iff.mp hn₀
      have hNn₀ : N n₀ ≠ 0 := by
        intro h0
        have h1 := hN_spec n₀
        rw [h0, map_zero, mul_eq_zero] at h1
        rcases h1 with hq0' | hD0'
        · exact hqn₀ hq0'
        · exact hD0 (RatFunc.algebraMap_injective K (by simpa using hD0'))
      let ev₂ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K[X] :=
        MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
      have hev_term : ∀ r : K[X], ev₂ (toP0 r) = Polynomial.C r := fun r ↦ by
        induction r using Polynomial.induction_on' with
        | add a b ha hb => rw [map_add, map_add, ha, hb, Polynomial.C_add]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow]
          have hC : ev₂ (algebraMap K (MvPolynomial (Fin 2) K) c) =
              Polynomial.C (Polynomial.C c) := by
            simp only [AlgHom.commutes]
            rfl
          have hX : ev₂ (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
            simp [ev₂]
          rw [hC, hX]
      have hev_P : ev₂ P = ∑ n ∈ q.support, Polynomial.C (N n) * Polynomial.X ^ n := by
        simp only [P, map_sum, map_mul, map_pow, hev_term]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [MvPolynomial.aeval_X]
        rfl
      intro hP0
      have h0 : ev₂ P = 0 := by rw [hP0, map_zero]
      rw [hev_P] at h0
      have hc0 := congrArg (fun f : Polynomial K[X] ↦ f.coeff n₀) h0
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single n₀] at hc0
      · rw [Polynomial.coeff_C_mul_X_pow] at hc0
        simp only [↓reduceIte] at hc0
        exact hNn₀ hc0
      · intro b _ hbn
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [hbn.symm]
      · intro hn'; exact (hn' hn₀).elim
    have hP_eval : MvPolynomial.aeval ![x, y] P = 0 := by
      have haeval_poly : ∀ r : K[X],
          MvPolynomial.aeval ![x, y] (toP0 r) =
          (e (algebraMap K[X] (RatFunc K) r) : U) := fun r ↦ by
        induction r using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add, map_add, ha, hb, map_add, map_add, IntermediateField.coe_add]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X,
            Matrix.cons_val_zero]
          have hC : algebraMap K U c = (e (RatFunc.C c) : U) := by
            rw [← RatFunc.algebraMap_eq_C, e.commutes]
            rfl
          have hX : x = (e RatFunc.X : U) := by
            simp [e, RatFunc.algEquivOfTranscendental_X]
          rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
            IntermediateField.coe_mul, IntermediateField.coe_pow, ← hC, ← hX]
      have hD_eval : (e (algebraMap K[X] (RatFunc K) D) : U) *
          (Polynomial.aeval y p : U) = MvPolynomial.aeval ![x, y] P := by
        have hp_sum : Polynomial.aeval y p =
            ∑ n ∈ q.support, (e (q.coeff n) : U) * y ^ n := by
          have h1 : p = q.map e.toRingHom := by
            simp only [q, Polynomial.map_map]
            ext n
            simp
          rw [h1, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
          change ((Polynomial.map e.toRingHom q).sum fun n a ↦ (a : U) * y ^ n) = _
          rw [Polynomial.sum_def, Polynomial.support_map_of_injective q e.toRingHom.injective]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Polynomial.coeff_map]
          rfl
        rw [hp_sum, Finset.mul_sum]
        simp only [P, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hX1 : MvPolynomial.aeval ![x, y] (MvPolynomial.X (R := K) (1 : Fin 2)) = y := by
          rw [MvPolynomial.aeval_X]
          rfl
        rw [haeval_poly, ← hN_spec n, map_mul, IntermediateField.coe_mul, hX1]
        ring
      have hp0' : (Polynomial.aeval y p : U) = 0 := hp
      rw [← hD_eval, hp0', mul_zero]
    exact hP_ne0 ((algebraicIndependent_iff_injective_aeval.mp hxy)
      (by rw [hP_eval, map_zero]))
  · rintro ⟨hx, hy⟩
    rw [algebraicIndependent_iff_injective_aeval]
    intro P Q hPQ
    rw [← sub_eq_zero]
    have hsub : MvPolynomial.aeval ![x, y] (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
    set R := P - Q
    let d := R.totalDegree
    let polyCoeff : ℕ → K[X] := fun n ↦
      ∑ m ∈ R.support.filter (fun m : Fin 2 →₀ ℕ ↦ m 1 = n),
        Polynomial.C (R.coeff m) * Polynomial.X ^ (m 0)
    let toKx : K[X] →+* K⟮x⟯ :=
      { toFun := fun r ↦ ⟨Polynomial.aeval x r,
          (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨r, 1, by simp⟩⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp) }
    let R_Kx : K⟮x⟯[X] := ∑ n ∈ Finset.range (d + 1),
      Polynomial.C (toKx (polyCoeff n)) * Polynomial.X ^ n
    have hR_eval : Polynomial.aeval y R_Kx = 0 := by
      have hsum_Kx : Polynomial.aeval y R_Kx = MvPolynomial.aeval ![x, y] R := by
        simp only [R_Kx, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have htoKx : ∀ r : K[X],
            (algebraMap K⟮x⟯ U (toKx r) : U) = Polynomial.aeval x r := fun _ ↦ rfl
        simp_rw [htoKx, polyCoeff, map_sum, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
        have hfib : (∑ n ∈ Finset.range (d + 1),
            (∑ m ∈ R.support.filter (fun m ↦ m 1 = n),
              algebraMap K U (R.coeff m) * x ^ m 0) * y ^ n) =
            ∑ m ∈ R.support, algebraMap K U (R.coeff m) * (x ^ m 0 * y ^ m 1) := by
          have hmul_sum : (∑ n ∈ Finset.range (d + 1),
              (∑ m ∈ R.support.filter (fun m ↦ m 1 = n),
                algebraMap K U (R.coeff m) * x ^ m 0) * y ^ n) =
              ∑ n ∈ Finset.range (d + 1), ∑ m ∈ R.support.filter (fun m ↦ m 1 = n),
                algebraMap K U (R.coeff m) * (x ^ m 0 * y ^ m 1) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [(Finset.mem_filter.mp hm).2]
            ring
          rw [hmul_sum]
          exact Finset.sum_fiberwise_of_maps_to (s := R.support) (t := Finset.range (d + 1))
            (g := fun m : Fin 2 →₀ ℕ ↦ m 1) (fun m hm ↦ by
              rw [Finset.mem_range]
              have hm_deg : m 1 ≤ R.totalDegree := by
                have hle := MvPolynomial.le_totalDegree hm
                have hsum_eq : (m.sum fun _ e ↦ e) = m 0 + m 1 := by
                  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
                omega
              omega)
            (fun m ↦ algebraMap K U (R.coeff m) * (x ^ m 0 * y ^ m 1))
        rw [hfib, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hprod' : (∏ i : Fin 2, ![x, y] i ^ m i) = x ^ m 0 * y ^ m 1 := by
          rw [Fin.prod_univ_two]
          rfl
        rw [hprod']
      rw [hsum_Kx, hsub]
    have hR_Kx0 : R_Kx = 0 := by
      by_contra h0
      exact hy ⟨R_Kx, h0, hR_eval⟩
    have hpolyCoeff0 : ∀ n ∈ Finset.range (d + 1), polyCoeff n = 0 := by
      intro n hn
      have hc := congrArg (fun p : K⟮x⟯[X] ↦ p.coeff n) hR_Kx0
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single n] at hc
      · have hinj : Function.Injective toKx := by
          intro p q hpq
          have h1 := congrArg Subtype.val hpq
          change Polynomial.aeval x p = Polynomial.aeval x q at h1
          exact sub_eq_zero.mp (not_not.mp fun hne ↦ hx ⟨p - q, hne, by simp [h1]⟩)
        exact hinj (by simpa [Polynomial.coeff_C_mul_X_pow] using hc)
      · intro b _ hbn
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [hbn.symm]
      · intro hn'; exact (hn' hn).elim
    ext m
    by_cases hm : m ∈ R.support
    · have hm1 : m 1 ∈ Finset.range (d + 1) := by
        rw [Finset.mem_range]
        have hle := MvPolynomial.le_totalDegree hm
        have hsum_eq : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
          simp [Finsupp.sum_fintype, Fin.sum_univ_two]
        omega
      have hc := congrArg (fun p : K[X] ↦ p.coeff (m 0)) (hpolyCoeff0 (m 1) hm1)
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single m] at hc
      · rw [Polynomial.coeff_C_mul_X_pow] at hc
        simp only [↓reduceIte] at hc
        simpa [R] using hc
      · intro m' hm' hne
        rw [Finset.mem_filter] at hm'
        have hm0 : m' 0 ≠ m 0 := by
          intro h0
          apply hne
          ext i
          fin_cases i
          · exact h0
          · exact hm'.2
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [hm0.symm]
      · intro hm'
        exfalso
        exact hm' (Finset.mem_filter.mpr ⟨hm, rfl⟩)
    · simpa [R] using MvPolynomial.notMem_support_iff.mp hm

end AlgebraicIndependenceBridges

section GenericAndInternality

variable {k K U : Type*} [CommRing k] [Field K] [Field U]
  [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]

/-- A tuple `y : Fin n → U` is a **generic solution over `K`** of the rational ODE system
`y' = f(y)` (`f : Fin n → FractionRing (MvPolynomial (Fin n) K)`) if `y` is algebraically
independent over `K` (equivalently `Algebra.trdeg K K(y) = n`) and `D_U (y i) = f_i(y)` for all
`i : Fin n`. -/
def IsGenericSolution (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) (y : Fin n → U) : Prop :=
  ∃ hy : AlgebraicIndependent K y,
    ∀ i : Fin n, D_U (y i) = PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy (f i)

omit [Algebra k K] [IsScalarTower k K U] in
/-- Definitional unfolding of `IsGenericSolution`. -/
theorem isGenericSolution_def (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) (y : Fin n → U) :
    IsGenericSolution (K := K) D_U f y =
      (∃ hy : AlgebraicIndependent K y,
        ∀ i : Fin n, D_U (y i) = PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy (f i)) := by
  rfl

omit [Algebra k K] [IsScalarTower k K U] in
@[simp, grind =]
theorem isGenericSolution_iff (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) (y : Fin n → U) :
    IsGenericSolution (K := K) D_U f y ↔
      ∃ hy : AlgebraicIndependent K y,
        ∀ i : Fin n, D_U (y i) = PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy (f i) := by
  rfl

omit [Algebra k K] [IsScalarTower k K U] in
/-- Equivalence between `IsGenericSolution` and the transcendence-degree condition
`Algebra.trdeg K K(y) = n`. -/
theorem isGenericSolution_iff_trdeg_adjoin_eq (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) (y : Fin n → U) :
    IsGenericSolution (K := K) D_U f y ↔
      Algebra.trdeg K ↥(IntermediateField.adjoin K (Set.range y)) = (n : Cardinal) ∧
      ∃ hy : AlgebraicIndependent K y,
        ∀ i : Fin n, D_U (y i) = PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hy (f i) := by
  constructor
  · intro h
    obtain ⟨hy, hode⟩ := h
    exact ⟨(algebraicIndependent_iff_trdeg_adjoin_eq y).mp hy, hy, hode⟩
  · rintro ⟨_, hy, hode⟩
    exact ⟨hy, hode⟩

omit [Algebra k K] [IsScalarTower k K U] in
/-- Equivalence characterizing generic solutions of the scalar equation `x' = f(x)`. -/
theorem isGenericSolution_ode1System_iff (D_U : Derivation k U U) (f : RatFunc K) (x : U) :
    IsGenericSolution (K := K) D_U (ode1System f) ![x] ↔
      Transcendental K x ∧ D_U x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom := by
  have hind_iff : AlgebraicIndependent K ![x] ↔ Transcendental K x := by
    constructor
    · intro h
      have h1 : AlgebraicIndependent K (fun _ : Unit ↦ x) :=
        h.comp (fun _ : Unit ↦ (0 : Fin 1)) (fun _ _ _ ↦ rfl)
      exact (algebraicIndependent_singleton_iff (R := K) (x := fun _ : Unit ↦ x) ()).mp h1
    · intro hx
      have h1 := (algebraicIndependent_singleton_iff (R := K) (x := fun _ : Unit ↦ x) ()).mpr hx
      have hcomp : (fun _ : Fin 1 ↦ x) = (fun _ : Unit ↦ x) ∘ (fun _ : Fin 1 ↦ ()) := rfl
      have hvec : ![x] = (fun _ : Fin 1 ↦ x) := by
        ext i; rw [Fin.eq_zero i]; rfl
      rw [hvec, hcomp]
      exact h1.comp (fun _ : Fin 1 ↦ ()) (fun i j _ ↦ Fin.eq_zero i |>.trans (Fin.eq_zero j).symm)
  rw [isGenericSolution_iff]
  constructor
  · rintro ⟨hy, hode⟩
    refine ⟨hind_iff.mp hy, ?_⟩
    simpa [ode1System_apply] using hode 0
  · rintro ⟨hx, hDx⟩
    have hy : AlgebraicIndependent K ![x] := hind_iff.mpr hx
    refine ⟨hy, fun i ↦ ?_⟩
    rw [Fin.eq_zero i]
    simpa [ode1System_apply] using hDx

omit [Algebra k K] [IsScalarTower k K U] in
/-- Equivalence characterizing generic solutions of `x' = f(x), y' = g(x) y`. -/
theorem isGenericSolution_skewExpSystem_iff (D_U : Derivation k U U) (f g : RatFunc K) (x y : U) :
    IsGenericSolution (K := K) D_U (skewExpSystem f g) ![x, y] ↔
      Transcendental K x ∧ Transcendental K⟮x⟯ y ∧
      D_U x = Polynomial.aeval x f.num / Polynomial.aeval x f.denom ∧
      D_U y = (Polynomial.aeval x g.num / Polynomial.aeval x g.denom) * y := by
  rw [isGenericSolution_iff]
  constructor
  · rintro ⟨hxy, hode⟩
    obtain ⟨hx, hy⟩ := (algebraicIndependent_finTwo_iff x y).mp hxy
    refine ⟨hx, hy, ?_, ?_⟩
    · simpa [skewExpSystem_zero] using hode 0
    · simpa [skewExpSystem_one] using hode 1
  · rintro ⟨hx, hy, hDx, hDy⟩
    have hxy : AlgebraicIndependent K ![x, y] :=
      (algebraicIndependent_finTwo_iff x y).mpr ⟨hx, hy⟩
    refine ⟨hxy, fun i ↦ ?_⟩
    fin_cases i
    · simpa [skewExpSystem_zero] using hDx
    · simpa [skewExpSystem_one] using hDy

omit [Algebra k K] [IsScalarTower k K U] in
/-- Any generic solution over an intermediate field `M` of `U / K` is also a generic solution
over `K`. -/
theorem IsGenericSolution.of_intermediateField {D_U : Derivation k U U}
    (M : IntermediateField K U) {n : ℕ}
    {f : Fin n → FractionRing (MvPolynomial (Fin n) K)} {y : Fin n → U}
    (hy : IsGenericSolution (K := M) D_U (mapODESystem (algebraMap K M) f) y) :
    IsGenericSolution (K := K) D_U f y := by
  obtain ⟨hM, hode⟩ := hy
  refine ⟨hM.restrictScalars (algebraMap K M).injective, fun i ↦ ?_⟩
  rw [hode i]
  exact fractionRingLiftOfAlgIndep_mapODESystem f hM i

omit [IsScalarTower k K U] in
/-- The intermediate field `K(y₁₁, ..., yₘₙ)` generated by finitely many generic solutions of a
rational ODE system is a finitely generated differential intermediate field of `U / K`. -/
theorem isDifferentialIntermediateField_adjoin_genericSolutions {D_K : Derivation k K K}
    {D_U : Derivation k U U} (h_ext : ∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a))
    {n m : ℕ} {f : Fin n → FractionRing (MvPolynomial (Fin n) K)}
    {ySol : Fin m → Fin n → U} (hy : ∀ i : Fin m, IsGenericSolution (K := K) D_U f (ySol i)) :
    (IntermediateField.adjoin K (Set.range (Function.uncurry ySol))).IsDifferentialIntermediateField
      D_U := by
  let M := IntermediateField.adjoin K (Set.range (Function.uncurry ySol))
  rw [IntermediateField.isDifferentialIntermediateField_iff]
  intro z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hw
    obtain ⟨hi_ind, hi_ode⟩ := hy i
    rw [Function.uncurry_apply_pair, hi_ode j,
      PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_eq_val_comp_aevalEquivField]
    have hle : IntermediateField.adjoin K (Set.range (ySol i)) ≤ M := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j', rfl⟩
      exact IntermediateField.subset_adjoin K _ ⟨(i, j'), rfl⟩
    exact hle (hi_ind.aevalEquivField (f j)).2
  | algebraMap a =>
    rw [h_ext a]
    exact M.algebraMap_mem (D_K a)
  | add u v _ _ hu hv =>
    rw [map_add]
    exact M.add_mem hu hv
  | inv u huM hu =>
    rw [D_U.leibniz_inv, smul_eq_mul]
    exact M.mul_mem (M.neg_mem (pow_mem (M.inv_mem huM) 2)) hu
  | mul u v huM hvM hu hv =>
    rw [D_U.leibniz, smul_eq_mul, smul_eq_mul]
    exact M.add_mem (M.mul_mem huM hv) (M.mul_mem hvM hu)

/-- The intermediate field generated by finitely many generic solutions is differentially finitely
generated over `K`. -/
theorem isDiffFinitelyGenerated_adjoin_genericSolutions {D_K : Derivation k K K}
    {D_U : Derivation k U U} (h_ext : ∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a))
    {n m : ℕ} {f : Fin n → FractionRing (MvPolynomial (Fin n) K)}
    {ySol : Fin m → Fin n → U} (hy : ∀ i : Fin m, IsGenericSolution (K := K) D_U f (ySol i)) :
    let hM := isDifferentialIntermediateField_adjoin_genericSolutions h_ext hy
    Derivation.IsDiffFinitelyGenerated K hM.restrictDerivation := by
  classical
  let M := IntermediateField.adjoin K (Set.range (Function.uncurry ySol))
  let hM := isDifferentialIntermediateField_adjoin_genericSolutions h_ext hy
  let S : Finset M := Finset.univ.image fun p : Fin m × Fin n ↦
    ⟨ySol p.1 p.2, IntermediateField.subset_adjoin K _ ⟨p, rfl⟩⟩
  refine Derivation.IsDiffFinitelyGenerated.of_adjoin_eq_top hM.restrictDerivation (S := S) ?_
  rw [eq_top_iff]
  intro z _
  have hsub : ∀ w, (hw : w ∈ M) → (⟨w, hw⟩ : M) ∈ IntermediateField.adjoin K (S : Set M) := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem u hu =>
      obtain ⟨p, rfl⟩ := hu
      exact IntermediateField.subset_adjoin K (S : Set M)
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
    | algebraMap a =>
      have heq : (⟨algebraMap K U a, M.algebraMap_mem a⟩ : M) = algebraMap K M a := by
        apply Subtype.ext; simp
      rw [heq]
      exact (IntermediateField.adjoin K (S : Set M)).algebraMap_mem a
    | add u v hu hv ihu ihv =>
      have heq : (⟨u + v, M.add_mem hu hv⟩ : M) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
      rw [heq]
      exact (IntermediateField.adjoin K (S : Set M)).add_mem ihu ihv
    | inv u hu ihu =>
      have heq : (⟨u⁻¹, M.inv_mem hu⟩ : M) = ⟨u, hu⟩⁻¹ := rfl
      rw [heq]
      exact (IntermediateField.adjoin K (S : Set M)).inv_mem ihu
    | mul u v hu hv ihu ihv =>
      have heq : (⟨u * v, M.mul_mem hu hv⟩ : M) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
      rw [heq]
      exact (IntermediateField.adjoin K (S : Set M)).mul_mem ihu ihv
  exact hsub z.1 z.2

end GenericAndInternality

section ExistGeneric
universe u_univ

variable {k : Type*} {K U : Type u_univ} [CommRing k] [Field K]
  [Field U] [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]

/-- Existence of a generic solution over any differentially finitely generated intermediate
field `M` inside a universal differential field extension `U`. -/
theorem exists_genericSolution_over
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : D_K.IsUniversalDiffExtension D_U)
    {M : IntermediateField K U} (hM : M.IsDifferentialIntermediateField D_U)
    (hM_fg : Derivation.IsDiffFinitelyGenerated K hM.restrictDerivation)
    {n : ℕ} (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) :
    ∃ y : Fin n → U, IsGenericSolution (K := M) D_U (mapODESystem (algebraMap K M) f) y := by
  exact hU.exists_algIndep_mvRatFuncODESystem_solution hM hM_fg
    (mapODESystem (algebraMap K M) f)

end ExistGeneric

section InternalityDefs

variable {k K U : Type*} [CommRing k] [Field K] [Field U]
  [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]

/-- A rational ODE system `y' = f(y)` over `K` is **almost internal to the constants** in `U` if
there exist finitely many generic solutions `ySol : Fin m → Fin n → U` over `K` such that for
every generic solution `y` over `K`, there exist constants `c : Fin l → D_U.constantSubfield` such
that every coordinate `y j` is algebraic over `K(ySol, c)`. -/
def IsAlmostInternalToConstants (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) : Prop :=
  ∃ (m : ℕ) (ySol : Fin m → Fin n → U),
    (∀ i : Fin m, IsGenericSolution (K := K) D_U f (ySol i)) ∧
    ∀ y : Fin n → U, IsGenericSolution (K := K) D_U f y →
      ∃ (l : ℕ) (c : Fin l → D_U.constantSubfield),
        ∀ j : Fin n, IsAlgebraic
          ↥(IntermediateField.adjoin K
            (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U))))
          (y j)

omit [Algebra k K] [IsScalarTower k K U] in
/-- Definitional unfolding of `IsAlmostInternalToConstants`. -/
theorem isAlmostInternalToConstants_def (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) :
    IsAlmostInternalToConstants (K := K) D_U f =
      (∃ (m : ℕ) (ySol : Fin m → Fin n → U),
        (∀ i : Fin m, IsGenericSolution (K := K) D_U f (ySol i)) ∧
        ∀ y : Fin n → U, IsGenericSolution (K := K) D_U f y →
          ∃ (l : ℕ) (c : Fin l → D_U.constantSubfield),
            ∀ j : Fin n, IsAlgebraic
              ↥(IntermediateField.adjoin K
                (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U))))
              (y j)) := by
  rfl

omit [Algebra k K] [IsScalarTower k K U] in
@[simp, grind =]
theorem isAlmostInternalToConstants_iff (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) :
    IsAlmostInternalToConstants (K := K) D_U f ↔
      ∃ (m : ℕ) (ySol : Fin m → Fin n → U),
        (∀ i : Fin m, IsGenericSolution (K := K) D_U f (ySol i)) ∧
        ∀ y : Fin n → U, IsGenericSolution (K := K) D_U f y →
          ∃ (l : ℕ) (c : Fin l → D_U.constantSubfield),
            ∀ j : Fin n, IsAlgebraic
              ↥(IntermediateField.adjoin K
                (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U))))
              (y j) := by
  rfl

/-- A rational ODE system `y' = f(y)` over `K` is **internal to the constants** in `U` if there
exist finitely many generic solutions `ySol : Fin m → Fin n → U` over `K` such that for every
generic solution `y` over `K`, there exist constants `c : Fin l → D_U.constantSubfield` such that
every coordinate `y j` belongs to `K(ySol, c)`. -/
def IsInternalToConstants (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) : Prop :=
  ∃ (m : ℕ) (ySol : Fin m → Fin n → U),
    (∀ i : Fin m, IsGenericSolution (K := K) D_U f (ySol i)) ∧
    ∀ y : Fin n → U, IsGenericSolution (K := K) D_U f y →
      ∃ (l : ℕ) (c : Fin l → D_U.constantSubfield),
        ∀ j : Fin n,
          y j ∈ IntermediateField.adjoin K
            (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U)))

omit [Algebra k K] [IsScalarTower k K U] in
/-- Definitional unfolding of `IsInternalToConstants`. -/
theorem isInternalToConstants_def (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) :
    IsInternalToConstants (K := K) D_U f =
      (∃ (m : ℕ) (ySol : Fin m → Fin n → U),
        (∀ i : Fin m, IsGenericSolution (K := K) D_U f (ySol i)) ∧
        ∀ y : Fin n → U, IsGenericSolution (K := K) D_U f y →
          ∃ (l : ℕ) (c : Fin l → D_U.constantSubfield),
            ∀ j : Fin n,
              y j ∈ IntermediateField.adjoin K
                (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U)))) := by
  rfl

omit [Algebra k K] [IsScalarTower k K U] in
@[simp, grind =]
theorem isInternalToConstants_iff (D_U : Derivation k U U) {n : ℕ}
    (f : Fin n → FractionRing (MvPolynomial (Fin n) K)) :
    IsInternalToConstants (K := K) D_U f ↔
      ∃ (m : ℕ) (ySol : Fin m → Fin n → U),
        (∀ i : Fin m, IsGenericSolution (K := K) D_U f (ySol i)) ∧
        ∀ y : Fin n → U, IsGenericSolution (K := K) D_U f y →
          ∃ (l : ℕ) (c : Fin l → D_U.constantSubfield),
            ∀ j : Fin n,
              y j ∈ IntermediateField.adjoin K
                (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U))) := by
  rfl

omit [Algebra k K] [IsScalarTower k K U] in
/-- Internality to the constants implies almost internality to the constants. -/
theorem IsInternalToConstants.isAlmostInternalToConstants {D_U : Derivation k U U} {n : ℕ}
    {f : Fin n → FractionRing (MvPolynomial (Fin n) K)}
    (h : IsInternalToConstants (K := K) D_U f) :
    IsAlmostInternalToConstants (K := K) D_U f := by
  obtain ⟨m, ySol, hgen, hmem⟩ := h
  refine ⟨m, ySol, hgen, fun y hy ↦ ?_⟩
  obtain ⟨l, c, hcj⟩ := hmem y hy
  let L := IntermediateField.adjoin K
    (Set.range (Function.uncurry ySol) ∪ Set.range (fun p ↦ (c p : U)))
  exact ⟨l, c, fun j ↦ isAlgebraic_algebraMap (R := L) (A := U) ⟨y j, hcj j⟩⟩

omit [Algebra k K] [IsScalarTower k K U] in
/-- Transfer `IsAlgebraic` from `adjoin K (S ∪ C)` to `adjoin (adjoin K S) C`. -/
theorem isAlgebraic_adjoin_intermediateField_iff (S C : Set U) (z : U) :
    IsAlgebraic ↥(IntermediateField.adjoin K (S ∪ C)) z ↔
      IsAlgebraic ↥(IntermediateField.adjoin ↥(IntermediateField.adjoin K S) C) z := by
  let M : IntermediateField K U := IntermediateField.adjoin K S
  have heq : (IntermediateField.adjoin M C).restrictScalars K =
      IntermediateField.adjoin K (S ∪ C) := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.adjoin_union]
  let e : ↥(IntermediateField.adjoin M C) ≃ₐ[K] ↥(IntermediateField.adjoin K (S ∪ C)) :=
    IntermediateField.equivOfEq heq
  have he : ∀ a : ↥(IntermediateField.adjoin M C), (e a : U) = (a : U) := fun _ ↦ rfl
  constructor
  · rintro ⟨p, hp0, hp⟩
    refine ⟨p.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hhom : ((algebraMap ↥(IntermediateField.adjoin M C) U).comp e.symm.toRingHom) =
        algebraMap ↥(IntermediateField.adjoin K (S ∪ C)) U := by
      ext a
      change (e.symm a : U) = (a : U)
      exact (he (e.symm a)).symm.trans (congrArg Subtype.val (e.apply_symm_apply a))
    rwa [hhom]
  · rintro ⟨p, hp0, hp⟩
    refine ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hhom : ((algebraMap ↥(IntermediateField.adjoin K (S ∪ C)) U).comp e.toRingHom) =
        algebraMap ↥(IntermediateField.adjoin M C) U := by
      ext a
      exact he a
    rwa [hhom]

end InternalityDefs

end

end Papers.arxiv_2509_02439
