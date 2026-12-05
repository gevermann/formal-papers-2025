module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2511_01114.VertexOperatorsBasic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

/-!
# Hall-Littlewood Vertex Operators and Deformed Bernstein Creation Operators

Formalizes the generating-series eigenvector identities, Theorem 4.4 vertex-operator identities,
`t`-Bernstein creation formulas, and `t = 0` specializations of Section 4.1 of
`main.tex` (`arXiv:2511.01114v1`, lines 620–791) under standard Lean
axioms.

## Main declarations
- `Papers.arxiv_2511_01114.alphaSeries`, `Papers.arxiv_2511_01114.betaSeries`: formal power
  series `α_w(X; t) = ∑_{n ≥ 0} q_n w^n` and `β_w(X; t) = ∑_{n ≥ 0} b_n w^n`.
- `Papers.arxiv_2511_01114.alternatingVertexLinearMap`,
  `Papers.arxiv_2511_01114.tBernsteinQ`, `Papers.arxiv_2511_01114.tBernsteinB`,
  `Papers.arxiv_2511_01114.bernsteinH`, `Papers.arxiv_2511_01114.bernsteinE`: deformed
  `t`-Bernstein operators `H_n`, `H̄_n` and `t = 0` classical Bernstein operators.
- `Papers.arxiv_2511_01114.vertexOpQ`, `Papers.arxiv_2511_01114.vertexOpB`:
  Laurent-series vertex operators `H(z) = α_z β_{-1/z}^⊥` and `H̄(z) = β_z α_{-1/z}^⊥`.

## Source correspondence
- Section 4.1, Proposition 4.3 & commutation identities (`arXiv:2511.01114v1`, lines 620–731):
  `alphaAdjointZ_alphaSeries`..`betaAdjointNegZ_betaSeries` and
  `alphaAdjointZ_mul_alphaSeries`..`betaAdjointNegZ_mul_betaSeries`.
- Section 4.1, Theorem 4.4 & `t`-Bernstein equations (`arXiv:2511.01114v1`, lines 736–791):
  `vertexOpQ_hlQComp`, `vertexOpB_hlBComp`, `tBernsteinQ_hlQComp`, `tBernsteinB_hlBComp`,
  `tBernsteinQ_iter_one`, `tBernsteinB_iter_one`, `bernsteinH_hlQComp_zero`,
  `bernsteinE_hlBComp_zero`.

## Formalization Notes
None in this module (in Proposition 4.3, `α_{-w}[z]` denotes `w ↦ -w` in `α_w[z]`, which
coincides with evaluating the single variable at `-z`).
-/

public section
namespace Papers.arxiv_2511_01114

open TauCeti TauCeti.SymmetricFunction Finset DirectSum MvPolynomial

/-! ### 1. Generating series, Proposition 4.3, and multiplication-commutation identities -/

section GeneratingSeriesAndProp43
variable (R : Type*) [CommRing R]

/-- Hall-Littlewood generating series `α_w(X; t) = ∑_{n ≥ 0} q_n(X; t) w^n`. -/
noncomputable def alphaSeries (t : R) : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk fun n ↦ qGen R t n

/-- Dual generating series `β_w(X; t) = ∑_{n ≥ 0} b_n(X; t) w^n`. -/
noncomputable def betaSeries (t : R) : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk fun n ↦ bGen R t n

section CommRingSeries
variable {R}

@[simp, grind =] theorem coeff_alphaSeries (t : R) (n : ℕ) :
    PowerSeries.coeff n (alphaSeries R t) = qGen R t n := PowerSeries.coeff_mk n _

@[simp, grind =] theorem coeff_betaSeries (t : R) (n : ℕ) :
    PowerSeries.coeff n (betaSeries R t) = bGen R t n := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_alphaSeries (t : R) :
    PowerSeries.constantCoeff (alphaSeries R t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_alphaSeries, Nat.cast_zero, qGen_zero]

@[simp] theorem constantCoeff_betaSeries (t : R) :
    PowerSeries.constantCoeff (betaSeries R t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_betaSeries, Nat.cast_zero, bGen_zero]

theorem alphaSeries_eq_seriesH (t : R) : alphaSeries R t = seriesH (plethysticMap R t) :=
  PowerSeries.ext fun n ↦ by rw [coeff_alphaSeries, coeff_seriesH, plethysticMap_of_stableHsymm]

theorem betaSeries_eq_seriesE (t : R) : betaSeries R t = seriesE (plethysticMap R t) :=
  PowerSeries.ext fun n ↦ by rw [coeff_betaSeries, coeff_seriesE, plethysticMap_of_stableEsymm]

theorem rescale_neg_one_betaSeries (t : R) :
    PowerSeries.rescale (-1 : SymmetricFunction R) (betaSeries R t) =
      seriesNegE (plethysticMap R t) :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_rescale, coeff_betaSeries, coeff_seriesNegE,
      plethysticMap_of_stableEsymm]

/-- Factorization `α_w(X; t) = σ_w(X) λ_{-t w}(X)`. -/
theorem alphaSeries_eq_seriesH_mul_seriesNegE (t : R) :
    alphaSeries R t = seriesH (AlgHom.id R (SymmetricFunction R)) *
      seriesNegE (degreeScaleAlgHom R t) :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_alphaSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_flip, qGen_natCast]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), coeff_seriesH,
      AlgHom.id_apply, coeff_seriesNegE, degreeScaleAlgHom_of, Algebra.smul_def, Algebra.smul_def,
      map_pow, map_neg, map_pow]
    ring

/-- Dual factorization `β_w(X; t) = λ_w(X) σ_{-t w}(X)`. -/
theorem betaSeries_eq_seriesE_mul_seriesH (t : R) :
    betaSeries R t = seriesE (AlgHom.id R (SymmetricFunction R)) *
      PowerSeries.rescale (-1 : SymmetricFunction R) (seriesH (degreeScaleAlgHom R t)) :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_betaSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_flip, bGen_natCast]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), coeff_seriesE,
      AlgHom.id_apply, PowerSeries.coeff_rescale, coeff_seriesH, degreeScaleAlgHom_of,
      Algebra.smul_def, Algebra.smul_def, map_pow, map_neg, map_pow]
    ring

/-- Generating-series reciprocity `α_w(X; t) β_{-w}(X; t) = 1` (`main.tex` eq. (2)). -/
@[simp] theorem alphaSeries_mul_betaSeries_neg (t : R) :
    alphaSeries R t * PowerSeries.rescale (-1 : SymmetricFunction R) (betaSeries R t) = 1 := by
  rw [alphaSeries_eq_seriesH, rescale_neg_one_betaSeries, seriesH_mul_seriesNegE]

private theorem map_seriesH {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (χ : A →ₐ[R] B) (φ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.map χ.toRingHom (seriesH φ) = seriesH (χ.comp φ) :=
  PowerSeries.ext fun n ↦ by rw [PowerSeries.coeff_map, coeff_seriesH, coeff_seriesH]; rfl

private theorem map_seriesE {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (χ : A →ₐ[R] B) (φ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.map χ.toRingHom (seriesE φ) = seriesE (χ.comp φ) :=
  PowerSeries.ext fun n ↦ by rw [PowerSeries.coeff_map, coeff_seriesE, coeff_seriesE]; rfl

private theorem map_seriesNegE {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (χ : A →ₐ[R] B) (φ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.map χ.toRingHom (seriesNegE φ) = seriesNegE (χ.comp φ) :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, coeff_seriesNegE, coeff_seriesNegE, map_mul, map_pow, map_neg,
      map_one]; rfl

private theorem plethysmAdd_comp_degreeScaleAlgHom {A : Type*} [CommRing A] [Algebra R A]
    (φ ψ : SymmetricFunction R →ₐ[R] A) (t : R) :
    (SymmetricFunction.plethysmAdd φ ψ).comp (degreeScaleAlgHom R t) =
      SymmetricFunction.plethysmAdd (φ.comp (degreeScaleAlgHom R t))
        (ψ.comp (degreeScaleAlgHom R t)) :=
  SymmetricFunction.algHom_ext fun r ↦ by
    simp only [AlgHom.comp_apply, degreeScaleAlgHom_of, map_smul, plethysmAdd_of_stableEsymm,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' : p.1 + p.2 = r + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hp', pow_add, smul_mul_smul_comm]

theorem map_plethysmAdd_alphaSeries {A : Type*} [CommRing A] [Algebra R A]
    (φ ψ : SymmetricFunction R →ₐ[R] A) (t : R) :
    PowerSeries.map (SymmetricFunction.plethysmAdd φ ψ).toRingHom (alphaSeries R t) =
      PowerSeries.map φ.toRingHom (alphaSeries R t) *
        PowerSeries.map ψ.toRingHom (alphaSeries R t) := by
  rw [alphaSeries_eq_seriesH_mul_seriesNegE, map_mul, map_mul, map_mul, map_seriesH, map_seriesH,
    map_seriesH, map_seriesNegE, map_seriesNegE, map_seriesNegE, AlgHom.comp_id, AlgHom.comp_id,
    AlgHom.comp_id, plethysmAdd_comp_degreeScaleAlgHom, seriesH_plethysmAdd,
    seriesNegE_plethysmAdd]
  ring

private theorem map_rescale_neg_one_seriesH {B : Type*} [CommRing B] [Algebra R B]
    (χ : SymmetricFunction R →ₐ[R] B) (t : R) :
    PowerSeries.map χ.toRingHom
      (PowerSeries.rescale (-1 : SymmetricFunction R) (seriesH (degreeScaleAlgHom R t))) =
      PowerSeries.rescale (-1 : B) (seriesH (χ.comp (degreeScaleAlgHom R t))) :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      coeff_seriesH, coeff_seriesH, map_mul, map_pow, map_neg, map_one]; rfl

theorem map_plethysmAdd_betaSeries {A : Type*} [CommRing A] [Algebra R A]
    (φ ψ : SymmetricFunction R →ₐ[R] A) (t : R) :
    PowerSeries.map (SymmetricFunction.plethysmAdd φ ψ).toRingHom (betaSeries R t) =
      PowerSeries.map φ.toRingHom (betaSeries R t) *
        PowerSeries.map ψ.toRingHom (betaSeries R t) := by
  rw [betaSeries_eq_seriesE_mul_seriesH, map_mul, map_mul, map_mul, map_seriesE, map_seriesE,
    map_seriesE, map_rescale_neg_one_seriesH, map_rescale_neg_one_seriesH,
    map_rescale_neg_one_seriesH, AlgHom.comp_id, AlgHom.comp_id, AlgHom.comp_id,
    plethysmAdd_comp_degreeScaleAlgHom, seriesE_plethysmAdd, seriesH_plethysmAdd, map_mul]
  ring

theorem map_antipode_alphaSeries {A : Type*} [CommRing A] [Algebra R A]
    (ψ : SymmetricFunction R →ₐ[R] A) (t : R) :
    PowerSeries.map (ψ.comp (antipodeAlgEquiv R).toAlgHom).toRingHom (alphaSeries R t) =
      PowerSeries.rescale (-1 : A) (PowerSeries.map ψ.toRingHom (betaSeries R t)) :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_alphaSeries,
      coeff_betaSeries, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, antipodeAlgEquiv_qGen, Int.natAbs_natCast, map_smul,
      Algebra.smul_def, map_pow, map_neg, map_one]
    rfl

theorem map_antipode_betaSeries {A : Type*} [CommRing A] [Algebra R A]
    (ψ : SymmetricFunction R →ₐ[R] A) (t : R) :
    PowerSeries.map (ψ.comp (antipodeAlgEquiv R).toAlgHom).toRingHom (betaSeries R t) =
      PowerSeries.rescale (-1 : A) (PowerSeries.map ψ.toRingHom (alphaSeries R t)) :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_alphaSeries,
      coeff_betaSeries, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, antipodeAlgEquiv_bGen, Int.natAbs_natCast, map_smul,
      Algebra.smul_def, map_pow, map_neg, map_one]
    rfl

/-- Single-variable sign identity `α_w[-s] = α_{-w}[s]`. -/
theorem map_evalAtAlgHom_neg_alphaSeries {A : Type*} [CommRing A] [Algebra R A] (s : A) (t : R) :
    PowerSeries.map (evalAtAlgHom R (-s)).toRingHom (alphaSeries R t) =
      PowerSeries.rescale (-1 : A)
        (PowerSeries.map (evalAtAlgHom R s).toRingHom (alphaSeries R t)) :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_alphaSeries,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      evalAtAlgHom_qGen, evalAtAlgHom_qGen]
    rcases n with _ | k
    · simp
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), Int.toNat_natCast,
        neg_eq_neg_one_mul s, mul_pow, Algebra.smul_def, Algebra.smul_def]
      ring

/-- Single-variable sign identity `β_w[-s] = β_{-w}[s]`. -/
theorem map_evalAtAlgHom_neg_betaSeries {A : Type*} [CommRing A] [Algebra R A] (s : A) (t : R) :
    PowerSeries.map (evalAtAlgHom R (-s)).toRingHom (betaSeries R t) =
      PowerSeries.rescale (-1 : A)
        (PowerSeries.map (evalAtAlgHom R s).toRingHom (betaSeries R t)) :=
  PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_betaSeries,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      evalAtAlgHom_bGen, evalAtAlgHom_bGen]
    rcases n with _ | k
    · simp
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), Int.toNat_natCast,
        neg_eq_neg_one_mul s, mul_pow, Algebra.smul_def, Algebra.smul_def]
      ring

end CommRingSeries

section FieldProp43
variable {F : Type*} [Field F]

/-- Parametric eigenvector action of `α_s^⊥` on `α_w`. -/
theorem map_alphaAdjointLaur_alphaSeries (s : LaurentPolynomial (SymmetricFunction F)) (t : F) :
    PowerSeries.map (alphaAdjointLaur F s).toRingHom (alphaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.map (evalAtAlgHom F s).toRingHom (alphaSeries F t) := by
  rw [alphaAdjointLaur_eq_symAdjointHGen, symAdjointHGen_eq_plethysmAdd,
    map_plethysmAdd_alphaSeries]

/-- Parametric eigenvector action of `α_s^⊥` on `β_w`. -/
theorem map_alphaAdjointLaur_betaSeries (s : LaurentPolynomial (SymmetricFunction F)) (t : F) :
    PowerSeries.map (alphaAdjointLaur F s).toRingHom (betaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.map (evalAtAlgHom F s).toRingHom (betaSeries F t) := by
  rw [alphaAdjointLaur_eq_symAdjointHGen, symAdjointHGen_eq_plethysmAdd,
    map_plethysmAdd_betaSeries]

/-- Parametric eigenvector action of `β_s^⊥` on `α_w`. -/
theorem map_betaAdjointLaur_alphaSeries (s : LaurentPolynomial (SymmetricFunction F)) (t : F) :
    PowerSeries.map (betaAdjointLaur F s).toRingHom (alphaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.map (evalAtAlgHom F s).toRingHom (betaSeries F t) := by
  conv_lhs => rw [← neg_neg s]
  rw [betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_neg_eq_plethysmSub, plethysmSub_def,
    map_plethysmAdd_alphaSeries, map_antipode_alphaSeries, map_evalAtAlgHom_neg_betaSeries]
  congr 1
  exact PowerSeries.ext fun n ↦ by
    simp [PowerSeries.coeff_rescale, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]

/-- Parametric eigenvector action of `β_s^⊥` on `β_w`. -/
theorem map_betaAdjointLaur_betaSeries (s : LaurentPolynomial (SymmetricFunction F)) (t : F) :
    PowerSeries.map (betaAdjointLaur F s).toRingHom (betaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.map (evalAtAlgHom F s).toRingHom (alphaSeries F t) := by
  conv_lhs => rw [← neg_neg s]
  rw [betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_neg_eq_plethysmSub, plethysmSub_def,
    map_plethysmAdd_betaSeries, map_antipode_betaSeries, map_evalAtAlgHom_neg_alphaSeries]
  congr 1
  exact PowerSeries.ext fun n ↦ by
    simp [PowerSeries.coeff_rescale, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]

/-- Proposition 4.3 (1): `α_z^⊥(α_w[X]) = α_w[X] α_w[z] = α_w[X + z]`. -/
theorem alphaAdjointZ_alphaSeries (t : F) :
    PowerSeries.map (alphaAdjointZ F).toRingHom (alphaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.map (evalZAlgHom F).toRingHom (alphaSeries F t) ∧
    PowerSeries.map (alphaAdjointZ F).toRingHom (alphaSeries F t) =
      PowerSeries.map (plethysticAddZ F).toRingHom (alphaSeries F t) :=
  ⟨by rw [alphaAdjointZ_def, map_alphaAdjointLaur_alphaSeries, ← evalZAlgHom_eq_evalAtAlgHom],
   by rw [alphaAdjointZ_eq_plethysticAddZ]⟩

/-- Proposition 4.3 (2): `β_z^⊥(α_w[X]) = α_w[X] β_w[z]`. -/
theorem betaAdjointZ_alphaSeries (t : F) :
    PowerSeries.map (betaAdjointZ F).toRingHom (alphaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.map (evalZAlgHom F).toRingHom (betaSeries F t) := by
  rw [betaAdjointZ_def, map_betaAdjointLaur_alphaSeries, ← evalZAlgHom_eq_evalAtAlgHom]

/-- Proposition 4.3 (3): `α_z^⊥(β_w[X]) = β_w[X] β_w[z] = β_w[X + z]`. -/
theorem alphaAdjointZ_betaSeries (t : F) :
    PowerSeries.map (alphaAdjointZ F).toRingHom (betaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.map (evalZAlgHom F).toRingHom (betaSeries F t) ∧
    PowerSeries.map (alphaAdjointZ F).toRingHom (betaSeries F t) =
      PowerSeries.map (plethysticAddZ F).toRingHom (betaSeries F t) :=
  ⟨by rw [alphaAdjointZ_def, map_alphaAdjointLaur_betaSeries, ← evalZAlgHom_eq_evalAtAlgHom],
   by rw [alphaAdjointZ_eq_plethysticAddZ]⟩

/-- Proposition 4.3 (4): `β_z^⊥(β_w[X]) = β_w[X] α_w[z]`. -/
theorem betaAdjointZ_betaSeries (t : F) :
    PowerSeries.map (betaAdjointZ F).toRingHom (betaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.map (evalZAlgHom F).toRingHom (alphaSeries F t) := by
  rw [betaAdjointZ_def, map_betaAdjointLaur_betaSeries, ← evalZAlgHom_eq_evalAtAlgHom]

/-- Proposition 4.3 (5): `α_{-z}^⊥(α_w[X]) = α_w[X] α_{-w}[z]`. -/
theorem alphaAdjointNegZ_alphaSeries (t : F) :
    PowerSeries.map (alphaAdjointNegZ F).toRingHom (alphaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.rescale (-1 : LaurentPolynomial (SymmetricFunction F))
          (PowerSeries.map (evalZAlgHom F).toRingHom (alphaSeries F t)) := by
  rw [alphaAdjointNegZ_def, map_alphaAdjointLaur_alphaSeries, map_evalAtAlgHom_neg_alphaSeries,
    ← evalZAlgHom_eq_evalAtAlgHom]

/-- Proposition 4.3 (6): `β_{-z}^⊥(α_w[X]) = α_w[X] β_{-w}[z] = α_w[X - z]`. -/
theorem betaAdjointNegZ_alphaSeries (t : F) :
    PowerSeries.map (betaAdjointNegZ F).toRingHom (alphaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.rescale (-1 : LaurentPolynomial (SymmetricFunction F))
          (PowerSeries.map (evalZAlgHom F).toRingHom (betaSeries F t)) ∧
    PowerSeries.map (betaAdjointNegZ F).toRingHom (alphaSeries F t) =
      PowerSeries.map (plethysticSubZ F).toRingHom (alphaSeries F t) :=
  ⟨by rw [betaAdjointNegZ_def, map_betaAdjointLaur_alphaSeries, map_evalAtAlgHom_neg_betaSeries,
        ← evalZAlgHom_eq_evalAtAlgHom],
   by rw [betaAdjointNegZ_eq_plethysticSubZ]⟩

/-- Proposition 4.3 (7): `α_{-z}^⊥(β_w[X]) = β_w[X] β_{-w}[z]`. -/
theorem alphaAdjointNegZ_betaSeries (t : F) :
    PowerSeries.map (alphaAdjointNegZ F).toRingHom (betaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.rescale (-1 : LaurentPolynomial (SymmetricFunction F))
          (PowerSeries.map (evalZAlgHom F).toRingHom (betaSeries F t)) := by
  rw [alphaAdjointNegZ_def, map_alphaAdjointLaur_betaSeries, map_evalAtAlgHom_neg_betaSeries,
    ← evalZAlgHom_eq_evalAtAlgHom]

/-- Proposition 4.3 (8): `β_{-z}^⊥(β_w[X]) = β_w[X] α_{-w}[z] = β_w[X - z]`. -/
theorem betaAdjointNegZ_betaSeries (t : F) :
    PowerSeries.map (betaAdjointNegZ F).toRingHom (betaSeries F t) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.rescale (-1 : LaurentPolynomial (SymmetricFunction F))
          (PowerSeries.map (evalZAlgHom F).toRingHom (alphaSeries F t)) ∧
    PowerSeries.map (betaAdjointNegZ F).toRingHom (betaSeries F t) =
      PowerSeries.map (plethysticSubZ F).toRingHom (betaSeries F t) :=
  ⟨by rw [betaAdjointNegZ_def, map_betaAdjointLaur_betaSeries, map_evalAtAlgHom_neg_alphaSeries,
        ← evalZAlgHom_eq_evalAtAlgHom],
   by rw [betaAdjointNegZ_eq_plethysticSubZ]⟩

/-- Parametric multiplication-commutation identity for `α_s^⊥` and `α_w[X]`. -/
theorem map_alphaAdjointLaur_mul_alphaSeries (s : LaurentPolynomial (SymmetricFunction F))
    (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (alphaAdjointLaur F s).toRingHom (alphaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.map (evalAtAlgHom F s).toRingHom (alphaSeries F t) *
        PowerSeries.C (alphaAdjointLaur F s G) := by
  rw [map_mul, map_alphaAdjointLaur_alphaSeries, PowerSeries.map_C]; rfl

/-- Parametric multiplication-commutation identity for `α_s^⊥` and `β_w[X]`. -/
theorem map_alphaAdjointLaur_mul_betaSeries (s : LaurentPolynomial (SymmetricFunction F))
    (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (alphaAdjointLaur F s).toRingHom (betaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.map (evalAtAlgHom F s).toRingHom (betaSeries F t) *
        PowerSeries.C (alphaAdjointLaur F s G) := by
  rw [map_mul, map_alphaAdjointLaur_betaSeries, PowerSeries.map_C]; rfl

/-- Parametric multiplication-commutation identity for `β_s^⊥` and `α_w[X]`. -/
theorem map_betaAdjointLaur_mul_alphaSeries (s : LaurentPolynomial (SymmetricFunction F))
    (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (betaAdjointLaur F s).toRingHom (alphaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.map (evalAtAlgHom F s).toRingHom (betaSeries F t) *
        PowerSeries.C (betaAdjointLaur F s G) := by
  rw [map_mul, map_betaAdjointLaur_alphaSeries, PowerSeries.map_C]; rfl

/-- Parametric multiplication-commutation identity for `β_s^⊥` and `β_w[X]`. -/
theorem map_betaAdjointLaur_mul_betaSeries (s : LaurentPolynomial (SymmetricFunction F))
    (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (betaAdjointLaur F s).toRingHom (betaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.map (evalAtAlgHom F s).toRingHom (alphaSeries F t) *
        PowerSeries.C (betaAdjointLaur F s G) := by
  rw [map_mul, map_betaAdjointLaur_betaSeries, PowerSeries.map_C]; rfl

/-- Commutation `α_z^⊥ (α_w[X] G) = α_w[X] α_w[z] (α_z^⊥ G)` (`main.tex` L723). -/
theorem alphaAdjointZ_mul_alphaSeries (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (alphaAdjointZ F).toRingHom (alphaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.map (evalZAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.C (alphaAdjointZ F G) := by
  rw [alphaAdjointZ_def, map_alphaAdjointLaur_mul_alphaSeries, ← evalZAlgHom_eq_evalAtAlgHom]

/-- Commutation `β_z^⊥ (α_w[X] G) = α_w[X] β_w[z] (β_z^⊥ G)` (`main.tex` L724). -/
theorem betaAdjointZ_mul_alphaSeries (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (betaAdjointZ F).toRingHom (alphaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.map (evalZAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.C (betaAdjointZ F G) := by
  rw [betaAdjointZ_def, map_betaAdjointLaur_mul_alphaSeries, ← evalZAlgHom_eq_evalAtAlgHom]

/-- Commutation `α_z^⊥ (β_w[X] G) = β_w[X] β_w[z] (α_z^⊥ G)` (`main.tex` L725). -/
theorem alphaAdjointZ_mul_betaSeries (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (alphaAdjointZ F).toRingHom (betaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.map (evalZAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.C (alphaAdjointZ F G) := by
  rw [alphaAdjointZ_def, map_alphaAdjointLaur_mul_betaSeries, ← evalZAlgHom_eq_evalAtAlgHom]

/-- Commutation `β_z^⊥ (β_w[X] G) = β_w[X] α_w[z] (β_z^⊥ G)` (`main.tex` L726). -/
theorem betaAdjointZ_mul_betaSeries (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (betaAdjointZ F).toRingHom (betaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.map (evalZAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.C (betaAdjointZ F G) := by
  rw [betaAdjointZ_def, map_betaAdjointLaur_mul_betaSeries, ← evalZAlgHom_eq_evalAtAlgHom]

/-- Commutation `α_{-z}^⊥ (α_w[X] G) = α_w[X] α_{-w}[z] (α_{-z}^⊥ G)` (`main.tex` L727). -/
theorem alphaAdjointNegZ_mul_alphaSeries (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (alphaAdjointNegZ F).toRingHom (alphaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.rescale (-1 : LaurentPolynomial (SymmetricFunction F))
          (PowerSeries.map (evalZAlgHom F).toRingHom (alphaSeries F t)) *
        PowerSeries.C (alphaAdjointNegZ F G) := by
  rw [alphaAdjointNegZ_def, map_alphaAdjointLaur_mul_alphaSeries, map_evalAtAlgHom_neg_alphaSeries,
    ← evalZAlgHom_eq_evalAtAlgHom]

/-- Commutation `β_{-z}^⊥ (α_w[X] G) = α_w[X] β_{-w}[z] (β_{-z}^⊥ G)` (`main.tex` L728). -/
theorem betaAdjointNegZ_mul_alphaSeries (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (betaAdjointNegZ F).toRingHom (alphaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (alphaSeries F t) *
        PowerSeries.rescale (-1 : LaurentPolynomial (SymmetricFunction F))
          (PowerSeries.map (evalZAlgHom F).toRingHom (betaSeries F t)) *
        PowerSeries.C (betaAdjointNegZ F G) := by
  rw [betaAdjointNegZ_def, map_betaAdjointLaur_mul_alphaSeries, map_evalAtAlgHom_neg_betaSeries,
    ← evalZAlgHom_eq_evalAtAlgHom]

/-- Commutation `α_{-z}^⊥ (β_w[X] G) = β_w[X] β_{-w}[z] (α_{-z}^⊥ G)` (`main.tex` L729). -/
theorem alphaAdjointNegZ_mul_betaSeries (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (alphaAdjointNegZ F).toRingHom (betaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.rescale (-1 : LaurentPolynomial (SymmetricFunction F))
          (PowerSeries.map (evalZAlgHom F).toRingHom (betaSeries F t)) *
        PowerSeries.C (alphaAdjointNegZ F G) := by
  rw [alphaAdjointNegZ_def, map_alphaAdjointLaur_mul_betaSeries, map_evalAtAlgHom_neg_betaSeries,
    ← evalZAlgHom_eq_evalAtAlgHom]

/-- Commutation `β_{-z}^⊥ (β_w[X] G) = β_w[X] α_{-w}[z] (β_{-z}^⊥ G)` (`main.tex` L730). -/
theorem betaAdjointNegZ_mul_betaSeries (t : F) (G : SymmetricFunction F) :
    PowerSeries.map (betaAdjointNegZ F).toRingHom (betaSeries F t * PowerSeries.C G) =
      PowerSeries.map (laurentCAlgHom F).toRingHom (betaSeries F t) *
        PowerSeries.rescale (-1 : LaurentPolynomial (SymmetricFunction F))
          (PowerSeries.map (evalZAlgHom F).toRingHom (alphaSeries F t)) *
        PowerSeries.C (betaAdjointNegZ F G) := by
  rw [betaAdjointNegZ_def, map_betaAdjointLaur_mul_betaSeries, map_evalAtAlgHom_neg_alphaSeries,
    ← evalZAlgHom_eq_evalAtAlgHom]

end FieldProp43
end GeneratingSeriesAndProp43

/-! ### 2. Theorem 4.4, `t`-Bernstein creation operators, and `t = 0` specialization -/

section VertexOperatorsAndBernstein

theorem coeff_ofPowerSeries_int {A : Type*} [Semiring A] (f : PowerSeries A) (m : ℤ) :
    (HahnSeries.ofPowerSeries ℤ A f).coeff m =
      if 0 ≤ m then PowerSeries.coeff m.toNat f else 0 := by
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [HahnSeries.ofPowerSeries_apply_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hm h,
      Int.toNat_natCast]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩
    exact hm (by have : (k : ℤ) = m := hk; omega)

private lemma coeff_C_mul_T {A : Type*} [Semiring A] (x : A) (m k : ℤ) :
    (LaurentPolynomial.C x * LaurentPolynomial.T m).coeff k = if k = m then x else 0 := by
  rw [← LaurentPolynomial.T_mul, LaurentPolynomial.coeff_T_mul, LaurentPolynomial.C_apply]
  simp_rw [sub_eq_zero]

private lemma laurentC_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (c : R) (x : A) :
    LaurentPolynomial.C (c • x) = c • LaurentPolynomial.C x := by
  rw [Algebra.smul_def, map_mul, ← LaurentPolynomial.algebraMap_apply, ← Algebra.smul_def]

private lemma laurentCoeff_add {A : Type*} [Semiring A] (p q : LaurentPolynomial A) (k : ℤ) :
    (p + q).coeff k = p.coeff k + q.coeff k := rfl

private lemma laurentCoeff_smul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (c : R) (p : LaurentPolynomial A) (k : ℤ) : (c • p).coeff k = c • p.coeff k := by
  rw [Algebra.smul_def, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.coeff_C_mul,
    Algebra.smul_def]

private lemma laurentCoeff_sum {ι A : Type*} [Semiring A] (s : Finset ι)
    (f : ι → LaurentPolynomial A) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentCoeff_add, ih]

private lemma sum_le_raiseBound (v : List ℤ) : v.sum ≤ (raiseBound v : ℤ) := by
  induction v with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, raiseBound_def, Nat.cast_sum]
    have hsum : (∑ s : Fin (a :: l).length, (((a :: l).get s).natAbs : ℤ)) =
        (a.natAbs : ℤ) + ∑ s : Fin l.length, ((l.get s).natAbs : ℤ) := by
      change (∑ s : Fin (l.length + 1), (((a :: l).get s).natAbs : ℤ)) = _
      rw [Fin.sum_univ_succ]; rfl
    have hl : (∑ s : Fin l.length, ((l.get s).natAbs : ℤ)) = (raiseBound l : ℤ) := by
      rw [raiseBound_def, Nat.cast_sum]
    have ha : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
    rw [hsum, hl]; linarith

section ParametricBernstein
variable {R : Type*} [CommRing R]

/-- General raising-operator sum `∑_f (∏_{i<j} wt (f_{ij})) • ∏_s gen (raiseShift v f s)`. -/
noncomputable def generalRaiseComp (gen : ℤ → SymmetricFunction R) (wt : ℕ → R) (v : List ℤ) :
    SymmetricFunction R :=
  ∑ f : RaiseCfg v.length (raiseBound v),
    (∏ p : RaisePair v.length, wt (f p)) •
      ∏ s : Fin v.length, gen (raiseShift (fun s ↦ v.get s) f s)

theorem generalRaiseComp_def (gen : ℤ → SymmetricFunction R) (wt : ℕ → R) (v : List ℤ) :
    generalRaiseComp gen wt v = ∑ f : RaiseCfg v.length (raiseBound v),
      (∏ p : RaisePair v.length, wt (f p)) •
        ∏ s : Fin v.length, gen (raiseShift (fun s ↦ v.get s) f s) := (rfl)

theorem generalRaiseComp_eq_hlQComp (t : R) (v : List ℤ) :
    generalRaiseComp (qGen R t) (raiseWeight t) v = hlQComp R t v := by
  rw [generalRaiseComp_def, hlQComp_def]

theorem generalRaiseComp_eq_hlBComp (t : R) (v : List ℤ) :
    generalRaiseComp (bGen R t) (raiseWeight t) v = hlBComp R t v := by
  rw [generalRaiseComp_def, hlBComp_def]

private theorem sum_raiseShift_ge_aux {m M : ℕ} (v : Fin m → ℤ) (f : RaiseCfg m M) (j : Fin m) :
    ∑ s ∈ univ.filter (j ≤ ·), raiseShift v f s =
      (∑ s ∈ univ.filter (j ≤ ·), v s) -
        ∑ q : RaisePair m, if q.1.1 < j ∧ j ≤ q.1.2 then (f q : ℤ) else 0 := by
  have hsplit (s : Fin m) : raiseShift v f s = v s +
      ((∑ q : RaisePair m, if q.1.1 = s then (f q : ℤ) else 0) -
        ∑ q : RaisePair m, if q.1.2 = s then (f q : ℤ) else 0) := by
    rw [raiseShift_def]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ s ∈ univ.filter (j ≤ ·),
      ∑ q : RaisePair m, (if q.1.1 = s then (f q : ℤ) else 0) =
      ∑ q : RaisePair m, if j ≤ q.1.1 then (f q : ℤ) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.sum_filter, Finset.sum_eq_single q.1.1] <;>
        [simp; (intro _ _ ha; simp [Ne.symm ha]); (intro h; exact absurd (mem_univ _) h)]
  have hs2 : ∑ s ∈ univ.filter (j ≤ ·),
      ∑ q : RaisePair m, (if q.1.2 = s then (f q : ℤ) else 0) =
      ∑ q : RaisePair m, if j ≤ q.1.2 then (f q : ℤ) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [Finset.sum_filter, Finset.sum_eq_single q.1.2] <;>
        [simp; (intro _ _ ha; simp [Ne.symm ha]); (intro h; exact absurd (mem_univ _) h)]
  rw [hs1, hs2, ← Finset.sum_sub_distrib]
  have hpair (q : RaisePair m) :
      (if j ≤ q.1.1 then (f q : ℤ) else 0) - (if j ≤ q.1.2 then (f q : ℤ) else 0) =
        -(if q.1.1 < j ∧ j ≤ q.1.2 then (f q : ℤ) else 0) := by
    by_cases h1 : j ≤ q.1.1
    · simp [h1, h1.trans q.2.le, not_lt.mpr h1]
    · by_cases h2 : j ≤ q.1.2 <;> simp [h1, h2, lt_of_not_ge h1]
  simp_rw [hpair, Finset.sum_neg_distrib, ← sub_eq_add_neg]

private theorem prod_gen_raiseShift_eq_zero_of_gt (gen : ℤ → SymmetricFunction R)
    (hneg : ∀ m : ℤ, m < 0 → gen m = 0) (v : List ℤ) {K : ℕ} (f : RaiseCfg v.length K)
    (hexp : ∃ p : RaisePair v.length, raiseBound v < (f p : ℕ)) :
    (∏ s : Fin v.length, gen (raiseShift (fun s ↦ v.get s) f s)) = 0 := by
  rcases hexp with ⟨p, hp⟩
  have htail := sum_raiseShift_ge_aux (fun s ↦ v.get s) f p.1.2
  have hle1 : (∑ s ∈ univ.filter (p.1.2 ≤ ·), v.get s) ≤ (raiseBound v : ℤ) :=
    (Finset.sum_le_sum fun _ _ ↦ Int.le_natAbs).trans <|
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Int.natCast_nonneg _).trans_eq <| by
        rw [raiseBound_def, Nat.cast_sum]
  have hmem : (f p : ℤ) ≤
      ∑ q : RaisePair v.length, if q.1.1 < p.1.2 ∧ p.1.2 ≤ q.1.2 then (f q : ℤ) else 0 :=
    (Finset.single_le_sum (fun q _ ↦ by split_ifs <;> positivity) (mem_univ p)).trans_eq'
      (by simp [p.2])
  have hsum_neg : ∑ s ∈ univ.filter (p.1.2 ≤ ·), raiseShift (fun s ↦ v.get s) f s < 0 := by
    have hpz : (raiseBound v : ℤ) < (f p : ℤ) := Int.ofNat_lt.mpr hp
    linarith
  have hex : ∃ s ∈ univ.filter (p.1.2 ≤ ·), raiseShift (fun s ↦ v.get s) f s < 0 := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonneg hall]
  rcases hex with ⟨s, _, hs⟩
  exact Finset.prod_eq_zero (mem_univ s) (hneg _ hs)

theorem generalRaiseComp_eq_sum_of_le (gen : ℤ → SymmetricFunction R)
    (hneg : ∀ m : ℤ, m < 0 → gen m = 0) (wt : ℕ → R) (v : List ℤ) {M : ℕ}
    (hM : raiseBound v ≤ M) :
    generalRaiseComp gen wt v = ∑ f : RaiseCfg v.length M,
      (∏ p : RaisePair v.length, wt (f p)) •
        ∏ s : Fin v.length, gen (raiseShift (fun s ↦ v.get s) f s) := by
  let emb : RaiseCfg v.length (raiseBound v) ↪ RaiseCfg v.length M :=
    ⟨fun f p ↦ Fin.castLE (Nat.succ_le_succ hM) (f p), fun f g hfg ↦ funext fun p ↦
      Fin.ext (by simpa using congrArg Fin.val (congrFun hfg p))⟩
  have hemb_sum :
      (∑ f : RaiseCfg v.length (raiseBound v),
        (∏ p : RaisePair v.length, wt (f p)) •
          ∏ s : Fin v.length, gen (raiseShift (fun s ↦ v.get s) f s)) =
      ∑ g ∈ univ.map emb,
        (∏ p : RaisePair v.length, wt (g p)) •
          ∏ s : Fin v.length, gen (raiseShift (fun s ↦ v.get s) g s) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hwt : (∏ p : RaisePair v.length, wt (f p)) =
        ∏ p : RaisePair v.length, wt (emb f p) :=
      Finset.prod_congr rfl fun _ _ ↦ rfl
    have hshift (s : Fin v.length) :
        raiseShift (fun idx ↦ v.get idx) f s =
          raiseShift (fun idx ↦ v.get idx) (emb f) s := by
      rw [raiseShift_def, raiseShift_def]; rfl
    rw [hwt]
    exact congrArg (_ • ·) (Finset.prod_congr rfl fun s _ ↦ congrArg gen (hshift s))
  rw [generalRaiseComp_def, hemb_sum]
  refine Finset.sum_subset (subset_univ _) fun g _ hg ↦ ?_
  by_cases hbd : ∀ p, (g p : ℕ) ≤ raiseBound v
  · exfalso; exact hg (Finset.mem_map.mpr
      ⟨fun p ↦ ⟨g p, Nat.lt_succ_of_le (hbd p)⟩, mem_univ _, funext fun _ ↦ rfl⟩)
  · push Not at hbd; rw [prod_gen_raiseShift_eq_zero_of_gt gen hneg v g hbd, smul_zero]

private def raisePairSuccEquiv (m : ℕ) : Fin m ⊕ RaisePair m ≃ RaisePair (m + 1) where
  toFun
    | .inl i => ⟨(0, i.succ), Fin.succ_pos i⟩
    | .inr p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩
  invFun q :=
    have hj0 : q.1.2 ≠ 0 := ((Fin.zero_le q.1.1).trans_lt q.2).ne'
    if h0 : q.1.1 = 0 then .inl (q.1.2.pred hj0)
    else .inr ⟨(q.1.1.pred h0, q.1.2.pred hj0), by
      have h := q.2
      rwa [← Fin.succ_pred q.1.1 h0, ← Fin.succ_pred q.1.2 hj0, Fin.succ_lt_succ_iff] at h⟩
  left_inv x := by cases x <;> simp [Fin.succ_ne_zero]
  right_inv := fun ⟨⟨i, _⟩, _⟩ ↦ by by_cases hi0 : i = 0 <;> simp [hi0, Fin.succ_pred]

private def combineRaiseCfg {m M : ℕ} (r : Fin m → Fin (M + 1)) (f : RaiseCfg m M) :
    RaiseCfg (m + 1) M :=
  fun q ↦ Sum.elim r f ((raisePairSuccEquiv m).symm q)

private def raiseCfgSuccEquiv (m M : ℕ) :
    (Fin m → Fin (M + 1)) × RaiseCfg m M ≃ RaiseCfg (m + 1) M where
  toFun rf := combineRaiseCfg rf.1 rf.2
  invFun g := (fun i ↦ g ((raisePairSuccEquiv m) (.inl i)),
    fun p ↦ g ((raisePairSuccEquiv m) (.inr p)))
  left_inv rf := by ext x <;> simp [combineRaiseCfg]
  right_inv g := funext fun q ↦ by
    dsimp only [combineRaiseCfg]
    rcases h : (raisePairSuccEquiv m).symm q with i | p <;>
      { have hq := congrArg (raisePairSuccEquiv m) h
        simp only [Equiv.apply_symm_apply] at hq
        exact congrArg g hq.symm }

private lemma raiseShift_combineRaiseCfg_zero {m M : ℕ} (n : ℤ) (v : Fin m → ℤ)
    (r : Fin m → Fin (M + 1)) (f : RaiseCfg m M) :
    raiseShift (Fin.cons n v) (combineRaiseCfg r f) 0 = n + ∑ i : Fin m, (r i : ℤ) := by
  rw [raiseShift_def, Fin.cons_zero, ← Equiv.sum_comp (raisePairSuccEquiv m),
    Fintype.sum_sum_type, ← Equiv.sum_comp (raisePairSuccEquiv m), Fintype.sum_sum_type]
  have h1 : (∑ i : Fin m,
      if ((raisePairSuccEquiv m) (.inl i)).1.1 = 0
      then (combineRaiseCfg r f ((raisePairSuccEquiv m) (.inl i)) : ℤ) else 0) =
      ∑ i : Fin m, (r i : ℤ) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [raisePairSuccEquiv, combineRaiseCfg]
  have h2 : (∑ p : RaisePair m,
      if ((raisePairSuccEquiv m) (.inr p)).1.1 = 0
      then (combineRaiseCfg r f ((raisePairSuccEquiv m) (.inr p)) : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [raisePairSuccEquiv, Fin.succ_ne_zero]
  have h3 : (∑ i : Fin m,
      if ((raisePairSuccEquiv m) (.inl i)).1.2 = 0
      then (combineRaiseCfg r f ((raisePairSuccEquiv m) (.inl i)) : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [raisePairSuccEquiv, Fin.succ_ne_zero]
  have h4 : (∑ p : RaisePair m,
      if ((raisePairSuccEquiv m) (.inr p)).1.2 = 0
      then (combineRaiseCfg r f ((raisePairSuccEquiv m) (.inr p)) : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [raisePairSuccEquiv, Fin.succ_ne_zero]
  rw [h1, h2, h3, h4]; ring

private lemma raiseShift_combineRaiseCfg_succ {m M : ℕ} (n : ℤ) (v : Fin m → ℤ)
    (r : Fin m → Fin (M + 1)) (f : RaiseCfg m M) (s : Fin m) :
    raiseShift (Fin.cons n v) (combineRaiseCfg r f) s.succ = raiseShift v f s - (r s : ℤ) := by
  rw [raiseShift_def, raiseShift_def, Fin.cons_succ, ← Equiv.sum_comp (raisePairSuccEquiv m),
    Fintype.sum_sum_type, ← Equiv.sum_comp (raisePairSuccEquiv m), Fintype.sum_sum_type]
  have h1 : (∑ i : Fin m,
      if ((raisePairSuccEquiv m) (.inl i)).1.1 = s.succ
      then (combineRaiseCfg r f ((raisePairSuccEquiv m) (.inl i)) : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [raisePairSuccEquiv, (Fin.succ_ne_zero s).symm]
  have h2 : (∑ p : RaisePair m,
      if ((raisePairSuccEquiv m) (.inr p)).1.1 = s.succ
      then (combineRaiseCfg r f ((raisePairSuccEquiv m) (.inr p)) : ℤ) else 0) =
      ∑ p : RaisePair m, if p.1.1 = s then (f p : ℤ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [raisePairSuccEquiv, combineRaiseCfg, Fin.succ_inj]
  have h3 : (∑ i : Fin m,
      if ((raisePairSuccEquiv m) (.inl i)).1.2 = s.succ
      then (combineRaiseCfg r f ((raisePairSuccEquiv m) (.inl i)) : ℤ) else 0) = (r s : ℤ) :=
    (Finset.sum_eq_single s (fun _ _ his ↦ by simp [raisePairSuccEquiv, Fin.succ_inj, his])
      (fun hs ↦ absurd (mem_univ s) hs)).trans (by simp [raisePairSuccEquiv, combineRaiseCfg])
  have h4 : (∑ p : RaisePair m,
      if ((raisePairSuccEquiv m) (.inr p)).1.2 = s.succ
      then (combineRaiseCfg r f ((raisePairSuccEquiv m) (.inr p)) : ℤ) else 0) =
      ∑ p : RaisePair m, if p.1.2 = s then (f p : ℤ) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [raisePairSuccEquiv, combineRaiseCfg, Fin.succ_inj]
  rw [h1, h2, h3, h4]; ring

private lemma prod_wt_combineRaiseCfg (wt : ℕ → R) {m M : ℕ}
    (r : Fin m → Fin (M + 1)) (f : RaiseCfg m M) :
    (∏ q : RaisePair (m + 1), wt (combineRaiseCfg r f q)) =
      (∏ i : Fin m, wt (r i)) * (∏ p : RaisePair m, wt (f p)) := by
  rw [← Equiv.prod_comp (raisePairSuccEquiv m), Fintype.prod_sum_type]; simp [combineRaiseCfg]

private lemma prod_T_neg {A : Type*} [CommRing A] {m : ℕ} (r : Fin m → ℕ) :
    (∏ s : Fin m, (LaurentPolynomial.T (-(r s : ℤ)) : LaurentPolynomial A)) =
      LaurentPolynomial.T (-(∑ s : Fin m, (r s : ℤ))) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, ih (fun s ↦ r s.succ), Fin.sum_univ_succ,
      ← LaurentPolynomial.T_add, ← neg_add]

/-- Parametric creation-step theorem: applying `∑_{i=0}^D gen(n + i) * [T (-i)] adj(G)` to
`G = generalRaiseComp gen wt v` produces `generalRaiseComp gen wt (n :: v)`. -/
theorem generalBernstein_raiseComp (gen : ℤ → SymmetricFunction R)
    (hneg : ∀ m : ℤ, m < 0 → gen m = 0) (wt : ℕ → R)
    (adj : SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R))
    (hadj_coeff : ∀ (k : ℤ) (G : SymmetricFunction R), (symDegBound G : ℤ) < k →
      (adj G).coeff (-k) = 0)
    (hadj_gen : ∀ a : ℤ, adj (gen a) =
      ∑ r ∈ Finset.range (a.toNat + 1),
        wt r • (LaurentPolynomial.C (gen (a - r)) * LaurentPolynomial.T (-(r : ℤ))))
    (n : ℤ) (v : List ℤ) :
    (∑ i ∈ Finset.range (symDegBound (generalRaiseComp gen wt v) + 1),
      gen (n + i) * (adj (generalRaiseComp gen wt v)).coeff (-(i : ℤ))) =
      generalRaiseComp gen wt (n :: v) := by
  let k := v.length
  let B := n.natAbs + raiseBound v
  have hrb_cons : raiseBound (n :: v) = B := by
    dsimp only [B]; rw [raiseBound_def]
    change (∑ s : Fin (k + 1), ((n :: v).get s).natAbs) = n.natAbs + raiseBound v
    rw [Fin.sum_univ_succ, raiseBound_def]; rfl
  let M := B + Fintype.card (RaisePair k) * raiseBound v
  have hB_le_M : B ≤ M := Nat.le_add_right _ _
  have hrb_le_M : raiseBound v ≤ M := (Nat.le_add_left _ _).trans hB_le_M
  let D := max (symDegBound (generalRaiseComp gen wt v)) (k * M)
  have hsum_ext :
      (∑ i ∈ Finset.range (symDegBound (generalRaiseComp gen wt v) + 1),
        gen (n + i) * (adj (generalRaiseComp gen wt v)).coeff (-(i : ℤ))) =
      ∑ i ∈ Finset.range (D + 1),
        gen (n + i) * (adj (generalRaiseComp gen wt v)).coeff (-(i : ℤ)) :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun i _ hni ↦ by
      rw [hadj_coeff i _ (by rw [Finset.mem_range] at hni; omega), mul_zero]
  have hget_cons : (fun s : Fin (n :: v).length ↦ (n :: v).get s) =
      Fin.cons n (fun j : Fin k ↦ v.get j) := by
    ext s; cases s using Fin.cases <;> rfl
  rw [hsum_ext, generalRaiseComp_eq_sum_of_le gen hneg wt (n :: v) (hrb_cons.le.trans hB_le_M)]
  simp_rw [hget_cons]
  have hshift_le (f : RaiseCfg k (raiseBound v)) (s : Fin k) :
      (raiseShift (fun idx ↦ v.get idx) f s).toNat ≤ M := by
    have hv_le : v.get s ≤ (raiseBound v : ℤ) :=
      Int.le_natAbs.trans <| Int.ofNat_le.mpr <|
        (Finset.single_le_sum (f := fun s ↦ (v.get s).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (mem_univ s)).trans_eq (raiseBound_def v).symm
    have hp_le : (∑ p : RaisePair k, if p.1.1 = s then (f p : ℤ) else 0) ≤
        Fintype.card (RaisePair k) * (raiseBound v : ℤ) := by
      calc (∑ p : RaisePair k, if p.1.1 = s then (f p : ℤ) else 0)
        _ ≤ ∑ _ : RaisePair k, (raiseBound v : ℤ) :=
          Finset.sum_le_sum fun p _ ↦ by
            split_ifs
            · exact Int.ofNat_le.mpr (Nat.lt_succ_iff.mp (f p).isLt)
            · exact Nat.cast_nonneg _
        _ = (Fintype.card (RaisePair k) : ℤ) * (raiseBound v : ℤ) := by simp
    have hnonneg : 0 ≤ ∑ p : RaisePair k, if p.1.2 = s then (f p : ℤ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have htot : raiseShift (fun idx ↦ v.get idx) f s ≤ (M : ℤ) := by
      rw [raiseShift_def]
      have hBM : raiseBound v + Fintype.card (RaisePair k) * raiseBound v ≤ M := by
        dsimp only [M, B]; omega
      linarith [Int.ofNat_le.mpr hBM]
    omega
  have hadj_factor (f : RaiseCfg k (raiseBound v)) (s : Fin k) :
      adj (gen (raiseShift (fun idx ↦ v.get idx) f s)) =
        ∑ r : Fin (M + 1),
          wt (r : ℕ) • (LaurentPolynomial.C (gen (raiseShift (fun idx ↦ v.get idx) f s - (r : ℕ))) *
            LaurentPolynomial.T (-((r : ℕ) : ℤ))) := by
    set a := raiseShift (fun idx ↦ v.get idx) f s
    by_cases ha : a < 0
    · rw [hneg a ha, map_zero]
      exact (Finset.sum_eq_zero fun r _ ↦ by
        rw [hneg (a - ((r : ℕ) : ℤ)) (by omega), map_zero, zero_mul, smul_zero]).symm
    · rw [hadj_gen a, Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hshift_le f s)))
        (fun r _ hnr ↦ by
          rw [hneg (a - (r : ℤ)) (by rw [Finset.mem_range] at hnr; omega),
            map_zero, zero_mul, smul_zero]),
        ← Fin.sum_univ_eq_sum_range
          (fun r : ℕ ↦ wt r • (LaurentPolynomial.C (gen (a - r)) * LaurentPolynomial.T (-(r : ℤ))))
          (M + 1)]
  have hexp_f (f : RaiseCfg k (raiseBound v)) :
      (∑ i ∈ Finset.range (D + 1),
        gen (n + i) *
          (adj ((∏ p : RaisePair k, wt (f p)) •
            ∏ s : Fin k, gen (raiseShift (fun idx ↦ v.get idx) f s))).coeff (-(i : ℤ))) =
      ∑ r : Fin k → Fin (M + 1),
        (∏ q : RaisePair (k + 1), wt (combineRaiseCfg r
          (fun p ↦ Fin.castLE (Nat.succ_le_succ hrb_le_M) (f p)) q)) •
          ∏ idx : Fin (k + 1),
            gen (raiseShift (Fin.cons n (fun j ↦ v.get j))
              (combineRaiseCfg r (fun p ↦ Fin.castLE (Nat.succ_le_succ hrb_le_M) (f p))) idx) := by
    let fM : RaiseCfg k M := fun p ↦ Fin.castLE (Nat.succ_le_succ hrb_le_M) (f p)
    have hfM_shift (s : Fin k) :
        raiseShift (fun idx ↦ v.get idx) fM s = raiseShift (fun idx ↦ v.get idx) f s := by
      simp [raiseShift_def, fM]
    have hprod_adj :
        adj ((∏ p : RaisePair k, wt (f p)) •
          ∏ s : Fin k, gen (raiseShift (fun idx ↦ v.get idx) f s)) =
        ∑ r : Fin k → Fin (M + 1),
          ((∏ i : Fin k, wt (r i)) * ∏ p : RaisePair k, wt (fM p)) •
            (LaurentPolynomial.C
              (∏ s : Fin k, gen (raiseShift (fun idx ↦ v.get idx) fM s - ((r s : ℕ) : ℤ))) *
              LaurentPolynomial.T (-(∑ s : Fin k, ((r s : ℕ) : ℤ)))) := by
      rw [map_smul, map_prod]
      simp_rw [hadj_factor f, Fintype.prod_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsmul_prod :
          (∏ s : Fin k,
            wt (r s : ℕ) •
              (LaurentPolynomial.C
                (gen (raiseShift (fun idx ↦ v.get idx) f s - ((r s : ℕ) : ℤ))) *
                LaurentPolynomial.T (-((r s : ℕ) : ℤ)))) =
          (∏ s : Fin k, wt (r s : ℕ)) •
            (LaurentPolynomial.C
              (∏ s : Fin k, gen (raiseShift (fun idx ↦ v.get idx) fM s - ((r s : ℕ) : ℤ))) *
              LaurentPolynomial.T (-(∑ s : Fin k, ((r s : ℕ) : ℤ)))) := by
        simp_rw [← hfM_shift, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
        rw [prod_T_neg (fun s ↦ (r s : ℕ)), ← Algebra.smul_def]
      rw [hsmul_prod, smul_smul, mul_comm (∏ p : RaisePair k, wt (f p))]; rfl
    rw [hprod_adj]
    simp_rw [laurentCoeff_sum, laurentCoeff_smul, coeff_C_mul_T, Finset.mul_sum, mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_le : ∑ s : Fin k, (r s : ℕ) ≤ D := by
      calc ∑ s : Fin k, (r s : ℕ)
        _ ≤ ∑ _ : Fin k, M := Finset.sum_le_sum fun s _ ↦ Nat.lt_succ_iff.mp (r s).isLt
        _ = k * M := by simp
        _ ≤ D := le_max_right _ _
    rw [Finset.sum_eq_single (∑ s : Fin k, (r s : ℕ))]
    · have heq : -(∑ s : Fin k, ((r s : ℕ) : ℤ)) = -((∑ s : Fin k, (r s : ℕ) : ℕ) : ℤ) := by
        push_cast; rfl
      rw [← heq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Fin.prod_univ_succ,
        raiseShift_combineRaiseCfg_zero, prod_wt_combineRaiseCfg]
      refine congrArg (_ • ·)
        (congr (congrArg (· * ·) (congrArg gen (by push_cast; rfl))) ?_)
      exact Finset.prod_congr rfl fun s _ ↦
        congrArg gen (raiseShift_combineRaiseCfg_succ n _ r fM s).symm
    · intro i _ hne
      have hne' : -(i : ℤ) ≠ -(∑ s : Fin k, ((r s : ℕ) : ℤ)) := by
        intro heq; apply hne
        have : (i : ℤ) = ∑ s : Fin k, ((r s : ℕ) : ℤ) := by
          have := neg_inj.mp heq; simpa using this
        exact_mod_cast this
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero, smul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le)) hmem
  let embM : RaiseCfg k (raiseBound v) ↪ RaiseCfg k M :=
    ⟨fun f p ↦ Fin.castLE (Nat.succ_le_succ hrb_le_M) (f p), fun f g hfg ↦ funext fun p ↦
      Fin.ext (by simpa using congrArg Fin.val (congrFun hfg p))⟩
  rw [generalRaiseComp_def]
  calc (∑ i ∈ Finset.range (D + 1),
      gen (n + i) *
        (adj (∑ f : RaiseCfg k (raiseBound v),
          (∏ p : RaisePair k, wt (f p)) •
            ∏ s : Fin k, gen (raiseShift (fun s ↦ v.get s) f s))).coeff (-(i : ℤ)))
    _ = ∑ f : RaiseCfg k (raiseBound v), ∑ i ∈ Finset.range (D + 1),
        gen (n + i) *
          (adj ((∏ p : RaisePair k, wt (f p)) •
            ∏ s : Fin k, gen (raiseShift (fun s ↦ v.get s) f s))).coeff (-(i : ℤ)) := by
      simp_rw [map_sum, laurentCoeff_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ f : RaiseCfg k (raiseBound v),
        ∑ r : Fin k → Fin (M + 1),
          (∏ q : RaisePair (k + 1), wt (combineRaiseCfg r (embM f) q)) •
            ∏ idx : Fin (k + 1),
              gen (raiseShift (Fin.cons n (fun j ↦ v.get j)) (combineRaiseCfg r (embM f)) idx) :=
      Finset.sum_congr rfl fun f _ ↦ hexp_f f
    _ = ∑ f : RaiseCfg k M,
        ∑ r : Fin k → Fin (M + 1),
          (∏ q : RaisePair (k + 1), wt (combineRaiseCfg r f q)) •
            ∏ idx : Fin (k + 1),
              gen (raiseShift (Fin.cons n (fun j ↦ v.get j)) (combineRaiseCfg r f) idx) := by
      have hemb2 :
          (∑ f : RaiseCfg k (raiseBound v),
            ∑ r : Fin k → Fin (M + 1),
              (∏ q : RaisePair (k + 1), wt (combineRaiseCfg r (embM f) q)) •
                ∏ idx : Fin (k + 1),
                  gen (raiseShift (Fin.cons n (fun j ↦ v.get j))
                    (combineRaiseCfg r (embM f)) idx)) =
          ∑ g ∈ univ.map embM,
            ∑ r : Fin k → Fin (M + 1),
              (∏ q : RaisePair (k + 1), wt (combineRaiseCfg r g q)) •
                ∏ idx : Fin (k + 1),
                  gen (raiseShift (Fin.cons n (fun j ↦ v.get j)) (combineRaiseCfg r g) idx) := by
        rw [Finset.sum_map]
      rw [hemb2]
      refine Finset.sum_subset (subset_univ _) fun g _ hg ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hbd : ∀ p, (g p : ℕ) ≤ raiseBound v
      · exfalso; exact hg (Finset.mem_map.mpr
          ⟨fun p ↦ ⟨g p, Nat.lt_succ_of_le (hbd p)⟩, mem_univ _, funext fun _ ↦ rfl⟩)
      · push Not at hbd
        have hzero : (∏ idx : Fin (k + 1),
            gen (raiseShift (Fin.cons n (fun j ↦ v.get j)) (combineRaiseCfg r g) idx)) = 0 := by
          rcases hbd with ⟨p, hp⟩
          let q : RaisePair (k + 1) := (raisePairSuccEquiv k) (.inr p)
          have hqn : q.1.2 = p.1.2.succ := rfl
          have htail := sum_raiseShift_ge_aux (Fin.cons n (fun j ↦ v.get j))
            (combineRaiseCfg r g) q.1.2
          have hsum_v : (∑ s ∈ univ.filter (q.1.2 ≤ ·), Fin.cons n (fun j ↦ v.get j) s) ≤
              (raiseBound v : ℤ) := by
            have hbi : ∑ idx ∈ univ.filter (q.1.2 ≤ ·), Fin.cons n (fun j ↦ v.get j) idx =
                ∑ s ∈ univ.filter (p.1.2 ≤ ·), v.get s := by
              refine Finset.sum_bij
                (fun idx hidx ↦ idx.pred (by
                  have hle : q.1.2 ≤ idx := (mem_filter.mp hidx).2
                  rw [hqn] at hle; exact Fin.ne_of_gt (lt_of_lt_of_le (Fin.succ_pos _) hle)))
                (fun idx hidx ↦ mem_filter.mpr ⟨mem_univ _, by
                  have hle : q.1.2 ≤ idx := (mem_filter.mp hidx).2
                  rw [← Fin.succ_le_succ_iff, Fin.succ_pred, ← hqn]
                  exact hle⟩)
                (fun a₁ h₁ a₂ h₂ h ↦ by
                  have ha1 : a₁ ≠ 0 := by
                    have hle : q.1.2 ≤ a₁ := (mem_filter.mp h₁).2
                    rw [hqn] at hle; exact Fin.ne_of_gt (lt_of_lt_of_le (Fin.succ_pos _) hle)
                  have ha2 : a₂ ≠ 0 := by
                    have hle : q.1.2 ≤ a₂ := (mem_filter.mp h₂).2
                    rw [hqn] at hle; exact Fin.ne_of_gt (lt_of_lt_of_le (Fin.succ_pos _) hle)
                  simpa [Fin.succ_pred] using congrArg Fin.succ h)
                (fun s hs ↦ ⟨s.succ, mem_filter.mpr ⟨mem_univ _, by
                    rw [hqn, Fin.succ_le_succ_iff]; exact (mem_filter.mp hs).2⟩,
                  Fin.pred_succ s⟩)
                (fun idx hidx ↦ by
                  have hne : idx ≠ 0 := by
                    have hle : q.1.2 ≤ idx := (mem_filter.mp hidx).2
                    rw [hqn] at hle; exact Fin.ne_of_gt (lt_of_lt_of_le (Fin.succ_pos _) hle)
                  conv_lhs => rw [← Fin.succ_pred idx hne]
                  rw [Fin.cons_succ])
            rw [hbi]
            exact (Finset.sum_le_sum fun _ _ ↦ Int.le_natAbs).trans <|
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Int.natCast_nonneg _).trans_eq <| by
                rw [raiseBound_def, Nat.cast_sum]
          have hmem : (g p : ℤ) ≤ ∑ q' : RaisePair (k + 1),
              if q'.1.1 < q.1.2 ∧ q.1.2 ≤ q'.1.2 then (combineRaiseCfg r g q' : ℤ) else 0 :=
            (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> positivity) (mem_univ q)).trans_eq'
              (by
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨q.2, le_rfl⟩ h)]
                simp [combineRaiseCfg, q])
          have hpz : (raiseBound v : ℤ) < (g p : ℤ) := Int.ofNat_lt.mpr hp
          have hneg_sum : ∑ idx ∈ univ.filter (q.1.2 ≤ ·),
              raiseShift (Fin.cons n (fun j ↦ v.get j)) (combineRaiseCfg r g) idx < 0 := by linarith
          have hex : ∃ idx ∈ univ.filter (q.1.2 ≤ ·),
              raiseShift (Fin.cons n (fun j ↦ v.get j)) (combineRaiseCfg r g) idx < 0 := by
            by_contra hall; push Not at hall; linarith [Finset.sum_nonneg hall]
          rcases hex with ⟨idx, _, hidx⟩
          exact Finset.prod_eq_zero (mem_univ idx) (hneg _ hidx)
        rw [hzero, smul_zero]
    _ = ∑ g : RaiseCfg (k + 1) M,
        (∏ p : RaisePair (k + 1), wt (g p)) •
          ∏ s : Fin (k + 1), gen (raiseShift (Fin.cons n (fun j ↦ v.get j)) g s) := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (raiseCfgSuccEquiv k M) _ _ fun ⟨r, f⟩ ↦ rfl

/-- Helper characterization of `-T (-1)` powers in `LaurentPolynomial (SymmetricFunction R)`. -/
lemma coeff_neg_T_neg_one_pow (x : SymmetricFunction R) (m : ℕ) (k : ℤ) :
    (LaurentPolynomial.C x *
      (-LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction R)) ^ m).coeff k =
      if k = -(m : ℤ) then (-1 : R) ^ m • x else 0 := by
  rw [← neg_one_smul R (LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction R)),
    smul_pow, mul_smul_comm, LaurentPolynomial.T_pow, mul_neg_one, laurentCoeff_smul, coeff_C_mul_T]
  split_ifs <;> simp

/-- Alternating vertex operator linear map `G ↦ ∑_{i ≥ 0} (-1)^i gen(n + i) (fam i)^{⊥_0}(G)`. -/
noncomputable def alternatingVertexLinearMap (gen : ℤ → SymmetricFunction R)
    (fam : (m : ℕ) → stableSymmetricSubmodule R m) (n : ℤ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R where
  toFun G := ∑ i ∈ Finset.range (symDegBound G + 1),
    (-1 : R) ^ i • (gen (n + i) * symAdjoint R (DirectSum.of _ i (fam i)) G)
  map_add' G H := by
    let f (i : ℕ) (x : SymmetricFunction R) : SymmetricFunction R :=
      (-1 : R) ^ i • (gen (n + i) * x)
    have hf0 : ∀ i, f i 0 = 0 := fun i ↦ by simp [f]
    rw [sum_symAdjoint_of_eq_of_le (G + H) fam f hf0 (le_max_left _ _),
      sum_symAdjoint_of_eq_of_le G fam f hf0 ((le_max_left _ _).trans (le_max_right _ _)),
      sum_symAdjoint_of_eq_of_le H fam f hf0 ((le_max_right _ _).trans (le_max_right _ _)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [f, map_add, mul_add, smul_add]
  map_smul' c G := by
    let f (i : ℕ) (x : SymmetricFunction R) : SymmetricFunction R :=
      (-1 : R) ^ i • (gen (n + i) * x)
    rw [sum_symAdjoint_of_eq_of_le (c • G) fam f (fun i ↦ by simp [f]) (symDegBound_smul_le c G),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    rw [map_smul, mul_smul_comm, smul_comm ((-1 : R) ^ i) c]
    rfl

theorem alternatingVertexLinearMap_apply (gen : ℤ → SymmetricFunction R)
    (fam : (m : ℕ) → stableSymmetricSubmodule R m) (n : ℤ) (G : SymmetricFunction R) :
    alternatingVertexLinearMap gen fam n G = ∑ i ∈ Finset.range (symDegBound G + 1),
      (-1 : R) ^ i • (gen (n + i) * symAdjoint R (DirectSum.of _ i (fam i)) G) := (rfl)

/-- Unified creation theorem: any `alternatingVertexLinearMap gen fam n` satisfying single-row
shift formula `hadj_gen` acts on `generalRaiseComp gen wt v` by prepending `n`. -/
theorem alternatingVertexLinearMap_generalRaiseComp
    (gen : ℤ → SymmetricFunction R) (hneg : ∀ m : ℤ, m < 0 → gen m = 0)
    (hdeg : ∀ a : ℤ, symDegBound (gen a) ≤ a.toNat)
    (wt : ℕ → R) (hwt0 : wt 0 = 1)
    (fam : (m : ℕ) → stableSymmetricSubmodule R m)
    (adj : SymmetricFunction R →ₐ[R] LaurentPolynomial (SymmetricFunction R))
    (hadj : ∀ G : SymmetricFunction R, adj G = ∑ m ∈ Finset.range (symDegBound G + 1),
      LaurentPolynomial.C (symAdjoint R (DirectSum.of _ m (fam m)) G) *
        (-LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction R)) ^ m)
    (hadj_gen : ∀ (m : ℕ) (a : ℤ),
      symAdjoint R (DirectSum.of _ m (fam m)) (gen a) =
        if m = 0 then gen a else ((-1 : R) ^ m * wt m) • gen (a - m))
    (n : ℤ) (v : List ℤ) :
    alternatingVertexLinearMap gen fam n (generalRaiseComp gen wt v) =
      generalRaiseComp gen wt (n :: v) := by
  have hcoeff_nat (G : SymmetricFunction R) (i : ℕ) :
      (adj G).coeff (-(i : ℤ)) = (-1 : R) ^ i • symAdjoint R (DirectSum.of _ i (fam i)) G := by
    rw [hadj G, laurentCoeff_sum]
    by_cases hi : i ≤ symDegBound G
    · rw [Finset.sum_eq_single i]
      · rw [coeff_neg_T_neg_one_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · intro m _ hm
        rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
    · rw [symAdjoint_of_eq_zero_of_degBound_lt G (not_le.mp hi), smul_zero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le : m ≤ symDegBound G := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]
  have hcoeff_gt (k : ℤ) (G : SymmetricFunction R) (hk : (symDegBound G : ℤ) < k) :
      (adj G).coeff (-k) = 0 := by
    rw [hadj G, laurentCoeff_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : (m : ℤ) ≤ symDegBound G := by rw [Finset.mem_range] at hm; omega
    rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]
  have h1 : alternatingVertexLinearMap gen fam n (generalRaiseComp gen wt v) =
      ∑ i ∈ Finset.range (symDegBound (generalRaiseComp gen wt v) + 1),
        gen (n + i) * (adj (generalRaiseComp gen wt v)).coeff (-(i : ℤ)) := by
    rw [alternatingVertexLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoeff_nat, mul_smul_comm]
  rw [h1]
  refine generalBernstein_raiseComp gen hneg wt adj hcoeff_gt (fun a ↦ ?_) n v
  by_cases ha : a < 0
  · simp [hneg a ha, show a.toNat = 0 by omega]
  · rw [hadj, sum_symAdjoint_of_eq_of_le (gen a) fam
      (fun m x ↦ LaurentPolynomial.C x *
        (-LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction R)) ^ m)
      (fun _ ↦ by simp) (hdeg a)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hadj_gen,
      ← neg_one_smul R (LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction R)),
      smul_pow, mul_smul_comm, LaurentPolynomial.T_pow, mul_neg_one]
    rcases r with _ | k
    · simp [hwt0]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, laurentC_smul,
        smul_mul_assoc, smul_smul]
      have hsign : (-1 : R) ^ (k + 1) * ((-1 : R) ^ (k + 1) * wt (k + 1)) = wt (k + 1) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hsign]

end ParametricBernstein

section ClassicalAndDeformedBernstein

/-- Classical (`t = 0`) Bernstein operator `B_n = ∑_{i ≥ 0} (-1)^i h_{n+i} e_i^{⊥_0}`. -/
noncomputable def bernsteinH (R : Type*) [CommRing R] (n : ℤ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  alternatingVertexLinearMap
    (fun k ↦ if 0 ≤ k then DirectSum.of _ k.toNat (stableHsymm R k.toNat) else 0)
    (stableEsymm R) n

theorem bernsteinH_def (R : Type*) [CommRing R] (n : ℤ) :
    bernsteinH R n = alternatingVertexLinearMap
      (fun k ↦ if 0 ≤ k then DirectSum.of _ k.toNat (stableHsymm R k.toNat) else 0)
      (stableEsymm R) n := (rfl)

/-- Dual classical (`t = 0`) Bernstein operator `E_n = ∑_{i ≥ 0} (-1)^i e_{n+i} h_i^{⊥_0}`. -/
noncomputable def bernsteinE (R : Type*) [CommRing R] (n : ℤ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  alternatingVertexLinearMap
    (fun k ↦ if 0 ≤ k then DirectSum.of _ k.toNat (stableEsymm R k.toNat) else 0)
    (stableHsymm R) n

theorem bernsteinE_def (R : Type*) [CommRing R] (n : ℤ) :
    bernsteinE R n = alternatingVertexLinearMap
      (fun k ↦ if 0 ≤ k then DirectSum.of _ k.toNat (stableEsymm R k.toNat) else 0)
      (stableHsymm R) n := (rfl)

section CommRingBernstein
variable (R : Type*) [CommRing R] (t : R)

/-- `t`-Bernstein creation operator `H_n = ∑_{i ≥ 0} (-1)^i q_{n+i} b_i^{⊥_t}`. -/
noncomputable def tBernsteinQ (n : ℤ) : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  alternatingVertexLinearMap (qGen R t) (stableEsymm R) n

theorem tBernsteinQ_def (n : ℤ) :
    tBernsteinQ R t n = alternatingVertexLinearMap (qGen R t) (stableEsymm R) n := (rfl)

/-- Dual `t`-Bernstein operator `H̄_n = ∑_{i ≥ 0} (-1)^i b_{n+i} q_i^{⊥_t}`. -/
noncomputable def tBernsteinB (n : ℤ) : SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  alternatingVertexLinearMap (bGen R t) (stableHsymm R) n

theorem tBernsteinB_def (n : ℤ) :
    tBernsteinB R t n = alternatingVertexLinearMap (bGen R t) (stableHsymm R) n := (rfl)

variable {R t}

theorem tBernsteinQ_hlQComp (n : ℤ) (v : List ℤ) :
    tBernsteinQ R t n (hlQComp R t v) = hlQComp R t (n :: v) := by
  rw [tBernsteinQ_def, ← generalRaiseComp_eq_hlQComp t v, ← generalRaiseComp_eq_hlQComp t (n :: v)]
  refine alternatingVertexLinearMap_generalRaiseComp (qGen R t) (fun _ h ↦ qGen_of_neg t h)
    (fun a ↦ symDegBound_le_of_forall fun _ hd ↦ qGen_component_eq_zero t a (Or.inr (by omega)))
    (raiseWeight t) (raiseWeight_zero t) (stableEsymm R)
    (symAdjointEGen R (-LaurentPolynomial.T (-1))) (symAdjointEGen_apply _)
    (fun m a ↦ by
      rw [symAdjoint_of_stableEsymm_qGen]
      rcases m with _ | k
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          raiseWeight_succ]
        congr 1; rw [pow_succ]; ring) n v

theorem tBernsteinB_hlBComp (n : ℤ) (v : List ℤ) :
    tBernsteinB R t n (hlBComp R t v) = hlBComp R t (n :: v) := by
  have h := congrArg (SymmetricFunction.omega R) (tBernsteinQ_hlQComp (R := R) (t := t) n v)
  rw [omega_hlQComp] at h
  refine Eq.trans ?_ h
  rw [tBernsteinB_def, tBernsteinQ_def, alternatingVertexLinearMap_apply,
    alternatingVertexLinearMap_apply, map_sum]
  have hbd : symDegBound (hlBComp R t v) = symDegBound (hlQComp R t v) := by
    classical
    refine le_antisymm (symDegBound_le_of_forall fun m hm ↦ ?_)
      (symDegBound_le_of_forall fun m hm ↦ ?_)
    · rw [← omega_hlQComp, omega_apply_degree, symDegBound_apply_eq_zero_of_lt hm, map_zero]
    · rw [← omega_hlBComp, omega_apply_degree, symDegBound_apply_eq_zero_of_lt hm, map_zero]
  rw [hbd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_mul, omega_qGen, ← symAdjoint_omega, omega_of_stableEsymm, omega_hlQComp]

/-- Iterated `t`-Bernstein creation from `1`: `H_{v_1} ⋯ H_{v_r}(1) = Q_v` (`main.tex` L779). -/
theorem tBernsteinQ_iter_one (v : List ℤ) :
    v.foldr (fun m acc ↦ tBernsteinQ R t m acc) 1 = hlQComp R t v := by
  induction v with
  | nil => simp [hlQComp_nil]
  | cons a l ih => rw [List.foldr_cons, ih, tBernsteinQ_hlQComp]

/-- Iterated dual `t`-Bernstein creation from `1`: `H̄_{v_1} ⋯ H̄_{v_r}(1) = B_v`
(`main.tex` L781). -/
theorem tBernsteinB_iter_one (v : List ℤ) :
    v.foldr (fun m acc ↦ tBernsteinB R t m acc) 1 = hlBComp R t v := by
  induction v with
  | nil => simp [hlBComp_nil]
  | cons a l ih => rw [List.foldr_cons, ih, tBernsteinB_hlBComp]

end CommRingBernstein

section DeformedBernstein
variable (F : Type*) [Field F]

/-- Vertex operator series `H(z) G = α_z · (β_{-1/z}^⊥ G)` as a Laurent series in `z`. -/
noncomputable def vertexOpQ (t : F) (G : SymmetricFunction F) :
    LaurentSeries (SymmetricFunction F) :=
  (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F) (alphaSeries F t)) *
    LaurentPolynomial.toLaurentSeries (betaAdjointNegInvZ F G)

theorem vertexOpQ_def (t : F) (G : SymmetricFunction F) :
    vertexOpQ F t G = (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F) (alphaSeries F t)) *
      LaurentPolynomial.toLaurentSeries (betaAdjointNegInvZ F G) := (rfl)

/-- Dual vertex operator series `H̄(z) G = β_z · (α_{-1/z}^⊥ G)` as a Laurent series in `z`. -/
noncomputable def vertexOpB (t : F) (G : SymmetricFunction F) :
    LaurentSeries (SymmetricFunction F) :=
  (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F) (betaSeries F t)) *
    LaurentPolynomial.toLaurentSeries (alphaAdjointNegInvZ F G)

theorem vertexOpB_def (t : F) (G : SymmetricFunction F) :
    vertexOpB F t G = (HahnSeries.ofPowerSeries ℤ (SymmetricFunction F) (betaSeries F t)) *
      LaurentPolynomial.toLaurentSeries (alphaAdjointNegInvZ F G) := (rfl)

theorem coeff_betaAdjointNegInvZ (G : SymmetricFunction F) (i : ℕ) :
    (betaAdjointNegInvZ F G).coeff (-(i : ℤ)) =
      (-1 : F) ^ i • symAdjoint F (DirectSum.of _ i (stableEsymm F i)) G := by
  rw [betaAdjointNegInvZ_def, betaAdjointLaur_eq_symAdjointEGen, symAdjointEGen_apply,
    laurentCoeff_sum]
  by_cases hi : i ≤ symDegBound G
  · rw [Finset.sum_eq_single i]
    · rw [coeff_neg_T_neg_one_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro m _ hm; rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
  · rw [symAdjoint_of_eq_zero_of_degBound_lt G (not_le.mp hi), smul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ symDegBound G := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]

theorem coeff_alphaAdjointNegInvZ (G : SymmetricFunction F) (i : ℕ) :
    (alphaAdjointNegInvZ F G).coeff (-(i : ℤ)) =
      (-1 : F) ^ i • symAdjoint F (DirectSum.of _ i (stableHsymm F i)) G := by
  rw [alphaAdjointNegInvZ_def, alphaAdjointLaur_eq_symAdjointHGen, symAdjointHGen_apply,
    laurentCoeff_sum]
  by_cases hi : i ≤ symDegBound G
  · rw [Finset.sum_eq_single i]
    · rw [coeff_neg_T_neg_one_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro m _ hm; rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
  · rw [symAdjoint_of_eq_zero_of_degBound_lt G (not_le.mp hi), smul_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ symDegBound G := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [coeff_neg_T_neg_one_pow, ite_eq_right_iff.mpr (by omega)]

theorem coeff_vertexOpQ_eq_tBernsteinQ (t : F) (G : SymmetricFunction F) (n : ℤ) :
    (vertexOpQ F t G).coeff n = tBernsteinQ F t n G := by
  rw [vertexOpQ_def, betaAdjointNegInvZ_def, betaAdjointLaur_eq_symAdjointEGen,
    symAdjointEGen_apply, map_sum]
  have hterm (i : ℕ) :
      LaurentPolynomial.toLaurentSeries
        (LaurentPolynomial.C (symAdjoint F (DirectSum.of _ i (stableEsymm F i)) G) *
          (-LaurentPolynomial.T (-1)) ^ i) =
      HahnSeries.single (-(i : ℤ))
        ((-1 : F) ^ i • symAdjoint F (DirectSum.of _ i (stableEsymm F i)) G) := by
    rw [← neg_one_smul F
        (LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction F)),
      smul_pow, LaurentPolynomial.T_pow, mul_neg_one, mul_smul_comm, ← smul_mul_assoc,
      ← laurentC_smul, ← LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.toLaurentSeries_single]
  simp_rw [hterm, Finset.mul_sum, HahnSeries.coeff_sum, HahnSeries.coeff_mul_single,
    sub_neg_eq_add, coeff_ofPowerSeries_int, tBernsteinQ_def,
    alternatingVertexLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm]
  congr 1
  by_cases hni : 0 ≤ n + i
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hni
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hni h), hk, Int.toNat_natCast, coeff_alphaSeries]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hni), qGen_of_neg t (not_le.mp hni)]

theorem coeff_vertexOpB_eq_tBernsteinB (t : F) (G : SymmetricFunction F) (n : ℤ) :
    (vertexOpB F t G).coeff n = tBernsteinB F t n G := by
  rw [vertexOpB_def, alphaAdjointNegInvZ_def, alphaAdjointLaur_eq_symAdjointHGen,
    symAdjointHGen_apply, map_sum]
  have hterm (i : ℕ) :
      LaurentPolynomial.toLaurentSeries
        (LaurentPolynomial.C (symAdjoint F (DirectSum.of _ i (stableHsymm F i)) G) *
          (-LaurentPolynomial.T (-1)) ^ i) =
      HahnSeries.single (-(i : ℤ))
        ((-1 : F) ^ i • symAdjoint F (DirectSum.of _ i (stableHsymm F i)) G) := by
    rw [← neg_one_smul F
        (LaurentPolynomial.T (-1) : LaurentPolynomial (SymmetricFunction F)),
      smul_pow, LaurentPolynomial.T_pow, mul_neg_one, mul_smul_comm, ← smul_mul_assoc,
      ← laurentC_smul, ← LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.toLaurentSeries_single]
  simp_rw [hterm, Finset.mul_sum, HahnSeries.coeff_sum, HahnSeries.coeff_mul_single,
    sub_neg_eq_add, coeff_ofPowerSeries_int, tBernsteinB_def,
    alternatingVertexLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm]
  congr 1
  by_cases hni : 0 ≤ n + i
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hni
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hni h), hk, Int.toNat_natCast, coeff_betaSeries]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hni), bGen_of_neg t (not_le.mp hni)]

/-- Theorem 4.4 (`eqn: vertex op action1`): `α_z β_{-1/z}^⊥ Q_v = ∑_{n ∈ ℤ} Q_{(n, v)} z^n`. -/
theorem vertexOpQ_hlQComp (t : F) (v : List ℤ) :
    vertexOpQ F t (hlQComp F t v) =
      HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ hlQComp F t (n :: v))
        ⟨-(raiseBound v : ℤ), fun n hn ↦ by
          rw [Function.mem_support] at hn
          by_contra hlt
          push Not at hlt
          have hv := sum_le_raiseBound v
          have hsum : (n :: v).sum < 0 := by rw [List.sum_cons]; linarith
          exact hn (hlQComp_eq_zero_of_sum_neg t hsum)⟩ :=
  HahnSeries.ext (funext fun n ↦
    (coeff_vertexOpQ_eq_tBernsteinQ F t (hlQComp F t v) n).trans
      (tBernsteinQ_hlQComp n v))

/-- Theorem 4.4 (`eqn: vertex op action2`): `β_z α_{-1/z}^⊥ B_v = ∑_{n ∈ ℤ} B_{(n, v)} z^n`. -/
theorem vertexOpB_hlBComp (t : F) (v : List ℤ) :
    vertexOpB F t (hlBComp F t v) =
      HahnSeries.ofSuppBddBelow (fun n : ℤ ↦ hlBComp F t (n :: v))
        ⟨-(raiseBound v : ℤ), fun n hn ↦ by
          rw [Function.mem_support] at hn
          by_contra hlt
          push Not at hlt
          have hv := sum_le_raiseBound v
          have hsum : (n :: v).sum < 0 := by rw [List.sum_cons]; linarith
          exact hn (hlBComp_eq_zero_of_sum_neg t hsum)⟩ :=
  HahnSeries.ext (funext fun n ↦
    (coeff_vertexOpB_eq_tBernsteinB F t (hlBComp F t v) n).trans
      (tBernsteinB_hlBComp n v))

section CharZeroDeformedBernstein
variable [CharZero F] (t : F) (ht : ∀ k : ℕ, 1 ≤ k → 1 - t ^ k ≠ 0)

theorem tBernsteinQ_apply (n : ℤ) (G : SymmetricFunction F) :
    tBernsteinQ F t n G = ∑ i ∈ Finset.range (symDegBound G + 1),
      (-1 : F) ^ i • (qGen F t (n + i) * deformedAdjoint F t ht (bGen F t i) G) := by
  rw [tBernsteinQ_def, alternatingVertexLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deformedAdjoint_bGen]

theorem tBernsteinB_apply (n : ℤ) (G : SymmetricFunction F) :
    tBernsteinB F t n G = ∑ i ∈ Finset.range (symDegBound G + 1),
      (-1 : F) ^ i • (bGen F t (n + i) * deformedAdjoint F t ht (qGen F t i) G) := by
  rw [tBernsteinB_def, alternatingVertexLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deformedAdjoint_qGen]

end CharZeroDeformedBernstein
end DeformedBernstein

section ZeroSpecialization
variable (R : Type*) [CommRing R]

theorem tBernsteinQ_zero_eq_bernsteinH (n : ℤ) :
    tBernsteinQ R 0 n = bernsteinH R n := by
  refine LinearMap.ext fun G ↦ ?_
  rw [tBernsteinQ_def, bernsteinH_def, alternatingVertexLinearMap_apply,
    alternatingVertexLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  by_cases hni : 0 ≤ n + i
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hni
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hni h), hk, Int.toNat_natCast, qGen_eval_zero_nat]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hni), qGen_of_neg 0 (not_le.mp hni)]

theorem tBernsteinB_zero_eq_bernsteinE (n : ℤ) :
    tBernsteinB R 0 n = bernsteinE R n := by
  refine LinearMap.ext fun G ↦ ?_
  rw [tBernsteinB_def, bernsteinE_def, alternatingVertexLinearMap_apply,
    alternatingVertexLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  by_cases hni : 0 ≤ n + i
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hni
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hni h), hk, Int.toNat_natCast, bGen_eval_zero_nat]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hni), bGen_of_neg 0 (not_le.mp hni)]

/-- Classical `t = 0` Bernstein identity:
`∑_{i ≥ 0} (-1)^i h_{n+i} e_i^⊥ Q_v(X; 0) = Q_{(n,v)}(X; 0)` (`main.tex` L789). -/
theorem bernsteinH_hlQComp_zero (n : ℤ) (v : List ℤ) :
    bernsteinH R n (hlQComp R 0 v) = hlQComp R 0 (n :: v) := by
  rw [← tBernsteinQ_zero_eq_bernsteinH R n, tBernsteinQ_hlQComp]

/-- Dual classical `t = 0` Bernstein identity
`∑_{i ≥ 0} (-1)^i e_{n+i} h_i^⊥ B_v(X; 0) = B_{(n,v)}(X; 0)` (`main.tex` L790). -/
theorem bernsteinE_hlBComp_zero (n : ℤ) (v : List ℤ) :
    bernsteinE R n (hlBComp R 0 v) = hlBComp R 0 (n :: v) := by
  rw [← tBernsteinB_zero_eq_bernsteinE R n, tBernsteinB_hlBComp]

end ZeroSpecialization
end ClassicalAndDeformedBernstein
end VertexOperatorsAndBernstein
end Papers.arxiv_2511_01114
