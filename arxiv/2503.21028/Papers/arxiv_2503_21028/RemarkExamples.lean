module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Bertin, T. Zaïmi, "A
   characterization of the distances between Pisot numbers generating the same number field",
   arXiv:2503.21028, https://arxiv.org/abs/2503.21028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Papers.arxiv_2503_21028.MinkowskiApprox

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Concrete Real Quadratic Example `ℚ(√2)` for the Concluding Remark

Concrete instantiation of the concluding Remark of Bertin and Zaïmi, *A characterization of the
distances between Pisot numbers generating the same number field* (`arXiv:2503.21028v1`, Section 2),
for the real quadratic field `K = ℚ(√2)`, proved under standard Lean axioms.

For `K = ℚ(√2)` (`m = 2 ≡ 2 (mod 4)` square-free), we compute the exact number-field invariants
`[K : ℚ] = 2`, `Δ_K = 8`, `s = 2`, `t = 0`, construct the explicit integral `ℤ`-basis
`(ω₁, ω₂) = (1, √2)` of `𝓞 K`, verify the fundamental-parallelepiped box bounds
`(ρ₁, ρ₂) = (1 + √2, √2)`, and evaluate `B_K = √|Δ_K| ρ₁ ρ₂ = 2 · 2 · (1 + √2)`. This also
witnesses the factor-of-2 arithmetic slip in the Remark's formula `B_K = 4 m (1 + √m)` (which
instead equals `2 B_K = 4 · 2 · (1 + √2)`), and confirms concrete Pisot non-vacuity via
`1 + √2 ∈ \wp_{ℚ(√2)}`.

## Main declarations

* `Papers.arxiv_2503_21028.RealQuadraticTwo`,
  `Papers.arxiv_2503_21028.realQuadraticTwoEmb`,
  `Papers.arxiv_2503_21028.instNumberFieldRealQuadraticTwo`: the real quadratic number field
  `ℚ(√2) ⊆ ℝ` with its canonical real embedding.
* `Papers.arxiv_2503_21028.finrank_realQuadraticTwo`,
  `Papers.arxiv_2503_21028.discr_realQuadraticTwo`,
  `Papers.arxiv_2503_21028.nrRealPlaces_realQuadraticTwo`,
  `Papers.arxiv_2503_21028.nrComplexPlaces_realQuadraticTwo`: exact degree, discriminant, and
  signature of `ℚ(√2)`.
* `Papers.arxiv_2503_21028.realQuadraticTwoBasis`,
  `Papers.arxiv_2503_21028.realQuadraticTwoRho`,
  `Papers.arxiv_2503_21028.isParallelepipedBound_realQuadraticTwo`: explicit `ℤ`-basis `(1, √2)`
  of `𝓞(ℚ(√2))` and verified parallelepiped box bounds `(1 + √2, √2)`.
* `Papers.arxiv_2503_21028.remarkBound_realQuadraticTwo_eq`,
  `Papers.arxiv_2503_21028.two_mul_remarkBound_realQuadraticTwo_eq`,
  `Papers.arxiv_2503_21028.remarkBound_realQuadraticTwo_ne_four_mul`: exact evaluation of
  `B_{ℚ(√2)} = 2 · 2 · (1 + √2)` and disproof of the Remark's `4 · 2 · (1 + √2)` formula.
* `Papers.arxiv_2503_21028.one_add_sqrt_two_mem_pisotSet`: concrete Pisot generator
  `1 + √2 ∈ \wp_{ℚ(√2)}`.

## Source correspondence

* `main.tex` (`arXiv:2503.21028v1`), Section 2, Remark (`m = 2`).

## Formalization Notes

* In the concluding Remark (`main.tex` lines 552–556), for `K = ℚ(√m)` with `m ≡ 2, 3 (mod 4)`
  square-free and `(ω₁, ω₂, ρ₁, ρ₂) = (1, √m, 1 + √m, √m)`, the expression
  `B_K := √|Δ_K| ρ₁ ρ₂` evaluates to `2 m (1 + √m)` rather than `4 m (1 + √m)` (which equals
  `2 B_K`). See `remarkBound_realQuadraticTwo_eq`, `two_mul_remarkBound_realQuadraticTwo_eq`, and
  `remarkBound_realQuadraticTwo_ne_four_mul`.
-/

public section

open NumberField NumberField.InfinitePlace Polynomial
open scoped IntermediateField NumberField

namespace Papers.arxiv_2503_21028

section FieldSetup

/-- The real quadratic intermediate field `ℚ(√2) ⊆ ℝ`. -/
noncomputable abbrev RealQuadraticTwo : IntermediateField ℚ ℝ :=
  ℚ⟮Real.sqrt 2⟯

/-- The canonical real embedding `ℚ(√2) →+* ℝ` given by inclusion. -/
noncomputable def realQuadraticTwoEmb : RealQuadraticTwo →+* ℝ :=
  RealQuadraticTwo.val.toRingHom

theorem realQuadraticTwoEmb_def :
    realQuadraticTwoEmb = RealQuadraticTwo.val.toRingHom := by
  rfl

@[simp]
theorem realQuadraticTwoEmb_apply (x : RealQuadraticTwo) :
    realQuadraticTwoEmb x = (x : ℝ) := by
  rfl

/-- The element `√2` viewed inside `RealQuadraticTwo = ℚ(√2)`. -/
noncomputable def realQuadraticTwoSqrt : RealQuadraticTwo :=
  ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩

theorem realQuadraticTwoSqrt_def :
    realQuadraticTwoSqrt =
      ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩ := by
  rfl

@[simp]
theorem coe_realQuadraticTwoSqrt : (realQuadraticTwoSqrt : ℝ) = Real.sqrt 2 := by
  rfl

/-- Evaluation of `realQuadraticTwoEmb` at `realQuadraticTwoSqrt` equals `√2`. -/
theorem realQuadraticTwoEmb_sqrt :
    realQuadraticTwoEmb realQuadraticTwoSqrt = Real.sqrt 2 := by
  rfl

private lemma isIntegral_rat_sqrt_two : IsIntegral ℚ (Real.sqrt 2) := by
  refine ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 (by norm_num), ?_⟩
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma isIntegral_int_sqrtTwo : IsIntegral ℤ realQuadraticTwoSqrt := by
  refine ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 (by norm_num), ?_⟩
  apply Subtype.ext
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  change (Real.sqrt 2) ^ 2 - ((2 : ℤ) : ℝ) = 0
  rw [hsq]
  norm_num

/-- `RealQuadraticTwo = ℚ(√2)` is a number field. -/
scoped instance instNumberFieldRealQuadraticTwo : NumberField RealQuadraticTwo where
  to_charZero := inferInstance
  to_finiteDimensional := IntermediateField.adjoin.finiteDimensional isIntegral_rat_sqrt_two

/-- The algebraic integer `√2 ∈ 𝓞(ℚ(√2))`. -/
noncomputable def realQuadraticTwoGen : 𝓞 RealQuadraticTwo :=
  ⟨realQuadraticTwoSqrt, isIntegral_int_sqrtTwo⟩

@[simp]
theorem coe_realQuadraticTwoGen :
    (realQuadraticTwoGen : RealQuadraticTwo) = realQuadraticTwoSqrt := by
  rfl

private lemma realQuadraticTwoSqrt_sq :
    realQuadraticTwoSqrt ^ 2 = algebraMap ℤ RealQuadraticTwo 2 := by
  apply Subtype.ext
  change (Real.sqrt 2) ^ 2 = (2 : ℝ)
  exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma not_isSquare_two_rat : ¬ IsSquare ((2 : ℤ) : ℚ) := by
  rintro ⟨q, hq⟩
  have hsq : ((q : ℝ)) ^ 2 = (2 : ℝ) := by
    have hq' : (q : ℝ) * (q : ℝ) = (2 : ℝ) := by exact_mod_cast hq.symm
    linarith [sq (q : ℝ)]
  have habs : |(q : ℝ)| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs, hsq]
  rw [← Rat.cast_abs] at habs
  exact irrational_sqrt_two ⟨|q|, habs⟩

private lemma squarefree_two_int : Squarefree (2 : ℤ) :=
  ((Int.prime_iff_natAbs_prime (k := (2 : ℤ))).mpr Nat.prime_two).squarefree

private lemma minpoly_realQuadraticTwoGen :
    minpoly ℤ realQuadraticTwoGen = X ^ 2 - C 2 := by
  have heq : realQuadraticTwoGen = NumberField.integralSqrt realQuadraticTwoSqrt_sq := by
    apply Subtype.ext
    change algebraMap (𝓞 RealQuadraticTwo) RealQuadraticTwo realQuadraticTwoGen =
      algebraMap (𝓞 RealQuadraticTwo) RealQuadraticTwo
        (NumberField.integralSqrt realQuadraticTwoSqrt_sq)
    rw [NumberField.algebraMap_integralSqrt]
    rfl
  rw [heq]
  exact NumberField.minpoly_integralSqrt realQuadraticTwoSqrt_sq not_isSquare_two_rat

private noncomputable def realQuadraticTwoPowerBasis : PowerBasis ℚ RealQuadraticTwo :=
  IntermediateField.adjoin.powerBasis isIntegral_rat_sqrt_two

private lemma realQuadraticTwoPowerBasis_gen :
    realQuadraticTwoPowerBasis.gen = realQuadraticTwoSqrt := by
  rfl

private lemma adjoin_rat_realQuadraticTwoGen_eq_top :
    Algebra.adjoin ℚ {(realQuadraticTwoGen : RealQuadraticTwo)} = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx := (realQuadraticTwoPowerBasis.basis.sum_repr x).symm
  rw [hx]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [realQuadraticTwoPowerBasis.basis_eq_pow, realQuadraticTwoPowerBasis_gen]
  exact Subalgebra.smul_mem _
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _) _

/-- The extension degree `[ℚ(√2) : ℚ]` equals `2`. -/
theorem finrank_realQuadraticTwo :
    Module.finrank ℚ RealQuadraticTwo = 2 :=
  NumberField.finrank_rat_eq_two minpoly_realQuadraticTwoGen adjoin_rat_realQuadraticTwoGen_eq_top

/-- The field discriminant `Δ_{ℚ(√2)}` equals `8`. -/
theorem discr_realQuadraticTwo :
    NumberField.discr RealQuadraticTwo = 8 := by
  have h4 : (2 : ℤ) % 4 ≠ 1 := by norm_num
  have h := NumberField.discr_eq_four_mul_of_mod_four_ne_one minpoly_realQuadraticTwoGen
    adjoin_rat_realQuadraticTwoGen_eq_top squarefree_two_int h4
  norm_num at h
  exact h

end FieldSetup

section InfinitePlaces

/-- The conjugate real embedding `ℚ(√2) →+* ℝ` sending `√2 ↦ -√2`. -/
noncomputable def realQuadraticTwoConjEmb : RealQuadraticTwo →+* ℝ :=
  (realQuadraticTwoPowerBasis.lift (-Real.sqrt 2) (by
    have hmin : minpoly ℚ realQuadraticTwoPowerBasis.gen = X ^ 2 - C (2 : ℚ) := by
      rw [realQuadraticTwoPowerBasis_gen, ← coe_realQuadraticTwoGen]
      simpa using NumberField.minpoly_rat_quadratic minpoly_realQuadraticTwoGen
    rw [hmin]
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])).toRingHom

@[simp]
theorem realQuadraticTwoConjEmb_sqrt :
    realQuadraticTwoConjEmb realQuadraticTwoSqrt = -Real.sqrt 2 := by
  change (realQuadraticTwoPowerBasis.lift (-Real.sqrt 2) _) realQuadraticTwoPowerBasis.gen =
    -Real.sqrt 2
  exact PowerBasis.lift_gen _ _ _

private lemma realPlace_conjEmb_ne_realPlace_emb :
    realPlace realQuadraticTwoConjEmb ≠ realPlace realQuadraticTwoEmb := by
  intro heq
  have hval := congrArg (fun w : InfinitePlace RealQuadraticTwo ↦
    w (1 + realQuadraticTwoSqrt)) heq
  simp only [realPlace_apply, map_add, map_one, realQuadraticTwoConjEmb_sqrt,
    realQuadraticTwoEmb_sqrt] at hval
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [abs_of_neg (by linarith), abs_of_pos (by linarith)] at hval
  linarith

private lemma nrRealPlaces_ge_two :
    2 ≤ nrRealPlaces RealQuadraticTwo := by
  classical
  let w₁ : {w : InfinitePlace RealQuadraticTwo // IsReal w} :=
    ⟨realPlace realQuadraticTwoEmb, realPlace_isReal realQuadraticTwoEmb⟩
  let w₂ : {w : InfinitePlace RealQuadraticTwo // IsReal w} :=
    ⟨realPlace realQuadraticTwoConjEmb, realPlace_isReal realQuadraticTwoConjEmb⟩
  have hne : w₂ ≠ w₁ := fun h ↦
    realPlace_conjEmb_ne_realPlace_emb (congrArg Subtype.val h)
  have hcard : ({w₁, w₂} : Finset {w : InfinitePlace RealQuadraticTwo // IsReal w}).card = 2 := by
    rw [Finset.card_pair hne.symm]
  have hle : ({w₁, w₂} : Finset {w : InfinitePlace RealQuadraticTwo // IsReal w}).card ≤
      Fintype.card {w : InfinitePlace RealQuadraticTwo // IsReal w} :=
    Finset.card_le_univ _
  rw [nrRealPlaces]
  omega

private lemma nrRealPlaces_add_two_mul_nrComplexPlaces :
    nrRealPlaces RealQuadraticTwo + 2 * nrComplexPlaces RealQuadraticTwo = 2 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank RealQuadraticTwo
  rw [finrank_realQuadraticTwo] at h
  exact h

/-- The real quadratic field `ℚ(√2)` has `2` real infinite places. -/
theorem nrRealPlaces_realQuadraticTwo :
    nrRealPlaces RealQuadraticTwo = 2 := by
  have hge := nrRealPlaces_ge_two
  have hsum := nrRealPlaces_add_two_mul_nrComplexPlaces
  omega

/-- The real quadratic field `ℚ(√2)` has `0` complex infinite places. -/
theorem nrComplexPlaces_realQuadraticTwo :
    nrComplexPlaces RealQuadraticTwo = 0 := by
  have hreal := nrRealPlaces_realQuadraticTwo
  have hsum := nrRealPlaces_add_two_mul_nrComplexPlaces
  omega

private lemma infinitePlace_eq_emb_or_conjEmb (w : InfinitePlace RealQuadraticTwo) :
    w = realPlace realQuadraticTwoEmb ∨ w = realPlace realQuadraticTwoConjEmb := by
  classical
  let s : Finset (InfinitePlace RealQuadraticTwo) :=
    {realPlace realQuadraticTwoEmb, realPlace realQuadraticTwoConjEmb}
  have hs_card : s.card = Fintype.card (InfinitePlace RealQuadraticTwo) := by
    rw [Finset.card_pair realPlace_conjEmb_ne_realPlace_emb.symm, card_infinitePlace_eq,
      nrRealPlaces_realQuadraticTwo, nrComplexPlaces_realQuadraticTwo]
  have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s hs_card
  have hw_mem : w ∈ s := by rw [hs_univ]; exact Finset.mem_univ w
  simpa [s] using hw_mem

private lemma not_isComplex_realQuadraticTwo (w : InfinitePlace RealQuadraticTwo) :
    ¬ IsComplex w := by
  rcases infinitePlace_eq_emb_or_conjEmb w with rfl | rfl
  · exact not_isComplex_iff_isReal.mpr (realPlace_isReal realQuadraticTwoEmb)
  · exact not_isComplex_iff_isReal.mpr (realPlace_isReal realQuadraticTwoConjEmb)

end InfinitePlaces

section IntegralBasis

private noncomputable def realQuadraticTwoVec : Fin 2 → 𝓞 RealQuadraticTwo :=
  ![1, realQuadraticTwoGen]

private lemma realQuadraticTwoVec_linearIndependent :
    LinearIndependent ℤ realQuadraticTwoVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let φ : 𝓞 RealQuadraticTwo →+* ℝ :=
    realQuadraticTwoEmb.comp (algebraMap (𝓞 RealQuadraticTwo) RealQuadraticTwo)
  have hsum : (g 0 : ℝ) + (g 1 : ℝ) * Real.sqrt 2 = 0 := by
    have h0 := congrArg φ hg
    simp only [Fin.sum_univ_two, realQuadraticTwoVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_mul, map_intCast, map_zero, zsmul_eq_mul, mul_one] at h0
    have hφgen : φ realQuadraticTwoGen = Real.sqrt 2 := rfl
    rwa [hφgen] at h0
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hne_real : (g 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hrat : ((-(g 0 : ℚ) / (g 1 : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      field_simp [hne_real]
      linarith
    exact irrational_sqrt_two ⟨-(g 0 : ℚ) / (g 1 : ℚ), hrat⟩
  have hg0 : g 0 = 0 := by
    rw [hg1] at hsum
    simp only [Int.cast_zero, zero_mul, add_zero] at hsum
    exact Int.cast_eq_zero.mp hsum
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private lemma realQuadraticTwoGen_sq :
    realQuadraticTwoGen ^ 2 = (2 : 𝓞 RealQuadraticTwo) := by
  apply Subtype.ext
  change realQuadraticTwoSqrt ^ 2 = (2 : RealQuadraticTwo)
  simpa using realQuadraticTwoSqrt_sq

private lemma top_le_span_realQuadraticTwoVec :
    ⊤ ≤ Submodule.span ℤ (Set.range realQuadraticTwoVec) := by
  have h4 : (2 : ℤ) % 4 ≠ 1 := by norm_num
  have hadj : Algebra.adjoin ℤ {realQuadraticTwoGen} = (⊤ : Subalgebra ℤ (𝓞 RealQuadraticTwo)) :=
    NumberField.adjoin_gen_eq_top_of_mod_four_ne_one minpoly_realQuadraticTwoGen
      adjoin_rat_realQuadraticTwoGen_eq_top squarefree_two_int h4
  have hmem_span : ∀ a b : ℤ,
      a • (1 : 𝓞 RealQuadraticTwo) + b • realQuadraticTwoGen ∈
        Submodule.span ℤ (Set.range realQuadraticTwoVec) := by
    intro a b
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩)
  intro z _
  have hz : z ∈ Algebra.adjoin ℤ ({realQuadraticTwoGen} : Set (𝓞 RealQuadraticTwo)) := by
    rw [hadj]
    trivial
  have hex : ∃ a b : ℤ, z = a • (1 : 𝓞 RealQuadraticTwo) + b • realQuadraticTwoGen := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact ⟨0, 1, by simp⟩
    · intro r
      exact ⟨r, 0, by simp⟩
    · rintro x y _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      simp only [add_smul]
      abel
    · rintro x y _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ * a₂ + 2 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
      have hsq : realQuadraticTwoGen * realQuadraticTwoGen = (2 : 𝓞 RealQuadraticTwo) := by
        simpa [sq] using realQuadraticTwoGen_sq
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      calc ((a₁ : 𝓞 RealQuadraticTwo) * 1 + (b₁ : 𝓞 RealQuadraticTwo) * realQuadraticTwoGen) *
              ((a₂ : 𝓞 RealQuadraticTwo) * 1 + (b₂ : 𝓞 RealQuadraticTwo) * realQuadraticTwoGen)
          = (a₁ : 𝓞 RealQuadraticTwo) * a₂ +
              (b₁ : 𝓞 RealQuadraticTwo) * b₂ * (realQuadraticTwoGen * realQuadraticTwoGen) +
              ((a₁ : 𝓞 RealQuadraticTwo) * b₂ + (b₁ : 𝓞 RealQuadraticTwo) * a₂) *
                realQuadraticTwoGen := by ring
        _ = (a₁ : 𝓞 RealQuadraticTwo) * a₂ +
              (b₁ : 𝓞 RealQuadraticTwo) * b₂ * 2 +
              ((a₁ : 𝓞 RealQuadraticTwo) * b₂ + (b₁ : 𝓞 RealQuadraticTwo) * a₂) *
                realQuadraticTwoGen := by rw [hsq]
        _ = ((a₁ : 𝓞 RealQuadraticTwo) * a₂ + 2 * b₁ * b₂) * 1 +
              ((a₁ : 𝓞 RealQuadraticTwo) * b₂ + (b₁ : 𝓞 RealQuadraticTwo) * a₂) *
                realQuadraticTwoGen := by ring
  obtain ⟨a, b, rfl⟩ := hex
  exact hmem_span a b

/-- The explicit `ℤ`-basis `(1, √2)` of `𝓞(ℚ(√2))`. -/
noncomputable def realQuadraticTwoBasis : Module.Basis (Fin 2) ℤ (𝓞 RealQuadraticTwo) :=
  Module.Basis.mk realQuadraticTwoVec_linearIndependent top_le_span_realQuadraticTwoVec

@[simp]
theorem realQuadraticTwoBasis_zero : realQuadraticTwoBasis 0 = 1 := by
  change (Module.Basis.mk realQuadraticTwoVec_linearIndependent
    top_le_span_realQuadraticTwoVec) 0 = 1
  rw [Module.Basis.mk_apply]
  rfl

@[simp]
theorem realQuadraticTwoBasis_one : realQuadraticTwoBasis 1 = realQuadraticTwoGen := by
  change (Module.Basis.mk realQuadraticTwoVec_linearIndependent
    top_le_span_realQuadraticTwoVec) 1 = realQuadraticTwoGen
  rw [Module.Basis.mk_apply]
  rfl

end IntegralBasis

section RemarkEvaluation

/-- Placewise fundamental-parallelepiped box bounds `ρ` for `ℚ(√2)` from the concluding Remark:
`ρ₁ = 1 + √2` at `realPlace realQuadraticTwoEmb` and `ρ₂ = √2` at the conjugate real place. -/
noncomputable def realQuadraticTwoRho (w : InfinitePlace RealQuadraticTwo) : ℝ := by
  classical
  exact if w = realPlace realQuadraticTwoEmb then 1 + Real.sqrt 2 else Real.sqrt 2

@[simp]
theorem realQuadraticTwoRho_realPlace :
    realQuadraticTwoRho (realPlace realQuadraticTwoEmb) = 1 + Real.sqrt 2 := by
  classical
  change (if realPlace realQuadraticTwoEmb = realPlace realQuadraticTwoEmb
    then 1 + Real.sqrt 2 else Real.sqrt 2) = 1 + Real.sqrt 2
  simp

theorem realQuadraticTwoRho_of_ne {w : InfinitePlace RealQuadraticTwo}
    (hw : w ≠ realPlace realQuadraticTwoEmb) :
    realQuadraticTwoRho w = Real.sqrt 2 := by
  classical
  change (if w = realPlace realQuadraticTwoEmb then 1 + Real.sqrt 2 else Real.sqrt 2) =
    Real.sqrt 2
  simp [hw]

@[simp]
theorem realQuadraticTwoRho_conjPlace :
    realQuadraticTwoRho (realPlace realQuadraticTwoConjEmb) = Real.sqrt 2 :=
  realQuadraticTwoRho_of_ne realPlace_conjEmb_ne_realPlace_emb

/-- The choice `(ρ₁, ρ₂) = (1 + √2, √2)` is a valid fundamental-parallelepiped box bound for the
`ℤ`-basis `(1, √2)` of `𝓞(ℚ(√2))`. -/
theorem isParallelepipedBound_realQuadraticTwo :
    IsParallelepipedBound realQuadraticTwoBasis realQuadraticTwoRho := by
  rw [isParallelepipedBound_iff]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ge_one : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  refine ⟨fun w ↦ ?_, fun c hc ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩⟩
  · rcases infinitePlace_eq_emb_or_conjEmb w with rfl | rfl
    · rw [realQuadraticTwoRho_realPlace]; linarith
    · rw [realQuadraticTwoRho_conjPlace]; exact hsqrt_pos
  · have hc0 := hc 0
    have hc1 := hc 1
    rw [Set.mem_Icc] at hc0 hc1
    rw [Fin.sum_univ_two, realQuadraticTwoBasis_zero, realQuadraticTwoBasis_one]
    rcases w with ⟨w, hw⟩
    rcases infinitePlace_eq_emb_or_conjEmb w with rfl | rfl
    · simp only [realQuadraticTwoRho_realPlace, map_one, coe_realQuadraticTwoGen,
        embedding_of_isReal_realPlace, realQuadraticTwoEmb_sqrt]
      rw [abs_le]
      constructor <;> nlinarith
    · simp only [realQuadraticTwoRho_conjPlace, map_one, coe_realQuadraticTwoGen,
        embedding_of_isReal_realPlace, realQuadraticTwoConjEmb_sqrt]
      rw [abs_le]
      constructor <;> nlinarith
  · exact False.elim (not_isComplex_realQuadraticTwo w.val w.prop)

/-- Exact evaluation of the Remark constant `B_{ℚ(√2)} = √|Δ_{ℚ(√2)}| ρ₁ ρ₂ = 2 · 2 · (1 + √2)`
for `m = 2`. -/
theorem remarkBound_realQuadraticTwo_eq :
    remarkBound RealQuadraticTwo realQuadraticTwoRho = 2 * 2 * (1 + Real.sqrt 2) := by
  classical
  rw [remarkBound_def, nrComplexPlaces_realQuadraticTwo, discr_realQuadraticTwo]
  let s : Finset (InfinitePlace RealQuadraticTwo) :=
    {realPlace realQuadraticTwoEmb, realPlace realQuadraticTwoConjEmb}
  have hs_univ : (Finset.univ : Finset (InfinitePlace RealQuadraticTwo)) = s := by
    ext w
    simp only [Finset.mem_univ, true_iff, s, Finset.mem_insert, Finset.mem_singleton]
    exact infinitePlace_eq_emb_or_conjEmb w
  rw [hs_univ, Finset.prod_pair realPlace_conjEmb_ne_realPlace_emb.symm,
    realQuadraticTwoRho_realPlace, realQuadraticTwoRho_conjPlace]
  have hsqrt8 : Real.sqrt |(8 : ℝ)| * Real.sqrt 2 = 4 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 8), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have h16 : (8 : ℝ) * 2 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  simp only [pow_zero, one_mul, div_one, Int.cast_ofNat]
  calc Real.sqrt |(8 : ℝ)| * ((1 + Real.sqrt 2) * Real.sqrt 2)
      = (Real.sqrt |(8 : ℝ)| * Real.sqrt 2) * (1 + Real.sqrt 2) := by ring
    _ = 4 * (1 + Real.sqrt 2) := by rw [hsqrt8]
    _ = 2 * 2 * (1 + Real.sqrt 2) := by ring

/-- Twice the Remark constant `2 B_{ℚ(√2)}` equals `4 · 2 · (1 + √2)`. -/
theorem two_mul_remarkBound_realQuadraticTwo_eq :
    2 * remarkBound RealQuadraticTwo realQuadraticTwoRho = 4 * 2 * (1 + Real.sqrt 2) := by
  rw [remarkBound_realQuadraticTwo_eq]
  ring

/-- Disproof of the factor-of-2 arithmetic slip in the concluding Remark (`main.tex`, lines
555–556) at `m = 2`: `B_{ℚ(√2)} = √|Δ_{ℚ(√2)}| ρ₁ ρ₂ ≠ 4 · 2 · (1 + √2)`. -/
theorem remarkBound_realQuadraticTwo_ne_four_mul :
    remarkBound RealQuadraticTwo realQuadraticTwoRho ≠ 4 * 2 * (1 + Real.sqrt 2) := by
  rw [remarkBound_realQuadraticTwo_eq]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Concrete non-vacuity of `pisotSet RealQuadraticTwo realQuadraticTwoEmb`: the silver ratio
`1 + √2` is a Pisot generator of `ℚ(√2)`. -/
theorem one_add_sqrt_two_mem_pisotSet :
    1 + Real.sqrt 2 ∈ pisotSet RealQuadraticTwo realQuadraticTwoEmb := by
  let θ : 𝓞 RealQuadraticTwo := 1 + realQuadraticTwoGen
  have hθ_coe : (θ : RealQuadraticTwo) = 1 + realQuadraticTwoSqrt := by
    change algebraMap (𝓞 RealQuadraticTwo) RealQuadraticTwo (1 + realQuadraticTwoGen) = _
    rw [map_add, map_one]
    rfl
  have hθ_emb : realQuadraticTwoEmb (θ : RealQuadraticTwo) = 1 + Real.sqrt 2 := by
    rw [hθ_coe, map_add, map_one, realQuadraticTwoEmb_sqrt]
  rw [← hθ_emb, mem_pisotSet_of_ringOfIntegers_iff]
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by linarith, fun w hw ↦ ?_⟩
  rcases infinitePlace_eq_emb_or_conjEmb w with rfl | rfl
  · exact False.elim (hw rfl)
  · rw [hθ_coe, realPlace_apply, map_add, map_one, realQuadraticTwoConjEmb_sqrt, abs_lt]
    constructor <;> linarith

end RemarkEvaluation

end Papers.arxiv_2503_21028
