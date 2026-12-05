module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766, https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Trace.Basic

/-!
# Complex Embeddings and Gram Matrices of Pure Quartic Number Fields

This file constructs the four complex embeddings of a pure quartic field
`PureQuarticField m = ℚ(m^{1/4})` (uniformly for `m > 0` and `m < 0`) and computes the Minkowski
Gram matrices of all five Funakura integral bases `B_I..B_V` together with their `3 × 3`
trace-zero projection Gram matrices.

## Main declarations

* `Papers.arxiv_2506_23766.minkowskiVec`: the canonical Minkowski Euclidean embedding
  `x ↦ WithLp.toLp 2 (NumberField.canonicalEmbedding K x)`.
* `Papers.arxiv_2506_23766.quarticEmbed`: the four explicit embeddings
  `PureQuarticField m →+* ℂ` indexed by `Fin 4`.
* `Papers.arxiv_2506_23766.quarticEmbedEquiv`: bijection `Fin 4 ≃ (PureQuarticField m →+* ℂ)`.
* `Papers.arxiv_2506_23766.alphaNormSq`, `betaNormSq`, `gammaNormSq`: the common squared
  complex moduli `|α|²`, `|β|²`, `|γ|²` across all embeddings.
* `Papers.arxiv_2506_23766.gramPII`: the diagonal Gram matrix `P_{II, ±}`.
* `Papers.arxiv_2506_23766.gram_basisIIVec`: diagonal Gram matrix of `B_II = (1, α, β, γ)`.
* `Papers.arxiv_2506_23766.gram_funakuraBasisVec`: uniform congruence identity
  `P_{*, ±} = C_* P_{II, ±} C_*ᵀ` for all five Funakura types and both signs of `m`.
* `Papers.arxiv_2506_23766.gram_funakuraBasisVec_I`, `gram_funakuraBasisVec_III`,
  `gram_funakuraBasisVec_IV`, `gram_funakuraBasisVec_V`: explicit entry-by-entry Gram matrices.
* `Papers.arxiv_2506_23766.gram_traceZero_funakuraBasisVec` and
  `Papers.arxiv_2506_23766.gram_traceZero_funakuraBasisVec_eq_smul_torus`: `3 × 3` trace-zero
  Gram matrix and its proportionality to `C_{*,3} diag(1 / b, √(c / |a|), √(|a| / c)) C_{*,3}ᵀ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 3 (Propositions 3.3–3.8) and Section 4 (trace-zero projection Gram matrix) of
  `Apr_14.tex` (`arXiv:2506.23766`).

## Formalization Notes

* In `P_{I, ±}`, the bottom-right `(4, 4)` entry (`(3, 3)` zero-indexed) equals
  `(a^2 b^2 + |α|^2 + b^2 |β|^2 + |γ|^2) / 4`; the source text prints `a b^2 + b |α|^2` in the
  first two terms.
* In `P_{IV, ±}`, the bottom-right `(4, 4)` entry equals `|β|^2 + |γ|^2`; the source text omits
  the `|β|^2` term.
* In `P_{V, ±}`, the bottom-right `(4, 4)` entry equals `|α|^2 + (b^2 / 16) |β|^2 + (1 / 4) |γ|^2`;
  the source text prints `b^2 / 64` instead of `b^2 / 16`.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2506_23766

/-! ### Minkowski Euclidean Embedding and Gram Matrix Linearity -/

/-- The canonical Minkowski Euclidean embedding `j : K → EuclideanSpace ℂ (K →+* ℂ)` sending
`x` to `WithLp.toLp 2 (NumberField.canonicalEmbedding K x)`. -/
noncomputable def minkowskiVec {K : Type*} [Field K] (x : K) :
    EuclideanSpace ℂ (K →+* ℂ) :=
  WithLp.toLp 2 (NumberField.canonicalEmbedding K x)

theorem minkowskiVec_def {K : Type*} [Field K] (x : K) :
    minkowskiVec x = WithLp.toLp 2 (NumberField.canonicalEmbedding K x) := by
  rfl

/-- Real-valued Euclidean inner product of two Minkowski vectors equals
`∑ σ : K →+* ℂ, (σ x * star (σ y)).re`. -/
theorem inner_minkowskiVec {K : Type*} [Field K] [NumberField K] (x y : K) :
    @inner ℝ (EuclideanSpace ℂ (K →+* ℂ)) _ (minkowskiVec x) (minkowskiVec y) =
      ∑ σ : K →+* ℂ, (σ x * star (σ y)).re := by
  rw [minkowskiVec_def, minkowskiVec_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [NumberField.canonicalEmbedding.apply_at, Complex.inner]
  have hconj : ((σ y) * star (σ x)).re = (σ x * star (σ y)).re := by
    rw [← Complex.conj_re]
    simp [mul_comm]
  simpa [Complex.star_def] using hconj

private lemma minkowskiVec_sum {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (f : ι → K) :
    minkowskiVec (∑ i ∈ s, f i) = ∑ i ∈ s, minkowskiVec (f i) := by
  ext σ
  simp [minkowskiVec_def, NumberField.canonicalEmbedding.apply_at]

private lemma minkowskiVec_ratCast_mul {m : ℤ} [Fact (Irreducible (quarticPoly m))]
    (q : ℚ) (x : PureQuarticField m) :
    minkowskiVec (AdjoinRoot.of (quarticPoly m) q * x) = (q : ℝ) • minkowskiVec x := by
  ext σ
  have hof : AdjoinRoot.of (quarticPoly m) q = (q : PureQuarticField m) := rfl
  rw [hof, minkowskiVec_def, minkowskiVec_def]
  simp only [WithLp.ofLp_smul, Pi.smul_apply,
    NumberField.canonicalEmbedding.apply_at, map_mul, map_ratCast, Complex.real_smul]
  norm_cast

private lemma gram_linearComb {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → E) :
    Matrix.gram ℝ (fun i ↦ ∑ j : Fin n, U i j • v j) = U * Matrix.gram ℝ v * Uᵀ := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### Explicit Complex Embeddings of `PureQuarticField m` -/

/-- The positive real fourth root `|m|^{1/4} = √(√|m|)` of `|m|`. -/
noncomputable def quarticRootAbs (m : ℤ) : ℝ :=
  Real.sqrt (Real.sqrt |(m : ℝ)|)

theorem quarticRootAbs_def (m : ℤ) :
    quarticRootAbs m = Real.sqrt (Real.sqrt |(m : ℝ)|) := by
  rfl

theorem quarticRootAbs_nonneg (m : ℤ) : 0 ≤ quarticRootAbs m :=
  Real.sqrt_nonneg _

theorem quarticRootAbs_pos {m : ℤ} (hm : m ≠ 0) : 0 < quarticRootAbs m := by
  rw [quarticRootAbs_def]
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr hm)))

@[simp]
theorem quarticRootAbs_sq (m : ℤ) : quarticRootAbs m ^ 2 = Real.sqrt |(m : ℝ)| := by
  rw [quarticRootAbs_def, Real.sq_sqrt (Real.sqrt_nonneg _)]

@[simp]
theorem quarticRootAbs_pow_four (m : ℤ) : quarticRootAbs m ^ 4 = |(m : ℝ)| := by
  calc
    quarticRootAbs m ^ 4 = (quarticRootAbs m ^ 2) ^ 2 := by ring
    _ = Real.sqrt |(m : ℝ)| ^ 2 := by rw [quarticRootAbs_sq]
    _ = |(m : ℝ)| := Real.sq_sqrt (abs_nonneg _)

/-- Agreement of `quarticRootAbs m` with the real power `|(m : ℝ)| ^ (1 / 4 : ℝ)`. -/
theorem quarticRootAbs_eq_rpow (m : ℤ) :
    quarticRootAbs m = |(m : ℝ)| ^ (1 / 4 : ℝ) := by
  rw [quarticRootAbs_def, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-- Primitive eighth root of unity `ζ₈ = (1 + i) / √2` with `ζ₈^4 = -1` and `|ζ₈| = 1`. -/
noncomputable def zeta8 : ℂ :=
  ((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ)

theorem zeta8_def : zeta8 = ((1 : ℂ) + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rfl

@[simp]
theorem zeta8_pow_four : zeta8 ^ 4 = -1 := by
  rw [zeta8_def, div_pow]
  have hnum : ((1 : ℂ) + Complex.I) ^ 4 = -4 := by
    have h2 : ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I := by
      ring_nf
      rw [Complex.I_sq]
      ring
    calc
      ((1 : ℂ) + Complex.I) ^ 4 = (((1 : ℂ) + Complex.I) ^ 2) ^ 2 := by ring
      _ = (2 * Complex.I) ^ 2 := by rw [h2]
      _ = 4 * Complex.I ^ 2 := by ring
      _ = -4 := by rw [Complex.I_sq]; ring
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    have h2 : (Real.sqrt 2 : ℝ) ^ 4 = 4 := by
      calc
        (Real.sqrt 2 : ℝ) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 4 := by norm_num
    exact_mod_cast h2
  rw [hnum, hden]
  norm_num

@[simp]
theorem normSq_zeta8 : Complex.normSq zeta8 = 1 := by
  rw [zeta8_def, map_div₀]
  have hnum : Complex.normSq ((1 : ℂ) + Complex.I) = 2 := by
    rw [Complex.normSq_apply]
    simp
    norm_num
  have hden : Complex.normSq ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]
  rw [hnum, hden]
  norm_num

/-- The chosen base complex fourth root of `m`: `|m|^{1/4}` when `0 ≤ m`, and
`ζ₈ · |m|^{1/4}` when `m < 0`. -/
noncomputable def baseFourthRoot (m : ℤ) : ℂ :=
  if 0 ≤ m then (quarticRootAbs m : ℂ) else zeta8 * (quarticRootAbs m : ℂ)

theorem baseFourthRoot_def (m : ℤ) :
    baseFourthRoot m =
      if 0 ≤ m then (quarticRootAbs m : ℂ) else zeta8 * (quarticRootAbs m : ℂ) := by
  rfl

@[simp]
theorem baseFourthRoot_pow_four (m : ℤ) : baseFourthRoot m ^ 4 = (m : ℂ) := by
  rw [baseFourthRoot_def]
  split_ifs with hm
  · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h4 : (quarticRootAbs m : ℝ) ^ 4 = (m : ℝ) := by
      rw [quarticRootAbs_pow_four, abs_of_nonneg hmR]
    exact_mod_cast h4
  · have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp hm)
    rw [mul_pow, zeta8_pow_four]
    have h4 : (quarticRootAbs m : ℝ) ^ 4 = -(m : ℝ) := by
      rw [quarticRootAbs_pow_four, abs_of_neg hmR]
    have h4C : ((quarticRootAbs m : ℝ) : ℂ) ^ 4 = -(m : ℂ) := by
      exact_mod_cast h4
    rw [h4C]
    ring

@[simp]
theorem normSq_baseFourthRoot (m : ℤ) :
    Complex.normSq (baseFourthRoot m) = Real.sqrt |(m : ℝ)| := by
  rw [baseFourthRoot_def]
  split_ifs
  · rw [Complex.normSq_ofReal, ← sq, quarticRootAbs_sq]
  · rw [map_mul, normSq_zeta8, one_mul, Complex.normSq_ofReal, ← sq, quarticRootAbs_sq]

theorem baseFourthRoot_ne_zero {m : ℤ} (hm : m ≠ 0) : baseFourthRoot m ≠ 0 := by
  intro h0
  have hns := congrArg Complex.normSq h0
  rw [normSq_baseFourthRoot, map_zero] at hns
  have hpos : 0 < Real.sqrt |(m : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr hm))
  linarith

/-- The four complex fourth roots `i^k · baseFourthRoot m` (`k : Fin 4`) of `m`. -/
noncomputable def embedRoot (m : ℤ) (k : Fin 4) : ℂ :=
  Complex.I ^ (k : ℕ) * baseFourthRoot m

theorem embedRoot_def (m : ℤ) (k : Fin 4) :
    embedRoot m k = Complex.I ^ (k : ℕ) * baseFourthRoot m := by
  rfl

@[simp]
theorem embedRoot_pow_four (m : ℤ) (k : Fin 4) : embedRoot m k ^ 4 = (m : ℂ) := by
  rw [embedRoot_def, mul_pow, ← pow_mul, mul_comm (k : ℕ) 4, pow_mul, Complex.I_pow_four,
    one_pow, one_mul, baseFourthRoot_pow_four]

/-- The four explicit complex embeddings `PureQuarticField m →+* ℂ` sending
`β ↦ i^k · baseFourthRoot m`. -/
noncomputable def quarticEmbed (m : ℤ) (k : Fin 4) : PureQuarticField m →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) (embedRoot m k) (by
    rw [quarticPoly_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      embedRoot_pow_four]
    simp)

@[simp]
theorem quarticEmbed_betaGen (m : ℤ) (k : Fin 4) :
    quarticEmbed m k (betaGen m) = embedRoot m k := by
  rw [quarticEmbed, betaGen_def, AdjoinRoot.lift_root]

@[simp]
theorem quarticEmbed_of (m : ℤ) (k : Fin 4) (q : ℚ) :
    quarticEmbed m k (AdjoinRoot.of (quarticPoly m) q) = (q : ℂ) := by
  rw [quarticEmbed, AdjoinRoot.lift_of]
  rfl

/-- The four embeddings `quarticEmbed m` are pairwise distinct whenever `m ≠ 0`. -/
theorem quarticEmbed_injective {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (quarticEmbed m) := by
  intro k₁ k₂ hk
  have hbeta := congrArg (fun φ : PureQuarticField m →+* ℂ ↦ φ (betaGen m)) hk
  simp only [quarticEmbed_betaGen, embedRoot_def] at hbeta
  have hI : Complex.I ^ (k₁ : ℕ) = Complex.I ^ (k₂ : ℕ) :=
    mul_right_cancel₀ (baseFourthRoot_ne_zero hm) hbeta
  fin_cases k₁ <;> fin_cases k₂
  · rfl
  · exfalso; norm_num [Complex.ext_iff] at hI
  · exfalso; norm_num [Complex.ext_iff] at hI
  · exfalso; norm_num [Complex.ext_iff, pow_three] at hI
  · exfalso; norm_num [Complex.ext_iff] at hI
  · rfl
  · exfalso; norm_num [Complex.ext_iff] at hI
  · exfalso; norm_num [Complex.ext_iff, pow_three] at hI
  · exfalso; norm_num [Complex.ext_iff] at hI
  · exfalso; norm_num [Complex.ext_iff] at hI
  · rfl
  · exfalso; norm_num [Complex.ext_iff, pow_three] at hI
  · exfalso; norm_num [Complex.ext_iff, pow_three] at hI
  · exfalso; norm_num [Complex.ext_iff, pow_three] at hI
  · exfalso; norm_num [Complex.ext_iff, pow_three] at hI
  · rfl

/-- Degree of `PureQuarticField m` over `ℚ` equals `4` for every `m : ℤ`. -/
theorem finrank_pureQuarticField_any (m : ℤ) :
    Module.finrank ℚ (PureQuarticField m) = 4 := by
  have hneq : quarticPoly m ≠ 0 := (quarticPoly_monic m).ne_zero
  rw [(AdjoinRoot.powerBasis hneq).finrank, AdjoinRoot.powerBasis_dim, quarticPoly_natDegree]

/-- Exact bijection `Fin 4 ≃ (PureQuarticField m →+* ℂ)` whenever `m ≠ 0` and
`quarticPoly m` is irreducible. -/
noncomputable def quarticEmbedEquiv {m : ℤ} (hm : m ≠ 0)
    [Fact (Irreducible (quarticPoly m))] : Fin 4 ≃ (PureQuarticField m →+* ℂ) :=
  Equiv.ofBijective (quarticEmbed m)
    ((Fintype.bijective_iff_injective_and_card (quarticEmbed m)).mpr
      ⟨quarticEmbed_injective hm, by
        rw [Fintype.card_fin, NumberField.Embeddings.card (PureQuarticField m) ℂ,
          finrank_pureQuarticField_any]⟩)

@[simp]
theorem quarticEmbedEquiv_apply {m : ℤ} (hm : m ≠ 0)
    [Fact (Irreducible (quarticPoly m))] (k : Fin 4) :
    quarticEmbedEquiv hm k = quarticEmbed m k := by
  rfl

/-! ### Squared Complex Moduli `|α|²`, `|β|²`, `|γ|²` -/

/-- Squared complex modulus `|α|² = |a * c|` of `α = β^2 / (b c)`. -/
noncomputable def alphaNormSq (a c : ℤ) : ℝ :=
  |(a : ℝ) * c|

/-- Squared complex modulus `|β|² = √|m|` of `β` for `m = a b^2 c^3`. -/
noncomputable def betaNormSq (a b c : ℤ) : ℝ :=
  Real.sqrt |(tripleValue a b c : ℝ)|

/-- Squared complex modulus `|γ|² = (√|m|)^3 / (b c^2)^2` of `γ = β^3 / (b c^2)`. -/
noncomputable def gammaNormSq (a b c : ℤ) : ℝ :=
  Real.sqrt |(tripleValue a b c : ℝ)| ^ 3 / ((b : ℝ) * (c : ℝ) ^ 2) ^ 2

theorem alphaNormSq_def (a c : ℤ) : alphaNormSq a c = |(a : ℝ) * c| := by
  rfl

theorem betaNormSq_def (a b c : ℤ) :
    betaNormSq a b c = Real.sqrt |(tripleValue a b c : ℝ)| := by
  rfl

theorem gammaNormSq_def (a b c : ℤ) :
    gammaNormSq a b c = Real.sqrt |(tripleValue a b c : ℝ)| ^ 3 / ((b : ℝ) * (c : ℝ) ^ 2) ^ 2 := by
  rfl

private lemma abs_tripleValue_eq {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    |(tripleValue a b c : ℝ)| = |(a : ℝ) * c| * ((b : ℝ) * c) ^ 2 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  rw [tripleValue_def]
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_mul, abs_of_pos hbR, abs_of_pos hcR]
  ring

/-- Expression `|α|² = |m| / (b c)^2` when `b > 0` and `c > 0`. -/
theorem alphaNormSq_eq_div {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    alphaNormSq a c = |(tripleValue a b c : ℝ)| / ((b : ℝ) * c) ^ 2 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hbc : ((b : ℝ) * c) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hbR.ne' hcR.ne')
  rw [alphaNormSq_def, abs_tripleValue_eq hb hc, mul_div_cancel_right₀ _ hbc]

/-- Expression `|β|² = b * c * √|a * c|` when `b > 0` and `c > 0`. -/
theorem betaNormSq_eq {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    betaNormSq a b c = (b : ℝ) * c * Real.sqrt |(a : ℝ) * c| := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  rw [betaNormSq_def, abs_tripleValue_eq hb hc, Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq (mul_nonneg hbR.le hcR.le), mul_comm]

/-- Expression `|γ|² = |a| * b * √|a * c|` when `b > 0` and `c > 0`. -/
theorem gammaNormSq_eq {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    gammaNormSq a b c = |(a : ℝ)| * b * Real.sqrt |(a : ℝ) * c| := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hsq : Real.sqrt |(a : ℝ) * c| ^ 2 = |(a : ℝ)| * c := by
    rw [Real.sq_sqrt (abs_nonneg _), abs_mul, abs_of_pos hcR]
  have hden : ((b : ℝ) * (c : ℝ) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero hbR.ne' (pow_ne_zero 2 hcR.ne'))
  rw [gammaNormSq_def, ← betaNormSq_def, betaNormSq_eq hb hc]
  have hnum : ((b : ℝ) * c * Real.sqrt |(a : ℝ) * c|) ^ 3 =
      ((b : ℝ) * (c : ℝ) ^ 2) ^ 2 * (|(a : ℝ)| * b * Real.sqrt |(a : ℝ) * c|) := by
    calc
      ((b : ℝ) * c * Real.sqrt |(a : ℝ) * c|) ^ 3
          = (b : ℝ) ^ 3 * c ^ 3 * (Real.sqrt |(a : ℝ) * c| ^ 2) * Real.sqrt |(a : ℝ) * c| := by
              ring
      _ = (b : ℝ) ^ 3 * c ^ 3 * (|(a : ℝ)| * c) * Real.sqrt |(a : ℝ) * c| := by rw [hsq]
      _ = ((b : ℝ) * (c : ℝ) ^ 2) ^ 2 * (|(a : ℝ)| * b * Real.sqrt |(a : ℝ) * c|) := by ring
  rw [hnum, mul_div_cancel_left₀ _ hden]

private lemma tripleValue_ne_zero {a b c : ℤ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c) :
    tripleValue a b c ≠ 0 := by
  rw [tripleValue_def]
  exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hb.ne')) (pow_ne_zero 3 hc.ne')

/-! ### Proposition 3.3: Diagonal Gram Matrix `P_{II, ±}` -/

/-- The `4 × 4` diagonal Gram matrix `P_{II, ±} = diag(4, 4|α|², 4|β|², 4|γ|²)` of `B_II`. -/
noncomputable def gramPII (a b c : ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![4, 4 * alphaNormSq a c, 4 * betaNormSq a b c, 4 * gammaNormSq a b c]

theorem gramPII_def (a b c : ℤ) :
    gramPII a b c =
      Matrix.diagonal ![4, 4 * alphaNormSq a c, 4 * betaNormSq a b c, 4 * gammaNormSq a b c] := by
  rfl

private def basisIIExp : Fin 4 → ℕ := ![0, 2, 1, 3]

private noncomputable def basisIIBaseVal (a b c : ℤ) : Fin 4 → ℂ :=
  ![1,
    baseFourthRoot (tripleValue a b c) ^ 2 * (((b : ℚ) * (c : ℚ))⁻¹ : ℂ),
    baseFourthRoot (tripleValue a b c),
    baseFourthRoot (tripleValue a b c) ^ 3 * (((b : ℚ) * (c : ℚ) ^ 2)⁻¹ : ℂ)]

private lemma quarticEmbed_basisIIVec (a b c : ℤ) (k i : Fin 4) :
    quarticEmbed (tripleValue a b c) k (basisIIVec a b c i) =
      (Complex.I ^ basisIIExp i) ^ (k : ℕ) * basisIIBaseVal a b c i := by
  fin_cases i
  · change quarticEmbed (tripleValue a b c) k (basisIIVec a b c 0) = _
    simp [basisIIExp, basisIIBaseVal]
  · change quarticEmbed (tripleValue a b c) k (basisIIVec a b c 1) =
      (Complex.I ^ 2) ^ (k : ℕ) *
        (baseFourthRoot (tripleValue a b c) ^ 2 * (((b : ℚ) * (c : ℚ))⁻¹ : ℂ))
    rw [basisIIVec_one, alphaGen_def, map_mul, map_pow, quarticEmbed_betaGen, quarticEmbed_of,
      embedRoot_def, mul_pow, ← pow_mul, mul_comm (k : ℕ) 2, pow_mul, mul_assoc]
    push_cast
    rfl
  · change quarticEmbed (tripleValue a b c) k (basisIIVec a b c 2) =
      (Complex.I ^ 1) ^ (k : ℕ) * baseFourthRoot (tripleValue a b c)
    rw [basisIIVec_two, quarticEmbed_betaGen, embedRoot_def, pow_one]
  · change quarticEmbed (tripleValue a b c) k (basisIIVec a b c 3) =
      (Complex.I ^ 3) ^ (k : ℕ) *
        (baseFourthRoot (tripleValue a b c) ^ 3 * (((b : ℚ) * (c : ℚ) ^ 2)⁻¹ : ℂ))
    rw [basisIIVec_three, gammaGen_def, map_mul, map_pow, quarticEmbed_betaGen, quarticEmbed_of,
      embedRoot_def, mul_pow, ← pow_mul, mul_comm (k : ℕ) 3, pow_mul, mul_assoc]
    push_cast
    rfl

private lemma character_sum_I (i j : Fin 4) :
    ∑ k : Fin 4,
        (Complex.I ^ basisIIExp i) ^ (k : ℕ) * star ((Complex.I ^ basisIIExp j) ^ (k : ℕ)) =
      if i = j then (4 : ℂ) else 0 := by
  have hstarI : star Complex.I = -Complex.I := by
    simp
  fin_cases i <;> fin_cases j <;>
    simp [basisIIExp, Fin.sum_univ_four, hstarI, Complex.I_sq] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

private lemma normSq_basisIIBaseVal {a b c : ℤ} (hb : 0 < b) (hc : 0 < c) (i : Fin 4) :
    Complex.normSq (basisIIBaseVal a b c i) =
      ![1, alphaNormSq a c, betaNormSq a b c, gammaNormSq a b c] i := by
  fin_cases i
  · simp [basisIIBaseVal]
  · change Complex.normSq
        (baseFourthRoot (tripleValue a b c) ^ 2 * (((b : ℚ) * (c : ℚ))⁻¹ : ℂ)) =
      alphaNormSq a c
    rw [map_mul, map_pow, normSq_baseFourthRoot]
    have hq : Complex.normSq ((((b : ℚ) * (c : ℚ))⁻¹ : ℂ)) = (((b : ℝ) * c) ^ 2)⁻¹ := by
      have hcast : ((((b : ℚ) * (c : ℚ))⁻¹ : ℂ)) = (((((b : ℝ) * c)⁻¹ : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.normSq_ofReal, ← sq, inv_pow]
    rw [hq, Real.sq_sqrt (abs_nonneg _), alphaNormSq_eq_div hb hc, div_eq_mul_inv]
  · change Complex.normSq (baseFourthRoot (tripleValue a b c)) = betaNormSq a b c
    rw [normSq_baseFourthRoot, betaNormSq_def]
  · change Complex.normSq
        (baseFourthRoot (tripleValue a b c) ^ 3 * (((b : ℚ) * (c : ℚ) ^ 2)⁻¹ : ℂ)) =
      gammaNormSq a b c
    rw [map_mul, map_pow, normSq_baseFourthRoot]
    have hq : Complex.normSq ((((b : ℚ) * (c : ℚ) ^ 2)⁻¹ : ℂ)) =
        (((b : ℝ) * (c : ℝ) ^ 2) ^ 2)⁻¹ := by
      have hcast : ((((b : ℚ) * (c : ℚ) ^ 2)⁻¹ : ℂ)) =
          (((((b : ℝ) * (c : ℝ) ^ 2)⁻¹ : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.normSq_ofReal, ← sq, inv_pow]
    rw [hq, gammaNormSq_def, div_eq_mul_inv]

/-- Proposition 3.3: for every `a ≠ 0` and `b, c > 0` (covering both `m > 0` and `m < 0`), the
Minkowski Gram matrix of the Type II basis `(1, α, β, γ)` is diagonal and equals
`gramPII a b c = diag(4, 4|α|², 4|β|², 4|γ|²)`. -/
theorem gram_basisIIVec {a b c : ℤ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i ↦ minkowskiVec (basisIIVec a b c i)) = gramPII a b c := by
  have hm : tripleValue a b c ≠ 0 := tripleValue_ne_zero ha hb hc
  ext i j
  rw [Matrix.gram_apply, inner_minkowskiVec]
  rw [← Equiv.sum_comp (quarticEmbedEquiv hm)]
  simp only [quarticEmbedEquiv_apply, quarticEmbed_basisIIVec]
  have hsum :
      ∑ k : Fin 4,
          ((Complex.I ^ basisIIExp i) ^ (k : ℕ) * basisIIBaseVal a b c i *
            star ((Complex.I ^ basisIIExp j) ^ (k : ℕ) * basisIIBaseVal a b c j)).re =
        ((∑ k : Fin 4,
            (Complex.I ^ basisIIExp i) ^ (k : ℕ) * star ((Complex.I ^ basisIIExp j) ^ (k : ℕ))) *
          (basisIIBaseVal a b c i * star (basisIIBaseVal a b c j))).re := by
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul']
    ring_nf
  rw [hsum, character_sum_I, gramPII_def, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    have hmul : basisIIBaseVal a b c i * star (basisIIBaseVal a b c i) =
        (Complex.normSq (basisIIBaseVal a b c i) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hmul]
    have hre : ((4 : ℂ) * (Complex.normSq (basisIIBaseVal a b c i) : ℂ)).re =
        4 * Complex.normSq (basisIIBaseVal a b c i) := by
      simp
    rw [hre, normSq_basisIIBaseVal hb hc i]
    fin_cases i <;> simp
  · simp

/-! ### Propositions 3.4–3.8: Gram Matrices of All Five Funakura Bases -/

private lemma minkowskiVec_funakuraBasisVec (t : QuarticType) {a b c : ℤ}
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] (i : Fin 4) :
    minkowskiVec (funakuraBasisVec t a b c i) =
      ∑ j : Fin 4, ((changeMatrix t a b i j : ℚ) : ℝ) • minkowskiVec (basisIIVec a b c j) := by
  rw [funakuraBasisVec_def, minkowskiVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact minkowskiVec_ratCast_mul (changeMatrix t a b i j) (basisIIVec a b c j)

/-- Proposition 3.8: for every Funakura type `t ∈ {I, II, III, IV, V}` and both signs of `m`,
the Minkowski Gram matrix of the Funakura basis `B_t` equals `C_t * P_{II, ±} * C_tᵀ`. -/
theorem gram_funakuraBasisVec (t : QuarticType) {a b c : ℤ}
    (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec t a b c i)) =
      (changeMatrix t a b).map ((↑) : ℚ → ℝ) * gramPII a b c *
        ((changeMatrix t a b).map ((↑) : ℚ → ℝ))ᵀ := by
  let U : Matrix (Fin 4) (Fin 4) ℝ := (changeMatrix t a b).map ((↑) : ℚ → ℝ)
  have hfun : (fun i ↦ minkowskiVec (funakuraBasisVec t a b c i)) =
      fun i ↦ ∑ j : Fin 4, U i j • minkowskiVec (basisIIVec a b c j) := by
    funext i
    simpa [U, Matrix.map_apply] using minkowskiVec_funakuraBasisVec t (a := a) (b := b) (c := c) i
  rw [hfun]
  simpa [U] using (gram_linearComb U (fun j ↦ minkowskiVec (basisIIVec a b c j))).trans
    (by rw [gram_basisIIVec ha hb hc])

/-- Proposition 3.4 (Type I): explicit `4 × 4` Minkowski Gram matrix `P_{I, ±}`.
Note: the `(3, 3)` entry (`(4, 4)` 1-indexed) is `((a * b)^2 + |α|^2 + b^2 |β|^2 + |γ|^2) / 4`,
correcting the source printing `(a b^2 + b |α|^2 + b^2 |β|^2 + |γ|^2) / 4`. -/
theorem gram_funakuraBasisVec_I {a b c : ℤ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .I a b c i)) =
      Matrix.of
        ![![4, 2, 0, (a : ℝ) * b],
          ![2, 1 + alphaNormSq a c, 0, ((a : ℝ) * b + alphaNormSq a c) / 2],
          ![0, 0, 4 * betaNormSq a b c, (b : ℝ) * betaNormSq a b c],
          ![(a : ℝ) * b, ((a : ℝ) * b + alphaNormSq a c) / 2, (b : ℝ) * betaNormSq a b c,
            (((a : ℝ) * b) ^ 2 + alphaNormSq a c + (b : ℝ) ^ 2 * betaNormSq a b c +
              gammaNormSq a b c) / 4]] := by
  rw [gram_funakuraBasisVec .I ha hb hc, gramPII_def, changeMatrix_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Type II specialization of `gram_funakuraBasisVec`: `P_{II, ±} = gramPII a b c`. -/
theorem gram_funakuraBasisVec_II {a b c : ℤ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .II a b c i)) = gramPII a b c := by
  rw [gram_funakuraBasisVec .II ha hb hc, changeMatrix_II]
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℚ).map ((↑) : ℚ → ℝ) = 1 := by
    ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [h1, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

/-- Proposition 3.5 (Type III): explicit `4 × 4` Minkowski Gram matrix `P_{III, ±}`. -/
theorem gram_funakuraBasisVec_III {a b c : ℤ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .III a b c i)) =
      Matrix.of
        ![![4, 2, 0, 0],
          ![2, 1 + alphaNormSq a c, 0, 0],
          ![0, 0, 4 * betaNormSq a b c, 2 * betaNormSq a b c],
          ![0, 0, 2 * betaNormSq a b c, betaNormSq a b c + gammaNormSq a b c]] := by
  rw [gram_funakuraBasisVec .III ha hb hc, gramPII_def, changeMatrix_III]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Proposition 3.6 (Type IV): explicit `4 × 4` Minkowski Gram matrix `P_{IV, ±}`.
Note: the `(3, 3)` entry (`(4, 4)` 1-indexed) is `|β|^2 + |γ|^2`, correcting the source printing
`|γ|^2`. -/
theorem gram_funakuraBasisVec_IV {a b c : ℤ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .IV a b c i)) =
      Matrix.of
        ![![4, 0, 2, 0],
          ![0, 4 * alphaNormSq a c, 2 * alphaNormSq a c, 0],
          ![2, 2 * alphaNormSq a c, 1 + alphaNormSq a c + betaNormSq a b c, betaNormSq a b c],
          ![0, 0, betaNormSq a b c, betaNormSq a b c + gammaNormSq a b c]] := by
  rw [gram_funakuraBasisVec .IV ha hb hc, gramPII_def, changeMatrix_IV]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Proposition 3.7 (Type V): explicit `4 × 4` Minkowski Gram matrix `P_{V, ±}`.
Note: the `(3, 3)` entry (`(4, 4)` 1-indexed) is `|α|^2 + (b^2 / 16) |β|^2 + (1 / 4) |γ|^2`,
correcting the source printing `b^2 / 64`. -/
theorem gram_funakuraBasisVec_V {a b c : ℤ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i ↦ minkowskiVec (funakuraBasisVec .V a b c i)) =
      Matrix.of
        ![![4, 0, 2, 0],
          ![0, 4 * alphaNormSq a c, 2 * alphaNormSq a c, 2 * alphaNormSq a c],
          ![2, 2 * alphaNormSq a c, 1 + alphaNormSq a c + betaNormSq a b c,
            alphaNormSq a c + (b : ℝ) / 4 * betaNormSq a b c],
          ![0, 2 * alphaNormSq a c, alphaNormSq a c + (b : ℝ) / 4 * betaNormSq a b c,
            alphaNormSq a c + (b : ℝ) ^ 2 / 16 * betaNormSq a b c +
              (1 / 4 : ℝ) * gammaNormSq a b c]] := by
  rw [gram_funakuraBasisVec .V ha hb hc, gramPII_def, changeMatrix_V]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-! ### Trace-Zero Projection Gram Matrix and Torus Scaling -/

/-- The `3 × 3` diagonal Gram matrix `P_{II,3} = diag(4|α|², 4|β|², 4|γ|²)` of `(α, β, γ)`. -/
noncomputable def gramPIIThree (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![4 * alphaNormSq a c, 4 * betaNormSq a b c, 4 * gammaNormSq a b c]

theorem gramPIIThree_def (a b c : ℤ) :
    gramPIIThree a b c =
      Matrix.diagonal ![4 * alphaNormSq a c, 4 * betaNormSq a b c, 4 * gammaNormSq a b c] := by
  rfl

/-- The rescaled torus diagonal matrix `diag(1 / b, √(c / |a|), √(|a| / c))` matching
`(4 * |a| * b * c)⁻¹ • gramPIIThree a b c`. -/
noncomputable def torusDiagMatrix (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![1 / (b : ℝ), Real.sqrt ((c : ℝ) / |(a : ℝ)|), Real.sqrt (|(a : ℝ)| / (c : ℝ))]

theorem torusDiagMatrix_def (a b c : ℤ) :
    torusDiagMatrix a b c =
      Matrix.diagonal
        ![1 / (b : ℝ), Real.sqrt ((c : ℝ) / |(a : ℝ)|), Real.sqrt (|(a : ℝ)| / (c : ℝ))] := by
  rfl

/-- The lower-right `3 × 3` block of `changeMatrix t a b` is independent of `a` and equals
`changeMatrixThree t b`. -/
theorem changeMatrix_succ_succ (t : QuarticType) (a b : ℤ) (i j : Fin 3) :
    changeMatrix t a b i.succ j.succ = changeMatrixThree t b i j := by
  rw [changeMatrixThree_apply]
  cases t <;> fin_cases i <;> fin_cases j <;> simp

/-- Field trace of the `i`-th Funakura basis vector equals `4 * C_t i 0`. -/
theorem trace_funakuraBasisVec (t : QuarticType) {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (i : Fin 4) :
    Algebra.trace ℚ (PureQuarticField (tripleValue a b c)) (funakuraBasisVec t a b c i) =
      4 * changeMatrix t a b i 0 := by
  rw [funakuraBasisVec_def, map_sum]
  have hterm : ∀ j : Fin 4,
      Algebra.trace ℚ (PureQuarticField (tripleValue a b c))
          (AdjoinRoot.of (quarticPoly (tripleValue a b c)) (changeMatrix t a b i j) *
            basisIIVec a b c j) =
        changeMatrix t a b i j * (if j = 0 then 4 else 0) := fun j ↦ by
    rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul,
      trace_basisIIVec hb hc j]
  simp_rw [hterm]
  rw [Fin.sum_univ_four]
  simp [mul_comm]

/-- Applying the trace-zero map `x ↦ 4 x - Tr(x) · 1` to `funakuraBasisVec t a b c i.succ`
annihilates the `1`-component and scales the `(α, β, γ)` components by `4`. -/
theorem traceZero_funakuraBasisVec_eq (t : QuarticType) {a b c : ℤ} (hb : b ≠ 0) (hc : c ≠ 0)
    (i : Fin 3) :
    4 * funakuraBasisVec t a b c i.succ -
        Algebra.trace ℚ (PureQuarticField (tripleValue a b c))
          (funakuraBasisVec t a b c i.succ) • (1 : PureQuarticField (tripleValue a b c)) =
      ∑ j : Fin 3,
        AdjoinRoot.of (quarticPoly (tripleValue a b c)) (4 * changeMatrixThree t b i j) *
          basisIIVec a b c j.succ := by
  rw [trace_funakuraBasisVec t hb hc i.succ, funakuraBasisVec_def, Fin.sum_univ_succ, mul_add,
    Finset.mul_sum]
  have hsmul : (4 * changeMatrix t a b i.succ 0) • (1 : PureQuarticField (tripleValue a b c)) =
      4 * (AdjoinRoot.of (quarticPoly (tripleValue a b c)) (changeMatrix t a b i.succ 0) * 1) := by
    rw [Algebra.smul_def, mul_one, mul_one, AdjoinRoot.algebraMap_eq, map_mul]
    norm_cast
  rw [basisIIVec_zero, hsmul, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← changeMatrix_succ_succ t a b i j, map_mul, ← mul_assoc]
  norm_cast

/-- The `3 × 3` Minkowski Gram matrix of `(α, β, γ)` equals `gramPIIThree a b c`. -/
theorem gram_basisIIVec_succ {a b c : ℤ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i : Fin 3 ↦ minkowskiVec (basisIIVec a b c i.succ)) =
      gramPIIThree a b c := by
  have h4 := gram_basisIIVec ha hb hc
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i.succ j.succ) h4
  simpa [Matrix.gram_apply, gramPII_def, gramPIIThree_def, Matrix.diagonal_apply] using hij

/-- The `3 × 3` Minkowski Gram matrix of the trace-zero projections
`4 B_{t,i} - Tr(B_{t,i}) · 1` (`i = 1, 2, 3`) equals `16 • (C_{t,3} * P_{II,3} * C_{t,3}ᵀ)`. -/
theorem gram_traceZero_funakuraBasisVec (t : QuarticType) {a b c : ℤ}
    (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i : Fin 3 ↦
      minkowskiVec (4 * funakuraBasisVec t a b c i.succ -
        Algebra.trace ℚ (PureQuarticField (tripleValue a b c))
          (funakuraBasisVec t a b c i.succ) • (1 : PureQuarticField (tripleValue a b c)))) =
      (16 : ℝ) • ((changeMatrixThree t b).map ((↑) : ℚ → ℝ) * gramPIIThree a b c *
        ((changeMatrixThree t b).map ((↑) : ℚ → ℝ))ᵀ) := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := (changeMatrixThree t b).map ((↑) : ℚ → ℝ)
  have hvec : ∀ i : Fin 3,
      minkowskiVec (4 * funakuraBasisVec t a b c i.succ -
        Algebra.trace ℚ (PureQuarticField (tripleValue a b c))
          (funakuraBasisVec t a b c i.succ) • (1 : PureQuarticField (tripleValue a b c))) =
      (4 : ℝ) • ∑ j : Fin 3, U i j • minkowskiVec (basisIIVec a b c j.succ) := by
    intro i
    have htz := traceZero_funakuraBasisVec_eq t (a := a) hb.ne' hc.ne' i
    have hm : minkowskiVec (4 * funakuraBasisVec t a b c i.succ -
        Algebra.trace ℚ (PureQuarticField (tripleValue a b c))
          (funakuraBasisVec t a b c i.succ) • (1 : PureQuarticField (tripleValue a b c))) =
        minkowskiVec (∑ j : Fin 3,
          AdjoinRoot.of (quarticPoly (tripleValue a b c)) (4 * changeMatrixThree t b i j) *
            basisIIVec a b c j.succ) := by
      congr 1
    rw [hm, minkowskiVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [minkowskiVec_ratCast_mul, smul_smul]
    congr 1
    simp [U, Matrix.map_apply]
  have hfun : (fun i : Fin 3 ↦
      minkowskiVec (4 * funakuraBasisVec t a b c i.succ -
        Algebra.trace ℚ (PureQuarticField (tripleValue a b c))
          (funakuraBasisVec t a b c i.succ) • (1 : PureQuarticField (tripleValue a b c)))) =
      fun i ↦ ∑ j : Fin 3, (4 : ℝ) • (U i j • minkowskiVec (basisIIVec a b c j.succ)) := by
    funext i
    rw [hvec i, Finset.smul_sum]
  ext i j
  rw [Matrix.gram_apply, hvec i, hvec j, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hlin := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j)
    ((gram_linearComb U (fun k : Fin 3 ↦ minkowskiVec (basisIIVec a b c k.succ))).trans
      (by rw [gram_basisIIVec_succ ha hb hc]))
  simp only [Matrix.gram_apply] at hlin
  rw [hlin]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Rescaling identity `P_{II,3} = (4 * |a| * b * c) • diag(1 / b, √(c / |a|), √(|a| / c))`. -/
theorem gramPIIThree_eq_smul_torusDiagMatrix {a b c : ℤ}
    (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c) :
    gramPIIThree a b c = (4 * |(a : ℝ)| * b * c) • torusDiagMatrix a b c := by
  have haR : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  ext i j
  rw [gramPIIThree_def, torusDiagMatrix_def, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    fin_cases i
    · change 4 * alphaNormSq a c = (4 * |(a : ℝ)| * b * c) * (1 / (b : ℝ))
      rw [alphaNormSq_def, abs_mul, abs_of_pos hcR]
      field_simp [hbR.ne']
    · change 4 * betaNormSq a b c =
        (4 * |(a : ℝ)| * b * c) * Real.sqrt ((c : ℝ) / |(a : ℝ)|)
      rw [betaNormSq_eq hb hc]
      have hsq : |(a : ℝ)| * Real.sqrt ((c : ℝ) / |(a : ℝ)|) = Real.sqrt |(a : ℝ) * c| := by
        rw [Real.sqrt_div hcR.le, abs_mul, abs_of_pos hcR, Real.sqrt_mul haR.le]
        have hpos : Real.sqrt |(a : ℝ)| ≠ 0 := (Real.sqrt_pos.mpr haR).ne'
        field_simp [hpos]
        rw [Real.sq_sqrt haR.le]
      calc
        4 * ((b : ℝ) * c * Real.sqrt |(a : ℝ) * c|)
            = 4 * (b : ℝ) * c * (|(a : ℝ)| * Real.sqrt ((c : ℝ) / |(a : ℝ)|)) := by
                rw [hsq]; ring
        _ = 4 * |(a : ℝ)| * b * c * Real.sqrt ((c : ℝ) / |(a : ℝ)|) := by ring
    · change 4 * gammaNormSq a b c =
        (4 * |(a : ℝ)| * b * c) * Real.sqrt (|(a : ℝ)| / (c : ℝ))
      rw [gammaNormSq_eq hb hc]
      have hsq : (c : ℝ) * Real.sqrt (|(a : ℝ)| / (c : ℝ)) = Real.sqrt |(a : ℝ) * c| := by
        rw [Real.sqrt_div haR.le, abs_mul, abs_of_pos hcR, Real.sqrt_mul haR.le]
        have hpos : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcR).ne'
        field_simp [hpos]
        rw [Real.sq_sqrt hcR.le]
      calc
        4 * (|(a : ℝ)| * b * Real.sqrt |(a : ℝ) * c|)
            = 4 * |(a : ℝ)| * b * ((c : ℝ) * Real.sqrt (|(a : ℝ)| / (c : ℝ))) := by
                rw [hsq]; ring
        _ = 4 * |(a : ℝ)| * b * c * Real.sqrt (|(a : ℝ)| / (c : ℝ)) := by ring
  · simp

/-- Direct torus-orbit Gram identity: the `3 × 3` trace-zero projection Gram matrix of the
Funakura basis `B_t` equals `(64 * |a| * b * c) • (C_{t,3} * torusDiagMatrix a b c * C_{t,3}ᵀ)`. -/
theorem gram_traceZero_funakuraBasisVec_eq_smul_torus (t : QuarticType) {a b c : ℤ}
    (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    [Fact (Irreducible (quarticPoly (tripleValue a b c)))] :
    Matrix.gram ℝ (fun i : Fin 3 ↦
      minkowskiVec (4 * funakuraBasisVec t a b c i.succ -
        Algebra.trace ℚ (PureQuarticField (tripleValue a b c))
          (funakuraBasisVec t a b c i.succ) • (1 : PureQuarticField (tripleValue a b c)))) =
      (64 * |(a : ℝ)| * b * c) •
        ((changeMatrixThree t b).map ((↑) : ℚ → ℝ) * torusDiagMatrix a b c *
          ((changeMatrixThree t b).map ((↑) : ℚ → ℝ))ᵀ) := by
  rw [gram_traceZero_funakuraBasisVec t ha hb hc, gramPIIThree_eq_smul_torusDiagMatrix ha hb hc,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  ring

/-- Determinant of `torusDiagMatrix a b c` equals `1 / b` whenever `a ≠ 0` and `c > 0`. -/
theorem det_torusDiagMatrix {a b c : ℤ} (ha : a ≠ 0) (hc : 0 < c) :
    (torusDiagMatrix a b c).det = 1 / (b : ℝ) := by
  have haR : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  rw [torusDiagMatrix_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hcR.le haR.le)]
  have h1 : (c : ℝ) / |(a : ℝ)| * (|(a : ℝ)| / (c : ℝ)) = 1 := by
    field_simp [haR.ne', hcR.ne']
  rw [h1, Real.sqrt_one, mul_one]

end Papers.arxiv_2506_23766
