module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.HermitePade
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2507_15672.TrigonometricSeries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Problem `A^t`, Example 2, and Determinantal Apparatus (Sections 2.1–2.2)

Definitions, Example 2 (`\label{ex2}`), and determinantal machinery (`\label{eq3.6}`,
`\label{eq3.7}`, `\label{de8}`, `\label{de9}`) for trigonometric Hermite–Padé approximations in
Starovoitov, Kruglikov, and Osnach (`arXiv:2507.15672`).

## Main declarations

* `IsTrigHermitePadeApprox`, `HasUniqueTrigHermitePade`, `trigHermitePadeRatio`,
  `trigHermitePadeRatio_unique`: Problem `A^t`, uniqueness up to scalar factor (`\label{de6}`),
  and rational approximants (`\label{de7}`).
* `example2TrigSeries`, `example2Coeff`, `example2Q`, `example2P`, `example2_solution_iff`,
  `example2_complex_nonproportional_to_real`, `example2_pi1_pi2_ne`,
  `not_hasUniqueTrigHermitePade_example2`: Example 2 (`\label{ex2}`) and non-uniqueness witness.
* `TrigRowIndex`, `trigRowEquiv`, `trigRowShift`, `trigColExp`, `trigHMatrix`, `trigMiddleIdx`,
  `trigDBordered`, `trigCofactor`, `det_trigDBordered`, `trigQPoly`, `trigDDet`, `trigRemDet`,
  `trigPPoly`, `trigDeltaMatrix`, `trigDeltaDet`, `IsWeaklyNormal`, `IsWeaklyPerfect`:
  determinantal polynomials, remainder determinants, and weak normality / weak perfection.
-/

public section

open scoped Matrix Polynomial LaurentPolynomial BigOperators ComplexConjugate

namespace Papers.arxiv_2507_15672

section ProblemAtAndExample2

/-- Problem `A^t`: trigonometric Hermite–Padé approximation conditions (`\label{eq3.2}`,
`\label{eq3.5}`). -/
def IsTrigHermitePadeApprox {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹]) : Prop :=
  Q ≠ 0 ∧ TrigDegLE Q (PowerSeries.multiIndexOrder mVec) ∧
    (∀ j : Fin k, TrigDegLE (P j) (PowerSeries.hermiteNumDeg n mVec j)) ∧
    ∀ j : Fin k, ∀ l : ℤ, |l| ≤ (n + PowerSeries.multiIndexOrder mVec : ℤ) →
      trigMulCoeff Q (c j) l - (P j).coeff l = 0

theorem isTrigHermitePadeApprox_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹]) :
    IsTrigHermitePadeApprox c n mVec P Q =
      (Q ≠ 0 ∧ TrigDegLE Q (PowerSeries.multiIndexOrder mVec) ∧
        (∀ j : Fin k, TrigDegLE (P j) (PowerSeries.hermiteNumDeg n mVec j)) ∧
        ∀ j : Fin k, ∀ l : ℤ, |l| ≤ (n + PowerSeries.multiIndexOrder mVec : ℤ) →
          trigMulCoeff Q (c j) l - (P j).coeff l = 0) := by rfl

@[simp] theorem isTrigHermitePadeApprox_iff {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹]) :
    IsTrigHermitePadeApprox c n mVec P Q ↔
      Q ≠ 0 ∧ TrigDegLE Q (PowerSeries.multiIndexOrder mVec) ∧
        (∀ j : Fin k, TrigDegLE (P j) (PowerSeries.hermiteNumDeg n mVec j)) ∧
        ∀ j : Fin k, ∀ l : ℤ, |l| ≤ (n + PowerSeries.multiIndexOrder mVec : ℤ) →
          trigMulCoeff Q (c j) l - (P j).coeff l = 0 := by rfl

/-- Scalar rescaling by `μ ≠ 0` preserves `IsTrigHermitePadeApprox`. -/
theorem IsTrigHermitePadeApprox.smul {k : ℕ} {c : Fin k → ℤ → ℂ} {n : ℕ} {mVec : Fin k → ℕ}
    {P : Fin k → ℂ[T;T⁻¹]} {Q : ℂ[T;T⁻¹]} (h : IsTrigHermitePadeApprox c n mVec P Q)
    {μ : ℂ} (hμ : μ ≠ 0) :
    IsTrigHermitePadeApprox c n mVec (fun j ↦ LaurentPolynomial.C μ * P j)
      (LaurentPolynomial.C μ * Q) := by
  rcases h with ⟨hQ0, hQdeg, hPdeg, hvan⟩
  refine ⟨fun h0 ↦ hQ0 ?_, trigDegLE_C_mul μ hQdeg,
    fun j ↦ trigDegLE_C_mul μ (hPdeg j), fun j l hl ↦ ?_⟩
  · ext p
    have hp := congrArg (fun r : ℂ[T;T⁻¹] ↦ r.coeff p) h0
    rw [LaurentPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left hμ
  · rw [trigMulCoeff_C_mul, LaurentPolynomial.coeff_C_mul, ← mul_sub, hvan j l hl, mul_zero]

/-- Uniqueness up to a nonzero scalar factor (`\label{de6}`) for Problem `A^t`. -/
def HasUniqueTrigHermitePade {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) : Prop :=
  ∃ (Q : ℂ[T;T⁻¹]) (P : Fin k → ℂ[T;T⁻¹]),
    IsTrigHermitePadeApprox c n mVec P Q ∧
      ∀ (Q' : ℂ[T;T⁻¹]) (P' : Fin k → ℂ[T;T⁻¹]),
        IsTrigHermitePadeApprox c n mVec P' Q' →
          ∃ μ : ℂ, μ ≠ 0 ∧ Q' = LaurentPolynomial.C μ * Q ∧
            ∀ j : Fin k, P' j = LaurentPolynomial.C μ * P j

theorem hasUniqueTrigHermitePade_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    HasUniqueTrigHermitePade c n mVec =
      (∃ (Q : ℂ[T;T⁻¹]) (P : Fin k → ℂ[T;T⁻¹]),
        IsTrigHermitePadeApprox c n mVec P Q ∧
          ∀ (Q' : ℂ[T;T⁻¹]) (P' : Fin k → ℂ[T;T⁻¹]),
            IsTrigHermitePadeApprox c n mVec P' Q' →
              ∃ μ : ℂ, μ ≠ 0 ∧ Q' = LaurentPolynomial.C μ * Q ∧
                ∀ j : Fin k, P' j = LaurentPolynomial.C μ * P j) := by rfl

@[simp] theorem hasUniqueTrigHermitePade_iff {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ)
    (mVec : Fin k → ℕ) :
    HasUniqueTrigHermitePade c n mVec ↔
      ∃ (Q : ℂ[T;T⁻¹]) (P : Fin k → ℂ[T;T⁻¹]),
        IsTrigHermitePadeApprox c n mVec P Q ∧
          ∀ (Q' : ℂ[T;T⁻¹]) (P' : Fin k → ℂ[T;T⁻¹]),
            IsTrigHermitePadeApprox c n mVec P' Q' →
              ∃ μ : ℂ, μ ≠ 0 ∧ Q' = LaurentPolynomial.C μ * Q ∧
                ∀ j : Fin k, P' j = LaurentPolynomial.C μ * P j := by rfl

/-- Trigonometric Hermite–Padé rational fraction `π^t_j(x) = P_j(e^{ix}) / Q(e^{ix})`
(`\label{de7}`). -/
noncomputable def trigHermitePadeRatio {k : ℕ} (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹])
    (j : Fin k) (x : ℝ) : ℂ := evalTrig (P j) x / evalTrig Q x

theorem trigHermitePadeRatio_def {k : ℕ} (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹])
    (j : Fin k) (x : ℝ) :
    trigHermitePadeRatio P Q j x = evalTrig (P j) x / evalTrig Q x := by rfl

/-- Invariance of `trigHermitePadeRatio` under nonzero scalar multiplication. -/
theorem trigHermitePadeRatio_smul {k : ℕ} (P : Fin k → ℂ[T;T⁻¹]) (Q : ℂ[T;T⁻¹])
    {μ : ℂ} (hμ : μ ≠ 0) (j : Fin k) (x : ℝ) :
    trigHermitePadeRatio (fun i ↦ LaurentPolynomial.C μ * P i) (LaurentPolynomial.C μ * Q) j x =
      trigHermitePadeRatio P Q j x := by
  simp [trigHermitePadeRatio, mul_div_mul_left _ _ hμ]

/-- Uniqueness of `trigHermitePadeRatio` when Problem `A^t` has a unique solution. -/
theorem trigHermitePadeRatio_unique {k : ℕ} {c : Fin k → ℤ → ℂ} {n : ℕ} {mVec : Fin k → ℕ}
    (huniq : HasUniqueTrigHermitePade c n mVec) {P₁ P₂ : Fin k → ℂ[T;T⁻¹]} {Q₁ Q₂ : ℂ[T;T⁻¹]}
    (h₁ : IsTrigHermitePadeApprox c n mVec P₁ Q₁)
    (h₂ : IsTrigHermitePadeApprox c n mVec P₂ Q₂) (j : Fin k) (x : ℝ) :
    trigHermitePadeRatio P₁ Q₁ j x = trigHermitePadeRatio P₂ Q₂ j x := by
  rcases huniq with ⟨Q₀, P₀, _, hAll⟩
  rcases hAll Q₁ P₁ h₁ with ⟨μ₁, hμ₁, rfl, hP₁⟩
  rcases hAll Q₂ P₂ h₂ with ⟨μ₂, hμ₂, rfl, hP₂⟩
  rw [show P₁ = fun i ↦ LaurentPolynomial.C μ₁ * P₀ i from funext hP₁,
    show P₂ = fun i ↦ LaurentPolynomial.C μ₂ * P₀ i from funext hP₂,
    trigHermitePadeRatio_smul P₀ Q₀ hμ₁, trigHermitePadeRatio_smul P₀ Q₀ hμ₂]

/-- Cosine series of Example 2 (`\label{ex2}`). -/
noncomputable def example2TrigSeries : TrigSeries where
  a0 := 0
  a l := if l = 1 then 2 else if l = 2 then 2 else if l = 3 then 4 else if l = 4 then 2
    else if 4 < l then 1 / (l.factorial : ℝ) else 0
  b _ := 0

theorem example2TrigSeries_def :
    example2TrigSeries =
      ⟨0, fun l ↦ if l = 1 then 2 else if l = 2 then 2 else if l = 3 then 4 else if l = 4 then 2
        else if 4 < l then 1 / (l.factorial : ℝ) else 0, fun _ ↦ 0⟩ := by rfl

/-- Single-series complex Fourier coefficient system for Example 2 (`k = 1`). -/
noncomputable def example2Coeff : Fin 1 → ℤ → ℂ := fun _ ↦ example2TrigSeries.fourierCoeff

theorem example2Coeff_def :
    example2Coeff = fun _ : Fin 1 ↦ example2TrigSeries.fourierCoeff := by rfl

/-- Absolute summability of the coefficients of `example2TrigSeries`. -/
theorem example2TrigSeries_abs_summable :
    Summable (fun l : ℕ ↦ |example2TrigSeries.a l| + |example2TrigSeries.b l|) := by
  have hexp : Summable (fun l : ℕ ↦ (1 : ℝ) ^ l / (l.factorial : ℝ)) :=
    Real.summable_pow_div_factorial 1
  have htail : Summable (fun l : ℕ ↦ |example2TrigSeries.a (l + 5)| +
      |example2TrigSeries.b (l + 5)|) := by
    refine (hexp.comp_injective (add_left_injective 5)).congr fun l ↦ ?_
    have hgt : 4 < l + 5 := by omega
    have hne : l + 5 ≠ 1 ∧ l + 5 ≠ 2 ∧ l + 5 ≠ 3 ∧ l + 5 ≠ 4 := by omega
    simp only [example2TrigSeries, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hgt, ite_false, ite_true,
      abs_zero, add_zero, one_pow, Function.comp_apply]
    rw [abs_of_nonneg (by positivity)]
  rwa [← summable_nat_add_iff 5]

/-- Pointwise convergence of `example2TrigSeries` on `ℝ`. -/
theorem example2TrigSeries_converges :
    ∃ fn : ℝ → ℝ, example2TrigSeries.ConvergesTo fn := by
  refine ⟨fun x ↦ ∑' l : ℕ, example2TrigSeries.term x l, ?_⟩
  rw [TrigSeries.convergesTo_iff]
  intro x
  refine Summable.hasSum ?_
  let g : ℕ → ℝ := fun l ↦
    if l = 0 then |example2TrigSeries.a0| / 2
    else |example2TrigSeries.a l| + |example2TrigSeries.b l|
  have hg : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr example2TrigSeries_abs_summable).congr fun l ↦ by simp [g]
  refine Summable.of_norm_bounded hg fun l ↦ ?_
  rw [TrigSeries.term_def]
  split_ifs with hl0
  · simp [g, hl0, Real.norm_eq_abs]
  · simp only [g, hl0, ite_false, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((l : ℝ) * x))
        (abs_nonneg (example2TrigSeries.a l)),
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((l : ℝ) * x))
        (abs_nonneg (example2TrigSeries.b l))]

/-- Denominator family `Q^t_1(x; a, b)` of Example 2. -/
noncomputable def example2Q (a b : ℂ) : ℂ[T;T⁻¹] :=
  LaurentPolynomial.C a * LaurentPolynomial.T (-1) +
    LaurentPolynomial.C (-(a + b) / 2) + LaurentPolynomial.C b * LaurentPolynomial.T 1

theorem example2Q_def (a b : ℂ) :
    example2Q a b = LaurentPolynomial.C a * LaurentPolynomial.T (-1) +
      LaurentPolynomial.C (-(a + b) / 2) + LaurentPolynomial.C b * LaurentPolynomial.T 1 := by rfl

/-- Numerator family `P^t_1(x; a, b)` of Example 2. -/
noncomputable def example2P (a b : ℂ) : Fin 1 → ℂ[T;T⁻¹] :=
  fun _ ↦ LaurentPolynomial.C ((a + 3 * b) / 2) * LaurentPolynomial.T (-2) +
    LaurentPolynomial.C ((b - a) / 2) * LaurentPolynomial.T (-1) + LaurentPolynomial.C (a + b) +
    LaurentPolynomial.C ((a - b) / 2) * LaurentPolynomial.T 1 +
    LaurentPolynomial.C ((3 * a + b) / 2) * LaurentPolynomial.T 2

theorem example2P_def (a b : ℂ) :
    example2P a b = fun _ ↦ LaurentPolynomial.C ((a + 3 * b) / 2) * LaurentPolynomial.T (-2) +
      LaurentPolynomial.C ((b - a) / 2) * LaurentPolynomial.T (-1) + LaurentPolynomial.C (a + b) +
      LaurentPolynomial.C ((a - b) / 2) * LaurentPolynomial.T 1 +
      LaurentPolynomial.C ((3 * a + b) / 2) * LaurentPolynomial.T 2 := by rfl

private lemma example2Coeff_pos {l : ℕ} (hl : 0 < l) :
    example2Coeff 0 (l : ℤ) = (example2TrigSeries.a l : ℂ) / 2 := by
  simp [example2Coeff, TrigSeries.fourierCoeff_ofNat_pos _ hl, example2TrigSeries]

private lemma example2Coeff_neg {l : ℕ} (hl : 0 < l) :
    example2Coeff 0 (-(l : ℤ)) = (example2TrigSeries.a l : ℂ) / 2 := by
  simp [example2Coeff, TrigSeries.fourierCoeff_neg_ofNat_pos _ hl, example2TrigSeries]

private lemma example2Coeff_vals :
    example2Coeff 0 0 = 0 ∧ example2Coeff 0 1 = 1 ∧ example2Coeff 0 (-1) = 1 ∧
      example2Coeff 0 2 = 1 ∧ example2Coeff 0 (-2) = 1 ∧ example2Coeff 0 3 = 2 ∧
      example2Coeff 0 (-3) = 2 ∧ example2Coeff 0 4 = 1 ∧ example2Coeff 0 (-4) = 1 := by
  refine ⟨by simp [example2Coeff, example2TrigSeries], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [example2TrigSeries] using example2Coeff_pos (l := 1) (by decide)
  · simpa [example2TrigSeries] using example2Coeff_neg (l := 1) (by decide)
  · simpa [example2TrigSeries] using example2Coeff_pos (l := 2) (by decide)
  · simpa [example2TrigSeries] using example2Coeff_neg (l := 2) (by decide)
  · have h := example2Coeff_pos (l := 3) (by decide)
    simp only [example2TrigSeries, Nat.cast_ofNat] at h; rw [h]; norm_num
  · have h := example2Coeff_neg (l := 3) (by decide)
    simp only [example2TrigSeries, Nat.cast_ofNat] at h; rw [h]; norm_num
  · simpa [example2TrigSeries] using example2Coeff_pos (l := 4) (by decide)
  · simpa [example2TrigSeries] using example2Coeff_neg (l := 4) (by decide)

private lemma trigDegLE_example2Q (a b : ℂ) : TrigDegLE (example2Q a b) 1 :=
  trigDegLE_add (trigDegLE_add (trigDegLE_C_mul a (trigDegLE_T (-1) (by decide)))
    (trigDegLE_C _ 1)) (trigDegLE_C_mul b (trigDegLE_T 1 (by decide)))

private lemma trigDegLE_example2P (a b : ℂ) : TrigDegLE (example2P a b 0) 2 :=
  trigDegLE_add (trigDegLE_add (trigDegLE_add (trigDegLE_add
    (trigDegLE_C_mul _ (trigDegLE_T (-2) (by decide)))
    (trigDegLE_C_mul _ (trigDegLE_T (-1) (by decide))))
    (trigDegLE_C _ 2)) (trigDegLE_C_mul _ (trigDegLE_T 1 (by decide))))
    (trigDegLE_C_mul _ (trigDegLE_T 2 (by decide)))

private lemma example2Q_coeffs (a b : ℂ) :
    (example2Q a b).coeff (-1) = a ∧ (example2Q a b).coeff 0 = -(a + b) / 2 ∧
      (example2Q a b).coeff 1 = b := by
  simp [example2Q, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]

private lemma example2P_coeffs (a b : ℂ) :
    (example2P a b 0).coeff (-2) = (a + 3 * b) / 2 ∧
      (example2P a b 0).coeff (-1) = (b - a) / 2 ∧ (example2P a b 0).coeff 0 = a + b ∧
      (example2P a b 0).coeff 1 = (a - b) / 2 ∧ (example2P a b 0).coeff 2 = (3 * a + b) / 2 := by
  simp [example2P, LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]

private lemma example2_trigMulCoeff {Q : ℂ[T;T⁻¹]} (hQ : TrigDegLE Q 1) (l : ℤ) :
    trigMulCoeff Q (example2Coeff 0) l =
      Q.coeff (-1) * example2Coeff 0 (l + 1) + Q.coeff 0 * example2Coeff 0 l +
        Q.coeff 1 * example2Coeff 0 (l - 1) := by
  rw [trigMulCoeff_eq_sum_Icc hQ]
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hIcc]; simp [Finset.sum_insert, sub_neg_eq_add, add_assoc]

/-- Every nonzero `(a, b) ∈ ℂ × ℂ` gives a solution `(example2P a b, example2Q a b)` to
Problem `A^t` in Example 2. -/
theorem isTrigHermitePadeApprox_example2 (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsTrigHermitePadeApprox example2Coeff 2 ![1] (example2P a b) (example2Q a b) := by
  have hm : PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by
    simp [PowerSeries.multiIndexOrder_def]
  have hn0 : PowerSeries.hermiteNumDeg 2 (![1] : Fin 1 → ℕ) 0 = 2 := by
    simp [PowerSeries.hermiteNumDeg_def, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0; rcases example2Q_coeffs a b with ⟨hc1, _, hc3⟩
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc1 hc3
    exact hab.elim (fun ha ↦ ha hc1.symm) (fun hb ↦ hb hc3.symm)
  · rw [hm]; exact trigDegLE_example2Q a b
  · intro j; rw [Fin.eq_zero j, hn0]; exact trigDegLE_example2P a b
  · intro j l hl
    rw [hm] at hl
    rw [Fin.eq_zero j, example2_trigMulCoeff (trigDegLE_example2Q a b) l]
    rcases example2Q_coeffs a b with ⟨hq1, hq2, hq3⟩
    rcases example2P_coeffs a b with ⟨hp1, hp2, hp3, hp4, hp5⟩
    rcases example2Coeff_vals with ⟨c0, c1, cm1, c2, cm2, c3, cm3, c4, cm4⟩
    have hPdeg := (trigDegLE_iff _ _).mp (trigDegLE_example2P a b)
    have hl' := abs_le.mp hl
    have hcase : l = -3 ∨ l = -2 ∨ l = -1 ∨ l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hPdeg (-3) (by decide), hq1, hq2, hq3]; norm_num only [cm2, cm3, cm4]; ring
    · rw [hp1, hq1, hq2, hq3]; norm_num only [cm1, cm2, cm3]; ring
    · rw [hp2, hq1, hq2, hq3]; norm_num only [c0, cm1, cm2]; ring
    · rw [hp3, hq1, hq2, hq3]; norm_num only [c1, c0, cm1]; ring
    · rw [hp4, hq1, hq2, hq3]; norm_num only [c2, c1, c0]; ring
    · rw [hp5, hq1, hq2, hq3]; norm_num only [c3, c2, c1]; ring
    · rw [hPdeg 3 (by decide), hq1, hq2, hq3]; norm_num only [c4, c3, c2]; ring

/-- Complete characterization of all complex solutions to Problem `A^t` in Example 2. -/
theorem example2_solution_iff {P : Fin 1 → ℂ[T;T⁻¹]} {Q : ℂ[T;T⁻¹]} :
    IsTrigHermitePadeApprox example2Coeff 2 ![1] P Q ↔
      ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ Q = example2Q a b ∧ P = example2P a b := by
  constructor
  · intro h
    have hm : PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ) = 1 := by
      simp [PowerSeries.multiIndexOrder_def]
    have hn0 : PowerSeries.hermiteNumDeg 2 (![1] : Fin 1 → ℕ) 0 = 2 := by
      simp [PowerSeries.hermiteNumDeg_def, hm]
    rcases h with ⟨hQ0, hQdeg, hPdeg, hvan⟩
    rw [hm] at hQdeg
    have hP0deg : TrigDegLE (P 0) 2 := by simpa [hn0] using hPdeg 0
    have h3 : trigMulCoeff Q (example2Coeff 0) 3 = 0 := by
      have hv := hvan 0 3 (by rw [hm]; norm_num)
      rw [(trigDegLE_iff _ _).mp hP0deg 3 (by decide), sub_zero] at hv
      exact hv
    rw [example2_trigMulCoeff hQdeg 3] at h3
    rcases example2Coeff_vals with ⟨c0, c1, cm1, c2, cm2, c3, cm3, c4, cm4⟩
    norm_num only [c4, c3, c2] at h3
    set a := Q.coeff (-1); set b := Q.coeff 1
    have hq0 : Q.coeff 0 = -(a + b) / 2 := by linear_combination (1 / 2 : ℂ) * h3
    have hQeq : Q = example2Q a b := by
      refine eq_of_trigDegLE_of_coeff_eq hQdeg (trigDegLE_example2Q a b) fun p hp ↦ ?_
      rcases example2Q_coeffs a b with ⟨e1, e2, e3⟩
      have hp' := abs_le.mp hp
      rcases (by omega : p = -1 ∨ p = 0 ∨ p = 1) with rfl | rfl | rfl <;>
        first | exact e1.symm | exact e3.symm | rw [hq0, e2]
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hnot; rw [not_or, not_ne_iff, not_ne_iff] at hnot
      exact hQ0 (by rw [hQeq, hnot.1, hnot.2]; simp [example2Q])
    have hPeq : P = example2P a b := by
      funext j; rw [Fin.eq_zero j]
      refine eq_of_trigDegLE_of_coeff_eq hP0deg (trigDegLE_example2P a b) fun p hp ↦ ?_
      have hp' : |p| ≤ (2 + PowerSeries.multiIndexOrder (![1] : Fin 1 → ℕ) : ℤ) := by
        rw [hm]; have := abs_le.mp hp; rw [abs_le]; omega
      have h1 := sub_eq_zero.mp (hvan 0 p hp')
      have h2 := sub_eq_zero.mp ((isTrigHermitePadeApprox_example2 a b hab).2.2.2 0 p hp')
      rw [← h1, ← h2, hQeq]
    exact ⟨a, b, hab, hQeq, hPeq⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩; exact isTrigHermitePadeApprox_example2 a b hab

/-- `(a, b) = (1, i)` solves Problem `A^t` for Example 2 and is not proportional to any real
`(a, b)` solution (noting the `a, b ∈ ℝ` slip in `\label{ex2}`). -/
theorem example2_complex_nonproportional_to_real :
    IsTrigHermitePadeApprox example2Coeff 2 ![1] (example2P 1 Complex.I)
        (example2Q 1 Complex.I) ∧
      ¬ ∃ (μ : ℂ) (a b : ℝ),
          example2Q 1 Complex.I = LaurentPolynomial.C μ * example2Q (a : ℂ) (b : ℂ) := by
  refine ⟨isTrigHermitePadeApprox_example2 1 Complex.I (Or.inl one_ne_zero), ?_⟩
  rintro ⟨μ, a, b, hEq⟩
  have h1 := congrArg (fun r : ℂ[T;T⁻¹] ↦ r.coeff (-1)) hEq
  have h2 := congrArg (fun r : ℂ[T;T⁻¹] ↦ r.coeff 1) hEq
  rcases example2Q_coeffs 1 Complex.I with ⟨hm1, _, hp1⟩
  rcases example2Q_coeffs (a : ℂ) (b : ℂ) with ⟨ram1, _, rap1⟩
  rw [hm1, LaurentPolynomial.coeff_C_mul, ram1] at h1
  rw [hp1, LaurentPolynomial.coeff_C_mul, rap1] at h2
  have hcross : Complex.I * (a : ℂ) = (b : ℂ) := by
    calc Complex.I * (a : ℂ) = (μ * (b : ℂ)) * (a : ℂ) := by rw [← h2]
      _ = (μ * (a : ℂ)) * (b : ℂ) := by ring
      _ = (b : ℂ) := by rw [← h1, one_mul]
  have ha0 : a = 0 := by simpa using congrArg Complex.im hcross
  rw [ha0, Complex.ofReal_zero, mul_zero] at h1
  exact one_ne_zero h1

private lemma exp_int_pi_div_two (p : ℤ) :
    Complex.exp ((p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I ^ p := by
  rw [show (p : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      (p : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring, Complex.exp_int_mul]
  have hbase : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
  rw [hbase]

/-- Non-uniqueness witness at `x = π/2` from Section 2.1:
`π^{t,1}_{2,1}(π/2) = 2 ≠ (-2 - 6i)/5 = π^{t,2}_{2,1}(π/2)`. -/
theorem example2_pi1_pi2_ne :
    trigHermitePadeRatio (example2P 1 1) (example2Q 1 1) 0 (Real.pi / 2) = 2 ∧
      trigHermitePadeRatio (example2P 2 0) (example2Q 2 0) 0 (Real.pi / 2) =
        (-2 - 6 * Complex.I) / 5 ∧
      trigHermitePadeRatio (example2P 1 1) (example2Q 1 1) 0 (Real.pi / 2) ≠
        trigHermitePadeRatio (example2P 2 0) (example2Q 2 0) 0 (Real.pi / 2) := by
  have hIm2 : (Complex.I : ℂ) ^ (-2 : ℤ) = -1 := by norm_num
  have hIm1 : (Complex.I : ℂ) ^ (-1 : ℤ) = -Complex.I := by norm_num
  have hQ1 : evalTrig (example2Q 1 1) (Real.pi / 2) = -1 := by
    simp only [example2Q, evalTrig_add, evalTrig_mul, evalTrig_C, evalTrig_T,
      exp_int_pi_div_two, hIm1, zpow_one]; ring
  have hP1 : evalTrig (example2P 1 1 0) (Real.pi / 2) = -2 := by
    simp only [example2P, evalTrig_add, evalTrig_mul, evalTrig_C, evalTrig_T,
      exp_int_pi_div_two, hIm2, hIm1, zpow_one]; norm_num [Complex.I_sq]
  have hQ2 : evalTrig (example2Q 2 0) (Real.pi / 2) = -1 - 2 * Complex.I := by
    simp only [example2Q, evalTrig_add, evalTrig_mul, evalTrig_C, evalTrig_T,
      exp_int_pi_div_two, hIm1, zpow_one]; ring
  have hP2 : evalTrig (example2P 2 0 0) (Real.pi / 2) = -2 + 2 * Complex.I := by
    simp only [example2P, evalTrig_add, evalTrig_mul, evalTrig_C, evalTrig_T,
      exp_int_pi_div_two, hIm2, hIm1, zpow_one]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq]; ring
  have hr1 : trigHermitePadeRatio (example2P 1 1) (example2Q 1 1) 0 (Real.pi / 2) = 2 := by
    rw [trigHermitePadeRatio, hP1, hQ1]; norm_num
  have hr2 : trigHermitePadeRatio (example2P 2 0) (example2Q 2 0) 0 (Real.pi / 2) =
      (-2 - 6 * Complex.I) / 5 := by
    rw [trigHermitePadeRatio, hP2, hQ2]
    have hden : (-1 - 2 * Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; norm_num at this
    rw [div_eq_div_iff hden (by norm_num)]; linear_combination -12 * Complex.I_sq
  refine ⟨hr1, hr2, ?_⟩
  rw [hr1, hr2]; intro hEq; have := congrArg Complex.re hEq; norm_num at this

/-- Non-uniqueness of Problem `A^t` for Example 2 (`\label{ex2}`). -/
theorem not_hasUniqueTrigHermitePade_example2 :
    ¬ HasUniqueTrigHermitePade example2Coeff 2 ![1] := fun huniq ↦
  example2_pi1_pi2_ne.2.2 <| trigHermitePadeRatio_unique huniq
    (isTrigHermitePadeApprox_example2 1 1 (Or.inl one_ne_zero))
    (isTrigHermitePadeApprox_example2 2 0 (Or.inl two_ne_zero)) 0 (Real.pi / 2)

end ProblemAtAndExample2

section DeterminantalApparatus

/-- Signed block row index `Bool × HermiteRowIndex mVec` (`true` for `F_+`, `false` for `F_-`). -/
abbrev TrigRowIndex {k : ℕ} (mVec : Fin k → ℕ) := Bool × PowerSeries.HermiteRowIndex mVec

private def hermiteRowOrderEquiv :
    (k : ℕ) → (mVec : Fin k → ℕ) →
      PowerSeries.HermiteRowIndex mVec ≃ Fin (PowerSeries.multiIndexOrder mVec)
  | 0, mVec =>
    { toFun := fun x ↦ Fin.elim0 x.1
      invFun := fun y ↦ Fin.elim0 (Fin.cast (by simp [PowerSeries.multiIndexOrder_def]) y)
      left_inv := fun x ↦ Fin.elim0 x.1
      right_inv := fun y ↦ Fin.elim0 (Fin.cast (by simp [PowerSeries.multiIndexOrder_def]) y) }
  | k + 1, mVec =>
    let mTail : Fin k → ℕ := fun j ↦ mVec j.succ
    have hsum : mVec 0 + PowerSeries.multiIndexOrder mTail = PowerSeries.multiIndexOrder mVec := by
      rw [PowerSeries.multiIndexOrder_def, PowerSeries.multiIndexOrder_def, Fin.sum_univ_succ]
    let eDom : PowerSeries.HermiteRowIndex mVec ≃
        Fin (mVec 0) ⊕ PowerSeries.HermiteRowIndex mTail :=
      { toFun := fun ⟨j, r⟩ ↦ Fin.cases (motive := fun j ↦ Fin (mVec j) →
            Fin (mVec 0) ⊕ PowerSeries.HermiteRowIndex mTail)
          Sum.inl (fun j' r' ↦ Sum.inr ⟨j', r'⟩) j r
        invFun := Sum.elim (fun r ↦ ⟨0, r⟩) (fun ⟨j', r'⟩ ↦ ⟨j'.succ, r'⟩)
        left_inv := by rintro ⟨j, r⟩; cases j using Fin.cases with | zero => rfl | succ j' => rfl
        right_inv := by rintro (r | ⟨j', r'⟩) <;> rfl }
    eDom.trans ((Equiv.sumCongr (Equiv.refl _) (hermiteRowOrderEquiv k mTail)).trans
      (finSumFinEquiv.trans (finCongr hsum)))

/-- Explicit row ordering `Fin (2 * m) ≃ TrigRowIndex mVec` matching `D(n, mVec; x)`. -/
def trigRowEquiv {k : ℕ} (mVec : Fin k → ℕ) :
    Fin (2 * PowerSeries.multiIndexOrder mVec) ≃ TrigRowIndex mVec :=
  let m := PowerSeries.multiIndexOrder mVec
  let e := hermiteRowOrderEquiv k mVec
  { toFun := fun i ↦
      if hi : i.1 < m then (true, e.symm ⟨m - 1 - i.1, by omega⟩)
      else (false, e.symm ⟨i.1 - m, by have := i.2; omega⟩)
    invFun := fun r ↦
      if r.1 then ⟨m - 1 - (e r.2).1, by have := (e r.2).2; omega⟩
      else ⟨m + (e r.2).1, by have := (e r.2).2; omega⟩
    left_inv := fun i ↦ by
      have hi2 : i.1 < 2 * m := i.2
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceDIte, ↓reduceIte, e.apply_symm_apply]; ext; dsimp; omega
      · simp only [hi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, e.apply_symm_apply]
        ext; dsimp; omega
    right_inv := fun r ↦ by
      rcases r with ⟨b, hr⟩; have hlt2 := (e hr).2
      cases b
      · have hnot : ¬ (m + (e hr).1 < m) := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]
        congr 1; exact e.symm_apply_eq.mpr (Fin.ext (by dsimp; omega))
      · have hlt : m - 1 - (e hr).1 < m := by omega
        simp only [↓reduceIte, hlt, ↓reduceDIte]
        congr 1; exact e.symm_apply_eq.mpr (Fin.ext (by dsimp; omega)) }

/-- Sign component of `trigRowEquiv` on upper rows `i < m`. -/
theorem trigRowEquiv_fst_lt {k : ℕ} (mVec : Fin k → ℕ)
    {i : Fin (2 * PowerSeries.multiIndexOrder mVec)}
    (hi : i.1 < PowerSeries.multiIndexOrder mVec) : (trigRowEquiv mVec i).1 = true := by
  simp [trigRowEquiv, hi]

/-- Sign component of `trigRowEquiv` on lower rows `m ≤ i`. -/
theorem trigRowEquiv_fst_ge {k : ℕ} (mVec : Fin k → ℕ)
    {i : Fin (2 * PowerSeries.multiIndexOrder mVec)}
    (hi : PowerSeries.multiIndexOrder mVec ≤ i.1) : (trigRowEquiv mVec i).1 = false := by
  have hnot : ¬ i.1 < PowerSeries.multiIndexOrder mVec := not_lt.mpr hi
  simp [trigRowEquiv, hnot]

/-- Reversing the row index flips the sign block in `trigRowEquiv`. -/
theorem trigRowEquiv_rev {k : ℕ} (mVec : Fin k → ℕ)
    (i : Fin (2 * PowerSeries.multiIndexOrder mVec)) :
    trigRowEquiv mVec (Fin.rev i) = Prod.map Bool.not id (trigRowEquiv mVec i) := by
  have hi2 : i.1 < 2 * PowerSeries.multiIndexOrder mVec := i.2
  have hrev_val : (Fin.rev i).1 = 2 * PowerSeries.multiIndexOrder mVec - 1 - i.1 := by
    simp [Fin.val_rev]; omega
  dsimp only [trigRowEquiv, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · exfalso; omega
  · simp only [Prod.map_apply, id_eq]; congr 2; ext; dsimp; omega
  · simp only [Prod.map_apply, id_eq]; congr 2; ext; dsimp; omega
  · exfalso; omega

/-- Signed Fourier frequency `l` for row `r : TrigRowIndex mVec`. -/
def trigRowShift {k : ℕ} (n : ℕ) (mVec : Fin k → ℕ) (r : TrigRowIndex mVec) : ℤ :=
  if r.1 then (PowerSeries.hermiteNumDeg n mVec r.2.1 : ℤ) + 1 + (r.2.2.1 : ℤ)
  else -((PowerSeries.hermiteNumDeg n mVec r.2.1 : ℤ) + 1 + (r.2.2.1 : ℤ))

theorem trigRowShift_def {k : ℕ} (n : ℕ) (mVec : Fin k → ℕ) (r : TrigRowIndex mVec) :
    trigRowShift n mVec r =
      if r.1 then (PowerSeries.hermiteNumDeg n mVec r.2.1 : ℤ) + 1 + (r.2.2.1 : ℤ)
      else -((PowerSeries.hermiteNumDeg n mVec r.2.1 : ℤ) + 1 + (r.2.2.1 : ℤ)) := by rfl

@[simp] theorem trigRowShift_not {k : ℕ} (n : ℕ) (mVec : Fin k → ℕ) (b : Bool)
    (hr : PowerSeries.HermiteRowIndex mVec) :
    trigRowShift n mVec (!b, hr) = -trigRowShift n mVec (b, hr) := by
  cases b <;> simp [trigRowShift]

/-- Frequency range satisfied by `trigRowShift n mVec r`: `n_j < |l| ≤ n + m`. -/
theorem trigRowShift_bounds {k : ℕ} (n : ℕ) (mVec : Fin k → ℕ) (r : TrigRowIndex mVec) :
    (PowerSeries.hermiteNumDeg n mVec r.2.1 : ℤ) < |trigRowShift n mVec r| ∧
      |trigRowShift n mVec r| ≤ (n + PowerSeries.multiIndexOrder mVec : ℤ) := by
  have hnj : PowerSeries.hermiteNumDeg n mVec r.2.1 + mVec r.2.1 =
      n + PowerSeries.multiIndexOrder mVec := by
    rw [PowerSeries.hermiteNumDeg_def]
    have hm : mVec r.2.1 ≤ PowerSeries.multiIndexOrder mVec :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hr2 := r.2.2.2
  cases hb : r.1
  · simp only [trigRowShift, hb, Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_neg (by omega)]; omega
  · simp only [trigRowShift, hb, ↓reduceIte]
    rw [abs_of_pos (by omega)]; omega

/-- Surjectivity of `trigRowShift` onto frequencies `n_j < |l| ≤ n + m` in block `j`. -/
theorem exists_trigRowIndex_of_shift {k : ℕ} (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k)
    {l : ℤ} (hlt : (PowerSeries.hermiteNumDeg n mVec j : ℤ) < |l|)
    (hle : |l| ≤ (n + PowerSeries.multiIndexOrder mVec : ℤ)) :
    ∃ r : TrigRowIndex mVec, r.2.1 = j ∧ trigRowShift n mVec r = l := by
  have hnj : PowerSeries.hermiteNumDeg n mVec j + mVec j =
      n + PowerSeries.multiIndexOrder mVec := by
    rw [PowerSeries.hermiteNumDeg_def]
    have hm : mVec j ≤ PowerSeries.multiIndexOrder mVec :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  by_cases hl : 0 < l
  · rw [abs_of_pos hl] at hlt hle
    have hr_lt : (l.toNat - PowerSeries.hermiteNumDeg n mVec j - 1) < mVec j := by omega
    refine ⟨(true, ⟨j, ⟨_, hr_lt⟩⟩), rfl, ?_⟩; simp [trigRowShift]; omega
  · rw [abs_of_nonpos (not_lt.mp hl)] at hlt hle
    have hr_lt : (l.natAbs - PowerSeries.hermiteNumDeg n mVec j - 1) < mVec j := by omega
    refine ⟨(false, ⟨j, ⟨_, hr_lt⟩⟩), rfl, ?_⟩; simp [trigRowShift]; omega

/-- Column exponent `col - m ∈ {-m, ..., m}` for `col : Fin (2 * m + 1)`. -/
def trigColExp (m : ℕ) (col : Fin (2 * m + 1)) : ℤ := (col.1 : ℤ) - (m : ℤ)

theorem trigColExp_def (m : ℕ) (col : Fin (2 * m + 1)) :
    trigColExp m col = (col.1 : ℤ) - (m : ℤ) := by rfl

@[simp] theorem trigColExp_rev (m : ℕ) (col : Fin (2 * m + 1)) :
    trigColExp m (Fin.rev col) = -trigColExp m col := by
  simp [trigColExp, Fin.val_rev]; omega

/-- Magnitude bound `|trigColExp m col| ≤ m`. -/
theorem trigColExp_abs_le (m : ℕ) (col : Fin (2 * m + 1)) : |trigColExp m col| ≤ (m : ℤ) := by
  have hc := col.2; rw [trigColExp, abs_le]; omega

/-- The `2m × (2m + 1)` matrix `H^t_{n,\vec{m}}` of linear constraints for Problem `A^t`. -/
def trigHMatrix {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    Matrix (Fin (2 * PowerSeries.multiIndexOrder mVec))
      (Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) ℂ :=
  fun i col ↦ let r := trigRowEquiv mVec i
    c r.2.1 (trigRowShift n mVec r - trigColExp (PowerSeries.multiIndexOrder mVec) col)

theorem trigHMatrix_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    trigHMatrix c n mVec = fun i col ↦ let r := trigRowEquiv mVec i
      c r.2.1 (trigRowShift n mVec r - trigColExp (PowerSeries.multiIndexOrder mVec) col) := by rfl

@[simp] theorem trigHMatrix_apply {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (i : Fin (2 * PowerSeries.multiIndexOrder mVec))
    (col : Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) :
    trigHMatrix c n mVec i col = c (trigRowEquiv mVec i).2.1
      (trigRowShift n mVec (trigRowEquiv mVec i) -
        trigColExp (PowerSeries.multiIndexOrder mVec) col) := by rfl

/-- Hermitian reversal symmetry of `trigHMatrix` under `Fin.rev`. -/
theorem trigHMatrix_rev_rev {k : ℕ} {c : Fin k → ℤ → ℂ}
    (hc : ∀ j : Fin k, IsHermitianCoeff (c j)) (n : ℕ) (mVec : Fin k → ℕ)
    (i : Fin (2 * PowerSeries.multiIndexOrder mVec))
    (col : Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) :
    trigHMatrix c n mVec (Fin.rev i) (Fin.rev col) =
      starRingEnd ℂ (trigHMatrix c n mVec i col) := by
  simp only [trigHMatrix_apply, trigRowEquiv_rev, trigColExp_rev]
  rcases trigRowEquiv mVec i with ⟨b, hr⟩
  simp only [Prod.map_apply, id_eq, trigRowShift_not]
  rw [show -trigRowShift n mVec (b, hr) - -trigColExp (PowerSeries.multiIndexOrder mVec) col =
    -(trigRowShift n mVec (b, hr) - trigColExp (PowerSeries.multiIndexOrder mVec) col) by ring]
  exact (isHermitianCoeff_iff _).mp (hc hr.1) _

/-- Middle index `m : Fin (2 * m + 1)`. -/
def trigMiddleIdx (m : ℕ) : Fin (2 * m + 1) := ⟨m, by omega⟩

theorem trigMiddleIdx_def (m : ℕ) : trigMiddleIdx m = ⟨m, by omega⟩ := by rfl

@[simp] theorem trigColExp_trigMiddleIdx (m : ℕ) : trigColExp m (trigMiddleIdx m) = 0 := by
  simp [trigColExp, trigMiddleIdx]

@[simp] theorem trigMiddleIdx_rev (m : ℕ) : Fin.rev (trigMiddleIdx m) = trigMiddleIdx m := by
  ext; simp [trigMiddleIdx, Fin.val_rev]; omega

/-- Commutation of `Fin.rev` with `(trigMiddleIdx m).succAbove`. -/
theorem succAbove_trigMiddleIdx_rev (m : ℕ) (i : Fin (2 * m)) :
    Fin.rev ((trigMiddleIdx m).succAbove i) = (trigMiddleIdx m).succAbove (Fin.rev i) := by
  ext
  by_cases hi : i.1 < m
  · have h1 : i.castSucc < trigMiddleIdx m := Fin.lt_def.mpr hi
    have h2 : ¬ (Fin.rev i).castSucc < trigMiddleIdx m := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_rev, trigMiddleIdx]; omega
    simp only [Fin.succAbove_of_castSucc_lt _ _ h1,
      Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h2),
      Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
  · have h1 : trigMiddleIdx m ≤ i.castSucc := by
      simp only [Fin.le_def, trigMiddleIdx, Fin.val_castSucc]; omega
    have h2 : (Fin.rev i).castSucc < trigMiddleIdx m := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_rev, trigMiddleIdx]; omega
    simp only [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega

/-- Square `(2m + 1) × (2m + 1)` bordered matrix obtained from `trigHMatrix` by inserting `row` at
the middle row `trigMiddleIdx m`. -/
def trigDBordered {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ} (c : Fin k → ℤ → ℂ)
    (n : ℕ) (mVec : Fin k → ℕ) (row : Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → A) :
    Matrix (Fin (2 * PowerSeries.multiIndexOrder mVec + 1))
      (Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) A :=
  Fin.insertNth (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)) row
    (fun i₀ col ↦ φ (trigHMatrix c n mVec i₀ col))

theorem trigDBordered_def {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ} (c : Fin k → ℤ → ℂ)
    (n : ℕ) (mVec : Fin k → ℕ) (row : Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → A) :
    trigDBordered φ c n mVec row =
      Fin.insertNth (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)) row
        (fun i₀ col ↦ φ (trigHMatrix c n mVec i₀ col)) := by rfl

@[simp] theorem trigDBordered_middle {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ}
    (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → A)
    (col : Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) :
    trigDBordered φ c n mVec row (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)) col =
      row col := by simp [trigDBordered]

@[simp] theorem trigDBordered_succAbove {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ}
    (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → A)
    (i₀ : Fin (2 * PowerSeries.multiIndexOrder mVec))
    (col : Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) :
    trigDBordered φ c n mVec row
        ((trigMiddleIdx (PowerSeries.multiIndexOrder mVec)).succAbove i₀) col =
      φ (trigHMatrix c n mVec i₀ col) := by simp [trigDBordered]

/-- Column cofactor of the middle row `trigMiddleIdx m` in `trigDBordered`. -/
noncomputable def trigCofactor {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (col : Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) : ℂ :=
  (-1 : ℂ) ^ (PowerSeries.multiIndexOrder mVec + col.1) *
    Matrix.det (fun (i₀ : Fin (2 * PowerSeries.multiIndexOrder mVec))
      (c₀ : Fin (2 * PowerSeries.multiIndexOrder mVec)) ↦
      trigHMatrix c n mVec i₀ (col.succAbove c₀))

theorem trigCofactor_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (col : Fin (2 * PowerSeries.multiIndexOrder mVec + 1)) :
    trigCofactor c n mVec col =
      (-1 : ℂ) ^ (PowerSeries.multiIndexOrder mVec + col.1) *
        Matrix.det (fun (i₀ : Fin (2 * PowerSeries.multiIndexOrder mVec))
          (c₀ : Fin (2 * PowerSeries.multiIndexOrder mVec)) ↦
          trigHMatrix c n mVec i₀ (col.succAbove c₀)) := by rfl

/-- Laplace expansion along the middle row `trigMiddleIdx m` of `trigDBordered`. -/
theorem det_trigDBordered {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ} (c : Fin k → ℤ → ℂ)
    (n : ℕ) (mVec : Fin k → ℕ) (row : Fin (2 * PowerSeries.multiIndexOrder mVec + 1) → A) :
    (trigDBordered φ c n mVec row).det =
      ∑ col : Fin (2 * PowerSeries.multiIndexOrder mVec + 1),
        φ (trigCofactor c n mVec col) * row col := by
  rw [Matrix.det_succ_row (trigDBordered φ c n mVec row)
    (trigMiddleIdx (PowerSeries.multiIndexOrder mVec))]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  let M : Matrix (Fin (2 * PowerSeries.multiIndexOrder mVec))
      (Fin (2 * PowerSeries.multiIndexOrder mVec)) ℂ :=
    fun i₀ c₀ ↦ trigHMatrix c n mVec i₀ (col.succAbove c₀)
  have hsub : (trigDBordered φ c n mVec row).submatrix
      (trigMiddleIdx (PowerSeries.multiIndexOrder mVec)).succAbove col.succAbove =
      RingHom.mapMatrix φ M := by ext i₀ c₀; simp [M]; rfl
  rw [trigDBordered_middle, hsub, ← RingHom.map_det, trigCofactor]
  simp only [trigMiddleIdx, map_mul, map_pow, map_neg, map_one]; ring

/-- Determinantal denominator polynomial `D(n, mVec; T) : ℂ[T;T⁻¹]` (`\label{eq3.6}`). -/
noncomputable def trigQPoly {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) : ℂ[T;T⁻¹] :=
  (trigDBordered LaurentPolynomial.C c n mVec
    (fun col ↦ LaurentPolynomial.T (trigColExp (PowerSeries.multiIndexOrder mVec) col))).det

theorem trigQPoly_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    trigQPoly c n mVec = (trigDBordered LaurentPolynomial.C c n mVec
      (fun col ↦ LaurentPolynomial.T (trigColExp (PowerSeries.multiIndexOrder mVec) col))).det :=
  by rfl

/-- Evaluated determinant `D(n, mVec; x) : ℂ` (`\label{eq3.6}`). -/
noncomputable def trigDDet {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) (x : ℝ) : ℂ :=
  (trigDBordered (RingHom.id ℂ) c n mVec
    (fun col ↦ Complex.exp ((trigColExp (PowerSeries.multiIndexOrder mVec) col : ℂ) *
      (x : ℂ) * Complex.I))).det

theorem trigDDet_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) (x : ℝ) :
    trigDDet c n mVec x = (trigDBordered (RingHom.id ℂ) c n mVec
      (fun col ↦ Complex.exp ((trigColExp (PowerSeries.multiIndexOrder mVec) col : ℂ) *
        (x : ℂ) * Complex.I))).det := by rfl

/-- Remainder determinant `d^j_l(n, mVec) : ℂ`. -/
noncomputable def trigRemDet {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℤ) : ℂ :=
  (trigDBordered (RingHom.id ℂ) c n mVec
    (fun col ↦ c j (l - trigColExp (PowerSeries.multiIndexOrder mVec) col))).det

theorem trigRemDet_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℤ) :
    trigRemDet c n mVec j l = (trigDBordered (RingHom.id ℂ) c n mVec
      (fun col ↦ c j (l - trigColExp (PowerSeries.multiIndexOrder mVec) col))).det := by rfl

/-- Determinantal numerator polynomial `P^t_j(T) = ∑_{p=-n_j}^{n_j} d^j_p T^p`
(`\label{eq3.7}`). -/
noncomputable def trigPPoly {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : ℂ[T;T⁻¹] :=
  laurentOfFun (PowerSeries.hermiteNumDeg n mVec j) (trigRemDet c n mVec j)

theorem trigPPoly_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    trigPPoly c n mVec j =
      laurentOfFun (PowerSeries.hermiteNumDeg n mVec j) (trigRemDet c n mVec j) := by rfl

/-- The `2m × 2m` submatrix `Δ^k(n, mVec)` obtained by deleting the middle row and middle column. -/
def trigDeltaMatrix {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    Matrix (Fin (2 * PowerSeries.multiIndexOrder mVec))
      (Fin (2 * PowerSeries.multiIndexOrder mVec)) ℂ :=
  fun i col ↦
    trigHMatrix c n mVec i ((trigMiddleIdx (PowerSeries.multiIndexOrder mVec)).succAbove col)

theorem trigDeltaMatrix_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    trigDeltaMatrix c n mVec = fun i col ↦ trigHMatrix c n mVec i
      ((trigMiddleIdx (PowerSeries.multiIndexOrder mVec)).succAbove col) := by rfl

@[simp] theorem trigDeltaMatrix_apply {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ)
    (i col : Fin (2 * PowerSeries.multiIndexOrder mVec)) :
    trigDeltaMatrix c n mVec i col = trigHMatrix c n mVec i
      ((trigMiddleIdx (PowerSeries.multiIndexOrder mVec)).succAbove col) := by rfl

/-- The determinant `Δ^k(n, mVec) = det (trigDeltaMatrix c n mVec)`. -/
noncomputable def trigDeltaDet {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) : ℂ :=
  (trigDeltaMatrix c n mVec).det

theorem trigDeltaDet_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    trigDeltaDet c n mVec = (trigDeltaMatrix c n mVec).det := by rfl

/-- Weak normality (`\label{de8}`): `mVec ≠ 0` and `rank H^t_{n,\vec{m}} = 2m`. -/
def IsWeaklyNormal {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) : Prop :=
  mVec ≠ 0 ∧ (trigHMatrix c n mVec).rank = 2 * PowerSeries.multiIndexOrder mVec

theorem isWeaklyNormal_def {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    IsWeaklyNormal c n mVec =
      (mVec ≠ 0 ∧ (trigHMatrix c n mVec).rank = 2 * PowerSeries.multiIndexOrder mVec) := by rfl

@[simp] theorem isWeaklyNormal_iff {k : ℕ} (c : Fin k → ℤ → ℂ) (n : ℕ) (mVec : Fin k → ℕ) :
    IsWeaklyNormal c n mVec ↔
      mVec ≠ 0 ∧ (trigHMatrix c n mVec).rank = 2 * PowerSeries.multiIndexOrder mVec := by rfl

/-- Weak perfection (`\label{de9}`): every `(n, mVec)` with `mVec ≠ 0` is weakly normal. -/
def IsWeaklyPerfect {k : ℕ} (c : Fin k → ℤ → ℂ) : Prop :=
  ∀ (n : ℕ) (mVec : Fin k → ℕ), mVec ≠ 0 → IsWeaklyNormal c n mVec

theorem isWeaklyPerfect_def {k : ℕ} (c : Fin k → ℤ → ℂ) :
    IsWeaklyPerfect c = ∀ (n : ℕ) (mVec : Fin k → ℕ), mVec ≠ 0 → IsWeaklyNormal c n mVec := by rfl

@[simp] theorem isWeaklyPerfect_iff {k : ℕ} (c : Fin k → ℤ → ℂ) :
    IsWeaklyPerfect c ↔ ∀ (n : ℕ) (mVec : Fin k → ℕ), mVec ≠ 0 → IsWeaklyNormal c n mVec := by
  rfl

end DeterminantalApparatus

end Papers.arxiv_2507_15672
