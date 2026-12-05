module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.InfiniteGaussBorel
public import Papers.arxiv_2507_17694.JacobiPineiroExamples
public import Papers.arxiv_2507_17694.JacobiPineiroMatrixCase
public import Papers.arxiv_2507_17694.MixedOrthogonality
public import Papers.arxiv_2507_17694.StepLineShifts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Jacobi–Piñeiro Moment-Matrix Bridges and All-`n` Nonsymmetric Measure Witness

Bridges the Section 6 bivariate Jacobi–Piñeiro study cases on `bivariateTriangle` and its compact
closure `closure bivariateTriangle` with the general step-line mixed-type moment-matrix,
orthogonal polynomial, and semi-infinite Gauss–Borel framework, proved under standard Lean axioms.

## Main declarations

* **General Jacobi–Piñeiro bridges**: `signedIntegral_closure_jacobiPineiroSignedMeasureMatrix`,
  `polyMatrixIntegral_closure_jacobiPineiroSignedMeasureMatrix`,
  `momentMatrix_closure_eq_bivariateTriangle_jacobiPineiro`,
  `blockEntry_momentMatrix_jacobiPineiro_eq`, `semiInfTrunc_momentMatrix_eq_polyMatrixIntegral`,
  `jacobiPineiro_mixed_orthogonality_polyANorm`, `jacobiPineiro_mixed_orthogonality_polyBMonic`, and
  `jacobiPineiro_biorthogonality_polyBMonic_polyANorm`.
* **Section 6 Example 1 & 2 truncation bridges**: `jacobiPineiroEx1SignedMeasure`,
  `jacobiPineiroEx1MomentMatrix`, `jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine`,
  `jacobiPineiroEx1PolyB10_eq_polyBMonic_of_isSemiInfGaussBorel`,
  `jacobiPineiroEx1PolyA10_eq_polyANorm_of_isSemiInfGaussBorel`,
  `jacobiPineiroEx2SignedMeasure`, `jacobiPineiroEx2MomentMatrix`,
  `jacobiPineiroEx2MomentMatrix_semiInfTrunc_five`,
  `jacobiPineiroEx2PolyB6_eq_polyBMonic_of_isSemiInfGaussBorel`, and
  `jacobiPineiroEx2PolyA6_eq_polyANorm_of_isSemiInfGaussBorel`.
* **All-`n` nonsymmetric witness on `closure bivariateTriangle`**: `jacobiPineiroUniformMeasure`,
  `jacobiPineiroNonsymmWeights`, `jacobiPineiroNonsymmSignedMeasure`,
  `jacobiPineiroNonsymmMomentMatrix`, `jacobiPineiroNonsymmMomentMatrix_quadForm_ge`,
  `det_semiInfTrunc_jacobiPineiroNonsymmMomentMatrix_ne_zero`,
  `existsUnique_isSemiInfGaussBorel_jacobiPineiroNonsymmMomentMatrix`, and
  `existsUnique_nonsymm_isSemiInfGaussBorel_jacobiPineiroNonsymm`.

## Source correspondence

* Section 6 (`arXiv:2507.17694v2`, lines 1641–1875): general Jacobi–Piñeiro moment blocks
  `m^{i, j}`, finite truncations `M^{[npq]}`, Example 1 (`q = 1, p = 2`, `10 × 10`), Example 2
  (`q = 2, p = 2`, `6 × 6`), and Example 3 (`q = 2, p = 3`).

## Formalization Notes

* Documented parameter-domain, Example 1 swap, and Example 2 `A_{(1, 1)}` sign errata are
  formalized in `JacobiPineiroIntegrals`, `JacobiPineiroExamples`, and `JacobiPineiroMatrixCase`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix NNReal Real

namespace Papers.arxiv_2507_17694

/-! ### 1. General Bridge from `jacobiPineiroSignedMeasureMatrix` to `momentMatrix` -/

/-- Integrating `f` over `closure bivariateTriangle` against `jacobiPineiroSignedMeasureMatrix`
coincides with the weighted Lebesgue integral against `jacobiPineiroDensity` on
`bivariateTriangle`. -/
theorem signedIntegral_closure_jacobiPineiroSignedMeasureMatrix {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (f : ℝ × ℝ → ℝ) (b : Fin q) (a : Fin p) :
    signedIntegral (closure bivariateTriangle)
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ b a) f =
      ∫ x in bivariateTriangle, f x * jacobiPineiroDensity α γq βq γp βp x b a := by
  rw [signedIntegral_def,
    integral_closure_bivariateTriangle_jacobiPineiroSignedMeasureMatrix hα hγ hβ f b a]

/-- Integrating `f` over `bivariateTriangle` against `jacobiPineiroSignedMeasureMatrix` coincides
with the weighted Lebesgue integral against `jacobiPineiroDensity` on `bivariateTriangle`. -/
theorem signedIntegral_bivariateTriangle_jacobiPineiroSignedMeasureMatrix {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (f : ℝ × ℝ → ℝ) (b : Fin q) (a : Fin p) :
    signedIntegral bivariateTriangle
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ b a) f =
      ∫ x in bivariateTriangle, f x * jacobiPineiroDensity α γq βq γp βp x b a := by
  rw [signedIntegral_def,
    integral_bivariateTriangle_jacobiPineiroSignedMeasureMatrix hα hγ hβ f b a]

/-- Rectangular `polyMatrixIntegral` over `closure bivariateTriangle` against
`jacobiPineiroSignedMeasureMatrix` expands directly as a sum of Lebesgue integrals against
`jacobiPineiroDensity` on `bivariateTriangle`. -/
theorem polyMatrixIntegral_closure_jacobiPineiroSignedMeasureMatrix {ι κ : Type*} {q p : ℕ}
    {α : ℝ} {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (L : Matrix ι (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) κ (MvPolynomial (Fin 2) ℝ)) :
    polyMatrixIntegral (closure bivariateTriangle)
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ) L R =
      Matrix.of fun i j ↦ ∑ b : Fin q, ∑ a : Fin p,
        ∫ x in bivariateTriangle,
          evalBiv x (L i b) * evalBiv x (R a j) *
            jacobiPineiroDensity α γq βq γp βp x b a := by
  ext i j
  simp only [polyMatrixIntegral_apply, Matrix.of_apply,
    signedIntegral_closure_jacobiPineiroSignedMeasureMatrix]

/-- For `jacobiPineiroSignedMeasureMatrix`, `polyMatrixIntegral` over `closure bivariateTriangle`
equals `polyMatrixIntegral` over `bivariateTriangle`. -/
theorem polyMatrixIntegral_closure_eq_bivariateTriangle_jacobiPineiro {ι κ : Type*} {q p : ℕ}
    {α : ℝ} {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    (L : Matrix ι (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) κ (MvPolynomial (Fin 2) ℝ)) :
    polyMatrixIntegral (closure bivariateTriangle)
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ) L R =
      polyMatrixIntegral bivariateTriangle
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ) L R := by
  ext i j
  simp only [polyMatrixIntegral_apply,
    signedIntegral_closure_jacobiPineiroSignedMeasureMatrix,
    signedIntegral_bivariateTriangle_jacobiPineiroSignedMeasureMatrix]

/-- The semi-infinite `momentMatrix` of `jacobiPineiroSignedMeasureMatrix` over
`closure bivariateTriangle` equals its counterpart over `bivariateTriangle`. -/
theorem momentMatrix_closure_eq_bivariateTriangle_jacobiPineiro {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a) :
    momentMatrix q p (closure bivariateTriangle)
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ) =
      momentMatrix q p bivariateTriangle
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ) := by
  rw [momentMatrix_def, momentMatrix_def,
    polyMatrixIntegral_closure_eq_bivariateTriangle_jacobiPineiro]

/-- Block-entry identification between `momentMatrix` of `jacobiPineiroSignedMeasureMatrix` on
`closure bivariateTriangle` and `jacobiPineiroMomentBlock` for `I ~ (i, j)` and `K ~ (k, l)`. -/
theorem blockEntry_momentMatrix_jacobiPineiro_eq {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {I i j K k l : ℕ} (hI : GrlexRel I i j) (hK : GrlexRel K k l) :
    blockEntry q p (momentMatrix q p (closure bivariateTriangle)
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ)) I K =
      jacobiPineiroMomentBlock α γq βq γp βp ((i - j) + (k - l)) (j + l) := by
  rw [momentMatrix_blockEntry_pow_add _ _ hI hK]
  ext b a
  rw [Matrix.of_apply, signedIntegral_def,
    integral_closure_monomial_jacobiPineiroSignedMeasureMatrix hα hγ hβ]

/-- Explicit Euler Gamma evaluation of `(I, K)` block entries of `momentMatrix` for
`jacobiPineiroSignedMeasureMatrix` when `I ~ (i, j)` and `K ~ (k, l)`. -/
theorem blockEntry_momentMatrix_jacobiPineiro_apply_eq_gamma {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {I i j K k l : ℕ} (hI : GrlexRel I i j) (hK : GrlexRel K k l) (b : Fin q) (a : Fin p) :
    blockEntry q p (momentMatrix q p (closure bivariateTriangle)
        (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ)) I K b a =
      Real.Gamma (α + ((i - j) + (k - l) : ℕ) + 1) *
        Real.Gamma (((j + l : ℕ) : ℝ) + γq b + γp a + 1) *
        Real.Gamma (βq b + βp a + 1) /
        Real.Gamma (α + ((i - j) + (k - l) : ℕ) + ((j + l : ℕ) : ℝ) +
          γq b + γp a + βq b + βp a + 3) := by
  rw [blockEntry_momentMatrix_jacobiPineiro_eq hα hγ hβ hI hK,
    jacobiPineiroMomentBlock_apply_eq_gamma hα hγ hβ]

/-- Any `(N + 1) × (N + 1)` leading principal truncation `M.semiInfTrunc N` of `momentMatrix`
coincides with `polyMatrixIntegral` of the truncated monomial matrices
`(X_{[q]})^[N+1]` and `((X_{[p]})ᵀ)^[N+1]`. -/
theorem semiInfTrunc_momentMatrix_eq_polyMatrixIntegral (q p : ℕ) (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) (N : ℕ) :
    (momentMatrix q p Δ μ).semiInfTrunc N =
      polyMatrixIntegral Δ μ
        (Matrix.of fun (r : Fin (N + 1)) (b : Fin q) ↦ monomialMatrix q r.1 b)
        (Matrix.of fun (c : Fin (N + 1)) (a : Fin p) ↦ monomialMatrix p c.1 a)ᵀ := by
  ext r c
  rw [Matrix.semiInfTrunc_apply, momentMatrix_apply, polyMatrixIntegral_apply]
  simp only [Matrix.of_apply, Matrix.transpose_apply]

/-- Mixed orthogonality for `polyANorm` against `jacobiPineiroDensity` on `bivariateTriangle`. -/
theorem jacobiPineiro_mixed_orthogonality_polyANorm {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p (closure bivariateTriangle)
      (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ)).IsSemiInfGaussBorel S h Sbar)
    {K k l n : ℕ} (hK : GrlexRel K k l) (b : Fin q)
    (hK_ceil : (K : ℤ) ≤ ⌈((n : ℝ) - (b : ℕ)) / (q : ℝ)⌉ - 1) :
    ∑ a : Fin p, ∫ x in bivariateTriangle,
      x.1 ^ (k - l) * x.2 ^ l * evalBiv x (polyANorm p Sbar h a n) *
        jacobiPineiroDensity α γq βq γp βp x b a = 0 := by
  have h0 := mixed_orthogonality_polyANorm isCompact_closure_bivariateTriangle hGB hK b hK_ceil
  simpa only [signedIntegral_closure_jacobiPineiroSignedMeasureMatrix] using h0

/-- Mixed orthogonality for `polyBMonic` against `jacobiPineiroDensity` on `bivariateTriangle`. -/
theorem jacobiPineiro_mixed_orthogonality_polyBMonic {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p (closure bivariateTriangle)
      (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ)).IsSemiInfGaussBorel S h Sbar)
    {K k l n : ℕ} (hK : GrlexRel K k l) (a : Fin p)
    (hK_ceil : (K : ℤ) ≤ ⌈((n : ℝ) - (a : ℕ)) / (p : ℝ)⌉ - 1) :
    ∑ b : Fin q, ∫ x in bivariateTriangle,
      evalBiv x (polyBMonic q S n b) * (x.1 ^ (k - l) * x.2 ^ l) *
        jacobiPineiroDensity α γq βq γp βp x b a = 0 := by
  have h0 := mixed_orthogonality_polyBMonic isCompact_closure_bivariateTriangle hGB hK a hK_ceil
  simpa only [signedIntegral_closure_jacobiPineiroSignedMeasureMatrix] using h0

/-- Biorthogonality of `polyBMonic` and `polyANorm` against `jacobiPineiroDensity` on
`bivariateTriangle`. -/
theorem jacobiPineiro_biorthogonality_polyBMonic_polyANorm {q p : ℕ} {α : ℝ}
    {γq βq : Fin q → ℝ} {γp βp : Fin p → ℝ} (hα : -1 < α)
    (hγ : ∀ b a, -1 < γq b + γp a) (hβ : ∀ b a, -1 < βq b + βp a)
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p (closure bivariateTriangle)
      (jacobiPineiroSignedMeasureMatrix α γq βq γp βp hα hγ hβ)).IsSemiInfGaussBorel S h Sbar)
    (m n : ℕ) :
    ∑ a : Fin p, ∑ b : Fin q, ∫ x in bivariateTriangle,
      evalBiv x (polyBMonic q S m b) * evalBiv x (polyANorm p Sbar h a n) *
        jacobiPineiroDensity α γq βq γp βp x b a =
      if n = m then 1 else 0 := by
  have h0 := biorthogonality_polyBMonic_polyANorm isCompact_closure_bivariateTriangle hGB m n
  simpa only [signedIntegral_closure_jacobiPineiroSignedMeasureMatrix] using h0

/-- In the `q = 2, p = 3` mixed-type study case, the `(0, 0)` block of `momentMatrix` on
`closure bivariateTriangle` coincides with `jacobiPineiroMomentBlock` and is entrywise strictly
positive. -/
theorem blockEntry_zero_zero_mixedType_pos :
    let h := jacobiPineiro_mixedType_admissible
    let μ := jacobiPineiroSignedMeasureMatrix 0 ![1 / 2, 0] ![1, 1 / 2]
      ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4] h.1 h.2.1 h.2.2.1
    blockEntry 2 3 (momentMatrix 2 3 (closure bivariateTriangle) μ) 0 0 =
        jacobiPineiroMomentBlock 0 ![1 / 2, 0] ![1, 1 / 2]
          ![0, 1 / 4, 1 / 2] ![0, 3 / 2, 1 / 4] 0 0 ∧
      ∀ (b : Fin 2) (a : Fin 3),
        0 < blockEntry 2 3 (momentMatrix 2 3 (closure bivariateTriangle) μ) 0 0 b a := by
  dsimp only
  have h0 := blockEntry_momentMatrix_jacobiPineiro_eq
    jacobiPineiro_mixedType_admissible.1
    jacobiPineiro_mixedType_admissible.2.1
    jacobiPineiro_mixedType_admissible.2.2.1
    (grlexRel_triNum_zero 0) (grlexRel_triNum_zero 0)
  simp only [triNum_zero, Nat.sub_zero, Nat.add_zero] at h0
  exact ⟨h0, fun b a ↦ by rw [h0]; exact jacobiPineiro_mixedType_admissible.2.2.2 b a⟩

/-! ### Private Truncation-Factor Bridge Helpers -/

private lemma polyMatrixIntegral_truncB_monomial {q p N : ℕ}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {L U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d : Fin (N + 1) → ℝ}
    (hGB : ((momentMatrix q p (closure bivariateTriangle) μ).semiInfTrunc N).IsGaussBorel
      L d U) :
    polyMatrixIntegral (closure bivariateTriangle) μ
        ((L⁻¹.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) *
          Matrix.of fun (r : Fin (N + 1)) (b : Fin q) ↦ monomialMatrix q r.1 b)
        (Matrix.of fun (c : Fin (N + 1)) (a : Fin p) ↦ monomialMatrix p c.1 a)ᵀ =
      Matrix.diagonal d * U := by
  rw [mul_polyMatrixIntegral isCompact_closure_bivariateTriangle,
    ← semiInfTrunc_momentMatrix_eq_polyMatrixIntegral]
  exact hGB.inv_mul_eq_diagonal_mul

private lemma polyMatrixIntegral_monomial_truncA {q p N : ℕ}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {L U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d : Fin (N + 1) → ℝ}
    (hGB : ((momentMatrix q p (closure bivariateTriangle) μ).semiInfTrunc N).IsGaussBorel
      L d U) :
    polyMatrixIntegral (closure bivariateTriangle) μ
        (Matrix.of fun (r : Fin (N + 1)) (b : Fin q) ↦ monomialMatrix q r.1 b)
        (Matrix.of (fun (a : Fin p) (c : Fin (N + 1)) ↦ monomialMatrix p c.1 a) *
          ((U⁻¹ * Matrix.diagonal fun i ↦ (d i)⁻¹).map
            (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ))) = L := by
  have hT : (Matrix.of fun (a : Fin p) (c : Fin (N + 1)) ↦ monomialMatrix p c.1 a) =
      (Matrix.of fun (c : Fin (N + 1)) (a : Fin p) ↦ monomialMatrix p c.1 a)ᵀ := by ext; rfl
  rw [hT, polyMatrixIntegral_mul isCompact_closure_bivariateTriangle,
    ← semiInfTrunc_momentMatrix_eq_polyMatrixIntegral, ← Matrix.mul_assoc,
    hGB.mul_inv_eq_mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : Fin (N + 1) ↦ d i * (d i)⁻¹) = fun _ ↦ 1 :=
    funext fun i ↦ mul_inv_cancel₀ (hGB.diag_ne_zero i)
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]

private lemma truncB_mixed_orthogonality {q p N : ℕ}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {B : Matrix (Fin (N + 1)) (Fin q) (MvPolynomial (Fin 2) ℝ)}
    {d : Fin (N + 1) → ℝ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : U.IsUpperUnitriangular)
    (hmat : polyMatrixIntegral (closure bivariateTriangle) μ B
      (Matrix.of fun (c : Fin (N + 1)) (a : Fin p) ↦ monomialMatrix p c.1 a)ᵀ =
      Matrix.diagonal d * U)
    {m : Fin (N + 1)} {K k l : ℕ} (hK : GrlexRel K k l) (a : Fin p)
    (hKm : K * p + (a : ℕ) < m.1) :
    ∑ b : Fin q, signedIntegral (closure bivariateTriangle) (μ b a)
      (fun x ↦ evalBiv x (B m b) * (x.1 ^ (k - l) * x.2 ^ l)) = 0 := by
  let c : Fin (N + 1) := ⟨K * p + a.1, lt_trans hKm m.isLt⟩
  have hm := congr_fun₂ hmat m c
  rw [Matrix.diagonal_mul, hU.apply_of_lt (Fin.lt_def.mpr hKm), mul_zero,
    polyMatrixIntegral_apply] at hm
  have hcol : ∀ (x : ℝ × ℝ) (a' : Fin p),
      evalBiv x ((Matrix.of fun (c' : Fin (N + 1)) (a'' : Fin p) ↦
        monomialMatrix p c'.1 a'')ᵀ a' c) =
        if a = a' then x.1 ^ (k - l) * x.2 ^ l else 0 := fun x a' ↦ by
    have hblk := congr_fun₂ (monomialMatrixEval_block (r := p) x hK) a a'
    rw [Matrix.transpose_apply, Matrix.of_apply, ← monomialMatrixEval_apply_eq_evalBiv]
    simpa [c, Matrix.one_apply, smul_eq_mul] using hblk
  have hinner : ∀ b : Fin q,
      ∑ a' : Fin p, signedIntegral (closure bivariateTriangle) (μ b a')
        (fun x ↦ evalBiv x (B m b) * evalBiv x ((Matrix.of fun (c' : Fin (N + 1))
          (a'' : Fin p) ↦ monomialMatrix p c'.1 a'')ᵀ a' c)) =
        signedIntegral (closure bivariateTriangle) (μ b a)
          (fun x ↦ evalBiv x (B m b) * (x.1 ^ (k - l) * x.2 ^ l)) := fun b ↦ by
    rw [Finset.sum_eq_single a (fun a' _ ha' ↦ ?_) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    · simp_rw [hcol _ a, ite_true]
    · have h0 : (fun x : ℝ × ℝ ↦ evalBiv x (B m b) * evalBiv x ((Matrix.of fun
          (c' : Fin (N + 1)) (a'' : Fin p) ↦ monomialMatrix p c'.1 a'')ᵀ a' c)) = fun _ ↦ 0 := by
        ext x; rw [hcol x a', ite_eq_right_iff.mpr fun h ↦ absurd h.symm ha', mul_zero]
      rw [h0, signedIntegral_zero_right]
  simpa only [hinner] using hm

private lemma truncA_mixed_orthogonality {q p N : ℕ}
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {A : Matrix (Fin p) (Fin (N + 1)) (MvPolynomial (Fin 2) ℝ)}
    {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hL : L.IsUnitLowerTriangular)
    (hmat : polyMatrixIntegral (closure bivariateTriangle) μ
      (Matrix.of fun (r : Fin (N + 1)) (b : Fin q) ↦ monomialMatrix q r.1 b) A = L)
    {n : Fin (N + 1)} {K k l : ℕ} (hK : GrlexRel K k l) (b : Fin q)
    (hKn : K * q + (b : ℕ) < n.1) :
    ∑ a : Fin p, signedIntegral (closure bivariateTriangle) (μ b a)
      (fun x ↦ x.1 ^ (k - l) * x.2 ^ l * evalBiv x (A a n)) = 0 := by
  let r : Fin (N + 1) := ⟨K * q + b.1, lt_trans hKn n.isLt⟩
  have hn := congr_fun₂ hmat r n
  rw [hL.apply_of_lt (Fin.lt_def.mpr hKn), polyMatrixIntegral_apply] at hn
  have hrow : ∀ (x : ℝ × ℝ) (b' : Fin q),
      evalBiv x (monomialMatrix q r.1 b') =
        if b = b' then x.1 ^ (k - l) * x.2 ^ l else 0 := fun x b' ↦ by
    have hblk := congr_fun₂ (monomialMatrixEval_block (r := q) x hK) b b'
    rw [← monomialMatrixEval_apply_eq_evalBiv]
    simpa [r, Matrix.one_apply, smul_eq_mul] using hblk
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ Finset.sum_eq_zero fun a _ ↦ ?_)
      (fun hb ↦ absurd (Finset.mem_univ b) hb)] at hn
  · simpa only [Matrix.of_apply, hrow _ b, ite_true] using hn
  · have h0 : (fun x : ℝ × ℝ ↦ evalBiv x ((Matrix.of fun (r' : Fin (N + 1))
        (b'' : Fin q) ↦ monomialMatrix q r'.1 b'') r b') * evalBiv x (A a n)) = fun _ ↦ 0 := by
      ext x
      rw [Matrix.of_apply, hrow x b', ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb', zero_mul]
    rw [h0, signedIntegral_zero_right]

private lemma semiInfTrunc_factors_of_isSemiInfGaussBorel {M S Sbar : Matrix ℕ ℕ ℝ}
    {h : ℕ → ℝ} (N : ℕ) {L U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d : Fin (N + 1) → ℝ}
    (hGB : M.IsSemiInfGaussBorel S h Sbar) (hTrunc : (M.semiInfTrunc N).IsGaussBorel L d U) :
    S.semiInfTrunc N = L⁻¹ ∧ (∀ i : Fin (N + 1), h i.1 = d i) ∧
      (Sbar.semiInfTrunc N)ᵀ = U⁻¹ := by
  obtain ⟨hL, hd, hU⟩ := (hGB.semiInfTrunc N).unique hTrunc
  refine ⟨?_, fun i ↦ congrFun hd i, ?_⟩
  · rw [← hL]
    exact (Matrix.inv_eq_right_inv
      (hGB.isUnitLowerTriangular_left.semiInfTrunc N).inv_mul).symm
  · rw [← hU, Matrix.transpose_nonsing_inv]
    exact (Matrix.inv_eq_right_inv
      (hGB.isUnitLowerTriangular_right.semiInfTrunc N).transpose.inv_mul).symm

private lemma polyBMonic_eq_truncB_of_isSemiInfGaussBorel {q N : ℕ} {S : Matrix ℕ ℕ ℝ}
    {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hSL : S.IsUnitLowerTriangular)
    (hS : S.semiInfTrunc N = L⁻¹) (m : Fin (N + 1)) (b : Fin q) :
    polyBMonic q S m.1 b =
      ((L⁻¹.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) *
        (Matrix.of fun (r : Fin (N + 1)) (b' : Fin q) ↦ monomialMatrix q r.1 b')) m b := by
  rw [polyBMonic_apply_of_isLowerTriangular q hSL.isLowerTriangular, Matrix.mul_apply]
  have hterm : ∀ k : Fin (N + 1),
      (L⁻¹.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) m k *
          (Matrix.of fun (r : Fin (N + 1)) (b' : Fin q) ↦ monomialMatrix q r.1 b') k b =
        MvPolynomial.C (S m.1 k.1) * monomialMatrix q k.1 b := fun k ↦ by
    rw [Matrix.map_apply, ← hS, Matrix.semiInfTrunc_apply, Matrix.of_apply]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ MvPolynomial.C (S m.1 k) * monomialMatrix q k b)]
  exact Finset.sum_subset (Finset.range_mono m.isLt) fun k hk hnot ↦ by
    rw [Finset.mem_range] at hk hnot
    rw [hSL.apply_of_lt (by omega), map_zero, zero_mul]

private lemma polyANorm_eq_truncA_of_isSemiInfGaussBorel {p N : ℕ} {Sbar : Matrix ℕ ℕ ℝ}
    {h : ℕ → ℝ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d : Fin (N + 1) → ℝ}
    (hSbL : Sbar.IsUnitLowerTriangular) (hSb : (Sbar.semiInfTrunc N)ᵀ = U⁻¹)
    (hd : ∀ i : Fin (N + 1), h i.1 = d i) (a : Fin p) (n : Fin (N + 1)) :
    polyANorm p Sbar h a n.1 =
      ((Matrix.of fun (a' : Fin p) (c : Fin (N + 1)) ↦ monomialMatrix p c.1 a') *
        ((U⁻¹ * Matrix.diagonal fun i ↦ (d i)⁻¹).map
          (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ))) a n := by
  rw [polyANorm_apply_of_isLowerTriangular p hSbL.isLowerTriangular, Matrix.mul_apply]
  have hterm : ∀ k : Fin (N + 1),
      (Matrix.of fun (a' : Fin p) (c : Fin (N + 1)) ↦ monomialMatrix p c.1 a') a k *
          ((U⁻¹ * Matrix.diagonal fun i ↦ (d i)⁻¹).map
            (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)) k n =
        monomialMatrix p k.1 a * MvPolynomial.C (Sbar n.1 k.1 * (h n.1)⁻¹) := fun k ↦ by
    rw [Matrix.of_apply, Matrix.map_apply, Matrix.mul_diagonal, ← hSb, Matrix.transpose_apply,
      Matrix.semiInfTrunc_apply, hd n]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ monomialMatrix p k a * MvPolynomial.C (Sbar n.1 k * (h n.1)⁻¹))]
  exact Finset.sum_subset (Finset.range_mono n.isLt) fun k hk hnot ↦ by
    rw [Finset.mem_range] at hk hnot
    rw [hSbL.apply_of_lt (by omega), zero_mul, map_zero, mul_zero]

/-! ### 2. Section 6 Example 1 (`q = 1, p = 2`, `10 × 10` Truncation) Bridge -/

/-- The `1 × 2` signed measure matrix for Section 6 Example 1 (`q = 1, p = 2`). -/
noncomputable def jacobiPineiroEx1SignedMeasure :
    Matrix (Fin 1) (Fin 2) (SignedMeasure (ℝ × ℝ)) :=
  jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
    jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
    jacobiPineiro_ex1_admissible.2.2.1

/-- Definitional unfolding of `jacobiPineiroEx1SignedMeasure`. -/
theorem jacobiPineiroEx1SignedMeasure_def :
    jacobiPineiroEx1SignedMeasure =
      jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
        jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
        jacobiPineiro_ex1_admissible.2.2.1 := by rfl

/-- Entrywise formula for `jacobiPineiroEx1SignedMeasure`. -/
@[simp, grind =] theorem jacobiPineiroEx1SignedMeasure_apply (b : Fin 1) (a : Fin 2) :
    jacobiPineiroEx1SignedMeasure b a =
      jacobiPineiroSignedMeasureMatrix 0 ![0] ![0] ![1, 0] ![1 / 2, 1]
        jacobiPineiro_ex1_admissible.1 jacobiPineiro_ex1_admissible.2.1
        jacobiPineiro_ex1_admissible.2.2.1 b a := by rfl

/-- Semi-infinite moment matrix of Section 6 Example 1 (`q = 1, p = 2`) over
`closure bivariateTriangle`. -/
noncomputable def jacobiPineiroEx1MomentMatrix : Matrix ℕ ℕ ℝ :=
  momentMatrix 1 2 (closure bivariateTriangle) jacobiPineiroEx1SignedMeasure

/-- Definitional unfolding of `jacobiPineiroEx1MomentMatrix`. -/
theorem jacobiPineiroEx1MomentMatrix_def :
    jacobiPineiroEx1MomentMatrix =
      momentMatrix 1 2 (closure bivariateTriangle) jacobiPineiroEx1SignedMeasure := by rfl

/-- Entrywise formula for `jacobiPineiroEx1MomentMatrix`. -/
@[simp, grind =] theorem jacobiPineiroEx1MomentMatrix_apply (m n : ℕ) :
    jacobiPineiroEx1MomentMatrix m n =
      momentMatrix 1 2 (closure bivariateTriangle) jacobiPineiroEx1SignedMeasure m n := by rfl

/-- The `10 × 10` leading truncation `jacobiPineiroEx1MomentMatrix.semiInfTrunc 9` coincides with
`jacobiPineiroEx1Moment10`. -/
theorem jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine :
    jacobiPineiroEx1MomentMatrix.semiInfTrunc 9 = jacobiPineiroEx1Moment10 := by
  rw [jacobiPineiroEx1Moment10_eq_monomialMatrixEval_integral]
  ext r c
  rw [Matrix.semiInfTrunc_apply, jacobiPineiroEx1MomentMatrix_apply,
    momentMatrix_apply_eq_monomialMatrixEval, Matrix.of_apply, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [signedIntegral_def, jacobiPineiroEx1SignedMeasure_apply]

/-- The `10 × 10` truncation of `jacobiPineiroEx1MomentMatrix` has explicit Gauss–Borel
factorization `(jacobiPineiroEx1RatL10, jacobiPineiroEx1RatH10, jacobiPineiroEx1RatU10)`. -/
theorem isGaussBorel_jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine :
    (jacobiPineiroEx1MomentMatrix.semiInfTrunc 9).IsGaussBorel
      (jacobiPineiroEx1RatL10.map Rat.cast) (Rat.cast ∘ jacobiPineiroEx1RatH10)
      (jacobiPineiroEx1RatU10.map Rat.cast) := by
  rw [jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine]
  exact isGaussBorel_jacobiPineiroEx1Moment10

/-- Unique existence of the `10 × 10` Gauss–Borel factorization of
`jacobiPineiroEx1MomentMatrix.semiInfTrunc 9`. -/
theorem existsUnique_isGaussBorel_jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine :
    ∃! f : Matrix (Fin 10) (Fin 10) ℝ × (Fin 10 → ℝ) × Matrix (Fin 10) (Fin 10) ℝ,
      (jacobiPineiroEx1MomentMatrix.semiInfTrunc 9).IsGaussBorel f.1 f.2.1 f.2.2 := by
  refine ⟨⟨jacobiPineiroEx1RatL10.map Rat.cast, Rat.cast ∘ jacobiPineiroEx1RatH10,
      jacobiPineiroEx1RatU10.map Rat.cast⟩,
    isGaussBorel_jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine, ?_⟩
  rintro ⟨L', d', U'⟩ h'
  obtain ⟨rfl, rfl, rfl⟩ := h'.unique isGaussBorel_jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine
  rfl

/-- Under `polyMatrixIntegral`, `jacobiPineiroEx1PolyB10` and `jacobiPineiroEx1PolyA10` satisfy the
`10 × 10` biorthogonality identity `I₁₀`. -/
theorem jacobiPineiroEx1_polyMatrixIntegral_biorthogonality :
    polyMatrixIntegral (closure bivariateTriangle) jacobiPineiroEx1SignedMeasure
      jacobiPineiroEx1PolyB10 jacobiPineiroEx1PolyA10 = 1 := by
  rw [← jacobiPineiroEx1_biorthogonality_closure]
  ext m n
  simp only [polyMatrixIntegral_apply, Matrix.of_apply, Fin.sum_univ_one, signedIntegral_def,
    evalBiv_def, jacobiPineiroEx1SignedMeasure_apply]

/-- Truncated right monomial orthogonality matrix for `jacobiPineiroEx1PolyB10`. -/
theorem jacobiPineiroEx1_polyMatrixIntegral_B10_monomial :
    polyMatrixIntegral (closure bivariateTriangle) jacobiPineiroEx1SignedMeasure
        jacobiPineiroEx1PolyB10
        (Matrix.of fun (c : Fin 10) (a : Fin 2) ↦ monomialMatrix 2 c.1 a)ᵀ =
      Matrix.diagonal (Rat.cast ∘ jacobiPineiroEx1RatH10) *
        jacobiPineiroEx1RatU10.map Rat.cast := by
  rw [jacobiPineiroEx1PolyB10_def]
  exact polyMatrixIntegral_truncB_monomial
    (jacobiPineiroEx1MomentMatrix_def ▸ isGaussBorel_jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine)

/-- Truncated left monomial orthogonality matrix for `jacobiPineiroEx1PolyA10`. -/
theorem jacobiPineiroEx1_polyMatrixIntegral_monomial_A10 :
    polyMatrixIntegral (closure bivariateTriangle) jacobiPineiroEx1SignedMeasure
        (Matrix.of fun (r : Fin 10) (b : Fin 1) ↦ monomialMatrix 1 r.1 b)
        jacobiPineiroEx1PolyA10 =
      jacobiPineiroEx1RatL10.map Rat.cast := by
  rw [jacobiPineiroEx1PolyA10_def]
  exact polyMatrixIntegral_monomial_truncA
    (jacobiPineiroEx1MomentMatrix_def ▸ isGaussBorel_jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine)

/-- Unconditional finite mixed orthogonality of `jacobiPineiroEx1PolyB10` (`m : Fin 10`,
`K * 2 + a < m`). -/
theorem jacobiPineiroEx1PolyB10_mixed_orthogonality {m : Fin 10} {K k l : ℕ}
    (hK : GrlexRel K k l) (a : Fin 2) (hKm : K * 2 + (a : ℕ) < m.1) :
    ∫ x in bivariateTriangle,
      evalBiv x (jacobiPineiroEx1PolyB10 m 0) * (x.1 ^ (k - l) * x.2 ^ l) *
        jacobiPineiroDensity 0 ![0] ![0] ![1, 0] ![1 / 2, 1] x 0 a = 0 := by
  have h0 := truncB_mixed_orthogonality isGaussBorel_jacobiPineiroEx1Moment10.isUpperUnitriangular
    jacobiPineiroEx1_polyMatrixIntegral_B10_monomial hK a hKm
  simpa only [Fin.sum_univ_one, jacobiPineiroEx1SignedMeasure_apply,
    signedIntegral_closure_jacobiPineiroSignedMeasureMatrix] using h0

/-- Unconditional finite mixed orthogonality of `jacobiPineiroEx1PolyA10` (`n : Fin 10`,
`K < n`). -/
theorem jacobiPineiroEx1PolyA10_mixed_orthogonality {n : Fin 10} {K k l : ℕ}
    (hK : GrlexRel K k l) (hKn : K < n.1) :
    ∑ a : Fin 2, ∫ x in bivariateTriangle,
      x.1 ^ (k - l) * x.2 ^ l * evalBiv x (jacobiPineiroEx1PolyA10 a n) *
        jacobiPineiroDensity 0 ![0] ![0] ![1, 0] ![1 / 2, 1] x 0 a = 0 := by
  have h0 := truncA_mixed_orthogonality isGaussBorel_jacobiPineiroEx1Moment10.isUnitLowerTriangular
    jacobiPineiroEx1_polyMatrixIntegral_monomial_A10 hK 0 (by simpa using hKn)
  simpa only [jacobiPineiroEx1SignedMeasure_apply,
    signedIntegral_closure_jacobiPineiroSignedMeasureMatrix] using h0

/-- Any semi-infinite Gauss–Borel factorization `(S, h, Sbar)` of `jacobiPineiroEx1MomentMatrix`
agrees on its `10 × 10` leading truncation with `jacobiPineiroEx1RatL10`,
`jacobiPineiroEx1RatH10`, and `jacobiPineiroEx1RatU10`. -/
theorem jacobiPineiroEx1_semiInfTrunc_factors_of_isSemiInfGaussBorel
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : jacobiPineiroEx1MomentMatrix.IsSemiInfGaussBorel S h Sbar) :
    S.semiInfTrunc 9 = (jacobiPineiroEx1RatL10.map Rat.cast)⁻¹ ∧
      (∀ i : Fin 10, h i.1 = (jacobiPineiroEx1RatH10 i : ℝ)) ∧
      (Sbar.semiInfTrunc 9)ᵀ = (jacobiPineiroEx1RatU10.map Rat.cast)⁻¹ :=
  semiInfTrunc_factors_of_isSemiInfGaussBorel 9 hGB
    isGaussBorel_jacobiPineiroEx1MomentMatrix_semiInfTrunc_nine

/-- Bridge equating the first `10` rows of `polyBMonic 1 S` to `jacobiPineiroEx1PolyB10` for any
semi-infinite Gauss–Borel factorization `(S, h, Sbar)` of `jacobiPineiroEx1MomentMatrix`. -/
theorem jacobiPineiroEx1PolyB10_eq_polyBMonic_of_isSemiInfGaussBorel
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : jacobiPineiroEx1MomentMatrix.IsSemiInfGaussBorel S h Sbar)
    (m : Fin 10) (b : Fin 1) :
    polyBMonic 1 S m.1 b = jacobiPineiroEx1PolyB10 m b := by
  rw [jacobiPineiroEx1PolyB10_def]
  exact polyBMonic_eq_truncB_of_isSemiInfGaussBorel hGB.isUnitLowerTriangular_left
    (jacobiPineiroEx1_semiInfTrunc_factors_of_isSemiInfGaussBorel hGB).1 m b

/-- Bridge equating the first `10` columns of `polyANorm 2 Sbar h` to `jacobiPineiroEx1PolyA10` for
any semi-infinite Gauss–Borel factorization `(S, h, Sbar)` of `jacobiPineiroEx1MomentMatrix`. -/
theorem jacobiPineiroEx1PolyA10_eq_polyANorm_of_isSemiInfGaussBorel
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : jacobiPineiroEx1MomentMatrix.IsSemiInfGaussBorel S h Sbar)
    (a : Fin 2) (n : Fin 10) :
    polyANorm 2 Sbar h a n.1 = jacobiPineiroEx1PolyA10 a n := by
  obtain ⟨-, hd, hSb⟩ := jacobiPineiroEx1_semiInfTrunc_factors_of_isSemiInfGaussBorel hGB
  rw [jacobiPineiroEx1PolyA10_def]
  exact polyANorm_eq_truncA_of_isSemiInfGaussBorel hGB.isUnitLowerTriangular_right hSb hd a n

/-! ### 3. Section 6 Example 2 (`q = 2, p = 2`, `6 × 6` Truncation) Bridge -/

/-- The `2 × 2` signed measure matrix for Section 6 Example 2 (`q = 2, p = 2`). -/
noncomputable def jacobiPineiroEx2SignedMeasure :
    Matrix (Fin 2) (Fin 2) (SignedMeasure (ℝ × ℝ)) :=
  jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
    jacobiPineiro_matrixCase_example_admissible.1
    jacobiPineiro_matrixCase_example_admissible.2.1
    jacobiPineiro_matrixCase_example_admissible.2.2.1

/-- Definitional unfolding of `jacobiPineiroEx2SignedMeasure`. -/
theorem jacobiPineiroEx2SignedMeasure_def :
    jacobiPineiroEx2SignedMeasure =
      jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
        jacobiPineiro_matrixCase_example_admissible.1
        jacobiPineiro_matrixCase_example_admissible.2.1
        jacobiPineiro_matrixCase_example_admissible.2.2.1 := by rfl

/-- Entrywise formula for `jacobiPineiroEx2SignedMeasure`. -/
@[simp, grind =] theorem jacobiPineiroEx2SignedMeasure_apply (b a : Fin 2) :
    jacobiPineiroEx2SignedMeasure b a =
      jacobiPineiroSignedMeasureMatrix 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2]
        jacobiPineiro_matrixCase_example_admissible.1
        jacobiPineiro_matrixCase_example_admissible.2.1
        jacobiPineiro_matrixCase_example_admissible.2.2.1 b a := by rfl

/-- Semi-infinite moment matrix of Section 6 Example 2 (`q = 2, p = 2`) over
`closure bivariateTriangle`. -/
noncomputable def jacobiPineiroEx2MomentMatrix : Matrix ℕ ℕ ℝ :=
  momentMatrix 2 2 (closure bivariateTriangle) jacobiPineiroEx2SignedMeasure

/-- Definitional unfolding of `jacobiPineiroEx2MomentMatrix`. -/
theorem jacobiPineiroEx2MomentMatrix_def :
    jacobiPineiroEx2MomentMatrix =
      momentMatrix 2 2 (closure bivariateTriangle) jacobiPineiroEx2SignedMeasure := by rfl

/-- Entrywise formula for `jacobiPineiroEx2MomentMatrix`. -/
@[simp, grind =] theorem jacobiPineiroEx2MomentMatrix_apply (m n : ℕ) :
    jacobiPineiroEx2MomentMatrix m n =
      momentMatrix 2 2 (closure bivariateTriangle) jacobiPineiroEx2SignedMeasure m n := by rfl

/-- The `6 × 6` leading truncation `jacobiPineiroEx2MomentMatrix.semiInfTrunc 5` coincides with
`jacobiPineiroEx2Moment6`. -/
theorem jacobiPineiroEx2MomentMatrix_semiInfTrunc_five :
    jacobiPineiroEx2MomentMatrix.semiInfTrunc 5 = jacobiPineiroEx2Moment6 := by
  rw [jacobiPineiroEx2Moment6_eq_monomialMatrixEval_integral]
  ext r c
  rw [Matrix.semiInfTrunc_apply, jacobiPineiroEx2MomentMatrix_apply,
    momentMatrix_apply_eq_monomialMatrixEval, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [signedIntegral_def, jacobiPineiroEx2SignedMeasure_apply]

/-- The `6 × 6` truncation of `jacobiPineiroEx2MomentMatrix` has explicit Gauss–Borel factorization
`(jacobiPineiroEx2L6, jacobiPineiroEx2H6, jacobiPineiroEx2U6)` from `JacobiPineiroMatrixCase`. -/
theorem isGaussBorel_jacobiPineiroEx2MomentMatrix_semiInfTrunc_five :
    (jacobiPineiroEx2MomentMatrix.semiInfTrunc 5).IsGaussBorel
      jacobiPineiroEx2L6 jacobiPineiroEx2H6 jacobiPineiroEx2U6 := by
  rw [jacobiPineiroEx2MomentMatrix_semiInfTrunc_five]
  exact isGaussBorel_jacobiPineiroEx2Moment6

/-- Unique existence of the `6 × 6` Gauss–Borel factorization of
`jacobiPineiroEx2MomentMatrix.semiInfTrunc 5`. -/
theorem existsUnique_isGaussBorel_jacobiPineiroEx2MomentMatrix_semiInfTrunc_five :
    ∃! f : Matrix (Fin 6) (Fin 6) ℝ × (Fin 6 → ℝ) × Matrix (Fin 6) (Fin 6) ℝ,
      (jacobiPineiroEx2MomentMatrix.semiInfTrunc 5).IsGaussBorel f.1 f.2.1 f.2.2 := by
  refine ⟨⟨jacobiPineiroEx2L6, jacobiPineiroEx2H6, jacobiPineiroEx2U6⟩,
    isGaussBorel_jacobiPineiroEx2MomentMatrix_semiInfTrunc_five, ?_⟩
  rintro ⟨L', d', U'⟩ h'
  obtain ⟨rfl, rfl, rfl⟩ := h'.unique isGaussBorel_jacobiPineiroEx2MomentMatrix_semiInfTrunc_five
  rfl

/-- Under `polyMatrixIntegral`, `jacobiPineiroEx2PolyB6` and `jacobiPineiroEx2PolyA6` satisfy the
`6 × 6` biorthogonality identity `I₆`. -/
theorem jacobiPineiroEx2_polyMatrixIntegral_biorthogonality :
    polyMatrixIntegral (closure bivariateTriangle) jacobiPineiroEx2SignedMeasure
      jacobiPineiroEx2PolyB6 jacobiPineiroEx2PolyA6 = 1 := by
  rw [← jacobiPineiroEx2_biorthogonality_closure]
  ext m n
  simp only [polyMatrixIntegral_apply, Matrix.of_apply, signedIntegral_def, evalBiv_def,
    jacobiPineiroEx2SignedMeasure_apply]

/-- Truncated right monomial orthogonality matrix for `jacobiPineiroEx2PolyB6`. -/
theorem jacobiPineiroEx2_polyMatrixIntegral_B6_monomial :
    polyMatrixIntegral (closure bivariateTriangle) jacobiPineiroEx2SignedMeasure
        jacobiPineiroEx2PolyB6
        (Matrix.of fun (c : Fin 6) (a : Fin 2) ↦ monomialMatrix 2 c.1 a)ᵀ =
      Matrix.diagonal jacobiPineiroEx2H6 * jacobiPineiroEx2U6 := by
  rw [jacobiPineiroEx2PolyB6_def]
  exact polyMatrixIntegral_truncB_monomial
    (jacobiPineiroEx2MomentMatrix_def ▸ isGaussBorel_jacobiPineiroEx2MomentMatrix_semiInfTrunc_five)

/-- Truncated left monomial orthogonality matrix for `jacobiPineiroEx2PolyA6`. -/
theorem jacobiPineiroEx2_polyMatrixIntegral_monomial_A6 :
    polyMatrixIntegral (closure bivariateTriangle) jacobiPineiroEx2SignedMeasure
        (Matrix.of fun (r : Fin 6) (b : Fin 2) ↦ monomialMatrix 2 r.1 b)
        jacobiPineiroEx2PolyA6 =
      jacobiPineiroEx2L6 := by
  rw [jacobiPineiroEx2PolyA6_def]
  exact polyMatrixIntegral_monomial_truncA
    (jacobiPineiroEx2MomentMatrix_def ▸ isGaussBorel_jacobiPineiroEx2MomentMatrix_semiInfTrunc_five)

/-- Unconditional finite mixed orthogonality of `jacobiPineiroEx2PolyB6` (`m : Fin 6`,
`K * 2 + a < m`). -/
theorem jacobiPineiroEx2PolyB6_mixed_orthogonality {m : Fin 6} {K k l : ℕ}
    (hK : GrlexRel K k l) (a : Fin 2) (hKm : K * 2 + (a : ℕ) < m.1) :
    ∑ b : Fin 2, ∫ x in bivariateTriangle,
      evalBiv x (jacobiPineiroEx2PolyB6 m b) * (x.1 ^ (k - l) * x.2 ^ l) *
        jacobiPineiroDensity 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] x b a = 0 := by
  have h0 := truncB_mixed_orthogonality isGaussBorel_jacobiPineiroEx2Moment6.isUpperUnitriangular
    jacobiPineiroEx2_polyMatrixIntegral_B6_monomial hK a hKm
  simpa only [jacobiPineiroEx2SignedMeasure_apply,
    signedIntegral_closure_jacobiPineiroSignedMeasureMatrix] using h0

/-- Unconditional finite mixed orthogonality of `jacobiPineiroEx2PolyA6` (`n : Fin 6`,
`K * 2 + b < n`). -/
theorem jacobiPineiroEx2PolyA6_mixed_orthogonality {n : Fin 6} {K k l : ℕ}
    (hK : GrlexRel K k l) (b : Fin 2) (hKn : K * 2 + (b : ℕ) < n.1) :
    ∑ a : Fin 2, ∫ x in bivariateTriangle,
      x.1 ^ (k - l) * x.2 ^ l * evalBiv x (jacobiPineiroEx2PolyA6 a n) *
        jacobiPineiroDensity 0 ![0, 1 / 2] ![0, 1] ![1, 1 / 2] ![1, 1 / 2] x b a = 0 := by
  have h0 := truncA_mixed_orthogonality isGaussBorel_jacobiPineiroEx2Moment6.isUnitLowerTriangular
    jacobiPineiroEx2_polyMatrixIntegral_monomial_A6 hK b hKn
  simpa only [jacobiPineiroEx2SignedMeasure_apply,
    signedIntegral_closure_jacobiPineiroSignedMeasureMatrix] using h0

/-- Any semi-infinite Gauss–Borel factorization `(S, h, Sbar)` of `jacobiPineiroEx2MomentMatrix`
agrees on its `6 × 6` leading truncation with `jacobiPineiroEx2L6`, `jacobiPineiroEx2H6`, and
`jacobiPineiroEx2U6`. -/
theorem jacobiPineiroEx2_semiInfTrunc_factors_of_isSemiInfGaussBorel
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : jacobiPineiroEx2MomentMatrix.IsSemiInfGaussBorel S h Sbar) :
    S.semiInfTrunc 5 = jacobiPineiroEx2L6⁻¹ ∧
      (∀ i : Fin 6, h i.1 = jacobiPineiroEx2H6 i) ∧
      (Sbar.semiInfTrunc 5)ᵀ = jacobiPineiroEx2U6⁻¹ :=
  semiInfTrunc_factors_of_isSemiInfGaussBorel 5 hGB
    isGaussBorel_jacobiPineiroEx2MomentMatrix_semiInfTrunc_five

/-- Bridge equating the first `6` rows of `polyBMonic 2 S` to `jacobiPineiroEx2PolyB6` for any
semi-infinite Gauss–Borel factorization `(S, h, Sbar)` of `jacobiPineiroEx2MomentMatrix`. -/
theorem jacobiPineiroEx2PolyB6_eq_polyBMonic_of_isSemiInfGaussBorel
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : jacobiPineiroEx2MomentMatrix.IsSemiInfGaussBorel S h Sbar)
    (m : Fin 6) (b : Fin 2) :
    polyBMonic 2 S m.1 b = jacobiPineiroEx2PolyB6 m b := by
  rw [jacobiPineiroEx2PolyB6_def]
  exact polyBMonic_eq_truncB_of_isSemiInfGaussBorel hGB.isUnitLowerTriangular_left
    (jacobiPineiroEx2_semiInfTrunc_factors_of_isSemiInfGaussBorel hGB).1 m b

/-- Bridge equating the first `6` columns of `polyANorm 2 Sbar h` to `jacobiPineiroEx2PolyA6` for
any semi-infinite Gauss–Borel factorization `(S, h, Sbar)` of `jacobiPineiroEx2MomentMatrix`. -/
theorem jacobiPineiroEx2PolyA6_eq_polyANorm_of_isSemiInfGaussBorel
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : jacobiPineiroEx2MomentMatrix.IsSemiInfGaussBorel S h Sbar)
    (a : Fin 2) (n : Fin 6) :
    polyANorm 2 Sbar h a n.1 = jacobiPineiroEx2PolyA6 a n := by
  obtain ⟨-, hd, hSb⟩ := jacobiPineiroEx2_semiInfTrunc_factors_of_isSemiInfGaussBorel hGB
  rw [jacobiPineiroEx2PolyA6_def]
  exact polyANorm_eq_truncA_of_isSemiInfGaussBorel hGB.isUnitLowerTriangular_right hSb hd a n

/-- Block-level identification of `polyBMonicBlock 2 S` at `(0, 0), (1, 0), (1, 1)` with
`B_{(0, 0)}, B_{(1, 0)}, B_{(1, 1)}` from `JacobiPineiroMatrixCase`. -/
theorem jacobiPineiroEx2_polyBMonicBlock_eq_of_isSemiInfGaussBorel
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : jacobiPineiroEx2MomentMatrix.IsSemiInfGaussBorel S h Sbar) :
    polyBMonicBlock 2 S 0 0 = jacobiPineiroEx2PolyB00 ∧
      polyBMonicBlock 2 S 1 0 = jacobiPineiroEx2PolyB10 ∧
      polyBMonicBlock 2 S 1 1 = jacobiPineiroEx2PolyB11 := by
  have hB := jacobiPineiroEx2PolyB6_eq_polyBMonic_of_isSemiInfGaussBorel hGB
  refine ⟨?_, ?_, ?_⟩
  · rw [← jacobiPineiroEx2PolyB6_block0_eq_B00]; ext r b
    simp only [polyBMonicBlock_apply, triNum_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
      Matrix.of_apply, ← hB (Fin.castLE (by decide) r) b, Fin.val_castLE]
  · ext r b
    rw [polyBMonicBlock_apply, triNum_one, Nat.add_zero, Nat.one_mul, jacobiPineiroEx2PolyB10_apply,
      ← hB ⟨2 + r.1, by omega⟩ b]
  · ext r b
    rw [polyBMonicBlock_apply, triNum_one, jacobiPineiroEx2PolyB11_apply,
      ← hB ⟨4 + r.1, by omega⟩ b]

/-- Block-level identification of `polyANormBlock 2 Sbar h` at `(0, 0), (1, 0), (1, 1)` with
`A_{(0, 0)}, A_{(1, 0)}, A_{(1, 1)}` from `JacobiPineiroMatrixCase`. -/
theorem jacobiPineiroEx2_polyANormBlock_eq_of_isSemiInfGaussBorel
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : jacobiPineiroEx2MomentMatrix.IsSemiInfGaussBorel S h Sbar) :
    polyANormBlock 2 Sbar h 0 0 = jacobiPineiroEx2PolyA00 ∧
      polyANormBlock 2 Sbar h 1 0 = jacobiPineiroEx2PolyA10 ∧
      polyANormBlock 2 Sbar h 1 1 = jacobiPineiroEx2PolyA11 := by
  have hA := jacobiPineiroEx2PolyA6_eq_polyANorm_of_isSemiInfGaussBorel hGB
  refine ⟨?_, ?_, ?_⟩
  · rw [← jacobiPineiroEx2PolyA6_block0_eq_A00]; ext a c
    simp only [polyANormBlock_apply, triNum_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
      Matrix.of_apply, ← hA a (Fin.castLE (by decide) c), Fin.val_castLE]
  · ext a c
    rw [polyANormBlock_apply, triNum_one, Nat.add_zero, Nat.one_mul, jacobiPineiroEx2PolyA10_apply,
      ← hA a ⟨2 + c.1, by omega⟩]
  · ext a c
    rw [polyANormBlock_apply, triNum_one, jacobiPineiroEx2PolyA11_apply,
      ← hA a ⟨4 + c.1, by omega⟩]

/-! ### 4. All-`n` Joint Nonsymmetric Witness on `closure bivariateTriangle` -/

/-- Uniform Jacobi–Piñeiro Borel measure on `bivariateTriangle` (`α = 0`, `γq = ![0, 0]`,
`βq = ![0, 0]`, `γp = ![0, 0]`, `βp = ![0, 0]`, entry `(0, 0)`). -/
noncomputable def jacobiPineiroUniformMeasure : Measure (ℝ × ℝ) :=
  jacobiPineiroMeasure 0 ![0, 0] ![0, 0] ![0, 0] ![0, 0] 0 0

/-- Definitional unfolding of `jacobiPineiroUniformMeasure`. -/
theorem jacobiPineiroUniformMeasure_def :
    jacobiPineiroUniformMeasure =
      jacobiPineiroMeasure 0 ![0, 0] ![0, 0] ![0, 0] ![0, 0] 0 0 := by rfl

/-- `jacobiPineiroUniformMeasure` coincides with two-dimensional Lebesgue measure restricted to
`bivariateTriangle`. -/
theorem jacobiPineiroUniformMeasure_eq_restrict :
    jacobiPineiroUniformMeasure = volume.restrict bivariateTriangle := by
  rw [jacobiPineiroUniformMeasure_def, jacobiPineiroMeasure_def]
  have h1 : (fun x : ℝ × ℝ ↦ ENNReal.ofReal
      (jacobiPineiroDensity 0 ![0, 0] ![0, 0] ![0, 0] ![0, 0] x 0 0)) = 1 := by
    ext x; simp [jacobiPineiroDensity_apply, Real.rpow_zero]
  rw [h1, withDensity_one]

/-- `jacobiPineiroUniformMeasure` is a finite positive Borel measure on `ℝ × ℝ`. -/
theorem isFiniteMeasure_jacobiPineiroUniformMeasure :
    IsFiniteMeasure jacobiPineiroUniformMeasure :=
  isFiniteMeasure_jacobiPineiroMeasure (by norm_num)
    (fun b a ↦ by fin_cases b <;> fin_cases a <;> norm_num)
    (fun b a ↦ by fin_cases b <;> fin_cases a <;> norm_num) 0 0

/-- Mass of `bivariateTriangle` under `jacobiPineiroUniformMeasure` equals `1 / 2`. -/
theorem jacobiPineiroUniformMeasure_real_bivariateTriangle :
    jacobiPineiroUniformMeasure.real bivariateTriangle = 1 / 2 := by
  have h1 : (∫ _x in bivariateTriangle, (1 : ℝ)) = 1 / 2 := by
    have h := integral_bivariateTriangle_rpow (u := 0) (v := 0) (w := 0)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [Real.rpow_zero, mul_one, zero_add] at h
    rw [h]
    norm_num [Real.Gamma_one, show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial 2]
  rw [jacobiPineiroUniformMeasure_eq_restrict]
  simpa [measureReal_def, setIntegral_const] using h1

/-- Constant `2 × 2` nonnegative weight matrix `![![4, 1], ![2, 4]]` scaling
`jacobiPineiroUniformMeasure`. -/
def jacobiPineiroNonsymmWeights : Fin 2 → Fin 2 → ℝ≥0 :=
  ![![(4 : ℝ≥0), 1], ![2, 4]]

/-- Definitional unfolding of `jacobiPineiroNonsymmWeights`. -/
theorem jacobiPineiroNonsymmWeights_def :
    jacobiPineiroNonsymmWeights = ![![(4 : ℝ≥0), 1], ![2, 4]] := by rfl

/-- Entrywise formula for `jacobiPineiroNonsymmWeights`. -/
@[simp, grind =] theorem jacobiPineiroNonsymmWeights_apply (b a : Fin 2) :
    jacobiPineiroNonsymmWeights b a = ![![(4 : ℝ≥0), 1], ![2, 4]] b a := by rfl

/-- Nonsymmetric `2 × 2` signed Borel measure matrix on `closure bivariateTriangle`, obtained by
scaling `jacobiPineiroUniformMeasure` by `![![(4 : ℝ≥0), 1], ![2, 4]]`. -/
noncomputable def jacobiPineiroNonsymmSignedMeasure :
    Matrix (Fin 2) (Fin 2) (SignedMeasure (ℝ × ℝ)) :=
  @Matrix.of (Fin 2) (Fin 2) (SignedMeasure (ℝ × ℝ)) fun b a ↦
    @Measure.toSignedMeasure (ℝ × ℝ) _
      (jacobiPineiroNonsymmWeights b a • jacobiPineiroUniformMeasure)
      (@MeasureTheory.isFiniteMeasureSMulNNReal _ _ _ isFiniteMeasure_jacobiPineiroUniformMeasure _)

/-- Definitional unfolding of `jacobiPineiroNonsymmSignedMeasure`. -/
theorem jacobiPineiroNonsymmSignedMeasure_def :
    jacobiPineiroNonsymmSignedMeasure =
      Matrix.of fun b a ↦
        @Measure.toSignedMeasure (ℝ × ℝ) _
          (jacobiPineiroNonsymmWeights b a • jacobiPineiroUniformMeasure)
          (@MeasureTheory.isFiniteMeasureSMulNNReal _ _ _
            isFiniteMeasure_jacobiPineiroUniformMeasure _) := by rfl

/-- Entrywise formula for `jacobiPineiroNonsymmSignedMeasure`. -/
@[simp, grind =] theorem jacobiPineiroNonsymmSignedMeasure_apply (b a : Fin 2) :
    jacobiPineiroNonsymmSignedMeasure b a =
      @Measure.toSignedMeasure (ℝ × ℝ) _
        (jacobiPineiroNonsymmWeights b a • jacobiPineiroUniformMeasure)
        (@MeasureTheory.isFiniteMeasureSMulNNReal _ _ _
          isFiniteMeasure_jacobiPineiroUniformMeasure _) := by rfl

private lemma toJordanDecomposition_measure_toSignedMeasure (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ := by
  apply SignedMeasure.toJordanDecomposition_eq
  simp [JordanDecomposition.toSignedMeasure]

/-- Every entry `(b, a)` of `jacobiPineiroNonsymmSignedMeasure` has zero negative part and
positive part `(jacobiPineiroNonsymmWeights b a) • jacobiPineiroUniformMeasure`. -/
theorem jordanDecomposition_jacobiPineiroNonsymmSignedMeasure (b a : Fin 2) :
    (jacobiPineiroNonsymmSignedMeasure b a).toJordanDecomposition.posPart =
        jacobiPineiroNonsymmWeights b a • jacobiPineiroUniformMeasure ∧
      (jacobiPineiroNonsymmSignedMeasure b a).toJordanDecomposition.negPart = 0 := by
  have _hfin : IsFiniteMeasure jacobiPineiroUniformMeasure :=
    isFiniteMeasure_jacobiPineiroUniformMeasure
  rw [jacobiPineiroNonsymmSignedMeasure_apply]
  change (jacobiPineiroNonsymmWeights b a •
      jacobiPineiroUniformMeasure).toSignedMeasure.toJordanDecomposition.posPart = _ ∧
    (jacobiPineiroNonsymmWeights b a •
      jacobiPineiroUniformMeasure).toSignedMeasure.toJordanDecomposition.negPart = 0
  rw [toJordanDecomposition_measure_toSignedMeasure]
  exact ⟨rfl, rfl⟩

/-- Signed integration over `closure bivariateTriangle` against `jacobiPineiroNonsymmSignedMeasure`
scales the Lebesgue integral over `bivariateTriangle` by `jacobiPineiroNonsymmWeights b a`. -/
theorem signedIntegral_closure_jacobiPineiroNonsymmSignedMeasure (f : ℝ × ℝ → ℝ)
    (b a : Fin 2) :
    signedIntegral (closure bivariateTriangle) (jacobiPineiroNonsymmSignedMeasure b a) f =
      (jacobiPineiroNonsymmWeights b a : ℝ) * ∫ x in bivariateTriangle, f x := by
  obtain ⟨hpos, hneg⟩ := jordanDecomposition_jacobiPineiroNonsymmSignedMeasure b a
  rw [signedIntegral_def, hpos, hneg, Measure.restrict_zero, integral_zero_measure, sub_zero,
    Measure.restrict_smul, jacobiPineiroUniformMeasure_def,
    jacobiPineiroMeasure_restrict_closure_bivariateTriangle,
    ← jacobiPineiroUniformMeasure_def, jacobiPineiroUniformMeasure_eq_restrict,
    integral_smul_nnreal_measure]
  rfl

/-- The off-diagonal Borel measures `μ 0 1` and `μ 1 0` of `jacobiPineiroNonsymmSignedMeasure` are
distinct (`(μ 0 1) bivariateTriangle = 1 / 2 ≠ 1 = (μ 1 0) bivariateTriangle`). -/
theorem jacobiPineiroNonsymmSignedMeasure_zero_one_ne_one_zero :
    jacobiPineiroNonsymmSignedMeasure 0 1 ≠ jacobiPineiroNonsymmSignedMeasure 1 0 := by
  have _hfin : IsFiniteMeasure jacobiPineiroUniformMeasure :=
    isFiniteMeasure_jacobiPineiroUniformMeasure
  intro hEq
  have hval := congrArg (fun m : SignedMeasure (ℝ × ℝ) ↦ m bivariateTriangle) hEq
  simp only [jacobiPineiroNonsymmSignedMeasure_apply] at hval
  change (jacobiPineiroNonsymmWeights 0 1 • jacobiPineiroUniformMeasure).toSignedMeasure
      bivariateTriangle =
    (jacobiPineiroNonsymmWeights 1 0 • jacobiPineiroUniformMeasure).toSignedMeasure
      bivariateTriangle at hval
  rw [Measure.toSignedMeasure_apply_measurable measurableSet_bivariateTriangle,
    Measure.toSignedMeasure_apply_measurable measurableSet_bivariateTriangle,
    measureReal_def, measureReal_def, smul_apply, smul_apply, ENNReal.toReal_smul,
    ENNReal.toReal_smul, ← measureReal_def, jacobiPineiroUniformMeasure_real_bivariateTriangle]
    at hval
  norm_num [jacobiPineiroNonsymmWeights_apply, NNReal.smul_def] at hval

/-- Semi-infinite moment matrix `momentMatrix 2 2 (closure bivariateTriangle) μ` of the
nonsymmetric `2 × 2` Borel measure matrix `jacobiPineiroNonsymmSignedMeasure`. -/
noncomputable def jacobiPineiroNonsymmMomentMatrix : Matrix ℕ ℕ ℝ :=
  momentMatrix 2 2 (closure bivariateTriangle) jacobiPineiroNonsymmSignedMeasure

/-- Definitional unfolding of `jacobiPineiroNonsymmMomentMatrix`. -/
theorem jacobiPineiroNonsymmMomentMatrix_def :
    jacobiPineiroNonsymmMomentMatrix =
      momentMatrix 2 2 (closure bivariateTriangle) jacobiPineiroNonsymmSignedMeasure := by rfl

/-- Entrywise formula for `jacobiPineiroNonsymmMomentMatrix`. -/
@[simp, grind =] theorem jacobiPineiroNonsymmMomentMatrix_apply (m n : ℕ) :
    jacobiPineiroNonsymmMomentMatrix m n =
      momentMatrix 2 2 (closure bivariateTriangle) jacobiPineiroNonsymmSignedMeasure m n := by rfl

private noncomputable def nonsymmLinCombPoly {n : ℕ} (v : Fin (n + 1) → ℝ) (b : Fin 2) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ r : Fin (n + 1), MvPolynomial.C (v r) * monomialMatrix 2 r.1 b

private lemma evalBiv_nonsymmLinCombPoly {n : ℕ} (v : Fin (n + 1) → ℝ) (b : Fin 2)
    (x : ℝ × ℝ) :
    evalBiv x (nonsymmLinCombPoly v b) =
      ∑ r : Fin (n + 1), v r * evalBiv x (monomialMatrix 2 r.1 b) := by
  simp only [nonsymmLinCombPoly, evalBiv_finset_sum, evalBiv_mul, evalBiv_C]

private lemma integrableOn_bivariateTriangle_evalBiv (P : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x : ℝ × ℝ ↦ evalBiv x P) bivariateTriangle volume :=
  ((continuous_evalBiv P).continuousOn.integrableOn_compact
    isCompact_closure_bivariateTriangle).mono_set subset_closure

private lemma integrableOn_bivariateTriangle_sq_evalBiv (P : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x : ℝ × ℝ ↦ evalBiv x P ^ 2) bivariateTriangle volume := by
  have hfun : (fun x : ℝ × ℝ ↦ evalBiv x P ^ 2) = fun x ↦ evalBiv x (P ^ 2) := by
    ext x; rw [evalBiv_pow]
  rw [hfun]
  exact integrableOn_bivariateTriangle_evalBiv (P ^ 2)

/-- Exact integral identity for the quadratic form of `jacobiPineiroNonsymmMomentMatrix.semiInfTrunc
n`: `v ⬝ᵥ (M^{[n+1]} *ᵥ v) = ∫ x in bivariateTriangle, 4 P₀(x)² + 3 P₀(x) P₁(x) + 4 P₁(x)²`. -/
theorem jacobiPineiroNonsymmMomentMatrix_quadForm_eq (n : ℕ) (v : Fin (n + 1) → ℝ) :
    let P₀ : MvPolynomial (Fin 2) ℝ :=
      ∑ r : Fin (n + 1), MvPolynomial.C (v r) * monomialMatrix 2 r.1 0
    let P₁ : MvPolynomial (Fin 2) ℝ :=
      ∑ r : Fin (n + 1), MvPolynomial.C (v r) * monomialMatrix 2 r.1 1
    v ⬝ᵥ ((jacobiPineiroNonsymmMomentMatrix.semiInfTrunc n) *ᵥ v) =
      ∫ x in bivariateTriangle,
        (4 * evalBiv x P₀ ^ 2 + 3 * evalBiv x P₀ * evalBiv x P₁ + 4 * evalBiv x P₁ ^ 2) := by
  let F (r c : Fin (n + 1)) (b a : Fin 2) (x : ℝ × ℝ) : ℝ :=
    (jacobiPineiroNonsymmWeights b a : ℝ) *
      ((v r * evalBiv x (monomialMatrix 2 r.1 b)) *
        (v c * evalBiv x (monomialMatrix 2 c.1 a)))
  have hint : ∀ (r c : Fin (n + 1)) (b a : Fin 2),
      IntegrableOn (F r c b a) bivariateTriangle volume := fun r c b a ↦ by
    have hfun : F r c b a = fun x ↦
        evalBiv x (MvPolynomial.C ((jacobiPineiroNonsymmWeights b a : ℝ) * (v r * v c)) *
          (monomialMatrix 2 r.1 b * monomialMatrix 2 c.1 a)) := by
      ext x; simp only [F, evalBiv_mul, evalBiv_C]; ring
    rw [hfun]
    exact integrableOn_bivariateTriangle_evalBiv _
  have hterm : ∀ (r c : Fin (n + 1)) (b a : Fin 2),
      v r * ((jacobiPineiroNonsymmWeights b a : ℝ) * ∫ x in bivariateTriangle,
          evalBiv x (monomialMatrix 2 r.1 b) * evalBiv x (monomialMatrix 2 c.1 a)) * v c =
        ∫ x in bivariateTriangle, F r c b a x := fun r c b a ↦ by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_bivariateTriangle fun x _ ↦ ?_
    simp only [F]; ring
  have hsum_rc : ∀ r c : Fin (n + 1),
      v r * ((∑ b : Fin 2, ∑ a : Fin 2, (jacobiPineiroNonsymmWeights b a : ℝ) *
          ∫ x in bivariateTriangle,
            evalBiv x (monomialMatrix 2 r.1 b) * evalBiv x (monomialMatrix 2 c.1 a)) * v c) =
        ∑ b : Fin 2, ∑ a : Fin 2, ∫ x in bivariateTriangle, F r c b a x := fun r c ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc]
    exact hterm r c b a
  have hLHS :
      v ⬝ᵥ ((jacobiPineiroNonsymmMomentMatrix.semiInfTrunc n) *ᵥ v) =
        ∫ x in bivariateTriangle,
          ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), ∑ b : Fin 2, ∑ a : Fin 2, F r c b a x := by
    simp only [dotProduct, Matrix.mulVec, Matrix.semiInfTrunc_apply,
      jacobiPineiroNonsymmMomentMatrix_apply, momentMatrix_apply,
      signedIntegral_closure_jacobiPineiroNonsymmSignedMeasure, Finset.mul_sum, hsum_rc]
    symm
    rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun c _ ↦
      integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦ hint r c b a]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun a _ ↦ hint r c b a]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦ hint r c b a]
    exact Finset.sum_congr rfl fun b _ ↦ integral_finsetSum _ fun a _ ↦ hint r c b a
  rw [hLHS]
  refine setIntegral_congr_fun measurableSet_bivariateTriangle fun x _ ↦ ?_
  have hexp : ∀ b a : Fin 2,
      (jacobiPineiroNonsymmWeights b a : ℝ) *
          (evalBiv x (nonsymmLinCombPoly v b) * evalBiv x (nonsymmLinCombPoly v a)) =
        ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), F r c b a x := fun b a ↦ by
    rw [evalBiv_nonsymmLinCombPoly, evalBiv_nonsymmLinCombPoly, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hswap : (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), ∑ b : Fin 2, ∑ a : Fin 2, F r c b a x) =
      ∑ b : Fin 2, ∑ a : Fin 2, ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), F r c b a x := by
    calc (∑ r : Fin (n + 1), ∑ c : Fin (n + 1), ∑ b : Fin 2, ∑ a : Fin 2, F r c b a x)
        = ∑ r : Fin (n + 1), ∑ b : Fin 2, ∑ c : Fin (n + 1), ∑ a : Fin 2, F r c b a x :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b : Fin 2, ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), ∑ a : Fin 2, F r c b a x :=
          Finset.sum_comm
      _ = ∑ b : Fin 2, ∑ r : Fin (n + 1), ∑ a : Fin 2, ∑ c : Fin (n + 1), F r c b a x :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b : Fin 2, ∑ a : Fin 2, ∑ r : Fin (n + 1), ∑ c : Fin (n + 1), F r c b a x :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have htwo : (∑ b : Fin 2, ∑ a : Fin 2,
      (jacobiPineiroNonsymmWeights b a : ℝ) *
        (evalBiv x (nonsymmLinCombPoly v b) * evalBiv x (nonsymmLinCombPoly v a))) =
      4 * evalBiv x (nonsymmLinCombPoly v 0) ^ 2 +
        3 * evalBiv x (nonsymmLinCombPoly v 0) * evalBiv x (nonsymmLinCombPoly v 1) +
        4 * evalBiv x (nonsymmLinCombPoly v 1) ^ 2 := by
    simp only [Fin.sum_univ_two, jacobiPineiroNonsymmWeights_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, NNReal.coe_ofNat, NNReal.coe_one]
    ring
  change _ = 4 * evalBiv x (nonsymmLinCombPoly v 0) ^ 2 +
      3 * evalBiv x (nonsymmLinCombPoly v 0) * evalBiv x (nonsymmLinCombPoly v 1) +
      4 * evalBiv x (nonsymmLinCombPoly v 1) ^ 2
  rw [← htwo]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ (hexp b a).symm

/-- Coercive `5 / 2` lower bound on the quadratic form of
`jacobiPineiroNonsymmMomentMatrix.semiInfTrunc n` via
`4 u² + 3 u v + 4 v² = (3 / 2)(u + v)² + (5 / 2)(u² + v²)`. -/
theorem jacobiPineiroNonsymmMomentMatrix_quadForm_ge (n : ℕ) (v : Fin (n + 1) → ℝ) :
    let P₀ : MvPolynomial (Fin 2) ℝ :=
      ∑ r : Fin (n + 1), MvPolynomial.C (v r) * monomialMatrix 2 r.1 0
    let P₁ : MvPolynomial (Fin 2) ℝ :=
      ∑ r : Fin (n + 1), MvPolynomial.C (v r) * monomialMatrix 2 r.1 1
    (5 / 2 : ℝ) * ∫ x in bivariateTriangle, (evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2) ≤
      v ⬝ᵥ ((jacobiPineiroNonsymmMomentMatrix.semiInfTrunc n) *ᵥ v) := by
  dsimp only
  let P₀ := nonsymmLinCombPoly v 0
  let P₁ := nonsymmLinCombPoly v 1
  rw [jacobiPineiroNonsymmMomentMatrix_quadForm_eq n v, ← integral_const_mul]
  have hint_lhs : IntegrableOn (fun x : ℝ × ℝ ↦
      (5 / 2 : ℝ) * (evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2)) bivariateTriangle volume :=
    ((integrableOn_bivariateTriangle_sq_evalBiv P₀).add
      (integrableOn_bivariateTriangle_sq_evalBiv P₁)).const_mul _
  have hint_rhs : IntegrableOn (fun x : ℝ × ℝ ↦
      4 * evalBiv x P₀ ^ 2 + 3 * evalBiv x P₀ * evalBiv x P₁ + 4 * evalBiv x P₁ ^ 2)
      bivariateTriangle volume := by
    have hfun : (fun x : ℝ × ℝ ↦
        4 * evalBiv x P₀ ^ 2 + 3 * evalBiv x P₀ * evalBiv x P₁ + 4 * evalBiv x P₁ ^ 2) =
        fun x ↦ evalBiv x (MvPolynomial.C 4 * P₀ ^ 2 +
          MvPolynomial.C 3 * P₀ * P₁ + MvPolynomial.C 4 * P₁ ^ 2) := by
      ext x; simp only [evalBiv_add, evalBiv_mul, evalBiv_pow, evalBiv_C]
    rw [hfun]
    exact integrableOn_bivariateTriangle_evalBiv _
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_bivariateTriangle fun x _ ↦ ?_
  change (5 / 2 : ℝ) * (evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2) ≤
    4 * evalBiv x P₀ ^ 2 + 3 * evalBiv x P₀ * evalBiv x P₁ + 4 * evalBiv x P₁ ^ 2
  linarith [sq_nonneg (evalBiv x P₀ + evalBiv x P₁)]

private lemma mvPolynomial_eq_zero_of_evalBiv_eq_zero_on_bivariateTriangle
    {P : MvPolynomial (Fin 2) ℝ} (hP : ∀ x ∈ bivariateTriangle, evalBiv x P = 0) : P = 0 := by
  let s : Fin 2 → Set ℝ := fun _ ↦ Ioo (0 : ℝ) (1 / 2)
  have hs : ∀ i : Fin 2, (s i).Infinite := fun _ ↦ Set.Ioo_infinite (by norm_num)
  refine MvPolynomial.funext_set s hs fun x hx ↦ ?_
  have hx0 : x 0 ∈ Ioo (0 : ℝ) (1 / 2) := hx 0 (Set.mem_univ 0)
  have hx1 : x 1 ∈ Ioo (0 : ℝ) (1 / 2) := hx 1 (Set.mem_univ 1)
  have hmem : (x 0, x 1) ∈ bivariateTriangle :=
    mem_bivariateTriangle_iff.mpr ⟨hx0.1, hx1.1, by linarith [hx0.2, hx1.2]⟩
  have hvec : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  have h0 := hP (x 0, x 1) hmem
  rw [evalBiv_def, hvec] at h0
  simpa only [map_zero] using h0

private lemma coeff_nonsymmLinCombPoly {n : ℕ} (v : Fin (n + 1) → ℝ) (b : Fin 2) (K : ℕ) :
    (nonsymmLinCombPoly v b).coeff (grlexMonomialExp K) =
      if h : K * 2 + (b : ℕ) < n + 1 then v ⟨K * 2 + (b : ℕ), h⟩ else 0 := by
  rw [nonsymmLinCombPoly, MvPolynomial.coeff_sum]
  have hterm : ∀ r : Fin (n + 1),
      (MvPolynomial.C (v r) * monomialMatrix 2 r.1 b).coeff (grlexMonomialExp K) =
        if r.1 = K * 2 + (b : ℕ) then v r else 0 := fun r ↦ by
    rw [monomialMatrix_apply]
    split_ifs with hmod hr hr
    · rw [C_mul_X_pow_mul_X_pow, ← grlexMonomialExp_def, MvPolynomial.coeff_monomial,
        show r.1 / 2 = K by omega]
      simp
    · rw [C_mul_X_pow_mul_X_pow, ← grlexMonomialExp_def, MvPolynomial.coeff_monomial]
      refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
      have hdiv : r.1 / 2 = K := by
        simpa only [monomialGrlexPos_grlexMonomialExp] using congr_arg monomialGrlexPos heq
      omega
    · exfalso; exact hmod (by omega)
    · simp
  simp_rw [hterm]
  split_ifs with hlt
  · rw [Finset.sum_eq_single ⟨K * 2 + (b : ℕ), hlt⟩
      (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hr)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp
  · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hlt (h ▸ r.isLt))

/-- Strict positivity of the quadratic form `v ⬝ᵥ (M^{[n+1]} *ᵥ v)` for every nonzero vector
`v : Fin (n + 1) → ℝ`. -/
theorem jacobiPineiroNonsymmMomentMatrix_quadForm_pos_of_ne_zero (n : ℕ)
    {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ ((jacobiPineiroNonsymmMomentMatrix.semiInfTrunc n) *ᵥ v) := by
  let P₀ := nonsymmLinCombPoly v 0
  let P₁ := nonsymmLinCombPoly v 1
  have hge := jacobiPineiroNonsymmMomentMatrix_quadForm_ge n v
  change (5 / 2 : ℝ) * ∫ x in bivariateTriangle, (evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2) ≤ _ at hge
  have hint : IntegrableOn (fun x : ℝ × ℝ ↦ evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2)
      bivariateTriangle volume :=
    (integrableOn_bivariateTriangle_sq_evalBiv P₀).add
      (integrableOn_bivariateTriangle_sq_evalBiv P₁)
  have hnonneg : 0 ≤ ∫ x in bivariateTriangle, (evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2) :=
    setIntegral_nonneg measurableSet_bivariateTriangle fun x _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases eq_or_lt_of_le hnonneg with heq | hpos
  · exfalso
    have hae : (fun x : ℝ × ℝ ↦ evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2) =ᵐ[
        volume.restrict bivariateTriangle] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        hint).mp heq.symm
    let U : Set (ℝ × ℝ) :=
      bivariateTriangle ∩ {x : ℝ × ℝ | 0 < evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2}
    have hU_open : IsOpen U := isOpen_bivariateTriangle.inter
      (isOpen_lt continuous_const (((continuous_evalBiv P₀).pow 2).add
        ((continuous_evalBiv P₁).pow 2)))
    have hU_empty : U = ∅ := by
      by_contra hU_ne
      have hU_pos : 0 < volume U :=
        hU_open.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hU_ne)
      have hU_null : volume U = 0 := by
        have hsub : U ⊆ {x : ℝ × ℝ | evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2 ≠ 0} :=
          fun _ hx ↦ hx.2.ne'
        have hres : (volume.restrict bivariateTriangle) U = volume U := by
          rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr Set.inter_subset_left]
        rw [← hres]
        exact measure_mono_null hsub (ae_iff.mp hae)
      exact hU_pos.ne' hU_null
    have hvanish : ∀ x ∈ bivariateTriangle, evalBiv x P₀ = 0 ∧ evalBiv x P₁ = 0 := by
      intro x hx
      have hle0 : evalBiv x P₀ ^ 2 + evalBiv x P₁ ^ 2 ≤ 0 := by
        by_contra hlt
        have hxU : x ∈ U := ⟨hx, not_le.mp hlt⟩
        rw [hU_empty] at hxU
        exact hxU
      have h0 : evalBiv x P₀ ^ 2 = 0 := by
        linarith [sq_nonneg (evalBiv x P₀), sq_nonneg (evalBiv x P₁)]
      have h1 : evalBiv x P₁ ^ 2 = 0 := by
        linarith [sq_nonneg (evalBiv x P₀), sq_nonneg (evalBiv x P₁)]
      exact ⟨sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1⟩
    have hP₀ : P₀ = 0 := mvPolynomial_eq_zero_of_evalBiv_eq_zero_on_bivariateTriangle
      fun x hx ↦ (hvanish x hx).1
    have hP₁ : P₁ = 0 := mvPolynomial_eq_zero_of_evalBiv_eq_zero_on_bivariateTriangle
      fun x hx ↦ (hvanish x hx).2
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv
    let b₀ : Fin 2 := ⟨r₀.1 % 2, Nat.mod_lt _ (by decide)⟩
    have hc : (nonsymmLinCombPoly v b₀).coeff (grlexMonomialExp (r₀.1 / 2)) = 0 := by
      have hzero : nonsymmLinCombPoly v b₀ = 0 := by
        rcases Nat.mod_two_eq_zero_or_one r₀.1 with hmod0 | hmod1
        · rw [(Fin.ext hmod0 : b₀ = 0)]; exact hP₀
        · rw [(Fin.ext hmod1 : b₀ = 1)]; exact hP₁
      rw [hzero]
      rfl
    rw [coeff_nonsymmLinCombPoly] at hc
    have hmod : r₀.1 / 2 * 2 + (b₀ : ℕ) = r₀.1 := by dsimp only [b₀]; omega
    have hlt : r₀.1 / 2 * 2 + (b₀ : ℕ) < n + 1 := by omega
    simp only [hlt, ↓reduceDIte] at hc
    have hr_eq : (⟨r₀.1 / 2 * 2 + (b₀ : ℕ), hlt⟩ : Fin (n + 1)) = r₀ := Fin.ext hmod
    rw [hr_eq] at hc
    exact hr₀ hc
  · exact lt_of_lt_of_le (mul_pos (by norm_num) hpos) hge

/-- **All-`n` non-vanishing of leading principal minors**: every finite truncation
`jacobiPineiroNonsymmMomentMatrix.semiInfTrunc n` has nonzero determinant. -/
theorem det_semiInfTrunc_jacobiPineiroNonsymmMomentMatrix_ne_zero (n : ℕ) :
    (jacobiPineiroNonsymmMomentMatrix.semiInfTrunc n).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := jacobiPineiroNonsymmMomentMatrix_quadForm_pos_of_ne_zero n hv_ne
  rw [hv_mul, dotProduct_zero] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- **All-`n` unique semi-infinite Gauss–Borel factorization**: `jacobiPineiroNonsymmMomentMatrix`
admits a unique semi-infinite nonsymmetric Gauss–Borel factorization `(S, h, Sbar)`. -/
theorem existsUnique_isSemiInfGaussBorel_jacobiPineiroNonsymmMomentMatrix :
    ∃! f : Matrix ℕ ℕ ℝ × (ℕ → ℝ) × Matrix ℕ ℕ ℝ,
      jacobiPineiroNonsymmMomentMatrix.IsSemiInfGaussBorel f.1 f.2.1 f.2.2 :=
  (momentMatrix_existsUnique_isSemiInfGaussBorel_iff 2 2 (closure bivariateTriangle)
    jacobiPineiroNonsymmSignedMeasure).mpr
    det_semiInfTrunc_jacobiPineiroNonsymmMomentMatrix_ne_zero

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i; exacts [h0, h1, h2]⟩

private lemma sum_fin_three (f : Fin (2 + 1) → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma grlexEquiv_symm_zero_fst : (grlexEquiv.symm 0).1 = (0, 0) :=
  (grlexRel_iff_grlexEquiv_symm 0 0 0).mp ⟨le_rfl, rfl⟩

private lemma grlexEquiv_symm_one_fst : (grlexEquiv.symm 1).1 = (1, 0) :=
  (grlexRel_iff_grlexEquiv_symm 1 1 0).mp ⟨Nat.zero_le 1, rfl⟩

private lemma integral_bivariateTriangle_monomial (i j : ℕ) :
    (∫ x in bivariateTriangle, x.1 ^ i * x.2 ^ j) =
      (i.factorial : ℝ) * (j.factorial : ℝ) / ((i + j + 2).factorial : ℝ) := by
  have hi : (-1 : ℝ) < (i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hj : (-1 : ℝ) < (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := integral_bivariateTriangle_rpow hi hj (by norm_num : (-1 : ℝ) < 0)
  simp only [Real.rpow_natCast, Real.rpow_zero, mul_one, zero_add] at h
  rw [h, show (i : ℝ) + (j : ℝ) + 0 + 3 = ((i + j + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial i, Real.Gamma_nat_eq_factorial j, Real.Gamma_one,
    Real.Gamma_nat_eq_factorial (i + j + 2)]
  ring

/-- Explicit `3 × 3` matrix evaluation of `jacobiPineiroNonsymmMomentMatrix.semiInfTrunc 2`. -/
theorem jacobiPineiroNonsymmMomentMatrix_semiInfTrunc_two :
    jacobiPineiroNonsymmMomentMatrix.semiInfTrunc 2 =
      Matrix.of ![![(2 : ℝ), 1 / 2, 2 / 3], ![1, 2, 1 / 3], ![2 / 3, 1 / 6, 1 / 3]] := by
  have hblock (r c : Fin 3) :
      jacobiPineiroNonsymmMomentMatrix.semiInfTrunc 2 r c =
        (jacobiPineiroNonsymmWeights ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩
          ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ : ℝ) *
          ∫ x in bivariateTriangle,
            x.1 ^ (((grlexEquiv.symm (r.1 / 2)).1.1 - (grlexEquiv.symm (r.1 / 2)).1.2) +
              ((grlexEquiv.symm (c.1 / 2)).1.1 - (grlexEquiv.symm (c.1 / 2)).1.2)) *
              x.2 ^ ((grlexEquiv.symm (r.1 / 2)).1.2 + (grlexEquiv.symm (c.1 / 2)).1.2) := by
    rw [Matrix.semiInfTrunc_apply, jacobiPineiroNonsymmMomentMatrix_apply,
      momentMatrix_apply_eq_monomialMatrixEval]
    let br : Fin 2 := ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩
    let ac : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩
    have hv (k : ℕ) (i : Fin 2) (h : k % 2 ≠ (i : ℕ)) (x : ℝ × ℝ) :
        monomialMatrixEval 2 x k i = 0 := by
      rw [monomialMatrixEval_apply, monomialMatrix_apply,
        ite_eq_right_iff.mpr (fun hi ↦ False.elim (h hi)), map_zero]
    rw [Finset.sum_eq_single br (fun b _ hb ↦ Finset.sum_eq_zero fun a _ ↦ by
        have hzero : (fun x ↦ monomialMatrixEval 2 x r.1 b * monomialMatrixEval 2 x c.1 a) =
            fun _ ↦ 0 := by
          ext x; rw [hv r.1 b (fun hEq ↦ hb (Fin.ext hEq.symm)), zero_mul]
        rw [hzero, signedIntegral_zero_right]) (fun hbr ↦ absurd (Finset.mem_univ br) hbr),
      Finset.sum_eq_single ac (fun a _ ha ↦ by
        have hzero : (fun x ↦ monomialMatrixEval 2 x r.1 br * monomialMatrixEval 2 x c.1 a) =
            fun _ ↦ 0 := by
          ext x; rw [hv c.1 a (fun hEq ↦ ha (Fin.ext hEq.symm)), mul_zero]
        rw [hzero, signedIntegral_zero_right]) (fun hac ↦ absurd (Finset.mem_univ ac) hac),
      signedIntegral_closure_jacobiPineiroNonsymmSignedMeasure]
    congr 1
    refine setIntegral_congr_fun measurableSet_bivariateTriangle fun x _ ↦ ?_
    rw [monomialMatrixEval_apply, monomialMatrixEval_apply, monomialMatrix_apply,
      monomialMatrix_apply]
    simp only [br, ac, ↓reduceIte, map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_add]
    ring
  refine Matrix.ext (forall_fin_three.mpr ⟨?_, ?_, ?_⟩) <;>
    (rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (rw [hblock]
       simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.one_mod,
         show (1 : ℕ) / 2 = 0 by decide, show (2 : ℕ) % 2 = 0 by decide,
         show (2 : ℕ) / 2 = 1 by decide, grlexEquiv_symm_zero_fst, grlexEquiv_symm_one_fst,
         jacobiPineiroNonsymmWeights_apply, Matrix.of_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_two, integral_bivariateTriangle_monomial]
       norm_num))

/-- Explicit `3 × 3` Gauss–Borel factorization of `jacobiPineiroNonsymmMomentMatrix.semiInfTrunc 2`
with diagonal pivots `![2, 7 / 4, 1 / 9]`. -/
theorem isGaussBorel_jacobiPineiroNonsymm_semiInfTrunc_two :
    (jacobiPineiroNonsymmMomentMatrix.semiInfTrunc 2).IsGaussBorel
      (Matrix.of ![![(1 : ℝ), 0, 0], ![1 / 2, 1, 0], ![1 / 3, 0, 1]])
      ![(2 : ℝ), 7 / 4, 1 / 9]
      (Matrix.of ![![(1 : ℝ), 1 / 4, 1 / 3], ![0, 1, 0], ![0, 0, 1]]) := by
  rw [jacobiPineiroNonsymmMomentMatrix_semiInfTrunc_two, Matrix.isGaussBorel_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnitLowerTriangular_def]
    refine ⟨?_, forall_fin_three.mpr ⟨rfl, rfl, rfl⟩⟩
    change ∀ i j : Fin 3, i < j →
      Matrix.of ![![(1 : ℝ), 0, 0], ![1 / 2, 1, 0], ![1 / 3, 0, 1]] i j = 0
    rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (rw [forall_fin_three]; simp only [Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one,
        Fin.val_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; norm_num)
  · rw [Matrix.isUpperUnitriangular_def]
    refine ⟨?_, forall_fin_three.mpr ⟨rfl, rfl, rfl⟩⟩
    change ∀ i j : Fin 3, j < i →
      Matrix.of ![![(1 : ℝ), 1 / 4, 1 / 3], ![0, 1, 0], ![0, 0, 1]] i j = 0
    rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (rw [forall_fin_three]; simp only [Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one,
        Fin.val_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; norm_num)
  · rw [forall_fin_three]
    simp only [Fin.isValue, isUnit_iff_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  · refine Matrix.ext (forall_fin_three.mpr ⟨?_, ?_, ?_⟩) <;>
      (rw [forall_fin_three]; simp only [Fin.isValue, Matrix.mul_apply, sum_fin_three,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)

/-- Exact evaluation `nPlus 2 0 0 = 2` for the `q = 2`, `k = 0`, `n = 0` step-line shift. -/
@[simp] theorem nPlus_two_zero_zero : nPlus 2 0 0 = 2 := by
  rw [nPlus_def]
  simp [specialF_zero]

/-- **Joint all-`n` nonsymmetric non-vacuity witness on `closure bivariateTriangle`**:
`jacobiPineiroNonsymmMomentMatrix` admits a unique semi-infinite Gauss–Borel factorization
`(S, h, Sbar)` satisfying `M ≠ Mᵀ`, `S ≠ Sbar`, `h 0 = 2`, `h 1 = 7 / 4`, `h 2 = 1 / 9`,
`h 0 ≠ h 1`, `nPlus 2 0 0 = 2`, and `h 0 ≠ h (nPlus 2 0 0)`. -/
theorem existsUnique_nonsymm_isSemiInfGaussBorel_jacobiPineiroNonsymm :
    ∃! f : Matrix ℕ ℕ ℝ × (ℕ → ℝ) × Matrix ℕ ℕ ℝ,
      jacobiPineiroNonsymmMomentMatrix.IsSemiInfGaussBorel f.1 f.2.1 f.2.2 ∧
      jacobiPineiroNonsymmMomentMatrix ≠ jacobiPineiroNonsymmMomentMatrixᵀ ∧
      f.1 ≠ f.2.2 ∧
      f.2.1 0 = 2 ∧
      f.2.1 1 = 7 / 4 ∧
      f.2.1 2 = 1 / 9 ∧
      f.2.1 0 ≠ f.2.1 1 ∧
      nPlus 2 0 0 = 2 ∧
      f.2.1 0 ≠ f.2.1 (nPlus 2 0 0) := by
  obtain ⟨⟨S, h, Sbar⟩, hGB, huniq⟩ :=
    existsUnique_isSemiInfGaussBorel_jacobiPineiroNonsymmMomentMatrix
  have htrunc := (hGB.semiInfTrunc 2).unique isGaussBorel_jacobiPineiroNonsymm_semiInfTrunc_two
  have hh0 : h 0 = 2 := by simpa using congrFun htrunc.2.1 0
  have hh1 : h 1 = 7 / 4 := by simpa using congrFun htrunc.2.1 1
  have hh2 : h 2 = 1 / 9 := by simpa using congrFun htrunc.2.1 2
  have hM_ne : jacobiPineiroNonsymmMomentMatrix ≠ jacobiPineiroNonsymmMomentMatrixᵀ := by
    intro hsymm
    have h01 := congrFun (congrFun jacobiPineiroNonsymmMomentMatrix_semiInfTrunc_two 0) 1
    have h10 := congrFun (congrFun jacobiPineiroNonsymmMomentMatrix_semiInfTrunc_two 1) 0
    have heq01 : jacobiPineiroNonsymmMomentMatrix 0 1 = jacobiPineiroNonsymmMomentMatrix 1 0 :=
      congrFun (congrFun hsymm 0) 1
    simp only [Fin.isValue, Matrix.semiInfTrunc_apply, Fin.val_zero, Fin.val_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10 heq01
    linarith
  have hS_ne : S ≠ Sbar := fun heq ↦ hM_ne (hGB.isSymm_iff_eq.mpr heq).eq.symm
  refine ⟨⟨S, h, Sbar⟩, ⟨hGB, hM_ne, hS_ne, hh0, hh1, hh2, by linarith,
    nPlus_two_zero_zero, by rw [nPlus_two_zero_zero]; linarith⟩, ?_⟩
  rintro ⟨S', h', Sbar'⟩ ⟨hGB', -⟩
  exact huniq ⟨S', h', Sbar'⟩ hGB'

end Papers.arxiv_2507_17694
