module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Random Operator-Valued Kernels
   and Moment Dilations", arXiv:2508.10321, https://arxiv.org/abs/2508.10321v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Papers.arxiv_2508_10321.MomentDilation

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mean-Square von Neumann Inequality and Contraction Corollaries

This module formalizes Proposition 10 and Corollary 11 of Section 3 of James Tian,
*Random Operator-Valued Kernels and Moment Dilations* (`arXiv:2508.10321v1`):

* `Papers.arxiv_2508_10321.admitsMomentDilation_of_ae_norm_le_one` (**Proposition 10**,
  contraction sufficiency): if `‖A(·)‖ ≤ 1` almost surely, then `A` admits a moment dilation.
* `Papers.arxiv_2508_10321.norm_aeval_unitary_le_sSup_circle`: unitary von Neumann inequality
  `‖f(U)‖ ≤ sup_{|z| = 1} |f(z)|` via spectral radius of normal operators.
* `Papers.arxiv_2508_10321.meanSquare_vonNeumann_inequality` (**Proposition 10**, vector form):
  `𝔼[‖f(A) a‖^2] ≤ (sup_{|z| = 1} |f(z)|)^2 ‖a‖^2`.
* `Papers.arxiv_2508_10321.meanSquare_vonNeumann_operator_ineq` (**Proposition 10**, operator
  form): `𝔼[f(A)^* f(A)] ≤ (sup_{|z| = 1} |f(z)|)^2 I_H` in quadratic-form sense.
* `Papers.arxiv_2508_10321.integral_norm_sq_apply_le_of_admitsMomentDilation` and
  `Papers.arxiv_2508_10321.exists_integral_norm_sq_apply_le_not_admitsMomentDilation`
  (**Corollary 11**): the second-moment bound `𝔼[‖A a‖^2] ≤ ‖a‖^2` and an explicit probabilistic
  counterexample demonstrating that its converse fails.
-/

public section

namespace Papers.arxiv_2508_10321

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace

universe u v

section Proposition10AndCorollary11

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma integrable_finsetSum_vn {ℙ : Measure Ω} {ι : Type*}
    (S : Finset ι) {g : ι → Ω → ℂ} (hg : ∀ i ∈ S, Integrable (g i) ℙ) :
    Integrable (fun ω ↦ ∑ i ∈ S, g i ω) ℙ :=
  MeasureTheory.integrable_finsetSum S hg

private lemma integral_finsetSum_vn {ℙ : Measure Ω} {ι : Type*}
    (S : Finset ι) {g : ι → Ω → ℂ} (hg : ∀ i ∈ S, Integrable (g i) ℙ) :
    (∫ ω, ∑ i ∈ S, g i ω ∂ℙ) = ∑ i ∈ S, ∫ ω, g i ω ∂ℙ :=
  MeasureTheory.integral_finsetSum S hg

private lemma inner_self_complex_vn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K]

private lemma unitary_adjoint_comp_self_vn {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint ∘L
      U.toLinearIsometry.toContinuousLinearMap = 1 :=
  (isometry_iff_adjoint_comp_self U.toLinearIsometry.toContinuousLinearMap).1 U.isometry

private lemma unitary_self_comp_adjoint_vn {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) :
    U.toLinearIsometry.toContinuousLinearMap ∘L
      U.toLinearIsometry.toContinuousLinearMap.adjoint = 1 := by
  ext x
  have h1 := congrArg (fun f : 𝒦 →L[ℂ] 𝒦 ↦ f (U.symm x)) (unitary_adjoint_comp_self_vn U)
  simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply] at h1
  simp [h1]

private lemma inner_projection_eq_norm_sq_vn {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] {P : 𝒦 →L[ℂ] 𝒦}
    (hP_sa : IsSelfAdjoint P) (hP_idem : P ∘L P = P) (y : 𝒦) :
    ⟪y, P y⟫_ℂ = ((‖P y‖ ^ 2 : ℝ) : ℂ) := by
  have hadj : P.adjoint = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hP_sa
  calc
    ⟪y, P y⟫_ℂ = ⟪y, (P ∘L P) y⟫_ℂ := by rw [hP_idem]
    _ = ⟪P.adjoint y, P y⟫_ℂ := by rw [comp_apply, adjoint_inner_left]
    _ = ⟪P y, P y⟫_ℂ := by rw [hadj]
    _ = ((‖P y‖ ^ 2 : ℝ) : ℂ) := inner_self_complex_vn (P y)

private lemma norm_projection_le_vn {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] {P : 𝒦 →L[ℂ] 𝒦}
    (hP_sa : IsSelfAdjoint P) (hP_idem : P ∘L P = P) (y : 𝒦) :
    ‖P y‖ ≤ ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hortho : ⟪P y, y - P y⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_self_complex_vn (P y), ← inner_conj_symm,
      inner_projection_eq_norm_sq_vn hP_sa hP_idem, Complex.conj_ofReal, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P y) (y - P y) hortho
  rw [add_sub_cancel] at hpyth
  linarith [sq_nonneg ‖y - P y‖]

/-- **Contraction sufficiency (Proposition 10 parenthetical)**: if `‖A(·)‖ ≤ 1` almost surely,
then `K_{shift} ≤ K` and hence `A` admits a moment dilation. -/
theorem admitsMomentDilation_of_ae_norm_le_one {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {A : Ω → (H →L[ℂ] H)}
    (hA_int : ∀ m n : ℕ, Integrable (fun ω ↦ ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) ℙ)
    (hA_contr : ∀ᵐ ω ∂ℙ, ‖A ω‖ ≤ 1) :
    AdmitsMomentDilation ℙ A := by
  refine admitsMomentDilation_of_shiftKernel_le hA_int fun N m a ↦ ?_
  have hint_ij (k : Fin N → ℕ) (i j : Fin N) :
      Integrable (fun ω ↦ ⟪a i, (((adjoint (A ω)) ^ (k i)) ∘L ((A ω) ^ (k j))) (a j)⟫_ℂ) ℙ :=
    (innerSL ℂ (a i)).integrable_comp ((hA_int (k i) (k j)).apply_continuousLinearMap (a j))
  have hint_sum (k : Fin N → ℕ) :
      Integrable (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N,
        ⟪a i, (((adjoint (A ω)) ^ (k i)) ∘L ((A ω) ^ (k j))) (a j)⟫_ℂ) ℙ := by
    have hrew :
        (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N,
          ⟪a i, (((adjoint (A ω)) ^ (k i)) ∘L ((A ω) ^ (k j))) (a j)⟫_ℂ) =
        fun ω ↦ ∑ p ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)),
          ⟪a p.1, (((adjoint (A ω)) ^ (k p.1)) ∘L ((A ω) ^ (k p.2))) (a p.2)⟫_ℂ := by
      ext ω
      exact (Finset.sum_product' _ _ _).symm
    rw [hrew]
    exact integrable_finsetSum_vn _ fun p _ ↦ hint_ij k p.1 p.2
  have hnorm_sq (k : Fin N → ℕ) (ω : Ω) :
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪a i, (((adjoint (A ω)) ^ (k i)) ∘L ((A ω) ^ (k j))) (a j)⟫_ℂ) =
        ((‖∑ i : Fin N, ((A ω) ^ (k i)) (a i)‖ ^ 2 : ℝ) : ℂ) := by
    have hadj_pow (r : ℕ) : (adjoint (A ω)) ^ r = adjoint ((A ω) ^ r) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
    simp_rw [comp_apply, hadj_pow, adjoint_inner_right]
    rw [← inner_self_complex_vn, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hcomm (k : Fin N → ℕ) :
      (∑ i : Fin N, ∑ j : Fin N, ⟪a i, momentKernel ℙ A (k i) (k j) (a j)⟫_ℂ) =
        ∫ ω, ((‖∑ i : Fin N, ((A ω) ^ (k i)) (a i)‖ ^ 2 : ℝ) : ℂ) ∂ℙ := by
    have hterm (i j : Fin N) :
        ⟪a i, momentKernel ℙ A (k i) (k j) (a j)⟫_ℂ =
          ∫ ω, ⟪a i, (((adjoint (A ω)) ^ (k i)) ∘L ((A ω) ^ (k j))) (a j)⟫_ℂ ∂ℙ := by
      let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (a i)).comp (ContinuousLinearMap.apply ℂ H (a j))
      rw [momentKernel_apply]
      exact (L.integral_comp_comm (hA_int (k i) (k j))).symm
    simp_rw [hterm, ← integral_finsetSum_vn _ fun j _ ↦ hint_ij k _ j]
    rw [← integral_finsetSum_vn _ fun i _ ↦ integrable_finsetSum_vn _ fun j _ ↦ hint_ij k i j]
    simp_rw [hnorm_sq k]
  have h0 := hcomm m
  have h1 := hcomm (fun i ↦ m i + 1)
  have hint_norm (k : Fin N → ℕ) :
      Integrable (fun ω ↦ ((‖∑ i : Fin N, ((A ω) ^ (k i)) (a i)‖ ^ 2 : ℝ) : ℂ)) ℙ := by
    simpa only [hnorm_sq k] using hint_sum k
  have hint0 : Integrable (fun ω ↦ ‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ ^ 2) ℙ :=
    Complex.reCLM.integrable_comp (hint_norm m)
  have hint1 : Integrable (fun ω ↦ ‖∑ i : Fin N, ((A ω) ^ (m i + 1)) (a i)‖ ^ 2) ℙ :=
    Complex.reCLM.integrable_comp (hint_norm (fun i ↦ m i + 1))
  have hre0 : (∑ i : Fin N, ∑ j : Fin N, ⟪a i, momentKernel ℙ A (m i) (m j) (a j)⟫_ℂ).re =
      ∫ ω, ‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ ^ 2 ∂ℙ := by
    rw [h0, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_norm m)]
    rfl
  have hre1 :
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪a i, shiftKernel (momentKernel ℙ A) (m i) (m j) (a j)⟫_ℂ).re =
        ∫ ω, ‖∑ i : Fin N, ((A ω) ^ (m i + 1)) (a i)‖ ^ 2 ∂ℙ := by
    simp only [shiftKernel_apply]
    rw [h1, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hint_norm (fun i ↦ m i + 1))]
    rfl
  have him0 : (∑ i : Fin N, ∑ j : Fin N, ⟪a i, momentKernel ℙ A (m i) (m j) (a j)⟫_ℂ).im = 0 := by
    rw [h0, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hint_norm m)]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦
      Complex.ofReal_im (‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ ^ 2))
  have him1 :
      (∑ i : Fin N, ∑ j : Fin N,
        ⟪a i, shiftKernel (momentKernel ℙ A) (m i) (m j) (a j)⟫_ℂ).im = 0 := by
    simp only [shiftKernel_apply]
    rw [h1, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm (hint_norm (fun i ↦ m i + 1))]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦
      Complex.ofReal_im (‖∑ i : Fin N, ((A ω) ^ (m i + 1)) (a i)‖ ^ 2))
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  rw [Complex.nonneg_iff, Complex.sub_re, Complex.sub_im, hre0, hre1, him0, him1, sub_zero]
  refine ⟨?_, rfl⟩
  rw [sub_nonneg]
  refine integral_mono_ae hint1 hint0 ?_
  filter_upwards [hA_contr] with ω hω
  have hvec : (∑ i : Fin N, ((A ω) ^ (m i + 1)) (a i)) =
      (A ω) (∑ i : Fin N, ((A ω) ^ (m i)) (a i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ', mul_apply_eq_comp]
  rw [hvec]
  have hnorm_le : ‖(A ω) (∑ i : Fin N, ((A ω) ^ (m i)) (a i))‖ ≤
      ‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ := by
    calc
      ‖(A ω) (∑ i : Fin N, ((A ω) ^ (m i)) (a i))‖ ≤
          ‖A ω‖ * ‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ := (A ω).le_opNorm _
      _ ≤ 1 * ‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ :=
          mul_le_mul_of_nonneg_right hω (norm_nonneg _)
      _ = ‖∑ i : Fin N, ((A ω) ^ (m i)) (a i)‖ := one_mul _
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hnorm_le

private lemma isStarNormal_aeval_unitary {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) (f : Polynomial ℂ) :
    IsStarNormal (Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f) := by
  let Uop := U.toLinearIsometry.toContinuousLinearMap
  have hcomm_U : Commute Uop Uop.adjoint :=
    (unitary_self_comp_adjoint_vn U).trans (unitary_adjoint_comp_self_vn U).symm
  have hcomm_fg : ∀ p q : Polynomial ℂ,
      Commute (Polynomial.aeval Uop p) (Polynomial.aeval Uop q).adjoint := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      intro q
      rw [map_add]
      exact ih₁ q |>.add_left (ih₂ q)
    | monomial n c =>
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        rw [map_add, map_add]
        exact ih₁.add_right ih₂
      | monomial m d =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul]
        have hadj_m : (d • Uop ^ m).adjoint = starRingEnd ℂ d • Uop.adjoint ^ m := by
          rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_pow,
            ContinuousLinearMap.star_eq_adjoint]
          rfl
        rw [hadj_m]
        exact ((hcomm_U.pow_left n).pow_right m).smul_left c |>.smul_right (starRingEnd ℂ d)
  refine ⟨?_⟩
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (hcomm_fg f f).symm

/-- **Unitary von Neumann inequality**: for any unitary operator `U` on a nontrivial complex
Hilbert space `𝒦` and any complex polynomial `f : Polynomial ℂ`,
`‖f(U)‖ ≤ sup_{|z| = 1} |f(z)|`. -/
theorem norm_aeval_unitary_le_sSup_circle {𝒦 : Type*} [NormedAddCommGroup 𝒦]
    [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦] [Nontrivial 𝒦]
    (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) (f : Polynomial ℂ) :
    ‖Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f‖ ≤
      sSup ((fun z : ℂ ↦ ‖Polynomial.eval z f‖) '' Metric.sphere (0 : ℂ) 1) := by
  let Uop := U.toLinearIsometry.toContinuousLinearMap
  have hU_mem : Uop ∈ unitary (𝒦 →L[ℂ] 𝒦) :=
    Unitary.mem_iff.2 ⟨unitary_adjoint_comp_self_vn U, unitary_self_comp_adjoint_vn U⟩
  have hf_norm : IsStarNormal (Polynomial.aeval Uop f) := isStarNormal_aeval_unitary U f
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖Polynomial.eval z f‖) '' Metric.sphere (0 : ℂ) 1) :=
    ((isCompact_sphere (0 : ℂ) 1).image (continuous_norm.comp f.continuous)).bddAbove
  have hsr : (spectralRadius ℂ (Polynomial.aeval Uop f)).toReal = ‖Polynomial.aeval Uop f‖ := by
    simp [hf_norm.spectralRadius_eq_nnNorm]
  rw [← hsr, spectralRadius_eq_of_unital]
  have hiSup_le :
      (⨆ μ ∈ spectrum ℂ (Polynomial.aeval Uop f), (‖μ‖ₑ : ℝ≥0∞)) ≤
        ENNReal.ofReal
          (sSup ((fun z : ℂ ↦ ‖Polynomial.eval z f‖) '' Metric.sphere (0 : ℂ) 1)) := by
    refine iSup₂_le fun μ hμ ↦ ?_
    rw [spectrum.map_polynomial_aeval] at hμ
    obtain ⟨z, hz_spec, rfl⟩ := hμ
    have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 :=
      spectrum.subset_circle_of_unitary hU_mem hz_spec
    dsimp only
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_csSup hbdd ?_)
    exact ⟨z, hz_sph, rfl⟩
  calc
    (⨆ μ ∈ spectrum ℂ (Polynomial.aeval Uop f), (‖μ‖ₑ : ℝ≥0∞)).toReal ≤
        (ENNReal.ofReal
          (sSup ((fun z : ℂ ↦ ‖Polynomial.eval z f‖) '' Metric.sphere (0 : ℂ) 1))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hiSup_le
    _ = sSup ((fun z : ℂ ↦ ‖Polynomial.eval z f‖) '' Metric.sphere (0 : ℂ) 1) := by
      refine ENNReal.toReal_ofReal ?_
      have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
      exact le_trans (norm_nonneg _) (le_csSup hbdd ⟨1, h1, rfl⟩)

/-- **Proposition 10 (Mean-square von Neumann inequality)**: if `A` admits a moment dilation on
`(Ω, ℙ)`, then for every complex polynomial `f : Polynomial ℂ` and vector `a ∈ H`,
`𝔼[‖f(A) a‖^2] ≤ (sup_{|z| = 1} |f(z)|)^2 ‖a‖^2`. -/
theorem meanSquare_vonNeumann_inequality {ℙ : Measure Ω}
    {A : Ω → (H →L[ℂ] H)}
    (hA_int : ∀ m n : ℕ, Integrable (fun ω ↦ ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) ℙ)
    (hDil : AdmitsMomentDilation ℙ A) (f : Polynomial ℂ) (a : H) :
    (∫ ω, ‖Polynomial.aeval (A ω) f a‖ ^ 2 ∂ℙ) ≤
      (sSup ((fun z : ℂ ↦ ‖Polynomial.eval z f‖) '' Metric.sphere (0 : ℂ) 1)) ^ 2 * ‖a‖ ^ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  have : Nontrivial H := ⟨⟨a, 0, ha⟩⟩
  obtain ⟨𝒦, _, _, _, W, U, P, hP_sa, hP_idem, hDil_eq⟩ := hDil
  have : Nontrivial 𝒦 := W.injective.nontrivial
  let Uop := U.toLinearIsometry.toContinuousLinearMap
  have hpoly_expand {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (T : E →L[ℂ] E) (x : E) :
      Polynomial.aeval T f x = ∑ m ∈ f.support, (f.coeff m) • ((T ^ m) x) := by
    rw [Polynomial.aeval_eq_sum_range, sum_apply]
    have hsub : f.support ⊆ Finset.range (f.natDegree + 1) := fun m hm ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp m hm))
    rw [← Finset.sum_subset hsub (fun m _ hm ↦ by
      simp [Polynomial.notMem_support_iff.1 hm])]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  have hnorm_sq_expand (ω : Ω) :
      ((‖Polynomial.aeval (A ω) f a‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ f.support, ∑ n ∈ f.support,
          conj (f.coeff m) * f.coeff n *
            ⟪a, (((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) a⟫_ℂ := by
    rw [← inner_self_complex_vn (Polynomial.aeval (A ω) f a), hpoly_expand (A ω) a,
      sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, comp_apply]
    have hadj_pow : (adjoint (A ω)) ^ m = adjoint ((A ω) ^ m) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
    rw [hadj_pow, adjoint_inner_right, mul_assoc]
  have hint_mn (m n : ℕ) :
      Integrable (fun ω ↦ conj (f.coeff m) * f.coeff n *
        ⟪a, (((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) a⟫_ℂ) ℙ :=
    ((innerSL ℂ a).integrable_comp ((hA_int m n).apply_continuousLinearMap a)).const_mul _
  have hE_expand :
      ((∫ ω, ‖Polynomial.aeval (A ω) f a‖ ^ 2 ∂ℙ : ℝ) : ℂ) =
        ∑ m ∈ f.support, ∑ n ∈ f.support,
          conj (f.coeff m) * f.coeff n * ⟪a, momentKernel ℙ A m n a⟫_ℂ := by
    have hcoe : ((∫ ω, ‖Polynomial.aeval (A ω) f a‖ ^ 2 ∂ℙ : ℝ) : ℂ) =
        ∫ ω, ((‖Polynomial.aeval (A ω) f a‖ ^ 2 : ℝ) : ℂ) ∂ℙ :=
      integral_ofReal.symm
    rw [hcoe]
    simp_rw [hnorm_sq_expand]
    rw [integral_finsetSum_vn _ fun m _ ↦ integrable_finsetSum_vn _ fun n _ ↦ hint_mn m n]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum_vn _ fun n _ ↦ hint_mn m n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ H a)
    rw [momentKernel_apply]
    exact L.integral_comp_comm (hA_int m n)
  have hU_expand :
      ((‖P (Polynomial.aeval Uop f (W a))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ f.support, ∑ n ∈ f.support,
          conj (f.coeff m) * f.coeff n *
            ⟪a, (W.toContinuousLinearMap.adjoint ∘L (Uop.adjoint ^ m) ∘L
              P ∘L (Uop ^ n) ∘L W.toContinuousLinearMap) a⟫_ℂ := by
    rw [← inner_projection_eq_norm_sq_vn hP_sa hP_idem, hpoly_expand Uop (W a), map_sum, sum_inner]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, mul_assoc]
    congr 2
    have hadj_pow : Uop.adjoint ^ m = adjoint (Uop ^ m) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
    simp only [comp_apply, hadj_pow, adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
  have hE_eq_P :
      (∫ ω, ‖Polynomial.aeval (A ω) f a‖ ^ 2 ∂ℙ) =
        ‖P (Polynomial.aeval Uop f (W a))‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [hE_expand, hU_expand]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hDil_eq m n]
  rw [hE_eq_P]
  calc
    ‖P (Polynomial.aeval Uop f (W a))‖ ^ 2 ≤ ‖Polynomial.aeval Uop f (W a)‖ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 (norm_projection_le_vn hP_sa hP_idem _)
    _ ≤ (‖Polynomial.aeval Uop f‖ * ‖W a‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.2
        ((Polynomial.aeval Uop f).le_opNorm _)
    _ = ‖Polynomial.aeval Uop f‖ ^ 2 * ‖a‖ ^ 2 := by
      rw [W.norm_map, mul_pow]
    _ ≤ (sSup ((fun z : ℂ ↦ ‖Polynomial.eval z f‖) '' Metric.sphere (0 : ℂ) 1)) ^ 2 * ‖a‖ ^ 2 := by
      gcongr
      exact norm_aeval_unitary_le_sSup_circle U f

/-- **Proposition 10 (Operator-inequality form)**: equivalently,
`𝔼[f(A)^* f(A)] ≤ (sup_{|z| = 1} |f(z)|)^2 I_H` in quadratic-form sense. -/
theorem meanSquare_vonNeumann_operator_ineq {ℙ : Measure Ω}
    {A : Ω → (H →L[ℂ] H)}
    (hA_int : ∀ m n : ℕ, Integrable (fun ω ↦ ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) ℙ)
    (hDil : AdmitsMomentDilation ℙ A) (f : Polynomial ℂ)
    (hf_int : Integrable (fun ω ↦ (Polynomial.aeval (A ω) f).adjoint ∘L
      Polynomial.aeval (A ω) f) ℙ)
    (a : H) :
    RCLike.re ⟪a, (∫ ω, (Polynomial.aeval (A ω) f).adjoint ∘L
      Polynomial.aeval (A ω) f ∂ℙ) a⟫_ℂ ≤
      (sSup ((fun z : ℂ ↦ ‖Polynomial.eval z f‖) '' Metric.sphere (0 : ℂ) 1)) ^ 2 * ‖a‖ ^ 2 := by
  have heq :
      RCLike.re ⟪a, (∫ ω, (Polynomial.aeval (A ω) f).adjoint ∘L
        Polynomial.aeval (A ω) f ∂ℙ) a⟫_ℂ =
        ∫ ω, ‖Polynomial.aeval (A ω) f a‖ ^ 2 ∂ℙ := by
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ H a)
    have hinner :
        ⟪a, (∫ ω, (Polynomial.aeval (A ω) f).adjoint ∘L
          Polynomial.aeval (A ω) f ∂ℙ) a⟫_ℂ =
          ∫ ω, ((‖Polynomial.aeval (A ω) f a‖ ^ 2 : ℝ) : ℂ) ∂ℙ := by
      change L (∫ ω, (Polynomial.aeval (A ω) f).adjoint ∘L Polynomial.aeval (A ω) f ∂ℙ) = _
      rw [← L.integral_comp_comm hf_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [L, comp_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
        adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have hint_fn : Integrable (fun ω ↦ ((‖Polynomial.aeval (A ω) f a‖ ^ 2 : ℝ) : ℂ)) ℙ := by
      have h1 := L.integrable_comp hf_int
      refine h1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [L, comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rw [hinner]
    simp only [RCLike.re_to_complex, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_fn]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Complex.ofReal_re _)
  rw [heq]
  exact meanSquare_vonNeumann_inequality hA_int hDil f a

/-- **Corollary 11 (forward direction)**: if `A` admits a moment dilation, then
`𝔼[‖A a‖^2] ≤ ‖a‖^2` for all `a ∈ H`. -/
theorem integral_norm_sq_apply_le_of_admitsMomentDilation {ℙ : Measure Ω}
    {A : Ω → (H →L[ℂ] H)}
    (hA_int : ∀ m n : ℕ, Integrable (fun ω ↦ ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n)) ℙ)
    (hDil : AdmitsMomentDilation ℙ A) (a : H) :
    (∫ ω, ‖A ω a‖ ^ 2 ∂ℙ) ≤ ‖a‖ ^ 2 := by
  have hvn := meanSquare_vonNeumann_inequality hA_int hDil Polynomial.X a
  simp only [Polynomial.aeval_X, Polynomial.eval_X] at hvn
  have hsup : sSup ((fun z : ℂ ↦ ‖z‖) '' Metric.sphere (0 : ℂ) 1) = 1 := by
    have himg : ((fun z : ℂ ↦ ‖z‖) '' Metric.sphere (0 : ℂ) 1) = {1} := by
      ext r
      simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · rintro rfl; exact ⟨1, norm_one, norm_one⟩
    rw [himg, csSup_singleton]
  rw [hsup, one_pow, one_mul] at hvn
  exact hvn

/-- **Corollary 11 (counterexample to converse)**: there exists a probability space `(Ω, ℙ)` and
a random operator `A : Ω → (ℂ →L[ℂ] ℂ)` satisfying `𝔼[‖A a‖^2] ≤ ‖a‖^2` for all `a ∈ ℂ`
(specifically, `A(ω) = 2 I` with probability `1/4` and `A(ω) = 0` with probability `3/4`, so
`𝔼[‖A a‖^2] = ‖a‖^2`), yet `A` admits no moment dilation because `𝔼[‖A^2(1)‖^2] = 4 > 1`. -/
theorem exists_integral_norm_sq_apply_le_not_admitsMomentDilation :
    ∃ (ℙ : Measure (Fin 4)) (_ : IsProbabilityMeasure ℙ) (A : Fin 4 → (ℂ →L[ℂ] ℂ)),
      (∀ a : ℂ, (∫ ω, ‖A ω a‖ ^ 2 ∂ℙ) ≤ ‖a‖ ^ 2) ∧ ¬ AdmitsMomentDilation ℙ A := by
  let ℙ : Measure (Fin 4) := (1 / 4 : ℝ≥0∞) • Measure.count
  have hℙ_prob : IsProbabilityMeasure ℙ := ⟨by
    simp only [ℙ, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let A : Fin 4 → (ℂ →L[ℂ] ℂ) := fun ω ↦ if ω = 0 then (2 : ℂ) • 1 else 0
  have hP_singleton (ω : Fin 4) : ℙ.real {ω} = (1 / 4 : ℝ) := by
    simp [ℙ, Measure.real]
  refine ⟨ℙ, hℙ_prob, A, ?_, ?_⟩
  · intro a
    rw [integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_four, A, ↓reduceIte, Fin.isValue, one_ne_zero,
      (by decide : (2 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 0),
      smul_apply, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, hP_singleton,
      one_def, id_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat]
    linarith [sq_nonneg ‖a‖]
  · rintro ⟨𝒦, _, _, _, W, U, P, hP_sa, hP_idem, hDil⟩
    have h22 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ ⟪(1 : ℂ), T 1⟫_ℂ) (hDil 2 2)
    have hK22 : momentKernel ℙ A 2 2 1 = (4 : ℂ) := by
      rw [momentKernel_apply, integral_fintype Integrable.of_finite]
      simp only [Fin.sum_univ_four, A, ↓reduceIte, Fin.isValue, one_ne_zero,
        (by decide : (2 : Fin 4) ≠ 0), (by decide : (3 : Fin 4) ≠ 0),
        map_zero, zero_pow (by decide : 2 ≠ 0), zero_comp, smul_zero, add_zero, hP_singleton]
      rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one]
      simp only [smul_pow, star_ofNat, smul_comp, comp_smul, one_pow, smul_apply, smul_eq_mul]
      norm_num
    rw [hK22] at h22
    simp only [comp_apply, adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap] at h22
    let Uop : 𝒦 →L[ℂ] 𝒦 := U.toLinearIsometry.toContinuousLinearMap
    have hadj_pow : Uop.adjoint ^ 2 = adjoint (Uop ^ 2) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
    have h22' : ⟪(1 : ℂ), (4 : ℂ)⟫_ℂ =
        ⟪W 1, (Uop.adjoint ^ 2) (P ((Uop ^ 2) (W 1)))⟫_ℂ := h22
    rw [hadj_pow, adjoint_inner_right, inner_projection_eq_norm_sq_vn hP_sa hP_idem] at h22'
    have hreal : (4 : ℝ) = ‖P ((Uop ^ 2) (W 1))‖ ^ 2 :=
      Complex.ofReal_injective (by simpa using h22')
    have hU_isom : Isometry ((Uop ^ 2 : 𝒦 →L[ℂ] 𝒦)) := by
      change Isometry ((U.toLinearIsometry ^ 2).toContinuousLinearMap)
      exact (U.toLinearIsometry ^ 2).isometry
    have hW1 : ‖(Uop ^ 2) (W 1)‖ = 1 := by
      rw [hU_isom.norm_map_of_map_zero (map_zero _), W.norm_map, norm_one]
    have hle1 : ‖P ((Uop ^ 2) (W 1))‖ ^ 2 ≤ 1 := by
      calc
        ‖P ((Uop ^ 2) (W 1))‖ ^ 2 ≤ ‖(Uop ^ 2) (W 1)‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_projection_le_vn hP_sa hP_idem _)
        _ = 1 := by rw [hW1, one_pow]
    linarith

end Proposition10AndCorollary11

end Papers.arxiv_2508_10321
