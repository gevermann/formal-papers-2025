module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_06765.LinearDefs
public import Papers.arxiv_2502_06765.Regression

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Basic
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2502_06765.GaussianWishartBound
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# General Density Bound and Gaussian Error Bound for High-Dimensional Linear Models

Formalization of Proposition `prop:general-bound-lambda` (`main.tex`, lines 439–444; `supp.tex`,
lines 303–409) and Corollary `cor:Gaussian-error` (`main.tex`, lines 450–455; `supp.tex`,
lines 412–459):

1. **Row-span projection, quadratic form, and linear change of variables**: explicit formula
   `yᵀ (X Xᵀ)⁻¹ y = ‖P_X b‖₂²` for linearly independent design rows `X`, orthogonal complement
   Pythagorean decomposition `‖b‖₂² - yᵀ (X Xᵀ)⁻¹ y = ‖P_X^⊥ b‖₂²`, and the Haar/Lebesgue
   Jacobian identity with factor `√det(X Xᵀ)`.
2. **Coupled joint distributions `P̃` and `Q̃` (`supp.tex:307-409`)**: reduction to `Ω = I_d` via
   `CFC.sqrt Ω`, direct construction of `P̃` and `Q̃` on `(ℝ^d)^n × ℝ^d` from the Radon–Nikodym
   density `f = dP / dvol`, verification that `P̃_{(X, Y)} = P^n` and
   `Q̃_{(X, Y)} ∈ \tilde{Q}_{lin}^{(n)}`, total variation upper bound via `tvProb_map_le` and
   `tvProb_withDensity_self_eq_integral_max`, and dominated convergence as `c → ∞`.
3. **Gaussian marginal error bound (`cor:Gaussian-error`)**: specialization of
   Proposition `prop:general-bound-lambda` to `Ω = S⁻¹` combined with the Wishart/Pinsker bound
   from `GaussianWishartBound`.

## Main declarations

- `Papers.arxiv_2502_06765.lambdaLin_zero_eq_zero`
- `Papers.arxiv_2502_06765.integral_invSqrtDetGramΩ_pos`
- `Papers.arxiv_2502_06765.lambdaLin_le_half_integral_abs_invSqrtDetGramΩ`
- `Papers.arxiv_2502_06765.lambdaLin_le_gaussian_error`

## Source correspondence

Formalizes `main.tex` (lines 438–457) and
`supp.tex` (lines 303–459).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2502_06765

/-! ### 1. Row-Span Quadratic Form, Orthogonal Projection, and Change of Variables -/

section ChangeOfVariables

/-- The Gram quadratic form `yᵀ (X Xᵀ)⁻¹ y = ‖Xᵀ (X Xᵀ)⁻¹ y‖₂²`. -/
private def gramQuadForm {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : ℝ :=
  y ⬝ᵥ ((gramMat X)⁻¹ *ᵥ y)

private lemma measurable_gramQuadForm (n d : ℕ) :
    Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
      gramQuadForm p.1 p.2 := by
  have hG_cont : Continuous (gramMat (n := n) (d := d)) := by
    have h : gramMat (n := n) (d := d) = gramMatΩ 1 := funext fun _ ↦ gramMat_def _
    rw [h]
    exact continuous_gramMatΩ 1
  have hinv_entry : ∀ i j : Fin n,
      Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (gramMat X)⁻¹ i j := fun i j ↦ by
    have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (gramMat X)⁻¹ i j) =
        fun X ↦ ((gramMat X).det)⁻¹ * (gramMat X).adjugate i j := by
      ext X
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    have hadj : Continuous fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (gramMat X).adjugate i j := by
      simp_rw [Matrix.adjugate_apply]
      exact (hG_cont.matrix_updateRow j continuous_const).matrix_det
    exact (hG_cont.matrix_det.measurable.inv).mul hadj.measurable
  change Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ↦
    ∑ i : Fin n, p.2 i * ∑ j : Fin n, (gramMat p.1)⁻¹ i j * p.2 j
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine ((measurable_pi_apply i).comp measurable_snd).mul ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((hinv_entry i j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)

private lemma gramQuadForm_eq_norm_sum_sq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : LinearIndependent ℝ X) (y : Fin n → ℝ) :
    gramQuadForm X y = ‖∑ i : Fin n, ((gramMat X)⁻¹ *ᵥ y) i • X i‖ ^ 2 := by
  set v : Fin n → ℝ := (gramMat X)⁻¹ *ᵥ y
  have hdet_ne : (gramMat X).det ≠ 0 := (gramMat_det_pos_of_linearIndependent hX).ne'
  have hGv : gramMat X *ᵥ v = y := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, v j * (v i * ⟪X i, X j⟫) =
      ∑ i : Fin n, v i * (gramMat X *ᵥ v) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : ∑ j : Fin n, v j * (v i * ⟪X i, X j⟫) =
        ∑ j : Fin n, v i * (⟪X i, X j⟫ * v j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, ← Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, gramMat_apply]
  rw [hsum, hGv]
  simp only [gramQuadForm, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma gramQuadForm_nonneg_of_linearIndependent {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : LinearIndependent ℝ X) (y : Fin n → ℝ) :
    0 ≤ gramQuadForm X y := by
  rw [gramQuadForm_eq_norm_sum_sq hX y]
  exact sq_nonneg _

private lemma gramQuadForm_eq_norm_starProjection_sq {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : LinearIndependent ℝ X)
    (b : EuclideanSpace ℝ (Fin d)) :
    gramQuadForm X (fun i ↦ ⟪X i, b⟫) =
      ‖Submodule.starProjection (Submodule.span ℝ (Set.range X)) b‖ ^ 2 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range X)
  let y : Fin n → ℝ := fun i ↦ ⟪X i, b⟫
  let v : Fin n → ℝ := (gramMat X)⁻¹ *ᵥ y
  let p : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, v i • X i
  have hdet_ne : (gramMat X).det ≠ 0 := (gramMat_det_pos_of_linearIndependent hX).ne'
  have hGv : gramMat X *ᵥ v = y := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec]
  have hp_mem : p ∈ S :=
    S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hbp_orth : b - p ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.span_induction (p := fun z _ ↦ ⟪z, b - p⟫ = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      rw [inner_sub_right]
      have hip : ⟪X i, p⟫ = y i := by
        dsimp [p]
        rw [inner_sum]
        have h1 : ∑ j : Fin n, ⟪X i, v j • X j⟫ = (gramMat X *ᵥ v) i := by
          simp only [real_inner_smul_right, Matrix.mulVec, dotProduct, gramMat_apply]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [h1, hGv]
      rw [hip]
      exact sub_self (y i)
    · simp
    · intro x₁ x₂ _ _ h₁ h₂
      rw [inner_add_left, h₁, h₂, add_zero]
    · intro r x₁ _ h₁
      rw [real_inner_smul_left, h₁, mul_zero]
  have hproj : Submodule.starProjection S b = p := by
    have hb_eq : b = p + (b - p) := by abel
    have h0 : Submodule.starProjection S (b - p) = 0 := by
      rwa [Submodule.starProjection_apply_eq_zero_iff]
    conv_lhs => rw [hb_eq]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hp_mem, h0, add_zero]
  rw [hproj, gramQuadForm_eq_norm_sum_sq hX y]

private lemma norm_sq_sub_gramQuadForm_eq_sum_orthonormalBasis {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : LinearIndependent ℝ X)
    (u : OrthonormalBasis (Fin (d - n)) ℝ (Submodule.span ℝ (Set.range X))ᗮ)
    (b : EuclideanSpace ℝ (Fin d)) :
    ‖b‖ ^ 2 - gramQuadForm X (fun i ↦ ⟪X i, b⟫) =
      ∑ j : Fin (d - n), ⟪(u j : EuclideanSpace ℝ (Fin d)), b⟫ ^ 2 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range X)
  let p : EuclideanSpace ℝ (Fin d) := Submodule.starProjection S b
  let q : EuclideanSpace ℝ (Fin d) := Submodule.starProjection Sᗮ b
  have hb : p + q = b := Submodule.starProjection_add_starProjection_orthogonal b
  have hpq : ⟪p, q⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem S b)
      (Submodule.starProjection_apply_mem Sᗮ b)
  have hpyth : ‖b‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [← hb, norm_add_sq_real, hpq]
    ring
  rw [gramQuadForm_eq_norm_starProjection_sq hX b]
  change ‖b‖ ^ 2 - ‖p‖ ^ 2 = ∑ j : Fin (d - n), ⟪(u j : EuclideanSpace ℝ (Fin d)), b⟫ ^ 2
  have hdiff : ‖b‖ ^ 2 - ‖p‖ ^ 2 = ‖q‖ ^ 2 := by linarith
  rw [hdiff]
  let q' : Sᗮ := ⟨q, Submodule.starProjection_apply_mem Sᗮ b⟩
  have hqnorm : ‖q‖ ^ 2 = ‖u.repr q'‖ ^ 2 := by
    rw [u.repr.norm_map]
    rfl
  rw [hqnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, u.repr_apply_apply]
  have huj : ⟪u j, q'⟫ = ⟪(u j : EuclideanSpace ℝ (Fin d)), b⟫ := by
    change ⟪(u j : EuclideanSpace ℝ (Fin d)), q⟫ = ⟪(u j : EuclideanSpace ℝ (Fin d)), b⟫
    rw [← hb, inner_add_right]
    have h0 : ⟪(u j : EuclideanSpace ℝ (Fin d)), p⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem S b) (u j).2
    rw [h0, zero_add]
  rw [huj]

private lemma exists_orthonormalBasis_orthogonal_span {n d : ℕ} (hnd : n ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : LinearIndependent ℝ X) :
    Nonempty (OrthonormalBasis (Fin (d - n)) ℝ (Submodule.span ℝ (Set.range X))ᗮ) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range X)
  have hfinS : Module.finrank ℝ S = n := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis (Module.Basis.span hX)
  have hsum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = d := by
    simpa [finrank_euclideanSpace_fin] using S.finrank_add_finrank_orthogonal
  have hdim : Module.finrank ℝ Sᗮ = d - n := by omega
  exact ⟨(stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hdim)⟩

private lemma lintegral_change_of_vars_fixed_X {n d : ℕ} (hnd : n ≤ d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : LinearIndependent ℝ X)
    (u : OrthonormalBasis (Fin (d - n)) ℝ (Submodule.span ℝ (Set.range X))ᗮ)
    {φ : (Fin n → ℝ) × (Fin (d - n) → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ b : EuclideanSpace ℝ (Fin d),
        φ (fun i ↦ ⟪X i, b⟫, fun j ↦ ⟪(u j : EuclideanSpace ℝ (Fin d)), b⟫) *
          ENNReal.ofReal (Real.sqrt (gramMat X).det) ∂volume =
      ∫⁻ y : Fin n → ℝ, ∫⁻ w : Fin (d - n) → ℝ, φ (y, w) ∂volume ∂volume := by
  let eIdx : Fin n ⊕ Fin (d - n) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hnd))
  let row : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ Sum.elim X (fun j ↦ (u j : EuclideanSpace ℝ (Fin d))) (eIdx.symm k)
  let M : Matrix (Fin d) (Fin d) ℝ := rowMatrix row
  have hsub : (M * Mᵀ).submatrix eIdx eIdx = Matrix.fromBlocks (gramMat X) 0 0 1 := by
    ext a b
    have hmul : (M * Mᵀ) (eIdx a) (eIdx b) = ⟪row (eIdx a), row (eIdx b)⟫ := by
      have hgm : gramMat row = M * Mᵀ := gramMat_eq_mul_transpose row
      rw [← hgm, gramMat_apply]
    simp only [Matrix.submatrix_apply, hmul, row, Equiv.symm_apply_apply]
    cases a with
    | inl i =>
        cases b with
        | inl i' => simp [Matrix.fromBlocks, gramMat_apply]
        | inr j =>
            simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            exact Submodule.inner_right_of_mem_orthogonal
              (Submodule.subset_span (Set.mem_range_self i)) (u j).2
    | inr j =>
        cases b with
        | inl i =>
            simp only [Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            exact Submodule.inner_left_of_mem_orthogonal
              (Submodule.subset_span (Set.mem_range_self i)) (u j).2
        | inr j' =>
            simp only [Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            have horth : ⟪u j, u j'⟫ = if j = j' then (1 : ℝ) else 0 :=
              orthonormal_iff_ite.mp u.orthonormal j j'
            exact horth
  have hdet_sq : M.det ^ 2 = (gramMat X).det := by
    calc
      M.det ^ 2 = M.det * Mᵀ.det := by rw [sq, Matrix.det_transpose]
      _ = (M * Mᵀ).det := (Matrix.det_mul M Mᵀ).symm
      _ = ((M * Mᵀ).submatrix eIdx eIdx).det := (Matrix.det_submatrix_equiv_self eIdx (M * Mᵀ)).symm
      _ = (Matrix.fromBlocks (gramMat X) 0 0 (1 : Matrix (Fin (d - n)) (Fin (d - n)) ℝ)).det := by
            rw [hsub]
      _ = (gramMat X).det := by rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hdet_pos : 0 < (gramMat X).det := gramMat_det_pos_of_linearIndependent hX
  have hsqrt_pos : 0 < Real.sqrt (gramMat X).det := Real.sqrt_pos.mpr hdet_pos
  have habs_det : |M.det| = Real.sqrt (gramMat X).det := by
    rw [← Real.sqrt_sq_eq_abs, hdet_sq]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs_det
    exact hsqrt_pos.ne' habs_det.symm
  let eCongr : (Fin d → ℝ) ≃ᵐ (Fin n ⊕ Fin (d - n) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) eIdx).symm
  let eSum : (Fin n ⊕ Fin (d - n) → ℝ) ≃ᵐ (Fin n → ℝ) × (Fin (d - n) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (d - n) ↦ ℝ)
  let T : EuclideanSpace ℝ (Fin d) → (Fin n → ℝ) × (Fin (d - n) → ℝ) :=
    fun b ↦ (fun i ↦ ⟪X i, b⟫, fun j ↦ ⟪(u j : EuclideanSpace ℝ (Fin d)), b⟫)
  have hT_eq : T = (eSum ∘ eCongr) ∘ (Matrix.toLin' M ∘ WithLp.ofLp) := by
    ext b i
    · change ⟪X i, b⟫ = (M *ᵥ b.ofLp) (eIdx (Sum.inl i))
      rw [rowMatrix_mulVec]
      simp [row]
    · change ⟪(u i : EuclideanSpace ℝ (Fin d)), b⟫ = (M *ᵥ b.ofLp) (eIdx (Sum.inr i))
      rw [rowMatrix_mulVec]
      simp [row]
  have hM_meas : Measurable (Matrix.toLin' M : (Fin d → ℝ) → (Fin d → ℝ)) :=
    (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have hT_meas : Measurable T := by
    rw [hT_eq]
    exact (eSum.measurable.comp eCongr.measurable).comp
      (hM_meas.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable)
  have hmp_congr : MeasurePreserving eCongr (volume : Measure (Fin d → ℝ))
      (volume : Measure (Fin n ⊕ Fin (d - n) → ℝ)) := by
    simpa only [MeasureTheory.volume_pi] using
      (measurePreserving_piCongrLeft (fun _ : Fin d ↦ (volume : Measure ℝ)) eIdx).symm
  have hmp_sum : MeasurePreserving eSum (volume : Measure (Fin n ⊕ Fin (d - n) → ℝ))
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin (d - n) → ℝ))) := by
    simpa only [Measure.volume_eq_prod] using
      volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin (d - n) ↦ ℝ)
  have hmap_M : Measure.map (Matrix.toLin' M) (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (Real.sqrt (gramMat X).det)⁻¹ • (volume : Measure (Fin d → ℝ)) := by
    have hdet_lin : LinearMap.det (Matrix.toLin' M) ≠ 0 := by
      rwa [LinearMap.det_toLin']
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin d → ℝ)) hdet_lin,
      LinearMap.det_toLin', abs_inv, habs_det]
  have hmap_T : Measure.map T (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (Real.sqrt (gramMat X).det)⁻¹ •
        ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin (d - n) → ℝ))) := by
    have hofLp := (PiLp.volume_preserving_ofLp (Fin d)).map_eq
    rw [hT_eq,
      ← Measure.map_map (eSum.measurable.comp eCongr.measurable)
        (hM_meas.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable),
      ← Measure.map_map hM_meas (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable,
      hofLp, hmap_M,
      Measure.map_smul _ (eSum.measurable.comp eCongr.measurable).aemeasurable,
      (hmp_sum.comp hmp_congr).map_eq]
  have hφT : Measurable fun b : EuclideanSpace ℝ (Fin d) ↦ φ (T b) := hφ.comp hT_meas
  change ∫⁻ b : EuclideanSpace ℝ (Fin d),
      φ (T b) * ENNReal.ofReal (Real.sqrt (gramMat X).det) ∂volume = _
  rw [lintegral_mul_const _ hφT,
    ← lintegral_map hφ hT_meas, hmap_T, lintegral_smul_measure, smul_eq_mul,
    mul_comm (ENNReal.ofReal (Real.sqrt (gramMat X).det)⁻¹), mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le),
    inv_mul_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, mul_one,
    lintegral_prod _ hφ.aemeasurable]

private lemma lintegral_gaussian_pi_eq_one (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ w : Fin m → ℝ,
        ENNReal.ofReal
          ((2 * Real.pi * c) ^ (-(m : ℝ) / 2) *
            Real.exp (-(∑ j : Fin m, w j ^ 2) / (2 * c))) ∂volume = 1 := by
  let g1 : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal ((2 * Real.pi * c) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / (2 * c)))
  have h2πc_pos : 0 < 2 * Real.pi * c := by positivity
  have hg1_meas : Measurable g1 :=
    (measurable_const.mul (Real.measurable_exp.comp
      (((measurable_id.pow_const 2).neg).div_const (2 * c)))).ennreal_ofReal
  have hg1_int : ∫⁻ t : ℝ, g1 t ∂volume = 1 := by
    have hb_pos : 0 < (2 * c)⁻¹ := by positivity
    have hsplit : ∀ t : ℝ, g1 t =
        ENNReal.ofReal ((2 * Real.pi * c) ^ (-(1 : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp (-(2 * c)⁻¹ * t ^ 2)) := fun t ↦ by
      dsimp [g1]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h2πc_pos.le _)]
      congr 2
      rw [div_eq_mul_inv]
      ring
    simp_rw [hsplit]
    have hm_exp : Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(2 * c)⁻¹ * t ^ 2)) :=
      (Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2))).ennreal_ofReal
    rw [lintegral_const_mul _ hm_exp]
    have hint_real : Integrable (fun t : ℝ ↦ Real.exp (-(2 * c)⁻¹ * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq hb_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hint_real
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_gaussian (2 * c)⁻¹,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg h2πc_pos.le _)]
    have hval : (2 * Real.pi * c) ^ (-(1 : ℝ) / 2) * Real.sqrt (Real.pi / (2 * c)⁻¹) = 1 := by
      rw [div_inv_eq_mul, show Real.pi * (2 * c) = 2 * Real.pi * c by ring,
        Real.sqrt_eq_rpow, ← Real.rpow_add h2πc_pos]
      norm_num
    rw [hval, ENNReal.ofReal_one]
  have hprod : ∀ w : Fin m → ℝ,
      ENNReal.ofReal
          ((2 * Real.pi * c) ^ (-(m : ℝ) / 2) *
            Real.exp (-(∑ j : Fin m, w j ^ 2) / (2 * c))) =
        ∏ j : Fin m, g1 (w j) := fun w ↦ by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul h2πc_pos.le, ← Real.exp_sum]
    congr 2
    · ring
    · rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  simp_rw [hprod]
  rw [MeasureTheory.volume_pi,
    TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin m ↦ (volume : Measure ℝ))
      (fun _ ↦ hg1_meas)]
  simp [hg1_int]

end ChangeOfVariables

/-! ### 2. Coupled Joint Construction and General Density Bound (`prop:general-bound-lambda`) -/

section GeneralBound

/-- For `n = 0`, every product distribution on `Fin 0 → E × ℝ` is a noiseless linear product,
so `lambdaLin 0 d P = 0`. -/
theorem lambdaLin_zero_eq_zero (d : ℕ)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    lambdaLin 0 d P = 0 := by
  refine le_antisymm ?_ (lambdaLin_nonneg 0 d P)
  let P₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    ⟨Measure.dirac (0, 0), inferInstance⟩
  have hP₀ : P₀ ∈ NoiselessLinear d := mem_noiselessLinear_iff.mpr ⟨0, by rw [ae_iff]; simp [P₀]⟩
  let Q : ProbabilityMeasure (Fin 0 → EuclideanSpace ℝ (Fin d) × ℝ) :=
    ⟨Measure.pi fun _ : Fin 0 ↦ P.toMeasure, inferInstance⟩
  have hQ_eq : Q.toMeasure = Measure.pi fun _ : Fin 0 ↦ P₀.toMeasure := Measure.ext fun s _ ↦ by
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        simpa only [Subsingleton.elim y x] using hx
      simp [Q, hs]
  have hQ_mem : Q ∈ noiselessLinearMixtures 0 d :=
    noiselessLinearProd_subset_mixtures 0 d (mem_noiselessLinearProd_iff.mpr ⟨P₀, hP₀, hQ_eq⟩)
  simpa [Q] using lambdaLin_le P hQ_mem

/-- Product Markov kernel `θ ↦ (K θ)^⊗n` packaged with its `IsMarkovKernel` proof. -/
private def piKernelLocal {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (K : ProbabilityTheory.Kernel Θ Z) [IsMarkovKernel K] :
    (n : ℕ) → {κ : ProbabilityTheory.Kernel Θ (Fin n → Z) // IsMarkovKernel κ}
  | 0 => ⟨ProbabilityTheory.Kernel.const Θ (Measure.dirac Fin.elim0), inferInstance⟩
  | n + 1 =>
      let prev := piKernelLocal K n
      have : IsMarkovKernel prev.1 := prev.2
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0).symm
      ⟨(K ×ₖ prev.1).map e, ProbabilityTheory.Kernel.IsMarkovKernel.map (K ×ₖ prev.1) e.measurable⟩

private lemma piKernelLocal_apply {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (n : ℕ) (K : ProbabilityTheory.Kernel Θ Z) [IsMarkovKernel K] (θ : Θ) :
    (piKernelLocal K n).1 θ = Measure.pi fun _ : Fin n ↦ K θ := by
  induction n with
  | zero =>
      dsimp [piKernelLocal]
      refine Measure.ext fun s _ ↦ ?_
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
          simpa only [Subsingleton.elim y x] using hx
        simp [hs]
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0
      have : IsMarkovKernel (piKernelLocal K n).1 := (piKernelLocal K n).2
      dsimp [piKernelLocal]
      rw [ProbabilityTheory.Kernel.map_apply _ e.symm.measurable,
        ProbabilityTheory.Kernel.prod_apply, ih]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ K θ) 0).symm.map_eq

private lemma measurable_measure_pi_kernel_local {Θ Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Z] (n : ℕ) (K : ProbabilityTheory.Kernel Θ Z) [IsMarkovKernel K]
    {A : Set (Fin n → Z)} (hA : MeasurableSet A) :
    Measurable fun θ : Θ ↦ (Measure.pi fun _ : Fin n ↦ K θ) A := by
  have heq : (fun θ : Θ ↦ (Measure.pi fun _ : Fin n ↦ K θ) A) =
      fun θ ↦ (piKernelLocal K n).1 θ A := by ext θ; rw [piKernelLocal_apply]
  rw [heq]
  exact (piKernelLocal K n).1.measurable_coe hA

private lemma max_one_sub_mul_le {a b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    max (1 - a * b) 0 ≤ max (1 - a) 0 + (1 - b) := by
  refine max_le ?_ (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hb1))
  have h1 : 1 - a ≤ max (1 - a) 0 := le_max_left _ _
  have h2 : 0 ≤ max (1 - a) 0 := le_max_right _ _
  nlinarith

private lemma integral_max_one_sub_div_eq_half_abs {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {h : α → ℝ} (hh : Integrable h μ)
    (hpos : 0 < ∫ x, h x ∂μ) :
    ∫ x, max (1 - h x / (∫ y, h y ∂μ)) 0 ∂μ =
      (1 / 2 : ℝ) * ∫ x, |h x / (∫ y, h y ∂μ) - 1| ∂μ := by
  set Eh : ℝ := ∫ y, h y ∂μ
  have hdiv_int : Integrable (fun x ↦ h x / Eh) μ := hh.div_const Eh
  have hdiv_mean : ∫ x, h x / Eh ∂μ = 1 := by
    rw [integral_div, div_self hpos.ne']
  have hsub_int : Integrable (fun x ↦ 1 - h x / Eh) μ := (integrable_const 1).sub hdiv_int
  have hsub_mean : ∫ x, (1 - h x / Eh) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) hdiv_int, hdiv_mean]
    simp
  have habs_int : Integrable (fun x ↦ |h x / Eh - 1|) μ :=
    (hdiv_int.sub (integrable_const 1)).abs
  have hpt : ∀ x, max (1 - h x / Eh) 0 =
      (1 / 2 : ℝ) * (|h x / Eh - 1| + (1 - h x / Eh)) := fun x ↦ by
    rcases le_total 0 (1 - h x / Eh) with hle | hle
    · rw [max_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_right hle, abs_of_nonneg (by linarith)]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_add habs_int hsub_int, hsub_mean, add_zero]

/-- Fixed-`c` total variation bound for `Ω = I_d` and `1 ≤ n ≤ d`: constructs the coupled joint
distributions `P̃` and `Q̃` on `(ℝ^d)^n × ℝ^d` directly from `f = dP / dvol` and proves
`λ_{n,d}(P) ≤ (1 / 2) E[|h / E[h] - 1|] + E[1 - exp(-‖P_X β‖² / (2c))]`. -/
private lemma lambdaLin_le_fixed_c_one {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hP : (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ≪ volume)
    (hint : Integrable (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      invSqrtDetGramΩ 1 (fun i ↦ (D i).1))
      (Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))))
    {c : ℝ} (hc : 0 < c) :
    lambdaLin n d P ≤
      (1 / 2) * ∫ D,
          |invSqrtDetGramΩ 1 (fun i ↦ (D i).1) /
            (∫ D', invSqrtDetGramΩ 1 (fun i ↦ (D' i).1)
              ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))) - 1|
          ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))) +
        ∫ D,
          (1 - Real.exp
            (-gramQuadForm (fun i ↦ (D i).1) (fun i ↦ (D i).2) / (2 * c)))
          ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let Pn : Measure (Fin n → E × ℝ) := Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))
  let volProd : Measure ((Fin n → E) × E) := (volume : Measure (Fin n → E)).prod volume
  let f : E × ℝ → ℝ≥0∞ := (P : Measure (E × ℝ)).rnDeriv volume
  have hf_meas : Measurable f := Measure.measurable_rnDeriv (P : Measure (E × ℝ)) volume
  have hP_eq : (volume : Measure (E × ℝ)).withDensity f = (P : Measure (E × ℝ)) := by
    have : (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).HaveLebesgueDecomposition volume :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    exact Measure.withDensity_rnDeriv_eq (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) volume hP
  let cNorm : ℝ := (2 * Real.pi * c) ^ (-((d - n : ℕ) : ℝ) / 2)
  have hcNorm_pos : 0 < cNorm := Real.rpow_pos_of_pos (by positivity) _
  let Φ : (Fin n → E) × E → (Fin n → E × ℝ) := fun p i ↦ (p.1 i, ⟪p.1 i, p.2⟫)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        (continuous_inner.measurable.comp
          (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))
  have hquad_meas : Measurable fun p : (Fin n → E) × E ↦
      gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) :=
    (measurable_gramQuadForm n d).comp
      (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun i ↦
          continuous_inner.measurable.comp
            (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)))
  have hprod_f_meas : Measurable fun p : (Fin n → E) × E ↦
      ∏ i : Fin n, f (p.1 i, ⟪p.1 i, p.2⟫) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      hf_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        (continuous_inner.measurable.comp
          (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)))
  have hG_det_meas : Measurable fun X : Fin n → E ↦ (gramMat X).det := by
    have h : gramMat (n := n) (d := d) = gramMatΩ 1 := funext fun _ ↦ gramMat_def _
    rw [h]
    exact (continuous_gramMatΩ 1).matrix_det.measurable
  let gPtilde : (Fin n → E) × E → ℝ≥0∞ := fun p ↦
    (∏ i : Fin n, f (p.1 i, ⟪p.1 i, p.2⟫)) *
      ENNReal.ofReal
        (cNorm * Real.exp (-(‖p.2‖ ^ 2 - gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫)) / (2 * c)) *
          Real.sqrt (gramMat p.1).det)
  have hgPtilde_meas : Measurable gPtilde := by
    refine hprod_f_meas.mul ?_
    refine (measurable_const.mul ?_).mul
      (Real.continuous_sqrt.measurable.comp (hG_det_meas.comp measurable_fst))
      |>.ennreal_ofReal
    exact Real.measurable_exp.comp
      ((((continuous_norm.measurable.comp measurable_snd).pow_const 2).sub hquad_meas).neg.div_const
        (2 * c))
  let Ptilde : Measure ((Fin n → E) × E) := volProd.withDensity gPtilde
  -- Fundamental marginalization identity: ∫⁻ ψ (Φ p) dP̃ = ∫⁻ ψ D dP^n.
  have hPtilde_marg : ∀ {ψ : (Fin n → E × ℝ) → ℝ≥0∞}, Measurable ψ →
      ∫⁻ p, ψ (Φ p) ∂Ptilde = ∫⁻ D, ψ D ∂Pn := by
    intro ψ hψ
    have hψΦ : Measurable fun p : (Fin n → E) × E ↦ ψ (Φ p) := hψ.comp hΦ_meas
    dsimp only [Ptilde]
    rw [lintegral_withDensity_eq_lintegral_mul _ hgPtilde_meas hψΦ]
    dsimp only [volProd]
    rw [lintegral_prod _ (hgPtilde_meas.mul hψΦ).aemeasurable]
    dsimp only [Pi.mul_apply]
    have hae_X : ∀ᵐ X : Fin n → E ∂volume,
        ∫⁻ b : E, gPtilde (X, b) * ψ (Φ (X, b)) ∂volume =
          ∫⁻ y : Fin n → ℝ, (∏ i : Fin n, f (X i, y i)) * ψ (fun i ↦ (X i, y i)) ∂volume := by
      filter_upwards [ae_linearIndependent_volume_pi hnd] with X hX
      obtain ⟨u⟩ := exists_orthonormalBasis_orthogonal_span hnd hX
      let φX : (Fin n → ℝ) × (Fin (d - n) → ℝ) → ℝ≥0∞ := fun q ↦
        (∏ i : Fin n, f (X i, q.1 i)) * ψ (fun i ↦ (X i, q.1 i)) *
          ENNReal.ofReal (cNorm * Real.exp (-(∑ j : Fin (d - n), q.2 j ^ 2) / (2 * c)))
      have hφX_meas : Measurable φX := by
        have hm1 : Measurable fun q : (Fin n → ℝ) × (Fin (d - n) → ℝ) ↦
            ∏ i : Fin n, f (X i, q.1 i) :=
          Finset.measurable_prod Finset.univ fun i _ ↦
            hf_meas.comp (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_fst))
        have hm2 : Measurable fun q : (Fin n → ℝ) × (Fin (d - n) → ℝ) ↦
            ψ (fun i ↦ (X i, q.1 i)) :=
          hψ.comp (measurable_pi_iff.mpr fun i ↦
            measurable_const.prodMk ((measurable_pi_apply i).comp measurable_fst))
        have hm3 : Measurable fun q : (Fin n → ℝ) × (Fin (d - n) → ℝ) ↦
            ENNReal.ofReal (cNorm * Real.exp (-(∑ j : Fin (d - n), q.2 j ^ 2) / (2 * c))) :=
          (measurable_const.mul (Real.measurable_exp.comp
            ((Finset.measurable_sum Finset.univ fun j _ ↦
              ((measurable_pi_apply j).comp measurable_snd).pow_const 2).neg.div_const
              (2 * c)))).ennreal_ofReal
        exact (hm1.mul hm2).mul hm3
      have hpt : ∀ b : E,
          gPtilde (X, b) * ψ (Φ (X, b)) =
            φX (fun i ↦ ⟪X i, b⟫, fun j ↦ ⟪(u j : E), b⟫) *
              ENNReal.ofReal (Real.sqrt (gramMat X).det) := fun b ↦ by
        dsimp only [gPtilde, φX, Φ]
        rw [norm_sq_sub_gramQuadForm_eq_sum_orthonormalBasis hX u b,
          ENNReal.ofReal_mul (mul_nonneg hcNorm_pos.le (Real.exp_pos _).le)]
        ring
      simp_rw [hpt]
      rw [lintegral_change_of_vars_fixed_X hnd hX u hφX_meas]
      refine lintegral_congr fun y ↦ ?_
      dsimp only [φX]
      rw [lintegral_const_mul _ (by
        exact (measurable_const.mul (Real.measurable_exp.comp
          ((Finset.measurable_sum Finset.univ fun j _ ↦
            (measurable_pi_apply j).pow_const 2).neg.div_const (2 * c)))).ennreal_ofReal),
        lintegral_gaussian_pi_eq_one (d - n) hc, mul_one]
    rw [lintegral_congr_ae hae_X]
    have hprod_meas : Measurable fun q : (Fin n → E) × (Fin n → ℝ) ↦
        (∏ i : Fin n, f (q.1 i, q.2 i)) * ψ (fun i ↦ (q.1 i, q.2 i)) := by
      have hm1 : Measurable fun q : (Fin n → E) × (Fin n → ℝ) ↦
          ∏ i : Fin n, f (q.1 i, q.2 i) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          hf_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
      have hm2 : Measurable fun q : (Fin n → E) × (Fin n → ℝ) ↦
          ψ (fun i ↦ (q.1 i, q.2 i)) :=
        hψ.comp (measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd))
      exact hm1.mul hm2
    rw [← lintegral_prod _ hprod_meas.aemeasurable]
    let eArrow := MeasurableEquiv.arrowProdEquivProdArrow E ℝ (Fin n)
    have hmp_arrow : MeasurePreserving eArrow (volume : Measure (Fin n → E × ℝ))
        ((volume : Measure (Fin n → E)).prod (volume : Measure (Fin n → ℝ))) := by
      simpa only [Measure.volume_eq_prod] using
        volume_measurePreserving_arrowProdEquivProdArrow E ℝ (Fin n)
    rw [← hmp_arrow.lintegral_comp hprod_meas]
    have hcomp_eq : ∀ D : Fin n → E × ℝ,
        (∏ i : Fin n, f ((eArrow D).1 i, (eArrow D).2 i)) *
          ψ (fun i ↦ ((eArrow D).1 i, (eArrow D).2 i)) =
          (∏ i : Fin n, f (D i)) * ψ D := fun D ↦ rfl
    simp_rw [hcomp_eq]
    have hsf_f : SigmaFinite ((volume : Measure (E × ℝ)).withDensity f) := by
      rw [hP_eq]; infer_instance
    have hpi_eq : Pn =
        (volume : Measure (Fin n → E × ℝ)).withDensity (fun D ↦ ∏ i : Fin n, f (D i)) := by
      rw [MeasureTheory.volume_pi,
        ← TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure (E × ℝ))) (fun _ ↦ hf_meas)]
      simp_rw [hP_eq]
      rfl
    have hprod_fD : Measurable fun D : Fin n → E × ℝ ↦ ∏ i : Fin n, f (D i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
    rw [hpi_eq, lintegral_withDensity_eq_lintegral_mul _ hprod_fD hψ]
    rfl
  have hPtilde_prob : IsProbabilityMeasure Ptilde := ⟨by
    have h1 := hPtilde_marg (ψ := fun _ ↦ 1) measurable_const
    simpa [Pn] using h1⟩
  have hPtilde_map : Ptilde.map Φ = Pn := Measure.ext fun A hA ↦ by
    rw [Measure.map_apply hΦ_meas hA, ← lintegral_indicator_one (hΦ_meas hA)]
    have hcomp : ∀ p : (Fin n → E) × E,
        (Φ ⁻¹' A).indicator (1 : (Fin n → E) × E → ℝ≥0∞) p =
          A.indicator (1 : (Fin n → E × ℝ) → ℝ≥0∞) (Φ p) := fun p ↦ by
      by_cases hp : Φ p ∈ A <;> simp [hp]
    simp_rw [hcomp]
    rw [hPtilde_marg (measurable_one.indicator hA), lintegral_indicator_one hA]
  -- Define rawQ, normalizing constant C, and Qtilde.
  let w : E → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (cNorm * Real.exp (-‖b‖ ^ 2 / (2 * c)))
  have hw_meas : Measurable w :=
    (measurable_const.mul (Real.measurable_exp.comp
      (((continuous_norm.measurable.pow_const 2).neg).div_const (2 * c)))).ennreal_ofReal
  have hw_pos : ∀ b : E, 0 < w b := fun b ↦
    ENNReal.ofReal_pos.mpr (mul_pos hcNorm_pos (Real.exp_pos _))
  let rawQ : (Fin n → E) × E → ℝ≥0∞ := fun p ↦ (∏ i : Fin n, f (p.1 i, ⟪p.1 i, p.2⟫)) * w p.2
  have hrawQ_meas : Measurable rawQ := hprod_f_meas.mul (hw_meas.comp measurable_snd)
  let rFun : (Fin n → E) × E → ℝ := fun p ↦
    invSqrtDetGramΩ 1 p.1 * Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c))
  have hrFun_meas : Measurable rFun :=
    ((measurable_invSqrtDetGramΩ 1).comp measurable_fst).mul
      (Real.measurable_exp.comp (hquad_meas.neg.div_const (2 * c)))
  have hrFun_nonneg : ∀ p, 0 ≤ rFun p := fun p ↦
    mul_nonneg (invSqrtDetGramΩ_nonneg Matrix.PosSemidef.one p.1) (Real.exp_pos _).le
  have hae_vol_li : ∀ᵐ p : (Fin n → E) × E ∂volProd, LinearIndependent ℝ p.1 := by
    rw [ae_iff]
    let bad : Set (Fin n → E) := {X | ¬ LinearIndependent ℝ X}
    have hbad_null : (volume : Measure (Fin n → E)) bad = 0 :=
      ae_iff.mp (ae_linearIndependent_volume_pi hnd)
    have hpre : {p : (Fin n → E) × E | ¬ LinearIndependent ℝ p.1} = bad ×ˢ Set.univ := by
      ext ⟨X, b⟩
      simp [bad]
    rw [hpre, Measure.prod_prod, hbad_null, zero_mul]
  have hae_Ptilde_li : ∀ᵐ p : (Fin n → E) × E ∂Ptilde, LinearIndependent ℝ p.1 :=
    withDensity_absolutelyContinuous volProd gPtilde hae_vol_li
  have hrawQ_ae : rawQ =ᵐ[volProd] fun p ↦ gPtilde p * ENNReal.ofReal (rFun p) := by
    filter_upwards [hae_vol_li] with p hp
    have hdet_pos : 0 < (gramMat p.1).det := gramMat_det_pos_of_linearIndependent hp
    have hsqrt_pos : 0 < Real.sqrt (gramMat p.1).det := Real.sqrt_pos.mpr hdet_pos
    have hmul_real :
        (cNorm * Real.exp (-(‖p.2‖ ^ 2 - gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫)) / (2 * c)) *
            Real.sqrt (gramMat p.1).det) * rFun p =
          cNorm * Real.exp (-‖p.2‖ ^ 2 / (2 * c)) := by
      dsimp only [rFun]
      rw [invSqrtDetGramΩ_eq_inv_sqrt Matrix.PosSemidef.one, ← gramMat_def]
      calc
        (cNorm * Real.exp (-(‖p.2‖ ^ 2 - gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫)) / (2 * c)) *
            Real.sqrt (gramMat p.1).det) *
            ((Real.sqrt (gramMat p.1).det)⁻¹ *
              Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c)))
            = cNorm *
                (Real.sqrt (gramMat p.1).det * (Real.sqrt (gramMat p.1).det)⁻¹) *
                (Real.exp (-(‖p.2‖ ^ 2 - gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫)) / (2 * c)) *
                  Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c))) := by ring
        _ = cNorm * 1 *
              Real.exp (-(‖p.2‖ ^ 2 - gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫)) / (2 * c) +
                -gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c)) := by
              rw [mul_inv_cancel₀ hsqrt_pos.ne', ← Real.exp_add]
        _ = cNorm * Real.exp (-‖p.2‖ ^ 2 / (2 * c)) := by
              rw [mul_one]
              congr 2
              ring
    dsimp only [rawQ, gPtilde, w]
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), hmul_real]
  let C : ℝ≥0∞ := ∫⁻ p, rawQ p ∂volProd
  have hC_eq : C = ∫⁻ p, ENNReal.ofReal (rFun p) ∂Ptilde := by
    dsimp only [C, Ptilde]
    rw [lintegral_congr_ae hrawQ_ae,
      lintegral_withDensity_eq_lintegral_mul _ hgPtilde_meas hrFun_meas.ennreal_ofReal]
    rfl
  let Eh : ℝ := ∫ D, invSqrtDetGramΩ 1 (fun i ↦ (D i).1) ∂Pn
  have hC_le_ofReal : C ≤ ENNReal.ofReal Eh := by
    rw [hC_eq]
    have hle_pt : (fun p ↦ ENNReal.ofReal (rFun p)) ≤ᵐ[Ptilde]
        fun p ↦ ENNReal.ofReal (invSqrtDetGramΩ 1 p.1) := by
      filter_upwards [hae_Ptilde_li] with p hp
      refine ENNReal.ofReal_le_ofReal ?_
      have hq_nn : 0 ≤ gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) :=
        gramQuadForm_nonneg_of_linearIndependent hp _
      have hexp_le : Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq_nn) (by positivity))
      exact mul_le_of_le_one_right (invSqrtDetGramΩ_nonneg Matrix.PosSemidef.one p.1) hexp_le
    have hm_inv : Measurable fun D : Fin n → E × ℝ ↦
        ENNReal.ofReal (invSqrtDetGramΩ 1 (fun i ↦ (D i).1)) :=
      ((measurable_invSqrtDetGramΩ 1).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))).ennreal_ofReal
    calc
      ∫⁻ p, ENNReal.ofReal (rFun p) ∂Ptilde
          ≤ ∫⁻ p, ENNReal.ofReal (invSqrtDetGramΩ 1 p.1) ∂Ptilde := lintegral_mono_ae hle_pt
      _ = ∫⁻ D, ENNReal.ofReal (invSqrtDetGramΩ 1 (fun i ↦ (D i).1)) ∂Pn :=
            hPtilde_marg hm_inv
      _ = ENNReal.ofReal Eh :=
            (ofReal_integral_eq_lintegral_ofReal hint
              (Filter.Eventually.of_forall fun _ ↦
                invSqrtDetGramΩ_nonneg Matrix.PosSemidef.one _)).symm
  have hC_ne_top : C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC_le_ofReal
  have hC_ne_zero : C ≠ 0 := by
    intro hC0
    rw [hC_eq, lintegral_eq_zero_iff hrFun_meas.ennreal_ofReal] at hC0
    have hfalse : ∀ᵐ p ∂Ptilde, False := by
      filter_upwards [hC0, hae_Ptilde_li] with p hp0 hli
      have hpos : 0 < rFun p := by
        dsimp only [rFun]
        rw [invSqrtDetGramΩ_def, ← gramMat_def]
        exact mul_pos (Real.rpow_pos_of_pos (gramMat_det_pos_of_linearIndependent hli) _)
          (Real.exp_pos _)
      exact (ENNReal.ofReal_pos.mpr hpos).ne' hp0
    simp [ae_iff] at hfalse
  have hC_toReal_pos : 0 < C.toReal := ENNReal.toReal_pos hC_ne_zero hC_ne_top
  have hEh_nonneg : 0 ≤ Eh :=
    integral_nonneg fun _ ↦ invSqrtDetGramΩ_nonneg Matrix.PosSemidef.one _
  have hC_toReal_le_Eh : C.toReal ≤ Eh := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hC_le_ofReal
    rwa [ENNReal.toReal_ofReal hEh_nonneg] at h
  have hEh_pos : 0 < Eh := lt_of_lt_of_le hC_toReal_pos hC_toReal_le_Eh
  let Qtilde : Measure ((Fin n → E) × E) := volProd.withDensity (fun p ↦ C⁻¹ * rawQ p)
  have hQtilde_prob : IsProbabilityMeasure Qtilde := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ hrawQ_meas]
    exact ENNReal.inv_mul_cancel hC_ne_zero hC_ne_top⟩
  have hQtilde_eq_Ptilde :
      Qtilde = Ptilde.withDensity (fun p ↦ ENNReal.ofReal (C.toReal⁻¹ * rFun p)) := by
    have hC_inv : C⁻¹ = ENNReal.ofReal C.toReal⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hC_toReal_pos, ENNReal.ofReal_toReal hC_ne_top]
    have hae_dens : (fun p ↦ C⁻¹ * rawQ p) =ᵐ[volProd]
        fun p ↦ gPtilde p * ENNReal.ofReal (C.toReal⁻¹ * rFun p) := by
      filter_upwards [hrawQ_ae] with p hp
      rw [hp, hC_inv, ← mul_assoc, mul_comm (ENNReal.ofReal C.toReal⁻¹), mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hC_toReal_pos.le)]
    dsimp only [Qtilde, Ptilde]
    rw [withDensity_congr_ae hae_dens]
    exact withDensity_mul volProd hgPtilde_meas (hrFun_meas.const_mul _).ennreal_ofReal
  -- Show Qtilde.map Φ ∈ noiselessLinearMixtures n d.
  let Z : E → ℝ≥0∞ := fun b ↦ ∫⁻ x : E, f (x, ⟪x, b⟫) ∂volume
  have hZ_meas : Measurable Z := by
    have hm : Measurable fun p : E × E ↦ f (p.2, ⟪p.2, p.1⟫) :=
      hf_meas.comp (measurable_snd.prodMk
        (continuous_inner.measurable.comp (measurable_snd.prodMk measurable_fst)))
    exact hm.lintegral_prod_right'
  have hZ_pow : ∀ b : E, ∫⁻ X : Fin n → E, ∏ i : Fin n, f (X i, ⟪X i, b⟫) ∂volume = Z b ^ n := by
    intro b
    have hm : Measurable fun x : E ↦ f (x, ⟪x, b⟫) :=
      hf_meas.comp (measurable_id.prodMk (continuous_id.inner continuous_const).measurable)
    rw [MeasureTheory.volume_pi,
      TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ (volume : Measure E)) (fun _ ↦ hm),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let νDens : E → ℝ≥0∞ := fun b ↦ C⁻¹ * Z b ^ n * w b
  have hνDens_meas : Measurable νDens :=
    ((hZ_meas.pow_const n).const_mul _).mul hw_meas
  let νMeas : Measure E := (volume : Measure E).withDensity νDens
  have hνMeas_prob : IsProbabilityMeasure νMeas := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hstep : ∫⁻ b : E, νDens b ∂volume = ∫⁻ p, C⁻¹ * rawQ p ∂volProd := by
      rw [lintegral_prod_symm _ (hrawQ_meas.const_mul _).aemeasurable]
      refine lintegral_congr fun b ↦ ?_
      dsimp only [νDens, rawQ]
      have hcomm : ∀ X : Fin n → E,
          C⁻¹ * ((∏ i : Fin n, f (X i, ⟪X i, b⟫)) * w b) =
            (C⁻¹ * w b) * ∏ i : Fin n, f (X i, ⟪X i, b⟫) := fun X ↦ by ring
      simp_rw [hcomm]
      have hm_b : Measurable fun X : Fin n → E ↦ ∏ i : Fin n, f (X i, ⟪X i, b⟫) :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          hf_meas.comp ((measurable_pi_apply i).prodMk
            ((continuous_id.inner continuous_const).measurable.comp (measurable_pi_apply i)))
      rw [lintegral_const_mul _ hm_b, hZ_pow b]
      ring
    rw [hstep, lintegral_const_mul _ hrawQ_meas]
    exact ENNReal.inv_mul_cancel hC_ne_zero hC_ne_top⟩
  let ν : ProbabilityMeasure E := ⟨νMeas, hνMeas_prob⟩
  have hZ_lt_top_ae_vol : ∀ᵐ b : E ∂volume, Z b < ⊤ := by
    have hlt : ∫⁻ b : E, νDens b ∂volume ≠ ⊤ := by
      rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ]
      exact measure_ne_top νMeas Set.univ
    filter_upwards [ae_lt_top hνDens_meas hlt] with b hb
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hpow_top : Z b ^ n = ⊤ := by
      rw [htop]
      exact ENNReal.top_pow (by omega)
    have hCinv_ne : C⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hC_ne_top
    have hν_top : νDens b = ⊤ := by
      dsimp only [νDens]
      rw [hpow_top, ENNReal.mul_top hCinv_ne, ENNReal.top_mul (hw_pos b).ne']
    exact hb.ne hν_top
  let good : Set E := {b | 0 < Z b ∧ Z b < ⊤}
  have hgood_meas : MeasurableSet good :=
    (hZ_meas measurableSet_Ioi).inter (hZ_meas measurableSet_Iio)
  let Kraw : ProbabilityTheory.Kernel E (E × ℝ) :=
    { toFun := fun b ↦
        ((volume : Measure E).withDensity fun x ↦ (Z b)⁻¹ * f (x, ⟪x, b⟫)).map
          (fun x ↦ (x, ⟪x, b⟫))
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        have hfun : (fun b : E ↦
            (((volume : Measure E).withDensity fun x ↦ (Z b)⁻¹ * f (x, ⟪x, b⟫)).map
              (fun x ↦ (x, ⟪x, b⟫))) s) =
            fun b : E ↦ ∫⁻ x : E,
              ((Z b)⁻¹ * f (x, ⟪x, b⟫)) * s.indicator 1 (x, ⟪x, b⟫) ∂volume := by
          ext b
          have hg_meas : Measurable fun x : E ↦ (x, ⟪x, b⟫) :=
            measurable_id.prodMk (continuous_id.inner continuous_const).measurable
          have hd_meas : Measurable fun x : E ↦ (Z b)⁻¹ * f (x, ⟪x, b⟫) :=
            (hf_meas.comp hg_meas).const_mul _
          have hind_meas :
              Measurable (((fun x : E ↦ (x, ⟪x, b⟫)) ⁻¹' s).indicator (1 : E → ℝ≥0∞)) :=
            measurable_one.indicator (hg_meas hs)
          rw [Measure.map_apply hg_meas hs, ← lintegral_indicator_one (hg_meas hs),
            lintegral_withDensity_eq_lintegral_mul _ hd_meas hind_meas]
          refine lintegral_congr fun x ↦ ?_
          dsimp only [Pi.mul_apply]
          congr 1
        rw [hfun]
        have hjoint : Measurable fun p : E × E ↦
            ((Z p.1)⁻¹ * f (p.2, ⟪p.2, p.1⟫)) * s.indicator 1 (p.2, ⟪p.2, p.1⟫) := by
          have hpair : Measurable fun p : E × E ↦ (p.2, ⟪p.2, p.1⟫) :=
            measurable_snd.prodMk
              (continuous_inner.measurable.comp (measurable_snd.prodMk measurable_fst))
          exact (((hZ_meas.comp measurable_fst).inv).mul (hf_meas.comp hpair)).mul
            ((measurable_one.indicator hs).comp hpair)
        exact hjoint.lintegral_prod_right' }
  let K : ProbabilityTheory.Kernel E (E × ℝ) :=
    ProbabilityTheory.Kernel.piecewise hgood_meas Kraw
      (ProbabilityTheory.Kernel.const E (Measure.dirac (0, 0)))
  have hK_markov : IsMarkovKernel K := ⟨fun b ↦ ⟨by
    rw [ProbabilityTheory.Kernel.piecewise_apply']
    split_ifs with hb
    · have hg_meas : Measurable fun x : E ↦ (x, ⟪x, b⟫) :=
        measurable_id.prodMk (continuous_id.inner continuous_const).measurable
      have hfb_meas : Measurable fun x : E ↦ f (x, ⟪x, b⟫) := hf_meas.comp hg_meas
      change (((volume : Measure E).withDensity fun x ↦ (Z b)⁻¹ * f (x, ⟪x, b⟫)).map
        (fun x ↦ (x, ⟪x, b⟫))) Set.univ = 1
      rw [Measure.map_apply hg_meas MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_const_mul _ hfb_meas]
      exact ENNReal.inv_mul_cancel hb.1.ne' hb.2.ne
    · simp⟩⟩
  let Qmap : ProbabilityMeasure (Fin n → E × ℝ) :=
    ⟨Qtilde.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr hQtilde_prob⟩
  have hQmap_mem : Qmap ∈ noiselessLinearMixtures n d := by
    rw [noiselessLinearMixtures_def]
    refine ⟨E, inferInstance, ν, K, hK_markov, ?_, fun A hA ↦ ?_⟩
    · refine Filter.Eventually.of_forall fun b ↦ ?_
      by_cases hb : b ∈ good
      · refine ⟨b, ?_⟩
        dsimp only [K]
        simp only [ProbabilityTheory.Kernel.piecewise_apply, hb, ↓reduceIte]
        have hg_meas : Measurable fun x : E ↦ (x, ⟪x, b⟫) :=
          measurable_id.prodMk (continuous_id.inner continuous_const).measurable
        have hset : MeasurableSet {z : E × ℝ | z.2 = ⟪z.1, b⟫} :=
          measurableSet_eq_fun measurable_snd
            ((continuous_id.inner continuous_const).measurable.comp measurable_fst)
        exact (ae_map_iff hg_meas.aemeasurable hset).mpr (Filter.Eventually.of_forall fun _ ↦ rfl)
      · refine ⟨0, ?_⟩
        dsimp only [K]
        simp only [ProbabilityTheory.Kernel.piecewise_apply, hb, ↓reduceIte,
          ProbabilityTheory.Kernel.const_apply, inner_zero_right]
        exact (ae_dirac_iff (measurableSet_eq_fun measurable_snd measurable_const)).mpr rfl
    · change (Qtilde.map Φ) A = ∫⁻ b : E, (Measure.pi fun _ : Fin n ↦ K b) A ∂νMeas
      rw [lintegral_withDensity_eq_lintegral_mul _ hνDens_meas
        (measurable_measure_pi_kernel_local n K hA)]
      dsimp only [Pi.mul_apply]
      have hae_b : ∀ᵐ b : E ∂volume,
          νDens b * (Measure.pi fun _ : Fin n ↦ K b) A =
            C⁻¹ * w b *
              ∫⁻ X : Fin n → E,
                (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) ∂volume := by
        filter_upwards [hZ_lt_top_ae_vol] with b hb_lt
        rcases eq_or_ne (Z b) 0 with hZ0 | hZne
        · have hpow0 : Z b ^ n = 0 := by
            rw [hZ0]
            exact zero_pow (by omega)
          have hlhs0 : νDens b * (Measure.pi fun _ : Fin n ↦ K b) A = 0 := by
            simp [νDens, hpow0]
          have hrhs0 :
              ∫⁻ X : Fin n → E,
                (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) ∂volume = 0 := by
            refine le_antisymm ?_ bot_le
            calc
              ∫⁻ X : Fin n → E,
                  (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) ∂volume
                  ≤ ∫⁻ X : Fin n → E, ∏ i : Fin n, f (X i, ⟪X i, b⟫) ∂volume :=
                    lintegral_mono fun X ↦ by
                      by_cases hX : Φ (X, b) ∈ A <;> simp [hX]
              _ = Z b ^ n := hZ_pow b
              _ = 0 := hpow0
          rw [hlhs0, hrhs0, mul_zero]
        · have hb_good : b ∈ good := ⟨pos_iff_ne_zero.mpr hZne, hb_lt⟩
          have hg_meas : Measurable fun x : E ↦ (x, ⟪x, b⟫) :=
            measurable_id.prodMk (continuous_id.inner continuous_const).measurable
          have hfb_meas : Measurable fun x : E ↦ f (x, ⟪x, b⟫) := hf_meas.comp hg_meas
          let μb : Measure E := (volume : Measure E).withDensity fun x ↦ (Z b)⁻¹ * f (x, ⟪x, b⟫)
          have hμb_prob : IsProbabilityMeasure μb := ⟨by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
              lintegral_const_mul _ hfb_meas]
            exact ENNReal.inv_mul_cancel hZne hb_lt.ne⟩
          have hKb : K b = μb.map (fun x ↦ (x, ⟪x, b⟫)) := by
            dsimp only [K]
            simp only [ProbabilityTheory.Kernel.piecewise_apply, hb_good, ↓reduceIte]
            rfl
          have hpi_map : (Measure.pi fun _ : Fin n ↦ K b) =
              (Measure.pi fun _ : Fin n ↦ μb).map (fun X : Fin n → E ↦ Φ (X, b)) := by
            simp_rw [hKb]
            exact (Measure.pi_map_pi (μ := fun _ : Fin n ↦ μb)
              (f := fun _ : Fin n ↦ fun x : E ↦ (x, ⟪x, b⟫))
              (fun _ ↦ hg_meas.aemeasurable)).symm
          have hpi_dens : Measure.pi (fun _ : Fin n ↦ μb) =
              (volume : Measure (Fin n → E)).withDensity
                (fun X ↦ ∏ i : Fin n, ((Z b)⁻¹ * f (X i, ⟪X i, b⟫))) := by
            rw [MeasureTheory.volume_pi]
            exact TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure E))
              (fun _ ↦ hfb_meas.const_mul _)
          have hΦb_meas : Measurable fun X : Fin n → E ↦ Φ (X, b) :=
            hΦ_meas.comp (measurable_id.prodMk measurable_const)
          have hprod_zb_meas :
              Measurable fun X : Fin n → E ↦ ∏ i : Fin n, ((Z b)⁻¹ * f (X i, ⟪X i, b⟫)) :=
            Finset.measurable_prod Finset.univ fun i _ ↦
              (hfb_meas.const_mul _).comp (measurable_pi_apply i)
          have hprod_fbA_meas :
              Measurable fun X : Fin n → E ↦
                (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) :=
            (Finset.measurable_prod Finset.univ fun i _ ↦
              hfb_meas.comp (measurable_pi_apply i)).mul
              ((measurable_one.indicator hA).comp hΦb_meas)
          have hKpiA : (Measure.pi fun _ : Fin n ↦ K b) A =
              (Z b ^ n)⁻¹ *
                ∫⁻ X : Fin n → E,
                  (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) ∂volume := by
            rw [hpi_map, Measure.map_apply hΦb_meas hA,
              ← lintegral_indicator_one (hΦb_meas hA), hpi_dens,
              lintegral_withDensity_eq_lintegral_mul _ hprod_zb_meas
                (measurable_one.indicator (hΦb_meas hA))]
            have hfac : ∀ X : Fin n → E,
                (∏ i : Fin n, ((Z b)⁻¹ * f (X i, ⟪X i, b⟫))) *
                    ((fun X' ↦ Φ (X', b)) ⁻¹' A).indicator 1 X =
                  (Z b ^ n)⁻¹ *
                    ((∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b))) := fun X ↦ by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ENNReal.inv_pow, mul_assoc]
              congr 2
            simp_rw [Pi.mul_apply, hfac]
            rw [lintegral_const_mul _ hprod_fbA_meas]
          rw [hKpiA]
          have hZn_ne0 : Z b ^ n ≠ 0 := pow_ne_zero n hZne
          have hZn_ne_top : Z b ^ n ≠ ⊤ := ENNReal.pow_ne_top hb_lt.ne
          dsimp only [νDens]
          calc
            C⁻¹ * Z b ^ n * w b *
                ((Z b ^ n)⁻¹ *
                  ∫⁻ X : Fin n → E,
                    (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) ∂volume)
                = C⁻¹ * w b * (Z b ^ n * (Z b ^ n)⁻¹) *
                    ∫⁻ X : Fin n → E,
                      (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) ∂volume := by
                    ring
            _ = C⁻¹ * w b *
                  ∫⁻ X : Fin n → E,
                    (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) ∂volume := by
                  rw [ENNReal.mul_inv_cancel hZn_ne0 hZn_ne_top, mul_one]
      rw [lintegral_congr_ae hae_b]
      have hpull : ∀ b : E,
          C⁻¹ * w b *
              ∫⁻ X : Fin n → E,
                (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) ∂volume =
            ∫⁻ X : Fin n → E, (C⁻¹ * rawQ (X, b)) * A.indicator 1 (Φ (X, b)) ∂volume := fun b ↦ by
        have hΦb_meas : Measurable fun X : Fin n → E ↦ Φ (X, b) :=
          hΦ_meas.comp (measurable_id.prodMk measurable_const)
        have hfbA_meas : Measurable fun X : Fin n → E ↦
            (∏ i : Fin n, f (X i, ⟪X i, b⟫)) * A.indicator 1 (Φ (X, b)) :=
          (Finset.measurable_prod Finset.univ fun i _ ↦
            hf_meas.comp ((measurable_pi_apply i).prodMk
              ((continuous_id.inner continuous_const).measurable.comp (measurable_pi_apply i)))).mul
            ((measurable_one.indicator hA).comp hΦb_meas)
        rw [← lintegral_const_mul _ hfbA_meas]
        refine lintegral_congr fun X ↦ ?_
        dsimp only [rawQ]
        ring
      simp_rw [hpull]
      have hrawQA_meas : Measurable fun p : (Fin n → E) × E ↦
          C⁻¹ * rawQ p * A.indicator 1 (Φ p) :=
        (hrawQ_meas.const_mul _).mul ((measurable_one.indicator hA).comp hΦ_meas)
      rw [← lintegral_prod_symm _ hrawQA_meas.aemeasurable,
        Measure.map_apply hΦ_meas hA, ← lintegral_indicator_one (hΦ_meas hA)]
      dsimp only [Qtilde, volProd]
      rw [lintegral_withDensity_eq_lintegral_mul _ (hrawQ_meas.const_mul _)
        (measurable_one.indicator (hΦ_meas hA))]
      refine lintegral_congr fun p ↦ ?_
      dsimp only [Pi.mul_apply]
      congr 1
  -- Step 3 (fixed c): TV bound and pushforward to P^n.
  have hlam_le_tv : lambdaLin n d P ≤ tvProb Qtilde Ptilde := by
    calc
      lambdaLin n d P ≤ tvProb Pn Qmap.toMeasure := lambdaLin_le P hQmap_mem
      _ = tvProb (Ptilde.map Φ) (Qtilde.map Φ) := by rw [hPtilde_map]; rfl
      _ ≤ tvProb Ptilde Qtilde := tvProb_map_le hΦ_meas
      _ = tvProb Qtilde Ptilde := tvProb_comm Ptilde Qtilde
  let densQP : (Fin n → E) × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (C.toReal⁻¹ * rFun p)
  have hdensQP_meas : Measurable densQP := (hrFun_meas.const_mul _).ennreal_ofReal
  have hdensQP_int : Integrable densQP Ptilde := by
    refine ⟨hdensQP_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ p, ‖densQP p‖ₑ ∂Ptilde) < ⊤
    have h1 : ∫⁻ p, densQP p ∂Ptilde = 1 := by
      rw [← Measure.restrict_univ (μ := Ptilde), ← withDensity_apply _ MeasurableSet.univ,
        ← hQtilde_eq_Ptilde]
      exact measure_univ
    simp [h1]
  have htv_eq : tvProb Qtilde Ptilde =
      ∫ p, max (1 - C.toReal⁻¹ * rFun p) 0 ∂Ptilde := by
    rw [hQtilde_eq_Ptilde]
    have hprob_d : IsProbabilityMeasure (Ptilde.withDensity densQP) := by
      rwa [← hQtilde_eq_Ptilde]
    rw [tvProb_withDensity_self_eq_integral_max hdensQP_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [densQP]
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hC_toReal_pos.le) (hrFun_nonneg p))]
  let term1P : (Fin n → E) × E → ℝ := fun p ↦ max (1 - invSqrtDetGramΩ 1 p.1 / Eh) 0
  let term2P : (Fin n → E) × E → ℝ := fun p ↦
    1 - Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c))
  have hterm0_int : Integrable (fun p ↦ max (1 - C.toReal⁻¹ * rFun p) 0) Ptilde := by
    refine Integrable.of_bound
      ((measurable_const.sub (hrFun_meas.const_mul _)).max
        measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    have hnn : 0 ≤ C.toReal⁻¹ * rFun p :=
      mul_nonneg (inv_nonneg.mpr hC_toReal_pos.le) (hrFun_nonneg p)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) zero_le_one
  have hterm1_int : Integrable term1P Ptilde := by
    refine Integrable.of_bound
      ((measurable_const.sub (((measurable_invSqrtDetGramΩ 1).comp measurable_fst).div_const Eh))
        |>.max measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    have hnn : 0 ≤ invSqrtDetGramΩ 1 p.1 / Eh :=
      div_nonneg (invSqrtDetGramΩ_nonneg Matrix.PosSemidef.one p.1) hEh_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) zero_le_one
  have hterm2_int : Integrable term2P Ptilde := by
    refine Integrable.of_bound
      ((measurable_const.sub (Real.measurable_exp.comp
        (hquad_meas.neg.div_const (2 * c)))).aestronglyMeasurable) 1 ?_
    filter_upwards [hae_Ptilde_li] with p hp
    have hq_nn : 0 ≤ gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) :=
      gramQuadForm_nonneg_of_linearIndependent hp _
    have hexp_pos : 0 < Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c)) :=
      Real.exp_pos _
    have hexp_le : Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq_nn) (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have htv_le : tvProb Qtilde Ptilde ≤
      (∫ p, term1P p ∂Ptilde) + ∫ p, term2P p ∂Ptilde := by
    rw [htv_eq, ← integral_add hterm1_int hterm2_int]
    refine integral_mono_ae hterm0_int (hterm1_int.add hterm2_int) ?_
    filter_upwards [hae_Ptilde_li] with p hp
    have hq_nn : 0 ≤ gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) :=
      gramQuadForm_nonneg_of_linearIndependent hp _
    have hb_pos : 0 ≤ Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c)) :=
      (Real.exp_pos _).le
    have hb_le : Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq_nn) (by positivity))
    have hinv_le : Eh⁻¹ ≤ C.toReal⁻¹ :=
      inv_anti₀ hC_toReal_pos hC_toReal_le_Eh
    have hprod_le :
        (invSqrtDetGramΩ 1 p.1 / Eh) *
            Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c)) ≤
          C.toReal⁻¹ * rFun p := by
      dsimp only [rFun]
      rw [div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hinv_le (hrFun_nonneg p)
    have hstep1 : max (1 - C.toReal⁻¹ * rFun p) 0 ≤
        max (1 - (invSqrtDetGramΩ 1 p.1 / Eh) *
          Real.exp (-gramQuadForm p.1 (fun i ↦ ⟪p.1 i, p.2⟫) / (2 * c))) 0 :=
      max_le_max_right 0 (by linarith)
    exact hstep1.trans (max_one_sub_mul_le hb_pos hb_le)
  have hterm1_eq : ∫ p, term1P p ∂Ptilde =
      ∫ D, max (1 - invSqrtDetGramΩ 1 (fun i ↦ (D i).1) / Eh) 0 ∂Pn := by
    have hm : Measurable fun D : Fin n → E × ℝ ↦
        max (1 - invSqrtDetGramΩ 1 (fun i ↦ (D i).1) / Eh) 0 :=
      (measurable_const.sub (((measurable_invSqrtDetGramΩ 1).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)))
        |>.div_const Eh)).max measurable_const
    rw [← hPtilde_map, integral_map hΦ_meas.aemeasurable hm.aestronglyMeasurable]
  have hterm2_eq : ∫ p, term2P p ∂Ptilde =
      ∫ D, (1 - Real.exp (-gramQuadForm (fun i ↦ (D i).1) (fun i ↦ (D i).2) / (2 * c))) ∂Pn := by
    have hm : Measurable fun D : Fin n → E × ℝ ↦
        1 - Real.exp (-gramQuadForm (fun i ↦ (D i).1) (fun i ↦ (D i).2) / (2 * c)) :=
      measurable_const.sub (Real.measurable_exp.comp
        (((measurable_gramQuadForm n d).comp
          ((measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
            (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))))
          |>.neg.div_const (2 * c)))
    rw [← hPtilde_map, integral_map hΦ_meas.aemeasurable hm.aestronglyMeasurable]
  have hsym : ∫ D, max (1 - invSqrtDetGramΩ 1 (fun i ↦ (D i).1) / Eh) 0 ∂Pn =
      (1 / 2 : ℝ) * ∫ D, |invSqrtDetGramΩ 1 (fun i ↦ (D i).1) / Eh - 1| ∂Pn :=
    integral_max_one_sub_div_eq_half_abs hint hEh_pos
  calc
    lambdaLin n d P ≤ tvProb Qtilde Ptilde := hlam_le_tv
    _ ≤ (∫ p, term1P p ∂Ptilde) + ∫ p, term2P p ∂Ptilde := htv_le
    _ = (1 / 2) * ∫ D, |invSqrtDetGramΩ 1 (fun i ↦ (D i).1) / Eh - 1| ∂Pn +
          ∫ D, (1 - Real.exp
            (-gramQuadForm (fun i ↦ (D i).1) (fun i ↦ (D i).2) / (2 * c))) ∂Pn := by
        rw [hterm1_eq, hterm2_eq, hsym]

/-- Identity-matrix (`Ω = 1`) case of the inverse-determinant bound on `lambdaLin` for
`1 ≤ n ≤ d`, obtained by sending `c → ∞` via dominated convergence. -/
private lemma lambdaLin_le_half_integral_abs_invSqrtDetGramΩ_one {n d : ℕ}
    (hn : 1 ≤ n) (hnd : n ≤ d)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hP : (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ≪ volume)
    (hint : Integrable (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      invSqrtDetGramΩ 1 (fun i ↦ (D i).1))
      (Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))) :
    lambdaLin n d P ≤
      (1 / 2) * ∫ D,
        |invSqrtDetGramΩ 1 (fun i ↦ (D i).1) /
          (∫ D', invSqrtDetGramΩ 1 (fun i ↦ (D' i).1)
            ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))) - 1|
        ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Pn : Measure (Fin n → E × ℝ) := Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))
  let A : (Fin n → E × ℝ) → ℝ := fun D ↦ gramQuadForm (fun i ↦ (D i).1) (fun i ↦ (D i).2)
  have hA_meas : Measurable A :=
    (measurable_gramQuadForm n d).comp
      ((measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)))
  let F : ℕ → (Fin n → E × ℝ) → ℝ := fun k D ↦
    1 - Real.exp (-A D / (2 * ((k : ℝ) + 1)))
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) Pn := fun k ↦
    (measurable_const.sub (Real.measurable_exp.comp
      (hA_meas.neg.div_const (2 * ((k : ℝ) + 1))))).aestronglyMeasurable
  have hF_bound : ∀ k : ℕ, ∀ᵐ D ∂Pn, ‖F k D‖ ≤ (1 : ℝ) := fun k ↦ by
    filter_upwards [ae_linearIndependent_of_absCont hnd hP] with D hD
    have hAnn : 0 ≤ A D := gramQuadForm_nonneg_of_linearIndependent hD _
    have hk_pos : 0 < 2 * ((k : ℝ) + 1) := by positivity
    have hexp_pos : 0 < Real.exp (-A D / (2 * ((k : ℝ) + 1))) := Real.exp_pos _
    have hexp_le : Real.exp (-A D / (2 * ((k : ℝ) + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hAnn) hk_pos.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [F]; linarith)]
    dsimp only [F]
    linarith
  have hF_lim : ∀ᵐ D ∂Pn, Tendsto (fun k : ℕ ↦ F k D) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun D ↦ ?_
    have hdiv : Tendsto (fun k : ℕ ↦ -A D / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
      exact tendsto_const_nhds.div_atTop hden
    have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-A D / (2 * ((k : ℝ) + 1)))) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hdiv
      rw [Real.exp_zero] at h
      exact h
    have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - Real.exp (-A D / (2 * ((k : ℝ) + 1))))
        atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hexp
    simpa [F] using hsub
  have htend : Tendsto (fun k : ℕ ↦ ∫ D, F k D ∂Pn) atTop (𝓝 0) := by
    simpa [integral_zero] using
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        hF_meas (integrable_const 1) hF_bound hF_lim
  set rhs : ℝ :=
    (1 / 2) * ∫ D,
      |invSqrtDetGramΩ 1 (fun i ↦ (D i).1) /
        (∫ D', invSqrtDetGramΩ 1 (fun i ↦ (D' i).1) ∂Pn) - 1| ∂Pn
  have hseq : ∀ k : ℕ, lambdaLin n d P ≤ rhs + ∫ D, F k D ∂Pn := fun k ↦
    lambdaLin_le_fixed_c_one hn hnd P hP hint (c := (k : ℝ) + 1) (by positivity)
  have htend_rhs : Tendsto (fun k : ℕ ↦ rhs + ∫ D, F k D ∂Pn) atTop (𝓝 rhs) := by
    simpa [add_zero] using tendsto_const_nhds.add htend
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hseq)

private lemma posDef_sqrt_linearEquiv {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef) :
    let A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Ω
    Aᵀ * A = Ω ∧
      ∃ eA : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
        ∀ x : EuclideanSpace ℝ (Fin d), eA x = Matrix.toEuclideanLin A x := by
  dsimp only
  let A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Ω
  have hA_psd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ω)
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_psd.isHermitian.eq
  have hAA : A * A = Ω := by
    have hmul : A * Aᵀ = Ω := hΩ.posSemidef.sqrt_mul_transpose_sqrt
    rwa [hAT] at hmul
  have hATA : Aᵀ * A = Ω := by rw [hAT, hAA]
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    have hΩ0 : Ω.det = 0 := by
      rw [← hAA, Matrix.det_mul, h0, zero_mul]
    exact hΩ.det_pos.ne' hΩ0
  let eA : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofLinearMap (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin A⁻¹)
      (by
        ext x j
        simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_det_ne)])
      (by
        ext x j
        simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_det_ne)])
  exact ⟨hATA, eA, fun _ ↦ rfl⟩

private lemma map_linearEquiv_absCont {d : ℕ}
    (eA : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hP : (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ≪ volume) :
    ((P.map fun z ↦ (eA z.1, z.2) : ProbabilityMeasure _ ) :
        Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ≪ volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E × ℝ → E × ℝ := fun z ↦ (eA z.1, z.2)
  have heA_meas : Measurable (eA : E → E) :=
    (eA : E →ₗ[ℝ] E).continuous_of_finiteDimensional.measurable
  have hg_meas : Measurable g := (heA_meas.comp measurable_fst).prodMk measurable_snd
  have hP_map : ((P.map g : ProbabilityMeasure (E × ℝ)) : Measure (E × ℝ)) =
      (P : Measure (E × ℝ)).map g := ProbabilityMeasure.toMeasure_map P
  rw [hP_map]
  have hqmp_eA : QuasiMeasurePreserving (eA : E → E) (volume : Measure E) (volume : Measure E) :=
    Measure.LinearMap.quasiMeasurePreserving (volume : Measure E) (eA : E →ₗ[ℝ] E)
      (LinearEquiv.isUnit_det' eA).ne_zero
  have hvol_map : (volume : Measure (E × ℝ)).map g ≪ volume := by
    have hg_eq : g = Prod.map (eA : E → E) id := by ext ⟨x, y⟩ <;> rfl
    have hprod : (volume : Measure (E × ℝ)).map g =
        ((volume : Measure E).map (eA : E → E)).prod (volume : Measure ℝ) := by
      rw [hg_eq, Measure.volume_eq_prod,
        ← Measure.map_prod_map (volume : Measure E) (volume : Measure ℝ) heA_meas measurable_id,
        Measure.map_id]
    rw [hprod, Measure.volume_eq_prod]
    exact hqmp_eA.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  exact (hP.map hg_meas).trans hvol_map

/-- Automatic positivity of `E[h_Ω(X)]` under `n ≤ d`, `P ≪ volume`, `Ω ≻ 0`, and
integrability of `h_Ω(X)`. -/
theorem integral_invSqrtDetGramΩ_pos {n d : ℕ} (hnd : n ≤ d)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hP : (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ≪ volume)
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    (hint : Integrable (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      invSqrtDetGramΩ Ω (fun i ↦ (D i).1))
      (Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))) :
    0 < ∫ D, invSqrtDetGramΩ Ω (fun i ↦ (D i).1)
      ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Pn : Measure (Fin n → E × ℝ) := Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))
  obtain ⟨hATA, eA, heA⟩ := posDef_sqrt_linearEquiv hΩ
  have hh_pos : ∀ᵐ D ∂Pn, 0 < invSqrtDetGramΩ Ω (fun i ↦ (D i).1) := by
    filter_upwards [ae_linearIndependent_of_absCont hnd hP] with D hD
    rw [← hATA, invSqrtDetGramΩ_factor, invSqrtDetGramΩ_def, ← gramMat_def]
    have hliA : LinearIndependent ℝ (fun i ↦ Matrix.toEuclideanLin (CFC.sqrt Ω) (D i).1) := by
      have hfun : (fun i ↦ Matrix.toEuclideanLin (CFC.sqrt Ω) (D i).1) =
          eA ∘ fun i ↦ (D i).1 := funext fun i ↦ (heA _).symm
      rw [hfun]
      exact hD.map' (eA : E →ₗ[ℝ] E) eA.ker
    exact Real.rpow_pos_of_pos (gramMat_det_pos_of_linearIndependent hliA) _
  rw [integral_pos_iff_support_of_nonneg_ae (hh_pos.mono fun _ h ↦ h.le) hint]
  have hcompl : Pn (Function.support fun D ↦ invSqrtDetGramΩ Ω (fun i ↦ (D i).1))ᶜ = 0 := by
    refine measure_mono_null (fun D hD ↦ ?_) (ae_iff.mp hh_pos)
    simp only [mem_compl_iff, Function.mem_support, not_not] at hD
    simp [hD]
  have hmeas : NullMeasurableSet
      (Function.support fun D ↦ invSqrtDetGramΩ Ω (fun i ↦ (D i).1)) Pn :=
    (hint.aemeasurable.nullMeasurable (measurableSet_singleton (0 : ℝ))).compl
  have h1 : Pn (Function.support fun D ↦ invSqrtDetGramΩ Ω (fun i ↦ (D i).1)) = 1 := by
    have hadd := measure_add_measure_compl₀ hmeas
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  rw [h1]
  exact zero_lt_one

/-- **General inverse-determinant upper bound on `lambdaLin`**: for any distribution `P` on
`ℝ^d × ℝ` with a Lebesgue density, any `n ≤ d`, and any positive definite matrix `Ω ∈ ℝ^{d × d}`
with `E[h_Ω(X)] < ∞`, `lambdaLin n d P ≤ (1 / 2) * E[|h_Ω(X) / E[h_Ω(X)] - 1|]`. -/
theorem lambdaLin_le_half_integral_abs_invSqrtDetGramΩ {n d : ℕ} (hnd : n ≤ d)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hP : (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ≪ volume)
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    (hint : Integrable (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      invSqrtDetGramΩ Ω (fun i ↦ (D i).1))
      (Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))) :
    lambdaLin n d P ≤
      (1 / 2) * ∫ D,
        |invSqrtDetGramΩ Ω (fun i ↦ (D i).1) /
          (∫ D', invSqrtDetGramΩ Ω (fun i ↦ (D' i).1)
            ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))) - 1|
        ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lambdaLin_zero_eq_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hATA, eA, heA⟩ := posDef_sqrt_linearEquiv hΩ
  let g : E × ℝ → E × ℝ := fun z ↦ (eA z.1, z.2)
  let gn : (Fin n → E × ℝ) → (Fin n → E × ℝ) := fun D i ↦ g (D i)
  have heA_meas : Measurable (eA : E → E) :=
    (eA : E →ₗ[ℝ] E).continuous_of_finiteDimensional.measurable
  have hg_meas : Measurable g := (heA_meas.comp measurable_fst).prodMk measurable_snd
  have hgn_meas : Measurable gn :=
    measurable_pi_iff.mpr fun i ↦ hg_meas.comp (measurable_pi_apply i)
  let P' : ProbabilityMeasure (E × ℝ) := P.map g
  have hP'_ac : (P' : Measure (E × ℝ)) ≪ volume := map_linearEquiv_absCont eA hP
  have hmap_pi :
      (Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))).map gn =
        Measure.pi fun _ : Fin n ↦ (P' : Measure (E × ℝ)) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n ↦ (P : Measure (E × ℝ)))
      (f := fun _ : Fin n ↦ g) (fun _ ↦ hg_meas.aemeasurable)
    simpa only [P', ProbabilityMeasure.toMeasure_map, gn] using h
  have hh_comp : ∀ D : Fin n → E × ℝ,
      invSqrtDetGramΩ 1 (fun i ↦ (gn D i).1) = invSqrtDetGramΩ Ω (fun i ↦ (D i).1) := fun D ↦ by
    dsimp only [gn, g]
    simp_rw [heA]
    rw [← invSqrtDetGramΩ_factor, hATA]
  have hh1_meas : Measurable fun D : Fin n → E × ℝ ↦ invSqrtDetGramΩ 1 (fun i ↦ (D i).1) :=
    (measurable_invSqrtDetGramΩ 1).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hint' : Integrable (fun D : Fin n → E × ℝ ↦ invSqrtDetGramΩ 1 (fun i ↦ (D i).1))
      (Measure.pi fun _ : Fin n ↦ (P' : Measure (E × ℝ))) := by
    rw [← hmap_pi, integrable_map_measure hh1_meas.aestronglyMeasurable hgn_meas.aemeasurable]
    simpa only [Function.comp_def, hh_comp] using hint
  have hmean_eq :
      ∫ D', invSqrtDetGramΩ 1 (fun i ↦ (D' i).1)
          ∂(Measure.pi fun _ : Fin n ↦ (P' : Measure (E × ℝ))) =
        ∫ D', invSqrtDetGramΩ Ω (fun i ↦ (D' i).1)
          ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))) := by
    rw [← hmap_pi, integral_map hgn_meas.aemeasurable hh1_meas.aestronglyMeasurable]
    simp_rw [hh_comp]
    rfl
  have hbound := lambdaLin_le_half_integral_abs_invSqrtDetGramΩ_one hn hnd P' hP'_ac hint'
  have hlam_eq : lambdaLin n d P' = lambdaLin n d P := lambdaLin_map_linearEquiv eA P
  rw [hlam_eq, hmean_eq] at hbound
  set Eh : ℝ := ∫ D', invSqrtDetGramΩ Ω (fun i ↦ (D' i).1)
    ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ)))
  have habs_meas : Measurable fun D : Fin n → E × ℝ ↦
      |invSqrtDetGramΩ 1 (fun i ↦ (D i).1) / Eh - 1| :=
    continuous_abs.measurable.comp ((hh1_meas.div_const Eh).sub measurable_const)
  have habs_eq :
      ∫ D, |invSqrtDetGramΩ 1 (fun i ↦ (D i).1) / Eh - 1|
          ∂(Measure.pi fun _ : Fin n ↦ (P' : Measure (E × ℝ))) =
        ∫ D, |invSqrtDetGramΩ Ω (fun i ↦ (D i).1) / Eh - 1|
          ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))) := by
    rw [← hmap_pi, integral_map hgn_meas.aemeasurable habs_meas.aestronglyMeasurable]
    simp_rw [hh_comp]
    rfl
  rwa [habs_eq] at hbound

end GeneralBound

/-! ### 3. Gaussian Marginal Error Bound (`cor:Gaussian-error`) -/

section GaussianError

/-- **Gaussian covariate bound on `lambdaLin`**: for any distribution `P` on `ℝ^d × ℝ` with a
Lebesgue density whose covariate marginal is `N(0, S)` with `S ≻ 0`, if `n + 2 ≤ d` then
`lambdaLin n d P ≤ (1 / 2) * √(n / (d - n - 1))`. -/
theorem lambdaLin_le_gaussian_error {n d : ℕ} (hd : n + 2 ≤ d)
    (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hP : (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ≪ volume)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (hPX : (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).map Prod.fst =
      ProbabilityTheory.multivariateGaussian 0 S) :
    lambdaLin n d P ≤ (1 / 2) * Real.sqrt ((n : ℝ) / ((d : ℝ) - (n : ℝ) - 1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hnd : n ≤ d := by omega
  have hd1 : n + 1 ≤ d := by omega
  have hSinv : S⁻¹.PosDef := hS.inv
  let proj : (Fin n → E × ℝ) → (Fin n → E) := fun D i ↦ (D i).1
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hmap_pi :
      (Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))).map proj =
        Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n ↦ (P : Measure (E × ℝ)))
      (f := fun _ : Fin n ↦ (Prod.fst : E × ℝ → E)) (fun _ ↦ measurable_fst.aemeasurable)
    change (Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))).map (fun D i ↦ (D i).1) = _
    rw [h]
    congr 1
    funext _
    exact hPX
  have hint_G : Integrable (invSqrtDetGramΩ S⁻¹)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) :=
    integrable_invSqrtDetGramΩ_gaussian hS hd1
  have hint : Integrable (fun D : Fin n → E × ℝ ↦ invSqrtDetGramΩ S⁻¹ (fun i ↦ (D i).1))
      (Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))) := by
    have h := hint_G
    rw [← hmap_pi,
      integrable_map_measure (measurable_invSqrtDetGramΩ S⁻¹).aestronglyMeasurable
        hproj_meas.aemeasurable] at h
    exact h
  have hmean_eq :
      ∫ D', invSqrtDetGramΩ S⁻¹ (fun i ↦ (D' i).1)
          ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))) =
        ∫ X', invSqrtDetGramΩ S⁻¹ X'
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) := by
    rw [← hmap_pi,
      integral_map hproj_meas.aemeasurable (measurable_invSqrtDetGramΩ S⁻¹).aestronglyMeasurable]
  set Eh : ℝ := ∫ X', invSqrtDetGramΩ S⁻¹ X'
    ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S)
  have habs_eq :
      ∫ D, |invSqrtDetGramΩ S⁻¹ (fun i ↦ (D i).1) / Eh - 1|
          ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))) =
        ∫ X, |invSqrtDetGramΩ S⁻¹ X / Eh - 1|
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) := by
    have hm : Measurable fun X : Fin n → E ↦ |invSqrtDetGramΩ S⁻¹ X / Eh - 1| :=
      continuous_abs.measurable.comp
        (((measurable_invSqrtDetGramΩ S⁻¹).div_const Eh).sub measurable_const)
    rw [← hmap_pi, integral_map hproj_meas.aemeasurable hm.aestronglyMeasurable]
  calc
    lambdaLin n d P
        ≤ (1 / 2) * ∫ D,
            |invSqrtDetGramΩ S⁻¹ (fun i ↦ (D i).1) /
              (∫ D', invSqrtDetGramΩ S⁻¹ (fun i ↦ (D' i).1)
                ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ)))) - 1|
            ∂(Measure.pi fun _ : Fin n ↦ (P : Measure (E × ℝ))) :=
          lambdaLin_le_half_integral_abs_invSqrtDetGramΩ hnd P hP hSinv hint
    _ = (1 / 2) * ∫ X, |invSqrtDetGramΩ S⁻¹ X / Eh - 1|
          ∂(Measure.pi fun _ : Fin n ↦ ProbabilityTheory.multivariateGaussian 0 S) := by
          rw [hmean_eq, habs_eq]
    _ ≤ (1 / 2) * Real.sqrt ((n : ℝ) / ((d : ℝ) - (n : ℝ) - 1)) :=
          half_integral_abs_invSqrtDetGramΩ_ratio_sub_one_le_gaussian hS hd

end GaussianError

end Papers.arxiv_2502_06765
