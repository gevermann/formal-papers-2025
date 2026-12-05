module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Xiangyu Chang, Xi Chen, "A
   Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching",
   arXiv:2510.10945, https://arxiv.org/abs/2510.10945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2510_10945.MatrixAndConvexLemmas

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Convergence Analysis for Convex Quadratic Objectives

Formalizes Sections 2.3–2.4 and Section 3 of Haishan Ye, Xiangyu Chang, and Xi Chen, *A Unified
Zeroth-Order Optimization Framework via Oblivious Randomized Sketching* (`arXiv:2510.10945`),
under standard Lean axioms:

* **Measurability and union-bound helpers** reusable in Sections 4 and 5:
  `measureReal_inter_ge`, `measureReal_iInter_ge`, `measurableSet_obliviousSketch_event`.
* **Lemma `lem:g_prop`** (`Sec2_Problem_Setting.tex:83-91`, `appendix.tex:3-23`):
  `zoNoiseVec`, `zoGradEst_eq_of_isConvexQuadratic`.
* **Eq. `eq:sta` (sharp repaired form)** (`Sec2_Problem_Setting.tex:146-150`, correcting the
  spurious `/ 4` factor in the source paper):
  `opNorm_sketch_posSemidef_le_of_event`, `opNorm_sketch_posSemidef_high_prob`.
* **Lemma `lemma:bound_phi`** (`Sec3_convegence_convex_quad.tex:41-52`, `appendix.tex:26-65`):
  `quadratic_one_step_bound`.
* **Lemma `lem:ske`** (`Sec3_convegence_convex_quad.tex:79-88`, `appendix.tex:67-123`):
  `sketch_vec_norm_sq_bounds_of_event`, `sketch_vec_norm_sq_high_prob`,
  `lem_ske_union_bound` (repaired union-bound probability `1 - 2 * δ`), `lem_ske_half_delta`.
* **Theorem `thm:main`** (`Sec3_convegence_convex_quad.tex:92-103`, `appendix.tex:320-355`):
  `thm_main_step_of_events`, `thm_main`, `thm_main_two_delta`.
* **Corollary `cor:main`** (`Sec3_convegence_convex_quad.tex:178-193`, `appendix.tex:357-380`):
  `cor_main_telescope_pow`, `cor_main_telescope`, `cor_main_iter_and_query`,
  `cor_main_high_prob`, `cor_main_complexity_bounds`.
-/

public section

namespace Papers.arxiv_2510_10945

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open MeasureTheory Set

/-! ### 1. Measurability and Union-Bound Helpers -/

/-- Two-event union bound in terms of `Measure.real`: if `P` is a probability measure, `E₂` is
measurable, `1 - δ₁ ≤ P.real E₁`, and `1 - δ₂ ≤ P.real E₂`, then
`1 - (δ₁ + δ₂) ≤ P.real (E₁ ∩ E₂)`. -/
theorem measureReal_inter_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Set Ω} {δ₁ δ₂ : ℝ}
    (hE₂ : MeasurableSet E₂) (h₁ : 1 - δ₁ ≤ P.real E₁) (h₂ : 1 - δ₂ ≤ P.real E₂) :
    1 - (δ₁ + δ₂) ≤ P.real (E₁ ∩ E₂) := by
  have hadd : P.real (E₁ ∩ E₂) + P.real (E₁ \ E₂) = P.real E₁ := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      measure_inter_add_sdiff E₁ hE₂]
  have hdiff_le : P.real (E₁ \ E₂) ≤ P.real E₂ᶜ :=
    measureReal_mono (Set.sdiff_subset_compl E₁ E₂)
  have hcompl : P.real E₂ᶜ = 1 - P.real E₂ := by
    rw [measureReal_compl hE₂]
    simp [Measure.real, measure_univ]
  linarith

/-- Finite union bound over `Fin n` in terms of `Measure.real`: if `P` is a probability measure,
each `E i` is measurable, and `1 - δ i ≤ P.real (E i)`, then
`1 - ∑ i, δ i ≤ P.real (⋂ i, E i)`. -/
theorem measureReal_iInter_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ {n : ℕ} {E : Fin n → Set Ω} {δ : Fin n → ℝ},
      (∀ i, MeasurableSet (E i)) → (∀ i, 1 - δ i ≤ P.real (E i)) →
      1 - ∑ i : Fin n, δ i ≤ P.real (⋂ i : Fin n, E i)
  | 0, E, δ, _, _ => by
      simp [Measure.real, measure_univ]
  | n + 1, E, δ, hE, hP => by
      have hih := measureReal_iInter_ge (P := P) (n := n)
        (E := fun i : Fin n ↦ E i.castSucc) (δ := fun i : Fin n ↦ δ i.castSucc)
        (fun i ↦ hE i.castSucc) (fun i ↦ hP i.castSucc)
      have hinter : (⋂ i : Fin (n + 1), E i) =
          (⋂ i : Fin n, E i.castSucc) ∩ E (Fin.last n) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_inter_iff]
        constructor
        · intro h
          exact ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩
        · rintro ⟨h1, h2⟩ i
          exact Fin.lastCases h2 h1 i
      rw [hinter, Fin.sum_univ_castSucc]
      exact measureReal_inter_ge (hE (Fin.last n)) hih (hP (Fin.last n))

/-- The `L2Operator` norm on `Matrix (Fin d) (Fin d) ℝ` is measurable with respect to the
product sigma-algebra on `Matrix (Fin d) (Fin d) ℝ`. -/
private lemma measurable_l2OpNorm_matrix {d : ℕ} :
    Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ‖M‖) := by
  let L : (Fin d → Fin d → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun M N ↦ by
        ext x i
        change (Matrix.toEuclideanLin (Matrix.of (M + N)) x).ofLp i =
          (Matrix.toEuclideanLin (Matrix.of M) x).ofLp i +
            (Matrix.toEuclideanLin (Matrix.of N) x).ofLp i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        ext x i
        change (Matrix.toEuclideanLin (Matrix.of (c • M)) x).ofLp i =
          c * (Matrix.toEuclideanLin (Matrix.of M) x).ofLp i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
  have hcont : Continuous (fun M : Fin d → Fin d → ℝ ↦ ‖L M‖) :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  let e : (Fin d → Fin d → ℝ) ≃ᵐ Matrix (Fin d) (Fin d) ℝ :=
    Matrix.ofMeasurableEquiv (Fin d) (Fin d) ℝ
  have heq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ‖M‖) =
      (fun M : Fin d → Fin d → ℝ ↦ ‖L M‖) ∘ e.symm := by
    funext M
    simp only [Function.comp_apply, Matrix.l2_opNorm_def]
    congr 1
  rw [heq]
  exact hcont.measurable.comp e.symm.measurable

/-- Entrywise matrix product of two measurable matrix-valued functions is measurable. -/
private lemma measurable_matrix_mul {Ω : Type*} [MeasurableSpace Ω] {m n p : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} {B : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * B ω) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hA.eval_matrix).mul (hB.eval_matrix)

/-- Transpose of a measurable matrix-valued function is measurable. -/
private lemma measurable_matrix_transpose {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) :
    Measurable (fun ω ↦ (A ω)ᵀ) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hA.eval_matrix

/-- Difference of two measurable matrix-valued functions is measurable. -/
private lemma measurable_matrix_sub {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {A B : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω - B ω) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ (hA.eval_matrix).sub (hB.eval_matrix)

/-- Measurability of the oblivious-sketching matrix-product event for a measurable sketching
matrix `S : Ω → Matrix (Fin d) (Fin ℓ) ℝ`. -/
theorem measurableSet_obliviousSketch_event {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} (hSm : Measurable S)
    (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    MeasurableSet {ω | ‖Aᵀ * S ω * (S ω)ᵀ * A - Aᵀ * A‖ ≤ c} := by
  have h1 : Measurable (fun ω ↦ Aᵀ * S ω) := measurable_matrix_mul measurable_const hSm
  have h2 : Measurable (fun ω ↦ Aᵀ * S ω * (S ω)ᵀ) :=
    measurable_matrix_mul h1 (measurable_matrix_transpose hSm)
  have h3 : Measurable (fun ω ↦ Aᵀ * S ω * (S ω)ᵀ * A) :=
    measurable_matrix_mul h2 measurable_const
  have h4 : Measurable (fun ω ↦ Aᵀ * S ω * (S ω)ᵀ * A - Aᵀ * A) :=
    measurable_matrix_sub h3 measurable_const
  have hnorm : Measurable (fun ω ↦ ‖Aᵀ * S ω * (S ω)ᵀ * A - Aᵀ * A‖) :=
    measurable_l2OpNorm_matrix.comp h4
  exact measurableSet_le hnorm measurable_const

/-! ### 2. Lemma `lem:g_prop`: Structure of the Sketched Gradient Estimator -/

/-- Noise vector `v ∈ ℝ^ℓ` in Lemma `lem:g_prop` (`Sec2_Problem_Setting.tex:88-90`), whose
`i`-th entry is `((f(x + α s_i) - φ(x + α s_i)) - (f(x - α s_i) - φ(x - α s_i))) / (2 α)`. -/
def zoNoiseVec {d ℓ : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin ℓ) :=
  WithLp.toLp 2 fun i : Fin ℓ ↦
    ((f (x + α • colVec S i) - φ (x + α • colVec S i)) -
      (f (x - α • colVec S i) - φ (x - α • colVec S i))) / (2 * α)

/-- Definitional unfolding of `zoNoiseVec`. -/
lemma zoNoiseVec_def {d ℓ : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zoNoiseVec f φ S α x =
      WithLp.toLp 2 fun i : Fin ℓ ↦
        ((f (x + α • colVec S i) - φ (x + α • colVec S i)) -
          (f (x - α • colVec S i) - φ (x - α • colVec S i))) / (2 * α) := by
  rfl

/-- Coordinate evaluation of `zoNoiseVec`. -/
@[simp] lemma zoNoiseVec_apply {d ℓ : ℕ} (f φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    (zoNoiseVec f φ S α x).ofLp i =
      ((f (x + α • colVec S i) - φ (x + α • colVec S i)) -
        (f (x - α • colVec S i) - φ (x - α • colVec S i))) / (2 * α) := by
  rfl

/-- **Lemma `lem:g_prop`** (`Sec2_Problem_Setting.tex:83-91`, `appendix.tex:3-23`):
for a convex quadratic objective `φ` with bounded oracle noise `|f - φ| ≤ σ` and `α ≠ 0`,
`g(x) = S Sᵀ ∇φ(x) + S v` where `v = zoNoiseVec f φ S α x` satisfies
`‖v‖ ^ 2 ≤ ℓ * σ ^ 2 / α ^ 2`. -/
theorem zoGradEst_eq_of_isConvexQuadratic {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {L σ α : ℝ}
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ) (hα : α ≠ 0)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    zoGradEst f S α x =
        (S * Sᵀ).toEuclideanLin (gradient φ x) + S.toEuclideanLin (zoNoiseVec f φ S α x) ∧
      ‖zoNoiseVec f φ S α x‖ ^ 2 ≤ (ℓ : ℝ) * σ ^ 2 / α ^ 2 := by
  have hquad_exp := (isConvexQuadratic_iff.mp hquad).2.2.2.2
  have hphi_diff (i : Fin ℓ) :
      (φ (x + α • colVec S i) - φ (x - α • colVec S i)) / (2 * α) =
        ⟪gradient φ x, colVec S i⟫ := by
    have hplus := hquad_exp x (x + α • colVec S i)
    have hminus := hquad_exp x (x - α • colVec S i)
    have hsub1 : x + α • colVec S i - x = α • colVec S i := add_sub_cancel_left x _
    have hsub2 : x - α • colVec S i - x = -(α • colVec S i) := sub_sub_cancel_left x _
    rw [hsub1, inner_smul_right] at hplus
    rw [hsub2, inner_neg_right, inner_smul_right, matrixEnergyNormSq_neg] at hminus
    have hnum : φ (x + α • colVec S i) - φ (x - α • colVec S i) =
        (2 * α) * ⟪gradient φ x, colVec S i⟫ := by linarith
    rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hα)]
  constructor
  · rw [zoGradEst_def, ← sum_inner_colVec_smul_colVec, ← sum_smul_colVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← hphi_diff i, zoNoiseVec_apply]
    congr 1
    ring
  · have hσ : 0 ≤ σ := (isBoundedNoise_iff.mp hnoise).1
    have hbd := (isBoundedNoise_iff.mp hnoise).2
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (i : Fin ℓ) :
        ‖(zoNoiseVec f φ S α x).ofLp i‖ ^ 2 ≤ σ ^ 2 / α ^ 2 := by
      rw [zoNoiseVec_apply, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hnum :
          |(f (x + α • colVec S i) - φ (x + α • colVec S i)) -
            (f (x - α • colVec S i) - φ (x - α • colVec S i))| ≤ 2 * σ := by
        calc |(f (x + α • colVec S i) - φ (x + α • colVec S i)) -
                (f (x - α • colVec S i) - φ (x - α • colVec S i))|
            ≤ |f (x + α • colVec S i) - φ (x + α • colVec S i)| +
                |f (x - α • colVec S i) - φ (x - α • colVec S i)| := abs_sub _ _
          _ ≤ σ + σ := add_le_add (hbd _) (hbd _)
          _ = 2 * σ := by ring
      have hα_pos : 0 < |α| := abs_pos.mpr hα
      have hdiv_le :
          |(f (x + α • colVec S i) - φ (x + α • colVec S i)) -
              (f (x - α • colVec S i) - φ (x - α • colVec S i))| / (2 * |α|) ≤ σ / |α| := by
        rw [div_le_div_iff₀ (by positivity) hα_pos]
        nlinarith
      have hsq : (σ / |α|) ^ 2 = σ ^ 2 / α ^ 2 := by
        rw [div_pow, sq_abs]
      rw [← hsq]
      exact pow_le_pow_left₀ (by positivity) hdiv_le 2
    calc ∑ i : Fin ℓ, ‖(zoNoiseVec f φ S α x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin ℓ, (σ ^ 2 / α ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (ℓ : ℝ) * σ ^ 2 / α ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-! ### 3. Sharp Repaired Eq. `eq:sta`: Spectral Norm of Sketched Positive Semidefinite Matrix -/

/-- Deterministic bound for sharp repaired Eq. `eq:sta` (`Sec2_Problem_Setting.tex:146-150`,
correcting the spurious `/ 4` factor in the source paper): for `A` positive semidefinite,
if `‖(A^{1/2})ᵀ S Sᵀ A^{1/2} - (A^{1/2})ᵀ A^{1/2}‖_2 ≤ γ (‖A^{1/2}‖_2^2 + ‖A^{1/2}‖_F^2 / k)`,
then `‖Sᵀ A S‖_2 ≤ (γ + 1) ‖A‖_2 + γ tr(A) / k`. -/
theorem opNorm_sketch_posSemidef_le_of_event {d ℓ : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {S : Matrix (Fin d) (Fin ℓ) ℝ} {γ k : ℝ}
    (hA : A.PosSemidef)
    (hevt : ‖(CFC.sqrt A)ᵀ * S * Sᵀ * CFC.sqrt A - (CFC.sqrt A)ᵀ * CFC.sqrt A‖ ≤
      γ * (‖CFC.sqrt A‖ ^ 2 + frobNormSq (CFC.sqrt A) / k)) :
    ‖Sᵀ * A * S‖ ≤ (γ + 1) * ‖A‖ + γ * A.trace / k := by
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hT : (CFC.sqrt A)ᵀ = CFC.sqrt A := hsqrt_psd.isHermitian
  have hmul : (CFC.sqrt A)ᵀ * CFC.sqrt A = A := by
    have h := hA.sqrt_mul_transpose_sqrt
    rw [hT] at h ⊢
    exact h
  rw [opNorm_sqrt_sq_eq hA, frobNormSq_sqrt_eq_trace hA, hmul] at hevt
  have htri : ‖(CFC.sqrt A)ᵀ * S * Sᵀ * CFC.sqrt A‖ - ‖A‖ ≤
      ‖(CFC.sqrt A)ᵀ * S * Sᵀ * CFC.sqrt A - A‖ := norm_sub_norm_le _ _
  have hsas : ‖Sᵀ * A * S‖ = ‖(CFC.sqrt A)ᵀ * S * Sᵀ * CFC.sqrt A‖ := by
    rw [hT]
    exact opNorm_transpose_mul_posSemidef_mul_eq hA S
  rw [← hsas] at htri
  have hexpand : γ * (‖A‖ + A.trace / k) = γ * ‖A‖ + γ * A.trace / k := by ring
  linarith

/-- High-probability bound for sharp repaired Eq. `eq:sta`: if `S` is a `(γ, k, δ)`-oblivious
sketching matrix and `A` is positive semidefinite, then with probability at least `1 - δ`,
`‖Sᵀ A S‖_2 ≤ (γ + 1) ‖A‖_2 + γ tr(A) / k`. -/
theorem opNorm_sketch_posSemidef_high_prob {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} {γ k δ : ℝ}
    (hS : IsObliviousSketch P S γ k δ) (hA : A.PosSemidef) :
    1 - δ ≤ P.real {ω | ‖(S ω)ᵀ * A * S ω‖ ≤ (γ + 1) * ‖A‖ + γ * A.trace / k} := by
  have h1 := (isObliviousSketch_iff.mp hS).2.2.2.2 (CFC.sqrt A)
  refine h1.trans (measureReal_mono fun ω hω ↦ ?_)
  exact opNorm_sketch_posSemidef_le_of_event hA hω

/-! ### 4. Lemma `lemma:bound_phi`: One-Step Quadratic Descent Bound -/

/-- **Lemma `lemma:bound_phi`** (`Sec3_convegence_convex_quad.tex:41-52`, `appendix.tex:26-65`):
for a convex quadratic objective `φ`, bounded noise `|f - φ| ≤ σ`, `α ≠ 0`, and step size `η ≥ 0`,
`x_next = x - η • zoGradEst f S α x` and `v = zoNoiseVec f φ S α x` satisfy
`φ x_next ≤ φ x - (η/2) ‖Sᵀ ∇φ(x)‖^2 + η^2 ‖Sᵀ A S‖ ‖Sᵀ ∇φ(x)‖^2 + (η/2) ‖v‖^2 +`
`η^2 ‖Sᵀ A S‖ ‖v‖^2`. -/
theorem quadratic_one_step_bound {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {L σ α η : ℝ}
    (hquad : IsConvexQuadratic φ A L) (hnoise : IsBoundedNoise f φ σ)
    (hα : α ≠ 0) (hη : 0 ≤ η)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    φ (x - η • zoGradEst f S α x) ≤
      φ x - (η / 2) * ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2 +
        η ^ 2 * ‖Sᵀ * A * S‖ * ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2 +
        (η / 2) * ‖zoNoiseVec f φ S α x‖ ^ 2 +
        η ^ 2 * ‖Sᵀ * A * S‖ * ‖zoNoiseVec f φ S α x‖ ^ 2 := by
  have hA_psd : A.PosSemidef := (isConvexQuadratic_iff.mp hquad).2.1
  have hquad_exp := (isConvexQuadratic_iff.mp hquad).2.2.2.2
  set g := zoGradEst f S α x
  set u := Sᵀ.toEuclideanLin (gradient φ x)
  set v := zoNoiseVec f φ S α x
  have hg_eq : g = S.toEuclideanLin u + S.toEuclideanLin v := by
    have h1 := (zoGradEst_eq_of_isConvexQuadratic hquad hnoise hα S x).1
    have h2 : (S * Sᵀ).toEuclideanLin (gradient φ x) = S.toEuclideanLin u := by
      ext j
      simp [u, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    dsimp only [g, v]
    rw [h1, h2]
  have hstep := hquad_exp x (x - η • g)
  have hdiff : x - η • g - x = -(η • g) := sub_sub_cancel_left x _
  rw [hdiff, inner_neg_right, inner_smul_right, matrixEnergyNormSq_neg,
    matrixEnergyNormSq_smul] at hstep
  have hinner_adj (w : EuclideanSpace ℝ (Fin ℓ)) :
      ⟪gradient φ x, S.toEuclideanLin w⟫ = ⟪u, w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [u, star_trivial, Matrix.toLpLin_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hinner_g : ⟪gradient φ x, g⟫ = ‖u‖ ^ 2 + ⟪u, v⟫ := by
    rw [hg_eq, inner_add_right, hinner_adj u, hinner_adj v, real_inner_self_eq_norm_sq]
  have hcross : -⟪u, v⟫ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hsq
    linarith
  have hlin_le : -(η * ⟪gradient φ x, g⟫) ≤ -(η / 2) * ‖u‖ ^ 2 + (η / 2) * ‖v‖ ^ 2 := by
    rw [hinner_g]
    nlinarith
  have henergy_le :
      matrixEnergyNormSq A g ≤
        2 * (‖Sᵀ * A * S‖ * ‖u‖ ^ 2) + 2 * (‖Sᵀ * A * S‖ * ‖v‖ ^ 2) := by
    rw [hg_eq]
    have hadd := matrixEnergyNormSq_add_le hA_psd (S.toEuclideanLin u) (S.toEuclideanLin v)
    have hu := matrixEnergyNormSq_mulVec_le A S u
    have hv := matrixEnergyNormSq_mulVec_le A S v
    linarith
  have hquad_le :
      (1 / 2 : ℝ) * (η ^ 2 * matrixEnergyNormSq A g) ≤
        η ^ 2 * ‖Sᵀ * A * S‖ * ‖u‖ ^ 2 + η ^ 2 * ‖Sᵀ * A * S‖ * ‖v‖ ^ 2 := by
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
    nlinarith
  linarith

/-! ### 5. Lemma `lem:ske`: Simultaneous Matrix-Product and Gradient-Norm Sketching Bounds -/

/-- Deterministic gradient-norm preservation step of Lemma `lem:ske` (`appendix.tex:101-123`):
if `rankOneMat hd v` satisfies the `(1 / 4, k)` oblivious-sketching inequality with `1 ≤ k`, then
`(1 / 2) ‖v‖^2 ≤ ‖Sᵀ v‖^2 ≤ (3 / 2) ‖v‖^2`. -/
theorem sketch_vec_norm_sq_bounds_of_event {d ℓ : ℕ} {k : ℝ}
    (hd : 0 < d) (hk : 1 ≤ k) (v : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin ℓ) ℝ)
    (hevt : ‖(rankOneMat hd v)ᵀ * S * Sᵀ * rankOneMat hd v -
        (rankOneMat hd v)ᵀ * rankOneMat hd v‖ ≤
      (1 / 4 : ℝ) * (‖rankOneMat hd v‖ ^ 2 + frobNormSq (rankOneMat hd v) / k)) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖Sᵀ.toEuclideanLin v‖ ^ 2 ∧
      ‖Sᵀ.toEuclideanLin v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [opNorm_rankOneMat_sketch_sub, opNorm_rankOneMat, frobNormSq_rankOneMat] at hevt
  have hdiv : ‖v‖ ^ 2 / k ≤ ‖v‖ ^ 2 := div_le_self (sq_nonneg _) hk
  have habs : |‖Sᵀ.toEuclideanLin v‖ ^ 2 - ‖v‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by linarith
  have hpair := abs_le.mp habs
  constructor <;> linarith

/-- High-probability vector-norm preservation for a `(1/4, k, δ)`-oblivious sketching matrix. -/
theorem sketch_vec_norm_sq_high_prob {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} {k δ : ℝ}
    (hS : IsObliviousSketch P S (1 / 4) k δ) (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    1 - δ ≤
      P.real {ω | (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ∧
        ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2} := by
  have hk : 1 ≤ k := (isObliviousSketch_iff.mp hS).2.2.1
  have h1 := (isObliviousSketch_iff.mp hS).2.2.2.2 (rankOneMat hd v)
  refine h1.trans (measureReal_mono fun ω hω ↦ ?_)
  exact sketch_vec_norm_sq_bounds_of_event hd hk v (S ω) hω

/-- **Lemma `lem:ske` (repaired union-bound form with probability `1 - 2 * δ`)**
(`Sec3_convegence_convex_quad.tex:79-88`, `appendix.tex:67-123`):
applying Definition 1 twice (to `A^{1/2}` and `rankOneMat hd v`) yields both bounds
simultaneously with probability at least `1 - 2 * δ`. -/
theorem lem_ske_union_bound {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} {k δ : ℝ}
    (hSm : Measurable S) (hS : IsObliviousSketch P S (1 / 4) k δ)
    (hd : 0 < d) (hA : A.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    1 - 2 * δ ≤
      P.real {ω | ‖(S ω)ᵀ * A * S ω‖ ≤ 5 * ‖A‖ / 4 + A.trace / (4 * k) ∧
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ∧
        ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2} := by
  have hk : 1 ≤ k := (isObliviousSketch_iff.mp hS).2.2.1
  have h1 := (isObliviousSketch_iff.mp hS).2.2.2.2 (CFC.sqrt A)
  have h2 := (isObliviousSketch_iff.mp hS).2.2.2.2 (rankOneMat hd v)
  have hm2 : MeasurableSet
      {ω | ‖(rankOneMat hd v)ᵀ * S ω * (S ω)ᵀ * rankOneMat hd v -
          (rankOneMat hd v)ᵀ * rankOneMat hd v‖ ≤
        (1 / 4 : ℝ) * (‖rankOneMat hd v‖ ^ 2 + frobNormSq (rankOneMat hd v) / k)} :=
    measurableSet_obliviousSketch_event hSm (rankOneMat hd v) _
  have hinter := measureReal_inter_ge hm2 h1 h2
  have h2δ : 1 - 2 * δ = 1 - (δ + δ) := by ring
  rw [h2δ]
  refine hinter.trans (measureReal_mono ?_)
  rintro ω ⟨hω1, hω2⟩
  have hmat := opNorm_sketch_posSemidef_le_of_event hA.posSemidef hω1
  have hvec := sketch_vec_norm_sq_bounds_of_event hd hk v (S ω) hω2
  have hcoeff : ((1 / 4 : ℝ) + 1) * ‖A‖ + (1 / 4 : ℝ) * A.trace / k =
      5 * ‖A‖ / 4 + A.trace / (4 * k) := by ring
  rw [hcoeff] at hmat
  exact ⟨hmat, hvec.1, hvec.2⟩

/-- **Lemma `lem:ske` (half-`δ` calibration restoring probability `1 - δ / T`)**:
if `S` is a `(1/4, k, δ / (2 * T))`-oblivious sketching matrix (`T > 0`), then both bounds in
Eq. `eq:sas1` hold simultaneously with probability at least `1 - δ / T`. -/
theorem lem_ske_half_delta {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} {k δ T : ℝ}
    (hSm : Measurable S) (hT : 0 < T)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / (2 * T)))
    (hd : 0 < d) (hA : A.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    1 - δ / T ≤
      P.real {ω | ‖(S ω)ᵀ * A * S ω‖ ≤ 5 * ‖A‖ / 4 + A.trace / (4 * k) ∧
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ∧
        ‖(S ω)ᵀ.toEuclideanLin v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2} := by
  have h := lem_ske_union_bound hSm hS hd hA v
  have heq : 2 * (δ / (2 * T)) = δ / T := by
    field_simp [hT.ne']
  rwa [heq] at h

/-! ### 6. Theorem `thm:main`: One-Step Contraction for Convex Quadratic Objectives -/

/-- For a positive definite `d × d` matrix `A` with `0 < d` and `0 < k`, the denominator
`5 * ‖A‖ + A.trace / k` is strictly positive. -/
private lemma denom_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {k : ℝ}
    (hd : 0 < d) (hA : A.PosDef) (hk : 0 < k) :
    0 < 5 * ‖A‖ + A.trace / k := by
  have htr_pos : 0 < A.trace := by
    rw [Matrix.trace]
    refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    let e : Fin d → ℝ := Pi.single i (1 : ℝ)
    have he : e ≠ 0 := by
      intro h0
      have := congr_fun h0 i
      simp [e] at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 he
    have hval : star e ⬝ᵥ (A *ᵥ e) = A i i := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [hval] at hpos
  have hnorm : 0 ≤ ‖A‖ := norm_nonneg A
  have hdiv : 0 < A.trace / k := div_pos htr_pos hk
  linarith

/-- For a `μ`-strongly convex quadratic `φ` with positive definite Hessian `A` (`d > 0`, `μ > 0`,
`k > 0`), the contraction rate `β = (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹` satisfies
`0 < β` and `β ≤ 1`. -/
private lemma contraction_rate_bounds {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} {L μ k : ℝ}
    (hquad : IsConvexQuadratic φ A L) (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hd : 0 < d) (hA : A.PosDef) (hk : 0 < k) :
    0 < (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹ ∧
      (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹ ≤ 1 := by
  have hD : 0 < 5 * ‖A‖ + A.trace / k := denom_pos_of_posDef hd hA hk
  refine ⟨by positivity, ?_⟩
  have hdiff : Differentiable ℝ φ := (isConvexQuadratic_iff.mp hquad).2.2.2.1
  have hquad_exp := (isConvexQuadratic_iff.mp hquad).2.2.2.2
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt
    ((hdiff 0).hasGradientAt.hasFDerivAt) e
  have hq := hquad_exp 0 e
  rw [sub_zero] at hsc hq
  have henergy_le : matrixEnergyNormSq A e ≤ ‖A‖ * ‖e‖ ^ 2 := by
    rw [matrixEnergyNormSq_def]
    have hcs : ⟪e, A.toEuclideanLin e⟫ ≤ ‖e‖ * ‖A.toEuclideanLin e‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hop := norm_toEuclideanLin_le A e
    nlinarith [norm_nonneg e]
  have hμ_le : μ ≤ ‖A‖ := by
    rw [he] at hsc henergy_le
    linarith
  have htr_nonneg : 0 ≤ A.trace := hA.posSemidef.trace_nonneg
  have hdiv_nonneg : 0 ≤ A.trace / k := div_nonneg htr_nonneg hk.le
  rw [← div_eq_mul_inv, div_le_one hD]
  linarith

/-- **Theorem `thm:main` (deterministic one-step contraction)**
(`Sec3_convegence_convex_quad.tex:92-103`, `appendix.tex:320-355`):
under Assumptions 1–3, `0 < d`, `A.PosDef`, `0 < k`, `α ≠ 0`, and step size
`η = (5 * ‖A‖ + A.trace / k)⁻¹`, whenever the two sketching bounds of Eq. `eq:sas1` hold at `x`,
`φ (x - η • g(x)) - φ xStar - 3 ℓ σ^2 / (μ α^2)` contracts by
`1 - (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹`. -/
theorem thm_main_step_of_events {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L μ σ k α η : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hquad : IsConvexQuadratic φ A L) (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hnoise : IsBoundedNoise f φ σ) (hd : 0 < d) (hA : A.PosDef)
    (hmin : IsMinOn φ Set.univ xStar) (hk : 0 < k) (hα : α ≠ 0)
    (hη : η = (5 * ‖A‖ + A.trace / k)⁻¹)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hmat : ‖Sᵀ * A * S‖ ≤ 5 * ‖A‖ / 4 + A.trace / (4 * k))
    (hgrad : (1 / 2 : ℝ) * ‖gradient φ x‖ ^ 2 ≤ ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2) :
    φ (x - η • zoGradEst f S α x) - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2) ≤
      (1 - (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹) *
        (φ x - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2)) := by
  set D : ℝ := 5 * ‖A‖ + A.trace / k
  have hD_pos : 0 < D := denom_pos_of_posDef hd hA hk
  have hη_pos : 0 < η := by rw [hη]; exact inv_pos.mpr hD_pos
  have hstep := quadratic_one_step_bound hquad hnoise hα hη_pos.le S x
  have hηD : η * D = 1 := by rw [hη, inv_mul_cancel₀ hD_pos.ne']
  have hmat' : ‖Sᵀ * A * S‖ ≤ D / 4 := by
    have : 5 * ‖A‖ / 4 + A.trace / (4 * k) = D / 4 := by simp only [D]; ring
    linarith
  have hη2_mat : η ^ 2 * ‖Sᵀ * A * S‖ ≤ η / 4 := by
    have h1 : η ^ 2 * ‖Sᵀ * A * S‖ ≤ η ^ 2 * (D / 4) :=
      mul_le_mul_of_nonneg_left hmat' (sq_nonneg η)
    have h2 : η ^ 2 * (D / 4) = η / 4 := by
      calc η ^ 2 * (D / 4) = (η * D) * η / 4 := by ring
        _ = η / 4 := by rw [hηD, one_mul]
    linarith
  have hstep1 :
      φ (x - η • zoGradEst f S α x) ≤
        φ x - (η / 4) * ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2 +
          (3 * η / 4) * ‖zoNoiseVec f φ S α x‖ ^ 2 := by
    have h1 : η ^ 2 * ‖Sᵀ * A * S‖ * ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2 ≤
        (η / 4) * ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hη2_mat (sq_nonneg _)
    have h2 : η ^ 2 * ‖Sᵀ * A * S‖ * ‖zoNoiseVec f φ S α x‖ ^ 2 ≤
        (η / 4) * ‖zoNoiseVec f φ S α x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hη2_mat (sq_nonneg _)
    linarith
  have hv_le : ‖zoNoiseVec f φ S α x‖ ^ 2 ≤ (ℓ : ℝ) * σ ^ 2 / α ^ 2 :=
    (zoGradEst_eq_of_isConvexQuadratic hquad hnoise hα S x).2
  have hdiff : Differentiable ℝ φ := (isConvexQuadratic_iff.mp hquad).2.2.2.1
  have hpl := sub_min_le_norm_grad_sq_div hμ hconv hdiff hmin x
  have hpl' : 2 * μ * (φ x - φ xStar) ≤ ‖gradient φ x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hpl (show (0 : ℝ) ≤ 2 * μ by positivity)
    have hcancel : 2 * μ * (1 / (2 * μ) * ‖gradient φ x‖ ^ 2) = ‖gradient φ x‖ ^ 2 := by
      field_simp [hμ.ne']
    linarith
  have hgrad_term :
      (μ / 4) * D⁻¹ * (φ x - φ xStar) ≤ (η / 4) * ‖Sᵀ.toEuclideanLin (gradient φ x)‖ ^ 2 := by
    rw [hη]
    nlinarith [inv_pos.mpr hD_pos]
  have hnoise_term :
      (3 * η / 4) * ‖zoNoiseVec f φ S α x‖ ^ 2 ≤
        (3 * (ℓ : ℝ) * σ ^ 2 / (4 * α ^ 2)) * D⁻¹ := by
    rw [hη]
    have h1 : (3 * D⁻¹ / 4) * ‖zoNoiseVec f φ S α x‖ ^ 2 ≤
        (3 * D⁻¹ / 4) * ((ℓ : ℝ) * σ ^ 2 / α ^ 2) :=
      mul_le_mul_of_nonneg_left hv_le (by positivity)
    have h2 : (3 * D⁻¹ / 4) * ((ℓ : ℝ) * σ ^ 2 / α ^ 2) =
        (3 * (ℓ : ℝ) * σ ^ 2 / (4 * α ^ 2)) * D⁻¹ := by ring
    linarith
  have hpre :
      φ (x - η • zoGradEst f S α x) - φ xStar ≤
        (1 - (μ / 4) * D⁻¹) * (φ x - φ xStar) + (3 * (ℓ : ℝ) * σ ^ 2 / (4 * α ^ 2)) * D⁻¹ := by
    linarith
  have hβ_pos : 0 < (μ / 4) * D⁻¹ := by positivity
  have hshift := linear_contraction_shift hβ_pos hpre
  have hratio :
      ((3 * (ℓ : ℝ) * σ ^ 2 / (4 * α ^ 2)) * D⁻¹) / ((μ / 4) * D⁻¹) =
        3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2) := by
    field_simp [hD_pos.ne', hμ.ne', hα]
  rwa [hratio] at hshift

/-- **Theorem `thm:main`** (`Sec3_convegence_convex_quad.tex:92-103`, `appendix.tex:320-355`,
calibrated with `δ / (2 * T)` to yield probability at least `1 - δ / T`):
for a `(1/4, k, δ / (2 * T))`-oblivious sketching matrix `S`, the one-step contraction inequality
holds with probability at least `1 - δ / T`. -/
theorem thm_main {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L μ σ k δ T α η : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hSm : Measurable S) (hT : 0 < T)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / (2 * T)))
    (hquad : IsConvexQuadratic φ A L) (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hnoise : IsBoundedNoise f φ σ) (hd : 0 < d) (hA : A.PosDef)
    (hmin : IsMinOn φ Set.univ xStar) (hα : α ≠ 0)
    (hη : η = (5 * ‖A‖ + A.trace / k)⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - δ / T ≤
      P.real {ω |
        φ (x - η • zoGradEst f (S ω) α x) - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2) ≤
          (1 - (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹) *
            (φ x - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2))} := by
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (isObliviousSketch_iff.mp hS).2.2.1
  have hske := lem_ske_half_delta hSm hT hS hd hA (gradient φ x)
  refine hske.trans (measureReal_mono ?_)
  rintro ω ⟨hmat, hgrad, _⟩
  exact thm_main_step_of_events hquad hμ hconv hnoise hd hA hmin hk hα hη (S ω) x hmat hgrad

/-- **Theorem `thm:main` (literal `δ / T` calibration yielding probability `1 - 2 * δ / T`)**:
if `S` is a `(1/4, k, δ / T)`-oblivious sketching matrix, the one-step contraction inequality holds
with probability at least `1 - 2 * δ / T`. -/
theorem thm_main_two_delta {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L μ σ k δ T α η : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hSm : Measurable S)
    (hS : IsObliviousSketch P S (1 / 4) k (δ / T))
    (hquad : IsConvexQuadratic φ A L) (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hnoise : IsBoundedNoise f φ σ) (hd : 0 < d) (hA : A.PosDef)
    (hmin : IsMinOn φ Set.univ xStar) (hα : α ≠ 0)
    (hη : η = (5 * ‖A‖ + A.trace / k)⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - 2 * δ / T ≤
      P.real {ω |
        φ (x - η • zoGradEst f (S ω) α x) - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2) ≤
          (1 - (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹) *
            (φ x - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2))} := by
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (isObliviousSketch_iff.mp hS).2.2.1
  have hske := lem_ske_union_bound hSm hS hd hA (gradient φ x)
  have h2 : 2 * (δ / T) = 2 * δ / T := by ring
  rw [h2] at hske
  refine hske.trans (measureReal_mono ?_)
  rintro ω ⟨hmat, hgrad, _⟩
  exact thm_main_step_of_events hquad hμ hconv hnoise hd hA hmin hk hα hη (S ω) x hmat hgrad

/-! ### 7. Corollary `cor:main`: Telescoping, High-Probability, and Query Complexity Bounds -/

/-- Exact power telescoping of `T` steps of Algorithm 1 (`zoGradIter`) under per-step contraction
with rate `β ∈ [0, 1]`. -/
theorem cor_main_telescope_pow {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ) {α η β C : ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hβ1 : β ≤ 1) :
    ∀ T : ℕ,
      (∀ t < T,
        φ (zoGradIter f S α (fun _ ↦ η) x₀ (t + 1)) - φ xStar - C ≤
          (1 - β) * (φ (zoGradIter f S α (fun _ ↦ η) x₀ t) - φ xStar - C)) →
      φ (zoGradIter f S α (fun _ ↦ η) x₀ T) - φ xStar - C ≤
        (1 - β) ^ T * (φ x₀ - φ xStar - C)
  | 0, _ => by simp
  | T + 1, hsteps => by
      have hih := cor_main_telescope_pow S hβ1 T fun t ht ↦ hsteps t (Nat.lt_succ_of_lt ht)
      have hlast := hsteps T (Nat.lt_succ_self T)
      have hnonneg : 0 ≤ 1 - β := by linarith
      calc φ (zoGradIter f S α (fun _ ↦ η) x₀ (T + 1)) - φ xStar - C
          ≤ (1 - β) * (φ (zoGradIter f S α (fun _ ↦ η) x₀ T) - φ xStar - C) := hlast
        _ ≤ (1 - β) * ((1 - β) ^ T * (φ x₀ - φ xStar - C)) :=
            mul_le_mul_of_nonneg_left hih hnonneg
        _ = (1 - β) ^ (T + 1) * (φ x₀ - φ xStar - C) := by rw [pow_succ']; ring

/-- Exponential telescoping of `T` steps of Algorithm 1 (`zoGradIter`) for Corollary `cor:main`
(`appendix.tex:361-368`): when `0 ≤ φ x₀ - φ xStar - C`, `0 < β ≤ 1`, and each step `t < T`
satisfies the contraction inequality,
`φ (x_T) - φ xStar - C ≤ Real.exp (-(T : ℝ) * β) * (φ x₀ - φ xStar - C)`. -/
theorem cor_main_telescope {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ) {α η β C : ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hβ1 : β ≤ 1) (hinit : 0 ≤ φ x₀ - φ xStar - C) (T : ℕ)
    (hsteps : ∀ t < T,
      φ (zoGradIter f S α (fun _ ↦ η) x₀ (t + 1)) - φ xStar - C ≤
        (1 - β) * (φ (zoGradIter f S α (fun _ ↦ η) x₀ t) - φ xStar - C)) :
    φ (zoGradIter f S α (fun _ ↦ η) x₀ T) - φ xStar - C ≤
      Real.exp (-(T : ℝ) * β) * (φ x₀ - φ xStar - C) := by
  have hpow := cor_main_telescope_pow S hβ1 T hsteps
  have hexp := one_sub_pow_le_exp hβ1 T
  exact hpow.trans (mul_le_mul_of_nonneg_right hexp hinit)

/-- Deterministic iteration-complexity guarantee of **Corollary `cor:main`**
(`Sec3_convegence_convex_quad.tex:178-193`, `appendix.tex:357-376`):
when each step `t < T` satisfies the contraction inequality with rate
`β = (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹`, `0 < ε`, `0 < φ x₀ - φ xStar - C`, and
`T ≥ ((20 * ‖A‖ + 4 * A.trace / k) / μ) * log ((φ x₀ - φ xStar - C) / ε)`,
we obtain `φ (x_T) - φ xStar ≤ ε + 3 ℓ σ^2 / (μ α^2)`. -/
theorem cor_main_iter_and_query {d ℓ : ℕ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L μ σ k α η ε : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hquad : IsConvexQuadratic φ A L) (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hd : 0 < d) (hA : A.PosDef) (hk : 0 < k) (hε : 0 < ε)
    (hinit : 0 < φ x₀ - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2))
    (S : ℕ → Matrix (Fin d) (Fin ℓ) ℝ) (T : ℕ)
    (hT_ge : (20 * ‖A‖ + 4 * A.trace / k) / μ *
        Real.log ((φ x₀ - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2)) / ε) ≤ (T : ℝ))
    (hsteps : ∀ t < T,
      φ (zoGradIter f S α (fun _ ↦ η) x₀ (t + 1)) - φ xStar -
          3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2) ≤
        (1 - (μ / 4) * (5 * ‖A‖ + A.trace / k)⁻¹) *
          (φ (zoGradIter f S α (fun _ ↦ η) x₀ t) - φ xStar -
            3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2))) :
    φ (zoGradIter f S α (fun _ ↦ η) x₀ T) - φ xStar ≤
      ε + 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2) := by
  set C : ℝ := 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2)
  set D : ℝ := 5 * ‖A‖ + A.trace / k
  set β : ℝ := (μ / 4) * D⁻¹
  have hD_pos : 0 < D := denom_pos_of_posDef hd hA hk
  have hβ := contraction_rate_bounds hquad hμ hconv hd hA hk
  have htel := cor_main_telescope S hβ.2 hinit.le T hsteps
  have hinv : (20 * ‖A‖ + 4 * A.trace / k) / μ * β = 1 := by
    have h4D : 20 * ‖A‖ + 4 * A.trace / k = 4 * D := by simp only [D]; ring
    rw [h4D]
    simp only [β]
    field_simp [hμ.ne', hD_pos.ne']
  have hTβ : Real.log ((φ x₀ - φ xStar - C) / ε) ≤ (T : ℝ) * β := by
    have hmul := mul_le_mul_of_nonneg_right hT_ge hβ.1.le
    have hassoc : ((20 * ‖A‖ + 4 * A.trace / k) / μ *
        Real.log ((φ x₀ - φ xStar - C) / ε)) * β =
        ((20 * ‖A‖ + 4 * A.trace / k) / μ * β) * Real.log ((φ x₀ - φ xStar - C) / ε) := by
      ring
    rw [hassoc, hinv, one_mul] at hmul
    exact hmul
  have hexp_le : Real.exp (-(T : ℝ) * β) ≤ ε / (φ x₀ - φ xStar - C) := by
    have hneg : -(T : ℝ) * β ≤ Real.log (ε / (φ x₀ - φ xStar - C)) := by
      rw [Real.log_div hinit.ne' hε.ne'] at hTβ
      rw [Real.log_div hε.ne' hinit.ne']
      linarith
    calc Real.exp (-(T : ℝ) * β)
        ≤ Real.exp (Real.log (ε / (φ x₀ - φ xStar - C))) := Real.exp_le_exp.mpr hneg
      _ = ε / (φ x₀ - φ xStar - C) := Real.exp_log (div_pos hε hinit)
  have hprod : Real.exp (-(T : ℝ) * β) * (φ x₀ - φ xStar - C) ≤ ε := by
    calc Real.exp (-(T : ℝ) * β) * (φ x₀ - φ xStar - C)
        ≤ (ε / (φ x₀ - φ xStar - C)) * (φ x₀ - φ xStar - C) :=
          mul_le_mul_of_nonneg_right hexp_le hinit.le
      _ = ε := div_mul_cancel₀ ε hinit.ne'
  linarith

/-- For a convex quadratic `φ` with Hessian `A`, `gradient φ x = gradient φ 0 + A x` (hence
`gradient φ` is continuous). -/
private lemma gradient_eq_affine_of_isConvexQuadratic {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {L : ℝ}
    (hquad : IsConvexQuadratic φ A L) (x : EuclideanSpace ℝ (Fin d)) :
    gradient φ x = gradient φ 0 + A.toEuclideanLin x := by
  have hA_sym : Aᵀ = A := (isConvexQuadratic_iff.mp hquad).2.1.isHermitian
  have hquad_exp := (isConvexQuadratic_iff.mp hquad).2.2.2.2
  apply ext_inner_right ℝ
  intro v
  have h1 := hquad_exp x (x + v)
  have h2 := hquad_exp 0 (x + v)
  have h3 := hquad_exp 0 x
  simp only [add_sub_cancel_left, sub_zero] at h1 h2 h3
  have hexpand : matrixEnergyNormSq A (x + v) =
      matrixEnergyNormSq A x + 2 * ⟪A.toEuclideanLin x, v⟫ + matrixEnergyNormSq A v := by
    simp only [matrixEnergyNormSq_def, map_add, inner_add_left, inner_add_right]
    have hsym : ⟪x, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin x, v⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, Matrix.toLpLin_apply]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_sym,
        dotProduct_comm]
    rw [hsym, real_inner_comm v (A.toEuclideanLin x)]
    ring
  rw [inner_add_right] at h2
  rw [inner_add_left]
  linarith

/-- Measurability of `colVec` composed with a measurable matrix-valued map. -/
private lemma measurable_colVec {Ω : Type*} [MeasurableSpace Ω] {d ℓ : ℕ}
    {S : Ω → Matrix (Fin d) (Fin ℓ) ℝ} (hS : Measurable S) (i : Fin ℓ) :
    Measurable (fun ω ↦ colVec (S ω) i) := by
  have hpi : Measurable (fun ω (j : Fin d) ↦ S ω j i) := by
    rw [measurable_pi_iff]
    intro j
    exact hS.eval_matrix
  have hcomp : Measurable (fun ω ↦ WithLp.toLp 2 (fun j : Fin d ↦ S ω j i)) :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hpi
  simpa [colVec_def] using hcomp

/-- Measurability of `rankOneMat hd` composed with a measurable vector-valued map. -/
private lemma measurable_rankOneMat {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 0 < d)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable v) :
    Measurable (fun ω ↦ rankOneMat hd (v ω)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [rankOneMat_apply]
  split_ifs
  · exact (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hv)
  · exact measurable_const

/-- Measurability of `frobNormSq` composed with a measurable matrix-valued map. -/
private lemma measurable_frobNormSq {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) :
    Measurable (fun ω ↦ frobNormSq (M ω)) := by
  simp_rw [frobNormSq_def]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ (hM.eval_matrix).pow_const 2

/-- Measurability of the `t`-th iterate `zoGradIter` on the product space `Fin T → Ω`. -/
private lemma measurable_zoGradIter_pi {Ω : Type*} [MeasurableSpace Ω] {d ℓ T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    {S : Fin T → Ω → Matrix (Fin d) (Fin ℓ) ℝ} (hSm : ∀ i, Measurable (S i))
    (α η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, Measurable (fun ω : Fin T → Ω ↦
      zoGradIter f (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0) α (fun _ ↦ η) x₀ t)
  | 0 => by
      simp only [zoGradIter_zero]
      exact measurable_const
  | t + 1 => by
      have hxt := measurable_zoGradIter_pi hf hSm α η x₀ t
      simp only [zoGradIter_succ]
      have hSt : Measurable (fun ω : Fin T → Ω ↦
          if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else (0 : Matrix (Fin d) (Fin ℓ) ℝ)) := by
        split_ifs with h
        · exact (hSm ⟨t, h⟩).comp (measurable_pi_apply (⟨t, h⟩ : Fin T))
        · exact measurable_const
      have hgrad : Measurable (fun ω : Fin T → Ω ↦
          zoGradEst f (if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else 0) α
            (zoGradIter f (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
              α (fun _ ↦ η) x₀ t)) := by
        simp_rw [zoGradEst_def]
        refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        have hcol := measurable_colVec hSt i
        have hp : Measurable (fun ω : Fin T → Ω ↦
            f (zoGradIter f (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
              α (fun _ ↦ η) x₀ t + α • colVec
                (if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else 0) i)) :=
          hf.comp (hxt.add (hcol.const_smul α))
        have hm : Measurable (fun ω : Fin T → Ω ↦
            f (zoGradIter f (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
              α (fun _ ↦ η) x₀ t - α • colVec
                (if h : t < T then S ⟨t, h⟩ (ω ⟨t, h⟩) else 0) i)) :=
          hf.comp (hxt.sub (hcol.const_smul α))
        exact ((hp.sub hm).div_const (2 * α)).smul hcol
      exact hxt.sub (hgrad.const_smul η)

/-- The `t`-th iterate `zoGradIter` depends only on the sketching matrices at indices `s < t`. -/
private lemma zoGradIter_congr_lt {d ℓ : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {S₁ S₂ : ℕ → Matrix (Fin d) (Fin ℓ) ℝ} (α η : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, (∀ s < t, S₁ s = S₂ s) →
      zoGradIter f S₁ α (fun _ ↦ η) x₀ t = zoGradIter f S₂ α (fun _ ↦ η) x₀ t
  | 0, _ => by simp only [zoGradIter_zero]
  | t + 1, h => by
      have hih := zoGradIter_congr_lt f α η x₀ t fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
      simp only [zoGradIter_succ, hih, h t (Nat.lt_succ_self t)]

/-- **High-probability `T`-step bound for Corollary `cor:main`**
(`Sec3_convegence_convex_quad.tex:178-193`, `appendix.tex:357-376`):
for `T > 0` independent `(1/4, k, δ / (2 * T))`-oblivious sketching matrices
`S : Fin T → Ω → Matrix (Fin d) (Fin ℓ) ℝ` on the product probability space `Measure.pi μm`,
with probability at least `1 - δ`, Algorithm 1 achieves
`φ (x_T) - φ xStar ≤ ε + 3 ℓ σ^2 / (μ α^2)`. -/
theorem cor_main_high_prob {Ω : Type*} [MeasurableSpace Ω] {d ℓ T : ℕ}
    (μm : Fin T → Measure Ω) [∀ t, IsProbabilityMeasure (μm t)]
    {S : Fin T → Ω → Matrix (Fin d) (Fin ℓ) ℝ}
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L μ σ k δ α η ε : ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (hf : Measurable f) (hSm : ∀ t, Measurable (S t))
    (hS : ∀ t, IsObliviousSketch (μm t) (S t) (1 / 4) k (δ / (2 * (T : ℝ))))
    (hquad : IsConvexQuadratic φ A L) (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ φ)
    (hnoise : IsBoundedNoise f φ σ) (hd : 0 < d) (hA : A.PosDef)
    (hmin : IsMinOn φ Set.univ xStar) (hα : α ≠ 0) (hε : 0 < ε)
    (hη : η = (5 * ‖A‖ + A.trace / k)⁻¹)
    (hinit : 0 < φ x₀ - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2))
    (hT_ge : (20 * ‖A‖ + 4 * A.trace / k) / μ *
        Real.log ((φ x₀ - φ xStar - 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2)) / ε) ≤ (T : ℝ)) :
    1 - δ ≤
      (Measure.pi μm).real {ω : Fin T → Ω |
        φ (zoGradIter f (fun s ↦ if h : s < T then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0)
            α (fun _ ↦ η) x₀ T) - φ xStar ≤
          ε + 3 * (ℓ : ℝ) * σ ^ 2 / (μ * α ^ 2)} := by
  cases T with
  | zero => exact absurd hT (Nat.lt_irrefl 0)
  | succ n =>
    have hT_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hk1 : 1 ≤ k := (isObliviousSketch_iff.mp (hS 0)).2.2.1
    have hk : 0 < k := lt_of_lt_of_le zero_lt_one hk1
    let Sseq : (Fin (n + 1) → Ω) → ℕ → Matrix (Fin d) (Fin ℓ) ℝ :=
      fun ω s ↦ if h : s < n + 1 then S ⟨s, h⟩ (ω ⟨s, h⟩) else 0
    let xIter : ℕ → (Fin (n + 1) → Ω) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ zoGradIter f (Sseq ω) α (fun _ ↦ η) x₀ t
    let goodStep : Fin (n + 1) → Set (Fin (n + 1) → Ω) := fun t ↦
      {ω | ‖(CFC.sqrt A)ᵀ * S t (ω t) * (S t (ω t))ᵀ * CFC.sqrt A -
            (CFC.sqrt A)ᵀ * CFC.sqrt A‖ ≤
          (1 / 4 : ℝ) * (‖CFC.sqrt A‖ ^ 2 + frobNormSq (CFC.sqrt A) / k) ∧
        ‖(rankOneMat hd (gradient φ (xIter t.val ω)))ᵀ * S t (ω t) * (S t (ω t))ᵀ *
            rankOneMat hd (gradient φ (xIter t.val ω)) -
            (rankOneMat hd (gradient φ (xIter t.val ω)))ᵀ *
            rankOneMat hd (gradient φ (xIter t.val ω))‖ ≤
          (1 / 4 : ℝ) * (‖rankOneMat hd (gradient φ (xIter t.val ω))‖ ^ 2 +
            frobNormSq (rankOneMat hd (gradient φ (xIter t.val ω))) / k)}
    have hgrad_cont : Continuous (gradient φ) := by
      have heq : gradient φ = fun x ↦ gradient φ 0 + A.toEuclideanLin x :=
        funext (gradient_eq_affine_of_isConvexQuadratic hquad)
      rw [heq]
      exact continuous_const.add A.toEuclideanLin.continuous_of_finiteDimensional
    have hgood_meas (t : Fin (n + 1)) : MeasurableSet (goodStep t) := by
      have hSt : Measurable (fun ω : Fin (n + 1) → Ω ↦ S t (ω t)) :=
        (hSm t).comp (measurable_pi_apply t)
      have hm1 : MeasurableSet
          {ω : Fin (n + 1) → Ω |
            ‖(CFC.sqrt A)ᵀ * S t (ω t) * (S t (ω t))ᵀ * CFC.sqrt A -
                (CFC.sqrt A)ᵀ * CFC.sqrt A‖ ≤
              (1 / 4 : ℝ) * (‖CFC.sqrt A‖ ^ 2 + frobNormSq (CFC.sqrt A) / k)} :=
        measurableSet_obliviousSketch_event hSt (CFC.sqrt A) _
      have hxt : Measurable (xIter t.val) := measurable_zoGradIter_pi hf hSm α η x₀ t.val
      have hR : Measurable (fun ω : Fin (n + 1) → Ω ↦
          rankOneMat hd (gradient φ (xIter t.val ω))) :=
        measurable_rankOneMat hd (hgrad_cont.measurable.comp hxt)
      have hRT : Measurable (fun ω ↦ (rankOneMat hd (gradient φ (xIter t.val ω)))ᵀ) :=
        measurable_matrix_transpose hR
      have hlhs : Measurable (fun ω ↦
          ‖(rankOneMat hd (gradient φ (xIter t.val ω)))ᵀ * S t (ω t) * (S t (ω t))ᵀ *
              rankOneMat hd (gradient φ (xIter t.val ω)) -
            (rankOneMat hd (gradient φ (xIter t.val ω)))ᵀ *
              rankOneMat hd (gradient φ (xIter t.val ω))‖) :=
        measurable_l2OpNorm_matrix.comp <|
          measurable_matrix_sub
            (measurable_matrix_mul
              (measurable_matrix_mul (measurable_matrix_mul hRT hSt)
                (measurable_matrix_transpose hSt)) hR)
            (measurable_matrix_mul hRT hR)
      have hrhs : Measurable (fun ω ↦
          (1 / 4 : ℝ) * (‖rankOneMat hd (gradient φ (xIter t.val ω))‖ ^ 2 +
            frobNormSq (rankOneMat hd (gradient φ (xIter t.val ω))) / k)) :=
        measurable_const.mul
          (((measurable_l2OpNorm_matrix.comp hR).pow_const 2).add
            ((measurable_frobNormSq hR).div_const k))
      exact hm1.inter (measurableSet_le hlhs hrhs)
    have hgood_prob (t : Fin (n + 1)) :
        1 - δ / ((n + 1 : ℕ) : ℝ) ≤ (Measure.pi μm).real (goodStep t) := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) t
      have hmp := measurePreserving_piFinSuccAbove μm t
      have hne : Nonempty Ω := Measure.nonempty_of_neZero (μm t)
      obtain ⟨u₀⟩ := hne
      let P_rest : Measure (Fin n → Ω) := Measure.pi (fun j : Fin n ↦ μm (t.succAbove j))
      have hpre_meas : MeasurableSet (e.symm ⁻¹' goodStep t) :=
        e.symm.measurable (hgood_meas t)
      have hmeas_eq : (Measure.pi μm) (goodStep t) =
          ∫⁻ y : Fin n → Ω,
            μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' goodStep t)) ∂P_rest := by
        have h1 : (Measure.pi μm) (goodStep t) =
            ((μm t).prod P_rest) (e.symm ⁻¹' goodStep t) := by
          have := hmp.symm.measure_preimage (hgood_meas t).nullMeasurableSet
          simpa [P_rest, e] using this.symm
        rw [h1, Measure.prod_apply_symm hpre_meas]
      have hslice_ge (y : Fin n → Ω) :
          ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ)) ≤
            μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' goodStep t)) := by
        set x_fix : EuclideanSpace ℝ (Fin d) := xIter t.val (e.symm (u₀, y))
        have hx_indep (u : Ω) : xIter t.val (e.symm (u, y)) = x_fix := by
          refine zoGradIter_congr_lt f α η x₀ t.val fun s hs ↦ ?_
          have hsT : s < n + 1 := lt_trans hs t.isLt
          have hne_idx : (⟨s, hsT⟩ : Fin (n + 1)) ≠ t := by
            intro heq
            have : s = t.val := congr_arg Fin.val heq
            omega
          simp only [Sseq, hsT, ↓reduceDIte]
          congr 1
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne_idx
          rw [← hj]
          simp [e]
        have hslice_eq :
            ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' goodStep t)) =
              {u : Ω | ‖(CFC.sqrt A)ᵀ * S t u * (S t u)ᵀ * CFC.sqrt A -
                  (CFC.sqrt A)ᵀ * CFC.sqrt A‖ ≤
                (1 / 4 : ℝ) * (‖CFC.sqrt A‖ ^ 2 + frobNormSq (CFC.sqrt A) / k)} ∩
              {u : Ω | ‖(rankOneMat hd (gradient φ x_fix))ᵀ * S t u * (S t u)ᵀ *
                  rankOneMat hd (gradient φ x_fix) -
                  (rankOneMat hd (gradient φ x_fix))ᵀ * rankOneMat hd (gradient φ x_fix)‖ ≤
                (1 / 4 : ℝ) * (‖rankOneMat hd (gradient φ x_fix)‖ ^ 2 +
                  frobNormSq (rankOneMat hd (gradient φ x_fix)) / k)} := by
          ext u
          have ht_val : e.symm (u, y) t = u := by simp [e]
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, goodStep, ht_val,
            hx_indep u]
        rw [hslice_eq]
        have h1 := (isObliviousSketch_iff.mp (hS t)).2.2.2.2 (CFC.sqrt A)
        have h2 := (isObliviousSketch_iff.mp (hS t)).2.2.2.2 (rankOneMat hd (gradient φ x_fix))
        have hm2 : MeasurableSet
            {u : Ω | ‖(rankOneMat hd (gradient φ x_fix))ᵀ * S t u * (S t u)ᵀ *
                rankOneMat hd (gradient φ x_fix) -
                (rankOneMat hd (gradient φ x_fix))ᵀ * rankOneMat hd (gradient φ x_fix)‖ ≤
              (1 / 4 : ℝ) * (‖rankOneMat hd (gradient φ x_fix)‖ ^ 2 +
                frobNormSq (rankOneMat hd (gradient φ x_fix)) / k)} :=
          measurableSet_obliviousSketch_event (hSm t) (rankOneMat hd (gradient φ x_fix)) _
        have hinter := measureReal_inter_ge hm2 h1 h2
        have hsum : δ / (2 * ((n + 1 : ℕ) : ℝ)) + δ / (2 * ((n + 1 : ℕ) : ℝ)) =
            δ / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hT_pos.ne']; ring
        rw [hsum] at hinter
        calc ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ))
            ≤ ENNReal.ofReal ((μm t).real _) := ENNReal.ofReal_le_ofReal hinter
          _ = μm t _ := by
              rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hint_ge :
          ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ)) ≤ (Measure.pi μm) (goodStep t) := by
        rw [hmeas_eq]
        calc ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ))
            = ∫⁻ _y : Fin n → Ω, ENNReal.ofReal (1 - δ / ((n + 1 : ℕ) : ℝ)) ∂P_rest := by
                rw [lintegral_const, measure_univ, mul_one]
          _ ≤ ∫⁻ y : Fin n → Ω,
                μm t ((fun u : Ω ↦ (u, y)) ⁻¹' (e.symm ⁻¹' goodStep t)) ∂P_rest :=
                lintegral_mono hslice_ge
      by_cases hnonneg : 0 ≤ 1 - δ / ((n + 1 : ℕ) : ℝ)
      · rw [Measure.real, ← ENNReal.toReal_ofReal hnonneg]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hint_ge
      · linarith [measureReal_nonneg (μ := Measure.pi μm) (s := goodStep t)]
    have hall := measureReal_iInter_ge (P := Measure.pi μm) hgood_meas hgood_prob
    have hsum_δ : ∑ _t : Fin (n + 1), δ / ((n + 1 : ℕ) : ℝ) = δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hT_pos.ne']
    rw [hsum_δ] at hall
    refine hall.trans (measureReal_mono ?_)
    intro ω hω
    simp only [Set.mem_iInter] at hω
    refine cor_main_iter_and_query hquad hμ hconv hd hA hk hε hinit (Sseq ω) (n + 1) hT_ge
      fun t ht ↦ ?_
    obtain ⟨hω1, hω2⟩ := hω ⟨t, ht⟩
    have hmat := opNorm_sketch_posSemidef_le_of_event hA.posSemidef hω1
    have hcoeff : ((1 / 4 : ℝ) + 1) * ‖A‖ + (1 / 4 : ℝ) * A.trace / k =
        5 * ‖A‖ / 4 + A.trace / (4 * k) := by ring
    rw [hcoeff] at hmat
    have hvec := sketch_vec_norm_sq_bounds_of_event hd hk1 (gradient φ (xIter t ω))
      (S ⟨t, ht⟩ (ω ⟨t, ht⟩)) hω2
    have hstep := thm_main_step_of_events hquad hμ hconv hnoise hd hA hmin hk hα hη
      (S ⟨t, ht⟩ (ω ⟨t, ht⟩)) (xIter t ω) hmat hvec.1
    have hSt : Sseq ω t = S ⟨t, ht⟩ (ω ⟨t, ht⟩) := by simp only [Sseq, ht, ↓reduceDIte]
    rw [zoGradIter_succ, hSt]
    exact hstep

/-- Explicit iteration and query complexity inequalities matching Eqs. `eq:TT` and `eq:Q` of
Corollary `cor:main` and Remark 1 (`Sec3_convegence_convex_quad.tex:178-197`,
`appendix.tex:370-380`):
when `(ℓ : ℝ) ≤ c * (k + Real.log (T / δ))` and `Real.log (T / δ) < k` (`c > 0`, `ℓ > 0`),
we have `k⁻¹ ≤ 2 * c / ℓ`, so the iteration threshold
`T₀ = ((20 * ‖A‖ + 4 * A.trace / k) / μ) * log (Δ₀ / ε)` and query count `Q₀ = T₀ * ℓ` satisfy
`T₀ ≤ (20 * ‖A‖ / μ + 8 * c * A.trace / (μ * ℓ)) * log (Δ₀ / ε)` and
`Q₀ ≤ (20 * ℓ * ‖A‖ / μ + 8 * c * A.trace / μ) * log (Δ₀ / ε)`. -/
theorem cor_main_complexity_bounds {d ℓ : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {μ k c T δ Δ₀ ε : ℝ}
    (hA : A.PosSemidef) (hμ : 0 < μ) (hk : 0 < k) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hlog_nonneg : 0 ≤ Real.log (Δ₀ / ε))
    (hℓ_bound : (ℓ : ℝ) ≤ c * (k + Real.log (T / δ)))
    (hk_gt : Real.log (T / δ) < k) :
    let T₀ := (20 * ‖A‖ + 4 * A.trace / k) / μ * Real.log (Δ₀ / ε)
    T₀ ≤ (20 * ‖A‖ / μ + 8 * c * A.trace / (μ * (ℓ : ℝ))) * Real.log (Δ₀ / ε) ∧
      T₀ * (ℓ : ℝ) ≤
        (20 * (ℓ : ℝ) * ‖A‖ / μ + 8 * c * A.trace / μ) * Real.log (Δ₀ / ε) := by
  intro T₀
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hℓ_le_2ck : (ℓ : ℝ) ≤ 2 * c * k := by nlinarith
  have hinv_k : k⁻¹ ≤ 2 * c / (ℓ : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hk hℓ_pos]
    linarith
  have htr : 0 ≤ A.trace := hA.trace_nonneg
  have htr_div : 4 * A.trace / k ≤ 8 * c * A.trace / (ℓ : ℝ) := by
    calc 4 * A.trace / k = 4 * A.trace * k⁻¹ := by ring
      _ ≤ 4 * A.trace * (2 * c / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hinv_k (by positivity)
      _ = 8 * c * A.trace / (ℓ : ℝ) := by ring
  have hcoeff :
      (20 * ‖A‖ + 4 * A.trace / k) / μ ≤ 20 * ‖A‖ / μ + 8 * c * A.trace / (μ * (ℓ : ℝ)) := by
    have h1 : (20 * ‖A‖ + 4 * A.trace / k) / μ ≤ (20 * ‖A‖ + 8 * c * A.trace / (ℓ : ℝ)) / μ :=
      div_le_div_of_nonneg_right (by linarith) hμ.le
    have h2 : (20 * ‖A‖ + 8 * c * A.trace / (ℓ : ℝ)) / μ =
        20 * ‖A‖ / μ + 8 * c * A.trace / (μ * (ℓ : ℝ)) := by
      field_simp [hμ.ne', hℓ_pos.ne']
    linarith
  have hT₀_le :
      T₀ ≤ (20 * ‖A‖ / μ + 8 * c * A.trace / (μ * (ℓ : ℝ))) * Real.log (Δ₀ / ε) :=
    mul_le_mul_of_nonneg_right hcoeff hlog_nonneg
  refine ⟨hT₀_le, ?_⟩
  have hQ_eq :
      ((20 * ‖A‖ / μ + 8 * c * A.trace / (μ * (ℓ : ℝ))) * Real.log (Δ₀ / ε)) * (ℓ : ℝ) =
        (20 * (ℓ : ℝ) * ‖A‖ / μ + 8 * c * A.trace / μ) * Real.log (Δ₀ / ε) := by
    field_simp [hμ.ne', hℓ_pos.ne']
  calc T₀ * (ℓ : ℝ)
      ≤ ((20 * ‖A‖ / μ + 8 * c * A.trace / (μ * (ℓ : ℝ))) * Real.log (Δ₀ / ε)) * (ℓ : ℝ) :=
        mul_le_mul_of_nonneg_right hT₀_le hℓ_pos.le
    _ = (20 * (ℓ : ℝ) * ‖A‖ / μ + 8 * c * A.trace / μ) * Real.log (Δ₀ / ε) := hQ_eq

end

end Papers.arxiv_2510_10945
