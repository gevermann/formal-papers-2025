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

public import Papers.arxiv_2510_10945.TraceEstimation
public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# SRHT Zeroth-Order Hessian Trace Estimation

Formalizes the Subsampled Randomized Hadamard Transform (SRHT) case of Appendix Lemma
`lem:trace` (item 3, Corollary 2 of Cortinovis & Kressner 2021, `appendix.tex:651-660`) and
Section 6 Theorem `thm:trace` (item 3, `Sec6_Trace_Estimation.tex:21-45`, `appendix.tex:465-504`)
of Haishan Ye, Xiangyu Chang, and Xi Chen, *A Unified Zeroth-Order Optimization Framework via
Oblivious Randomized Sketching* (`arXiv:2510.10945`), under standard Lean axioms.

## Main declarations

* **SRHT model**:
  `srhtVec`, `srhtSketchMat`, `srhtSignMeasure`, `srhtIdxMeasure`, `srhtMeasure`,
  `norm_srhtVec_sq`, `avg_matrixEnergyNormSq_srhtVec`.
* **Appendix Lemma `lem:trace`, Item 3**:
  `Papers.arxiv_2510_10945.lem_trace_srht` with the literal compiled sample-size threshold
  `(1 + √(8 * log (2 * 2^m / δ))) ^ 2 * ε⁻¹ ^ 2 * log (2 / δ) ≤ ℓ`.
* **Section 6 Theorem `thm:trace`, SRHT Case**:
  `Papers.arxiv_2510_10945.thm_trace_srht` with the literal compiled sample-size threshold.
-/

public section

namespace Papers.arxiv_2510_10945

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Private Probability and Matrix Helpers -/

private lemma measurable_finset_sum_srht {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inner_toEuclideanLin_toLp_eq_quadForm_srht {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫ =
      ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_single_toEuclideanLin_srht {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ), A.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫ =
      A i i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toLpLin_apply, dotProduct, Pi.single_apply]

private lemma trace_pos_of_posDef_srht {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : 0 < A.trace := by
  rw [hA.isHermitian.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩

private lemma measureReal_ge_one_sub_of_compl_le_srht {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) {δ : ℝ}
    (hcompl : P.real sᶜ ≤ δ) : 1 - δ ≤ P.real s := by
  have hadd : P.real s + P.real sᶜ = 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top P s)
      (measure_ne_top P sᶜ), measure_add_measure_compl₀ hs, measure_univ, ENNReal.toReal_one]
  linarith

private lemma measureReal_inter_eq_of_ae_srht {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    P.real (s ∩ {ω | p ω}) = P.real s := by
  rw [measureReal_def, measureReal_def]; congr 1
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc P s ≤ P (s ∩ {ω | p ω} ∪ {ω | ¬ p ω}) :=
        measure_mono fun ω hω ↦ (em (p ω)).imp (fun h ↦ ⟨hω, h⟩) id
    _ ≤ P (s ∩ {ω | p ω}) + P {ω | ¬ p ω} := measure_union_le _ _
    _ = P (s ∩ {ω | p ω}) := by rw [ae_iff.mp hp, add_zero]

private lemma two_mul_exp_neg_le_delta_of_ge_srht {D t δ : ℝ} (hδ : 0 < δ)
    (hge : Real.log (2 / δ) ≤ t / D) : 2 * Real.exp (-t / D) ≤ δ := by
  have h1 : Real.exp (-t / D) ≤ δ / 2 := by
    rw [neg_div, Real.exp_neg, ← inv_div (2 : ℝ) δ]
    exact inv_anti₀ (div_pos two_pos hδ)
      ((Real.exp_log (div_pos two_pos hδ)).symm.trans_le (Real.exp_le_exp.mpr hge))
  linarith

/-! ### 2. SRHT Model and Basic Identities -/

/-- Unnormalized SRHT column vector `(D * H)_k` of dimension `2 ^ m` with `r`-th coordinate
`σ r * walshHadamard m r k`. -/
def srhtVec (m : ℕ) (σ : Fin (2 ^ m) → ℝ) (k : Fin (2 ^ m)) : EuclideanSpace ℝ (Fin (2 ^ m)) :=
  WithLp.toLp 2 fun r ↦ σ r * walshHadamard m r k

/-- Definitional unfolding of `srhtVec`. -/
lemma srhtVec_def (m : ℕ) (σ : Fin (2 ^ m) → ℝ) (k : Fin (2 ^ m)) :
    srhtVec m σ k = WithLp.toLp 2 (fun r ↦ σ r * walshHadamard m r k) := by rfl

/-- Coordinate evaluation of `srhtVec`. -/
@[simp] lemma srhtVec_apply (m : ℕ) (σ : Fin (2 ^ m) → ℝ) (k r : Fin (2 ^ m)) :
    (srhtVec m σ k).ofLp r = σ r * walshHadamard m r k := by rfl

/-- Normalized SRHT sketching matrix `S ∈ ℝ^{2^m × ℓ}` with `(r, i)` entry
`ℓ^(-1/2) * σ r * walshHadamard m r (idx i)`. -/
def srhtSketchMat (m ℓ : ℕ) (σ : Fin (2 ^ m) → ℝ) (idx : Fin ℓ → Fin (2 ^ m)) :
    Matrix (Fin (2 ^ m)) (Fin ℓ) ℝ :=
  Matrix.of fun r i ↦ ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * σ r * walshHadamard m r (idx i)

/-- Entry evaluation of `srhtSketchMat`. -/
@[simp] lemma srhtSketchMat_apply (m ℓ : ℕ) (σ : Fin (2 ^ m) → ℝ) (idx : Fin ℓ → Fin (2 ^ m))
    (r : Fin (2 ^ m)) (i : Fin ℓ) :
    srhtSketchMat m ℓ σ idx r i =
      ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * σ r * walshHadamard m r (idx i) := by rfl

/-- Product Rademacher measure on the diagonal sign vector `σ : Fin (2 ^ m) → ℝ`. -/
def srhtSignMeasure (m : ℕ) : Measure (Fin (2 ^ m) → ℝ) :=
  Measure.pi fun _ : Fin (2 ^ m) ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional unfolding of `srhtSignMeasure`. -/
lemma srhtSignMeasure_def (m : ℕ) :
    srhtSignMeasure m = Measure.pi fun _ : Fin (2 ^ m) ↦ TauCeti.Probability.rademacherMeasure := by
  rfl

private def srhtUniformCoord (m : ℕ) : Measure (Fin (2 ^ m)) :=
  ((2 ^ m : ℝ≥0∞))⁻¹ • Measure.count

private instance instIsProbabilityMeasureSrhtUniformCoord (m : ℕ) :
    IsProbabilityMeasure (srhtUniformCoord m) := by
  refine ⟨?_⟩
  rw [srhtUniformCoord, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  have hcast : ((2 ^ m : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ m := by push_cast; rfl
  rw [ENat.toENNReal_coe, hcast]
  exact ENNReal.inv_mul_cancel (pow_ne_zero m (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

/-- Product uniform measure on the `ℓ` sampled column indices `idx : Fin ℓ → Fin (2 ^ m)`. -/
def srhtIdxMeasure (m ℓ : ℕ) : Measure (Fin ℓ → Fin (2 ^ m)) :=
  Measure.pi fun _ : Fin ℓ ↦ ((2 ^ m : ℝ≥0∞))⁻¹ • Measure.count

/-- Definitional unfolding of `srhtIdxMeasure`. -/
lemma srhtIdxMeasure_def (m ℓ : ℕ) :
    srhtIdxMeasure m ℓ = Measure.pi fun _ : Fin ℓ ↦ ((2 ^ m : ℝ≥0∞))⁻¹ • Measure.count := by rfl

/-- Joint SRHT probability measure on `(σ, idx)` pairs. -/
def srhtMeasure (m ℓ : ℕ) : Measure ((Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m))) :=
  (srhtSignMeasure m).prod (srhtIdxMeasure m ℓ)

/-- Definitional unfolding of `srhtMeasure`. -/
lemma srhtMeasure_def (m ℓ : ℕ) :
    srhtMeasure m ℓ = (srhtSignMeasure m).prod (srhtIdxMeasure m ℓ) := by rfl

instance instIsProbabilityMeasureSrhtSignMeasure (m : ℕ) :
    IsProbabilityMeasure (srhtSignMeasure m) := by
  rw [srhtSignMeasure_def]; infer_instance

instance instIsProbabilityMeasureSrhtIdxMeasure (m ℓ : ℕ) :
    IsProbabilityMeasure (srhtIdxMeasure m ℓ) := by
  have h : srhtIdxMeasure m ℓ = Measure.pi fun _ : Fin ℓ ↦ srhtUniformCoord m := rfl
  rw [h]; infer_instance

instance instIsProbabilityMeasureSrhtMeasure (m ℓ : ℕ) :
    IsProbabilityMeasure (srhtMeasure m ℓ) := by
  rw [srhtMeasure_def]; infer_instance

/-- Every unnormalized SRHT vector with `±1` diagonal signs has squared Euclidean norm `2 ^ m`. -/
theorem norm_srhtVec_sq (m : ℕ) {σ : Fin (2 ^ m) → ℝ} (hσ : ∀ r, σ r ^ 2 = 1)
    (k : Fin (2 ^ m)) : ‖srhtVec m σ k‖ ^ 2 = ((2 ^ m : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [srhtVec_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [hσ, isHadamard_entry_sq (isHadamard_walshHadamard m)]
  simp

/-- Averaging the quadratic form `matrixEnergyNormSq A (srhtVec m σ k)` over all `k : Fin (2 ^ m)`
recovers `A.trace` exactly whenever `σ r ^ 2 = 1` for all `r`. -/
theorem avg_matrixEnergyNormSq_srhtVec (m : ℕ) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)
    {σ : Fin (2 ^ m) → ℝ} (hσ : ∀ r, σ r ^ 2 = 1) :
    (((2 ^ m : ℕ) : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), matrixEnergyNormSq A (srhtVec m σ k) =
      A.trace := by
  have hHH : walshHadamard m * (walshHadamard m)ᵀ = ((2 ^ m : ℕ) : ℝ) • 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      (isHadamard_walshHadamard m).mul_conjTranspose
  have hrow (r s : Fin (2 ^ m)) :
      ∑ k : Fin (2 ^ m), walshHadamard m r k * walshHadamard m s k =
        if r = s then ((2 ^ m : ℕ) : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congr_fun (congr_fun hHH r) s
  have hsum : ∑ k : Fin (2 ^ m), matrixEnergyNormSq A (srhtVec m σ k) =
      ((2 ^ m : ℕ) : ℝ) * A.trace := by
    have hexp (k : Fin (2 ^ m)) : matrixEnergyNormSq A (srhtVec m σ k) =
        ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m),
          (A r s * σ r * σ s) * (walshHadamard m r k * walshHadamard m s k) := by
      rw [matrixEnergyNormSq_def, srhtVec_def, inner_toEuclideanLin_toLp_eq_quadForm_srht]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    calc ∑ r : Fin (2 ^ m), ∑ k : Fin (2 ^ m), ∑ s : Fin (2 ^ m),
            (A r s * σ r * σ s) * (walshHadamard m r k * walshHadamard m s k)
        = ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m),
            (A r s * σ r * σ s) * (if r = s then ((2 ^ m : ℕ) : ℝ) else 0) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, hrow r s]
      _ = ∑ r : Fin (2 ^ m), (A r r * σ r ^ 2) * ((2 ^ m : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [Ne.symm hs])
              (fun h ↦ absurd (Finset.mem_univ r) h)]
            simp [sq, mul_assoc]
      _ = ((2 ^ m : ℕ) : ℝ) * A.trace := by
          simp_rw [hσ, mul_one, ← Finset.sum_mul, Matrix.trace, Matrix.diag]; ring
  rw [hsum]; have hd_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd_ne]

/-! ### 3. Concentration Bounds: McDiarmid/Bernstein (Small `δ`) and Chebyshev (Moderate `δ`) -/

private def clampSign (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma clampSign_abs_sub_le (x y : ℝ) : |clampSign x - clampSign y| ≤ 2 := by
  have hx1 : -1 ≤ clampSign x := le_max_left _ _
  have hx2 : clampSign x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hy1 : -1 ≤ clampSign y := le_max_left _ _
  have hy2 : clampSign y ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  rw [abs_le]; constructor <;> linarith

private lemma clampSign_eq_of_one_or_neg_one {x : ℝ} (hx : x = 1 ∨ x = -1) : clampSign x = x := by
  rcases hx with rfl | rfl <;> norm_num [clampSign]

private lemma srhtSignMeasure_ae_pm (m : ℕ) :
    ∀ᵐ σ ∂(srhtSignMeasure m), ∀ r : Fin (2 ^ m), σ r = 1 ∨ σ r = -1 := by
  rw [ae_all_iff]
  intro r
  have hmap : (srhtSignMeasure m).map (fun σ : Fin (2 ^ m) → ℝ ↦ σ r) =
      TauCeti.Probability.rademacherMeasure :=
    (measurePreserving_eval (fun _ : Fin (2 ^ m) ↦ TauCeti.Probability.rademacherMeasure) r).map_eq
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap

private lemma srht_bad_measurableSet {m ℓ : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)
    (ε : ℝ) :
    MeasurableSet {p : (Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m)) | ε * A.trace <
      |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace|} := by
  have hterm (i : Fin ℓ) : Measurable (fun p : (Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m)) ↦
      matrixEnergyNormSq A (srhtVec m p.1 (p.2 i))) := by
    have heq : (fun p : (Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m)) ↦
        matrixEnergyNormSq A (srhtVec m p.1 (p.2 i))) =
        fun p ↦ ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m),
          A r s * (p.1 r * walshHadamard m r (p.2 i)) *
            (p.1 s * walshHadamard m s (p.2 i)) := by
      funext p; rw [matrixEnergyNormSq_def, srhtVec_def, inner_toEuclideanLin_toLp_eq_quadForm_srht]
    rw [heq]
    refine measurable_finset_sum_srht Finset.univ fun r _ ↦
      measurable_finset_sum_srht Finset.univ fun s _ ↦
        (measurable_const.mul (((measurable_pi_apply r).comp measurable_fst).mul
          ((measurable_of_finite _).comp ((measurable_pi_apply i).comp measurable_snd)))).mul
          (((measurable_pi_apply s).comp measurable_fst).mul
            ((measurable_of_finite _).comp ((measurable_pi_apply i).comp measurable_snd)))
  exact measurableSet_Ioi.preimage (continuous_abs.measurable.comp
    (((measurable_finset_sum_srht Finset.univ fun i _ ↦ hterm i).const_mul _).sub_const _))

private lemma integral_srhtVec_quadForm_sign (m : ℕ) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)
    (k : Fin (2 ^ m)) :
    ∫ σ, matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k) ∂(srhtSignMeasure m) = A.trace := by
  let B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
    Matrix.of fun r s ↦ A r s * walshHadamard m r k * walshHadamard m s k
  have hcongr : (fun σ ↦ matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k)) =ᵐ[srhtSignMeasure m]
      hutchinsonEst B (fun r σ ↦ σ r) := by
    filter_upwards [srhtSignMeasure_ae_pm m] with σ hσ
    rw [matrixEnergyNormSq_def, srhtVec_def, inner_toEuclideanLin_toLp_eq_quadForm_srht,
      hutchinsonEst_def, quadForm_def]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Function.comp_apply, clampSign_eq_of_one_or_neg_one (hσ r),
      clampSign_eq_of_one_or_neg_one (hσ s), B, Matrix.of_apply]
    ring
  have hind : iIndepFun (fun (r : Fin (2 ^ m)) (σ : Fin (2 ^ m) → ℝ) ↦ σ r)
      (srhtSignMeasure m) := by
    rw [srhtSignMeasure_def]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw (r : Fin (2 ^ m)) : HasLaw (fun σ : Fin (2 ^ m) → ℝ ↦ σ r)
      TauCeti.Probability.rademacherMeasure (srhtSignMeasure m) :=
    ⟨(measurable_pi_apply r).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (2 ^ m) ↦ TauCeti.Probability.rademacherMeasure)
        r).map_eq⟩
  rw [integral_congr_ae hcongr, integral_hutchinsonEst_eq_trace_rademacher B hind hlaw]
  simp only [Matrix.trace, Matrix.diag, B, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq := isHadamard_entry_sq (isHadamard_walshHadamard m) r k
  rw [mul_assoc, ← sq, hsq, mul_one]

private lemma srht_sign_good_event_prob (m : ℕ) {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ}
    (hA : A.PosDef) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let d : ℝ := ((2 ^ m : ℕ) : ℝ)
    let M : ℝ := (1 + √(2 * Real.log (2 * d / δ))) ^ 2 * A.trace
    let G : Set (Fin (2 ^ m) → ℝ) :=
      {σ | (∀ r, σ r = 1 ∨ σ r = -1) ∧ ∀ k, matrixEnergyNormSq A (srhtVec m σ k) ≤ M}
    MeasurableSet G ∧ (srhtSignMeasure m).real Gᶜ ≤ δ / 2 := by
  intro d M G
  have hd_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have htr_pos : 0 < A.trace := trace_pos_of_posDef_srht hd_pos hA
  have hlog_nn : 0 ≤ Real.log (2 * d / δ) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hδ0]
    have hd1 : (1 : ℝ) ≤ d := by dsimp only [d]; exact_mod_cast Nat.one_le_two_pow
    linarith
  have hmeas_sign : MeasurableSet {σ : Fin (2 ^ m) → ℝ | ∀ r, σ r = 1 ∨ σ r = -1} := by
    have : {σ : Fin (2 ^ m) → ℝ | ∀ r, σ r = 1 ∨ σ r = -1} =
        ⋂ r : Fin (2 ^ m), (fun σ : Fin (2 ^ m) → ℝ ↦ σ r) ⁻¹' ({1} ∪ {-1}) := by
      ext σ; simp [or_comm]
    rw [this]
    exact MeasurableSet.iInter fun r ↦
      ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).preimage
        (measurable_pi_apply r)
  have hmeas_q (k : Fin (2 ^ m)) :
      Measurable (fun σ : Fin (2 ^ m) → ℝ ↦ matrixEnergyNormSq A (srhtVec m σ k)) := by
    have heq : (fun σ ↦ matrixEnergyNormSq A (srhtVec m σ k)) =
        fun σ ↦ ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m),
          A r s * (σ r * walshHadamard m r k) * (σ s * walshHadamard m s k) := by
      funext σ; rw [matrixEnergyNormSq_def, srhtVec_def, inner_toEuclideanLin_toLp_eq_quadForm_srht]
    rw [heq]; fun_prop
  have hmeas_G : MeasurableSet G := by
    have hG_eq : G = {σ : Fin (2 ^ m) → ℝ | ∀ r, σ r = 1 ∨ σ r = -1} ∩
        ⋂ k : Fin (2 ^ m), (fun σ ↦ matrixEnergyNormSq A (srhtVec m σ k)) ⁻¹' Iic M := by
      ext σ; simp [G]
    rw [hG_eq]
    exact hmeas_sign.inter (MeasurableSet.iInter fun k ↦ measurableSet_Iic.preimage (hmeas_q k))
  refine ⟨hmeas_G, ?_⟩
  let B := CFC.sqrt A
  have hAnn (r : Fin (2 ^ m)) : 0 ≤ A r r := by
    rw [← inner_single_toEuclideanLin_srht A r, ← matrixEnergyNormSq_def]
    exact matrixEnergyNormSq_nonneg hA.posSemidef _
  have hB_norm_col (r : Fin (2 ^ m)) :
      ‖B.toEuclideanLin (EuclideanSpace.single r (1 : ℝ))‖ = √(A r r) := by
    have hsq : ‖B.toEuclideanLin (EuclideanSpace.single r (1 : ℝ))‖ ^ 2 = A r r := by
      rw [← matrixEnergyNormSq_eq_norm_sqrt_sq hA.posSemidef, matrixEnergyNormSq_def,
        inner_single_toEuclideanLin_srht]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsingle_k (k : Fin (2 ^ m)) :
      (srhtSignMeasure m).real {σ | M < matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k)} ≤
        δ / (2 * d) := by
    let f : (Fin (2 ^ m) → ℝ) → ℝ := fun σ ↦ ‖B.toEuclideanLin (srhtVec m (clampSign ∘ σ) k)‖
    have hf_sq (σ : Fin (2 ^ m) → ℝ) :
        f σ ^ 2 = matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k) :=
      (matrixEnergyNormSq_eq_norm_sqrt_sq hA.posSemidef _).symm
    have hf_meas : Measurable f := by
      have hvec : Measurable (fun σ : Fin (2 ^ m) → ℝ ↦ srhtVec m (clampSign ∘ σ) k) := by
        rw [show (fun σ ↦ srhtVec m (clampSign ∘ σ) k) =
            (WithLp.toLp 2) ∘ (fun σ r ↦ clampSign (σ r) * walshHadamard m r k) from rfl]
        refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 ^ m) ↦ ℝ)).measurable.comp ?_
        exact measurable_pi_iff.mpr fun r ↦
          ((measurable_const.max (measurable_const.min measurable_id)).comp
            (measurable_pi_apply r)).mul measurable_const
      exact (B.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hvec).norm
    let c : Fin (2 ^ m) → ℝ := fun r ↦ 2 * √(A r r)
    have hbd : HasBoundedDifferences f c := by
      rw [hasBoundedDifferences_iff]
      intro r σ σ' hdiff
      have hv_diff : srhtVec m (clampSign ∘ σ) k - srhtVec m (clampSign ∘ σ') k =
          ((clampSign (σ r) - clampSign (σ' r)) * walshHadamard m r k) •
            EuclideanSpace.single r (1 : ℝ) := by
        ext j; by_cases hj : j = r
        · subst hj; simp [srhtVec_apply, sub_mul]
        · simp [srhtVec_apply, hj, hdiff j hj]
      have htri : |f σ - f σ'| ≤
          ‖B.toEuclideanLin (srhtVec m (clampSign ∘ σ) k - srhtVec m (clampSign ∘ σ') k)‖ := by
        simpa [f, map_sub] using abs_norm_sub_norm_le
          (B.toEuclideanLin (srhtVec m (clampSign ∘ σ) k))
          (B.toEuclideanLin (srhtVec m (clampSign ∘ σ') k))
      have hHabs : |walshHadamard m r k| = 1 := by
        have hsq := isHadamard_entry_sq (isHadamard_walshHadamard m) r k
        nlinarith [sq_abs (walshHadamard m r k), abs_nonneg (walshHadamard m r k)]
      calc |f σ - f σ'|
          ≤ ‖B.toEuclideanLin (((clampSign (σ r) - clampSign (σ' r)) * walshHadamard m r k) •
              EuclideanSpace.single r (1 : ℝ))‖ := by rwa [hv_diff] at htri
        _ = |clampSign (σ r) - clampSign (σ' r)| * |walshHadamard m r k| * √(A r r) := by
            rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, hB_norm_col r]
        _ ≤ 2 * 1 * √(A r r) := by
            rw [hHabs]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (clampSign_abs_sub_le _ _) zero_le_one)
              (Real.sqrt_nonneg _)
        _ = c r := by simp [c]
    have hsum_c : ∑ r : Fin (2 ^ m), c r ^ 2 = 4 * A.trace := by
      simp only [c, mul_pow]; simp_rw [Real.sq_sqrt (hAnn _)]
      rw [← Finset.mul_sum]; norm_num; rfl
    have hint_le : ∫ σ, f σ ∂(srhtSignMeasure m) ≤ √(A.trace) := by
      have hf_memLp : MemLp f 2 (srhtSignMeasure m) :=
        hbd.memLp (fun _ ↦ TauCeti.Probability.rademacherMeasure) hf_meas 2
      have hsq_int : Integrable (fun σ ↦ f σ ^ 2) (srhtSignMeasure m) := hf_memLp.integrable_sq
      have hf_int : Integrable f (srhtSignMeasure m) := hf_memLp.integrable one_le_two
      set μf := ∫ y, f y ∂(srhtSignMeasure m)
      have hvar_nn : 0 ≤ ∫ σ, (f σ - μf) ^ 2 ∂(srhtSignMeasure m) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ σ, (f σ - μf) ^ 2 ∂(srhtSignMeasure m) =
          (∫ σ, f σ ^ 2 ∂(srhtSignMeasure m)) - μf ^ 2 := by
        have h1 : (fun σ ↦ (f σ - μf) ^ 2) = fun σ ↦ (f σ ^ 2 - 2 * μf * f σ) + μf ^ 2 := by
          funext σ; ring
        have h2 : Integrable (fun σ ↦ 2 * μf * f σ) (srhtSignMeasure m) := hf_int.const_mul _
        have h3 : Integrable (fun σ ↦ f σ ^ 2 - 2 * μf * f σ) (srhtSignMeasure m) := hsq_int.sub h2
        rw [h1, integral_add h3 (integrable_const _), integral_sub hsq_int h2,
          integral_const_mul, integral_const, probReal_univ, one_smul]; ring
      have hsq_eq : ∫ σ, f σ ^ 2 ∂(srhtSignMeasure m) = A.trace := by
        simp_rw [hf_sq]; exact integral_srhtVec_quadForm_sign m A k
      have hint_nn : 0 ≤ μf := integral_nonneg fun _ ↦ norm_nonneg _
      rw [← Real.sqrt_sq hint_nn]; exact Real.sqrt_le_sqrt (by linarith)
    set t : ℝ := √(2 * Real.log (2 * d / δ)) * √(A.trace)
    have hsub : {σ | M < matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k)} ⊆
        {σ | t ≤ f σ - ∫ y, f y ∂(srhtSignMeasure m)} := by
      intro σ hσ; simp only [mem_ofPred_eq] at hσ ⊢
      have h1 : ((1 + √(2 * Real.log (2 * d / δ))) * √(A.trace)) ^ 2 = M := by
        rw [mul_pow, Real.sq_sqrt htr_pos.le]
      rw [← hf_sq σ] at hσ
      have hf_gt : (1 + √(2 * Real.log (2 * d / δ))) * √(A.trace) < f σ := by
        nlinarith [norm_nonneg (B.toEuclideanLin (srhtVec m (clampSign ∘ σ) k)),
          show (0 : ℝ) ≤ (1 + √(2 * Real.log (2 * d / δ))) * √(A.trace) by positivity]
      linarith
    have hexp_eq : -2 * t ^ 2 / ∑ r : Fin (2 ^ m), c r ^ 2 = -Real.log (2 * d / δ) := by
      rw [hsum_c]
      have ht_sq : t ^ 2 = 2 * Real.log (2 * d / δ) * A.trace := by
        dsimp only [t]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt htr_pos.le]
      rw [ht_sq]; field_simp [htr_pos.ne']; ring
    calc (srhtSignMeasure m).real {σ | M < matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k)}
        ≤ (srhtSignMeasure m).real {σ | t ≤ f σ - ∫ y, f y ∂(srhtSignMeasure m)} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-2 * t ^ 2 / ∑ r : Fin (2 ^ m), c r ^ 2) :=
          hbd.measureReal_sub_integral_ge_le (fun _ ↦ TauCeti.Probability.rademacherMeasure)
            hf_meas (by positivity)
      _ = δ / (2 * d) := by rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hsign_zero : (srhtSignMeasure m).real {σ | ¬ ∀ r, σ r = 1 ∨ σ r = -1} = 0 := by
    rw [measureReal_def, ae_iff.mp (srhtSignMeasure_ae_pm m), ENNReal.toReal_zero]
  have hGc_sub : Gᶜ ⊆ {σ | ¬ ∀ r, σ r = 1 ∨ σ r = -1} ∪
      ⋃ k : Fin (2 ^ m), {σ | M < matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k)} := by
    intro σ hσ
    by_cases h1 : ∀ r, σ r = 1 ∨ σ r = -1
    · right
      simp only [G, mem_compl_iff, mem_ofPred_eq, not_and, not_forall, not_le] at hσ
      obtain ⟨k, hk⟩ := hσ h1
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have heq : clampSign ∘ σ = σ := funext fun r ↦ clampSign_eq_of_one_or_neg_one (h1 r)
      simpa [heq] using hk
    · exact Or.inl h1
  calc (srhtSignMeasure m).real Gᶜ
      ≤ (srhtSignMeasure m).real ({σ | ¬ ∀ r, σ r = 1 ∨ σ r = -1} ∪
          ⋃ k : Fin (2 ^ m), {σ | M < matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k)}) :=
        measureReal_mono hGc_sub
    _ ≤ (srhtSignMeasure m).real {σ | ¬ ∀ r, σ r = 1 ∨ σ r = -1} +
          (srhtSignMeasure m).real (⋃ k : Fin (2 ^ m),
            {σ | M < matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k)}) :=
        measureReal_union_le _ _
    _ ≤ 0 + ∑ k : Fin (2 ^ m),
          (srhtSignMeasure m).real
            {σ | M < matrixEnergyNormSq A (srhtVec m (clampSign ∘ σ) k)} := by
        rw [hsign_zero]; gcongr; exact measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin (2 ^ m), δ / (2 * d) := by
        rw [zero_add]; exact Finset.sum_le_sum fun k _ ↦ hsingle_k k
    _ = δ / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd_ne : d ≠ 0 := by positivity
        dsimp only [d] at hd_ne ⊢; field_simp [hd_ne]

/-- McDiarmid/Bernstein SRHT trace-estimation tail bound for the explicit threshold
`2 * (1 + ε / 3) * (1 + √(2 * log (2 * 2^m / δ))) ^ 2 * ε⁻¹ ^ 2 * log (4 / δ) ≤ ℓ`. -/
private lemma lem_trace_srht_bernstein {m ℓ : ℕ} (hℓ : 0 < ℓ)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ} (hA : A.PosDef)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hℓ_ge : 2 * (1 + ε / 3) * (1 + √(2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ) / δ))) ^ 2 *
      ε⁻¹ ^ 2 * Real.log (4 / δ) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (srhtMeasure m ℓ).real
      {p | |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace| ≤
        ε * A.trace} := by
  have hd_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have htr_pos : 0 < A.trace := trace_pos_of_posDef_srht hd_pos hA
  set d : ℝ := ((2 ^ m : ℕ) : ℝ)
  set M : ℝ := (1 + √(2 * Real.log (2 * d / δ))) ^ 2 * A.trace
  have hM_ge_tr : A.trace ≤ M := by
    have h1 : (1 : ℝ) ≤ (1 + √(2 * Real.log (2 * d / δ))) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (2 * Real.log (2 * d / δ))]
    nlinarith
  have hM_pos : 0 < M := lt_of_lt_of_le htr_pos hM_ge_tr
  obtain ⟨hG_meas, hG_compl⟩ := srht_sign_good_event_prob m hA hδ0 hδ1
  set G : Set (Fin (2 ^ m) → ℝ) :=
    {σ | (∀ r, σ r = 1 ∨ σ r = -1) ∧ ∀ k, matrixEnergyNormSq A (srhtVec m σ k) ≤ M}
  set Bad : Set ((Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m))) :=
    {p | ε * A.trace <
      |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace|}
  have hBad_meas : MeasurableSet Bad := srht_bad_measurableSet A ε
  have hcond_le (σ : Fin (2 ^ m) → ℝ) (hσ : σ ∈ G) :
      (srhtIdxMeasure m ℓ).real (Prod.mk σ ⁻¹' Bad) ≤ δ / 2 := by
    have hσ_sq (r : Fin (2 ^ m)) : σ r ^ 2 = 1 := by rcases hσ.1 r with h | h <;> simp [h]
    let q : Fin (2 ^ m) → ℝ := fun k ↦ matrixEnergyNormSq A (srhtVec m σ k)
    let Y : Fin (2 ^ m) → ℝ := fun k ↦ q k - A.trace
    have hq_nn (k : Fin (2 ^ m)) : 0 ≤ q k := matrixEnergyNormSq_nonneg hA.posSemidef _
    have hint_nu (g : Fin (2 ^ m) → ℝ) :
        ∫ k, g k ∂(srhtUniformCoord m) = d⁻¹ * ∑ k : Fin (2 ^ m), g k := by
      simp only [srhtUniformCoord, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, smul_eq_mul]
      rw [integral_fintype Integrable.of_finite]; simp [d]
    have hsum_q : ∑ k : Fin (2 ^ m), q k = d * A.trace := by
      have havg := avg_matrixEnergyNormSq_srhtVec m A hσ_sq
      have hd_ne : d ≠ 0 := by positivity
      dsimp only [q, d] at havg ⊢; field_simp [hd_ne] at havg ⊢; linarith
    have hY_mean : ∫ k, Y k ∂(srhtUniformCoord m) = 0 := by
      rw [hint_nu]
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; rw [hsum_q]; dsimp only [d]; ring
    have hY_abs (k : Fin (2 ^ m)) : |Y k| ≤ M := by
      rw [abs_le]; constructor <;> linarith [hq_nn k, hσ.2 k, htr_pos, hM_ge_tr]
    have hY_sq_int : ∫ k, Y k ^ 2 ∂(srhtUniformCoord m) ≤ M * A.trace := by
      rw [hint_nu]
      have hsum_le : ∑ k : Fin (2 ^ m), Y k ^ 2 ≤ d * (M * A.trace) := by
        have h1 : ∑ k : Fin (2 ^ m), Y k ^ 2 = (∑ k : Fin (2 ^ m), q k ^ 2) - d * A.trace ^ 2 := by
          have hexp : ∑ k : Fin (2 ^ m), (q k - A.trace) ^ 2 =
              (∑ k : Fin (2 ^ m), q k ^ 2) - 2 * A.trace * (∑ k : Fin (2 ^ m), q k) +
                d * A.trace ^ 2 := by
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [Finset.mul_sum]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hexp, hsum_q]; ring
        have h2 : ∑ k : Fin (2 ^ m), q k ^ 2 ≤ M * ∑ k : Fin (2 ^ m), q k := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ by nlinarith [hq_nn k, hσ.2 k]
        rw [h1]; nlinarith [sq_nonneg A.trace, show (0 : ℝ) ≤ d by positivity]
      have hd_pos_r : (0 : ℝ) < d := by positivity
      calc d⁻¹ * ∑ k : Fin (2 ^ m), Y k ^ 2
          ≤ d⁻¹ * (d * (M * A.trace)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = M * A.trace := by field_simp [hd_pos_r.ne']
    have hsg_coord : HasTwoSidedSubGammaMGF Y (Real.toNNReal (M * A.trace))
        (Real.toNNReal M / 3) (srhtUniformCoord m) :=
      (hasTwoSidedSubGammaMGF_of_ae_abs_le (b := Real.toNNReal M)
        (measurable_of_finite Y).aemeasurable hY_mean
        (.of_forall fun k ↦ by rw [Real.coe_toNNReal _ hM_pos.le]; exact hY_abs k)).mono
        (Real.toNNReal_le_toNNReal hY_sq_int) le_rfl
    have hind : iIndepFun (fun (i : Fin ℓ) (idx : Fin ℓ → Fin (2 ^ m)) ↦ Y (idx i))
        (srhtIdxMeasure m ℓ) :=
      (iIndepFun_pi (μ := fun _ : Fin ℓ ↦ srhtUniformCoord m) fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ Y) (fun _ ↦ measurable_of_finite Y)
    have hsg_i (i : Fin ℓ) :
        HasTwoSidedSubGammaMGF (fun idx : Fin ℓ → Fin (2 ^ m) ↦ Y (idx i))
          (Real.toNNReal (M * A.trace)) (Real.toNNReal M / 3) (srhtIdxMeasure m ℓ) := by
      have hsg' := hsg_coord
      rw [← (measurePreserving_eval (fun _ : Fin ℓ ↦ srhtUniformCoord m) i).map_eq] at hsg'
      exact HasTwoSidedSubGammaMGF.of_map (ν := srhtIdxMeasure m ℓ)
        (measurable_pi_apply i).aemeasurable hsg'
    have hscaled := (HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind
      (v := fun _ ↦ Real.toNNReal (M * A.trace)) (c := fun _ ↦ Real.toNNReal M / 3)
      (s := Finset.univ) (fun i _ ↦ hsg_i i)).const_mul ((ℓ : ℝ)⁻¹)
    have hℓr : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    have hinv : ‖(ℓ : ℝ)⁻¹‖ = (ℓ : ℝ)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hℓ))]
    have hsum_id : (fun idx : Fin ℓ → Fin (2 ^ m) ↦ (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, Y (idx i)) =
        fun idx ↦ (ℓ : ℝ)⁻¹ * (∑ i : Fin ℓ, q (idx i)) - A.trace := by
      funext idx
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hℓr]
    rw [hsum_id] at hscaled
    have hmono := hscaled.mono (v' := Real.toNNReal (M * A.trace) / (ℓ : ℝ≥0))
      (c' := (Real.toNNReal M / 3) / (ℓ : ℝ≥0))
      (by change ((‖(ℓ : ℝ)⁻¹‖₊ ^ 2 * ∑ _i : Fin ℓ, Real.toNNReal (M * A.trace) : ℝ≥0) : ℝ) ≤
            ((Real.toNNReal (M * A.trace) / (ℓ : ℝ≥0) : ℝ≥0) : ℝ)
          push_cast; rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact le_of_eq (by field_simp [hℓr]))
      (by change ((‖(ℓ : ℝ)⁻¹‖₊ *
            Finset.univ.sup (fun _ : Fin ℓ ↦ Real.toNNReal M / 3) : ℝ≥0) : ℝ) ≤
            (((Real.toNNReal M / 3) / (ℓ : ℝ≥0) : ℝ≥0) : ℝ)
          rw [Finset.sup_const ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩]; push_cast; rw [hinv]
          exact le_of_eq (by field_simp [hℓr]))
    have htail := hmono.measureReal_abs_ge_le (t := ε * A.trace) (by positivity)
    have hsub : Prod.mk σ ⁻¹' Bad ⊆
        {idx | ε * A.trace ≤ |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, q (idx i) - A.trace|} := by
      intro idx hidx; simp only [Bad, mem_preimage, mem_ofPred_eq] at hidx ⊢; exact hidx.le
    refine (measureReal_mono hsub).trans (htail.trans ?_)
    have hden_eq : 2 * (((Real.toNNReal (M * A.trace) / (ℓ : ℝ≥0) : ℝ≥0) : ℝ) +
        (((Real.toNNReal M / 3) / (ℓ : ℝ≥0) : ℝ≥0) : ℝ) * (ε * A.trace)) =
        2 * (1 + ε / 3) * M * A.trace / (ℓ : ℝ) := by
      push_cast; rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hM_pos.le]
      field_simp [hℓr]
    rw [hden_eq, show -((ε * A.trace) ^ 2) / (2 * (1 + ε / 3) * M * A.trace / (ℓ : ℝ)) =
      -((ℓ : ℝ) * (ε * A.trace) ^ 2) / (2 * (1 + ε / 3) * M * A.trace) by field_simp [hℓr]]
    refine two_mul_exp_neg_le_delta_of_ge_srht (by positivity) ?_
    rw [show 2 / (δ / 2) = 4 / δ by ring, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hℓ_ge (show (0 : ℝ) ≤ (ε * A.trace) ^ 2 by positivity)
    have hLHS : 2 * (1 + ε / 3) * (1 + √(2 * Real.log (2 * d / δ))) ^ 2 * ε⁻¹ ^ 2 *
        Real.log (4 / δ) * (ε * A.trace) ^ 2 =
        Real.log (4 / δ) * (2 * (1 + ε / 3) * M * A.trace) := by
      dsimp only [M]; field_simp [hε0.ne']
    linarith
  have hprod_le : (srhtMeasure m ℓ) Bad ≤ ENNReal.ofReal δ := by
    rw [srhtMeasure_def, Measure.prod_apply hBad_meas]
    have hpt (σ : Fin (2 ^ m) → ℝ) :
        (srhtIdxMeasure m ℓ) (Prod.mk σ ⁻¹' Bad) ≤
          G.indicator (fun _ ↦ ENNReal.ofReal (δ / 2)) σ +
            Gᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) σ := by
      by_cases hσ : σ ∈ G
      · rw [indicator_of_mem hσ, indicator_of_notMem (not_not.mpr hσ), add_zero]
        have h1 := hcond_le σ hσ; rw [measureReal_def] at h1
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal h1)
      · rw [indicator_of_notMem hσ, indicator_of_mem hσ, zero_add]; exact prob_le_one
    calc ∫⁻ σ, (srhtIdxMeasure m ℓ) (Prod.mk σ ⁻¹' Bad) ∂(srhtSignMeasure m)
        ≤ ∫⁻ σ, (G.indicator (fun _ ↦ ENNReal.ofReal (δ / 2)) σ +
            Gᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) σ) ∂(srhtSignMeasure m) := lintegral_mono hpt
      _ = ENNReal.ofReal (δ / 2) * (srhtSignMeasure m) G + 1 * (srhtSignMeasure m) Gᶜ := by
          rw [lintegral_add_left (measurable_const.indicator hG_meas),
            lintegral_indicator_const hG_meas, lintegral_indicator_const hG_meas.compl]
      _ ≤ ENNReal.ofReal (δ / 2) * 1 + 1 * ENNReal.ofReal (δ / 2) := by
          gcongr
          · exact prob_le_one
          · rw [measureReal_def] at hG_compl
            exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
              (ENNReal.ofReal_le_ofReal hG_compl)
      _ = ENNReal.ofReal δ := by
          rw [mul_one, one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hBad_real : (srhtMeasure m ℓ).real Bad ≤ δ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
      (ENNReal.toReal_ofReal hδ0.le)
  have hgood_eq : {p : (Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m)) |
      |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace| ≤
        ε * A.trace} = Badᶜ := by ext p; simp [Bad]
  rw [hgood_eq]
  exact measureReal_ge_one_sub_of_compl_le_srht hBad_meas.compl.nullMeasurableSet
    (by simpa [compl_compl] using hBad_real)

/-- For `δ ≤ 1 / 64`, `0 < ε < 1`, and `1 ≤ d`, the literal paper threshold
`(1 + √(8 * log (2 * d / δ))) ^ 2 * ε⁻¹ ^ 2 * log (2 / δ)` dominates the McDiarmid/Bernstein
threshold `2 * (1 + ε / 3) * (1 + √(2 * log (2 * d / δ))) ^ 2 * ε⁻¹ ^ 2 * log (4 / δ)`. -/
private lemma srht_threshold_small_delta {d δ ε : ℝ} (hd : 1 ≤ d)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 64) (hε1 : ε < 1) :
    2 * (1 + ε / 3) * (1 + √(2 * Real.log (2 * d / δ))) ^ 2 * ε⁻¹ ^ 2 * Real.log (4 / δ) ≤
      (1 + √(8 * Real.log (2 * d / δ))) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / δ) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set L₀ : ℝ := Real.log (2 / δ)
  set L : ℝ := Real.log (2 * d / δ)
  have h128 : (128 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hL0_ge : 7 * Real.log 2 ≤ L₀ := by
    have hpow : Real.log ((2 : ℝ) ^ (7 : ℕ)) ≤ Real.log (2 / δ) :=
      Real.log_le_log (by positivity) (by norm_num; linarith)
    simpa [Real.log_pow, L₀] using hpow
  have hL0_pos : 0 < L₀ := by linarith
  have hL_ge : L₀ ≤ L := by
    refine Real.log_le_log (div_pos two_pos hδ0) ?_
    rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith
  have hL_nn : 0 ≤ L := le_trans hL0_pos.le hL_ge
  have hlog4 : Real.log (4 / δ) = L₀ + Real.log 2 := by
    rw [show (4 : ℝ) / δ = (2 / δ) * 2 by ring, Real.log_mul (div_pos two_pos hδ0).ne' two_ne_zero]
  have hlog4_le : Real.log (4 / δ) ≤ (8 / 7 : ℝ) * L₀ := by linarith
  set u : ℝ := √(2 * L)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
  have hsqrt8 : √(8 * L) = 2 * u := by
    rw [show 8 * L = 2 ^ 2 * (2 * L) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hu_ge : (3.1 : ℝ) ≤ u := by
    have hsq : (3.1 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
    nlinarith
  have hpoly : 64 * (1 + u) ^ 2 ≤ 21 * (1 + 2 * u) ^ 2 := by
    nlinarith [sq_nonneg (u - 3.1)]
  have hcore : 2 * (1 + ε / 3) * (1 + u) ^ 2 * Real.log (4 / δ) ≤ (1 + 2 * u) ^ 2 * L₀ := by
    have h1 : 2 * (1 + ε / 3) ≤ 8 / 3 := by linarith
    have h2 : 2 * (1 + ε / 3) * (1 + u) ^ 2 ≤ (8 / 3) * (1 + u) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h3 : 2 * (1 + ε / 3) * (1 + u) ^ 2 * Real.log (4 / δ) ≤
        (8 / 3) * (1 + u) ^ 2 * ((8 / 7) * L₀) := by
      have hlog4_nn : 0 ≤ Real.log (4 / δ) := by linarith
      exact mul_le_mul h2 hlog4_le hlog4_nn (by positivity)
    nlinarith
  rw [hsqrt8]
  have hεinv : 0 ≤ ε⁻¹ ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hcore hεinv
  linarith

/-- For `1 / 64 < δ < 1` and `1 ≤ d`, the literal SRHT factor satisfies
`2 / δ ≤ (1 + √(8 * log (2 * d / δ))) ^ 2 * log (2 / δ)`. -/
private lemma srht_threshold_moderate_delta {d δ : ℝ} (hd : 1 ≤ d)
    (hδlo : 1 / 64 < δ) (hδ1 : δ < 1) :
    2 / δ ≤ (1 + √(8 * Real.log (2 * d / δ))) ^ 2 * Real.log (2 / δ) := by
  have hδ0 : 0 < δ := by linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set x : ℝ := 2 / δ
  have hx_lo : 2 < x := by rw [lt_div_iff₀ hδ0]; linarith
  have hx_hi : x < 128 := by rw [div_lt_iff₀ hδ0]; linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx_lo.le
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  have hL_ge : Real.log x ≤ Real.log (2 * d / δ) := by
    refine Real.log_le_log (by linarith) ?_
    dsimp only [x]; rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith
  have hsq_ge : 1 + 8 * Real.log x ≤ (1 + √(8 * Real.log (2 * d / δ))) ^ 2 := by
    have hL_nn : 0 ≤ Real.log (2 * d / δ) := le_trans hlogx_nn hL_ge
    have hsqrt_nn : 0 ≤ √(8 * Real.log (2 * d / δ)) := Real.sqrt_nonneg _
    have hsqrt_sq : √(8 * Real.log (2 * d / δ)) ^ 2 = 8 * Real.log (2 * d / δ) :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hlog_pow_le (k : ℕ) (hk : (2 : ℝ) ^ k ≤ x) : (k : ℝ) * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity) hk
    simpa [Real.log_pow] using h
  have hdyadic : x ≤ (1 + 8 * Real.log x) * Real.log x := by
    by_cases h4 : x ≤ 4
    · have hl := hlog_pow_le 1 (by norm_num; linarith); norm_num at hl; nlinarith
    · by_cases h8 : x ≤ 8
      · have hl := hlog_pow_le 2 (by norm_num; linarith); norm_num at hl; nlinarith
      · by_cases h16 : x ≤ 16
        · have hl := hlog_pow_le 3 (by norm_num; linarith); norm_num at hl; nlinarith
        · by_cases h32 : x ≤ 32
          · have hl := hlog_pow_le 4 (by norm_num; linarith); norm_num at hl; nlinarith
          · by_cases h64 : x ≤ 64
            · have hl := hlog_pow_le 5 (by norm_num; linarith); norm_num at hl; nlinarith
            · have hl := hlog_pow_le 6 (by norm_num; linarith); norm_num at hl; nlinarith
  calc x ≤ (1 + 8 * Real.log x) * Real.log x := hdyadic
    _ ≤ (1 + √(8 * Real.log (2 * d / δ))) ^ 2 * Real.log x :=
        mul_le_mul_of_nonneg_right hsq_ge hlogx_nn

/-- Second-moment bound for each SRHT column `k`: over random `±1` diagonal signs `σ`,
`∫ σ, (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2 ∂(srhtSignMeasure m) ≤ 2 * A.trace ^ 2`.
-/
private lemma integral_sq_sub_trace_srhtVec_le (m : ℕ)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ} (hA : A.PosDef) (k : Fin (2 ^ m)) :
    Integrable (fun σ ↦ (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2) (srhtSignMeasure m) ∧
      ∫ σ, (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2 ∂(srhtSignMeasure m) ≤
        2 * A.trace ^ 2 := by
  let B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
    Matrix.of fun r s ↦ A r s * walshHadamard m r k * walshHadamard m s k
  have hB_symm : B.IsSymm := by
    ext r s
    have hAsym : A s r = A r s := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
        congr_fun (congr_fun hA.isHermitian.eq r) s
    simp only [Matrix.transpose_apply, B, Matrix.of_apply, hAsym]; ring
  have hB_tr : B.trace = A.trace := by
    simp only [Matrix.trace, Matrix.diag, B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsq := isHadamard_entry_sq (isHadamard_walshHadamard m) r k
    rw [mul_assoc, ← sq, hsq, mul_one]
  have heq (σ : Fin (2 ^ m) → ℝ) : matrixEnergyNormSq A (srhtVec m σ k) =
      hutchinsonEst B (fun r σ ↦ σ r) σ := by
    rw [matrixEnergyNormSq_def, srhtVec_def, inner_toEuclideanLin_toLp_eq_quadForm_srht,
      hutchinsonEst_def, quadForm_def]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [B, Matrix.of_apply]; ring
  have hind : iIndepFun (fun (r : Fin (2 ^ m)) (σ : Fin (2 ^ m) → ℝ) ↦ σ r)
      (srhtSignMeasure m) := by
    rw [srhtSignMeasure_def]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw (r : Fin (2 ^ m)) : HasLaw (fun σ : Fin (2 ^ m) → ℝ ↦ σ r)
      TauCeti.Probability.rademacherMeasure (srhtSignMeasure m) :=
    ⟨(measurable_pi_apply r).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (2 ^ m) ↦ TauCeti.Probability.rademacherMeasure)
        r).map_eq⟩
  have hmean : ∫ σ, hutchinsonEst B (fun r σ ↦ σ r) σ ∂(srhtSignMeasure m) = A.trace := by
    rw [integral_hutchinsonEst_eq_trace_rademacher B hind hlaw, hB_tr]
  have hmeas_q : Measurable (hutchinsonEst B (fun r (σ : Fin (2 ^ m) → ℝ) ↦ σ r)) := by
    have h1 : hutchinsonEst B (fun r (σ : Fin (2 ^ m) → ℝ) ↦ σ r) =
        fun σ ↦ ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), B r s * σ r * σ s := by
      funext σ; simp [hutchinsonEst_def, quadForm_def]
    rw [h1]; fun_prop
  have hbound : ∀ᵐ σ ∂(srhtSignMeasure m),
      ‖(hutchinsonEst B (fun r σ ↦ σ r) σ - A.trace) ^ 2‖ ≤
        (∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), |B r s| + |A.trace|) ^ 2 := by
    filter_upwards [srhtSignMeasure_ae_pm m] with σ hσ
    have hσabs (r : Fin (2 ^ m)) : |σ r| = 1 := by rcases hσ r with h | h <;> simp [h]
    have hq_abs : |hutchinsonEst B (fun r σ ↦ σ r) σ| ≤
        ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), |B r s| := by
      rw [hutchinsonEst_def, quadForm_def]
      calc |∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), B r s * σ r * σ s|
          ≤ ∑ r : Fin (2 ^ m), |∑ s : Fin (2 ^ m), B r s * σ r * σ s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), |B r s * σ r * σ s| :=
            Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), |B r s| :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
              rw [abs_mul, abs_mul, hσabs r, hσabs s, mul_one, mul_one]
    have hdiff : |hutchinsonEst B (fun r σ ↦ σ r) σ - A.trace| ≤
        ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), |B r s| + |A.trace| := by
      linarith [abs_sub (hutchinsonEst B (fun r σ ↦ σ r) σ) A.trace]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    simpa [sq_abs] using hsq
  have hint : Integrable (fun σ ↦ (hutchinsonEst B (fun r σ ↦ σ r) σ - A.trace) ^ 2)
      (srhtSignMeasure m) :=
    Integrable.of_bound ((hmeas_q.sub_const _).pow_const 2).aestronglyMeasurable _ hbound
  simp_rw [heq]
  refine ⟨hint, ?_⟩
  have hvar_eq : variance (hutchinsonEst B (fun r σ ↦ σ r)) (srhtSignMeasure m) =
      ∫ σ, (hutchinsonEst B (fun r σ ↦ σ r) σ - A.trace) ^ 2 ∂(srhtSignMeasure m) := by
    rw [variance_eq_integral hmeas_q.aemeasurable, hmean]
  rw [← hvar_eq, variance_hutchinsonEst_rademacher hB_symm hind hlaw]
  have hoff_le : ∑ r : Fin (2 ^ m), ∑ s : Fin (2 ^ m), B.offDiagPart r s ^ 2 ≤ frobNormSq A := by
    rw [frobNormSq_def]
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hrs : r = s
    · subst hrs; simp [sq_nonneg]
    · rw [Matrix.offDiagPart_apply_of_ne B hrs]
      simp only [B, Matrix.of_apply, mul_pow, isHadamard_entry_sq (isHadamard_walshHadamard m),
        mul_one, le_refl]
  have hfrob_le : frobNormSq A ≤ A.trace ^ 2 := by
    have h1 := frobNormSq_le_opNorm_mul_trace_of_posSemidef hA.posSemidef
    have h2 := opNorm_le_trace_of_posSemidef hA.posSemidef
    have htr_nn : 0 ≤ A.trace := hA.posSemidef.trace_nonneg
    nlinarith
  linarith

/-- Second-moment (Chebyshev) tail bound for the SRHT trace estimator: for any `0 < ℓ`,
positive definite `A`, and `0 < ε`, the probability that the SRHT estimate deviates from `A.trace`
by more than `ε * A.trace` is at most `2 / (ℓ * ε ^ 2)`. -/
private lemma srht_chebyshev_tail {m ℓ : ℕ} (hℓ : 0 < ℓ)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ} (hA : A.PosDef)
    {ε : ℝ} (hε0 : 0 < ε) :
    (srhtMeasure m ℓ).real
      {p | ε * A.trace <
        |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace|} ≤
      2 / ((ℓ : ℝ) * ε ^ 2) := by
  have hd_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have htr_pos : 0 < A.trace := trace_pos_of_posDef_srht hd_pos hA
  set d : ℝ := ((2 ^ m : ℕ) : ℝ)
  have hd_pos_r : 0 < d := by positivity
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  set Bad : Set ((Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m))) :=
    {p | ε * A.trace <
      |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace|}
  have hBad_meas : MeasurableSet Bad := srht_bad_measurableSet A ε
  set C : ℝ := ((ε * A.trace) ^ 2 * (ℓ : ℝ) * d)⁻¹
  have hC_pos : 0 < C := by positivity
  have hslice_ae : ∀ᵐ σ ∂(srhtSignMeasure m),
      (srhtIdxMeasure m ℓ) (Prod.mk σ ⁻¹' Bad) ≤
        ENNReal.ofReal (C * ∑ k : Fin (2 ^ m),
          (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2) := by
    filter_upwards [srhtSignMeasure_ae_pm m] with σ hσ
    have hσ_sq (r : Fin (2 ^ m)) : σ r ^ 2 = 1 := by rcases hσ r with h | h <;> simp [h]
    let q : Fin (2 ^ m) → ℝ := fun k ↦ matrixEnergyNormSq A (srhtVec m σ k)
    let Y : Fin (2 ^ m) → ℝ := fun k ↦ q k - A.trace
    let Z : (Fin ℓ → Fin (2 ^ m)) → ℝ := fun idx ↦ (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, Y (idx i)
    have hZ_eq (idx : Fin ℓ → Fin (2 ^ m)) :
        Z idx = (ℓ : ℝ)⁻¹ * (∑ i : Fin ℓ, q (idx i)) - A.trace := by
      simp only [Z, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hℓ_pos.ne']
    have hint_nu (g : Fin (2 ^ m) → ℝ) :
        ∫ k, g k ∂(srhtUniformCoord m) = d⁻¹ * ∑ k : Fin (2 ^ m), g k := by
      simp only [srhtUniformCoord, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, smul_eq_mul]
      rw [integral_fintype Integrable.of_finite]; simp [d]
    have hsum_q : ∑ k : Fin (2 ^ m), q k = d * A.trace := by
      have havg := avg_matrixEnergyNormSq_srhtVec m A hσ_sq
      dsimp only [q, d] at havg ⊢; field_simp [hd_pos_r.ne'] at havg ⊢; linarith
    have hY_mean : ∫ k, Y k ∂(srhtUniformCoord m) = 0 := by
      rw [hint_nu]
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; rw [hsum_q]; dsimp only [d]; ring
    have hind : iIndepFun (fun (i : Fin ℓ) (idx : Fin ℓ → Fin (2 ^ m)) ↦ Y (idx i))
        (srhtIdxMeasure m ℓ) :=
      (iIndepFun_pi (μ := fun _ : Fin ℓ ↦ srhtUniformCoord m) fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ Y) (fun _ ↦ measurable_of_finite Y)
    have hmp (i : Fin ℓ) : MeasurePreserving (fun idx : Fin ℓ → Fin (2 ^ m) ↦ idx i)
        (srhtIdxMeasure m ℓ) (srhtUniformCoord m) :=
      measurePreserving_eval (fun _ : Fin ℓ ↦ srhtUniformCoord m) i
    have hY_i_mean (i : Fin ℓ) : ∫ idx, Y (idx i) ∂(srhtIdxMeasure m ℓ) = 0 := by
      have h1 : ∫ idx, Y (idx i) ∂(srhtIdxMeasure m ℓ) =
          ∫ k, Y k ∂((srhtIdxMeasure m ℓ).map (fun idx : Fin ℓ → Fin (2 ^ m) ↦ idx i)) :=
        (integral_map (measurable_pi_apply i).aemeasurable
          (measurable_of_finite Y).aestronglyMeasurable).symm
      rw [h1, (hmp i).map_eq, hY_mean]
    have hY_i_sq (i : Fin ℓ) :
        ∫ idx, Y (idx i) ^ 2 ∂(srhtIdxMeasure m ℓ) = d⁻¹ * ∑ k : Fin (2 ^ m), Y k ^ 2 := by
      let Ysq : Fin (2 ^ m) → ℝ := fun k ↦ Y k ^ 2
      have h1 : ∫ idx, Ysq (idx i) ∂(srhtIdxMeasure m ℓ) =
          ∫ k, Ysq k ∂((srhtIdxMeasure m ℓ).map (fun idx : Fin ℓ → Fin (2 ^ m) ↦ idx i)) :=
        (integral_map (measurable_pi_apply i).aemeasurable
          (measurable_of_finite Ysq).aestronglyMeasurable).symm
      simpa only [Ysq, (hmp i).map_eq, hint_nu] using h1
    have hZ_sq_int : ∫ idx, Z idx ^ 2 ∂(srhtIdxMeasure m ℓ) =
        (ℓ : ℝ)⁻¹ * d⁻¹ * ∑ k : Fin (2 ^ m), Y k ^ 2 := by
      have hexp : (fun idx ↦ Z idx ^ 2) =
          fun idx ↦ (ℓ : ℝ)⁻¹ ^ 2 * ∑ i : Fin ℓ, ∑ j : Fin ℓ, Y (idx i) * Y (idx j) := by
        funext idx; dsimp only [Z]; rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [hexp, integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      have hterm (i : Fin ℓ) :
          ∫ idx, ∑ j : Fin ℓ, Y (idx i) * Y (idx j) ∂(srhtIdxMeasure m ℓ) =
            d⁻¹ * ∑ k : Fin (2 ^ m), Y k ^ 2 := by
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
          Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)]
        · simpa [sq] using hY_i_sq i
        · rw [IndepFun.integral_fun_mul_eq_mul_integral (hind.indepFun (Ne.symm hji))
            (measurable_of_finite _).aestronglyMeasurable
            (measurable_of_finite _).aestronglyMeasurable, hY_i_mean i, zero_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hℓ_pos.ne']
    have hmarkov : (ε * A.trace) ^ 2 * (srhtIdxMeasure m ℓ).real (Prod.mk σ ⁻¹' Bad) ≤
        ∫ idx, Z idx ^ 2 ∂(srhtIdxMeasure m ℓ) := by
      set S : Set (Fin ℓ → Fin (2 ^ m)) := Prod.mk σ ⁻¹' Bad
      have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
      have hpt (idx : Fin ℓ → Fin (2 ^ m)) :
          S.indicator (fun _ ↦ (ε * A.trace) ^ 2) idx ≤ Z idx ^ 2 := by
        by_cases h : idx ∈ S
        · rw [indicator_of_mem h]
          have hgt : ε * A.trace < |Z idx| := by
            rw [hZ_eq idx]; exact h
          have hsq := pow_le_pow_left₀ (by positivity) hgt.le 2
          simpa [sq_abs] using hsq
        · rw [indicator_of_notMem h]; exact sq_nonneg _
      have hint_ind := integral_mono (μ := srhtIdxMeasure m ℓ)
        Integrable.of_finite Integrable.of_finite hpt
      rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm] at hint_ind
      exact hint_ind
    have hreal_le : (srhtIdxMeasure m ℓ).real (Prod.mk σ ⁻¹' Bad) ≤
        C * ∑ k : Fin (2 ^ m), Y k ^ 2 := by
      rw [hZ_sq_int] at hmarkov
      have hden : 0 < (ε * A.trace) ^ 2 := by positivity
      have hdiv := (le_div_iff₀' hden).mpr hmarkov
      have hrhs : (ℓ : ℝ)⁻¹ * d⁻¹ * (∑ k : Fin (2 ^ m), Y k ^ 2) / (ε * A.trace) ^ 2 =
          C * ∑ k : Fin (2 ^ m), Y k ^ 2 := by
        dsimp only [C]; field_simp [hℓ_pos.ne', hd_pos_r.ne', hden.ne']
      linarith
    rw [measureReal_def] at hreal_le
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hreal_le)
  have hprod_le : (srhtMeasure m ℓ) Bad ≤ ENNReal.ofReal (2 / ((ℓ : ℝ) * ε ^ 2)) := by
    rw [srhtMeasure_def, Measure.prod_apply hBad_meas]
    have hsum_int : Integrable (fun σ ↦ C * ∑ k : Fin (2 ^ m),
        (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2) (srhtSignMeasure m) :=
      (integrable_finsetSum Finset.univ fun k _ ↦
        (integral_sq_sub_trace_srhtVec_le m hA k).1).const_mul C
    calc ∫⁻ σ, (srhtIdxMeasure m ℓ) (Prod.mk σ ⁻¹' Bad) ∂(srhtSignMeasure m)
        ≤ ∫⁻ σ, ENNReal.ofReal (C * ∑ k : Fin (2 ^ m),
            (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2) ∂(srhtSignMeasure m) :=
          lintegral_mono_ae hslice_ae
      _ = ENNReal.ofReal (∫ σ, C * ∑ k : Fin (2 ^ m),
            (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2 ∂(srhtSignMeasure m)) :=
          (ofReal_integral_eq_lintegral_ofReal hsum_int (.of_forall fun _ ↦
            mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal (2 / ((ℓ : ℝ) * ε ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
            (integral_sq_sub_trace_srhtVec_le m hA k).1]
          have hsum_le : ∑ k : Fin (2 ^ m),
              ∫ σ, (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2 ∂(srhtSignMeasure m) ≤
              d * (2 * A.trace ^ 2) := by
            calc ∑ k : Fin (2 ^ m),
                  ∫ σ, (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2 ∂(srhtSignMeasure m)
                ≤ ∑ _k : Fin (2 ^ m), (2 * A.trace ^ 2) :=
                  Finset.sum_le_sum fun k _ ↦ (integral_sq_sub_trace_srhtVec_le m hA k).2
              _ = d * (2 * A.trace ^ 2) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
          calc C * ∑ k : Fin (2 ^ m),
                ∫ σ, (matrixEnergyNormSq A (srhtVec m σ k) - A.trace) ^ 2 ∂(srhtSignMeasure m)
              ≤ C * (d * (2 * A.trace ^ 2)) := mul_le_mul_of_nonneg_left hsum_le hC_pos.le
            _ = 2 / ((ℓ : ℝ) * ε ^ 2) := by
                dsimp only [C]; field_simp [hε0.ne', htr_pos.ne', hℓ_pos.ne', hd_pos_r.ne']
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### 4. Literal Appendix Lemma `lem:trace` (Item 3) and Section 6 Theorem `thm:trace` (SRHT) -/

/-- **Appendix Lemma `lem:trace`, Item 3 (SRHT)** (Corollary 2 of Cortinovis & Kressner 2021,
`appendix.tex:651-660`, `Sec6_Trace_Estimation.tex:30`): for `d = 2 ^ m`, positive definite
`A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ`, `0 < δ < 1`, `0 < ε < 1`, and `0 < ℓ`, whenever
`ℓ ≥ (1 + √(8 * log (2 * 2^m / δ))) ^ 2 * ε⁻¹ ^ 2 * log (2 / δ)`, with
`srhtMeasure m ℓ`-probability at least `1 - δ`,
`|(ℓ : ℝ)⁻¹ * ∑ i, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace| ≤ ε * A.trace`. -/
theorem lem_trace_srht {m ℓ : ℕ} (hℓ : 0 < ℓ)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ} (hA : A.PosDef)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hℓ_ge : (1 + √(8 * Real.log (2 * ((2 ^ m : ℕ) : ℝ) / δ))) ^ 2 *
      ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (srhtMeasure m ℓ).real
      {p | |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace| ≤
        ε * A.trace} := by
  have hd1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  by_cases hδ : δ ≤ 1 / 64
  · exact lem_trace_srht_bernstein hℓ hA hδ0 hδ1.le hε0
      ((srht_threshold_small_delta hd1 hδ0 hδ hε1).trans hℓ_ge)
  · push Not at hδ
    have hcheb := srht_chebyshev_tail (m := m) hℓ hA hε0
    have hthresh := srht_threshold_moderate_delta hd1 hδ hδ1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have h2_le : 2 / ((ℓ : ℝ) * ε ^ 2) ≤ δ := by
      have hmul : 2 / δ * ε⁻¹ ^ 2 ≤ (ℓ : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hthresh (sq_nonneg ε⁻¹)
        linarith
      have h2 : 2 ≤ δ * ((ℓ : ℝ) * ε ^ 2) := by
        have h3 := mul_le_mul_of_nonneg_left hmul (mul_nonneg hδ0.le (sq_nonneg ε))
        have hLHS : δ * ε ^ 2 * (2 / δ * ε⁻¹ ^ 2) = 2 := by field_simp [hδ0.ne', hε0.ne']
        linarith
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    set Bad : Set ((Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m))) :=
      {p | ε * A.trace <
        |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace|}
    have hBad_meas : MeasurableSet Bad := srht_bad_measurableSet A ε
    have hgood_eq : {p : (Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m)) |
        |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace| ≤
          ε * A.trace} = Badᶜ := by ext p; simp [Bad]
    rw [hgood_eq]
    exact measureReal_ge_one_sub_of_compl_le_srht hBad_meas.compl.nullMeasurableSet
      (by simpa [compl_compl] using hcheb.trans h2_le)

/-- **Section 6 Theorem `thm:trace`, SRHT Case** (`Sec6_Trace_Estimation.tex:21-45`,
`appendix.tex:465-504`): for `d = 2 ^ m`, `0 < ℓ`, `0 < δ < 1`, `0 < ε < 1`, `0 < α`,
`IsBoundedNoise f φ σ`, `HasHessianLipschitz φ Lhat`, and positive definite Hessian `∇²φ(x)`,
whenever `ℓ ≥ (1 + √(8 * log (2 * 2^m / δ))) ^ 2 * ε⁻¹ ^ 2 * log (2 / δ)`, with
`srhtMeasure m ℓ`-probability at least `1 - δ`,
`|zoTraceEst f (srhtSketchMat m ℓ p.1 p.2) α x - tr(∇²φ(x))| ≤ ε * tr(∇²φ(x)) +
Lhat * (2 ^ m) ^ (3 / 2) * ℓ ^ (-1 / 2) / 3 * α + 4 * ℓ * σ / α ^ 2`. -/
theorem thm_trace_srht {m ℓ : ℕ} (hℓ : 0 < ℓ)
    {f φ : EuclideanSpace ℝ (Fin (2 ^ m)) → ℝ} {σ Lhat α δ ε : ℝ}
    (hnoise : IsBoundedNoise f φ σ) (hLhat : HasHessianLipschitz φ Lhat)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : EuclideanSpace ℝ (Fin (2 ^ m))) (hH : (Optimization.hessianMatrix φ x).PosDef)
    (hℓ_ge : (1 + √(8 * Real.log (2 * ((2 ^ m : ℕ) : ℝ) / δ))) ^ 2 *
      ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (ℓ : ℝ)) :
    1 - δ ≤ (srhtMeasure m ℓ).real
      {p | |zoTraceEst f (srhtSketchMat m ℓ p.1 p.2) α x -
            (Optimization.hessianMatrix φ x).trace| ≤
        ε * (Optimization.hessianMatrix φ x).trace +
          (Lhat * (((2 ^ m : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))) / 3 * α +
          4 * (ℓ : ℝ) * σ / α ^ 2} := by
  set A := Optimization.hessianMatrix φ x
  have h1 := lem_trace_srht hℓ hH hδ0 hδ1 hε0 hε1 hℓ_ge
  have hae_prod : ∀ᵐ p ∂(srhtMeasure m ℓ), ∀ r : Fin (2 ^ m), p.1 r = 1 ∨ p.1 r = -1 := by
    rw [srhtMeasure_def]; exact Measure.quasiMeasurePreserving_fst.ae (srhtSignMeasure_ae_pm m)
  set E₁ : Set ((Fin (2 ^ m) → ℝ) × (Fin ℓ → Fin (2 ^ m))) :=
    {p | |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) - A.trace| ≤
      ε * A.trace}
  rw [← measureReal_inter_eq_of_ae_srht (s := E₁) hae_prod] at h1
  refine h1.trans (measureReal_mono fun p ⟨hp1, hp2⟩ ↦ ?_)
  have hdet := zoTraceEst_deterministic_bound hnoise hLhat hα (srhtSketchMat m ℓ p.1 p.2) x
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hsq_ℓ : ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (ℓ : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hℓ_pos.le]; norm_num
    exact Real.rpow_neg_one (ℓ : ℝ)
  have hcol (i : Fin ℓ) : colVec (srhtSketchMat m ℓ p.1 p.2) i =
      ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) • srhtVec m p.1 (p.2 i) := by
    ext r; simp [colVec_apply, srhtSketchMat_apply, srhtVec_apply, mul_assoc]
  have hsum_eq : ∑ i : Fin ℓ, matrixEnergyNormSq A (colVec (srhtSketchMat m ℓ p.1 p.2) i) =
      (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, matrixEnergyNormSq A (srhtVec m p.1 (p.2 i)) := by
    simp_rw [hcol, matrixEnergyNormSq_smul, hsq_ℓ, ← Finset.mul_sum]
  have hentry (r : Fin (2 ^ m)) (i : Fin ℓ) : srhtSketchMat m ℓ p.1 p.2 r i ^ 2 = (ℓ : ℝ)⁻¹ := by
    simp only [srhtSketchMat_apply, mul_pow]
    have hσsq : p.1 r ^ 2 = 1 := by rcases hp2 r with h | h <;> simp [h]
    rw [hsq_ℓ, hσsq, isHadamard_entry_sq (isHadamard_walshHadamard m) r (p.2 i), mul_one, mul_one]
  have hcube := sum_colVec_norm_cube_eq_of_entry_sq hℓ (srhtSketchMat m ℓ p.1 p.2) hentry
  simp only [E₁, mem_ofPred_eq] at hp1 ⊢; rw [hsum_eq, hcube] at hdet; linarith

end

end Papers.arxiv_2510_10945
