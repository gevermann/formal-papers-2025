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

public import Papers.arxiv_2510_10945.MatrixAndConvexLemmas
public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import PaperLib.Probability.Concentration.SubGamma
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Zeroth-Order Hessian Trace Estimation (Gaussian, Rademacher, and Sub-Gaussian)

Formalizes Section 6 (`Sec6_Trace_Estimation.tex`) and Appendix Lemmas `lem:trace` (Gaussian and
Rademacher items) and `lem:trace1` (`appendix.tex:465-515, 651-671`) of Haishan Ye, Xiangyu Chang,
and Xi Chen, *A Unified Zeroth-Order Optimization Framework via Oblivious Randomized Sketching*
(`arXiv:2510.10945`), under standard Lean axioms. The SRHT case of `lem:trace` and `thm:trace` is
formalized in `Papers.arxiv_2510_10945.SrhtTraceEstimation`.

## Main declarations

* **Appendix Lemma `lem:trace` (Gaussian & Rademacher)** (Corollary 2 of Cortinovis & Kressner
  2021):
  * `Papers.arxiv_2510_10945.lem_trace_gaussian`
  * `Papers.arxiv_2510_10945.opNorm_offDiagPart_le_of_posSemidef`
  * `Papers.arxiv_2510_10945.lem_trace_rademacher`
* **Appendix Lemma `lem:trace1`** (Lemma 2 of Meyer et al. 2021):
  * `Papers.arxiv_2510_10945.lem_trace1_subgaussian`
* **Section 6 Theorem `thm:trace` (Gaussian & Rademacher)**:
  * `Papers.arxiv_2510_10945.zoTraceEst_deterministic_bound`
  * `Papers.arxiv_2510_10945.sum_colVec_norm_cube_eq_of_entry_sq`
  * `Papers.arxiv_2510_10945.gaussian_sum_colVec_norm_cube_high_prob`
  * `Papers.arxiv_2510_10945.thm_trace_gaussian`,
    `Papers.arxiv_2510_10945.thm_trace_gaussian_two_delta`,
    `Papers.arxiv_2510_10945.thm_trace_rademacher`
-/

public section

namespace Papers.arxiv_2510_10945

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Private Probability, Sub-Gamma Averaging, and Matrix Helpers -/

private lemma aemeasurable_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iIndepFun_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : Type*} [Finite m] [Finite n] {X : m → n → Ω → ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ X p.1 p.2) P)
    (hmeas : ∀ q i, AEMeasurable (X q i) P) :
    iIndepFun (fun q ω i ↦ X q i ω) P := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun q ↦ AEMeasurable.of_eval fun i ↦ hmeas q i)]
  let e : (m × n → ℝ) ≃ᵐ (m → n → ℝ) :=
    ⟨Equiv.curry m n ℝ, measurable_pi_iff.mpr fun q ↦ measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (q, i),
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)⟩
  have he_map : (Measure.pi fun q : m ↦ Measure.pi fun i : n ↦ P.map (X q i)).map e.symm =
      Measure.pi fun p : m × n ↦ P.map (X p.1 p.2) := by
    have (q : m) (i : n) : IsProbabilityMeasure (P.map (X q i)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable (hmeas q i) .univ, preimage_univ, measure_univ]⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (.univ_pi hs), show e.symm ⁻¹' (univ.pi s) =
      univ.pi fun q : m ↦ univ.pi fun i : n ↦ s (q, i) by
        ext f; simp [e, Equiv.curry, mem_pi], Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : m × n ↦ P.map (X p.1 p.2) (s p)).symm
  rw [show P.map (fun ω q i ↦ X q i ω) = (P.map (fun (ω : Ω) (p : m × n) ↦ X p.1 p.2 ω)).map e by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (AEMeasurable.of_eval fun p ↦ hmeas p.1 p.2)]; rfl,
    show P.map (fun (ω : Ω) (p : m × n) ↦ X p.1 p.2 ω) = Measure.pi fun p ↦ P.map (X p.1 p.2) from
      hindep.map_fun_eq_pi_map fun p ↦ hmeas p.1 p.2, ← he_map,
    Measure.map_map e.measurable e.symm.measurable]
  simp only [MeasurableEquiv.self_comp_symm, Measure.map_id]; congr 1; funext q
  exact ((hindep.precomp (g := fun i ↦ (q, i))
    (fun _ _ h ↦ (Prod.mk.inj h).2)).map_fun_eq_pi_map fun i ↦ hmeas q i).symm

private lemma measureReal_abs_hutchinsonSampleEst_of_single {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d ℓ : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hℓ : 0 < ℓ)
    {X : Fin ℓ → Fin d → Ω → ℝ} {v c : ℝ≥0}
    (hindep : iIndepFun (fun p : Fin ℓ × Fin d ↦ X p.1 p.2) P)
    (hmeas : ∀ q i, AEMeasurable (X q i) P)
    (hsingle : ∀ q, HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (X q) ω - A.trace) v c P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |hutchinsonSampleEst A ℓ X ω - A.trace|} ≤
      2 * Real.exp (-((ℓ : ℝ) * t ^ 2) / (2 * ((v : ℝ) + (c : ℝ) * t))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hind_est : iIndepFun (fun q ω ↦ hutchinsonEst A (X q) ω - A.trace) P := by
    simp_rw [hutchinsonEst_def, quadForm_def]
    exact (iIndepFun_blocks hindep hmeas).comp
      (fun _ x ↦ (∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j) - A.trace) (fun _ ↦ by fun_prop)
  have hscaled := (HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_est (v := fun _ ↦ v)
    (c := fun _ ↦ c) (s := Finset.univ) (fun q _ ↦ hsingle q)).const_mul ((ℓ : ℝ)⁻¹)
  have hℓr : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hinv : ‖(ℓ : ℝ)⁻¹‖ = (ℓ : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hℓ))]
  rw [show (fun ω ↦ (ℓ : ℝ)⁻¹ * ∑ q : Fin ℓ, (hutchinsonEst A (X q) ω - A.trace)) =
      fun ω ↦ hutchinsonSampleEst A ℓ X ω - A.trace from
    funext fun ω ↦ (hutchinsonSampleEst_sub_trace A hℓ X ω).symm] at hscaled
  exact ((hscaled.mono (v' := v / (ℓ : ℝ≥0)) (c' := c / (ℓ : ℝ≥0))
    (by change ((‖(ℓ : ℝ)⁻¹‖₊ ^ 2 * ∑ _q : Fin ℓ, v : ℝ≥0) : ℝ) ≤ ((v / (ℓ : ℝ≥0) : ℝ≥0) : ℝ)
        push_cast; rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact le_of_eq (by field_simp [hℓr]))
    (by change ((‖(ℓ : ℝ)⁻¹‖₊ * Finset.univ.sup (fun _ : Fin ℓ ↦ c) : ℝ≥0) : ℝ) ≤
          ((c / (ℓ : ℝ≥0) : ℝ≥0) : ℝ)
        rw [Finset.sup_const ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩]; push_cast; rw [hinv]
        exact le_of_eq (by field_simp [hℓr]))).measureReal_abs_ge_le ht).trans_eq
    (by congr 2; push_cast; field_simp [hℓr])

private lemma hasLaw_toLp_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {Z : Fin d → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun j ↦ Z j ω)) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
  have hmeas_pi : AEMeasurable (fun ω j ↦ Z j ω) P :=
    AEMeasurable.of_eval fun j ↦ (hZ j).aemeasurable
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  refine ⟨hmeas_toLp.comp_aemeasurable hmeas_pi, ?_⟩
  have hmap_pi : P.map (fun ω j ↦ Z j ω) = Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
    rw [hindep.map_fun_eq_pi_map fun j ↦ (hZ j).aemeasurable]
    congr 1; funext j; exact (hZ j).map_eq
  rw [show (fun ω ↦ WithLp.toLp 2 (fun j ↦ Z j ω)) = (WithLp.toLp 2) ∘ (fun ω j ↦ Z j ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hmeas_toLp.aemeasurable hmeas_pi, hmap_pi]
  exact ProbabilityTheory.map_pi_eq_stdGaussian

private lemma inner_toEuclideanLin_toLp_eq_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫ =
      ∑ i : Fin d, ∑ j : Fin d, A i j * x i * x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma measureReal_add_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) :
    P.real s + P.real sᶜ = 1 := by
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top P s)
    (measure_ne_top P sᶜ), measure_add_measure_compl₀ hs, measure_univ, ENNReal.toReal_one]

private lemma measureReal_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) {δ : ℝ}
    (hcompl : P.real sᶜ ≤ δ) : 1 - δ ≤ P.real s := by linarith [measureReal_add_compl hs]

private lemma measureReal_compl_le_of_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) {δ : ℝ}
    (hge : 1 - δ ≤ P.real s) : P.real sᶜ ≤ δ := by linarith [measureReal_add_compl hs]

private lemma measureReal_inter_eq_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    P.real (s ∩ {ω | p ω}) = P.real s := by
  rw [measureReal_def, measureReal_def]; congr 1
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc P s ≤ P (s ∩ {ω | p ω} ∪ {ω | ¬ p ω}) :=
        measure_mono fun ω hω ↦ (em (p ω)).imp (fun h ↦ ⟨hω, h⟩) id
    _ ≤ P (s ∩ {ω | p ω}) + P {ω | ¬ p ω} := measure_union_le _ _
    _ = P (s ∩ {ω | p ω}) := by rw [ae_iff.mp hp, add_zero]

private lemma aemeasurable_hutchinsonSampleEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d ℓ : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {X : Fin ℓ → Fin d → Ω → ℝ}
    (hmeas : ∀ q j, AEMeasurable (X q j) P) :
    AEMeasurable (hutchinsonSampleEst A ℓ X) P := by
  have heq : hutchinsonSampleEst A ℓ X =
      fun ω ↦ (ℓ : ℝ)⁻¹ * ∑ q : Fin ℓ, ∑ i : Fin d, ∑ j : Fin d, A i j * X q i ω * X q j ω := by
    funext ω; simp [hutchinsonSampleEst_def, hutchinsonEst_def, quadForm_def]
  rw [heq]
  exact (aemeasurable_finset_sum Finset.univ fun q _ ↦
    aemeasurable_finset_sum Finset.univ fun i _ ↦
      aemeasurable_finset_sum Finset.univ fun j _ ↦
        ((hmeas q i).const_mul (A i j)).mul (hmeas q j)).const_mul _

private lemma two_mul_exp_neg_le_delta_of_ge {D t δ : ℝ} (hδ : 0 < δ)
    (hge : Real.log (2 / δ) ≤ t / D) : 2 * Real.exp (-t / D) ≤ δ := by
  have h1 : Real.exp (-t / D) ≤ δ / 2 := by
    rw [neg_div, Real.exp_neg, ← inv_div (2 : ℝ) δ]
    exact inv_anti₀ (div_pos two_pos hδ)
      ((Real.exp_log (div_pos two_pos hδ)).symm.trans_le (Real.exp_le_exp.mpr hge))
  linarith

private lemma hutchinson_ge_one_sub_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d ℓ : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {X : Fin ℓ → Fin d → Ω → ℝ} (hmeas : ∀ q j, AEMeasurable (X q j) P)
    {t δ : ℝ} (htail : P.real {ω | t ≤ |hutchinsonSampleEst A ℓ X ω - A.trace|} ≤ δ) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A ℓ X ω - A.trace| ≤ t} := by
  have hae : AEMeasurable (fun ω ↦ |hutchinsonSampleEst A ℓ X ω - A.trace|) P :=
    continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_hutchinsonSampleEst A hmeas).sub_const _)
  refine measureReal_ge_one_sub_of_compl_le (measurableSet_Iic.preimage hae.nullMeasurable) ?_
  have hsub : {ω | |hutchinsonSampleEst A ℓ X ω - A.trace| ≤ t}ᶜ ⊆
      {ω | t ≤ |hutchinsonSampleEst A ℓ X ω - A.trace|} := by
    intro ω hω; simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢; exact hω.le
  exact (measureReal_mono hsub).trans htail

private lemma trace_pos_of_posDef {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : 0 < A.trace := by
  rw [hA.isHermitian.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩

private lemma opNorm_pos_of_posDef {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) : 0 < ‖A‖ := by
  rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  have h0 : 0 < hA.isHermitian.eigenvalues ⟨0, hd⟩ := hA.eigenvalues_pos ⟨0, hd⟩
  have hle := norm_le_pi_norm hA.isHermitian.eigenvalues ⟨0, hd⟩
  rw [Real.norm_of_nonneg h0.le] at hle; linarith

private lemma opNorm_sq_le_frobNormSq_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : ‖A‖ ^ 2 ≤ frobNormSq A := by
  have hsym : Aᵀ = A := hA.isHermitian
  rw [frobNormSq_eq_trace_transpose_mul, hsym,
    hA.isHermitian.trace_mul_self_eq_sum_eigenvalues_sq,
    hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  have hpi : ‖hA.isHermitian.eigenvalues‖ ≤ √(∑ i : Fin d, hA.isHermitian.eigenvalues i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro i
    rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i), ← Real.sqrt_sq (hA.eigenvalues_nonneg i)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hsq := mul_le_mul hpi hpi (norm_nonneg _) (Real.sqrt_nonneg _)
  rwa [← sq, ← sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

private lemma inner_single_toEuclideanLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ), A.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫ =
      A i i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toLpLin_apply, dotProduct, Pi.single_apply]

/-- For any positive semidefinite real matrix `A`, the spectral norm of its off-diagonal part
satisfies `‖A.offDiagPart‖ ≤ ‖A‖`. -/
theorem opNorm_offDiagPart_le_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : ‖A.offDiagPart‖ ≤ ‖A‖ := by
  have hsym : A.offDiagPart.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.offDiagPart_apply_of_ne A hij, Matrix.offDiagPart_apply_of_ne A (Ne.symm hij)]
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.isHermitian.eq i) j
  have hunit (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) : ⟪u, A.toEuclideanLin u⟫ ≤ ‖A‖ := by
    calc ⟪u, A.toEuclideanLin u⟫ ≤ |⟪u, A.toEuclideanLin u⟫| := le_abs_self _
      _ ≤ ‖u‖ * ‖A.toEuclideanLin u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A u) (norm_nonneg u)
      _ = ‖A‖ := by rw [hu]; ring
  have hdiag_le (i : Fin d) : 0 ≤ A i i ∧ A i i ≤ ‖A‖ := by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have hinner : ⟪e, A.toEuclideanLin e⟫ = A i i := inner_single_toEuclideanLin A i
    exact ⟨by rw [← hinner, ← matrixEnergyNormSq_def]; exact matrixEnergyNormSq_nonneg hA e,
      hinner ▸ hunit e (by simp [e])⟩
  have hquad_bound (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
      |⟪v, A.offDiagPart.toEuclideanLin v⟫| ≤ ‖A‖ := by
    have hA_lo : 0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
      rw [← matrixEnergyNormSq_def]; exact matrixEnergyNormSq_nonneg hA v
    have hA_hi : ⟪v, A.toEuclideanLin v⟫ ≤ ‖A‖ := hunit v hv
    have hD_lo : 0 ≤ ∑ i : Fin d, A i i * v.ofLp i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hdiag_le i).1 (sq_nonneg _)
    have hD_hi : ∑ i : Fin d, A i i * v.ofLp i ^ 2 ≤ ‖A‖ := by
      have hv_sq : ∑ i : Fin d, v.ofLp i ^ 2 = 1 := by
        have h1 := EuclideanSpace.norm_sq_eq v; rw [hv, one_pow] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1.symm
      calc ∑ i : Fin d, A i i * v.ofLp i ^ 2
          ≤ ∑ i : Fin d, ‖A‖ * v.ofLp i ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdiag_le i).2 (sq_nonneg _)
        _ = ‖A‖ * ∑ i : Fin d, v.ofLp i ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = ‖A‖ := by rw [hv_sq, mul_one]
    have hdiff : ⟪v, A.offDiagPart.toEuclideanLin v⟫ =
        ⟪v, A.toEuclideanLin v⟫ - ∑ i : Fin d, A i i * v.ofLp i ^ 2 := by
      rw [inner_toEuclideanLin_toLp_eq_quadForm A.offDiagPart v.ofLp,
        inner_toEuclideanLin_toLp_eq_quadForm A v.ofLp]
      have hsplit : ∑ i : Fin d, ∑ j : Fin d, A i j * v.ofLp i * v.ofLp j =
          (∑ i : Fin d, A i i * v.ofLp i ^ 2) +
            ∑ i : Fin d, ∑ j : Fin d, A.offDiagPart i j * v.ofLp i * v.ofLp j := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [Matrix.offDiagPart_apply_diag, zero_mul, zero_add, sq, mul_assoc]; congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Matrix.offDiagPart_apply_of_ne A (Ne.symm (Finset.ne_of_mem_erase hj))]
      linarith
    rw [hdiff, abs_le]; constructor <;> linarith
  rw [hsym.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg (norm_nonneg A)]
  intro i; rw [Real.norm_eq_abs]
  let v : EuclideanSpace ℝ (Fin d) := hsym.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hsym.eigenvectorBasis.orthonormal.1 i
  have hinner : ⟪v, A.offDiagPart.toEuclideanLin v⟫ = hsym.eigenvalues i := by
    have hv_eig : A.offDiagPart.toEuclideanLin v = (hsym.eigenvalues i) • v := by simp [v]
    rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  rw [← hinner]; exact hquad_bound v hv_norm

/-! ### 2. Appendix Lemma `lem:trace` — Gaussian and Rademacher Cases -/

/-- **Appendix Lemma `lem:trace`, Item 1 (Gaussian)** (Corollary 2 of Cortinovis & Kressner 2021,
`appendix.tex:651-658`): for positive definite `A : Matrix (Fin d) (Fin d) ℝ` (`0 < d`),
`0 < δ`, `0 < ε < 1`, `0 < ℓ`, and i.i.d. standard Gaussian entries `Z : Fin ℓ → Fin d → Ω → ℝ`,
if `ℓ ≥ 8 * ε⁻¹ ^ 2 * (‖A‖ / A.trace) * log (2 / δ)`, then with probability at least `1 - δ`,
`|hutchinsonSampleEst A ℓ Z ω - A.trace| ≤ ε * A.trace`. -/
theorem lem_trace_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d ℓ : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    {Z : Fin ℓ → Fin d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin ℓ × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q j, HasLaw (Z q j) (gaussianReal 0 1) P)
    (hℓ_ge : 8 * ε⁻¹ ^ 2 * (‖A‖ / A.trace) * Real.log (2 / δ) ≤ (ℓ : ℝ)) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A ℓ Z ω - A.trace| ≤ ε * A.trace} := by
  have htr_pos : 0 < A.trace := trace_pos_of_posDef hd hA
  have hop_pos : 0 < ‖A‖ := opNorm_pos_of_posDef hd hA
  have hsingle (q : Fin ℓ) :
      HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (Z q) ω - A.trace)
        (2 * Real.toNNReal (A * A).trace) (2 * ‖A‖₊) P := by
    have hind_q : iIndepFun (Z q) P :=
      hindep.precomp (g := fun j ↦ (q, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)
    have hlaw_q := hasLaw_toLp_stdGaussian hind_q (hZ q)
    have hsg := hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hA.isHermitian
    rw [← hlaw_q.map_eq] at hsg
    exact (hsg.of_map hlaw_q.aemeasurable).congr (.of_forall fun ω ↦ by
      simp only [Function.comp_apply, hutchinsonEst_def, quadForm_def,
        inner_toEuclideanLin_toLp_eq_quadForm])
  have htail := measureReal_abs_hutchinsonSampleEst_of_single A hℓ hindep
    (fun q j ↦ (hZ q j).aemeasurable) hsingle (t := ε * A.trace) (by positivity)
  have htr_sq_nn : 0 ≤ (A * A).trace := hA.isHermitian.trace_mul_self_nonneg
  have htr_sq_le : (A * A).trace ≤ ‖A‖ * A.trace := by
    have hsym : Aᵀ = A := hA.isHermitian
    have h1 : (A * A).trace = frobNormSq A := by rw [frobNormSq_eq_trace_transpose_mul, hsym]
    rw [h1]
    exact frobNormSq_le_opNorm_mul_trace_of_posSemidef hA.posSemidef
  have hD_pos : 0 < 2 * (((2 * Real.toNNReal (A * A).trace : ℝ≥0) : ℝ) +
      ((2 * ‖A‖₊ : ℝ≥0) : ℝ) * (ε * A.trace)) := by
    push_cast; rw [Real.coe_toNNReal _ htr_sq_nn]; positivity
  have hD_le : 2 * (((2 * Real.toNNReal (A * A).trace : ℝ≥0) : ℝ) +
      ((2 * ‖A‖₊ : ℝ≥0) : ℝ) * (ε * A.trace)) ≤ 8 * ‖A‖ * A.trace := by
    push_cast; rw [Real.coe_toNNReal _ htr_sq_nn]; nlinarith [mul_pos hop_pos htr_pos]
  refine hutchinson_ge_one_sub_of_tail (fun q j ↦ (hZ q j).aemeasurable)
    (htail.trans (two_mul_exp_neg_le_delta_of_ge hδ0 ?_))
  have hstep1 : Real.log (2 / δ) ≤ (ℓ : ℝ) * (ε * A.trace) ^ 2 / (8 * ‖A‖ * A.trace) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hℓ_ge (show (0 : ℝ) ≤ (ε * A.trace) ^ 2 by positivity)
    have hLHS : 8 * ε⁻¹ ^ 2 * (‖A‖ / A.trace) * Real.log (2 / δ) * (ε * A.trace) ^ 2 =
        Real.log (2 / δ) * (8 * ‖A‖ * A.trace) := by
      field_simp [hε0.ne', htr_pos.ne']
    linarith
  exact hstep1.trans (div_le_div_of_nonneg_left (by positivity) hD_pos hD_le)

/-- **Appendix Lemma `lem:trace`, Item 2 (Rademacher)** (Corollary 2 of Cortinovis & Kressner 2021,
`appendix.tex:651-659`): for positive definite `A : Matrix (Fin d) (Fin d) ℝ` (`0 < d`),
`0 < δ`, `0 < ε`, `0 < ℓ`, and i.i.d. Rademacher entries `R : Fin ℓ → Fin d → Ω → ℝ`,
if `ℓ ≥ 8 * ε⁻¹ ^ 2 * (1 + ε) * (‖A‖ / A.trace) * log (2 / δ)`, then with probability at least
`1 - δ`, `|hutchinsonSampleEst A ℓ R ω - A.trace| ≤ ε * A.trace`. -/
theorem lem_trace_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d ℓ : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    {R : Fin ℓ → Fin d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin ℓ × Fin d ↦ R p.1 p.2) P)
    (hR : ∀ q j, HasLaw (R q j) TauCeti.Probability.rademacherMeasure P)
    (hℓ_ge : 8 * ε⁻¹ ^ 2 * (1 + ε) * (‖A‖ / A.trace) * Real.log (2 / δ) ≤ (ℓ : ℝ)) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A ℓ R ω - A.trace| ≤ ε * A.trace} := by
  have htr_pos : 0 < A.trace := trace_pos_of_posDef hd hA
  have hop_pos : 0 < ‖A‖ := opNorm_pos_of_posDef hd hA
  have hoff_sq_le : ∑ i : Fin d, ∑ j : Fin d, A.offDiagPart i j ^ 2 ≤ ‖A‖ * A.trace := by
    calc ∑ i : Fin d, ∑ j : Fin d, A.offDiagPart i j ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := Matrix.sum_sq_offDiagPart_le A
      _ = frobNormSq A := (frobNormSq_def A).symm
      _ ≤ ‖A‖ * A.trace := frobNormSq_le_opNorm_mul_trace_of_posSemidef hA.posSemidef
  have hoff_op_le : ‖A.offDiagPart‖ ≤ ‖A‖ := opNorm_offDiagPart_le_of_posSemidef hA.posSemidef
  have hsingle (q : Fin ℓ) :
      HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (R q) ω - A.trace)
        (2 * Real.toNNReal (‖A‖ * A.trace)) (2 * ‖A‖₊) P := by
    have hind_q : iIndepFun (R q) P :=
      hindep.precomp (g := fun j ↦ (q, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)
    have hraw : HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (R q) ω - A.trace)
        (2 * Real.toNNReal (∑ i : Fin d, ∑ j : Fin d, A.offDiagPart i j ^ 2))
        (2 * ‖A.offDiagPart‖₊) P := by
      simpa [hutchinsonEst_def] using
        hasTwoSidedSubGammaMGF_quadForm_sub_trace_rademacher_sharp hind_q (hR q) A
    refine hraw.mono ?_ ?_
    · exact mul_le_mul_of_nonneg_left (Real.toNNReal_le_toNNReal hoff_sq_le) (by positivity)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hoff_op_le) (by positivity)
  have htail := measureReal_abs_hutchinsonSampleEst_of_single A hℓ hindep
    (fun q j ↦ (hR q j).aemeasurable) hsingle (t := ε * A.trace) (by positivity)
  have hD_pos : 0 < 2 * (((2 * Real.toNNReal (‖A‖ * A.trace) : ℝ≥0) : ℝ) +
      ((2 * ‖A‖₊ : ℝ≥0) : ℝ) * (ε * A.trace)) := by
    push_cast; rw [Real.coe_toNNReal _ (by positivity)]; positivity
  have hD_le : 2 * (((2 * Real.toNNReal (‖A‖ * A.trace) : ℝ≥0) : ℝ) +
      ((2 * ‖A‖₊ : ℝ≥0) : ℝ) * (ε * A.trace)) ≤ 8 * (1 + ε) * ‖A‖ * A.trace := by
    push_cast; rw [Real.coe_toNNReal _ (by positivity)]; nlinarith [mul_pos hop_pos htr_pos]
  refine hutchinson_ge_one_sub_of_tail (fun q j ↦ (hR q j).aemeasurable)
    (htail.trans (two_mul_exp_neg_le_delta_of_ge hδ0 ?_))
  have hstep1 : Real.log (2 / δ) ≤
      (ℓ : ℝ) * (ε * A.trace) ^ 2 / (8 * (1 + ε) * ‖A‖ * A.trace) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hℓ_ge (show (0 : ℝ) ≤ (ε * A.trace) ^ 2 by positivity)
    have hLHS : 8 * ε⁻¹ ^ 2 * (1 + ε) * (‖A‖ / A.trace) * Real.log (2 / δ) * (ε * A.trace) ^ 2 =
        Real.log (2 / δ) * (8 * (1 + ε) * ‖A‖ * A.trace) := by
      field_simp [hε0.ne', htr_pos.ne']
    linarith
  exact hstep1.trans (div_le_div_of_nonneg_left (by positivity) hD_pos hD_le)

/-! ### 3. Appendix Lemma `lem:trace1` — General Sub-Gaussian Trace Estimation -/

/-- **Appendix Lemma `lem:trace1`** (Lemma 2 of Meyer et al. 2021, `appendix.tex:665-671`):
for positive definite `A : Matrix (Fin d) (Fin d) ℝ` (`0 < d`), `0 < δ ≤ 1`, `0 < ℓ`, and i.i.d.
mean-zero unit-variance `K`-sub-Gaussian entries `X : Fin ℓ → Fin d → Ω → ℝ` (`0 < K`), whenever
`Real.log (2 / δ) ≤ (ℓ : ℝ)`, with probability at least `1 - δ`,
`|hutchinsonSampleEst A ℓ X ω - A.trace| ≤ 64 * K * √(log (2 / δ) / ℓ) * √(frobNormSq A)`. -/
theorem lem_trace1_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d ℓ : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {K : ℝ≥0} (hK : 0 < (K : ℝ))
    {X : Fin ℓ → Fin d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin ℓ × Fin d ↦ X p.1 p.2) P)
    (hX_sg : ∀ q j, HasSubgaussianMGF (X q j) K P)
    (hX_var : ∀ q j, ∫ ω, X q j ω ^ 2 ∂P = 1)
    (hℓ_ge : Real.log (2 / δ) ≤ (ℓ : ℝ)) :
    1 - δ ≤ P.real {ω | |hutchinsonSampleEst A ℓ X ω - A.trace| ≤
      64 * (K : ℝ) * √(Real.log (2 / δ) / (ℓ : ℝ)) * √(frobNormSq A)} := by
  have hop_pos : 0 < ‖A‖ := opNorm_pos_of_posDef hd hA
  have hfrob_pos : 0 < frobNormSq A :=
    lt_of_lt_of_le (sq_pos_of_pos hop_pos) (opNorm_sq_le_frobNormSq_of_posSemidef hA.posSemidef)
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hsingle (q : Fin ℓ) :
      HasTwoSidedSubGammaMGF (fun ω ↦ hutchinsonEst A (X q) ω - A.trace)
        (512 * K ^ 2 * Real.toNNReal (frobNormSq A)) (8 * K * ‖A‖₊) P := by
    have hind_q : iIndepFun (X q) P :=
      hindep.precomp (g := fun j ↦ (q, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)
    have hmean : ∫ ω, quadForm A (X q) ω ∂P = A.trace := by
      simpa [hutchinsonEst_def] using integral_hutchinsonEst_eq_trace A hind_q
        (fun j ↦ (hX_sg q j).integrable) (fun j ↦ ((hX_sg q j).memLp 2).integrable_sq)
        (fun j ↦ (hX_sg q j).integral_eq_zero) (hX_var q)
    simpa [hutchinsonEst_def, hmean, frobNormSq_def] using
      hind_q.hasTwoSidedSubGammaMGF_quadForm_sub_integral (hX_sg q) A
  set t : ℝ := 64 * (K : ℝ) * √(Real.log (2 / δ) / (ℓ : ℝ)) * √(frobNormSq A)
  have htail := measureReal_abs_hutchinsonSampleEst_of_single A hℓ hindep
    (fun q j ↦ (hX_sg q j).aemeasurable) hsingle (t := t) (by positivity)
  have hop_le : ‖A‖ ≤ √(frobNormSq A) := by
    rw [← Real.sqrt_sq (norm_nonneg A)]
    exact Real.sqrt_le_sqrt (opNorm_sq_le_frobNormSq_of_posSemidef hA.posSemidef)
  have hsqrt_le_one : √(Real.log (2 / δ) / (ℓ : ℝ)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one (Nat.cast_pos.mpr hℓ)).mpr hℓ_ge)
  have hD_pos : 0 < 2 * (((512 * K ^ 2 * Real.toNNReal (frobNormSq A) : ℝ≥0) : ℝ) +
      ((8 * K * ‖A‖₊ : ℝ≥0) : ℝ) * t) := by
    push_cast; rw [Real.coe_toNNReal _ hfrob_pos.le]; positivity
  have hD_le : 2 * (((512 * K ^ 2 * Real.toNNReal (frobNormSq A) : ℝ≥0) : ℝ) +
      ((8 * K * ‖A‖₊ : ℝ≥0) : ℝ) * t) ≤ 2048 * (K : ℝ) ^ 2 * frobNormSq A := by
    push_cast; rw [Real.coe_toNNReal _ hfrob_pos.le]
    have h1 : ‖A‖ * √(frobNormSq A) ≤ frobNormSq A :=
      (mul_le_mul_of_nonneg_right hop_le (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hfrob_pos.le)
    have hterm : 8 * (K : ℝ) * ‖A‖ * t ≤ 512 * (K : ℝ) ^ 2 * frobNormSq A := by
      calc 8 * (K : ℝ) * ‖A‖ * t
          = 512 * (K : ℝ) ^ 2 * √(Real.log (2 / δ) / (ℓ : ℝ)) * (‖A‖ * √(frobNormSq A)) := by
            dsimp only [t]; ring
        _ ≤ 512 * (K : ℝ) ^ 2 * 1 * frobNormSq A := by gcongr
        _ = 512 * (K : ℝ) ^ 2 * frobNormSq A := by ring
    linarith
  have hnum_eq : (ℓ : ℝ) * t ^ 2 = 4096 * (K : ℝ) ^ 2 * Real.log (2 / δ) * frobNormSq A := by
    dsimp only [t]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hfrob_pos.le]
    have hℓr : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
    field_simp [hℓr]; ring
  refine hutchinson_ge_one_sub_of_tail (fun q j ↦ (hX_sg q j).aemeasurable)
    (htail.trans (two_mul_exp_neg_le_delta_of_ge hδ0 ?_))
  have hstep1 : Real.log (2 / δ) ≤ (ℓ : ℝ) * t ^ 2 / (2048 * (K : ℝ) ^ 2 * frobNormSq A) := by
    rw [hnum_eq, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos (sq_pos_of_pos hK) (mul_pos hlog_pos hfrob_pos)]
  exact hstep1.trans (div_le_div_of_nonneg_left (by positivity) hD_pos hD_le)

/-! ### 5. Section 6 Theorem `thm:trace` — Zeroth-Order Hessian Trace Estimation -/

/-- Deterministic error decomposition for the zeroth-order Hessian trace estimator `zoTraceEst`
(`appendix.tex:467-499`): under bounded noise `IsBoundedNoise f φ σ`, Hessian Lipschitz continuity
`HasHessianLipschitz φ Lhat`, and smoothing parameter `α > 0`,
`|zoTraceEst f S α x - tr(∇²φ(x))| ≤ |∑ i, ‖s_i‖_{∇²φ(x)}^2 - tr(∇²φ(x))| +
(Lhat * ∑ i, ‖s_i‖^3) / 3 * α + 4 * ℓ * σ / α^2`. -/
theorem zoTraceEst_deterministic_bound {d ℓ : ℕ} {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {σ Lhat α : ℝ} (hnoise : IsBoundedNoise f φ σ) (hLhat : HasHessianLipschitz φ Lhat)
    (hα : 0 < α) (S : Matrix (Fin d) (Fin ℓ) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |zoTraceEst f S α x - (Optimization.hessianMatrix φ x).trace| ≤
      |∑ i : Fin ℓ, matrixEnergyNormSq (Optimization.hessianMatrix φ x) (colVec S i) -
          (Optimization.hessianMatrix φ x).trace| +
        (Lhat * ∑ i : Fin ℓ, ‖colVec S i‖ ^ 3) / 3 * α + 4 * (ℓ : ℝ) * σ / α ^ 2 := by
  set A := Optimization.hessianMatrix φ x
  let Dpos (i : Fin ℓ) : ℝ :=
    φ (x + α • colVec S i) - φ x - ⟪gradient φ x, α • colVec S i⟫ -
      (1 / 2 : ℝ) * matrixEnergyNormSq A (α • colVec S i)
  let Dneg (i : Fin ℓ) : ℝ :=
    φ (x - α • colVec S i) - φ x - ⟪gradient φ x, -(α • colVec S i)⟫ -
      (1 / 2 : ℝ) * matrixEnergyNormSq A (-(α • colVec S i))
  let ζ (z : EuclideanSpace ℝ (Fin d)) : ℝ := f z - φ z
  have hterm (i : Fin ℓ) :
      (f (x + α • colVec S i) + f (x - α • colVec S i) - 2 * f x) / α ^ 2 =
        matrixEnergyNormSq A (colVec S i) + (Dpos i + Dneg i) / α ^ 2 +
          (ζ (x + α • colVec S i) + ζ (x - α • colVec S i) - 2 * ζ x) / α ^ 2 := by
    have hDsum : Dpos i + Dneg i =
        φ (x + α • colVec S i) + φ (x - α • colVec S i) - 2 * φ x -
          α ^ 2 * matrixEnergyNormSq A (colVec S i) := by
      simp only [Dpos, Dneg, inner_neg_right, matrixEnergyNormSq_neg, matrixEnergyNormSq_smul]; ring
    have hf_eq (z : EuclideanSpace ℝ (Fin d)) : f z = φ z + ζ z := by simp [ζ]
    rw [hf_eq, hf_eq, hf_eq, hDsum]; field_simp [hα.ne']; ring
  have hD_bound (i : Fin ℓ) : |(Dpos i + Dneg i) / α ^ 2| ≤ Lhat * ‖colVec S i‖ ^ 3 / 3 * α := by
    have hp : |Dpos i| ≤ Lhat / 6 * ‖α • colVec S i‖ ^ 3 := by
      simpa [Dpos, A] using cubic_taylor_bound_of_hessianLipschitz hLhat x (x + α • colVec S i)
    have hn : |Dneg i| ≤ Lhat / 6 * ‖-(α • colVec S i)‖ ^ 3 := by
      simpa [Dneg, A, sub_sub_cancel_left] using
        cubic_taylor_bound_of_hessianLipschitz hLhat x (x - α • colVec S i)
    have hnorm : ‖α • colVec S i‖ ^ 3 = α ^ 3 * ‖colVec S i‖ ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
    rw [norm_neg, hnorm] at hn; rw [hnorm] at hp
    rw [abs_div, abs_of_pos (sq_pos_of_pos hα)]
    calc |Dpos i + Dneg i| / α ^ 2
        ≤ (|Dpos i| + |Dneg i|) / α ^ 2 :=
          div_le_div_of_nonneg_right (abs_add_le _ _) (sq_nonneg α)
      _ ≤ (Lhat / 6 * (α ^ 3 * ‖colVec S i‖ ^ 3) + Lhat / 6 * (α ^ 3 * ‖colVec S i‖ ^ 3)) /
            α ^ 2 := div_le_div_of_nonneg_right (add_le_add hp hn) (sq_nonneg α)
      _ = Lhat * ‖colVec S i‖ ^ 3 / 3 * α := by field_simp [hα.ne']; ring
  have hζ_bound (i : Fin ℓ) :
      |(ζ (x + α • colVec S i) + ζ (x - α • colVec S i) - 2 * ζ x) / α ^ 2| ≤ 4 * σ / α ^ 2 := by
    have h1 := (isBoundedNoise_iff.mp hnoise).2 (x + α • colVec S i)
    have h2 := (isBoundedNoise_iff.mp hnoise).2 (x - α • colVec S i)
    have h3 := (isBoundedNoise_iff.mp hnoise).2 x
    rw [abs_div, abs_of_pos (sq_pos_of_pos hα)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg α)
    have h4 := abs_sub (ζ (x + α • colVec S i) + ζ (x - α • colVec S i)) (2 * ζ x)
    have h5 := abs_add_le (ζ (x + α • colVec S i)) (ζ (x - α • colVec S i))
    have h6 : |2 * ζ x| = 2 * |ζ x| := by rw [abs_mul, abs_of_pos two_pos]
    dsimp only [ζ] at h4 h5 h6; linarith
  have hsplit : zoTraceEst f S α x - A.trace =
      (∑ i : Fin ℓ, matrixEnergyNormSq A (colVec S i) - A.trace) +
        (∑ i : Fin ℓ, (Dpos i + Dneg i) / α ^ 2) +
        (∑ i : Fin ℓ, (ζ (x + α • colVec S i) + ζ (x - α • colVec S i) - 2 * ζ x) / α ^ 2) := by
    rw [zoTraceEst_def]; simp_rw [hterm, Finset.sum_add_distrib]; ring
  rw [hsplit]
  have hsumD : |∑ i : Fin ℓ, (Dpos i + Dneg i) / α ^ 2| ≤
      (Lhat * ∑ i : Fin ℓ, ‖colVec S i‖ ^ 3) / 3 * α :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hD_bound i).trans_eq <|
      by rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  have hsumζ : |∑ i : Fin ℓ, (ζ (x + α • colVec S i) + ζ (x - α • colVec S i) - 2 * ζ x) /
      α ^ 2| ≤ 4 * (ℓ : ℝ) * σ / α ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hζ_bound i).trans_eq <|
      by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith [abs_add_le ((∑ i : Fin ℓ, matrixEnergyNormSq A (colVec S i) - A.trace) +
      ∑ i : Fin ℓ, (Dpos i + Dneg i) / α ^ 2)
      (∑ i : Fin ℓ, (ζ (x + α • colVec S i) + ζ (x - α • colVec S i) - 2 * ζ x) / α ^ 2),
    abs_add_le (∑ i : Fin ℓ, matrixEnergyNormSq A (colVec S i) - A.trace)
      (∑ i : Fin ℓ, (Dpos i + Dneg i) / α ^ 2)]

/-- For any sketching matrix `S : Matrix (Fin d) (Fin ℓ) ℝ` (`0 < ℓ`) whose entries satisfy
`S j i ^ 2 = (ℓ : ℝ)⁻¹` (such as Rademacher or SRHT sketching matrices),
`∑ i : Fin ℓ, ‖colVec S i‖ ^ 3 = d ^ (3 / 2) * ℓ ^ (-1 / 2)` (`appendix.tex:502-503`). -/
theorem sum_colVec_norm_cube_eq_of_entry_sq {d ℓ : ℕ} (hℓ : 0 < ℓ)
    (S : Matrix (Fin d) (Fin ℓ) ℝ) (hS : ∀ j i, S j i ^ 2 = (ℓ : ℝ)⁻¹) :
    ∑ i : Fin ℓ, ‖colVec S i‖ ^ 3 = (d : ℝ) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hcol (i : Fin ℓ) : ‖colVec S i‖ ^ 3 = (d : ℝ) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hsq : ‖colVec S i‖ ^ 2 = (d : ℝ) * (ℓ : ℝ)⁻¹ := by
      rw [norm_colVec_sq]
      simp_rw [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm : ‖colVec S i‖ = ((d : ℝ) * (ℓ : ℝ)⁻¹) ^ (1 / 2 : ℝ) := by
      rw [← hsq, ← Real.rpow_natCast ‖colVec S i‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    rw [hnorm, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      Real.mul_rpow (Nat.cast_nonneg d) (by positivity), Real.inv_rpow hℓ_pos.le,
      ← Real.rpow_neg hℓ_pos.le]
    norm_num
  simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm (ℓ : ℝ) ((d : ℝ) ^ (3 / 2 : ℝ)), mul_assoc,
    ← Real.rpow_one_add' hℓ_pos.le (by norm_num)]
  norm_num

/-- **Repaired Gaussian column-norm cube bound** (`Sec6_Trace_Estimation.tex:42`,
`appendix.tex:505-512`, retaining the factor `3` from `appendix.tex:507`): for `0 < ℓ`,
`0 < δ ≤ 1`, and i.i.d. standard Gaussian `Z : Fin ℓ → Fin d → Ω → ℝ`, setting
`S ω j i = ℓ ^ (-1/2) * Z i j ω`, with probability at least `1 - δ`,
`∑ i : Fin ℓ, ‖colVec (S ω) i‖ ^ 3 ≤ (2 * d + 3 * log (ℓ / δ)) ^ (3 / 2) * ℓ ^ (-1 / 2)`. -/
theorem gaussian_sum_colVec_norm_cube_high_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d ℓ : ℕ} (hℓ : 0 < ℓ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {Z : Fin ℓ → Fin d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin ℓ × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q j, HasLaw (Z q j) (gaussianReal 0 1) P) :
    let S : Ω → Matrix (Fin d) (Fin ℓ) ℝ := fun ω ↦
      Matrix.of fun j i ↦ ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * Z i j ω
    1 - δ ≤ P.real {ω | ∑ i : Fin ℓ, ‖colVec (S ω) i‖ ^ 3 ≤
      (2 * (d : ℝ) + 3 * Real.log ((ℓ : ℝ) / δ)) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))} := by
  intro S
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  set s : ℝ := Real.log ((ℓ : ℝ) / δ)
  have hs_nn : 0 ≤ s := by
    apply Real.log_nonneg; rw [le_div_iff₀ hδ0]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  let W (i : Fin ℓ) (ω : Ω) : ℝ := ∑ j : Fin d, Z i j ω ^ 2
  have hW_meas (i : Fin ℓ) : AEMeasurable (W i) P :=
    aemeasurable_finset_sum Finset.univ fun j _ ↦ ((hZ i j).aemeasurable).pow_const 2
  have hsingle (i : Fin ℓ) : P.real {ω | 2 * (d : ℝ) + 3 * s < W i ω} ≤ δ / (ℓ : ℝ) := by
    have hind_i : iIndepFun (Z i) P :=
      hindep.precomp (g := fun j ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).2)
    have hlaw_W : HasLaw (W i) (TauCeti.Probability.chiSquaredMeasure (Fintype.card (Fin d))) P :=
      TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind_i (hZ i)
    rw [Fintype.card_fin] at hlaw_W
    have hsg_chi := (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (d : ℝ≥0)).right
    simp only [NNReal.coe_natCast] at hsg_chi
    rw [← hlaw_W.map_eq] at hsg_chi
    have htail := (hsg_chi.of_map hlaw_W.aemeasurable).measureReal_gt_quantile_le hs_nn
    have hsub : {ω | 2 * (d : ℝ) + 3 * s < W i ω} ⊆
        {ω | √(2 * ((2 * (d : ℝ≥0) : ℝ≥0) : ℝ) * s) + ((2 : ℝ≥0) : ℝ) * s < W i ω - (d : ℝ)} := by
      intro ω hω; simp only [mem_ofPred_eq] at hω ⊢; push_cast
      have ham : √(2 * (2 * (d : ℝ)) * s) ≤ (d : ℝ) + s := by
        rw [show 2 * (2 * (d : ℝ)) * s = 2 ^ 2 * ((d : ℝ) * s) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
          Real.sqrt_mul (Nat.cast_nonneg d) s]
        nlinarith [sq_nonneg (√(d : ℝ) - √s), Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hs_nn]
      linarith
    calc P.real {ω | 2 * (d : ℝ) + 3 * s < W i ω}
        ≤ P.real {ω | √(2 * ((2 * (d : ℝ≥0) : ℝ≥0) : ℝ) * s) + ((2 : ℝ≥0) : ℝ) * s <
            W i ω - (d : ℝ)} := measureReal_mono hsub
      _ ≤ Real.exp (-s) := htail
      _ = δ / (ℓ : ℝ) := by rw [Real.exp_neg, Real.exp_log (div_pos hℓ_pos hδ0), inv_div]
  let Bad : Set Ω := ⋃ i : Fin ℓ, {ω | 2 * (d : ℝ) + 3 * s < W i ω}
  have hBad_meas : NullMeasurableSet Bad P :=
    NullMeasurableSet.iUnion fun i ↦ measurableSet_Ioi.preimage (hW_meas i).nullMeasurable
  have hBad_le : P.real Bad ≤ δ := by
    calc P.real Bad ≤ ∑ i : Fin ℓ, P.real {ω | 2 * (d : ℝ) + 3 * s < W i ω} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin ℓ, δ / (ℓ : ℝ) := Finset.sum_le_sum fun i _ ↦ hsingle i
      _ = δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hℓ_pos.ne']
  have hsub_good : Badᶜ ⊆ {ω | ∑ i : Fin ℓ, ‖colVec (S ω) i‖ ^ 3 ≤
      (2 * (d : ℝ) + 3 * s) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))} := by
    intro ω hω
    simp only [Bad, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hω ⊢
    have hcol (i : Fin ℓ) : ‖colVec (S ω) i‖ ^ 3 ≤
        (2 * (d : ℝ) + 3 * s) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hsq : ‖colVec (S ω) i‖ ^ 2 = (ℓ : ℝ)⁻¹ * W i ω := by
        rw [norm_colVec_sq]; simp only [S, Matrix.of_apply, mul_pow, ← Finset.mul_sum, W]
        congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hℓ_pos.le]; norm_num
        exact Real.rpow_neg_one (ℓ : ℝ)
      have hpow : ‖colVec (S ω) i‖ ^ 3 = (‖colVec (S ω) i‖ ^ 2) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ‖colVec (S ω) i‖ 3, ← Real.rpow_natCast ‖colVec (S ω) i‖ 2,
          ← Real.rpow_mul (norm_nonneg _)]; norm_num
      rw [hpow]
      calc (‖colVec (S ω) i‖ ^ 2) ^ (3 / 2 : ℝ)
          ≤ ((2 * (d : ℝ) + 3 * s) * (ℓ : ℝ)⁻¹) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _)
              (by rw [hsq, mul_comm]; exact mul_le_mul_of_nonneg_right (hω i) (by positivity))
              (by norm_num)
        _ = (2 * (d : ℝ) + 3 * s) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hℓ_pos.le,
              ← Real.rpow_neg hℓ_pos.le]
    calc ∑ i : Fin ℓ, ‖colVec (S ω) i‖ ^ 3
        ≤ ∑ _i : Fin ℓ, (2 * (d : ℝ) + 3 * s) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hcol i
      _ = (2 * (d : ℝ) + 3 * s) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_comm (ℓ : ℝ), mul_assoc, ← Real.rpow_one_add' hℓ_pos.le (by norm_num)]; norm_num
  exact (measureReal_ge_one_sub_of_compl_le hBad_meas.compl
    (by simpa [compl_compl] using hBad_le)).trans (measureReal_mono hsub_good)

private lemma sum_matrixEnergyNormSq_scaled_eq_hutchinsonSampleEst {d ℓ : ℕ} (hℓ : 0 < ℓ)
    (A : Matrix (Fin d) (Fin d) ℝ) {Ω : Type*} (X : Fin ℓ → Fin d → Ω → ℝ) (ω : Ω) :
    let S : Matrix (Fin d) (Fin ℓ) ℝ :=
      Matrix.of fun j i ↦ ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * X i j ω
    ∑ i : Fin ℓ, matrixEnergyNormSq A (colVec S i) = hutchinsonSampleEst A ℓ X ω := by
  intro S
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hcol (i : Fin ℓ) :
      colVec S i = ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) • WithLp.toLp 2 (fun j ↦ X i j ω) := by
    ext j; simp [S, colVec_apply]
  have hsq : ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (ℓ : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hℓ_pos.le]; norm_num
    exact Real.rpow_neg_one (ℓ : ℝ)
  simp_rw [hcol, matrixEnergyNormSq_smul, hsq, ← Finset.mul_sum, hutchinsonSampleEst_def,
    hutchinsonEst_def, quadForm_def, matrixEnergyNormSq_def,
    inner_toEuclideanLin_toLp_eq_quadForm]

/-- **Section 6 Theorem `thm:trace`, Gaussian Case (`1 - δ` split)**
(`Sec6_Trace_Estimation.tex:21-45`, `appendix.tex:465-515`): using failure budget `δ / 2` for
trace concentration and `δ / 2` for the Gaussian column-norm cube bound (with the repaired factor
`3` from `appendix.tex:507`), for `ℓ ≥ 8 * ε⁻¹ ^ 2 * (‖∇²φ(x)‖ / tr(∇²φ(x))) * log (4 / δ)`,
with probability at least `1 - δ`, the zeroth-order trace estimator `zoTraceEst` satisfies
`|zoTraceEst f (S ω) α x - tr(∇²φ(x))| ≤ ε * tr(∇²φ(x)) +
Lhat * (2 * d + 3 * log (2 * ℓ / δ)) ^ (3 / 2) * ℓ ^ (-1 / 2) / 3 * α + 4 * ℓ * σ / α ^ 2`. -/
theorem thm_trace_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d ℓ : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ)
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {σ Lhat α δ ε : ℝ}
    (hnoise : IsBoundedNoise f φ σ) (hLhat : HasHessianLipschitz φ Lhat)
    (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : EuclideanSpace ℝ (Fin d)) (hH : (Optimization.hessianMatrix φ x).PosDef)
    {Z : Fin ℓ → Fin d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin ℓ × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q j, HasLaw (Z q j) (gaussianReal 0 1) P)
    (hℓ_ge : 8 * ε⁻¹ ^ 2 *
      (‖Optimization.hessianMatrix φ x‖ / (Optimization.hessianMatrix φ x).trace) *
      Real.log (4 / δ) ≤ (ℓ : ℝ)) :
    let S : Ω → Matrix (Fin d) (Fin ℓ) ℝ := fun ω ↦
      Matrix.of fun j i ↦ ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * Z i j ω
    1 - δ ≤ P.real {ω | |zoTraceEst f (S ω) α x - (Optimization.hessianMatrix φ x).trace| ≤
      ε * (Optimization.hessianMatrix φ x).trace +
        (Lhat * ((2 * (d : ℝ) + 3 * Real.log (2 * (ℓ : ℝ) / δ)) ^ (3 / 2 : ℝ) *
          (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))) / 3 * α + 4 * (ℓ : ℝ) * σ / α ^ 2} := by
  intro S
  set A := Optimization.hessianMatrix φ x
  have h1 := lem_trace_gaussian hd hℓ hH (δ := δ / 2) (by positivity) hε0 hε1 hindep hZ
    (by simpa [show 2 / (δ / 2) = 4 / δ by ring] using hℓ_ge)
  have h2 := gaussian_sum_colVec_norm_cube_high_prob (d := d) hℓ (δ := δ / 2) (by positivity)
    (by linarith) hindep hZ
  simp only [show (ℓ : ℝ) / (δ / 2) = 2 * (ℓ : ℝ) / δ by ring] at h2
  set E₁ : Set Ω := {ω | |hutchinsonSampleEst A ℓ Z ω - A.trace| ≤ ε * A.trace}
  set E₂ : Set Ω := {ω | ∑ i : Fin ℓ, ‖colVec (S ω) i‖ ^ 3 ≤
    (2 * (d : ℝ) + 3 * Real.log (2 * (ℓ : ℝ) / δ)) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(1 / 2 : ℝ))}
  have hE₁_meas : NullMeasurableSet E₁ P := by
    have hae : AEMeasurable (fun ω ↦ |hutchinsonSampleEst A ℓ Z ω - A.trace|) P :=
      continuous_abs.measurable.comp_aemeasurable
        ((aemeasurable_hutchinsonSampleEst A (fun q j ↦ (hZ q j).aemeasurable)).sub_const _)
    exact measurableSet_Iic.preimage hae.nullMeasurable
  have hE₂_meas : NullMeasurableSet E₂ P := by
    have hae : AEMeasurable (fun ω ↦ ∑ i : Fin ℓ, ‖colVec (S ω) i‖ ^ 3) P := by
      have heq : (fun ω ↦ ∑ i : Fin ℓ, ‖colVec (S ω) i‖ ^ 3) =
          fun ω ↦ ∑ i : Fin ℓ, (∑ j : Fin d, (((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * Z i j ω) ^ 2) ^
            (3 / 2 : ℝ) := by
        funext ω; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq : ‖colVec (S ω) i‖ ^ 2 =
            ∑ j : Fin d, (((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * Z i j ω) ^ 2 := by rw [norm_colVec_sq]; rfl
        rw [← hsq, ← Real.rpow_natCast ‖colVec (S ω) i‖ 3, ← Real.rpow_natCast ‖colVec (S ω) i‖ 2,
          ← Real.rpow_mul (norm_nonneg _)]; norm_num
      rw [heq]
      exact aemeasurable_finset_sum Finset.univ fun i _ ↦
        (aemeasurable_finset_sum Finset.univ fun j _ ↦
          (((hZ i j).aemeasurable).const_mul _).pow_const 2).pow_const _
    exact measurableSet_Iic.preimage hae.nullMeasurable
  have hcompl_le : P.real (E₁ ∩ E₂)ᶜ ≤ δ := by
    rw [compl_inter]
    exact (measureReal_union_le E₁ᶜ E₂ᶜ).trans (by
      linarith [measureReal_compl_le_of_ge_one_sub hE₁_meas h1,
        measureReal_compl_le_of_ge_one_sub hE₂_meas h2])
  refine (measureReal_ge_one_sub_of_compl_le (hE₁_meas.inter hE₂_meas) hcompl_le).trans
    (measureReal_mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
  have hdet := zoTraceEst_deterministic_bound hnoise hLhat hα (S ω) x
  have hsum_eq := sum_matrixEnergyNormSq_scaled_eq_hutchinsonSampleEst hℓ A Z ω
  have hLhat_nn : 0 ≤ Lhat := (hasHessianLipschitz_iff.mp hLhat).1
  simp only [E₁, E₂, mem_ofPred_eq] at hω1 hω2 ⊢
  rw [show ∑ i : Fin ℓ, matrixEnergyNormSq A (colVec (S ω) i) = hutchinsonSampleEst A ℓ Z ω from
    hsum_eq] at hdet
  have hmul_le : (Lhat * ∑ i : Fin ℓ, ‖colVec (S ω) i‖ ^ 3) / 3 * α ≤
      (Lhat * ((2 * (d : ℝ) + 3 * Real.log (2 * (ℓ : ℝ) / δ)) ^ (3 / 2 : ℝ) *
        (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))) / 3 * α := by gcongr
  linarith

/-- **Section 6 Theorem `thm:trace`, Gaussian Case (`1 - 2 * δ` union bound)**
(`Sec6_Trace_Estimation.tex:28, 34, 42`): using the literal sample size
`ℓ ≥ 8 * ε⁻¹ ^ 2 * (‖∇²φ(x)‖ / tr(∇²φ(x))) * log (2 / δ)` and repaired column-norm cube bound
`(2 * d + 3 * log (ℓ / δ)) ^ (3 / 2) * ℓ ^ (-1 / 2)`, both hold jointly with probability at least
`1 - 2 * δ`. -/
theorem thm_trace_gaussian_two_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d ℓ : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ)
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {σ Lhat α δ ε : ℝ}
    (hnoise : IsBoundedNoise f φ σ) (hLhat : HasHessianLipschitz φ Lhat)
    (hα : 0 < α) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : EuclideanSpace ℝ (Fin d)) (hH : (Optimization.hessianMatrix φ x).PosDef)
    {Z : Fin ℓ → Fin d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin ℓ × Fin d ↦ Z p.1 p.2) P)
    (hZ : ∀ q j, HasLaw (Z q j) (gaussianReal 0 1) P)
    (hℓ_ge : 8 * ε⁻¹ ^ 2 *
      (‖Optimization.hessianMatrix φ x‖ / (Optimization.hessianMatrix φ x).trace) *
      Real.log (2 / δ) ≤ (ℓ : ℝ)) :
    let S : Ω → Matrix (Fin d) (Fin ℓ) ℝ := fun ω ↦
      Matrix.of fun j i ↦ ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * Z i j ω
    1 - 2 * δ ≤ P.real {ω | |zoTraceEst f (S ω) α x - (Optimization.hessianMatrix φ x).trace| ≤
      ε * (Optimization.hessianMatrix φ x).trace +
        (Lhat * ((2 * (d : ℝ) + 3 * Real.log ((ℓ : ℝ) / δ)) ^ (3 / 2 : ℝ) *
          (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))) / 3 * α + 4 * (ℓ : ℝ) * σ / α ^ 2} := by
  intro S
  by_cases h2δ : 1 ≤ 2 * δ
  · linarith [measureReal_nonneg (μ := P) (s := {ω |
      |zoTraceEst f (S ω) α x - (Optimization.hessianMatrix φ x).trace| ≤
        ε * (Optimization.hessianMatrix φ x).trace +
          (Lhat * ((2 * (d : ℝ) + 3 * Real.log ((ℓ : ℝ) / δ)) ^ (3 / 2 : ℝ) *
            (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))) / 3 * α + 4 * (ℓ : ℝ) * σ / α ^ 2})]
  · push Not at h2δ
    have h := thm_trace_gaussian hd hℓ hnoise hLhat hα (δ := 2 * δ) (by positivity) h2δ hε0 hε1 x
      hH hindep hZ (by simpa [show 4 / (2 * δ) = 2 / δ by ring] using hℓ_ge)
    dsimp only [S]; rwa [show 2 * (ℓ : ℝ) / (2 * δ) = (ℓ : ℝ) / δ by ring] at h

/-- **Section 6 Theorem `thm:trace`, Rademacher Case** (`Sec6_Trace_Estimation.tex:21-45`,
`appendix.tex:465-504`): for `0 < d`, `0 < ℓ`, `0 < δ`, `0 < ε`, `0 < α`,
`IsBoundedNoise f φ σ`, `HasHessianLipschitz φ Lhat`, positive definite Hessian `∇²φ(x)`, and
i.i.d. Rademacher `R : Fin ℓ → Fin d → Ω → ℝ`, setting `S ω j i = ℓ ^ (-1/2) * R i j ω`, whenever
`ℓ ≥ 8 * ε⁻¹ ^ 2 * (1 + ε) * (‖∇²φ(x)‖ / tr(∇²φ(x))) * log (2 / δ)`, with probability at least
`1 - δ`,
`|zoTraceEst f (S ω) α x - tr(∇²φ(x))| ≤ ε * tr(∇²φ(x)) +
Lhat * d ^ (3 / 2) * ℓ ^ (-1 / 2) / 3 * α + 4 * ℓ * σ / α ^ 2`. -/
theorem thm_trace_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d ℓ : ℕ} (hd : 0 < d) (hℓ : 0 < ℓ)
    {f φ : EuclideanSpace ℝ (Fin d) → ℝ} {σ Lhat α δ ε : ℝ}
    (hnoise : IsBoundedNoise f φ σ) (hLhat : HasHessianLipschitz φ Lhat)
    (hα : 0 < α) (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (x : EuclideanSpace ℝ (Fin d)) (hH : (Optimization.hessianMatrix φ x).PosDef)
    {R : Fin ℓ → Fin d → Ω → ℝ}
    (hindep : iIndepFun (fun p : Fin ℓ × Fin d ↦ R p.1 p.2) P)
    (hR : ∀ q j, HasLaw (R q j) TauCeti.Probability.rademacherMeasure P)
    (hℓ_ge : 8 * ε⁻¹ ^ 2 * (1 + ε) *
      (‖Optimization.hessianMatrix φ x‖ / (Optimization.hessianMatrix φ x).trace) *
      Real.log (2 / δ) ≤ (ℓ : ℝ)) :
    let S : Ω → Matrix (Fin d) (Fin ℓ) ℝ := fun ω ↦
      Matrix.of fun j i ↦ ((ℓ : ℝ) ^ (-(1 / 2 : ℝ))) * R i j ω
    1 - δ ≤ P.real {ω | |zoTraceEst f (S ω) α x - (Optimization.hessianMatrix φ x).trace| ≤
      ε * (Optimization.hessianMatrix φ x).trace +
        (Lhat * ((d : ℝ) ^ (3 / 2 : ℝ) * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))) / 3 * α +
        4 * (ℓ : ℝ) * σ / α ^ 2} := by
  intro S; set A := Optimization.hessianMatrix φ x
  have h1 := lem_trace_rademacher hd hℓ hH hδ0 hε0 hindep hR hℓ_ge
  have hae_pm : ∀ᵐ ω ∂P, ∀ i : Fin ℓ, ∀ j : Fin d, R i j ω = 1 ∨ R i j ω = -1 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hR i j).map_eq
  set E₁ : Set Ω := {ω | |hutchinsonSampleEst A ℓ R ω - A.trace| ≤ ε * A.trace}
  rw [← measureReal_inter_eq_of_ae (s := E₁) hae_pm] at h1
  refine h1.trans (measureReal_mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
  have hdet := zoTraceEst_deterministic_bound hnoise hLhat hα (S ω) x
  have hsum_eq := sum_matrixEnergyNormSq_scaled_eq_hutchinsonSampleEst hℓ A R ω
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hentry (j : Fin d) (i : Fin ℓ) : S ω j i ^ 2 = (ℓ : ℝ)⁻¹ := by
    simp only [S, Matrix.of_apply, mul_pow]
    have hRsq : R i j ω ^ 2 = 1 := by rcases hω2 i j with h | h <;> simp [h]
    rw [hRsq, mul_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hℓ_pos.le]; norm_num
    exact Real.rpow_neg_one (ℓ : ℝ)
  have hcube := sum_colVec_norm_cube_eq_of_entry_sq hℓ (S ω) hentry
  simp only [E₁, mem_ofPred_eq] at hω1 ⊢
  rw [show ∑ i : Fin ℓ, matrixEnergyNormSq A (colVec (S ω) i) = hutchinsonSampleEst A ℓ R ω from
    hsum_eq, hcube] at hdet; linarith

end

end Papers.arxiv_2510_10945
