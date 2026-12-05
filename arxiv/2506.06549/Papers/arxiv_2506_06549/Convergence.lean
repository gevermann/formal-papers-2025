module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Naima Tasnim, Lalitha
   Sankar, Oliver Kosut, "GeoClip: Geometry-Aware Clipping for Differentially Private SGD",
   arXiv:2506.06549 (v1), https://arxiv.org/abs/2506.06549. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2506_06549.Framework
public import Papers.arxiv_2506_06549.OptimalTransform

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Moments.Covariance

/-!
# Convergence Analysis of GeoClip

Formalization under standard Lean axioms of the non-convex convergence theorem for GeoClip
(Theorem 1, Eq. 6) and its specialization under the optimal clipping transformation and conditional
mean anchor (Section 2.2).

## Main declarations

- `Papers.arxiv_2506_06549.condExp_norm_toEuclideanLin_sub_condExp_sq`,
  `Papers.arxiv_2506_06549.condExp_norm_geoClipForward_sq_eq`,
  `Papers.arxiv_2506_06549.prob_clip_le_trace_condCov`: conditional covariance trace
  expansion, bias-variance decomposition for $\mathbb{E}[\|M(g - a)\|^2 \mid m]$, and
  conditional Markov clipping-probability bound (Section 2.2, Eq. 9).
- `Papers.arxiv_2506_06549.condExp_inner_toEuclideanLin_noise_eq_zero`,
  `Papers.arxiv_2506_06549.condExp_inner_toEuclideanLin_noise_eq_zero_of_measurable_sup`,
  `Papers.arxiv_2506_06549.condExp_norm_toEuclideanLin_noise_sq`: conditional orthogonality and
  Frobenius-trace second moment $\sigma^2 \mathrm{Tr}((M^\top M)^{-1})$ of Gaussian noise.
- `Papers.arxiv_2506_06549.condExp_grad_eq_empiricalGrad`,
  `Papers.arxiv_2506_06549.condExp_norm_grad_sub_empiricalGrad_sq_le`,
  `Papers.arxiv_2506_06549.empiricalCov`, and
  `Papers.arxiv_2506_06549.condCovMatrix_grad_ae_eq_empiricalCov`: conditional unbiasedness,
  variance bound $\sigma_g^2$, and almost-sure empirical covariance identification for uniformly
  sampled per-sample stochastic gradients.
- `Papers.arxiv_2506_06549.thm_convergence`,
  `Papers.arxiv_2506_06549.thm_convergence_of_lt_div`, and
  `Papers.arxiv_2506_06549.thm_convergence_with_optimalTransform`: main GeoClip convergence
  bound on the time-averaged expected squared gradient norm and its optimal-transform corollary.

## Source correspondence

- `neurips_2025.tex`: Section 2.1 (`\label{thm:convergence}`,
  Eq. 6), Section 2.2 (Eqs. 7–11), and Appendix A (`\label{app:convergence-proof}`, Eqs. 20–42).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2506_06549

/-! ### 1. Matrix Euclidean-Action, Norm, and Measurability Helpers -/

private lemma holderTriple_of_inv_add {p q r : ℝ≥0} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p⁻¹ + q⁻¹ = r⁻¹) : ENNReal.HolderTriple p q r :=
  ⟨by rw [← ENNReal.coe_inv hp, ← ENNReal.coe_inv hq, ← ENNReal.coe_inv hr, ← ENNReal.coe_add, h]⟩

private instance instHolderTripleFourFourTwo : ENNReal.HolderTriple 4 4 2 :=
  holderTriple_of_inv_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private instance instHolderTripleEightEightFour : ENNReal.HolderTriple 8 8 4 :=
  holderTriple_of_inv_add (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma measurable_matrix_entry {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M) (i j : Fin d) :
    Measurable[m] (fun ω ↦ M ω i j) := hM.eval.eval

private lemma measurable_matrix_of_entries {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    (M : Ω → Matrix (Fin d) (Fin d) ℝ) (h : ∀ i j, Measurable[m] (fun ω ↦ M ω i j)) :
    Measurable[m] M := @Measurable.of_eval_matrix (Fin d) (Fin d) ℝ _ Ω m M h

private lemma measurable_norm_of {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] [NormedAddCommGroup E] [OpensMeasurableSpace E]
    {f : Ω → E} (hf : Measurable[m] f) : Measurable[m] (fun ω ↦ ‖f ω‖) :=
  continuous_norm.measurable.comp hf

private lemma measurable_pi_eval_of {ι Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ι → ℝ} (hf : Measurable[m] f) (i : ι) : Measurable[m] (fun ω ↦ f ω i) :=
  (@measurable_pi_iff Ω ι (fun _ ↦ ℝ) m _ f).mp hf i

private lemma measurable_mono_dom {Ω E : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [MeasurableSpace E] {f : Ω → E} (hf : Measurable[m₁] f) (h : m₁ ≤ m₂) :
    Measurable[m₂] f := hf.mono h le_rfl

private lemma measurable_matrix_toEuclideanLin {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable[m] x) :
    Measurable[m] (fun ω ↦ (M ω).toEuclideanLin (x ω)) :=
  (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp ((@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) m _ _).mpr
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_matrix_entry hM i j).mul
      (measurable_pi_eval_of ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp hx) j))

private lemma measurable_matrix_toEuclideanLin_uncurry {d : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1.toEuclideanLin p.2) :=
  measurable_matrix_toEuclideanLin measurable_fst measurable_snd

private lemma frobenius_norm_sq_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma norm_toEuclideanLin_apply_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)

private lemma matrix_norm_le_of_opNorm_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ C) : ‖A‖ ≤ (d : ℝ) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq]
  calc ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2
      ≤ ∑ _ : Fin d, ∑ _ : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    _ = ((d : ℝ) * C) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hle : |A i j| ≤ C := by
    rw [show |A i j| =
        ‖(A.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single j (1 : ℝ))) i‖ by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]]
    refine (PiLp.norm_apply_le _ i).trans ?_
    simpa [PiLp.norm_single] using (ContinuousLinearMap.le_opNorm
      A.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single j (1 : ℝ))).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  nlinarith [sq_abs (A i j), abs_nonneg (A i j)]

private lemma aestronglyMeasurable_matrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable M) : AEStronglyMeasurable M P :=
  ((continuous_id : Continuous (fun A : Fin d → Fin d → ℝ ↦ (A : Matrix (Fin d) (Fin d) ℝ))
    ).measurable.stronglyMeasurable.comp_measurable hM).aestronglyMeasurable

private lemma measurable_norm_matrix {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M) :
    Measurable[m] (fun ω ↦ ‖M ω‖) := by
  have hfn : (fun ω ↦ ‖M ω‖) =
      fun ω ↦ (∑ i : Fin d, ∑ j : Fin d, M ω i j ^ 2) ^ ((1 : ℝ) / 2) :=
    funext fun ω ↦ by
      rw [Matrix.frobenius_norm_def]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hfn]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_matrix_entry hM i j).pow_const 2).pow_const ((1 : ℝ) / 2)

private lemma memLp_matrix_of_opNorm_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable M)
    {C : ℝ} (hbound : ∀ ω, ‖(M ω).toEuclideanLin.toContinuousLinearMap‖ ≤ C) (p : ℝ≥0∞) :
    MemLp M p P :=
  MemLp.of_bound (aestronglyMeasurable_matrix hM) ((d : ℝ) * max 0 C) (Eventually.of_forall fun ω ↦
    matrix_norm_le_of_opNorm_le (M ω) (le_max_left 0 C) ((hbound ω).trans (le_max_right 0 C)))

private lemma memLp_toEuclideanLin_of_memLp_four {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM_meas : Measurable M) (hM : MemLp M 4 P)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : Measurable x) (hx : MemLp x 4 P) :
    MemLp (fun ω ↦ (M ω).toEuclideanLin (x ω)) 2 P :=
  (hM.norm.mul hx.norm).mono'
    (measurable_matrix_toEuclideanLin hM_meas hx_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ norm_toEuclideanLin_apply_le (M ω) (x ω))

private lemma memLp_toEuclideanLin_of_memLp_two_of_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM_meas : Measurable M) (hM : MemLp M 2 P)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx_meas : Measurable x) {B : ℝ} (hx : ∀ ω, ‖x ω‖ ≤ B) :
    MemLp (fun ω ↦ (M ω).toEuclideanLin (x ω)) 2 P :=
  (hM.norm.const_mul (max 0 B)).mono'
    (measurable_matrix_toEuclideanLin hM_meas hx_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (norm_toEuclideanLin_apply_le (M ω) (x ω)).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hx ω).trans (le_max_right 0 B)) (norm_nonneg _)))

private lemma integrable_inner_of_memLp_two {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P :=
  (hu.norm.integrable_mul hv.norm).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

private lemma memLp_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p p q] {f : Ω → ℝ} (hf : MemLp f p P) :
    MemLp (fun ω ↦ f ω ^ 2) q P :=
  (show f * f = fun ω ↦ f ω ^ 2 from funext fun ω ↦ (sq (f ω)).symm) ▸ hf.mul hf

private lemma norm_toEuclideanLin_sq_eq_sum_transpose_mul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (Aᵀ * A) i j * (x i * x j) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [fun k : Fin d ↦ show ‖(A.toEuclideanLin x) k‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, (A k i * A k j) * (x i * x j) by
    rw [Real.norm_eq_abs, sq_abs, sq]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]

private lemma trace_mul_symm_eq_sum {d : ℕ} (A C : Matrix (Fin d) (Fin d) ℝ) (hC : Cᵀ = C) :
    (A * C).trace = ∑ i : Fin d, ∑ j : Fin d, A i j * C i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [← Matrix.transpose_apply C i j, hC]

private lemma transpose_mul_self_inv_of_mut_inv {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A * B = 1) (hBA : B * A = 1) : (Aᵀ * A)⁻¹ = B * Bᵀ := by
  apply Matrix.inv_eq_right_inv
  calc (Aᵀ * A) * (B * Bᵀ) = Aᵀ * (A * B) * Bᵀ := by simp [Matrix.mul_assoc]
    _ = (B * A)ᵀ := by rw [hAB, mul_one, Matrix.transpose_mul]
    _ = 1 := by rw [hBA, Matrix.transpose_one]

/-! ### 2. Conditional Covariance and Quadratic Trace Identities -/

private lemma memLp_matrix_entry_of_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable M) {p : ℝ≥0∞}
    (hM_memLp : MemLp M p P) (k i : Fin d) : MemLp (fun ω ↦ M ω k i) p P :=
  hM_memLp.norm.mono' (measurable_matrix_entry hM k i).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ Matrix.norm_apply_le_frobenius_norm (M ω) k i)

private lemma condExp_proj_ae_eq {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Integrable X P) (i : Fin d) :
    (fun ω ↦ P[X | m] ω i) =ᵐ[P] P[fun z ↦ X z i | m] :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := m) hX

/-- Conditional quadratic trace identity for an adapted transformation `M`:
$\mathbb{E}[\|M(g - \mathbb{E}[g \mid m])\|^2 \mid m] =
\mathrm{Tr}(M^\top M \, \mathrm{Cov}(g \mid m))$ almost surely. -/
theorem condExp_norm_toEuclideanLin_sub_condExp_sq {d : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P]
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M) (hM_memLp : MemLp M 4 P)
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg_meas : Measurable g)
    {G : ℝ} (hg_bdd : ∀ ω, ‖g ω‖ ≤ G) :
    P[fun ω' ↦ ‖(M ω').toEuclideanLin (g ω' - P[g | m] ω')‖ ^ 2 | m] =ᵐ[P]
      fun ω ↦ ((M ω)ᵀ * M ω * ProbabilityTheory.condCovMatrix P m g g ω).trace := by
  let r : Ω → EuclideanSpace ℝ (Fin d) := fun ω' ↦ g ω' - P[g | m] ω'
  have hg_memLp4 : MemLp g 4 P :=
    MemLp.of_bound hg_meas.aestronglyMeasurable G (Eventually.of_forall hg_bdd)
  have hr_coord4 : ∀ i : Fin d, MemLp (fun ω' ↦ r ω' i) 4 P := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hg_memLp4.sub (hg_memLp4.condExp (by norm_num)))
  have hM_entry4 := memLp_matrix_entry_of_memLp (measurable_mono_dom hM hm) hM_memLp
  have hMtM_eq : ∀ i j : Fin d,
      (fun ω' ↦ ((M ω')ᵀ * M ω') i j) = fun ω' ↦ ∑ k : Fin d, M ω' k i * M ω' k j :=
    fun i j ↦ funext fun ω' ↦ by simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hrr_memLp2 : ∀ i j : Fin d, MemLp (fun ω' ↦ r ω' i * r ω' j) 2 P :=
    fun i j ↦ (hr_coord4 i).mul (hr_coord4 j)
  have hcoord_ae := condExp_proj_ae_eq (m := m) (hg_memLp4.integrable (by norm_num))
  let term : Fin d × Fin d → Ω → ℝ := fun p ω' ↦ ((M ω')ᵀ * M ω') p.1 p.2 * (r ω' p.1 * r ω' p.2)
  have hterm_int : ∀ p : Fin d × Fin d, Integrable (term p) P := fun p ↦
    (hMtM_eq p.1 p.2 ▸ memLp_finsetSum Finset.univ fun k _ ↦
      (hM_entry4 k p.1).mul (r := 2) (hM_entry4 k p.2)).integrable_mul (hrr_memLp2 p.1 p.2)
  have hterm_ce : ∀ p : Fin d × Fin d, P[term p | m] =ᵐ[P]
      fun ω ↦ ((M ω)ᵀ * M ω) p.1 p.2 * ProbabilityTheory.condCovMatrix P m g g ω p.1 p.2 := by
    intro ⟨i, j⟩
    have hcov_eq : P[fun ω' ↦ r ω' i * r ω' j | m] =ᵐ[P]
        fun ω ↦ ProbabilityTheory.condCovMatrix P m g g ω i j :=
      (condExp_congr_ae (by filter_upwards [hcoord_ae i, hcoord_ae j] with ω' hi hj
                            simp only [r, PiLp.sub_apply, hi, hj]))
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
        (hMtM_eq i j ▸ Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_matrix_entry hM k i).mul (measurable_matrix_entry hM k j)).stronglyMeasurable
        (hterm_int (i, j)) ((hrr_memLp2 i j).integrable one_le_two), hcov_eq] with ω hp hc
    change P[(fun ω' ↦ ((M ω')ᵀ * M ω') i j) * fun ω' ↦ r ω' i * r ω' j | m] ω = _
    rw [hp, Pi.mul_apply, hc]
  filter_upwards [condExp_finsetSum (μ := P) (m := m) (fun p _ ↦ hterm_int p),
    ae_all_iff.mpr hterm_ce] with ω hω_sum hω_term
  rw [show (fun ω' ↦ ‖(M ω').toEuclideanLin (r ω')‖ ^ 2) = ∑ p : Fin d × Fin d, term p from
      funext fun ω' ↦ by simp only [Finset.sum_apply, Fintype.sum_prod_type, term]
                         exact norm_toEuclideanLin_sq_eq_sum_transpose_mul (M ω') (r ω'),
    hω_sum, trace_mul_symm_eq_sum ((M ω)ᵀ * M ω) _
      (ProbabilityTheory.condCovMatrix_transpose P m g g ω)]
  simp only [Finset.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hω_term (i, j)

/-- Conditional bias-variance decomposition for `geoClipForward`:
$\mathbb{E}[\|M(g - a)\|^2 \mid m] = \mathrm{Tr}(M^\top M \, \mathrm{Cov}(g \mid m)) +
\|M(\mathbb{E}[g \mid m] - a)\|^2$ almost surely. -/
theorem condExp_norm_geoClipForward_sq_eq {d : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P]
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M) (hM_memLp : MemLp M 4 P)
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha : Measurable[m] a) (ha_memLp : MemLp a 8 P)
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg_meas : Measurable g)
    {G : ℝ} (hg_bdd : ∀ ω, ‖g ω‖ ≤ G) :
    P[fun ω' ↦ ‖geoClipForward (M ω') (a ω') (g ω')‖ ^ 2 | m] =ᵐ[P]
      fun ω ↦ ((M ω)ᵀ * M ω * ProbabilityTheory.condCovMatrix P m g g ω).trace +
        ‖(M ω).toEuclideanLin (P[g | m] ω - a ω)‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : Ω → E := fun ω' ↦ (M ω').toEuclideanLin (g ω' - P[g | m] ω')
  let v : Ω → E := fun ω' ↦ (M ω').toEuclideanLin (P[g | m] ω' - a ω')
  have hM_meas := measurable_mono_dom hM hm
  have hce_meas : Measurable (P[g | m]) :=
    measurable_mono_dom stronglyMeasurable_condExp.measurable hm
  have hg_memLp4 : MemLp g 4 P :=
    MemLp.of_bound hg_meas.aestronglyMeasurable G (Eventually.of_forall hg_bdd)
  have hce_memLp4 : MemLp (P[g | m]) 4 P := hg_memLp4.condExp (by norm_num)
  have hu_memLp2 : MemLp u 2 P := memLp_toEuclideanLin_of_memLp_four
    hM_meas hM_memLp (hg_meas.sub hce_meas) (hg_memLp4.sub hce_memLp4)
  have hv_memLp2 : MemLp v 2 P := memLp_toEuclideanLin_of_memLp_four hM_meas hM_memLp
    (hce_meas.sub (measurable_mono_dom ha hm))
    (hce_memLp4.sub (ha_memLp.mono_exponent (p := 4) (by norm_num)))
  have hu_sq_int : Integrable (fun ω' ↦ ‖u ω'‖ ^ 2) P := hu_memLp2.norm.integrable_sq
  have hv_sq_int : Integrable (fun ω' ↦ ‖v ω'‖ ^ 2) P := hv_memLp2.norm.integrable_sq
  have huv_int : Integrable (fun ω' ↦ ⟪v ω', u ω'⟫) P :=
    integrable_inner_of_memLp_two hv_memLp2 hu_memLp2
  have hv_sm : StronglyMeasurable[m] v :=
    (measurable_matrix_toEuclideanLin hM
      (stronglyMeasurable_condExp.measurable.sub ha)).stronglyMeasurable
  have hu_ce_zero : P[u | m] =ᵐ[P] 0 := by
    have hM_entry4 := memLp_matrix_entry_of_memLp hM_meas hM_memLp
    have hr_coord2 : ∀ i : Fin d, MemLp (fun ω' ↦ g ω' i - P[g | m] ω' i) 2 P := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        ((hg_memLp4.sub hce_memLp4).mono_exponent (p := 2) (by norm_num))
    have hr_ce_zero : ∀ i : Fin d, P[fun ω' ↦ g ω' i - P[g | m] ω' i | m] =ᵐ[P] 0 := fun i ↦ by
      have hproj := condExp_proj_ae_eq (m := m) (hg_memLp4.integrable (by norm_num)) i
      have hsub := condExp_sub
        (f := fun ω' ↦ g ω' i) (g := fun ω' ↦ P[g | m] ω' i)
        (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg_memLp4).integrable (by norm_num))
        (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hce_memLp4).integrable (by norm_num)) m
      filter_upwards [condExp_congr_ae (m := m) hproj, hsub] with ω' hc hs
      change P[(fun ω' ↦ g ω' i) - (fun ω' ↦ P[g | m] ω' i) | m] ω' = 0
      rw [hs, Pi.sub_apply, hc,
        condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
    have hu_coord_ce : ∀ k : Fin d, P[fun ω' ↦ u ω' k | m] =ᵐ[P] 0 := fun k ↦ by
      have hk_int : ∀ i : Fin d, Integrable (fun ω' ↦ M ω' k i * (g ω' i - P[g | m] ω' i)) P :=
        fun i ↦ ((hM_entry4 k i).mono_exponent (p := 2) (by norm_num)).integrable_mul
          (hr_coord2 i)
      have hki_sm : ∀ i : Fin d, StronglyMeasurable[m] (fun ω' ↦ M ω' k i) :=
        fun i ↦ (measurable_matrix_entry hM k i).stronglyMeasurable
      filter_upwards [condExp_finsetSum (μ := P) (m := m) (fun i _ ↦ hk_int i),
        ae_all_iff.mpr fun i ↦ condExp_mul_of_stronglyMeasurable_left (m := m)
          (hki_sm i) (hk_int i) ((hr_coord2 i).integrable one_le_two),
        ae_all_iff.mpr hr_ce_zero] with ω' hs hp hz
      rw [show (fun ω' ↦ u ω' k) = ∑ i : Fin d, fun ω' ↦ M ω' k i * (g ω' i - P[g | m] ω' i) from
          funext fun ω' ↦ by simp [u, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct],
        hs]; simp only [Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change P[(fun ω' ↦ M ω' k i) * fun ω' ↦ g ω' i - P[g | m] ω' i | m] ω' = 0
      rw [hp i, Pi.mul_apply, hz i, Pi.zero_apply, mul_zero]
    filter_upwards [ae_all_iff.mpr (condExp_proj_ae_eq (m := m) (hu_memLp2.integrable one_le_two)),
      ae_all_iff.mpr hu_coord_ce] with ω' hp hz
    ext k; exact (hp k).trans (hz k)
  have hv_ce : P[fun ω' ↦ ‖v ω'‖ ^ 2 | m] = fun ω' ↦ ‖v ω'‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm (hv_sm.norm.pow 2) hv_sq_int
  filter_upwards [condExp_add (hu_sq_int.add (huv_int.const_mul 2)) hv_sq_int m,
    condExp_add hu_sq_int (huv_int.const_mul 2) m, condExp_smul (2 : ℝ) (fun ω' ↦ ⟪v ω', u ω'⟫) m,
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
      hv_sm huv_int (hu_memLp2.integrable one_le_two),
    condExp_norm_toEuclideanLin_sub_condExp_sq hm hM hM_memLp hg_meas hg_bdd,
    hu_ce_zero] with ω h1 h2 hs hp ht hz
  have hs' : P[fun ω' ↦ 2 * ⟪v ω', u ω'⟫ | m] ω = 2 * P[fun ω' ↦ ⟪v ω', u ω'⟫ | m] ω := hs
  rw [show (fun ω' ↦ ‖geoClipForward (M ω') (a ω') (g ω')‖ ^ 2) =
      ((fun ω' ↦ ‖u ω'‖ ^ 2) + fun ω' ↦ 2 * ⟪v ω', u ω'⟫) + fun ω' ↦ ‖v ω'‖ ^ 2 from
      funext fun ω' ↦ by
        rw [show geoClipForward (M ω') (a ω') (g ω') = u ω' + v ω' by
          rw [geoClipForward_apply, ← map_add, sub_add_sub_cancel]]
        simp only [Pi.add_apply, norm_add_sq_real, real_inner_comm],
    h1, Pi.add_apply, h2, Pi.add_apply, hs']
  change _ + 2 * P[fun ω ↦ (innerSL ℝ (v ω)) (u ω) | m] ω + _ = _
  rw [hp, hz, Pi.zero_apply, map_zero, mul_zero, add_zero, ht, hv_ce]

/-- Conditional Markov clipping-probability bound for an adapted transformation `M` centered at
the conditional mean $\mathbb{E}[g \mid m]$:
$\Pr(\|M(g - \mathbb{E}[g \mid m])\| > 1 \mid m) \leq
\mathrm{Tr}(M^\top M \, \mathrm{Cov}(g \mid m))$ almost surely. -/
theorem prob_clip_le_trace_condCov {d : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable[m] M) (hM_memLp : MemLp M 4 P)
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg_meas : Measurable g)
    {G : ℝ} (hg_bdd : ∀ ω, ‖g ω‖ ≤ G) :
    P[Set.indicator {ω | 1 < ‖(M ω).toEuclideanLin (g ω - P[g | m] ω)‖} (1 : Ω → ℝ) | m] ≤ᵐ[P]
      fun ω ↦ ((M ω)ᵀ * M ω * ProbabilityTheory.condCovMatrix P m g g ω).trace := by
  have hM_meas := measurable_mono_dom hM hm
  have hce_meas : Measurable (P[g | m]) :=
    measurable_mono_dom stronglyMeasurable_condExp.measurable hm
  have hu_meas := measurable_matrix_toEuclideanLin hM_meas (hg_meas.sub hce_meas)
  have hg_memLp4 : MemLp g 4 P :=
    MemLp.of_bound hg_meas.aestronglyMeasurable G (Eventually.of_forall hg_bdd)
  have hu_sq_int : Integrable (fun ω ↦ ‖(M ω).toEuclideanLin (g ω - P[g | m] ω)‖ ^ 2) P :=
    (memLp_toEuclideanLin_of_memLp_four hM_meas hM_memLp (hg_meas.sub hce_meas)
      (hg_memLp4.sub (hg_memLp4.condExp (by norm_num)))).norm.integrable_sq
  have hu_markov :
      P[Set.indicator {ω | 1 < ‖(M ω).toEuclideanLin (g ω - P[g | m] ω)‖} (1 : Ω → ℝ) | m] ≤ᵐ[P]
        P[fun ω ↦ ‖(M ω).toEuclideanLin (g ω - P[g | m] ω)‖ ^ 2 | m] :=
    condExp_mono
      ((integrable_const (1 : ℝ)).indicator (measurableSet_lt measurable_const hu_meas.norm))
      hu_sq_int (Eventually.of_forall fun ω ↦ by
        by_cases hω : 1 < ‖(M ω).toEuclideanLin (g ω - P[g | m] ω)‖
        · rw [Set.indicator_of_mem hω, Pi.one_apply]; nlinarith
        · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _)
  filter_upwards [hu_markov,
    condExp_norm_toEuclideanLin_sub_condExp_sq hm hM hM_memLp hg_meas hg_bdd] with ω h1 h2
  exact h1.trans_eq h2

/-! ### 3. Conditional Gaussian Noise Moments and Orthogonality -/

private lemma integrable_mul_indep_of_measurable {Ω : Type*} {m m₂ : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m₂] g) (hind : Indep m₂ m P)
    (hf_int : Integrable f P) (hg_int : Integrable g P) : Integrable (fun ω ↦ f ω * g ω) P :=
  ProbabilityTheory.IndepFun.integrable_mul
    (ProbabilityTheory.Indep.symm
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hf.comap_le)
        hg.comap_le)) hf_int hg_int

private lemma integrable_inner_indep_noise {d : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable[m] v) (hv_memLp : MemLp v 2 P)
    {M_inv : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM_inv : Measurable[m] M_inv) (hM_inv_memLp : MemLp M_inv 2 P)
    {noise : Ω → EuclideanSpace ℝ (Fin d)} (hnoise_meas : Measurable noise)
    (hnoise_law : HasLaw noise (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : Indep (MeasurableSpace.comap noise inferInstance) m P) :
    Integrable (fun ω ↦ ⟪v ω, (M_inv ω).toEuclideanLin (noise ω)⟫) P :=
  (integrable_mul_indep_of_measurable ((measurable_norm_of hv).mul (measurable_norm_matrix hM_inv))
    (continuous_norm.measurable.comp (Measurable.of_comap_le le_rfl)) hnoise_indep
    (hv_memLp.norm.integrable_mul hM_inv_memLp.norm)
    ((hnoise_law.memLp IsGaussian.memLp_two_id).integrable one_le_two).norm).mono'
    (continuous_inner.measurable.comp ((measurable_mono_dom hv hm).prodMk
      (measurable_matrix_toEuclideanLin (measurable_mono_dom hM_inv hm)
        hnoise_meas))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le _ _) (norm_nonneg _)).trans_eq
          (mul_assoc _ _ _).symm))

private lemma integrable_norm_sq_indep_noise {d : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} {σ : ℝ}
    {M_inv : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM_inv : Measurable[m] M_inv) (hM_inv_memLp : MemLp M_inv 2 P)
    {noise : Ω → EuclideanSpace ℝ (Fin d)} (hnoise_meas : Measurable noise)
    (hnoise_law : HasLaw noise (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : Indep (MeasurableSpace.comap noise inferInstance) m P) :
    Integrable (fun ω ↦ ‖(M_inv ω).toEuclideanLin (noise ω)‖ ^ 2) P :=
  (integrable_mul_indep_of_measurable ((measurable_norm_matrix hM_inv).pow_const 2)
    ((continuous_norm.measurable.pow_const 2).comp (Measurable.of_comap_le le_rfl)) hnoise_indep
    hM_inv_memLp.norm.integrable_sq
    (hnoise_law.memLp IsGaussian.memLp_two_id).norm.integrable_sq).mono'
    ((measurable_matrix_toEuclideanLin (measurable_mono_dom hM_inv hm)
      hnoise_meas).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_apply_le _ _) 2)

/-- Conditional orthogonality between an `m`-measurable square-integrable vector `v` and an
independent isotropic Gaussian noise vector mapped by `M_inv`. -/
theorem condExp_inner_toEuclideanLin_noise_eq_zero {d : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable[m] v) (hv_memLp : MemLp v 2 P)
    {M_inv : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM_inv : Measurable[m] M_inv) (hM_inv_memLp : MemLp M_inv 2 P)
    {noise : Ω → EuclideanSpace ℝ (Fin d)} (hnoise_meas : Measurable noise)
    (hnoise_law : HasLaw noise (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : Indep (MeasurableSpace.comap noise inferInstance) m P) :
    P[fun ω ↦ ⟪v ω, (M_inv ω).toEuclideanLin (noise ω)⟫ | m] =ᵐ[P] 0 := by
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm
    (hv.prodMk hM_inv) hnoise_meas hnoise_indep
    (continuous_inner.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_matrix_toEuclideanLin_uncurry.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
    (integrable_inner_indep_noise hm hv hv_memLp hM_inv hM_inv_memLp
      hnoise_meas hnoise_law hnoise_indep)] with ω hω
  refine hω.trans ?_
  rw [hnoise_law.map_eq]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (innerSL ℝ (v ω)).comp (M_inv ω).toEuclideanLin.toContinuousLinearMap
  change ∫ y, L y ∂_ = 0
  rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]

/-- Tower-property extension of conditional noise orthogonality to `(m ⊔ m_idx)`-measurable
vectors `w` when the Gaussian noise is independent of `m ⊔ m_idx`. -/
theorem condExp_inner_toEuclideanLin_noise_eq_zero_of_measurable_sup {d : ℕ} {Ω : Type*}
    {m m_idx : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm : m ≤ mΩ) (hm_idx : m_idx ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ}
    {w : Ω → EuclideanSpace ℝ (Fin d)}
    (hw : Measurable[m ⊔ m_idx] w) (hw_memLp : MemLp w 2 P)
    {M_inv : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM_inv : Measurable[m] M_inv) (hM_inv_memLp : MemLp M_inv 2 P)
    {noise : Ω → EuclideanSpace ℝ (Fin d)} (hnoise_meas : Measurable noise)
    (hnoise_law : HasLaw noise (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : Indep (MeasurableSpace.comap noise inferInstance) (m ⊔ m_idx) P) :
    P[fun ω ↦ ⟪w ω, (M_inv ω).toEuclideanLin (noise ω)⟫ | m] =ᵐ[P] 0 := by
  filter_upwards [condExp_condExp_of_le (le_sup_left : m ≤ m ⊔ m_idx) (sup_le hm hm_idx)
    (μ := P) (f := fun ω ↦ ⟪w ω, (M_inv ω).toEuclideanLin (noise ω)⟫),
    condExp_congr_ae (condExp_inner_toEuclideanLin_noise_eq_zero (sup_le hm hm_idx) hw hw_memLp
      (measurable_mono_dom hM_inv le_sup_left) hM_inv_memLp hnoise_meas hnoise_law hnoise_indep)
      (m := m)] with ω ht hc
  rw [← ht, hc, condExp_zero]

/-- Conditional second moment of transformed isotropic Gaussian noise:
$\mathbb{E}[\|M_{\mathrm{inv}} N\|^2 \mid m] = \sigma^2 \mathrm{Tr}((M^\top M)^{-1})$
almost surely. -/
theorem condExp_norm_toEuclideanLin_noise_sq {d : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ}
    {M M_inv : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM_inv : Measurable[m] M_inv) (hM_inv_memLp : MemLp M_inv 2 P)
    (hM_mul_inv : ∀ ω, M ω * M_inv ω = 1) (hM_inv_mul : ∀ ω, M_inv ω * M ω = 1)
    {noise : Ω → EuclideanSpace ℝ (Fin d)} (hnoise_meas : Measurable noise)
    (hnoise_law : HasLaw noise (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : Indep (MeasurableSpace.comap noise inferInstance) m P) :
    P[fun ω ↦ ‖(M_inv ω).toEuclideanLin (noise ω)‖ ^ 2 | m] =ᵐ[P]
      fun ω ↦ σ ^ 2 * (((M ω)ᵀ * M ω)⁻¹).trace := by
  let μ_N : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm
    hM_inv hnoise_meas hnoise_indep
    ((continuous_norm.measurable.pow_const 2).comp
      measurable_matrix_toEuclideanLin_uncurry).stronglyMeasurable
    (integrable_norm_sq_indep_noise hm hM_inv hM_inv_memLp hnoise_meas hnoise_law
      hnoise_indep)] with ω hω
  refine hω.trans ?_
  rw [hnoise_law.map_eq]
  change ∫ y, ‖(M_inv ω).toEuclideanLin y‖ ^ 2 ∂μ_N = σ ^ 2 * (((M ω)ᵀ * M ω)⁻¹).trace
  have htr : ∫ y, ‖(M_inv ω).toEuclideanLin y‖ ^ 2 ∂μ_N =
      (((M_inv ω)ᵀ * M_inv ω) * TauCeti.covMatrix μ_N).trace := by
    simp_rw [fun y : EuclideanSpace ℝ (Fin d) ↦ show ‖(M_inv ω).toEuclideanLin y‖ ^ 2 =
        ⟪((M_inv ω)ᵀ * M_inv ω).toEuclideanLin (y - ∫ z, z ∂μ_N), y - ∫ z, z ∂μ_N⟫ by
      rw [integral_id_multivariateGaussian, sub_zero, norm_toEuclideanLin_sq_eq_sum_transpose_mul,
        PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      change ∑ j : Fin d, ((M_inv ω)ᵀ * M_inv ω) i j * (y i * y j) =
        y i * ∑ j : Fin d, ((M_inv ω)ᵀ * M_inv ω) i j * y j
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      μ_N IsGaussian.memLp_two_id ((M_inv ω)ᵀ * M_inv ω)
  rw [htr,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 (Matrix.PosSemidef.one.smul (sq_nonneg σ)),
    Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (M_inv ω)ᵀ (M_inv ω),
    ← transpose_mul_self_inv_of_mut_inv (hM_mul_inv ω) (hM_inv_mul ω)]

/-! ### 4. Unbiased Mini-Batch Conditional Gradient and Variance -/

private lemma measurable_gradF_uncurry {d N : ℕ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ k, Measurable (gradF k)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Fin N ↦ gradF p.2 p.1) := by
  intro s hs
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × Fin N ↦ gradF p.2 p.1) ⁻¹' s =
      ⋃ k : Fin N, (gradF k ⁻¹' s) ×ˢ {k} by
    ext ⟨θ, j⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ hkj ▸ hk⟩]
  exact MeasurableSet.iUnion fun k ↦ (hgrad_meas k hs).prod (measurableSet_singleton k)

private lemma measurable_empiricalGrad {d N : ℕ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ k, Measurable (gradF k)) : Measurable (empiricalGrad gradF) :=
  (show empiricalGrad gradF = fun θ ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, gradF k θ from
    funext fun θ ↦ empiricalGrad_apply gradF θ) ▸
    (Finset.measurable_sum Finset.univ fun k _ ↦ hgrad_meas k).const_smul (N : ℝ)⁻¹

/-- Conditional unbiasedness of uniformly sampled per-sample gradients:
$\mathbb{E}[\nabla f_{\mathrm{idx}}(\theta) \mid m] = \nabla f(\theta)$ almost surely. -/
theorem condExp_grad_eq_empiricalGrad {d N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ k, Measurable (gradF k))
    {G : ℝ} (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : Measurable[m] θ)
    {idx : Ω → Fin N} (hidx_meas : Measurable idx)
    (hidx_law : HasLaw idx (ProbabilityTheory.uniformFinMeasure N hN) P)
    (hidx_indep : Indep (MeasurableSpace.comap idx inferInstance) m P) :
    P[fun ω ↦ gradF (idx ω) (θ ω) | m] =ᵐ[P] fun ω ↦ empiricalGrad gradF (θ ω) := by
  have hf_meas := measurable_gradF_uncurry hgrad_meas
  have hint : Integrable (fun ω ↦ gradF (idx ω) (θ ω)) P :=
    (MemLp.of_bound
      (hf_meas.comp ((measurable_mono_dom hθ hm).prodMk hidx_meas)).aestronglyMeasurable G
      (Eventually.of_forall fun ω ↦ hgrad_bound (idx ω) (θ ω))).integrable one_le_two
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hθ hidx_meas
    hidx_indep hf_meas.stronglyMeasurable hint] with ω hω
  rw [hω, hidx_law.map_eq, integral_uniformFinMeasure_grad hN gradF (θ ω)]

/-- Conditional variance bound for uniformly sampled per-sample gradients:
$\mathbb{E}[\|\nabla f_{\mathrm{idx}}(\theta) - \nabla f(\theta)\|^2 \mid m] \leq \sigma_g^2$
almost surely. -/
theorem condExp_norm_grad_sub_empiricalGrad_sq_le {d N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ k, Measurable (gradF k))
    {G σ_g : ℝ} (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    (hgrad_var : ∀ θ,
      (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ≤ σ_g ^ 2)
    {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : Measurable[m] θ)
    {idx : Ω → Fin N} (hidx_meas : Measurable idx)
    (hidx_law : HasLaw idx (ProbabilityTheory.uniformFinMeasure N hN) P)
    (hidx_indep : Indep (MeasurableSpace.comap idx inferInstance) m P) :
    P[fun ω ↦ ‖gradF (idx ω) (θ ω) - empiricalGrad gradF (θ ω)‖ ^ 2 | m] ≤ᵐ[P]
      fun _ ↦ σ_g ^ 2 := by
  let _ : NeZero N := ⟨by omega⟩
  let f : EuclideanSpace ℝ (Fin d) × Fin N → ℝ :=
    fun p ↦ ‖gradF p.2 p.1 - empiricalGrad gradF p.1‖ ^ 2
  have hf_meas : Measurable f := ((measurable_gradF_uncurry hgrad_meas).sub
    ((measurable_empiricalGrad hgrad_meas).comp measurable_fst)).norm.pow_const 2
  have hint : Integrable (fun ω ↦ f (θ ω, idx ω)) P :=
    (MemLp.of_bound
      (hf_meas.comp ((measurable_mono_dom hθ hm).prodMk hidx_meas)).aestronglyMeasurable
      ((2 * G) ^ 2) (Eventually.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply, f]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := hgrad_bound (idx ω) (θ ω)
        have h2 : ‖empiricalGrad gradF (θ ω)‖ ≤ G :=
          norm_empiricalGrad_le fun k ↦ hgrad_bound k (θ ω)
        have h0 : 0 ≤ G := (norm_nonneg _).trans h1
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith)) 2)).integrable one_le_two
  filter_upwards [TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hθ hidx_meas
    hidx_indep hf_meas.stronglyMeasurable hint] with ω hω
  change P[fun ω' ↦ f (θ ω', idx ω') | m] ω ≤ σ_g ^ 2
  rw [hω, hidx_law.map_eq, integral_uniformFinMeasure_grad_sub_sq hN gradF (θ ω)]
  exact hgrad_var (θ ω)

/-- Empirical covariance matrix of per-sample gradients at parameter $\theta$:
$\Sigma(\theta) = \frac{1}{N} \sum_{k=1}^N (\nabla f_k(\theta) - \nabla f(\theta))
(\nabla f_k(\theta) - \nabla f(\theta))^\top$. -/
noncomputable def empiricalCov {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (N : ℝ)⁻¹ • ∑ k : Fin N,
    Matrix.vecMulVec (gradF k θ - empiricalGrad gradF θ).ofLp
      (gradF k θ - empiricalGrad gradF θ).ofLp

theorem empiricalCov_def {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalCov gradF θ =
      (N : ℝ)⁻¹ • ∑ k : Fin N,
        Matrix.vecMulVec (gradF k θ - empiricalGrad gradF θ).ofLp
          (gradF k θ - empiricalGrad gradF θ).ofLp :=
  rfl

@[simp, grind =]
theorem empiricalCov_apply {d N : ℕ}
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    empiricalCov gradF θ i j =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (gradF k θ i - empiricalGrad gradF θ i) * (gradF k θ j - empiricalGrad gradF θ j) := by
  simp [empiricalCov, Matrix.vecMulVec_apply, Matrix.sum_apply, smul_eq_mul]

/-- Conditional covariance matrix of uniformly sampled per-sample gradients equals the empirical
gradient covariance matrix $\Sigma(\theta)$ almost surely. -/
theorem condCovMatrix_grad_ae_eq_empiricalCov {d N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ k, Measurable (gradF k))
    {G : ℝ} (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : Measurable[m] θ)
    {idx : Ω → Fin N} (hidx_meas : Measurable idx)
    (hidx_law : HasLaw idx (ProbabilityTheory.uniformFinMeasure N hN) P)
    (hidx_indep : Indep (MeasurableSpace.comap idx inferInstance) m P) :
    ProbabilityTheory.condCovMatrix P m (fun ω ↦ gradF (idx ω) (θ ω))
      (fun ω ↦ gradF (idx ω) (θ ω)) =ᵐ[P] fun ω ↦ empiricalCov gradF (θ ω) := by
  let _ : NeZero N := ⟨by omega⟩
  let g : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ gradF (idx ω) (θ ω)
  have hg_meas : Measurable g :=
    (measurable_gradF_uncurry hgrad_meas).comp ((measurable_mono_dom hθ hm).prodMk hidx_meas)
  have hg_int : Integrable g P :=
    (MemLp.of_bound hg_meas.aestronglyMeasurable G
      (Eventually.of_forall fun ω ↦ hgrad_bound (idx ω) (θ ω))).integrable one_le_two
  have hmean := condExp_grad_eq_empiricalGrad hN hm hgrad_meas hgrad_bound hθ hidx_meas hidx_law
    hidx_indep
  have hmean_coord : ∀ i : Fin d,
      P[fun z ↦ (g z).ofLp i | m] =ᵐ[P] fun ω ↦ empiricalGrad gradF (θ ω) i := fun i ↦ by
    filter_upwards [condExp_proj_ae_eq (m := m) hg_int i, hmean] with ω hp hm'
    exact hp.symm.trans (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hm')
  have hdiff_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Fin N ↦
      gradF p.2 p.1 - empiricalGrad gradF p.1) :=
    (measurable_gradF_uncurry hgrad_meas).sub ((measurable_empiricalGrad hgrad_meas).comp
      measurable_fst)
  have hentry : ∀ p : Fin d × Fin d,
      (fun ω ↦ ProbabilityTheory.condCovMatrix P m g g ω p.1 p.2) =ᵐ[P]
        fun ω ↦ empiricalCov gradF (θ ω) p.1 p.2 := fun ⟨i, j⟩ ↦ by
    let f_ij : EuclideanSpace ℝ (Fin d) × Fin N → ℝ := fun p ↦
      (gradF p.2 p.1 i - empiricalGrad gradF p.1 i) *
        (gradF p.2 p.1 j - empiricalGrad gradF p.1 j)
    have hf_meas : Measurable f_ij :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hdiff_meas).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hdiff_meas)
    have hint_ij : Integrable (fun ω ↦ f_ij (θ ω, idx ω)) P :=
      (MemLp.of_bound
        (hf_meas.comp ((measurable_mono_dom hθ hm).prodMk hidx_meas)).aestronglyMeasurable
        ((2 * G) ^ 2) (Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, f_ij]
          have h1 := hgrad_bound (idx ω) (θ ω)
          have h2 : ‖empiricalGrad gradF (θ ω)‖ ≤ G :=
            norm_empiricalGrad_le fun k ↦ hgrad_bound k (θ ω)
          have hdiff : ‖gradF (idx ω) (θ ω) - empiricalGrad gradF (θ ω)‖ ≤ 2 * G :=
            (norm_sub_le _ _).trans (by linarith)
          have hi : |gradF (idx ω) (θ ω) i - empiricalGrad gradF (θ ω) i| ≤ 2 * G :=
            (PiLp.norm_apply_le (gradF (idx ω) (θ ω) - empiricalGrad gradF (θ ω)) i).trans hdiff
          have hj : |gradF (idx ω) (θ ω) j - empiricalGrad gradF (θ ω) j| ≤ 2 * G :=
            (PiLp.norm_apply_le (gradF (idx ω) (θ ω) - empiricalGrad gradF (θ ω)) j).trans hdiff
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul hi hj (abs_nonneg _)
            (by linarith [norm_nonneg (gradF (idx ω) (θ ω))]))).integrable one_le_two
    have hce_congr : P[fun ω' ↦ ((g ω').ofLp i - P[fun z ↦ (g z).ofLp i | m] ω') *
        ((g ω').ofLp j - P[fun z ↦ (g z).ofLp j | m] ω') | m] =ᵐ[P]
        P[fun ω' ↦ f_ij (θ ω', idx ω') | m] :=
      condExp_congr_ae (by
        filter_upwards [hmean_coord i, hmean_coord j] with ω' hi hj
        simp only [f_ij, g, hi, hj])
    filter_upwards [hce_congr,
      TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hθ hidx_meas hidx_indep
        hf_meas.stronglyMeasurable hint_ij] with ω hc hi
    rw [ProbabilityTheory.condCovMatrix_apply, hc, hi, hidx_law.map_eq,
      integral_uniformFinMeasure N hN, empiricalCov_apply]
  filter_upwards [ae_all_iff.mpr hentry] with ω hω
  ext i j
  exact hω (i, j)

/-! ### 5. Convergence Theorem for GeoClip (Theorem 1) -/

private lemma integrable_empiricalLoss_of_memLp {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hf_smooth : TauCeti.HasLipschitzGrad L (empiricalLoss f) (empiricalGrad gradF))
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ empiricalLoss f (X ω)) P := by
  refine (((integrable_const (|empiricalLoss f 0|)).add
    ((hX.integrable one_le_two).norm.const_mul ‖empiricalGrad gradF 0‖)).add
    ((hX.norm.integrable_sq).const_mul (L / 2))).mono'
    (hf_smooth.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hf_smooth.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (empiricalGrad gradF 0) (X ω)
  have htri : |empiricalLoss f (X ω)| ≤
      |empiricalLoss f (X ω) - empiricalLoss f 0 - ⟪empiricalGrad gradF 0, X ω⟫| +
        (|empiricalLoss f 0| + |⟪empiricalGrad gradF 0, X ω⟫|) := by
    calc |empiricalLoss f (X ω)|
        = |(empiricalLoss f (X ω) - empiricalLoss f 0 - ⟪empiricalGrad gradF 0, X ω⟫) +
            (empiricalLoss f 0 + ⟪empiricalGrad gradF 0, X ω⟫)| := by ring_nf
      _ ≤ |empiricalLoss f (X ω) - empiricalLoss f 0 - ⟪empiricalGrad gradF 0, X ω⟫| +
            |empiricalLoss f 0 + ⟪empiricalGrad gradF 0, X ω⟫| := abs_add_le _ _
      _ ≤ |empiricalLoss f (X ω) - empiricalLoss f 0 - ⟪empiricalGrad gradF 0, X ω⟫| +
            (|empiricalLoss f 0| + |⟪empiricalGrad gradF 0, X ω⟫|) :=
          add_le_add_right (abs_add_le _ _) _
  dsimp only [Pi.add_apply] at *
  linarith

private lemma memLp_traj_theta {d N : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {σ η : ℝ} (ℱ : Filtration ℕ mΩ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (M M_inv : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Ω → Fin N)
    (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hθ₀ : ∀ ω, θ 0 ω = θ₀) (hθ_meas : ∀ t, Measurable[ℱ t] (θ t))
    (hM_meas : ∀ t, Measurable[ℱ t] (M t)) (hM_inv_meas : ∀ t, Measurable[ℱ t] (M_inv t))
    (ha_meas : ∀ t, Measurable[ℱ t] (a t)) (hgrad_meas : ∀ k, Measurable (gradF k))
    (hidx_meas : ∀ t, Measurable (idx t)) (hnoise_meas : ∀ t, Measurable (noise t))
    (hM_inv_memLp : ∀ t, MemLp (M_inv t) 2 P) (ha_memLp : ∀ t, MemLp (a t) 8 P)
    (hnoise_law : ∀ t, HasLaw (noise t) (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : ∀ t, Indep (MeasurableSpace.comap (noise t) inferInstance)
      (ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance) P)
    (hstep : ∀ t ω, θ (t + 1) ω =
      geoClipStep η (M_inv t ω) (M t ω) (a t ω) (gradF (idx t ω) (θ t ω)) (noise t ω) (θ t ω)) :
    ∀ t : ℕ, MemLp (θ t) 2 P := by
  intro t; induction t with
  | zero => rw [show θ 0 = fun _ ↦ θ₀ from funext hθ₀]; exact memLp_const θ₀
  | succ t ih =>
    have hMinvt_meas := measurable_mono_dom (hM_inv_meas t) (ℱ.le t)
    have hterm1 := memLp_toEuclideanLin_of_memLp_two_of_bound hMinvt_meas (hM_inv_memLp t)
      (measurable_clipUnit.comp (measurable_matrix_toEuclideanLin
        (measurable_mono_dom (hM_meas t) (ℱ.le t))
        (((measurable_gradF_uncurry hgrad_meas).comp
          ((measurable_mono_dom (hθ_meas t) (ℱ.le t)).prodMk (hidx_meas t))).sub
          (measurable_mono_dom (ha_meas t) (ℱ.le t)))))
      (fun _ ↦ norm_clipUnit_le_one _)
    have hterm2 : MemLp (fun ω ↦ (M_inv t ω).toEuclideanLin (noise t ω)) 2 P :=
      (memLp_two_iff_integrable_sq_norm
        (measurable_matrix_toEuclideanLin hMinvt_meas (hnoise_meas t)).aestronglyMeasurable).mpr
        (integrable_norm_sq_indep_noise (ℱ.le t) (hM_inv_meas t) (hM_inv_memLp t)
          (hnoise_meas t) (hnoise_law t) (indep_of_indep_of_le_right (hnoise_indep t) le_sup_left))
    rw [show θ (t + 1) = fun ω ↦ θ t ω - η • (((M_inv t ω).toEuclideanLin
        (clipUnit (geoClipForward (M t ω) (a t ω) (gradF (idx t ω) (θ t ω)))) +
        (M_inv t ω).toEuclideanLin (noise t ω)) + a t ω) from funext fun ω ↦ by
      rw [hstep t ω, geoClipStep_apply, geoClipGrad_apply, geoClipNoisy_apply, map_add]]
    exact ih.sub (((hterm1.add hterm2).add
      ((ha_memLp t).mono_exponent (p := 2) (by norm_num))).const_smul η)

private lemma integrable_clip_moments {d N : ℕ} [NeZero N] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G L η : ℝ} (hgrad_meas : ∀ k, Measurable (gradF k))
    (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G) (ℱ : Filtration ℕ mΩ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (M : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Ω → Fin N)
    (hθ_meas : ∀ t, Measurable[ℱ t] (θ t)) (hM_meas : ∀ t, Measurable[ℱ t] (M t))
    (ha_meas : ∀ t, Measurable[ℱ t] (a t)) (hidx_meas : ∀ t, Measurable (idx t))
    (hM_memLp : ∀ t, MemLp (M t) 4 P) (ha_memLp : ∀ t, MemLp (a t) 8 P) (t : ℕ) :
    let g_t : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ gradF (idx t ω) (θ t ω)
    Integrable (fun ω ↦ ‖geoClipForward (M t ω) (a t ω) (g_t ω)‖ ^ 2) P ∧
    Integrable (fun ω ↦ (G + ‖a t ω‖) * ‖geoClipForward (M t ω) (a t ω) (g_t ω)‖ ^ 2) P ∧
    Integrable (fun ω ↦ (G + ‖a t ω‖) ^ 2 * ‖geoClipForward (M t ω) (a t ω) (g_t ω)‖ ^ 2) P ∧
    Integrable (fun ω ↦ betaScale G L η (a t ω) *
      (((M t ω)ᵀ * M t ω * ProbabilityTheory.condCovMatrix P (ℱ t) g_t g_t ω).trace +
        ‖(M t ω).toEuclideanLin (P[g_t | ℱ t] ω - a t ω)‖ ^ 2)) P := by
  intro g_t
  have hat_meas := measurable_mono_dom (ha_meas t) (ℱ.le t)
  have hg_meas : Measurable g_t := (measurable_gradF_uncurry hgrad_meas).comp
    ((measurable_mono_dom (hθ_meas t) (ℱ.le t)).prodMk (hidx_meas t))
  have hfwd_meas := measurable_matrix_toEuclideanLin
    (measurable_mono_dom (hM_meas t) (ℱ.le t)) (hg_meas.sub hat_meas)
  have hG_nn : 0 ≤ G :=
    (norm_nonneg (gradF ⟨0, NeZero.pos N⟩ 0)).trans (hgrad_bound ⟨0, NeZero.pos N⟩ 0)
  have hGa_memLp8 : MemLp (fun ω ↦ G + ‖a t ω‖) 8 P := (memLp_const G).add (ha_memLp t).norm
  have hdiff_sq4 := memLp_sq_of_memLp (p := 8) (q := 4)
    ((MemLp.of_bound hg_meas.aestronglyMeasurable G
      (Eventually.of_forall fun ω ↦ hgrad_bound _ _)).sub (ha_memLp t)).norm
  have hM_sq2 := memLp_sq_of_memLp (p := 4) (q := 2) (hM_memLp t).norm
  have hdom {w : Ω → ℝ} (hw_m : Measurable w) (hw_nn : ∀ ω, 0 ≤ w ω) (hw : MemLp w 4 P) :
      Integrable (fun ω ↦ w ω * ‖geoClipForward (M t ω) (a t ω) (g_t ω)‖ ^ 2) P :=
    ((hw.mul (r := 2) hdiff_sq4).integrable_mul hM_sq2).mono'
      (hw_m.mul (hfwd_meas.norm.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nn ω) (sq_nonneg _)), Pi.mul_apply, Pi.mul_apply,
          mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _)
            ((norm_toEuclideanLin_apply_le (M t ω) _).trans_eq (mul_comm _ _)) 2) (hw_nn ω))
  have hint_sq0 : Integrable (fun ω ↦ ‖geoClipForward (M t ω) (a t ω) (g_t ω)‖ ^ 2) P := by
    simpa only [one_mul] using hdom measurable_const (fun _ ↦ zero_le_one) (memLp_const 1)
  have hint_sq1 := hdom (measurable_const.add hat_meas.norm)
    (fun ω ↦ add_nonneg hG_nn (norm_nonneg _)) (hGa_memLp8.mono_exponent (p := 4) (by norm_num))
  have hint_sq2 := hdom ((measurable_const.add hat_meas.norm).pow_const 2)
    (fun ω ↦ sq_nonneg _) (memLp_sq_of_memLp (p := 8) (q := 4) hGa_memLp8)
  have hint_beta_int : Integrable
      (fun ω ↦ betaScale G L η (a t ω) * ‖geoClipForward (M t ω) (a t ω) (g_t ω)‖ ^ 2) P :=
    ((hint_sq1.const_mul G).add (hint_sq2.const_mul (3 * L * η / 2))).congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [betaScale_apply]; ring)
  have hbeta_sm : StronglyMeasurable[ℱ t] (fun ω ↦ betaScale G L η (a t ω)) := by
    have ha_norm : Measurable[ℱ t] (fun ω ↦ ‖a t ω‖) := measurable_norm_of (ha_meas t)
    have h1 : Measurable[ℱ t] (fun ω ↦ G + ‖a t ω‖) := ha_norm.const_add G
    have h2 : Measurable[ℱ t] (fun ω ↦ G + 3 * L * η / 2 * (G + ‖a t ω‖)) :=
      (h1.const_mul (3 * L * η / 2)).const_add G
    exact (show (fun ω ↦ betaScale G L η (a t ω)) =
      fun ω ↦ (G + ‖a t ω‖) * (G + 3 * L * η / 2 * (G + ‖a t ω‖)) from
      funext fun ω ↦ betaScale_apply G L η (a t ω)) ▸ (h1.mul h2).stronglyMeasurable
  refine ⟨hint_sq0, hint_sq1, hint_sq2,
    (integrable_condExp (m := ℱ t)
      (f := fun ω ↦ betaScale G L η (a t ω) *
        ‖geoClipForward (M t ω) (a t ω) (g_t ω)‖ ^ 2)).congr ?_⟩
  filter_upwards
    [condExp_mul_of_stronglyMeasurable_left hbeta_sm hint_beta_int hint_sq0,
     condExp_norm_geoClipForward_sq_eq (ℱ.le t) (hM_meas t) (hM_memLp t)
      (ha_meas t) (ha_memLp t) hg_meas
      (fun ω ↦ hgrad_bound (idx t ω) (θ t ω))] with ω hp ht
  refine hp.trans ?_
  rw [Pi.mul_apply, ht]

private lemma condExp_step_linear_bound {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {L η : ℝ} {L0 gf_g gf_Δ gΔ2 u2 gf_u gΔ_u : Ω → ℝ}
    (hL0_sm : StronglyMeasurable[m] L0) (hL0 : Integrable L0 P)
    (hgf_g : Integrable gf_g P) (hgf_Δ : Integrable gf_Δ P) (hgΔ2 : Integrable gΔ2 P)
    (hu2 : Integrable u2 P) (hgf_u : Integrable gf_u P) (hgΔ_u : Integrable gΔ_u P)
    (hgf_u0 : P[gf_u | m] =ᵐ[P] 0) (hgΔ_u0 : P[gΔ_u | m] =ᵐ[P] 0) :
    P[fun ω ↦ ((L0 ω - η * gf_g ω + η * gf_Δ ω) +
        ((L * η ^ 2 / 2) * gΔ2 ω + (L * η ^ 2 / 2) * u2 ω)) +
        (-(η * gf_u ω) + (L * η ^ 2) * gΔ_u ω) | m] =ᵐ[P]
      fun ω ↦ L0 ω - η * P[gf_g | m] ω + η * P[gf_Δ | m] ω +
        (L * η ^ 2 / 2) * P[gΔ2 | m] ω + (L * η ^ 2 / 2) * P[u2 | m] ω := by
  filter_upwards [condExp_add (((hL0.sub (hgf_g.const_mul η)).add (hgf_Δ.const_mul η)).add
      ((hgΔ2.const_mul (L * η ^ 2 / 2)).add (hu2.const_mul (L * η ^ 2 / 2))))
      ((hgf_u.const_mul η).neg.add (hgΔ_u.const_mul (L * η ^ 2))) m,
    condExp_add ((hL0.sub (hgf_g.const_mul η)).add (hgf_Δ.const_mul η))
      ((hgΔ2.const_mul (L * η ^ 2 / 2)).add (hu2.const_mul (L * η ^ 2 / 2))) m,
    condExp_add (hL0.sub (hgf_g.const_mul η)) (hgf_Δ.const_mul η) m,
    condExp_sub hL0 (hgf_g.const_mul η) m, condExp_smul η gf_g m, condExp_smul η gf_Δ m,
    condExp_add (hgΔ2.const_mul (L * η ^ 2 / 2)) (hu2.const_mul (L * η ^ 2 / 2)) m,
    condExp_smul (L * η ^ 2 / 2) gΔ2 m, condExp_smul (L * η ^ 2 / 2) u2 m,
    condExp_add (hgf_u.const_mul η).neg (hgΔ_u.const_mul (L * η ^ 2)) m,
    condExp_neg (η • gf_u) m, condExp_smul η gf_u m,
    condExp_smul (L * η ^ 2) gΔ_u m, hgf_u0, hgΔ_u0] with
    ω hc12 hc1 hb1a hb1s hsg hsΔ hb2a hsd2 hsu2 hb3a hneg hsu hsd hi1 hi2
  have hsg' : P[fun x ↦ η * gf_g x | m] ω = η * P[gf_g | m] ω := hsg
  have hsΔ' : P[fun x ↦ η * gf_Δ x | m] ω = η * P[gf_Δ | m] ω := hsΔ
  have hsd2' : P[fun x ↦ L * η ^ 2 / 2 * gΔ2 x | m] ω = L * η ^ 2 / 2 * P[gΔ2 | m] ω := hsd2
  have hsu2' : P[fun x ↦ L * η ^ 2 / 2 * u2 x | m] ω = L * η ^ 2 / 2 * P[u2 | m] ω := hsu2
  have hneg' : P[-fun x ↦ η * gf_u x | m] ω = -P[fun x ↦ η * gf_u x | m] ω := hneg
  have hsu' : P[fun x ↦ η * gf_u x | m] ω = η * P[gf_u | m] ω := hsu
  have hsd' : P[fun x ↦ L * η ^ 2 * gΔ_u x | m] ω = L * η ^ 2 * P[gΔ_u | m] ω := hsd
  refine hc12.trans ?_
  rw [Pi.add_apply, hc1, Pi.add_apply,
    show P[(L0 - fun x ↦ η * gf_g x) + fun x ↦ η * gf_Δ x | m] ω =
        L0 ω - η * P[gf_g | m] ω + η * P[gf_Δ | m] ω from by
      rw [hb1a, Pi.add_apply, hb1s, Pi.sub_apply,
        condExp_of_stronglyMeasurable hm hL0_sm hL0, hsg', hsΔ'],
    show P[(fun x ↦ L * η ^ 2 / 2 * gΔ2 x) + fun x ↦ L * η ^ 2 / 2 * u2 x | m] ω =
        (L * η ^ 2 / 2) * P[gΔ2 | m] ω + (L * η ^ 2 / 2) * P[u2 | m] ω from by
      rw [hb2a, Pi.add_apply, hsd2', hsu2'],
    show P[(-fun x ↦ η * gf_u x) + fun x ↦ L * η ^ 2 * gΔ_u x | m] ω = 0 from by
      rw [hb3a, Pi.add_apply, hneg', hsu', hsd', hi1, hi2]; simp, add_zero]
  ring

private lemma integral_five_terms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C D : Ω → ℝ} {c₁ c₂ c₃ c₄ : ℝ}
    (hA : Integrable A P) (hB : Integrable B P) (hC : Integrable C P) (hD : Integrable D P) :
    ∫ ω, (A ω - c₁ * B ω + c₂ + c₃ * C ω + c₄ * D ω) ∂P =
      ∫ ω, A ω ∂P - c₁ * ∫ ω, B ω ∂P + c₂ + c₃ * ∫ ω, C ω ∂P + c₄ * ∫ ω, D ω ∂P := by
  have h1 := integral_add
    (((hA.sub (hB.const_mul c₁)).add (integrable_const c₂)).add (hC.const_mul c₃))
    (hD.const_mul c₄)
  have h2 := integral_add
    ((hA.sub (hB.const_mul c₁)).add (integrable_const c₂)) (hC.const_mul c₃)
  have h3 := integral_add (hA.sub (hB.const_mul c₁)) (integrable_const c₂)
  have h4 := integral_sub hA (hB.const_mul c₁)
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]

private lemma step_algebra_aux {L η G σ_g σ na gf2 Δ1 Δ2 res tr_inv Q cov_bias : ℝ}
    (hη : 0 < η) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (h1 : Δ1 ≤ (G + na) * Q) (h2 : Δ2 ≤ (G + na) ^ 2 * Q)
    (hvar : res ≤ σ_g ^ 2) (hQ : Q = cov_bias) :
    L - η * gf2 + η * (G * Δ1) + (L * η ^ 2 / 2) * (3 * (res + gf2 + Δ2)) +
        (L * η ^ 2 / 2) * (σ ^ 2 * tr_inv) ≤
      L - (η - 3 * L * η ^ 2 / 2) * gf2 + (3 * L * η ^ 2 / 2) * σ_g ^ 2 +
        (L * η ^ 2 * σ ^ 2 / 2) * tr_inv +
        η * ((G + na) * (G + 3 * L * η / 2 * (G + na)) * cov_bias) := by
  have h1' : η * (G * Δ1) ≤ η * (G * ((G + na) * Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hG) hη.le
  have h2' : (L * η ^ 2 / 2) * (3 * (res + gf2 + Δ2)) ≤
      (L * η ^ 2 / 2) * (3 * (σ_g ^ 2 + gf2 + (G + na) ^ 2 * Q)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcomb : η * (G * ((G + na) * Q)) +
      (L * η ^ 2 / 2) * (3 * ((G + na) ^ 2 * Q)) =
      η * ((G + na) * (G + 3 * L * η / 2 * (G + na)) * cov_bias) := by rw [hQ]; ring
  linarith

private lemma integral_loss_step_le {d N : ℕ} [NeZero N]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L G σ_g σ η : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L (empiricalLoss f) (empiricalGrad gradF))
    (hgrad_meas : ∀ k, Measurable (gradF k)) (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    (hgrad_var : ∀ θ, (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ≤ σ_g ^ 2)
    (hη_pos : 0 < η) (ℱ : Filtration ℕ mΩ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (M M_inv : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Ω → Fin N)
    (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hθ_meas : ∀ t, Measurable[ℱ t] (θ t)) (hθ_memLp : ∀ t, MemLp (θ t) 2 P)
    (hM_meas : ∀ t, Measurable[ℱ t] (M t)) (hM_inv_meas : ∀ t, Measurable[ℱ t] (M_inv t))
    (ha_meas : ∀ t, Measurable[ℱ t] (a t)) (hidx_meas : ∀ t, Measurable (idx t))
    (hnoise_meas : ∀ t, Measurable (noise t))
    (hM_mul_inv : ∀ t ω, M t ω * M_inv t ω = 1) (hM_inv_mul : ∀ t ω, M_inv t ω * M t ω = 1)
    (hM_memLp : ∀ t, MemLp (M t) 4 P) (hM_inv_memLp : ∀ t, MemLp (M_inv t) 2 P)
    (ha_memLp : ∀ t, MemLp (a t) 8 P)
    (hidx_law : ∀ t, HasLaw (idx t) (ProbabilityTheory.uniformFinMeasure N NeZero.one_le) P)
    (hidx_indep : ∀ t, Indep (MeasurableSpace.comap (idx t) inferInstance) (ℱ t) P)
    (hnoise_law : ∀ t, HasLaw (noise t) (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : ∀ t, Indep (MeasurableSpace.comap (noise t) inferInstance)
      (ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance) P)
    (hstep : ∀ t ω, θ (t + 1) ω =
      geoClipStep η (M_inv t ω) (M t ω) (a t ω) (gradF (idx t ω) (θ t ω)) (noise t ω) (θ t ω))
    (t : ℕ) :
    (η - 3 * L * η ^ 2 / 2) * ∫ ω, ‖empiricalGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
      (∫ ω, empiricalLoss f (θ t ω) ∂P - ∫ ω, empiricalLoss f (θ (t + 1) ω) ∂P) +
        (3 * L * η ^ 2 / 2) * σ_g ^ 2 +
        (L * η ^ 2 * σ ^ 2 / 2) * ∫ ω, (((M t ω)ᵀ * M t ω)⁻¹).trace ∂P +
        η * ∫ ω, betaScale G L η (a t ω) *
          (((M t ω)ᵀ * M t ω *
            ProbabilityTheory.condCovMatrix P (ℱ t)
              (fun ω' ↦ gradF (idx t ω') (θ t ω'))
              (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω).trace +
            ‖(M t ω).toEuclideanLin
              (P[fun ω' ↦ gradF (idx t ω') (θ t ω') | ℱ t] ω - a t ω)‖ ^ 2) ∂P := by
  let E := EuclideanSpace ℝ (Fin d)
  let g_t : Ω → E := fun ω ↦ gradF (idx t ω) (θ t ω)
  let Δ_t : Ω → E := fun ω ↦ clipDistortion (M t ω) (a t ω) (g_t ω)
  let u_t : Ω → E := fun ω ↦ (M_inv t ω).toEuclideanLin (noise t ω)
  let gf_t : Ω → E := fun ω ↦ empiricalGrad gradF (θ t ω)
  have hg_meas : Measurable g_t := (measurable_gradF_uncurry hgrad_meas).comp
    ((measurable_mono_dom (hθ_meas t) (ℱ.le t)).prodMk (hidx_meas t))
  have hgf_meas_F : Measurable[ℱ t] gf_t := hf_smooth.continuous_grad.measurable.comp (hθ_meas t)
  have hG_nn : 0 ≤ G :=
    (norm_nonneg (gradF ⟨0, NeZero.pos N⟩ 0)).trans (hgrad_bound ⟨0, NeZero.pos N⟩ 0)
  have hgf_bdd : ∀ ω, ‖gf_t ω‖ ≤ G := fun ω ↦ norm_empiricalGrad_le fun k ↦ hgrad_bound k (θ t ω)
  have hgf_memLp2 : MemLp gf_t 2 P := MemLp.of_bound
    (measurable_mono_dom hgf_meas_F (ℱ.le t)).aestronglyMeasurable G (Eventually.of_forall hgf_bdd)
  have hg_memLp2 : MemLp g_t 2 P :=
    MemLp.of_bound hg_meas.aestronglyMeasurable G (Eventually.of_forall fun ω ↦ hgrad_bound _ _)
  obtain ⟨hint_fwd0, hint_fwd1, hint_fwd2, hint_beta⟩ := integrable_clip_moments hgrad_meas
    hgrad_bound ℱ θ M a idx hθ_meas hM_meas ha_meas hidx_meas hM_memLp ha_memLp t
  have hg_sup : Measurable[ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance] g_t :=
    (measurable_gradF_uncurry hgrad_meas).comp ((measurable_mono_dom (hθ_meas t) le_sup_left).prodMk
      (measurable_mono_dom (Measurable.of_comap_le le_rfl) le_sup_right))
  have hΔ_sup : Measurable[ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance] Δ_t := by
    have hdiff := hg_sup.sub (measurable_mono_dom (ha_meas t) le_sup_left)
    have hlin := @measurable_matrix_toEuclideanLin d Ω
      (ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance) _
      (measurable_mono_dom (hM_meas t) le_sup_left) _ hdiff
    have hmax : Measurable[ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance]
        (fun ω ↦ max ‖(M t ω).toEuclideanLin ((g_t - a t) ω)‖ 1) :=
      (continuous_id.max continuous_const).measurable.comp (measurable_norm_of hlin)
    exact (hmax.inv.smul hdiff).sub hdiff
  have hΔ_memLp2 : MemLp Δ_t 2 P :=
    ((memLp_const G).add ((ha_memLp t).mono_exponent (p := 2) (by norm_num)).norm).mono'
      (measurable_mono_dom hΔ_sup (sup_le (ℱ.le t) (hidx_meas t).comap_le)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦
        norm_clipDistortion_le (M t ω) (a t ω) (g_t ω) (hgrad_bound _ _))
  have h_int_loss (s : ℕ) := integrable_empiricalLoss_of_memLp hf_smooth (hθ_memLp s)
  have hnoise_ind_F := indep_of_indep_of_le_right (hnoise_indep t) (le_sup_left (a := ℱ t))
  have hint_gf_g := integrable_inner_of_memLp_two hgf_memLp2 hg_memLp2
  have hint_gf_Δ := integrable_inner_of_memLp_two hgf_memLp2 hΔ_memLp2
  have hint_gΔ_sq := (hg_memLp2.add hΔ_memLp2).norm.integrable_sq
  have hint_u_sq := integrable_norm_sq_indep_noise (ℱ.le t) (hM_inv_meas t) (hM_inv_memLp t)
    (hnoise_meas t) (hnoise_law t) hnoise_ind_F
  have hint_gf_u := integrable_inner_indep_noise (ℱ.le t) hgf_meas_F hgf_memLp2
    (hM_inv_meas t) (hM_inv_memLp t) (hnoise_meas t) (hnoise_law t) hnoise_ind_F
  have hint_gΔ_u := integrable_inner_indep_noise (sup_le (ℱ.le t) (hidx_meas t).comap_le)
    (hg_sup.add hΔ_sup) (hg_memLp2.add hΔ_memLp2)
    (measurable_mono_dom (hM_inv_meas t) le_sup_left) (hM_inv_memLp t)
    (hnoise_meas t) (hnoise_law t) (hnoise_indep t)
  have hint_res := (hg_memLp2.sub hgf_memLp2).norm.integrable_sq
  have hint_gf2 := hgf_memLp2.norm.integrable_sq
  have hint_Δ2 := hΔ_memLp2.norm.integrable_sq
  have hce_le : P[fun ω ↦ empiricalLoss f (θ (t + 1) ω) | ℱ t] ≤ᵐ[P] fun ω ↦
      empiricalLoss f (θ t ω) - (η - 3 * L * η ^ 2 / 2) * ‖gf_t ω‖ ^ 2 +
        (3 * L * η ^ 2 / 2) * σ_g ^ 2 +
        (L * η ^ 2 * σ ^ 2 / 2) * (((M t ω)ᵀ * M t ω)⁻¹).trace +
        η * (betaScale G L η (a t ω) *
          (((M t ω)ᵀ * M t ω * ProbabilityTheory.condCovMatrix P (ℱ t) g_t g_t ω).trace +
            ‖(M t ω).toEuclideanLin (P[g_t | ℱ t] ω - a t ω)‖ ^ 2)) := by
    filter_upwards [condExp_mono (h_int_loss (t + 1))
        (((((h_int_loss t).sub (hint_gf_g.const_mul η)).add (hint_gf_Δ.neg.const_mul η)).add
          ((hint_gΔ_sq.const_mul (L * η ^ 2 / 2)).add
            (hint_u_sq.const_mul (L * η ^ 2 / 2)))).add
          ((hint_gf_u.const_mul η).neg.add (hint_gΔ_u.const_mul (L * η ^ 2))))
        (Eventually.of_forall fun ω ↦ by
          have hdesc := hf_smooth.apply_le_add_inner_add_div_norm_sq (θ t ω) (θ (t + 1) ω)
          rw [show θ (t + 1) ω - θ t ω = -(η • (g_t ω + Δ_t ω + u_t ω)) by
            rw [hstep t ω, geoClipStep_apply,
              geoClipGrad_eq_add_clipDistortion_add (hM_inv_mul t ω)]; abel] at hdesc
          have hlin : ⟪gf_t ω, -(η • (g_t ω + Δ_t ω + u_t ω))⟫ =
              -η * ⟪gf_t ω, g_t ω⟫ + η * (-⟪gf_t ω, Δ_t ω⟫) - η * ⟪gf_t ω, u_t ω⟫ := by
            rw [inner_neg_right, real_inner_smul_right, inner_add_right, inner_add_right]; ring
          have hquad : ‖-(η • (g_t ω + Δ_t ω + u_t ω))‖ ^ 2 =
              η ^ 2 * (‖g_t ω + Δ_t ω‖ ^ 2 + 2 * ⟪g_t ω + Δ_t ω, u_t ω⟫ + ‖u_t ω‖ ^ 2) := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow, norm_add_sq_real]
          rw [hlin, hquad, show L / 2 *
              (η ^ 2 * (‖g_t ω + Δ_t ω‖ ^ 2 + 2 * ⟪g_t ω + Δ_t ω, u_t ω⟫ + ‖u_t ω‖ ^ 2)) =
              (L * η ^ 2 / 2) * ‖g_t ω + Δ_t ω‖ ^ 2 + (L * η ^ 2 / 2) * ‖u_t ω‖ ^ 2 +
                (L * η ^ 2) * ⟪g_t ω + Δ_t ω, u_t ω⟫ by ring] at hdesc
          simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at *
          linarith) (m := ℱ t),
      condExp_step_linear_bound (ℱ.le t)
        (hf_smooth.continuous.comp_stronglyMeasurable (hθ_meas t).stronglyMeasurable)
        (h_int_loss t) hint_gf_g hint_gf_Δ.neg hint_gΔ_sq hint_u_sq hint_gf_u hint_gΔ_u
        (condExp_inner_toEuclideanLin_noise_eq_zero (ℱ.le t) hgf_meas_F hgf_memLp2
          (hM_inv_meas t) (hM_inv_memLp t) (hnoise_meas t) (hnoise_law t) hnoise_ind_F)
        (condExp_inner_toEuclideanLin_noise_eq_zero_of_measurable_sup (ℱ.le t)
          (hidx_meas t).comap_le (hg_sup.add hΔ_sup) (hg_memLp2.add hΔ_memLp2)
          (hM_inv_meas t) (hM_inv_memLp t) (hnoise_meas t) (hnoise_law t) (hnoise_indep t)),
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
        hgf_meas_F.stronglyMeasurable hint_gf_g (hg_memLp2.integrable one_le_two),
      condExp_grad_eq_empiricalGrad NeZero.one_le (ℱ.le t) hgrad_meas hgrad_bound
        (hθ_meas t) (hidx_meas t) (hidx_law t) (hidx_indep t),
      condExp_mono hint_gf_Δ.neg ((hΔ_memLp2.integrable one_le_two).norm.const_mul G)
        (Eventually.of_forall fun ω ↦ (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hgf_bdd ω) (norm_nonneg _)))) (m := ℱ t),
      condExp_smul G (fun ω ↦ ‖Δ_t ω‖) (ℱ t),
      condExp_mono hint_gΔ_sq (((hint_res.add hint_gf2).add hint_Δ2).const_mul 3)
        (Eventually.of_forall fun ω ↦ by
          have htri : ‖g_t ω + Δ_t ω‖ ≤ ‖g_t ω - gf_t ω‖ + ‖gf_t ω‖ + ‖Δ_t ω‖ := by
            rw [show g_t ω + Δ_t ω = (g_t ω - gf_t ω) + gf_t ω + Δ_t ω by abel]
            exact (norm_add_le ((g_t ω - gf_t ω) + gf_t ω) (Δ_t ω)).trans
              (add_le_add_left (norm_add_le (g_t ω - gf_t ω) (gf_t ω)) ‖Δ_t ω‖)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          dsimp only [Pi.add_apply, Pi.sub_apply] at *
          nlinarith [sq_nonneg (‖g_t ω - gf_t ω‖ - ‖gf_t ω‖),
            sq_nonneg (‖gf_t ω‖ - ‖Δ_t ω‖), sq_nonneg (‖Δ_t ω‖ - ‖g_t ω - gf_t ω‖)]) (m := ℱ t),
      condExp_smul (3 : ℝ) (fun ω ↦ (‖g_t ω - gf_t ω‖ ^ 2 + ‖gf_t ω‖ ^ 2) + ‖Δ_t ω‖ ^ 2) (ℱ t),
      condExp_add (hint_res.add hint_gf2) hint_Δ2 (ℱ t), condExp_add hint_res hint_gf2 (ℱ t),
      condExp_norm_toEuclideanLin_noise_sq (ℱ.le t) (hM_inv_meas t) (hM_inv_memLp t)
        (hM_mul_inv t) (hM_inv_mul t) (hnoise_meas t) (hnoise_law t) hnoise_ind_F,
      condExp_norm_grad_sub_empiricalGrad_sq_le NeZero.one_le (ℱ.le t) hgrad_meas hgrad_bound
        hgrad_var (hθ_meas t) (hidx_meas t) (hidx_law t) (hidx_indep t),
      condExp_norm_clipDistortion_le (ℱ.le t) (hM_meas t) (ha_meas t) hg_meas
        (fun ω ↦ hgrad_bound (idx t ω) (θ t ω)) hint_fwd0 hint_fwd1,
      condExp_norm_clipDistortion_sq_le (ℱ.le t) (hM_meas t) (ha_meas t) hg_meas
        (fun ω ↦ hgrad_bound (idx t ω) (θ t ω)) hint_fwd0 hint_fwd2,
      condExp_norm_geoClipForward_sq_eq (ℱ.le t) (hM_meas t) (hM_memLp t)
        (ha_meas t) (ha_memLp t) hg_meas (fun ω ↦ hgrad_bound (idx t ω) (θ t ω))] with
      ω hmono hcs h1a h1b h2a h2b h4m h4s h4a1 h4a2 h6 h7 h8 h9 h10
    have hm' := hmono.trans_eq hcs
    change P[fun ω' ↦ ⟪gf_t ω', g_t ω'⟫ | ℱ t] ω = ⟪gf_t ω, P[g_t | ℱ t] ω⟫ at h1a
    rw [h1a, h1b, real_inner_self_eq_norm_sq, h6] at hm'
    have hm0 : P[fun ω ↦ ‖g_t ω + Δ_t ω‖ ^ 2 | ℱ t] ω ≤
        P[(3 : ℝ) • fun ω ↦ (‖g_t ω - gf_t ω‖ ^ 2 + ‖gf_t ω‖ ^ 2) + ‖Δ_t ω‖ ^ 2 | ℱ t] ω := h4m
    rw [h4s, Pi.smul_apply, smul_eq_mul] at hm0
    change P[fun ω ↦ ‖g_t ω + Δ_t ω‖ ^ 2 | ℱ t] ω ≤
        3 * P[((fun x ↦ ‖(g_t - gf_t) x‖ ^ 2) + fun x ↦ ‖gf_t x‖ ^ 2) +
          fun x ↦ ‖Δ_t x‖ ^ 2 | ℱ t] ω at hm0
    have hgf2_ce : P[fun x ↦ ‖gf_t x‖ ^ 2 | ℱ t] = fun x ↦ ‖gf_t x‖ ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le t) (hgf_meas_F.stronglyMeasurable.norm.pow 2) hint_gf2
    rw [h4a1, Pi.add_apply, h4a2, Pi.add_apply, hgf2_ce] at hm0
    have h2' : P[-fun ω ↦ ⟪gf_t ω, Δ_t ω⟫ | ℱ t] ω ≤ G * P[fun ω ↦ ‖Δ_t ω‖ | ℱ t] ω := by
      simpa only [Pi.smul_apply, smul_eq_mul] using h2a.trans_eq h2b
    dsimp only [gf_t, Δ_t, g_t, Pi.sub_apply] at *
    simp only [Pi.add_apply] at hm'
    have hstep_alg := step_algebra_aux (σ := σ) (gf2 := ‖empiricalGrad gradF (θ t ω)‖ ^ 2)
      (tr_inv := (((M t ω)ᵀ * M t ω)⁻¹).trace) hη_pos hf_smooth.nonneg hG_nn h8 h9 h7 h10
    rw [← betaScale_apply] at hstep_alg
    linarith [mul_le_mul_of_nonneg_left h2' hη_pos.le,
      mul_le_mul_of_nonneg_left hm0
        (div_nonneg (mul_nonneg hf_smooth.nonneg (sq_nonneg η)) zero_le_two)]
  have hint_trace : Integrable (fun ω ↦ (((M t ω)ᵀ * M t ω)⁻¹).trace) P := by
    simp_rw [fun ω ↦ show (((M t ω)ᵀ * M t ω)⁻¹).trace =
        ∑ i : Fin d, ∑ j : Fin d, M_inv t ω i j ^ 2 by
      rw [transpose_mul_self_inv_of_mut_inv (hM_mul_inv t ω) (hM_inv_mul t ω)]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (memLp_matrix_entry_of_memLp (measurable_mono_dom (hM_inv_meas t) (ℱ.le t))
        (hM_inv_memLp t) i j).integrable_sq
  have hint_mono := integral_mono_ae integrable_condExp
    (((((h_int_loss t).sub (hint_gf2.const_mul (η - 3 * L * η ^ 2 / 2))).add
      (integrable_const _)).add (hint_trace.const_mul (L * η ^ 2 * σ ^ 2 / 2))).add
      (hint_beta.const_mul η)) hce_le
  simp only [Pi.add_apply, Pi.sub_apply] at hint_mono
  rw [integral_condExp (ℱ.le t), integral_five_terms (h_int_loss t) hint_gf2 hint_trace hint_beta]
    at hint_mono; dsimp only [gf_t, g_t] at hint_mono; linarith

private lemma div_quad_noise (x L η σ T : ℝ) (hT : (T : ℝ) ≠ 0) (hη : η ≠ 0) :
    ((L * η ^ 2 * σ ^ 2 / 2) * x) / ((T : ℝ) * (η - 3 * L * η ^ 2 / 2)) =
      ((L * η * σ ^ 2) / ((T : ℝ) * (2 - 3 * L * η))) * x := by
  rw [show η - 3 * L * η ^ 2 / 2 = η * (2 - 3 * L * η) / 2 by ring]; field_simp [hT, hη]

private lemma div_quad_clip (x L η T : ℝ) (hT : (T : ℝ) ≠ 0) (hη : η ≠ 0) :
    (η * x) / ((T : ℝ) * (η - 3 * L * η ^ 2 / 2)) =
      (2 / ((T : ℝ) * (2 - 3 * L * η))) * x := by
  rw [show η - 3 * L * η ^ 2 / 2 = η * (2 - 3 * L * η) / 2 by ring]; field_simp [hT, hη]

/-- **Theorem 1 (Convergence of GeoClip, Eq. 6)**: for an $L$-smooth empirical loss with bounded
per-sample gradients ($\|\nabla f_k(\theta)\| \leq G$) and bounded gradient variance
($\mathbb{E}_k[\|\nabla f_k(\theta) - \nabla f(\theta)\|^2] \leq \sigma_g^2$), step size
$0 < \eta < \frac{2}{3L}$, and adapted GeoClip trajectory processes, the average expected squared
gradient norm over $T \geq 1$ iterations satisfies the decomposition into optimization gap,
gradient variance, noise injection, and clipping error. -/
theorem thm_convergence {d N T : ℕ} [NeZero N] (hT : 0 < T)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ θStar : EuclideanSpace ℝ (Fin d)} {L G σ_g σ η : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L (empiricalLoss f) (empiricalGrad gradF))
    (hgrad_meas : ∀ k, Measurable (gradF k)) (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    (hgrad_var : ∀ θ, (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ≤ σ_g ^ 2)
    (hθStar : IsMinOn (empiricalLoss f) Set.univ θStar)
    (hη_pos : 0 < η) (hη_lt : 3 * L * η < 2) (ℱ : Filtration ℕ mΩ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (M M_inv : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Ω → Fin N)
    (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθ₀ : ∀ ω, θ 0 ω = θ₀)
    (hθ_meas : ∀ t, Measurable[ℱ t] (θ t)) (hM_meas : ∀ t, Measurable[ℱ t] (M t))
    (hM_inv_meas : ∀ t, Measurable[ℱ t] (M_inv t)) (ha_meas : ∀ t, Measurable[ℱ t] (a t))
    (hidx_meas : ∀ t, Measurable (idx t)) (hnoise_meas : ∀ t, Measurable (noise t))
    (hM_mul_inv : ∀ t ω, M t ω * M_inv t ω = 1) (hM_inv_mul : ∀ t ω, M_inv t ω * M t ω = 1)
    (hM_memLp : ∀ t, MemLp (M t) 4 P) (hM_inv_memLp : ∀ t, MemLp (M_inv t) 2 P)
    (ha_memLp : ∀ t, MemLp (a t) 8 P)
    (hidx_law : ∀ t, HasLaw (idx t) (ProbabilityTheory.uniformFinMeasure N NeZero.one_le) P)
    (hidx_indep : ∀ t, Indep (MeasurableSpace.comap (idx t) inferInstance) (ℱ t) P)
    (hnoise_law : ∀ t, HasLaw (noise t) (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : ∀ t, Indep (MeasurableSpace.comap (noise t) inferInstance)
      (ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance) P)
    (hstep : ∀ t ω, θ (t + 1) ω =
      geoClipStep η (M_inv t ω) (M t ω) (a t ω) (gradF (idx t ω) (θ t ω)) (noise t ω) (θ t ω)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖empiricalGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
      (empiricalLoss f θ₀ - empiricalLoss f θStar) / ((T : ℝ) * (η - 3 * L * η ^ 2 / 2)) +
      ((3 * L * η) / (2 - 3 * L * η)) * σ_g ^ 2 +
      ((L * η * σ ^ 2) / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T, ∫ ω, (((M t ω)ᵀ * M t ω)⁻¹).trace ∂P +
      (2 / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T,
          ∫ ω, betaScale G L η (a t ω) *
            (((M t ω)ᵀ * M t ω *
              ProbabilityTheory.condCovMatrix P (ℱ t)
                (fun ω' ↦ gradF (idx t ω') (θ t ω'))
                (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω).trace +
              ‖(M t ω).toEuclideanLin
                (P[fun ω' ↦ gradF (idx t ω') (θ t ω') | ℱ t] ω - a t ω)‖ ^ 2) ∂P := by
  have hθ_memLp := memLp_traj_theta ℱ θ M M_inv a idx noise hθ₀ hθ_meas hM_meas hM_inv_meas
    ha_meas hgrad_meas hidx_meas hnoise_meas hM_inv_memLp ha_memLp hnoise_law hnoise_indep hstep
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
    integral_loss_step_le hf_smooth hgrad_meas hgrad_bound hgrad_var hη_pos ℱ θ M M_inv a idx
      noise hθ_meas hθ_memLp hM_meas hM_inv_meas ha_meas hidx_meas hnoise_meas hM_mul_inv
      hM_inv_mul hM_memLp hM_inv_memLp ha_memLp hidx_law hidx_indep hnoise_law hnoise_indep hstep t
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun t ↦ ∫ ω, empiricalLoss f (θ t ω) ∂P) T,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hloss_0 : ∫ ω, empiricalLoss f (θ 0 ω) ∂P = empiricalLoss f θ₀ := by
    simp_rw [hθ₀]; rw [integral_const, probReal_univ, one_smul]
  have hloss_T : empiricalLoss f θStar ≤ ∫ ω, empiricalLoss f (θ T ω) ∂P := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const _) (integrable_empiricalLoss_of_memLp hf_smooth (hθ_memLp T))
        fun ω ↦ hθStar (Set.mem_univ (θ T ω))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hquad_eq : η - 3 * L * η ^ 2 / 2 = η * (2 - 3 * L * η) / 2 := by ring
  have hquad_pos : 0 < η - 3 * L * η ^ 2 / 2 := by
    rw [hquad_eq]; have := sub_pos.mpr hη_lt; positivity
  have hdiv := div_le_div_of_nonneg_right (by linarith [hsum, hloss_0, hloss_T] :
      (η - 3 * L * η ^ 2 / 2) * ∑ t ∈ Finset.range T, ∫ ω, ‖empiricalGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
        (empiricalLoss f θ₀ - empiricalLoss f θStar) +
          (T : ℝ) * ((3 * L * η ^ 2 / 2) * σ_g ^ 2) +
          (L * η ^ 2 * σ ^ 2 / 2) * ∑ t ∈ Finset.range T, ∫ ω, (((M t ω)ᵀ * M t ω)⁻¹).trace ∂P +
          η * ∑ t ∈ Finset.range T, ∫ ω, betaScale G L η (a t ω) *
            (((M t ω)ᵀ * M t ω * ProbabilityTheory.condCovMatrix P (ℱ t)
              (fun ω' ↦ gradF (idx t ω') (θ t ω')) (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω).trace +
              ‖(M t ω).toEuclideanLin
                (P[fun ω' ↦ gradF (idx t ω') (θ t ω') | ℱ t] ω - a t ω)‖ ^ 2) ∂P)
    (mul_pos hquad_pos hT_pos).le
  rw [mul_div_mul_left _ _ hquad_pos.ne', div_eq_mul_inv, mul_comm _ (T : ℝ)⁻¹,
    mul_comm (η - 3 * L * η ^ 2 / 2) (T : ℝ), add_div, add_div, add_div,
    div_quad_noise _ L η σ T hT_pos.ne' hη_pos.ne', div_quad_clip _ L η T hT_pos.ne' hη_pos.ne',
    show ((T : ℝ) * ((3 * L * η ^ 2 / 2) * σ_g ^ 2)) / ((T : ℝ) * (η - 3 * L * η ^ 2 / 2)) =
      ((3 * L * η) / (2 - 3 * L * η)) * σ_g ^ 2 by
      rw [hquad_eq]; field_simp [hT_pos.ne', hη_pos.ne']] at hdiv
  exact hdiv

/-- Corollary of `thm_convergence` stated with the step-size condition `η < 2 / (3 * L)` for
`0 < L`. -/
theorem thm_convergence_of_lt_div {d N T : ℕ} [NeZero N] (hT : 0 < T)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ θStar : EuclideanSpace ℝ (Fin d)} {L G σ_g σ η : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L (empiricalLoss f) (empiricalGrad gradF))
    (hgrad_meas : ∀ k, Measurable (gradF k)) (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    (hgrad_var : ∀ θ, (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ≤ σ_g ^ 2)
    (hθStar : IsMinOn (empiricalLoss f) Set.univ θStar)
    (hL : 0 < L) (hη_pos : 0 < η) (hη_lt : η < 2 / (3 * L)) (ℱ : Filtration ℕ mΩ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (M M_inv : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Ω → Fin N)
    (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθ₀ : ∀ ω, θ 0 ω = θ₀)
    (hθ_meas : ∀ t, Measurable[ℱ t] (θ t)) (hM_meas : ∀ t, Measurable[ℱ t] (M t))
    (hM_inv_meas : ∀ t, Measurable[ℱ t] (M_inv t)) (ha_meas : ∀ t, Measurable[ℱ t] (a t))
    (hidx_meas : ∀ t, Measurable (idx t)) (hnoise_meas : ∀ t, Measurable (noise t))
    (hM_mul_inv : ∀ t ω, M t ω * M_inv t ω = 1) (hM_inv_mul : ∀ t ω, M_inv t ω * M t ω = 1)
    (hM_memLp : ∀ t, MemLp (M t) 4 P) (hM_inv_memLp : ∀ t, MemLp (M_inv t) 2 P)
    (ha_memLp : ∀ t, MemLp (a t) 8 P)
    (hidx_law : ∀ t, HasLaw (idx t) (ProbabilityTheory.uniformFinMeasure N NeZero.one_le) P)
    (hidx_indep : ∀ t, Indep (MeasurableSpace.comap (idx t) inferInstance) (ℱ t) P)
    (hnoise_law : ∀ t, HasLaw (noise t) (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : ∀ t, Indep (MeasurableSpace.comap (noise t) inferInstance)
      (ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance) P)
    (hstep : ∀ t ω, θ (t + 1) ω =
      geoClipStep η (M_inv t ω) (M t ω) (a t ω) (gradF (idx t ω) (θ t ω)) (noise t ω) (θ t ω)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖empiricalGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
      (empiricalLoss f θ₀ - empiricalLoss f θStar) / ((T : ℝ) * (η - 3 * L * η ^ 2 / 2)) +
      ((3 * L * η) / (2 - 3 * L * η)) * σ_g ^ 2 +
      ((L * η * σ ^ 2) / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T, ∫ ω, (((M t ω)ᵀ * M t ω)⁻¹).trace ∂P +
      (2 / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T,
          ∫ ω, betaScale G L η (a t ω) *
            (((M t ω)ᵀ * M t ω *
              ProbabilityTheory.condCovMatrix P (ℱ t)
                (fun ω' ↦ gradF (idx t ω') (θ t ω'))
                (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω).trace +
              ‖(M t ω).toEuclideanLin
                (P[fun ω' ↦ gradF (idx t ω') (θ t ω') | ℱ t] ω - a t ω)‖ ^ 2) ∂P :=
  thm_convergence hT hf_smooth hgrad_meas hgrad_bound hgrad_var hθStar hη_pos
    (by have := (lt_div_iff₀ (by positivity : 0 < 3 * L)).mp hη_lt; linarith)
    ℱ θ M M_inv a idx noise hθ₀ hθ_meas hM_meas hM_inv_meas ha_meas hidx_meas hnoise_meas
    hM_mul_inv hM_inv_mul hM_memLp hM_inv_memLp ha_memLp hidx_law hidx_indep hnoise_law
    hnoise_indep hstep

/-- Specialization of Theorem 1 under the conditional-mean anchor
$a_t = \mathbb{E}[g_t \mid \mathcal{F}_t]$ and optimal clipping transformation
$M_t = M_t^*(\gamma, \Sigma_t)$ (Section 2.2): the bias term vanishes, the clipping trace equals
$\gamma$, $\beta(a_t) \leq 2 G^2 (1 + 3 L \eta)$, and the noise trace equals
$(\sum_{i=1}^d \sqrt{\lambda_{t,i}})^2 / \gamma$. -/
theorem thm_convergence_with_optimalTransform {d N T : ℕ} [NeZero d] [NeZero N] (hT : 0 < T)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ₀ θStar : EuclideanSpace ℝ (Fin d)} {L G σ_g σ η γ : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L (empiricalLoss f) (empiricalGrad gradF))
    (hgrad_meas : ∀ k, Measurable (gradF k)) (hgrad_bound : ∀ k θ, ‖gradF k θ‖ ≤ G)
    (hgrad_var : ∀ θ, (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradF k θ - empiricalGrad gradF θ‖ ^ 2 ≤ σ_g ^ 2)
    (hθStar : IsMinOn (empiricalLoss f) Set.univ θStar)
    (hη_pos : 0 < η) (hη_lt : 3 * L * η < 2) (hγ : 0 < γ) (ℱ : Filtration ℕ mΩ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (M M_inv : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (idx : ℕ → Ω → Fin N)
    (noise : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (lam : ℕ → Ω → Fin d → ℝ) (U : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hθ₀ : ∀ ω, θ 0 ω = θ₀) (hθ_meas : ∀ t, Measurable[ℱ t] (θ t))
    (hM_meas : ∀ t, Measurable[ℱ t] (M t)) (hM_inv_meas : ∀ t, Measurable[ℱ t] (M_inv t))
    (ha_meas : ∀ t, Measurable[ℱ t] (a t))
    (hM_mul_inv : ∀ t ω, M t ω * M_inv t ω = 1) (hM_inv_mul : ∀ t ω, M_inv t ω * M t ω = 1)
    (hU_orth : ∀ t, ∀ᵐ ω ∂P, U t ω ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hcov_posDef : ∀ t, ∀ᵐ ω ∂P,
      (ProbabilityTheory.condCovMatrix P (ℱ t)
        (fun ω' ↦ gradF (idx t ω') (θ t ω'))
        (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω).PosDef)
    (hcov_decomp : ∀ t, ∀ᵐ ω ∂P,
      ProbabilityTheory.condCovMatrix P (ℱ t)
        (fun ω' ↦ gradF (idx t ω') (θ t ω'))
        (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω =
        U t ω * Matrix.diagonal (lam t ω) * (U t ω)ᵀ)
    (ha_eq : ∀ t, a t =ᵐ[P] P[fun ω' ↦ gradF (idx t ω') (θ t ω') | ℱ t])
    (hM_eq : ∀ t, ∀ᵐ ω ∂P, M t ω = optimalTransform γ (lam t ω) (U t ω))
    (hM_inv_eq : ∀ t, ∀ᵐ ω ∂P, M_inv t ω = optimalTransformInv γ (lam t ω) (U t ω))
    (hM_memLp : ∀ t, MemLp (M t) 4 P) (hM_inv_memLp : ∀ t, MemLp (M_inv t) 2 P)
    (hidx_meas : ∀ t, Measurable (idx t)) (hnoise_meas : ∀ t, Measurable (noise t))
    (hidx_law : ∀ t, HasLaw (idx t) (ProbabilityTheory.uniformFinMeasure N NeZero.one_le) P)
    (hidx_indep : ∀ t, Indep (MeasurableSpace.comap (idx t) inferInstance) (ℱ t) P)
    (hnoise_law : ∀ t, HasLaw (noise t) (ProbabilityTheory.multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hnoise_indep : ∀ t, Indep (MeasurableSpace.comap (noise t) inferInstance)
      (ℱ t ⊔ MeasurableSpace.comap (idx t) inferInstance) P)
    (hstep : ∀ t ω, θ (t + 1) ω =
      geoClipStep η (M_inv t ω) (M t ω) (a t ω) (gradF (idx t ω) (θ t ω)) (noise t ω) (θ t ω)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖empiricalGrad gradF (θ t ω)‖ ^ 2 ∂P ≤
      (empiricalLoss f θ₀ - empiricalLoss f θStar) / ((T : ℝ) * (η - 3 * L * η ^ 2 / 2)) +
      ((3 * L * η) / (2 - 3 * L * η)) * σ_g ^ 2 +
      ((L * η * σ ^ 2) / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T, ∫ ω, ((∑ i : Fin d, Real.sqrt (lam t ω i)) ^ 2 / γ) ∂P +
      (4 * G ^ 2 * (1 + 3 * L * η) * γ) / (2 - 3 * L * η) := by
  have ha_memLp : ∀ t, MemLp (a t) 8 P := fun t ↦
    ((MemLp.of_bound ((measurable_gradF_uncurry hgrad_meas).comp
      ((measurable_mono_dom (hθ_meas t) (ℱ.le t)).prodMk (hidx_meas t))).aestronglyMeasurable G
      (Eventually.of_forall fun ω' ↦ hgrad_bound _ _)).condExp (by norm_num)).ae_eq (ha_eq t).symm
  have hconv := thm_convergence hT hf_smooth hgrad_meas hgrad_bound hgrad_var hθStar hη_pos hη_lt
    ℱ θ M M_inv a idx noise hθ₀ hθ_meas hM_meas hM_inv_meas ha_meas hidx_meas hnoise_meas
    hM_mul_inv hM_inv_mul hM_memLp hM_inv_memLp ha_memLp hidx_law hidx_indep hnoise_law hnoise_indep
    hstep
  have hG_nn : 0 ≤ G :=
    (norm_nonneg (gradF ⟨0, NeZero.pos N⟩ 0)).trans (hgrad_bound ⟨0, NeZero.pos N⟩ 0)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2_sub_pos : 0 < 2 - 3 * L * η := sub_pos.mpr hη_lt
  have hclip_le : ∀ t : ℕ, ∫ ω, betaScale G L η (a t ω) *
      (((M t ω)ᵀ * M t ω * ProbabilityTheory.condCovMatrix P (ℱ t)
        (fun ω' ↦ gradF (idx t ω') (θ t ω')) (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω).trace +
        ‖(M t ω).toEuclideanLin (P[fun ω' ↦ gradF (idx t ω') (θ t ω') | ℱ t] ω - a t ω)‖ ^ 2) ∂P ≤
      2 * G ^ 2 * (1 + 3 * L * η) * γ := fun t ↦ by
    refine (integral_mono_ae (integrable_clip_moments hgrad_meas hgrad_bound ℱ θ M a idx hθ_meas
        hM_meas ha_meas hidx_meas hM_memLp ha_memLp t).2.2.2 (integrable_const _) ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    filter_upwards [norm_condExp_le (μ := P) (m := ℱ t) (fun ω' ↦ gradF (idx t ω') (θ t ω')),
      condExp_mono ((MemLp.of_bound ((measurable_gradF_uncurry hgrad_meas).comp
        ((measurable_mono_dom (hθ_meas t) (ℱ.le t)).prodMk (hidx_meas t))).aestronglyMeasurable
        G (Eventually.of_forall fun ω' ↦ hgrad_bound _ _) : MemLp _ 2 P).integrable one_le_two).norm
        (integrable_const G) (Eventually.of_forall fun ω' ↦ hgrad_bound (idx t ω') (θ t ω'))
        (m := ℱ t),
      hU_orth t, hcov_posDef t, hcov_decomp t, ha_eq t, hM_eq t] with
      ω hn hm hU hpd hdec ha hM
    rw [show ((M t ω)ᵀ * M t ω * ProbabilityTheory.condCovMatrix P (ℱ t)
          (fun ω' ↦ gradF (idx t ω') (θ t ω'))
          (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω).trace = γ by
        rw [hM]
        exact optimalTransform_constraint_eq hpd hU hdec hγ,
      show ‖(M t ω).toEuclideanLin
          (P[fun ω' ↦ gradF (idx t ω') (θ t ω') | ℱ t] ω - a t ω)‖ ^ 2 = 0 by
        rw [ha, sub_self, map_zero, norm_zero, zero_pow two_ne_zero], add_zero]
    exact mul_le_mul_of_nonneg_right (betaScale_le_of_norm_le hG_nn hf_smooth.nonneg hη_pos.le
      (ha.symm ▸ hn.trans (hm.trans_eq (congrFun (condExp_const (ℱ.le t) G) ω)))) hγ.le
  have hnoise_sum :
      ∑ t ∈ Finset.range T, ∫ ω, (((M t ω)ᵀ * M t ω)⁻¹).trace ∂P =
        ∑ t ∈ Finset.range T, ∫ ω, ((∑ i : Fin d, Real.sqrt (lam t ω i)) ^ 2 / γ) ∂P :=
    Finset.sum_congr rfl fun t _ ↦ integral_congr_ae (by
      filter_upwards [hU_orth t, hcov_posDef t, hcov_decomp t, hM_inv_eq t] with
        ω hU hpd hdec hMinv
      have hlam_pos := eigenvalues_pos_of_decomp hpd hU hdec
      rw [transpose_mul_self_inv_of_mut_inv (hM_mul_inv t ω) (hM_inv_mul t ω), hMinv,
        ← transpose_mul_self_inv_of_mut_inv
          (optimalTransform_mul_inv hU hlam_pos hγ) (optimalTransformInv_mul hU hlam_pos hγ)]
      exact optimalTransform_objective_eq hU hlam_pos hγ)
  rw [hnoise_sum] at hconv
  have hclip_sum :
      (2 / ((T : ℝ) * (2 - 3 * L * η))) *
        ∑ t ∈ Finset.range T,
          ∫ ω, betaScale G L η (a t ω) *
            (((M t ω)ᵀ * M t ω *
              ProbabilityTheory.condCovMatrix P (ℱ t)
                (fun ω' ↦ gradF (idx t ω') (θ t ω'))
                (fun ω' ↦ gradF (idx t ω') (θ t ω')) ω).trace +
              ‖(M t ω).toEuclideanLin
                (P[fun ω' ↦ gradF (idx t ω') (θ t ω') | ℱ t] ω - a t ω)‖ ^ 2) ∂P ≤
      (4 * G ^ 2 * (1 + 3 * L * η) * γ) / (2 - 3 * L * η) := by
    calc (2 / ((T : ℝ) * (2 - 3 * L * η))) * _
      _ ≤ (2 / ((T : ℝ) * (2 - 3 * L * η))) *
            ∑ _t ∈ Finset.range T, (2 * G ^ 2 * (1 + 3 * L * η) * γ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hclip_le t) (by positivity)
      _ = (4 * G ^ 2 * (1 + 3 * L * η) * γ) / (2 - 3 * L * η) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hT_pos.ne', h2_sub_pos.ne']
          ring
  linarith

end Papers.arxiv_2506_06549
