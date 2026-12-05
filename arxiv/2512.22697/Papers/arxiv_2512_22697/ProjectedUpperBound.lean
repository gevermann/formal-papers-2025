module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.DecompositionAndAlignment

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Upper Bound on Projected Mean Square Error

This module proves the bias-variance decomposition of the projected mean square error
$\mathbb{E}\|\Pi_{\mathrm{row}}(\widehat{\beta} - \beta^*)\|_2^2$, the aligned and unconditional
Procrustes spectral weighting-bias bounds, the subspace-embedding characterization of the restricted
eigenvalue condition, the variance bound, and the main nonasymptotic projected mean square error
upper bound for canonical correlation regression (with a joint non-vacuity witness) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.projected_mse_decomposition_general_mean`,
  `Papers.arxiv_2512_22697.projected_mse_decomposition`: conditional-mean and zero-mean bias-
  variance bounds on $\mathbb{E}\|\Pi_{\mathrm{row}}(\widehat{\beta} - \beta^*)\|_2^2$.
* `Papers.arxiv_2512_22697.weighting_bias_bound_direct`,
  `Papers.arxiv_2512_22697.weighting_bias_bound_aligned`,
  `Papers.arxiv_2512_22697.weighting_bias_bound_procrustes`: direct, aligned-gauge, and
  Procrustes-aligned spectral bounds on $\|\Delta_* - \Delta(A_L, A_R)\|_2$.
* `Papers.arxiv_2512_22697.restricted_eigenvalue_interpretation`,
  `Papers.arxiv_2512_22697.weightedCorr_singularValue_bounds`,
  `Papers.arxiv_2512_22697.variance_bound_of_restricted_eigenvalue`: restricted-eigenvalue
  subspace-embedding equivalences and variance sum bounds.
* `Papers.arxiv_2512_22697.projectedMSEBound`,
  `Papers.arxiv_2512_22697.projected_mse_upper_bound_general_mean`,
  `Papers.arxiv_2512_22697.projected_mse_upper_bound`,
  `Papers.arxiv_2512_22697.projected_mse_upper_bound_of_restricted_eigenvalue`,
  `Papers.arxiv_2512_22697.projected_mse_upper_bound_nonvacuous`: main upper bound on projected
  mean square error and intended-domain joint non-vacuity witness.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, Section `\label{sec:theory}` (`4_upper.tex`, §4.3) and
Appendix (`A_proofs.tex`, §A.4):
* Lemma (`A_proofs.tex:128-188`): `projected_mse_decomposition_general_mean`,
  `projected_mse_decomposition`.
* Lemma (`A_proofs.tex:192-211`): `weighting_bias_bound_direct`, `weighting_bias_bound_aligned`,
  `weighting_bias_bound_procrustes`.
* Remark (`A_proofs.tex:249-269`): `restricted_eigenvalue_interpretation`.
* Lemma (`A_proofs.tex:272-292`): `weightedCorr_singularValue_bounds`,
  `variance_bound_of_restricted_eigenvalue`.
* Theorem `\label{thm:pub}` (`4_upper.tex:63-72`): `projected_mse_upper_bound_general_mean`,
  `projected_mse_upper_bound`, `projected_mse_upper_bound_of_restricted_eigenvalue`.
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

/-! ### Private Euclidean, Matrix, and L2 Helpers -/

private theorem mul_toEuclideanLin_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private theorem sub_toEuclideanLin_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by ext i; simp
private theorem orthogonalGroup_transpose_mul_self {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ
private theorem orthogonalGroup_mul_transpose_self {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
private theorem orthogonalGroup_isOrthonormalCols {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Q.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (orthogonalGroup_transpose_mul_self hQ)
private theorem orthogonalGroup_transpose_isOrthonormalCols {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Qᵀ.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (by simpa using orthogonalGroup_mul_transpose_self hQ)
private theorem isOrthonormalCols_mul {m r s : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin s) ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    (U * V).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul]
  calc Vᵀ * Uᵀ * (U * V) = Vᵀ * (Uᵀ * U) * V := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one,
                  Matrix.isOrthonormalCols_iff.mp hV]
private theorem spectralNorm_mul_transpose_le_one {m r k : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin m) (Fin k) ℝ} (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    Matrix.spectralNorm (Uᵀ * V) ≤ 1 := by
  refine (Matrix.spectralNorm_mul_le _ _).trans ?_; rw [Matrix.spectralNorm_transpose]
  exact (mul_le_mul hU.spectralNorm_le_one hV.spectralNorm_le_one
    (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
private theorem spectralNorm_diagonal_le {r : ℕ} (d : Fin r → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ i, |d i| ≤ M) : Matrix.spectralNorm (Matrix.diagonal d) ≤ M := by
  refine (Matrix.spectralNorm_le_iff hM).mpr fun v ↦ ?_
  have hsq : ‖(Matrix.diagonal d).toEuclideanLin v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show ((Matrix.diagonal d).toEuclideanLin v).ofLp i = d i * v.ofLp i from
      Matrix.mulVec_diagonal d v.ofLp i, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      mul_pow, ← sq_abs (d i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hle i) 2) (sq_nonneg _)
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hM (norm_nonneg v)) (by simpa only [sq] using hsq)
private theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  linarith [norm_add_sq_real x y, norm_sub_sq_real x y, sq_nonneg ‖x - y‖]

private theorem memLp_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω by
      ext ω; exact Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω by
      ext ω; exact Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum := integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω by
        ext ω; exact Finset.sum_insert ha,
      integral_add (f := f a) (g := fun ω ↦ ∑ i ∈ s, f i ω)
        (hf a (Finset.mem_insert_self a s)) hsum,
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private theorem integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω ↦ f ω * g ω) P := by
  rw [show (fun ω ↦ f ω * g ω) =
    fun ω ↦ (1 / 2 : ℝ) * ((f ω + g ω) ^ 2 - f ω ^ 2 - g ω ^ 2) by ext ω; ring]
  exact (((hf.add hg).integrable_sq.sub hf.integrable_sq).sub hg.integrable_sq).const_mul (1 / 2)

/-! ### 1. Projected MSE Decomposition -/

private theorem integral_affine_sq_and_variance_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r n : ℕ} {ε : Ω → EuclideanSpace ℝ (Fin n)} {σBar : ℝ}
    (hε : IsIndepBoundedDisturbance P ε σBar) (b : EuclideanSpace ℝ (Fin r))
    (M : Matrix (Fin r) (Fin n) ℝ) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ ∫ ω, ε ω j ∂P)
    Integrable (fun ω ↦ ‖b + M.toEuclideanLin (ε ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖M.toEuclideanLin (ε ω)‖ ^ 2) P ∧
      ∫ ω, ‖M.toEuclideanLin (ε ω)‖ ^ 2 ∂P ≤
        σBar ^ 2 * (∑ l : Fin r, ∑ j : Fin n, M l j ^ 2) + ‖M.toEuclideanLin μ‖ ^ 2 := by
  intro μ; obtain ⟨hprob, _, hindep, hL2, hvar_le⟩ := isIndepBoundedDisturbance_iff.mp hε
  have : IsProbabilityMeasure P := hprob
  have hint_aff (c : EuclideanSpace ℝ (Fin r)) :
      Integrable (fun ω ↦ ‖c + M.toEuclideanLin (ε ω)‖ ^ 2) P := by
    rw [show (fun ω ↦ ‖c + M.toEuclideanLin (ε ω)‖ ^ 2) =
      fun ω ↦ ∑ l : Fin r, (c.ofLp l + ∑ j : Fin n, M l j * (ε ω).ofLp j) ^ 2 by
      ext ω; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl]
    exact integrable_finset_sum_real Finset.univ fun l _ ↦
      ((memLp_const (c.ofLp l)).add (memLp_finset_sum_real Finset.univ fun j _ ↦
        (hL2 j).const_mul (M l j))).integrable_sq
  refine ⟨hint_aff b, by simpa only [zero_add] using hint_aff 0, ?_⟩
  let η : Fin n → Ω → ℝ := fun j ω ↦ (ε ω).ofLp j - μ.ofLp j
  have hη_L2 (j : Fin n) : MemLp (η j) 2 P := (hL2 j).sub (memLp_const (μ.ofLp j))
  have hη_int (j : Fin n) : Integrable (η j) P := (hη_L2 j).integrable one_le_two
  have hη_mean (j : Fin n) : ∫ ω, η j ω ∂P = 0 := by
    change ∫ ω, ((ε ω).ofLp j - μ.ofLp j) ∂P = 0
    rw [integral_sub ((hL2 j).integrable one_le_two) (integrable_const _)]; simp [μ, integral_const]
  have hη_cov {i j : Fin n} (hij : i ≠ j) : ∫ ω, η i ω * η j ω ∂P = 0 := by
    have hm := ((hindep.indepFun hij).comp (measurable_id.sub_const _)
      (measurable_id.sub_const _)).integral_mul_eq_mul_integral
      (hη_L2 i).aestronglyMeasurable (hη_L2 j).aestronglyMeasurable
    simp only [Pi.mul_apply, Function.comp_apply, id_eq] at hm
    change ∫ ω, η i ω * η j ω ∂P = (∫ ω, η i ω ∂P) * ∫ ω, η j ω ∂P at hm
    rw [hm, hη_mean i, zero_mul]
  have hη_sq (j : Fin n) : ∫ ω, (η j ω) ^ 2 ∂P ≤ σBar ^ 2 := by
    have hsplit : ∫ ω, (ε ω).ofLp j ^ 2 ∂P =
        (∫ ω, (η j ω) ^ 2 ∂P) + 2 * μ.ofLp j * (∫ ω, η j ω ∂P) + μ.ofLp j ^ 2 := by
      rw [show (fun ω ↦ (ε ω).ofLp j ^ 2) =
          fun ω ↦ ((η j ω) ^ 2 + 2 * μ.ofLp j * η j ω) + μ.ofLp j ^ 2 by ext ω; dsimp [η]; ring,
        integral_add (f := fun ω ↦ (η j ω) ^ 2 + 2 * μ.ofLp j * η j ω) (g := fun _ ↦ μ.ofLp j ^ 2)
          (((hη_L2 j).integrable_sq).add ((hη_int j).const_mul _)) (integrable_const _),
        integral_add (f := fun ω ↦ (η j ω) ^ 2) (g := fun ω ↦ 2 * μ.ofLp j * η j ω)
          (hη_L2 j).integrable_sq ((hη_int j).const_mul _), integral_const_mul]
      simp [integral_const]
    have hcross0 : 2 * μ.ofLp j * (∫ ω, η j ω ∂P) = 0 := by rw [hη_mean j, mul_zero]
    linarith [hvar_le j, sq_nonneg (μ.ofLp j)]
  have hcoord_int (l : Fin r) : ∫ ω, ((M.toEuclideanLin (ε ω)).ofLp l) ^ 2 ∂P ≤
      (∑ i : Fin n, M l i ^ 2 * σBar ^ 2) + ((M.toEuclideanLin μ).ofLp l) ^ 2 := by
    set m_l := (M.toEuclideanLin μ).ofLp l
    let Z : Ω → ℝ := fun ω ↦ ∑ i : Fin n, M l i * η i ω
    have hZ_L2 : MemLp Z 2 P :=
      memLp_finset_sum_real Finset.univ fun i _ ↦ (hη_L2 i).const_mul (M l i)
    have hZ_int : Integrable Z P := hZ_L2.integrable one_le_two
    have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
      dsimp only [Z]; rw [integral_finset_sum_real Finset.univ fun i _ ↦ (hη_int i).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hη_mean i, mul_zero]
    have hint_eq : ∫ ω, ((M.toEuclideanLin (ε ω)).ofLp l) ^ 2 ∂P = (∫ ω, Z ω ^ 2 ∂P) + m_l ^ 2 := by
      rw [show (fun ω ↦ ((M.toEuclideanLin (ε ω)).ofLp l) ^ 2) =
          fun ω ↦ (Z ω ^ 2 + 2 * m_l * Z ω) + m_l ^ 2 by
        ext ω; rw [show (M.toEuclideanLin (ε ω)).ofLp l = Z ω + m_l by
          change ∑ i : Fin n, M l i * (ε ω).ofLp i =
            (∑ i : Fin n, M l i * ((ε ω).ofLp i - μ.ofLp i)) + ∑ i : Fin n, M l i * μ.ofLp i
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring,
        integral_add (f := fun ω ↦ Z ω ^ 2 + 2 * m_l * Z ω) (g := fun _ ↦ m_l ^ 2)
          (hZ_L2.integrable_sq.add (hZ_int.const_mul _)) (integrable_const _),
        integral_add (f := fun ω ↦ Z ω ^ 2) (g := fun ω ↦ 2 * m_l * Z ω)
          hZ_L2.integrable_sq (hZ_int.const_mul _), integral_const_mul, hZ_mean, mul_zero, add_zero]
      simp [integral_const]
    have hZ2_int : ∫ ω, Z ω ^ 2 ∂P ≤ ∑ i : Fin n, M l i ^ 2 * σBar ^ 2 := by
      rw [show (fun ω ↦ Z ω ^ 2) =
          fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (M l i * M l j) * (η i ω * η j ω) by
        ext ω; dsimp only [Z]; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
        integral_finset_sum_real Finset.univ fun i _ ↦ integrable_finset_sum_real Finset.univ
          fun j _ ↦ (integrable_mul_of_memLp_two (hη_L2 i) (hη_L2 j)).const_mul _]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_finset_sum_real Finset.univ fun j _ ↦
        (integrable_mul_of_memLp_two (hη_L2 i) (hη_L2 j)).const_mul _, Finset.sum_eq_single i]
      · rw [integral_const_mul, show M l i * M l i = M l i ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (by simpa only [sq] using hη_sq i) (sq_nonneg _)
      · intro j _ hji; rw [integral_const_mul, hη_cov hji.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    linarith
  rw [show (fun ω ↦ ‖M.toEuclideanLin (ε ω)‖ ^ 2) =
      fun ω ↦ ∑ l : Fin r, ((M.toEuclideanLin (ε ω)).ofLp l) ^ 2 by
    ext ω; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs],
    integral_finset_sum_real (f := fun l ω ↦ ((M.toEuclideanLin (ε ω)).ofLp l) ^ 2) Finset.univ
      fun l _ ↦ by
        change Integrable (fun ω ↦ (∑ j : Fin n, M l j * (ε ω).ofLp j) ^ 2) P
        exact (memLp_finset_sum_real Finset.univ fun j _ ↦
          (hL2 j).const_mul (M l j)).integrable_sq]
  refine (Finset.sum_le_sum fun l _ ↦ hcoord_int l).trans_eq ?_
  rw [Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]; congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- **Decomposition of projected mean square error (general conditional-mean form)**: bounds
$\mathbb{E}\|\Pi_{\mathrm{row}}(\widehat{\beta} - \beta^*)\|_2^2$ in terms of weighting/subspace
bias, stochastic variance, and the projected conditional disturbance mean
$\widetilde{U}_\ell^\top \mu$. -/
theorem projected_mse_decomposition_general_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p q ℓ k : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {DX : Matrix.CompactSVD n p k}
    (DW : Matrix.CompactSVD n q ℓ) {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {V_k : Matrix (Fin p) (Fin k) ℝ} {Δ : Matrix (Fin ℓ) (Fin k) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B σBar : ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hDX : IsRankCompactSVD DX X) (hβ : IsBoundedMinNormTarget X β₀ βStar B)
    (hε : IsIndepBoundedDisturbance P ε σBar) (hUW : U_W.IsOrthonormalCols)
    (hVk : V_k.IsOrthonormalCols) (hΔ_rank : 1 ≤ Δ.rank) :
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ ∫ ω, ε ω j ∂P)
    ∫ ω, ‖(piRow V_k Δ).toEuclideanLin
        (minNormLeastSquares (U_W * Δ * V_kᵀ) (X.toEuclideanLin β₀ + ε ω) - βStar)‖ ^ 2 ∂P ≤
      6 * (Δ.singularValue (Δ.rank - 1))⁻¹ ^ 2 * ‖βStar‖ ^ 2 *
        (Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ) ^ 2 +
          Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) ^ 2 * Matrix.spectralNorm Δ ^ 2 +
          Matrix.spectralNorm (U_W - DW.U) ^ 2 * X.singularValue 0 ^ 2) +
      2 * σBar ^ 2 * (∑ i : Fin Δ.rank, (Δ.singularValue i.1)⁻¹ ^ 2) +
      2 * (Δ.singularValue (Δ.rank - 1))⁻¹ ^ 2 * ‖U_Wᵀ.toEuclideanLin μ‖ ^ 2 := by
  intro μ; have : IsProbabilityMeasure P := (isIndepBoundedDisturbance_iff.mp hε).1
  obtain ⟨DΔ, hDΔ⟩ := exists_isRankCompactSVD Δ
  have hUΔ := hDΔ.isOrthonormalCols_U; have hVΔ := hDΔ.isOrthonormalCols_V
  let dinv : Fin Δ.rank → ℝ := fun i ↦ (DΔ.s i)⁻¹
  let MΔ : Matrix (Fin Δ.rank) (Fin n) ℝ := Matrix.diagonal dinv * DΔ.Uᵀ * U_Wᵀ
  let b : EuclideanSpace ℝ (Fin Δ.rank) := (MΔ * X - DΔ.Vᵀ * V_kᵀ).toEuclideanLin βStar
  have hXβ : X.toEuclideanLin β₀ = X.toEuclideanLin βStar :=
    (isBoundedMinNormTarget_iff.mp hβ).1.symm
  have hPpinv : (DΔ.Vᵀ * V_kᵀ) * (U_W * Δ * V_kᵀ).pinv = MΔ := by
    rw [pinv_orthonormal_sandwich hUW hVk Δ, hDΔ.pinv_eq]
    calc DΔ.Vᵀ * V_kᵀ * (V_k * (DΔ.V * Matrix.diagonal dinv * DΔ.Uᵀ) * U_Wᵀ)
        = (DΔ.Vᵀ * (V_kᵀ * V_k) * DΔ.V) * Matrix.diagonal dinv * DΔ.Uᵀ * U_Wᵀ := by
            simp only [Matrix.mul_assoc]
      _ = MΔ := by rw [Matrix.isOrthonormalCols_iff.mp hVk, Matrix.mul_one,
                     Matrix.isOrthonormalCols_iff.mp hVΔ, Matrix.one_mul]
  have hpoint_eq (ω : Ω) : ‖(piRow V_k Δ).toEuclideanLin
        (minNormLeastSquares (U_W * Δ * V_kᵀ) (X.toEuclideanLin β₀ + ε ω) - βStar)‖ =
      ‖b + MΔ.toEuclideanLin (ε ω)‖ := by
    rw [show piRow V_k Δ = (V_k * DΔ.V) * (DΔ.Vᵀ * V_kᵀ) by
        rw [piRow_def, hDΔ.rowProj_eq]; simp only [Matrix.mul_assoc],
      mul_toEuclideanLin_apply, (isOrthonormalCols_mul hVk hVΔ).norm_toEuclideanLin]
    congr 1; rw [map_sub, minNormLeastSquares_def, hXβ, map_add, map_add,
      ← mul_toEuclideanLin_apply (DΔ.Vᵀ * V_kᵀ), ← mul_toEuclideanLin_apply (DΔ.Vᵀ * V_kᵀ),
      hPpinv, ← mul_toEuclideanLin_apply MΔ X]; dsimp only [b]; rw [sub_toEuclideanLin_apply]; abel
  set smin := Δ.singularValue (Δ.rank - 1); have hr1 : Δ.rank - 1 < Δ.rank := by omega
  have hsmin_eq : DΔ.s ⟨Δ.rank - 1, hr1⟩ = smin := hDΔ.s_eq_singularValue ⟨Δ.rank - 1, hr1⟩
  have hsmin_pos : 0 < smin := hsmin_eq ▸ hDΔ.s_pos ⟨Δ.rank - 1, hr1⟩
  have hdinv_norm : Matrix.spectralNorm (Matrix.diagonal dinv) ≤ smin⁻¹ := by
    refine spectralNorm_diagonal_le dinv (inv_nonneg.mpr hsmin_pos.le) fun i ↦ ?_
    rw [abs_of_pos (inv_pos.mpr (hDΔ.s_pos i))]
    exact inv_anti₀ hsmin_pos (hsmin_eq ▸ hDΔ.antitone_s (by simp [Fin.le_iff_val_le_val]; omega))
  have hbias_fac : MΔ * X - DΔ.Vᵀ * V_kᵀ =
      Matrix.diagonal dinv * DΔ.Uᵀ * (U_Wᵀ * X - Δ * V_kᵀ) := by
    have hcancel : Matrix.diagonal dinv * DΔ.Uᵀ * (Δ * V_kᵀ) = DΔ.Vᵀ * V_kᵀ := by
      rw [congrArg (· * V_kᵀ) hDΔ.eq_eval, Matrix.CompactSVD.eval_def]
      calc Matrix.diagonal dinv * DΔ.Uᵀ * ((DΔ.U * Matrix.diagonal DΔ.s * DΔ.Vᵀ) * V_kᵀ)
          = (Matrix.diagonal dinv * (DΔ.Uᵀ * DΔ.U) * Matrix.diagonal DΔ.s) * (DΔ.Vᵀ * V_kᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = DΔ.Vᵀ * V_kᵀ := by
            rw [Matrix.isOrthonormalCols_iff.mp hUΔ, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              show Matrix.diagonal (fun i ↦ dinv i * DΔ.s i) = 1 by
                ext i j; by_cases hij : i = j <;>
                  simp [hij, dinv, inv_mul_cancel₀ (hDΔ.s_pos _).ne', Matrix.one_apply],
              Matrix.one_mul]
    rw [Matrix.mul_sub, hcancel]; simp only [MΔ, Matrix.mul_assoc]
  have hmid_norm : Matrix.spectralNorm (U_Wᵀ * X - Δ * V_kᵀ) ≤
      Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ) +
        Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) * Matrix.spectralNorm Δ +
        Matrix.spectralNorm (U_W - DW.U) * X.singularValue 0 := by
    have hDWX : DW.Uᵀ * X = oracleWeightedCorr DX DW * DX.Vᵀ := by
      nth_rw 1 [hDX.eq_eval]; rw [Matrix.CompactSVD.eval_def, oracleWeightedCorr_def]
      simp only [Matrix.mul_assoc]
    have hsplit : U_Wᵀ * X - Δ * V_kᵀ =
        ((oracleWeightedCorr DX DW - Δ) * DX.Vᵀ + Δ * (DX.Vᵀ - V_kᵀ)) + (U_W - DW.U)ᵀ * X := by
      rw [Matrix.sub_mul, ← hDWX, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    have h1 : Matrix.spectralNorm ((oracleWeightedCorr DX DW - Δ) * DX.Vᵀ) ≤
        Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ) :=
      (Matrix.spectralNorm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_left
        (by rw [Matrix.spectralNorm_transpose]; exact hDX.isOrthonormalCols_V.spectralNorm_le_one)
        (Matrix.spectralNorm_nonneg _)).trans_eq (mul_one _)
    have h2 : Matrix.spectralNorm (Δ * (DX.Vᵀ - V_kᵀ)) ≤
        Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) * Matrix.spectralNorm Δ :=
      (Matrix.spectralNorm_mul_le _ _).trans_eq (mul_comm _ _)
    have h3 : Matrix.spectralNorm ((U_W - DW.U)ᵀ * X) ≤
        Matrix.spectralNorm (U_W - DW.U) * X.singularValue 0 := by
      refine (Matrix.spectralNorm_mul_le _ _).trans ?_
      rw [Matrix.spectralNorm_transpose, Matrix.singularValue_zero_eq_spectralNorm]
    exact (hsplit ▸ Matrix.spectralNorm_add_le _ _).trans
      (add_le_add ((Matrix.spectralNorm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hUΔt_le : Matrix.spectralNorm DΔ.Uᵀ ≤ 1 := by
    rw [Matrix.spectralNorm_transpose]; exact hUΔ.spectralNorm_le_one
  have hb_norm : ‖b‖ ≤ smin⁻¹ * ‖βStar‖ *
      (Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ) +
        Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) * Matrix.spectralNorm Δ +
        Matrix.spectralNorm (U_W - DW.U) * X.singularValue 0) := by
    dsimp only [b]
    calc ‖(MΔ * X - DΔ.Vᵀ * V_kᵀ).toEuclideanLin βStar‖
        ≤ Matrix.spectralNorm (MΔ * X - DΔ.Vᵀ * V_kᵀ) * ‖βStar‖ :=
          Matrix.norm_toEuclideanLin_le_spectralNorm _ _
      _ ≤ ((smin⁻¹ * 1) * (Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ) +
            Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) * Matrix.spectralNorm Δ +
            Matrix.spectralNorm (U_W - DW.U) * X.singularValue 0)) * ‖βStar‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg βStar); rw [hbias_fac]
          exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))).trans
            (mul_le_mul (mul_le_mul hdinv_norm hUΔt_le (Matrix.spectralNorm_nonneg _)
              (inv_nonneg.mpr hsmin_pos.le)) hmid_norm (Matrix.spectralNorm_nonneg _)
              (by positivity))
      _ = _ := by ring
  have hb_sq : 2 * ‖b‖ ^ 2 ≤ 6 * smin⁻¹ ^ 2 * ‖βStar‖ ^ 2 *
      (Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ) ^ 2 +
        Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) ^ 2 * Matrix.spectralNorm Δ ^ 2 +
        Matrix.spectralNorm (U_W - DW.U) ^ 2 * X.singularValue 0 ^ 2) := by
    have hsq1 := pow_le_pow_left₀ (norm_nonneg b) hb_norm 2
    set a1 := Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ)
    set a2 := Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) * Matrix.spectralNorm Δ
    set a3 := Matrix.spectralNorm (U_W - DW.U) * X.singularValue 0
    have hcs : (a1 + a2 + a3) ^ 2 ≤ 3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
    have hfac := mul_le_mul_of_nonneg_left hcs (sq_nonneg (smin⁻¹ * ‖βStar‖))
    have hrew : 2 * ((smin⁻¹ * ‖βStar‖) ^ 2 * (3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2))) =
        6 * smin⁻¹ ^ 2 * ‖βStar‖ ^ 2 *
          (a1 ^ 2 + Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) ^ 2 * Matrix.spectralNorm Δ ^ 2 +
            Matrix.spectralNorm (U_W - DW.U) ^ 2 * X.singularValue 0 ^ 2) := by
      dsimp only [a2, a3]; ring
    linarith
  obtain ⟨hint_lhs, hint_M, hvar⟩ := integral_affine_sq_and_variance_bound hε b MΔ
  have hM_frob : ∑ l : Fin Δ.rank, ∑ j : Fin n, MΔ l j ^ 2 =
      ∑ l : Fin Δ.rank, (Δ.singularValue l.1)⁻¹ ^ 2 := by
    let G : Matrix (Fin n) (Fin Δ.rank) ℝ := U_W * DΔ.U
    have hG_orth : Gᵀ * G = 1 := Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_mul hUW hUΔ)
    have hMG : MΔ = Matrix.diagonal dinv * Gᵀ := by
      dsimp only [MΔ, G]; rw [Matrix.transpose_mul, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcol : ∑ j : Fin n, G j l ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
        congrFun (congrFun hG_orth l) l
    calc ∑ j : Fin n, MΔ l j ^ 2 = ∑ j : Fin n, (dinv l * G j l) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hMG, Matrix.diagonal_mul, Matrix.transpose_apply]
      _ = dinv l ^ 2 * ∑ j : Fin n, G j l ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_pow _ _ 2
      _ = (Δ.singularValue l.1)⁻¹ ^ 2 := by
            rw [hcol, mul_one]; dsimp only [dinv]; rw [hDΔ.s_eq_singularValue l]
  have hMμ_sq : ‖MΔ.toEuclideanLin μ‖ ^ 2 ≤ smin⁻¹ ^ 2 * ‖U_Wᵀ.toEuclideanLin μ‖ ^ 2 := by
    have hMμ : ‖MΔ.toEuclideanLin μ‖ ≤ smin⁻¹ * ‖U_Wᵀ.toEuclideanLin μ‖ := by
      dsimp only [MΔ]; rw [Matrix.mul_assoc, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]
      exact ((Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
        (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm _ _)
          (Matrix.spectralNorm_nonneg _))).trans
        ((mul_le_mul hdinv_norm (mul_le_mul_of_nonneg_right hUΔt_le (norm_nonneg _))
          (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))
          (inv_nonneg.mpr hsmin_pos.le)).trans_eq (by rw [one_mul]))
    exact (pow_le_pow_left₀ (norm_nonneg _) hMμ 2).trans_eq (mul_pow _ _ 2)
  rw [show (fun ω ↦ ‖(piRow V_k Δ).toEuclideanLin
        (minNormLeastSquares (U_W * Δ * V_kᵀ) (X.toEuclideanLin β₀ + ε ω) - βStar)‖ ^ 2) =
      fun ω ↦ ‖b + MΔ.toEuclideanLin (ε ω)‖ ^ 2 by ext ω; rw [hpoint_eq ω]]
  have hmono := integral_mono (f := fun ω ↦ ‖b + MΔ.toEuclideanLin (ε ω)‖ ^ 2)
    (g := fun ω ↦ 2 * ‖b‖ ^ 2 + 2 * ‖MΔ.toEuclideanLin (ε ω)‖ ^ 2)
    hint_lhs ((integrable_const _).add (hint_M.const_mul 2))
    fun ω ↦ norm_add_sq_le_two b (MΔ.toEuclideanLin (ε ω))
  have : IsProbabilityMeasure P := (isIndepBoundedDisturbance_iff.mp hε).1
  have hrhs_int : ∫ ω, (2 * ‖b‖ ^ 2 + 2 * ‖MΔ.toEuclideanLin (ε ω)‖ ^ 2) ∂P =
      2 * ‖b‖ ^ 2 + 2 * ∫ ω, ‖MΔ.toEuclideanLin (ε ω)‖ ^ 2 ∂P := by
    rw [integral_add (integrable_const _) (hint_M.const_mul 2), integral_const, integral_const_mul]
    simp
  rw [hrhs_int] at hmono; rw [hM_frob] at hvar; linarith

/-- **Decomposition of projected mean square error** under zero-mean disturbances. -/
theorem projected_mse_decomposition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p q ℓ k : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {DX : Matrix.CompactSVD n p k}
    (DW : Matrix.CompactSVD n q ℓ) {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {V_k : Matrix (Fin p) (Fin k) ℝ} {Δ : Matrix (Fin ℓ) (Fin k) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B σBar : ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hDX : IsRankCompactSVD DX X) (hβ : IsBoundedMinNormTarget X β₀ βStar B)
    (hε : IsIndepBoundedDisturbance P ε σBar) (hzero : HasZeroMeanDisturbance P ε)
    (hUW : U_W.IsOrthonormalCols) (hVk : V_k.IsOrthonormalCols) (hΔ_rank : 1 ≤ Δ.rank) :
    ∫ ω, ‖(piRow V_k Δ).toEuclideanLin
        (minNormLeastSquares (U_W * Δ * V_kᵀ) (X.toEuclideanLin β₀ + ε ω) - βStar)‖ ^ 2 ∂P ≤
      6 * (Δ.singularValue (Δ.rank - 1))⁻¹ ^ 2 * ‖βStar‖ ^ 2 *
        (Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ) ^ 2 +
          Matrix.spectralNorm (DX.Vᵀ - V_kᵀ) ^ 2 * Matrix.spectralNorm Δ ^ 2 +
          Matrix.spectralNorm (U_W - DW.U) ^ 2 * X.singularValue 0 ^ 2) +
      2 * σBar ^ 2 * (∑ i : Fin Δ.rank, (Δ.singularValue i.1)⁻¹ ^ 2) := by
  have hgen := projected_mse_decomposition_general_mean DW hDX hβ hε hUW hVk hΔ_rank
  have hμ0 : (WithLp.toLp 2 (fun j ↦ ∫ ω, ε ω j ∂P) : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext j; exact hasZeroMeanDisturbance_iff.mp hzero j
  simpa only [hμ0, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] using hgen

/-! ### 2. Weighting Bias Bounds -/

private theorem spectralNorm_diag_eq_singularValue_zero {n p k : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {DX : Matrix.CompactSVD n p k} (hDX : IsRankCompactSVD DX X) :
    Matrix.spectralNorm (Matrix.diagonal DX.s) = X.singularValue 0 := by
  rw [Matrix.singularValue_zero_eq_spectralNorm]; nth_rw 1 [hDX.eq_eval]
  rw [Matrix.CompactSVD.eval_def, Matrix.mul_assoc, hDX.isOrthonormalCols_U.spectralNorm_mul_left,
    hDX.isOrthonormalCols_V.spectralNorm_mul_transpose_right]

/-- **Direct gauge-aligned weighting bias bound**: bounds $\|\Delta_* - \Delta(A_L, A_R)\|_2$ in
terms of $\|I_\ell - A_L\|_2$, $\|\widetilde{U}_* - \widetilde{U}_\ell\|_2 + \|U_* - U_k\|_2$,
and $\|\Sigma_* - A_R\|_2$. -/
theorem weighting_bias_bound_direct {n p q ℓ k : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    {W : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {U_X : Matrix (Fin n) (Fin k) ℝ} (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hUW : U_W.IsOrthonormalCols) (hUX : U_X.IsOrthonormalCols) :
    Matrix.spectralNorm (oracleWeightedCorr DX DW - weightedCorr U_W U_X A_L A_R) ≤
      Matrix.spectralNorm (1 - A_L) * X.singularValue 0 +
        Matrix.spectralNorm A_L *
          (Matrix.spectralNorm (DW.U - U_W) + Matrix.spectralNorm (DX.U - U_X)) *
          X.singularValue 0 +
        Matrix.spectralNorm A_L * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) := by
  set MStar := DW.Uᵀ * DX.U; set M := U_Wᵀ * U_X; set sigStar := Matrix.diagonal DX.s
  have hsig : Matrix.spectralNorm sigStar = X.singularValue 0 :=
    spectralNorm_diag_eq_singularValue_zero hDX
  have hMS_le := spectralNorm_mul_transpose_le_one hDW.isOrthonormalCols_U hDX.isOrthonormalCols_U
  have hM_le := spectralNorm_mul_transpose_le_one hUW hUX
  have hMdiff : Matrix.spectralNorm (MStar - M) ≤
      Matrix.spectralNorm (DW.U - U_W) + Matrix.spectralNorm (DX.U - U_X) := by
    rw [show MStar - M = (DW.U - U_W)ᵀ * DX.U + U_Wᵀ * (DX.U - U_X) by
      dsimp only [MStar, M]; rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel]
    refine (Matrix.spectralNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Matrix.spectralNorm_mul_le _ _).trans <|
        (mul_le_mul_of_nonneg_left hDX.isOrthonormalCols_U.spectralNorm_le_one
          (Matrix.spectralNorm_nonneg _)).trans_eq (by rw [mul_one, Matrix.spectralNorm_transpose])
    · refine (Matrix.spectralNorm_mul_le _ _).trans ?_; rw [Matrix.spectralNorm_transpose]
      exact (mul_le_mul_of_nonneg_right hUW.spectralNorm_le_one
        (Matrix.spectralNorm_nonneg _)).trans_eq (one_mul _)
  rw [show oracleWeightedCorr DX DW - weightedCorr U_W U_X A_L A_R =
      ((1 - A_L) * MStar * sigStar + A_L * (MStar - M) * sigStar) + A_L * M * (sigStar - A_R) by
    rw [oracleWeightedCorr_def, weightedCorr_def]; dsimp only [MStar, M, sigStar]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]; abel]
  refine (Matrix.spectralNorm_add_le _ _).trans (add_le_add
    ((Matrix.spectralNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hMS_le (Matrix.spectralNorm_nonneg _)))
      (Matrix.spectralNorm_nonneg _))).trans_eq (by rw [mul_one, hsig])
  · exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hMdiff (Matrix.spectralNorm_nonneg _)))
      (Matrix.spectralNorm_nonneg _))).trans_eq (by rw [hsig])
  · exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hM_le (Matrix.spectralNorm_nonneg _)))
      (Matrix.spectralNorm_nonneg _))).trans_eq (by rw [mul_one])

/-- **Aligned-gauge weighting bias bound** with the $\sqrt{2}$ subspace perturbation factor. -/
theorem weighting_bias_bound_aligned {n p q ℓ k : ℕ} {X H_X : Matrix (Fin n) (Fin p) ℝ}
    {W H_W : Matrix (Fin n) (Fin q) ℝ} {DX : Matrix.CompactSVD n p k}
    {DW : Matrix.CompactSVD n q ℓ} {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {U_X : Matrix (Fin n) (Fin k) ℝ} (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hUW : U_W.IsOrthonormalCols) (hUX : U_X.IsOrthonormalCols)
    (hUW_bnd : Matrix.spectralNorm (DW.U - U_W) ≤
      Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)))
    (hUX_bnd : Matrix.spectralNorm (DX.U - U_X) ≤
      Real.sqrt 2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1))) :
    Matrix.spectralNorm (oracleWeightedCorr DX DW - weightedCorr U_W U_X A_L A_R) ≤
      Matrix.spectralNorm (1 - A_L) * X.singularValue 0 +
        Real.sqrt 2 * Matrix.spectralNorm A_L *
          (Matrix.spectralNorm H_X / X.singularValue (k - 1) +
            Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)) * X.singularValue 0 +
        Matrix.spectralNorm A_L * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) := by
  refine (weighting_bias_bound_direct A_L A_R hDX hDW hUW hUX).trans ?_
  have hsum : Matrix.spectralNorm (DW.U - U_W) + Matrix.spectralNorm (DX.U - U_X) ≤
      Real.sqrt 2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1) +
        Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)) := by linarith
  have hmid := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (Matrix.spectralNorm_nonneg A_L)) (X.singularValue_nonneg 0)
  linarith [show Matrix.spectralNorm A_L * (Real.sqrt 2 *
      (Matrix.spectralNorm H_X / X.singularValue (k - 1) +
        Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) * X.singularValue 0 =
    Real.sqrt 2 * Matrix.spectralNorm A_L *
      (Matrix.spectralNorm H_X / X.singularValue (k - 1) +
        Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)) * X.singularValue 0 by ring]

/-- **Procrustes-aligned weighting bias bound**: valid unconditionally without simple-spectrum
gaps, rotating $\Delta(A_L, A_R)$ by the Procrustes alignments $R_W \in O(\ell)$ of
$\widetilde{U}_\ell$ and $Q_X \in O(k)$ of $V_k$. -/
theorem weighting_bias_bound_procrustes {n p q ℓ k : ℕ} {X H_X : Matrix (Fin n) (Fin p) ℝ}
    {W H_W : Matrix (Fin n) (Fin q) ℝ} {DX DXhat : Matrix.CompactSVD n p k}
    {DW DWhat : Matrix.CompactSVD n q ℓ} (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) {Q_X : Matrix (Fin k) (Fin k) ℝ}
    {R_W : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hZX : IsTruncatedCompactSVD DXhat (X + H_X)) (hZW : IsTruncatedCompactSVD DWhat (W + H_W))
    (hk : 1 ≤ k) (hQX : Q_X ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hRW : R_W ∈ Matrix.orthogonalGroup (Fin ℓ) ℝ)
    (hVX_bnd : Matrix.spectralNorm (DX.V - DXhat.V * Q_X) ≤
      Real.sqrt 2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1)))
    (hUW_bnd : Matrix.spectralNorm (DW.U - DWhat.U * R_W) ≤
      Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) :
    Matrix.spectralNorm
        (oracleWeightedCorr DX DW - R_Wᵀ * weightedCorr DWhat.U DXhat.U A_L A_R * Q_X) ≤
      Matrix.spectralNorm (1 - A_L) * X.singularValue 0 +
        Matrix.spectralNorm A_L *
          ((3 + Real.sqrt 2) * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) +
            Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) *
          X.singularValue 0 +
        Matrix.spectralNorm A_L * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ∧
    Matrix.spectralNorm
        (oracleWeightedCorr DX DW - R_Wᵀ * weightedCorr DWhat.U DXhat.U A_L A_R * Q_X) ≤
      Matrix.spectralNorm (1 - A_L) * X.singularValue 0 +
        5 * Matrix.spectralNorm A_L *
          (Matrix.spectralNorm H_X / X.singularValue (k - 1) +
            Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)) * X.singularValue 0 +
        Matrix.spectralNorm A_L * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) := by
  set sigStar := Matrix.diagonal DX.s; set sigHat := Matrix.diagonal DXhat.s
  have hRWt := orthogonalGroup_transpose_isOrthonormalCols hRW
  have hRWc := orthogonalGroup_isOrthonormalCols hRW
  have hQXt := orthogonalGroup_transpose_isOrthonormalCols hQX
  have hsig : Matrix.spectralNorm sigStar = X.singularValue 0 :=
    spectralNorm_diag_eq_singularValue_zero hDX
  have hX_V : DX.U * sigStar = X * DX.V := by
    rw [hDX.eq_eval, Matrix.CompactSVD.eval_def, Matrix.mul_assoc _ DX.Vᵀ DX.V,
      Matrix.isOrthonormalCols_iff.mp hDX.isOrthonormalCols_V, Matrix.mul_one]
  have hXhat_V : DXhat.U * sigHat = DXhat.eval * DXhat.V := by
    rw [Matrix.CompactSVD.eval_def, Matrix.mul_assoc _ DXhat.Vᵀ DXhat.V,
      Matrix.isOrthonormalCols_iff.mp hZX.isOrthonormalCols_V, Matrix.mul_one]
  have htrunc : Matrix.spectralNorm (X - DXhat.eval) ≤ 2 * Matrix.spectralNorm H_X := by
    have hsplit : X - DXhat.eval = ((X + H_X) - DXhat.eval) - H_X := by abel
    have hZk : (X + H_X).singularValue k ≤ Matrix.spectralNorm H_X := by
      have hXk : X.singularValue k = 0 := Matrix.singularValue_eq_zero_of_rank_le hDX.rank_eq.le
      have hw := Matrix.abs_singularValue_sub_le (X + H_X) X k
      rwa [hXk, sub_zero, add_sub_cancel_left, abs_of_nonneg ((X + H_X).singularValue_nonneg k)]
        at hw
    linarith [hsplit ▸ Matrix.spectralNorm_sub_le ((X + H_X) - DXhat.eval) H_X,
      hZX.spectralNorm_sub_eval_le]
  have hweyl : Matrix.spectralNorm (sigHat - sigStar) ≤ Matrix.spectralNorm H_X := by
    rw [show sigHat - sigStar = Matrix.diagonal (fun j ↦ DXhat.s j - DX.s j) by
      ext i j; by_cases hij : i = j <;> simp [sigHat, sigStar, hij]]
    refine spectralNorm_diagonal_le _ (Matrix.spectralNorm_nonneg H_X) fun j ↦ ?_
    rw [hZX.s_eq_singularValue j, hDX.s_eq_singularValue j]
    simpa only [add_sub_cancel_left] using Matrix.abs_singularValue_sub_le (X + H_X) X j.1
  have hposX : 0 < X.singularValue (k - 1) :=
    Matrix.singularValue_pos_of_lt_rank (by have := hDX.rank_eq; omega)
  have hHX_scale : Matrix.spectralNorm H_X ≤
      (Matrix.spectralNorm H_X / X.singularValue (k - 1)) * X.singularValue 0 :=
    (div_mul_cancel₀ (Matrix.spectralNorm H_X) hposX.ne').symm.trans_le <|
      mul_le_mul_of_nonneg_left (X.singularValue_antitone (Nat.zero_le _))
        (div_nonneg (Matrix.spectralNorm_nonneg _) hposX.le)
  have hMhat_le := spectralNorm_mul_transpose_le_one hZW.isOrthonormalCols_U hZX.isOrthonormalCols_U
  have hMS_le := spectralNorm_mul_transpose_le_one hDW.isOrthonormalCols_U hDX.isOrthonormalCols_U
  have ht1 : Matrix.spectralNorm (R_Wᵀ * ((1 - A_L) * (R_W * ((DW.Uᵀ * DX.U) * sigStar)))) ≤
      Matrix.spectralNorm (1 - A_L) * X.singularValue 0 := by
    rw [hRWt.spectralNorm_mul_left]; refine (Matrix.spectralNorm_mul_le _ _).trans ?_
    rw [hRWc.spectralNorm_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (Matrix.spectralNorm_nonneg _)
    exact (Matrix.spectralNorm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right hMS_le (Matrix.spectralNorm_nonneg _)).trans_eq
        (by rw [one_mul, hsig]))
  have ht2_inner : Matrix.spectralNorm
        (R_W * DW.Uᵀ * (DX.U * sigStar) - DWhat.Uᵀ * (DXhat.U * sigHat) * Q_X) ≤
      ((2 + Real.sqrt 2) * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) +
        Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) *
        X.singularValue 0 := by
    rw [hX_V, hXhat_V]
    have hsplit : R_W * DW.Uᵀ * (X * DX.V) - DWhat.Uᵀ * (DXhat.eval * DXhat.V) * Q_X =
        (((R_W * (DW.U - DWhat.U * R_W)ᵀ) * X) * DX.V +
          (DWhat.Uᵀ * X) * (DX.V - DXhat.V * Q_X)) +
          (DWhat.Uᵀ * (X - DXhat.eval)) * (DXhat.V * Q_X) := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub,
        ← Matrix.mul_assoc R_W R_Wᵀ DWhat.Uᵀ, orthogonalGroup_mul_transpose_self hRW,
        Matrix.one_mul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    have hDWhat_t : Matrix.spectralNorm DWhat.Uᵀ ≤ 1 := by
      rw [Matrix.spectralNorm_transpose]; exact hZW.isOrthonormalCols_U.spectralNorm_le_one
    have hVQ_norm : Matrix.spectralNorm (DXhat.V * Q_X) ≤ 1 :=
      (isOrthonormalCols_mul hZX.isOrthonormalCols_V (orthogonalGroup_isOrthonormalCols hQX))
        |>.spectralNorm_le_one
    have hX0 := (Matrix.singularValue_zero_eq_spectralNorm X).symm
    have hp1 : Matrix.spectralNorm (((R_W * (DW.U - DWhat.U * R_W)ᵀ) * X) * DX.V) ≤
        Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)) * X.singularValue 0 := by
      calc Matrix.spectralNorm (((R_W * (DW.U - DWhat.U * R_W)ᵀ) * X) * DX.V)
          ≤ Matrix.spectralNorm ((R_W * (DW.U - DWhat.U * R_W)ᵀ) * X) * 1 :=
            (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
              hDX.isOrthonormalCols_V.spectralNorm_le_one (Matrix.spectralNorm_nonneg _))
        _ ≤ Matrix.spectralNorm (DW.U - DWhat.U * R_W) * X.singularValue 0 := by
            rw [mul_one, ← hX0]; refine (Matrix.spectralNorm_mul_le _ _).trans ?_
            rw [hRWc.spectralNorm_mul_left, Matrix.spectralNorm_transpose]
        _ ≤ _ := mul_le_mul_of_nonneg_right hUW_bnd (X.singularValue_nonneg 0)
    have hp2 : Matrix.spectralNorm ((DWhat.Uᵀ * X) * (DX.V - DXhat.V * Q_X)) ≤
        Real.sqrt 2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) * X.singularValue 0 := by
      calc Matrix.spectralNorm ((DWhat.Uᵀ * X) * (DX.V - DXhat.V * Q_X))
          ≤ (1 * X.singularValue 0) * Matrix.spectralNorm (DX.V - DXhat.V * Q_X) :=
            (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((Matrix.spectralNorm_mul_le _ _).trans (by
                rw [hX0]; exact mul_le_mul_of_nonneg_right hDWhat_t (X.singularValue_nonneg 0)))
              (Matrix.spectralNorm_nonneg _))
        _ ≤ X.singularValue 0 *
              (Real.sqrt 2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1))) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hVX_bnd (X.singularValue_nonneg 0)
        _ = _ := by ring
    have hp3 : Matrix.spectralNorm ((DWhat.Uᵀ * (X - DXhat.eval)) * (DXhat.V * Q_X)) ≤
        2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) * X.singularValue 0 := by
      have h3a := (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul
        ((Matrix.spectralNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hDWhat_t (Matrix.spectralNorm_nonneg (X - DXhat.eval))))
        hVQ_norm (Matrix.spectralNorm_nonneg _)
        (mul_nonneg zero_le_one (Matrix.spectralNorm_nonneg _)))
      linarith [hHX_scale]
    have hsum := (hsplit ▸ Matrix.spectralNorm_add_le _ _).trans
      (add_le_add ((Matrix.spectralNorm_add_le _ _).trans (add_le_add hp1 hp2)) hp3)
    linarith
  have ht3 : Matrix.spectralNorm
        (R_Wᵀ * (A_L * (DWhat.Uᵀ * DXhat.U) * (sigHat - sigStar) * Q_Xᵀᵀ)) ≤
      Matrix.spectralNorm A_L * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) *
        X.singularValue 0 := by
    rw [hRWt.spectralNorm_mul_left, hQXt.spectralNorm_mul_transpose_right]
    calc Matrix.spectralNorm (A_L * (DWhat.Uᵀ * DXhat.U) * (sigHat - sigStar))
        ≤ (Matrix.spectralNorm A_L * 1) * Matrix.spectralNorm H_X :=
          (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul
            ((Matrix.spectralNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left hMhat_le (Matrix.spectralNorm_nonneg _)))
            hweyl (Matrix.spectralNorm_nonneg _)
            (mul_nonneg (Matrix.spectralNorm_nonneg _) zero_le_one))
      _ ≤ Matrix.spectralNorm A_L *
            ((Matrix.spectralNorm H_X / X.singularValue (k - 1)) * X.singularValue 0) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hHX_scale (Matrix.spectralNorm_nonneg _)
      _ = _ := by ring
  have ht4 : Matrix.spectralNorm (R_Wᵀ * (A_L * (DWhat.Uᵀ * DXhat.U) * (sigStar - A_R) * Q_Xᵀᵀ)) ≤
      Matrix.spectralNorm A_L * Matrix.spectralNorm (sigStar - A_R) := by
    rw [hRWt.spectralNorm_mul_left, hQXt.spectralNorm_mul_transpose_right]
    exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hMhat_le (Matrix.spectralNorm_nonneg _)))
      (Matrix.spectralNorm_nonneg _))).trans_eq (by rw [mul_one])
  have htel : oracleWeightedCorr DX DW - R_Wᵀ * weightedCorr DWhat.U DXhat.U A_L A_R * Q_X =
      ((R_Wᵀ * ((1 - A_L) * (R_W * ((DW.Uᵀ * DX.U) * sigStar))) +
        R_Wᵀ * (A_L * (R_W * DW.Uᵀ * (DX.U * sigStar) - DWhat.Uᵀ * (DXhat.U * sigHat) * Q_X))) +
        R_Wᵀ * (A_L * (DWhat.Uᵀ * DXhat.U) * (sigHat - sigStar) * Q_Xᵀᵀ)) +
        R_Wᵀ * (A_L * (DWhat.Uᵀ * DXhat.U) * (sigStar - A_R) * Q_Xᵀᵀ) := by
    rw [oracleWeightedCorr_def, weightedCorr_def, Matrix.transpose_transpose]
    calc (DW.Uᵀ * DX.U) * sigStar - R_Wᵀ * (A_L * (DWhat.Uᵀ * DXhat.U) * A_R) * Q_X
        = (R_Wᵀ * R_W) * ((DW.Uᵀ * DX.U) * sigStar) -
            R_Wᵀ * (A_L * (DWhat.Uᵀ * DXhat.U) * A_R) * Q_X := by
              rw [orthogonalGroup_transpose_mul_self hRW, Matrix.one_mul]
      _ = _ := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]; abel
  have ht2 : Matrix.spectralNorm
      (R_Wᵀ * (A_L * (R_W * DW.Uᵀ * (DX.U * sigStar) - DWhat.Uᵀ * (DXhat.U * sigHat) * Q_X))) ≤
      Matrix.spectralNorm A_L *
        ((2 + Real.sqrt 2) * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) +
          Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) *
        X.singularValue 0 := by
    rw [hRWt.spectralNorm_mul_left]
    exact ((Matrix.spectralNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ht2_inner (Matrix.spectralNorm_nonneg _))).trans_eq (by ring)
  have hmain : Matrix.spectralNorm
        (oracleWeightedCorr DX DW - R_Wᵀ * weightedCorr DWhat.U DXhat.U A_L A_R * Q_X) ≤
      Matrix.spectralNorm (1 - A_L) * X.singularValue 0 +
        Matrix.spectralNorm A_L *
          ((3 + Real.sqrt 2) * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) +
            Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) *
          X.singularValue 0 +
        Matrix.spectralNorm A_L * Matrix.spectralNorm (sigStar - A_R) := by
    have hsum := (htel ▸ Matrix.spectralNorm_add_le _ _).trans (add_le_add
      ((Matrix.spectralNorm_add_le _ _).trans (add_le_add
        ((Matrix.spectralNorm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
    linarith
  refine ⟨hmain, hmain.trans ?_⟩
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have htX_nn := div_nonneg (Matrix.spectralNorm_nonneg H_X) (X.singularValue_nonneg (k - 1))
  have htW_nn := div_nonneg (Matrix.spectralNorm_nonneg H_W) (W.singularValue_nonneg (ℓ - 1))
  have hcoef : (3 + Real.sqrt 2) * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) +
      Real.sqrt 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)) ≤
      5 * (Matrix.spectralNorm H_X / X.singularValue (k - 1) +
        Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right (show 3 + Real.sqrt 2 ≤ 5 by linarith) htX_nn
    have h2 := mul_le_mul_of_nonneg_right (show Real.sqrt 2 ≤ 5 by linarith) htW_nn
    linarith
  have hmid := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoef (Matrix.spectralNorm_nonneg A_L)) (X.singularValue_nonneg 0)
  linarith

/-! ### 3. Restricted Eigenvalue Interpretation and Variance Bounds -/

private theorem spectralNorm_rowTruncate_le_one {q' m r : ℕ} (hr : r ≤ q')
    {Q : Matrix (Fin q') (Fin m) ℝ} (hQ : Q.IsOrthonormalCols) :
    Matrix.spectralNorm (rowTruncate hr Q) ≤ 1 := by
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun z ↦ ?_; rw [one_mul]
  have hsq : ‖(rowTruncate hr Q).toEuclideanLin z‖ ^ 2 ≤ ‖Q.toEuclideanLin z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let emb : Fin r ↪ Fin q' := ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
    have hcoord (i : Fin r) : ‖((rowTruncate hr Q).toEuclideanLin z).ofLp i‖ ^ 2 =
        ‖(Q.toEuclideanLin z).ofLp (emb i)‖ ^ 2 := by
      congr 2; change ∑ j : Fin m, rowTruncate hr Q i j * z.ofLp j =
        ∑ j : Fin m, Q (Fin.castLE hr i) j * z.ofLp j; simp [rowTruncate_apply]
    simp_rw [hcoord]
    rw [← Finset.sum_map Finset.univ emb (fun k ↦ ‖(Q.toEuclideanLin z).ofLp k‖ ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [hQ.norm_toEuclideanLin z] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg z) (by simpa only [sq] using hsq)

private theorem singularValue_rowTruncate_le_one {q' m r : ℕ} (hr : r ≤ q')
    {Q : Matrix (Fin q') (Fin m) ℝ} (hQ : Q.IsOrthonormalCols) (j : ℕ) :
    (rowTruncate hr Q).singularValue j ≤ 1 :=
  ((rowTruncate hr Q).singularValue_antitone (Nat.zero_le j)).trans <|
    (Matrix.singularValue_zero_eq_spectralNorm _).trans_le (spectralNorm_rowTruncate_le_one hr hQ)

private theorem singularValue_one_matrix {m : ℕ} {i : ℕ} (hi : i < m) :
    (1 : Matrix (Fin m) (Fin m) ℝ).singularValue i = 1 := by
  let D₁ : Matrix.CompactSVD m m m := ⟨1, fun _ ↦ 1, 1⟩
  have hD₁ : IsRankCompactSVD D₁ 1 := by
    rw [isRankCompactSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
    exact ⟨⟨by simp [D₁], by simp [D₁], fun _ ↦ zero_le_one,
      by simp [D₁, Matrix.CompactSVD.eval_def]⟩, fun _ _ _ ↦ le_rfl, fun _ ↦ zero_lt_one⟩
  exact (hD₁.s_eq_singularValue ⟨i, hi⟩).symm

private theorem singularValue_min_pos_of_pos_diag {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hr : 1 ≤ r) (h : ∃ d : Fin r → ℝ, (∀ i, 0 < d i) ∧ A = Matrix.diagonal d) :
    0 < A.singularValue (r - 1) := by
  obtain ⟨d, hd, rfl⟩ := h
  have hdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'
  have hinj : Function.Injective (Matrix.diagonal d).mulVec := fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, (Matrix.diagonal d).nonsing_inv_mul hdet] using
      congrArg ((Matrix.diagonal d)⁻¹.mulVec) hxy
  have hrank : (Matrix.diagonal d).rank = r := by
    simpa using (Matrix.diagonal d).rank_eq_card_iff_mulVec_injective.mpr hinj
  exact Matrix.singularValue_pos_of_lt_rank (by omega)

/-- **Restricted eigenvalue interpretation**: for $Q \in \mathbb{R}^{q' \times m}$ with orthonormal
columns, $\lambda_{\min}(Q_\ell^\top Q_\ell) \le 1$, and lower-bounding
$\lambda_{\min}(Q_\ell^\top Q_\ell) \ge \kappa_\ell$ is equivalent both to lower-bounding
$\|Q_\ell z\|_2 \ge \sqrt{\kappa_\ell} \|z\|_2$ on $\mathbb{R}^m$ and to the coordinate-subspace
embedding bound $\|E_\ell^\top x\|_2^2 \ge \kappa_\ell \|x\|_2^2$ on $\mathrm{span}(Q)$. -/
theorem restricted_eigenvalue_interpretation {q' m ℓ : ℕ} (hℓ : ℓ ≤ q')
    {Q : Matrix (Fin q') (Fin m) ℝ} (hQ : Q.IsOrthonormalCols) (hm : 1 ≤ m)
    {κ_ℓ : ℝ} (hκ : 0 < κ_ℓ) :
    minGramEigenvalue (rowTruncate hℓ Q) ≤ 1 ∧
      (κ_ℓ ≤ minGramEigenvalue (rowTruncate hℓ Q) ↔
        ∀ z : EuclideanSpace ℝ (Fin m),
          Real.sqrt κ_ℓ * ‖z‖ ≤ ‖(rowTruncate hℓ Q).toEuclideanLin z‖) ∧
      ((∀ z : EuclideanSpace ℝ (Fin m),
          Real.sqrt κ_ℓ * ‖z‖ ≤ ‖(rowTruncate hℓ Q).toEuclideanLin z‖) ↔
        ∀ x ∈ LinearMap.range Q.toEuclideanLin,
          κ_ℓ * ‖x‖ ^ 2 ≤ ∑ i : Fin ℓ, (x.ofLp (Fin.castLE hℓ i)) ^ 2) := by
  have hs_le_one := singularValue_rowTruncate_le_one hℓ hQ (m - 1)
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [minGramEigenvalue_def]
    exact (pow_le_pow_left₀ ((rowTruncate hℓ Q).singularValue_nonneg _) hs_le_one 2).trans_eq
      (one_pow 2)
  · intro hge z; rw [minGramEigenvalue_def] at hge
    have hsqrt : Real.sqrt κ_ℓ ≤ (rowTruncate hℓ Q).singularValue (m - 1) :=
      (Real.sqrt_le_sqrt hge).trans_eq (Real.sqrt_sq ((rowTruncate hℓ Q).singularValue_nonneg _))
    exact (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg z)).trans
      (Matrix.singularValue_min_mul_norm_le_norm_apply hm (rowTruncate hℓ Q) z)
  · intro hz; have hsqrt_pos : 0 < Real.sqrt κ_ℓ := Real.sqrt_pos.mpr hκ
    have hpoint (z : EuclideanSpace ℝ (Fin m)) :
        ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin z‖ ≤
          (Real.sqrt κ_ℓ)⁻¹ * ‖(rowTruncate hℓ Q).toEuclideanLin z‖ := by
      rw [show (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin z = z by
          ext i; exact congrFun (Matrix.one_mulVec z.ofLp) i,
        inv_mul_eq_div, le_div_iff₀ hsqrt_pos, mul_comm]; exact hz z
    have hlin := LinearMap.singularValues_le_mul_of_norm_apply_le hpoint (m - 1)
    rw [← Matrix.singularValue_def, ← Matrix.singularValue_def,
      singularValue_one_matrix (by omega : m - 1 < m)] at hlin
    have hsqrt_le : Real.sqrt κ_ℓ ≤ (rowTruncate hℓ Q).singularValue (m - 1) := by
      have hm1 := mul_le_mul_of_nonneg_left hlin hsqrt_pos.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at hm1
    rw [minGramEigenvalue_def]
    exact (Real.sq_sqrt hκ.le).symm.trans_le (pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2)
  · rintro hz _ ⟨z, rfl⟩
    have hsq := pow_le_pow_left₀ (by positivity) (hz z) 2
    rw [mul_pow, Real.sq_sqrt hκ.le, ← hQ.norm_toEuclideanLin z,
      EuclideanSpace.norm_sq_eq (rowTruncate hℓ Q |>.toEuclideanLin z)] at hsq
    refine hsq.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]; congr 1
    change ∑ j : Fin m, rowTruncate hℓ Q i j * z.ofLp j =
      ∑ j : Fin m, Q (Fin.castLE hℓ i) j * z.ofLp j; simp [rowTruncate_apply]
  · intro hx z
    have hsq := hx (Q.toEuclideanLin z) ⟨z, rfl⟩
    rw [hQ.norm_toEuclideanLin z] at hsq
    have hrhs : ∑ i : Fin ℓ, ((Q.toEuclideanLin z).ofLp (Fin.castLE hℓ i)) ^ 2 =
        ‖(rowTruncate hℓ Q).toEuclideanLin z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; congr 1
      change ∑ j : Fin m, Q (Fin.castLE hℓ i) j * z.ofLp j =
        ∑ j : Fin m, rowTruncate hℓ Q i j * z.ofLp j; simp [rowTruncate_apply]
    rw [hrhs, ← Real.sq_sqrt hκ.le, ← mul_pow] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- Multiplicative singular-value lower bound and spectral-norm upper bound for the empirical
weighted canonical correlation matrix $\Delta(A_L, A_R) = A_L (\widetilde{U}_\ell^\top U_k) A_R$. -/
theorem weightedCorr_singularValue_bounds {n ℓ k : ℕ}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (∀ i : ℕ,
      A_L.singularValue (ℓ - 1) * (U_Wᵀ * U_X).singularValue i * A_R.singularValue (k - 1) ≤
        (weightedCorr U_W U_X A_L A_R).singularValue i) ∧
    A_L.singularValue (ℓ - 1) * (U_Wᵀ * U_X).singularValue (k - 1) * A_R.singularValue (k - 1) ≤
      (weightedCorr U_W U_X A_L A_R).singularValue (k - 1) ∧
    Matrix.spectralNorm (weightedCorr U_W U_X A_L A_R) ≤
      Matrix.spectralNorm (U_Wᵀ * U_X) * Matrix.spectralNorm A_L * Matrix.spectralNorm A_R := by
  have hall (i : ℕ) :
      A_L.singularValue (ℓ - 1) * (U_Wᵀ * U_X).singularValue i * A_R.singularValue (k - 1) ≤
        (weightedCorr U_W U_X A_L A_R).singularValue i := by
    rw [weightedCorr_def]
    exact (mul_le_mul_of_nonneg_right (singularValue_mul_ge_left A_L (U_Wᵀ * U_X) hℓ i)
      (A_R.singularValue_nonneg _)).trans (singularValue_mul_ge_right (A_L * (U_Wᵀ * U_X)) A_R hk i)
  refine ⟨hall, hall (k - 1), ?_⟩; rw [weightedCorr_def]
  exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))).trans_eq (by ring)

/-- **Variance bound** under the restricted eigenvalue condition on the row-truncated overlap
bases $Q_\ell = E_\ell^\top Q$ and $R_k = F_k^\top R$. -/
theorem variance_bound_of_restricted_eigenvalue {q' p' m ℓ k : ℕ}
    (hℓ_le : ℓ ≤ q') (hk_le : k ≤ p') {Q : Matrix (Fin q') (Fin m) ℝ}
    {R : Matrix (Fin p') (Fin m) ℝ} {sM : Fin m → ℝ} {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} {c_ℓ c_k C σBar : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hQ : Q.IsOrthonormalCols) (hR : R.IsOrthonormalCols) (hsM_pos : ∀ i : Fin m, 0 < sM i)
    (hRE : HasRestrictedEigenvalue hℓ_le hk_le Q R c_ℓ c_k C)
    (hAL_pos : 0 < A_L.singularValue (ℓ - 1)) (hAR_pos : 0 < A_R.singularValue (k - 1)) :
    let S := Matrix.diagonal sM
    let Δ := A_L * (rowTruncate hℓ_le Q * S * (rowTruncate hk_le R)ᵀ) * A_R
    c_ℓ * c_k * S.singularValue (m - 1) * A_L.singularValue (ℓ - 1) *
        A_R.singularValue (k - 1) ≤ Δ.singularValue (m - 1) ∧
      Matrix.spectralNorm Δ ≤
        Matrix.spectralNorm S * Matrix.spectralNorm A_L * Matrix.spectralNorm A_R ∧
      σBar ^ 2 * (∑ i : Fin Δ.rank, (Δ.singularValue i.1)⁻¹ ^ 2) ≤
        σBar ^ 2 * (Δ.rank : ℝ) /
          (c_ℓ ^ 2 * c_k ^ 2 * S.singularValue (m - 1) ^ 2 *
            A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2) := by
  intro S Δ; obtain ⟨hC_pos, hcℓ_eq, hck_eq, hC_cℓ, hC_ck⟩ := hasRestrictedEigenvalue_iff.mp hRE
  have hcℓ_pos : 0 < c_ℓ := hC_pos.trans_le hC_cℓ; have hck_pos : 0 < c_k := hC_pos.trans_le hC_ck
  set Qℓ := rowTruncate hℓ_le Q; set Rk := rowTruncate hk_le R
  have hQℓ_norm := spectralNorm_rowTruncate_le_one hℓ_le hQ
  have hRk_norm : Matrix.spectralNorm Rkᵀ ≤ 1 := by
    rw [Matrix.spectralNorm_transpose]; exact spectralNorm_rowTruncate_le_one hk_le hR
  have hcℓ_le_sv : c_ℓ ≤ Qℓ.singularValue (m - 1) := by
    rw [hcℓ_eq, minGramEigenvalue_def]
    nlinarith [Qℓ.singularValue_nonneg (m - 1), singularValue_rowTruncate_le_one hℓ_le hQ (m - 1)]
  have hck_le_sv : c_k ≤ Rk.singularValue (m - 1) := by
    rw [hck_eq, minGramEigenvalue_def]
    nlinarith [Rk.singularValue_nonneg (m - 1), singularValue_rowTruncate_le_one hk_le hR (m - 1)]
  have hS_pos := singularValue_min_pos_of_pos_diag hm ⟨sM, hsM_pos, rfl⟩
  have hsv_all {j : ℕ} (hj : j < m) :
      c_ℓ * c_k * S.singularValue (m - 1) * A_L.singularValue (ℓ - 1) *
        A_R.singularValue (k - 1) ≤ Δ.singularValue j := by
    have h1 := singularValue_mul_ge_right (A_L * (Qℓ * S * Rkᵀ)) A_R hk j
    have h2 := singularValue_mul_ge_left A_L (Qℓ * S * Rkᵀ) hℓ j
    have h3 : Qℓ.singularValue (m - 1) * (S * Rkᵀ).singularValue j ≤
        (Qℓ * S * Rkᵀ).singularValue j := by
      rw [Matrix.mul_assoc]; exact singularValue_mul_ge_left Qℓ (S * Rkᵀ) hm j
    have h4 : S.singularValue j * Rk.singularValue (m - 1) ≤ (S * Rkᵀ).singularValue j := by
      simpa [Matrix.singularValue_transpose] using singularValue_mul_ge_right S Rkᵀ hm j
    have hSj : S.singularValue (m - 1) ≤ S.singularValue j := S.singularValue_antitone (by omega)
    have hmid : c_ℓ * c_k * S.singularValue (m - 1) ≤ (Qℓ * S * Rkᵀ).singularValue j :=
      calc c_ℓ * c_k * S.singularValue (m - 1) = c_ℓ * (S.singularValue (m - 1) * c_k) := by ring
        _ ≤ Qℓ.singularValue (m - 1) * (S.singularValue j * Rk.singularValue (m - 1)) :=
            mul_le_mul hcℓ_le_sv (mul_le_mul hSj hck_le_sv hck_pos.le (S.singularValue_nonneg _))
              (by positivity) (Qℓ.singularValue_nonneg _)
        _ ≤ _ := (mul_le_mul_of_nonneg_left h4 (Qℓ.singularValue_nonneg _)).trans h3
    calc c_ℓ * c_k * S.singularValue (m - 1) * A_L.singularValue (ℓ - 1) *
            A_R.singularValue (k - 1)
        = (A_L.singularValue (ℓ - 1) * (c_ℓ * c_k * S.singularValue (m - 1))) *
            A_R.singularValue (k - 1) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hmid hAL_pos.le).trans h2) hAR_pos.le).trans h1
  refine ⟨hsv_all (by omega), ?_, ?_⟩
  · dsimp only [Δ]
    have hmid_norm : Matrix.spectralNorm (Qℓ * S * Rkᵀ) ≤ Matrix.spectralNorm S :=
      ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul
        ((Matrix.spectralNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hQℓ_norm (Matrix.spectralNorm_nonneg _)))
        hRk_norm (Matrix.spectralNorm_nonneg _)
        (mul_nonneg zero_le_one (Matrix.spectralNorm_nonneg _)))).trans_eq (by ring)
    exact ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hmid_norm (Matrix.spectralNorm_nonneg _)))
      (Matrix.spectralNorm_nonneg _))).trans_eq (by ring)
  · have hΔ_rank_le : Δ.rank ≤ m := by
      rw [show Δ = (A_L * Qℓ) * (S * Rkᵀ * A_R) by dsimp only [Δ, Qℓ, Rk]; simp [Matrix.mul_assoc]]
      exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_width (A_L * Qℓ))
    set lb := c_ℓ * c_k * S.singularValue (m - 1) * A_L.singularValue (ℓ - 1) *
      A_R.singularValue (k - 1)
    have hlb_pos : 0 < lb := by dsimp only [lb]; positivity
    have hsum_le : ∑ i : Fin Δ.rank, (Δ.singularValue i.1)⁻¹ ^ 2 ≤ (Δ.rank : ℝ) * (lb ^ 2)⁻¹ := by
      calc ∑ i : Fin Δ.rank, (Δ.singularValue i.1)⁻¹ ^ 2
          ≤ ∑ _ : Fin Δ.rank, lb⁻¹ ^ 2 := Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (inv_nonneg.mpr (Δ.singularValue_nonneg _))
                (inv_anti₀ hlb_pos (hsv_all (lt_of_lt_of_le i.2 hΔ_rank_le))) 2
        _ = (Δ.rank : ℝ) * (lb ^ 2)⁻¹ := by simp [inv_pow]
    exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg σBar)).trans_eq
      (by dsimp only [lb]; rw [div_eq_mul_inv]; ring)

/-! ### 4. Main Upper Bound on Projected Mean Square Error and Non-Vacuity Witness -/

private theorem one_le_two_sq_add {a b : ℝ} (h : 1 ≤ a + b) : 1 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem add_four_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- Combined nonasymptotic upper-bound functional of Theorem 1 (`\label{thm:pub}`,
`4_upper.tex:66-70`) summing weighting bias, conditioning bias, and stochastic variance. -/
noncomputable def projectedMSEBound {n p q ℓ k : ℕ}
    (X H_X : Matrix (Fin n) (Fin p) ℝ) (W H_W : Matrix (Fin n) (Fin q) ℝ)
    (DX : Matrix.CompactSVD n p k) (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (B σBar c_ℓ c_k : ℝ) : ℝ :=
  let Δ := weightedCorr U_W U_X A_L A_R
  B ^ 2 * ((Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
      Matrix.spectralNorm A_L ^ 2 * (nsr X H_X k + nsr W H_W ℓ) * X.singularValue 0 ^ 2 +
      Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
      (c_ℓ ^ 2 * c_k ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
        A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)) +
    B ^ 2 * nsr X H_X k * (condNum (U_Wᵀ * U_X) k ^ 2 * condNum A_L ℓ ^ 2 *
      condNum A_R k ^ 2 / (c_ℓ ^ 2 * c_k ^ 2)) +
    σBar ^ 2 * (Δ.rank : ℝ) /
      (c_ℓ ^ 2 * c_k ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
        A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)

theorem projectedMSEBound_def {n p q ℓ k : ℕ}
    (X H_X : Matrix (Fin n) (Fin p) ℝ) (W H_W : Matrix (Fin n) (Fin q) ℝ)
    (DX : Matrix.CompactSVD n p k) (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (B σBar c_ℓ c_k : ℝ) :
    projectedMSEBound X H_X W H_W DX U_W U_X A_L A_R B σBar c_ℓ c_k =
      B ^ 2 * ((Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
          Matrix.spectralNorm A_L ^ 2 * (nsr X H_X k + nsr W H_W ℓ) * X.singularValue 0 ^ 2 +
          Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
          (c_ℓ ^ 2 * c_k ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
            A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)) +
        B ^ 2 * nsr X H_X k * (condNum (U_Wᵀ * U_X) k ^ 2 * condNum A_L ℓ ^ 2 *
          condNum A_R k ^ 2 / (c_ℓ ^ 2 * c_k ^ 2)) +
        σBar ^ 2 * ((weightedCorr U_W U_X A_L A_R).rank : ℝ) /
          (c_ℓ ^ 2 * c_k ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
            A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2) := by rfl

/-- **Upper bound on projected mean square error (general conditional-mean form)**: nonasymptotic
bound on $\mathbb{E}\|\Pi_{\mathrm{row}}(\widehat{\beta} - \beta^*)\|_2^2$ with explicit universal
constant $512$, retaining the projected conditional disturbance mean term when
$\mu = \mathbb{E}[\varepsilon^*]$ is not assumed zero. -/
theorem projected_mse_upper_bound_general_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p q ℓ k : ℕ} {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B σBar c_ℓ c_k : ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hβ : IsBoundedMinNormTarget X β₀ βStar B) (hε : IsIndepBoundedDisturbance P ε σBar)
    (hlowRank : IsLowRankIVPair X W k ℓ) (hDX : IsRankCompactSVD DX X)
    (hDW : IsRankCompactSVD DW W) (hZX : IsTruncatedCompactSVD DXhat (X + H_X))
    (hZW : IsTruncatedCompactSVD DWhat (W + H_W))
    (hnsr : HasLowNoiseToSignal X H_X W H_W k ℓ (1 / 4)) (hweights : IsPosDiagWeights A_L A_R)
    (hover_hat : 0 < (DWhat.Uᵀ * DXhat.U).singularValue (k - 1))
    (hcℓ : 0 < c_ℓ) (hcℓ1 : c_ℓ ≤ 1) (hck : 0 < c_k) (hck1 : c_k ≤ 1) :
    let Δ := weightedCorr DWhat.U DXhat.U A_L A_R
    let μ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ ∫ ω, ε ω j ∂P)
    ∫ ω, ‖(piRow DXhat.V Δ).toEuclideanLin
        (ccrEstimator DWhat.U DXhat.U DXhat.V A_L A_R (X.toEuclideanLin β₀ + ε ω) - βStar)‖ ^ 2 ∂P ≤
      512 * (projectedMSEBound X H_X W H_W DX DWhat.U DXhat.U A_L A_R B σBar c_ℓ c_k +
        ‖DWhat.Uᵀ.toEuclideanLin μ‖ ^ 2 /
          (c_ℓ ^ 2 * c_k ^ 2 * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) ^ 2 *
            A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)) := by
  intro Δ μ; rw [projectedMSEBound_def]
  obtain ⟨hk, hkℓ, _, _, _, hW_rank⟩ := isLowRankIVPair_iff.mp hlowRank
  have hℓ : 1 ≤ ℓ := hk.trans hkℓ; obtain ⟨hdL, hdR⟩ := isPosDiagWeights_iff.mp hweights
  have hAL_pos := singularValue_min_pos_of_pos_diag hℓ hdL
  have hAR_pos := singularValue_min_pos_of_pos_diag hk hdR
  obtain ⟨_, hsv_min, hΔ_norm_le⟩ := weightedCorr_singularValue_bounds DWhat.U DXhat.U A_L A_R hk hℓ
  set s0 := c_ℓ * c_k * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) *
    A_L.singularValue (ℓ - 1) * A_R.singularValue (k - 1)
  have hs0_pos : 0 < s0 := by dsimp only [s0]; positivity
  have hck_prod_le : c_ℓ * c_k ≤ 1 := (mul_le_mul hcℓ1 hck1 hck.le zero_le_one).trans_eq (one_mul 1)
  have hs0_le_Δk : s0 ≤ Δ.singularValue (k - 1) := by
    refine (?_ : s0 ≤ A_L.singularValue (ℓ - 1) * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) *
      A_R.singularValue (k - 1)).trans hsv_min
    dsimp only [s0]
    calc c_ℓ * c_k * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) *
            A_L.singularValue (ℓ - 1) * A_R.singularValue (k - 1)
        = (c_ℓ * c_k) * (A_L.singularValue (ℓ - 1) *
            (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) * A_R.singularValue (k - 1)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hck_prod_le (by positivity)).trans_eq (one_mul _)
  have hΔ_rank_eq : Δ.rank = k := by
    have hgt := (Matrix.singularValue_pos_iff Δ (k - 1)).mp (hs0_pos.trans_le hs0_le_Δk)
    have hle : Δ.rank ≤ k := by simpa using Matrix.rank_le_width Δ
    omega
  obtain ⟨⟨Q_X, hQX, hVX_bnd⟩, ⟨R_W, hRW, hUW_bnd⟩⟩ :=
    procrustes_perturbation_low_noise hDX hDW hZX hZW hk hℓ hnsr (le_refl (1 / 4))
  set V_k' := DXhat.V * Q_X; set U_W' := DWhat.U * R_W; set Δ' := R_Wᵀ * Δ * Q_X
  obtain ⟨hP_eq, hΔ'_rank, hΔ'_sv, hΔ'_norm⟩ :=
    orthonormal_sandwich_gauge_invariant DWhat.U DXhat.V Δ hQX hRW
  have hpi_eq := (piRow_gauge_invariant DXhat.V Δ hQX hRW).1
  have hUW' := isOrthonormalCols_mul_orthogonalGroup hZW.isOrthonormalCols_U hRW
  have hVk' := isOrthonormalCols_mul_orthogonalGroup hZX.isOrthonormalCols_V hQX
  have hΔ'_rank_pos : 1 ≤ Δ'.rank := by rw [hΔ'_rank, hΔ_rank_eq]; exact hk
  have hlem3 := projected_mse_decomposition_general_mean DW hDX hβ hε hUW' hVk' hΔ'_rank_pos
  rw [show (fun ω ↦ ‖(piRow DXhat.V Δ).toEuclideanLin
        (ccrEstimator DWhat.U DXhat.U DXhat.V A_L A_R (X.toEuclideanLin β₀ + ε ω) - βStar)‖ ^ 2) =
      fun ω ↦ ‖(piRow V_k' Δ').toEuclideanLin
        (minNormLeastSquares (U_W' * Δ' * V_k'ᵀ) (X.toEuclideanLin β₀ + ε ω) - βStar)‖ ^ 2 by
    ext ω; rw [hpi_eq, hP_eq, ccrEstimator_def, ccrRegressor_def, minNormLeastSquares_def]]
  have hsmin_inv_sq : (Δ'.singularValue (Δ'.rank - 1))⁻¹ ^ 2 ≤ (s0 ^ 2)⁻¹ := by
    dsimp only [Δ']; rw [hΔ'_sv, hΔ'_rank, hΔ_rank_eq, inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hs0_pos) (pow_le_pow_left₀ hs0_pos.le hs0_le_Δk 2)
  have hβ_sq : ‖βStar‖ ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (isBoundedMinNormTarget_iff.mp hβ).2.2.2 2
  set tX := Matrix.spectralNorm H_X / X.singularValue (k - 1)
  set tW := Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)
  have htX_nn : 0 ≤ tX := div_nonneg (Matrix.spectralNorm_nonneg _) (X.singularValue_nonneg _)
  have htW_nn : 0 ≤ tW := div_nonneg (Matrix.spectralNorm_nonneg _) (W.singularValue_nonneg _)
  have htX_sq : tX ^ 2 = nsr X H_X k := (nsr_def X H_X k).symm
  have htW_sq : tW ^ 2 = nsr W H_W ℓ := (nsr_def W H_W ℓ).symm
  have hnsrW_le : nsr W H_W ℓ ≤ 1 / 16 := by
    have hW_pos : 0 < W.singularValue (ℓ - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
    have htW_le : tW ≤ 1 / 4 := (div_le_iff₀ hW_pos).mpr (hasLowNoiseToSignal_iff.mp hnsr).2.2
    rw [← htW_sq]; exact (pow_le_pow_left₀ htW_nn htW_le 2).trans_eq (by norm_num)
  have hone_split : 1 ≤ 2 * Matrix.spectralNorm (1 - A_L) ^ 2 + 2 * Matrix.spectralNorm A_L ^ 2 :=
    one_le_two_sq_add <| (singularValue_one_matrix (by omega : 0 < ℓ)).symm.trans_le <|
      ((Matrix.singularValue_zero_eq_spectralNorm _).trans
        (congrArg Matrix.spectralNorm (sub_add_cancel 1 A_L).symm)).trans_le
        (Matrix.spectralNorm_add_le (1 - A_L) A_L)
  have hproc := (weighting_bias_bound_procrustes A_L A_R hDX hDW hZX hZW hk hQX hRW
    hVX_bnd hUW_bnd).1
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hΔ'_diff_sq : Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ') ^ 2 ≤
      4 * Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
        81 * Matrix.spectralNorm A_L ^ 2 * nsr X H_X k * X.singularValue 0 ^ 2 +
        8 * Matrix.spectralNorm A_L ^ 2 * nsr W H_W ℓ * X.singularValue 0 ^ 2 +
        4 * Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2 := by
    set u1 := Matrix.spectralNorm (1 - A_L) * X.singularValue 0
    set u2 := (9 / 2 : ℝ) * Matrix.spectralNorm A_L * tX * X.singularValue 0
    set u3 := Real.sqrt 2 * Matrix.spectralNorm A_L * tW * X.singularValue 0
    set u4 := Matrix.spectralNorm A_L * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R)
    have hle4 : Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ') ≤ u1 + u2 + u3 + u4 := by
      refine hproc.trans ?_
      have hc : (3 + Real.sqrt 2) * tX ≤ (9 / 2) * tX :=
        mul_le_mul_of_nonneg_right (by linarith [hsqrt2_le]) htX_nn
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right hc (Real.sqrt 2 * tW))
          (Matrix.spectralNorm_nonneg A_L)) (X.singularValue_nonneg 0)
      dsimp only [u1, u2, u3, u4]; linarith
    have hsq := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hle4 2
    have hcs4 := add_four_sq_le u1 u2 u3 u4
    have hrew : 4 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2) =
        4 * Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
          81 * Matrix.spectralNorm A_L ^ 2 * tX ^ 2 * X.singularValue 0 ^ 2 +
          4 * (Real.sqrt 2 ^ 2) * Matrix.spectralNorm A_L ^ 2 * tW ^ 2 * X.singularValue 0 ^ 2 +
          4 * Matrix.spectralNorm A_L ^ 2 *
            Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2 := by
      dsimp only [u1, u2, u3, u4]; ring
    rw [Real.sq_sqrt zero_le_two, htX_sq, htW_sq] at hrew; linarith
  have hUW'_sq : Matrix.spectralNorm (U_W' - DW.U) ^ 2 * X.singularValue 0 ^ 2 ≤
      Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
        4 * Matrix.spectralNorm A_L ^ 2 * nsr W H_W ℓ * X.singularValue 0 ^ 2 := by
    have h1 : Matrix.spectralNorm (U_W' - DW.U) ^ 2 ≤ 2 * nsr W H_W ℓ := by
      rw [Matrix.spectralNorm_sub_rev]
      exact (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hUW_bnd 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt zero_le_two, htW_sq])
    have hm := mul_le_mul_of_nonneg_right hone_split (mul_nonneg zero_le_two (nsr_nonneg W H_W ℓ))
    have h3 := (mul_le_mul_of_nonneg_right (show 4 * nsr W H_W ℓ ≤ 1 by linarith)
      (sq_nonneg (Matrix.spectralNorm (1 - A_L)))).trans_eq (one_mul _)
    have h123 : Matrix.spectralNorm (U_W' - DW.U) ^ 2 ≤
        Matrix.spectralNorm (1 - A_L) ^ 2 + 4 * Matrix.spectralNorm A_L ^ 2 * nsr W H_W ℓ := by
      linarith
    exact (mul_le_mul_of_nonneg_right h123 (sq_nonneg _)).trans_eq (by ring)
  have hVX'_sq : Matrix.spectralNorm (DX.Vᵀ - V_k'ᵀ) ^ 2 ≤ 2 * nsr X H_X k := by
    rw [← Matrix.transpose_sub, Matrix.spectralNorm_transpose]
    exact (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hVX_bnd 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt zero_le_two, htX_sq])
  have hcond_term : (Δ'.singularValue (Δ'.rank - 1))⁻¹ ^ 2 * Matrix.spectralNorm Δ' ^ 2 ≤
      condNum (DWhat.Uᵀ * DXhat.U) k ^ 2 * condNum A_L ℓ ^ 2 * condNum A_R k ^ 2 /
        (c_ℓ ^ 2 * c_k ^ 2) := by
    rw [hΔ'_norm]
    have hΔ_sq : Matrix.spectralNorm Δ ^ 2 ≤
        ((DWhat.Uᵀ * DXhat.U).singularValue 0 * A_L.singularValue 0 * A_R.singularValue 0) ^ 2 := by
      refine pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) ?_ 2
      rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.singularValue_zero_eq_spectralNorm,
        Matrix.singularValue_zero_eq_spectralNorm]; exact hΔ_norm_le
    refine (mul_le_mul hsmin_inv_sq hΔ_sq (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg s0))).trans_eq ?_
    dsimp only [s0]; rw [condNum_def, condNum_def, condNum_def]
    have h1 := hover_hat.ne'; have h2 := hAL_pos.ne'; have h3 := hAR_pos.ne'
    have h4 := hcℓ.ne'; have h5 := hck.ne'; field_simp [h1, h2, h3, h4, h5]
  have hvar_sum : ∑ i : Fin Δ'.rank, (Δ'.singularValue i.1)⁻¹ ^ 2 ≤ (Δ.rank : ℝ) * (s0 ^ 2)⁻¹ := by
    calc ∑ i : Fin Δ'.rank, (Δ'.singularValue i.1)⁻¹ ^ 2
        ≤ ∑ _ : Fin Δ'.rank, (s0 ^ 2)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
            have hi2 : i.1 < Δ.rank := hΔ'_rank ▸ i.2
            have hi_le := hs0_le_Δk.trans (Δ.singularValue_antitone (show i.1 ≤ k - 1 by omega))
            dsimp only [Δ']; rw [hΔ'_sv, inv_pow]
            exact inv_anti₀ (sq_pos_of_pos hs0_pos) (pow_le_pow_left₀ hs0_pos.le hi_le 2)
      _ = (Δ.rank : ℝ) * (s0 ^ 2)⁻¹ := by simp [Δ', hΔ'_rank]
  have hμ_norm : ‖U_W'ᵀ.toEuclideanLin μ‖ = ‖DWhat.Uᵀ.toEuclideanLin μ‖ := by
    dsimp only [U_W']; rw [Matrix.transpose_mul, mul_toEuclideanLin_apply,
      (orthogonalGroup_transpose_isOrthonormalCols hRW).norm_toEuclideanLin]
  set wb_num := Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
    Matrix.spectralNorm A_L ^ 2 * (nsr X H_X k + nsr W H_W ℓ) * X.singularValue 0 ^ 2 +
    Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2
  have hwb_raw : 6 * (Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ') ^ 2 +
      Matrix.spectralNorm (U_W' - DW.U) ^ 2 * X.singularValue 0 ^ 2) ≤ 512 * wb_num := by
    have hwb_exp : wb_num = Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
        Matrix.spectralNorm A_L ^ 2 * nsr X H_X k * X.singularValue 0 ^ 2 +
        Matrix.spectralNorm A_L ^ 2 * nsr W H_W ℓ * X.singularValue 0 ^ 2 +
        Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2 := by
      dsimp only [wb_num]; ring
    have hnn1 := mul_nonneg (sq_nonneg (Matrix.spectralNorm (1 - A_L)))
      (sq_nonneg (X.singularValue 0))
    have hnn2 := mul_nonneg (mul_nonneg (sq_nonneg (Matrix.spectralNorm A_L)) (nsr_nonneg X H_X k))
      (sq_nonneg (X.singularValue 0))
    have hnn3 := mul_nonneg (mul_nonneg (sq_nonneg (Matrix.spectralNorm A_L)) (nsr_nonneg W H_W ℓ))
      (sq_nonneg (X.singularValue 0))
    have hnn4 := mul_nonneg (sq_nonneg (Matrix.spectralNorm A_L))
      (sq_nonneg (Matrix.spectralNorm (Matrix.diagonal DX.s - A_R)))
    rw [hwb_exp]; linarith
  have hpart1 : 6 * (Δ'.singularValue (Δ'.rank - 1))⁻¹ ^ 2 * ‖βStar‖ ^ 2 *
        (Matrix.spectralNorm (oracleWeightedCorr DX DW - Δ') ^ 2 +
          Matrix.spectralNorm (U_W' - DW.U) ^ 2 * X.singularValue 0 ^ 2) ≤
      512 * (B ^ 2 * (wb_num * (s0 ^ 2)⁻¹)) := by
    have hp1 := mul_le_mul
      (mul_le_mul hsmin_inv_sq hβ_sq (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg s0)))
      hwb_raw (mul_nonneg (by norm_num)
        (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg s0)) (sq_nonneg B))
    linarith
  have hpart2 : 6 * (Δ'.singularValue (Δ'.rank - 1))⁻¹ ^ 2 * ‖βStar‖ ^ 2 *
        (Matrix.spectralNorm (DX.Vᵀ - V_k'ᵀ) ^ 2 * Matrix.spectralNorm Δ' ^ 2) ≤
      512 * (B ^ 2 * nsr X H_X k * (condNum (DWhat.Uᵀ * DXhat.U) k ^ 2 * condNum A_L ℓ ^ 2 *
        condNum A_R k ^ 2 / (c_ℓ ^ 2 * c_k ^ 2))) := by
    have hcond_nn := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (condNum (DWhat.Uᵀ * DXhat.U) k))
      (sq_nonneg (condNum A_L ℓ))) (sq_nonneg (condNum A_R k)))
      (mul_nonneg (sq_nonneg c_ℓ) (sq_nonneg c_k))
    have h12 := mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul hβ_sq hVX'_sq (sq_nonneg _) (sq_nonneg B)) (by norm_num : (0 : ℝ) ≤ 6))
      hcond_term (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by norm_num)
        (mul_nonneg (sq_nonneg B) (mul_nonneg zero_le_two (nsr_nonneg X H_X k))))
    have hpos_cond := mul_nonneg (mul_nonneg (sq_nonneg B) (nsr_nonneg X H_X k)) hcond_nn
    linarith
  have hpart3 : 2 * σBar ^ 2 * (∑ i : Fin Δ'.rank, (Δ'.singularValue i.1)⁻¹ ^ 2) ≤
      512 * (σBar ^ 2 * (Δ.rank : ℝ) * (s0 ^ 2)⁻¹) := by
    have h2 := mul_le_mul_of_nonneg_left hvar_sum (mul_nonneg zero_le_two (sq_nonneg σBar))
    have hnn := mul_nonneg (mul_nonneg (sq_nonneg σBar) (Nat.cast_nonneg Δ.rank))
      (inv_nonneg.mpr (sq_nonneg s0))
    linarith
  have hpart4 : 2 * (Δ'.singularValue (Δ'.rank - 1))⁻¹ ^ 2 * ‖U_W'ᵀ.toEuclideanLin μ‖ ^ 2 ≤
      512 * (‖DWhat.Uᵀ.toEuclideanLin μ‖ ^ 2 * (s0 ^ 2)⁻¹) := by
    rw [hμ_norm]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmin_inv_sq zero_le_two)
      (sq_nonneg ‖DWhat.Uᵀ.toEuclideanLin μ‖)
    have hnn := mul_nonneg (sq_nonneg ‖DWhat.Uᵀ.toEuclideanLin μ‖) (inv_nonneg.mpr (sq_nonneg s0))
    linarith
  have hdenom_eq : s0 ^ 2 = c_ℓ ^ 2 * c_k ^ 2 * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) ^ 2 *
      A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2 := by dsimp only [s0]; ring
  rw [← hdenom_eq, div_eq_mul_inv wb_num, div_eq_mul_inv (σBar ^ 2 * (Δ.rank : ℝ)),
    div_eq_mul_inv (‖DWhat.Uᵀ.toEuclideanLin μ‖ ^ 2)]
  linarith

/-- **Upper bound on projected mean square error**: under bounded minimal-norm
target parameter, independent zero-mean bounded-variance disturbances, low-rank covariates and
instruments, low noise-to-signal ratio ($c_0 = 1/4$), positive definite diagonal weights, and
positive empirical overlap singular values, the projected mean square error is bounded by the sum
of weighting bias, conditioning bias, and stochastic variance up to universal constant $512$. -/
theorem projected_mse_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p q ℓ k : ℕ} {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B σBar c_ℓ c_k : ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hβ : IsBoundedMinNormTarget X β₀ βStar B) (hε : IsIndepBoundedDisturbance P ε σBar)
    (hzero : HasZeroMeanDisturbance P ε) (hlowRank : IsLowRankIVPair X W k ℓ)
    (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hZX : IsTruncatedCompactSVD DXhat (X + H_X)) (hZW : IsTruncatedCompactSVD DWhat (W + H_W))
    (hnsr : HasLowNoiseToSignal X H_X W H_W k ℓ (1 / 4)) (hweights : IsPosDiagWeights A_L A_R)
    (hover_hat : 0 < (DWhat.Uᵀ * DXhat.U).singularValue (k - 1))
    (hcℓ : 0 < c_ℓ) (hcℓ1 : c_ℓ ≤ 1) (hck : 0 < c_k) (hck1 : c_k ≤ 1) :
    let Δ := weightedCorr DWhat.U DXhat.U A_L A_R
    ∫ ω, ‖(piRow DXhat.V Δ).toEuclideanLin
        (ccrEstimator DWhat.U DXhat.U DXhat.V A_L A_R (X.toEuclideanLin β₀ + ε ω) - βStar)‖ ^ 2 ∂P ≤
      512 * (B ^ 2 * ((Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
          Matrix.spectralNorm A_L ^ 2 * (nsr X H_X k + nsr W H_W ℓ) * X.singularValue 0 ^ 2 +
          Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
          (c_ℓ ^ 2 * c_k ^ 2 * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) ^ 2 *
            A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)) +
        B ^ 2 * nsr X H_X k * (condNum (DWhat.Uᵀ * DXhat.U) k ^ 2 * condNum A_L ℓ ^ 2 *
          condNum A_R k ^ 2 / (c_ℓ ^ 2 * c_k ^ 2)) +
        σBar ^ 2 * (Δ.rank : ℝ) /
          (c_ℓ ^ 2 * c_k ^ 2 * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) ^ 2 *
            A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)) := by
  have hgen := projected_mse_upper_bound_general_mean hβ hε hlowRank hDX hDW hZX hZW hnsr
    hweights hover_hat hcℓ hcℓ1 hck hck1
  have hμ0 : (WithLp.toLp 2 (fun j ↦ ∫ ω, ε ω j ∂P) : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext j; exact hasZeroMeanDisturbance_iff.mp hzero j
  intro Δ
  rw [show Δ.rank = (weightedCorr DWhat.U DXhat.U A_L A_R).rank from rfl,
    ← projectedMSEBound_def]
  simpa only [hμ0, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] using hgen

/-- Specialization of `projected_mse_upper_bound` deriving $0 < c_\ell \le 1$, $0 < c_k \le 1$, and
positivity of $\sigma_k(\widetilde{U}_\ell^\top U_k)$ directly from `HasRestrictedEigenvalue`
when $\widetilde{U}_\ell^\top U_k = Q_\ell \Sigma_M R_k^\top$. -/
theorem projected_mse_upper_bound_of_restricted_eigenvalue
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p q q' p' ℓ k : ℕ} {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    {Q : Matrix (Fin q') (Fin k) ℝ} {R : Matrix (Fin p') (Fin k) ℝ} {sM : Fin k → ℝ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B σBar c_ℓ c_k C : ℝ}
    {ε : Ω → EuclideanSpace ℝ (Fin n)} (hℓ_le : ℓ ≤ q') (hk_le : k ≤ p')
    (hβ : IsBoundedMinNormTarget X β₀ βStar B) (hε : IsIndepBoundedDisturbance P ε σBar)
    (hzero : HasZeroMeanDisturbance P ε) (hlowRank : IsLowRankIVPair X W k ℓ)
    (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hZX : IsTruncatedCompactSVD DXhat (X + H_X)) (hZW : IsTruncatedCompactSVD DWhat (W + H_W))
    (hnsr : HasLowNoiseToSignal X H_X W H_W k ℓ (1 / 4)) (hweights : IsPosDiagWeights A_L A_R)
    (hQ : Q.IsOrthonormalCols) (hR : R.IsOrthonormalCols) (hsM_pos : ∀ i : Fin k, 0 < sM i)
    (hover_fac : DWhat.Uᵀ * DXhat.U = rowTruncate hℓ_le Q * Matrix.diagonal sM *
      (rowTruncate hk_le R)ᵀ) (hRE : HasRestrictedEigenvalue hℓ_le hk_le Q R c_ℓ c_k C) :
    let Δ := weightedCorr DWhat.U DXhat.U A_L A_R
    ∫ ω, ‖(piRow DXhat.V Δ).toEuclideanLin
        (ccrEstimator DWhat.U DXhat.U DXhat.V A_L A_R (X.toEuclideanLin β₀ + ε ω) - βStar)‖ ^ 2 ∂P ≤
      512 * projectedMSEBound X H_X W H_W DX DWhat.U DXhat.U A_L A_R B σBar c_ℓ c_k := by
  obtain ⟨hk, hkℓ, _, _, _, _⟩ := isLowRankIVPair_iff.mp hlowRank; have hℓ : 1 ≤ ℓ := hk.trans hkℓ
  obtain ⟨hC_pos, hcℓ_eq, hck_eq, hC_cℓ, hC_ck⟩ := hasRestrictedEigenvalue_iff.mp hRE
  have hcℓ : 0 < c_ℓ := hC_pos.trans_le hC_cℓ; have hck : 0 < c_k := hC_pos.trans_le hC_ck
  have hcℓ1 : c_ℓ ≤ 1 := hcℓ_eq ▸ (restricted_eigenvalue_interpretation hℓ_le hQ hk hcℓ).1
  have hck1 : c_k ≤ 1 := hck_eq ▸ (restricted_eigenvalue_interpretation hk_le hR hk hck).1
  have hover_hat : 0 < (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) := by
    have h1 := (variance_bound_of_restricted_eigenvalue (A_L := (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ))
      (A_R := (1 : Matrix (Fin k) (Fin k) ℝ)) (σBar := 0) hℓ_le hk_le hk hk hℓ hQ hR hsM_pos hRE
      (by rw [singularValue_one_matrix (by omega)]; exact zero_lt_one)
      (by rw [singularValue_one_matrix (by omega)]; exact zero_lt_one)).1
    rw [Matrix.one_mul, Matrix.mul_one, ← hover_fac,
      singularValue_one_matrix (by omega : ℓ - 1 < ℓ),
      singularValue_one_matrix (by omega : k - 1 < k), mul_one, mul_one] at h1
    exact (mul_pos (mul_pos hcℓ hck)
      (singularValue_min_pos_of_pos_diag hk ⟨sM, hsM_pos, rfl⟩)).trans_le h1
  rw [projectedMSEBound_def]
  exact projected_mse_upper_bound hβ hε hzero hlowRank hDX hDW hZX hZW hnsr hweights hover_hat
    hcℓ hcℓ1 hck hck1

/-- **Joint non-vacuity witness for `projected_mse_upper_bound` and
`projected_mse_upper_bound_of_restricted_eigenvalue`**: constructs a non-degenerate rank-$2$ noisy
instrumental-variable model in ambient dimensions $(n, p, q) = (4, 3, 3)$ with $(k, \ell) = (2, 2)$,
nonzero covariate and instrument measurement errors $(H_X, H_W)$, a target parameter
$\beta_0 \ne \beta^* \ne 0$, non-identity positive diagonal weights $(A_L, A_R)$, and an independent
Rademacher disturbance law on $\{ \pm 1 \}^4$ with positive variance $\bar\sigma^2 = 1$ satisfying
all hypotheses of both `projected_mse_upper_bound` and
`projected_mse_upper_bound_of_restricted_eigenvalue` (including `HasRestrictedEigenvalue`)
simultaneously. -/
theorem projected_mse_upper_bound_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X H_X W H_W : Matrix (Fin 4) (Fin 3) ℝ) (DX DXhat DW DWhat : Matrix.CompactSVD 4 3 2)
      (A_L A_R : Matrix (Fin 2) (Fin 2) ℝ) (β₀ βStar : EuclideanSpace ℝ (Fin 3))
      (ε : Ω → EuclideanSpace ℝ (Fin 4)),
      H_X ≠ 0 ∧ H_W ≠ 0 ∧ βStar ≠ 0 ∧ βStar ≠ β₀ ∧ A_L ≠ 1 ∧ A_R ≠ Matrix.diagonal DX.s ∧
      IsBoundedMinNormTarget X β₀ βStar 3 ∧ IsIndepBoundedDisturbance P ε 1 ∧
      HasZeroMeanDisturbance P ε ∧ IsLowRankIVPair X W 2 2 ∧
      IsRankCompactSVD DX X ∧ IsRankCompactSVD DW W ∧
      IsTruncatedCompactSVD DXhat (X + H_X) ∧ IsTruncatedCompactSVD DWhat (W + H_W) ∧
      HasLowNoiseToSignal X H_X W H_W 2 2 (1 / 4) ∧ IsPosDiagWeights A_L A_R ∧
      HasRestrictedEigenvalue (le_refl 2) (le_refl 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 1 ∧
      0 < (DWhat.Uᵀ * DXhat.U).singularValue 1 ∧
      let Δ := weightedCorr DWhat.U DXhat.U A_L A_R
      ∫ ω, ‖(piRow DXhat.V Δ).toEuclideanLin
          (ccrEstimator DWhat.U DXhat.U DXhat.V A_L A_R (X.toEuclideanLin β₀ + ε ω) -
            βStar)‖ ^ 2 ∂P ≤
        512 * projectedMSEBound X H_X W H_W DX DWhat.U DXhat.U A_L A_R 3 1 1 1 := by
  let hr : 2 ≤ min 4 3 := by decide
  let eCol := (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id (Fin.castLE (hr.trans (min_le_left 4 3)))
  let fCol := (1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix id (Fin.castLE (hr.trans (min_le_right 4 3)))
  let DX : Matrix.CompactSVD 4 3 2 := ⟨eCol, ![8, 4], fCol⟩; let X := DX.eval
  let H : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (1 / 2) else 0
  let DXhat : Matrix.CompactSVD 4 3 2 := ⟨eCol, ![17 / 2, 4], fCol⟩
  let A_L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let A_R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![6, 3]
  let β₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
  let βStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 0]
  let μ₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  let P : Measure (Fin 4 → Bool) := Measure.pi (fun _ : Fin 4 ↦ μ₀)
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ε : (Fin 4 → Bool) → EuclideanSpace ℝ (Fin 4) := fun ω ↦ WithLp.toLp 2 (fun i ↦ rad (ω i))
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    change ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)) Set.univ = 1
    rw [smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_div,
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have : ∀ _ : Fin 4, IsProbabilityMeasure μ₀ := fun _ ↦ hμ₀_prob
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have heCol : eCol.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [eCol, Matrix.mul_apply, Matrix.one_apply]
  have hfCol : fCol.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [fCol, Matrix.mul_apply, Matrix.one_apply]
  have hDX : IsRankCompactSVD DX X := by
    rw [isRankCompactSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
    refine ⟨⟨Matrix.isOrthonormalCols_iff.mp heCol, Matrix.isOrthonormalCols_iff.mp hfCol,
      fun i ↦ by fin_cases i <;> norm_num [DX], rfl⟩, ?_, fun i ↦ by fin_cases i <;> norm_num [DX]⟩
    intro i j hij; fin_cases i <;> fin_cases j <;>
      (try (exfalso; revert hij; decide)) <;> norm_num [DX]
  have hZX : IsTruncatedCompactSVD DXhat (X + H) := by
    let F : Matrix.FullSVD 4 3 := ⟨1, ![17 / 2, 4, 0], 1⟩
    rw [isTruncatedCompactSVD_iff]; refine ⟨F, hr, ?_, rfl, ?_, rfl⟩
    · rw [Matrix.FullSVD.isFullSVD_iff]
      refine ⟨one_mem _, one_mem _, fun i ↦ by fin_cases i <;> norm_num [F], ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;>
          (try (exfalso; revert hij; decide)) <;> norm_num [F]
      · rw [← F.toThin_eval]; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [F, Matrix.CompactSVD.eval_apply, X, DX, eCol, fCol, H, Matrix.one_apply,
            Fin.sum_univ_two]
        norm_num
    · funext i; fin_cases i <;> rfl
  have hH_norm : Matrix.spectralNorm H ≤ 1 / 2 := by
    refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun v ↦ ?_
    have hsq : ‖H.toEuclideanLin v‖ ^ 2 ≤ (1 / 2 * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
        Fin.sum_univ_three]
      have hc0 : (H.toEuclideanLin v).ofLp 0 = (1 / 2 : ℝ) * v.ofLp 0 := by
        change ∑ j : Fin 3, H 0 j * v.ofLp j = _; simp [H]
      have hc1 : (H.toEuclideanLin v).ofLp 1 = 0 := by
        change ∑ j : Fin 3, H 1 j * v.ofLp j = _; simp [H]
      have hc2 : (H.toEuclideanLin v).ofLp 2 = 0 := by
        change ∑ j : Fin 3, H 2 j * v.ofLp j = _; simp [H]
      have hc3 : (H.toEuclideanLin v).ofLp 3 = 0 := by
        change ∑ j : Fin 3, H 3 j * v.ofLp j = _; simp [H]
      rw [hc0, hc1, hc2, hc3]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (v.ofLp 1), sq_nonneg (v.ofLp 2)]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  have hX_sv1 : X.singularValue 1 = 4 := by
    simpa [DX] using (hDX.s_eq_singularValue ⟨1, by decide⟩).symm
  have hnsr : HasLowNoiseToSignal X H X H 2 2 (1 / 4) := by
    rw [hasLowNoiseToSignal_iff]
    exact ⟨by norm_num, by rw [show 2 - 1 = 1 from rfl, hX_sv1]; linarith,
      by rw [show 2 - 1 = 1 from rfl, hX_sv1]; linarith⟩
  have hβ : IsBoundedMinNormTarget X β₀ βStar 3 := by
    rw [isBoundedMinNormTarget_iff]
    have hX_app (γ : EuclideanSpace ℝ (Fin 3)) :
        X.toEuclideanLin γ = WithLp.toLp 2 ![8 * γ.ofLp 0, 4 * γ.ofLp 1, 0, 0] := by
      ext i; fin_cases i <;>
        (change ∑ j : Fin 3, X _ j * γ.ofLp j = _
         simp [X, DX, Matrix.CompactSVD.eval_def, eCol, fCol, Matrix.mul_apply, Matrix.one_apply,
           Fin.sum_univ_two])
    refine ⟨by rw [hX_app, hX_app]; simp [βStar, β₀], fun γ hγ ↦ ?_, by norm_num, ?_⟩
    · rw [hX_app, hX_app] at hγ
      have h0 : γ.ofLp 0 = 1 := by
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u.ofLp 0) hγ
        simp [β₀] at this; linarith
      have h1 : γ.ofLp 1 = 2 := by
        have := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u.ofLp 1) hγ
        simp [β₀] at this; linarith
      have hsq : ‖βStar‖ ^ 2 ≤ ‖γ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_three, h0, h1]
        simp only [βStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (γ.ofLp 2)]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
    · have hsq : ‖βStar‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [βStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.norm_eq_abs, sq_abs]; norm_num
      exact nonneg_le_nonneg_of_sq_le_sq (by norm_num : (0 : ℝ) ≤ 3) (by simpa only [sq] using hsq)
  have hε : IsIndepBoundedDisturbance P ε 1 := by
    rw [isIndepBoundedDisturbance_iff]
    refine ⟨hP_prob, zero_le_one,
      ProbabilityTheory.iIndepFun_pi fun _ ↦ (measurable_of_countable rad).aemeasurable,
      fun i ↦ ?_, fun i ↦ ?_⟩
    · refine MemLp.of_bound
        ((measurable_of_countable rad).comp (measurable_pi_apply i)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      change |rad (ω i)| ≤ 1; cases ω i <;> norm_num [rad]
    · rw [show (fun ω : Fin 4 → Bool ↦ (ε ω).ofLp i ^ 2) = fun _ ↦ (1 : ℝ) by
        ext ω; change rad (ω i) ^ 2 = 1; cases ω i <;> norm_num [rad]]; simp [integral_const]
  have hzero : HasZeroMeanDisturbance P ε := by
    rw [hasZeroMeanDisturbance_iff]; intro i
    have hmap := integral_map (μ := P) (f := rad) (measurable_pi_apply i).aemeasurable
      (measurable_of_countable rad).aestronglyMeasurable
    rw [(measurePreserving_eval (μ := fun _ : Fin 4 ↦ μ₀) i).map_eq] at hmap
    change ∫ ω, rad (Function.eval i ω) ∂P = 0; rw [← hmap]
    simp only [μ₀, integral_smul_measure, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]; simp [rad, integral_dirac]
  have hlowRank : IsLowRankIVPair X X 2 2 :=
    isLowRankIVPair_iff.mpr ⟨by decide, le_rfl, hr, hr, hDX.rank_eq, hDX.rank_eq⟩
  have hweights : IsPosDiagWeights A_L A_R :=
    isPosDiagWeights_iff.mpr ⟨⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, rfl⟩,
      ⟨![6, 3], fun i ↦ by fin_cases i <;> norm_num, rfl⟩⟩
  have htr_id : rowTruncate (le_refl 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rowTruncate_apply, Matrix.one_apply]
  have hRE : HasRestrictedEigenvalue (le_refl 2) (le_refl 2)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 1 := by
    rw [hasRestrictedEigenvalue_iff, minGramEigenvalue_def, htr_id,
      singularValue_one_matrix (by decide : 2 - 1 < 2)]; norm_num
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; simp
  have hover_fac : DXhat.Uᵀ * DXhat.U = rowTruncate (le_refl 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *
      (rowTruncate (le_refl 2) (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ := by
    rw [Matrix.isOrthonormalCols_iff.mp heCol, htr_id, Matrix.diagonal_one]; simp
  have hover_hat : 0 < (DXhat.Uᵀ * DXhat.U).singularValue 1 := by
    rw [show DXhat.Uᵀ * DXhat.U = 1 from Matrix.isOrthonormalCols_iff.mp heCol,
      singularValue_one_matrix (by decide : 1 < 2)]; exact zero_lt_one
  have hH_ne : H ≠ 0 := fun h0 ↦ by have := congrFun (congrFun h0 0) 0; norm_num [H] at this
  refine ⟨Fin 4 → Bool, inferInstance, P, X, H, X, H, DX, DXhat, DX, DXhat, A_L, A_R,
    β₀, βStar, ε, hH_ne, hH_ne,
    fun h0 ↦ by have := congrArg (fun u : _ ↦ u.ofLp 0) h0; norm_num [βStar] at this,
    fun h0 ↦ by have := congrArg (fun u : _ ↦ u.ofLp 2) h0; norm_num [βStar, β₀] at this,
    fun h0 ↦ by have := congrFun (congrFun h0 0) 0; norm_num [A_L] at this,
    fun h0 ↦ by have := congrFun (congrFun h0 0) 0; norm_num [A_R, DX] at this,
    hβ, hε, hzero, hlowRank, hDX, hDX, hZX, hZX, hnsr, hweights, hRE, hover_hat,
    projected_mse_upper_bound_of_restricted_eigenvalue (le_refl 2) (le_refl 2) hβ hε hzero
      hlowRank hDX hDX hZX hZX hnsr hweights hI2 hI2 (fun _ ↦ zero_lt_one) hover_fac hRE⟩

end Papers.arxiv_2512_22697
